import Mathlib

open Matrix
open scoped ComplexOrder

namespace DickeUnambiguous

variable {d : Type*} [Fintype d]

theorem annihilate_of_re_zero {A : Matrix d d ℂ} (hA : A.PosSemidef)
    {v : d → ℂ} (h : (star v ⬝ᵥ A *ᵥ v).re = 0) :
    A *ᵥ v = 0 := by
  have hq := hA.dotProduct_mulVec_nonneg v
  apply hA.dotProduct_mulVec_zero_iff.mp
  apply Complex.ext
  · simpa using h
  · have hi := (RCLike.nonneg_iff.mp hq).2
    simpa using hi

theorem cross_residual [DecidableEq d] {ι : Type*} [Fintype ι]
    (v : ι → d → ℂ) (M : ι → Matrix d d ℂ)
    (hM : ∀ i, (M i).PosSemidef)
    (hz : ∀ i j, i ≠ j → (star (v i) ⬝ᵥ M j *ᵥ v i).re = 0)
    {i j : ι} (hij : i ≠ j) :
    star (v i) ⬝ᵥ ((1 : Matrix d d ℂ) - ∑ k, M k) *ᵥ v j =
      star (v i) ⬝ᵥ v j := by
  classical
  have hzero (k : ι) : star (v i) ⬝ᵥ M k *ᵥ v j = 0 := by
    by_cases hj : j = k
    · have hi := annihilate_of_re_zero (hM k) (hz i k (by simpa [← hj] using hij))
      have hrow : star (v i) ᵥ* M k = 0 := by
        simpa [star_mulVec, (hM k).isHermitian.eq] using congrArg star hi
      rw [dotProduct_mulVec, hrow, zero_dotProduct]
    · simp [annihilate_of_re_zero (hM k) (hz j k hj)]
  simp [sub_mulVec, sum_mulVec, dotProduct_sub, dotProduct_sum, hzero]

theorem pair_bound {A : Matrix d d ℂ} (hA : A.PosSemidef) (x y : d → ℂ) :
    2 * (star x ⬝ᵥ A *ᵥ y).re ≤
      (star x ⬝ᵥ A *ᵥ x).re + (star y ⬝ᵥ A *ᵥ y).re := by
  have hs := (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (x - y))).1
  have hsymm : (star y ⬝ᵥ A *ᵥ x).re = (star x ⬝ᵥ A *ᵥ y).re := by
    have h : star (star y ⬝ᵥ A *ᵥ x) = star x ⬝ᵥ A *ᵥ y := by
      rw [star_dotProduct, star_mulVec, hA.isHermitian.eq, dotProduct_mulVec, star_star]
    simpa using congrArg Complex.re h
  change 0 ≤ (star (x - y) ⬝ᵥ A *ᵥ (x - y)).re at hs
  simp only [star_sub, mulVec_sub, dotProduct_sub, sub_dotProduct, Complex.sub_re] at hs
  linarith

theorem sum_bound [DecidableEq d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → d → ℂ) (M : ι → Matrix d d ℂ)
    (hM : ∀ i, (M i).PosSemidef)
    (hR : ((1 : Matrix d d ℂ) - ∑ i, M i).PosSemidef)
    (hz : ∀ i j, i ≠ j → (star (v i) ⬝ᵥ M j *ᵥ v i).re = 0) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, (star (v i) ⬝ᵥ v j).re) ≤
      ((Fintype.card ι : ℝ) - 1) *
        ∑ i, (star (v i) ⬝ᵥ ((1 : Matrix d d ℂ) - ∑ k, M k) *ᵥ v i).re := by
  let R : Matrix d d ℂ := 1 - ∑ k, M k
  let failure (i : ι) := (star (v i) ⬝ᵥ R *ᵥ v i).re
  change _ ≤ _ * ∑ i, failure i
  have hsum : (2 : ℝ) * (∑ i, ∑ j ∈ Finset.univ.erase i, (star (v i) ⬝ᵥ v j).re) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, (failure i + failure j) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
    have h := pair_bound hR (v i) (v j)
    rw [cross_residual v M hM hz (Finset.mem_erase.mp hj).1.symm] at h
    exact h
  have hswap : (∑ i, ∑ j ∈ Finset.univ.erase i, failure j) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, failure i := by
    simp_rw [← Finset.filter_ne', Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [ne_comm]
  have hcount : (∑ i : ι, ∑ _j ∈ Finset.univ.erase i, failure i) =
      ((Fintype.card ι : ℝ) - 1) * ∑ i, failure i := by
    simp_rw [Finset.sum_const, nsmul_eq_mul,
      Finset.cast_card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.mul_sum]
  simp only [Finset.sum_add_distrib, hswap, hcount] at hsum
  linarith

theorem mean_success_bound [DecidableEq d] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → d → ℂ) (M : ι → Matrix d d ℂ)
    (hcard : 1 < Fintype.card ι) (hnorm : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (hM : ∀ i, (M i).PosSemidef)
    (hR : ((1 : Matrix d d ℂ) - ∑ i, M i).PosSemidef)
    (hz : ∀ i j, i ≠ j → (star (v i) ⬝ᵥ M j *ᵥ v i).re = 0) :
    (∑ i, (star (v i) ⬝ᵥ M i *ᵥ v i).re) / (Fintype.card ι : ℝ) ≤
      1 - (∑ i, ∑ j ∈ Finset.univ.erase i, (star (v i) ⬝ᵥ v j).re) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
  let n : ℝ := Fintype.card ι
  let R : Matrix d d ℂ := 1 - ∑ k, M k
  let success (i : ι) := (star (v i) ⬝ᵥ M i *ᵥ v i).re
  let failure (i : ι) := (star (v i) ⬝ᵥ R *ᵥ v i).re
  let overlap := ∑ i, ∑ j ∈ Finset.univ.erase i, (star (v i) ⬝ᵥ v j).re
  have hrest (i : ι) : failure i = 1 - success i := by
    have hsingle : (∑ k : ι, (star (v i) ⬝ᵥ M k *ᵥ v i).re) = success i :=
      Finset.sum_eq_single i (fun j _ hj => hz i j hj.symm) (by simp)
    simp [failure, R, sub_mulVec, sum_mulVec, dotProduct_sub, dotProduct_sum,
      Complex.re_sum, hnorm, hsingle]
  have h := sum_bound v M hM hR hz
  change overlap ≤ (n - 1) * ∑ i, failure i at h
  simp_rw [hrest, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  change (∑ i, success i) / n ≤ 1 - overlap / (n * (n - 1))
  have hn : 1 < n := by
    dsimp [n]
    exact_mod_cast hcard
  have hnpos : 0 < n := by linarith
  have hp : 0 < n - 1 := by linarith
  rw [le_sub_comm]
  apply (div_le_iff₀ (mul_pos hnpos hp)).mpr
  calc
    overlap ≤ (n - 1) * (n - ∑ i, success i) := h
    _ = (1 - (∑ i, success i) / n) * (n * (n - 1)) := by
      field_simp [ne_of_gt hnpos]

theorem posSemidef_of_frozen {A : Matrix d d ℂ}
    (hermitian : ∀ x y, A x y = star (A y x))
    (nonneg : ∀ v : d → ℂ, 0 ≤ (star v ⬝ᵥ A *ᵥ v).re) :
    A.PosSemidef := by
  have hA := Matrix.IsHermitian.ext (fun x y => (hermitian x y).symm)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun v => ?_
  have hs := hA.star_dotProduct_mulVec_comm v v
  have him := congrArg Complex.im hs
  have hzero : (star v ⬝ᵥ A *ᵥ v).im = 0 := by
    change (star (star v ⬝ᵥ A *ᵥ v)).im = (star v ⬝ᵥ A *ᵥ v).im at him
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  exact RCLike.nonneg_iff.mpr ⟨nonneg v, hzero⟩

end DickeUnambiguous
