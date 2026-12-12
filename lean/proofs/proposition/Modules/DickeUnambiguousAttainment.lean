import Mathlib

open Matrix
open scoped ComplexOrder

namespace DickeUnambiguous

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq ι] [DecidableEq d]

theorem dual_residual (V U : Matrix d ι ℂ) (t : ℂ)
    (hU : Uᴴ * V = 1) (hV : U * (Vᴴ * V) = V)
    (ht : (Vᴴ * V - t • (1 : Matrix ι ι ℂ)).PosSemidef) :
    ((1 : Matrix d d ℂ) - t • (U * Uᴴ)).PosSemidef := by
  let P := V * Uᴴ
  have hvstar : (Vᴴ * V) * Uᴴ = Vᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using
      congrArg Matrix.conjTranspose hV
  have hP : U * Vᴴ = P := by
    calc
      U * Vᴴ = U * ((Vᴴ * V) * Uᴴ) := by rw [hvstar]
      _ = V * Uᴴ := by rw [← Matrix.mul_assoc, hV]
  have hstar : Pᴴ = P := by simpa [P, conjTranspose_mul] using hP
  have hsq : P * P = P := by
    simp [P, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ V, hU]
  have hsub : ((1 : Matrix d d ℂ) - P).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self ((1 : Matrix d d ℂ) - P)
    rw [conjTranspose_sub, conjTranspose_one, hstar, sub_mul, mul_sub, one_mul,
      one_mul, mul_sub, mul_one, hsq, sub_self, sub_zero] at h
    exact h
  have hgap := ht.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub, hV, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul] at hgap
  have h := hsub.add hgap
  change ((1 : Matrix d d ℂ) - P + (P - t • (U * Uᴴ))).PosSemidef at h
  rwa [sub_add_sub_cancel] at h

theorem unambiguous_of_gram_gap (v : ι → d → ℂ) (t : ℝ) (ht : 0 ≤ t)
    (hGram : let V : Matrix d ι ℂ := fun x i => v i x
      (Vᴴ * V).PosDef)
    (hgap : let V : Matrix d ι ℂ := fun x i => v i x
      (Vᴴ * V - (t : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef) :
    ∃ M : ι → Matrix d d ℂ, (∀ i, (M i).PosSemidef) ∧
      ((1 : Matrix d d ℂ) - ∑ i, M i).PosSemidef ∧
      ∀ i j, (star (v i) ⬝ᵥ M j *ᵥ v i).re = if i = j then t else 0 := by
  let V : Matrix d ι ℂ := fun x i => v i x
  let G := Vᴴ * V
  let U := V * G⁻¹
  have hunit : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hGram.isUnit
  have hGstar : Gᴴ = G := by simp [G, conjTranspose_mul]
  have hdual : Uᴴ * V = 1 := by
    simp only [U, conjTranspose_mul, conjTranspose_nonsing_inv, hGstar, Matrix.mul_assoc]
    exact Matrix.nonsing_inv_mul G hunit
  have hV : U * (Vᴴ * V) = V := by
    change V * G⁻¹ * G = V
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul G hunit, Matrix.mul_one]
  let u (i : ι) : d → ℂ := fun x => U x i
  let M (i : ι) := (t : ℂ) • vecMulVec (u i) (star (u i))
  have hsum : (∑ i, M i) = (t : ℂ) • (U * Uᴴ) := by
    ext x y
    simp [Matrix.sum_apply, M, u, Matrix.mul_apply, Finset.mul_sum, vecMulVec]
  use M
  refine ⟨fun i => (posSemidef_vecMulVec_self_star (u i)).smul (by exact_mod_cast ht), ?_, ?_⟩
  · rw [hsum]
    exact dual_residual V U (t : ℂ) hdual hV hgap
  · intro i j
    have hu : star (u j) ⬝ᵥ v i = (1 : Matrix ι ι ℂ) j i := by
      have h := congrArg (fun A : Matrix ι ι ℂ => A j i) hdual
      change (Uᴴ * V) j i = _ at h
      rw [Matrix.mul_apply] at h
      exact h
    have hv : star (v i) ⬝ᵥ u j = star ((1 : Matrix ι ι ℂ) j i) := by
      rw [← hu, star_dotProduct]
    simp only [M, smul_mulVec, vecMulVec_mulVec, dotProduct_smul, hu, hv]
    by_cases h : i = j
    · subst i
      simp
    · simp [h, Ne.symm h]

theorem equiOverlap_attainment (v : ι → d → ℂ) (a : ℝ) (ha : 0 ≤ a) (ha' : a < 1)
    (hgram : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else (a : ℂ)) :
    ∃ M : ι → Matrix d d ℂ, (∀ i, (M i).PosSemidef) ∧
      ((1 : Matrix d d ℂ) - ∑ i, M i).PosSemidef ∧
      ∀ i j, (star (v i) ⬝ᵥ M j *ᵥ v i).re = if i = j then 1 - a else 0 := by
  let V : Matrix d ι ℂ := fun x i => v i x
  let t : ℝ := 1 - a
  let J : Matrix ι ι ℂ := vecMulVec (fun _ => 1) (star (fun _ => 1))
  have hG : Vᴴ * V = (t : ℂ) • (1 : Matrix ι ι ℂ) + (a : ℂ) • J := by
    ext i j
    change (star (v i) ⬝ᵥ v j) = _
    rw [hgram]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one, t, J, vecMulVec_apply, Pi.star_apply,
      star_one, mul_one]
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have hJ : ((a : ℂ) • J).PosSemidef :=
    (posSemidef_vecMulVec_self_star (fun _ : ι => (1 : ℂ))).smul (by exact_mod_cast ha)
  have ht : 0 < t := sub_pos.mpr ha'
  have htI : ((t : ℂ) • (1 : Matrix ι ι ℂ)).PosDef := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    exact Matrix.PosDef.diagonal (fun _ => by simpa using (show (0 : ℂ) < (t : ℂ) by exact_mod_cast ht))
  refine unambiguous_of_gram_gap v t ht.le ?_ ?_
  · change (Vᴴ * V).PosDef
    rw [hG]
    exact htI.add_posSemidef hJ
  · change (Vᴴ * V - (t : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef
    rw [hG, add_sub_cancel_left]
    exact hJ

end DickeUnambiguous
