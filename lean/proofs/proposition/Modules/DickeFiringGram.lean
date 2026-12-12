import Mathlib

open Matrix
open scoped ComplexOrder

namespace DickeFiringGram

noncomputable def phase (θ : ℝ) (b : Bool) : ℂ :=
  Complex.exp ((if b then 1 else -1) * (θ : ℂ) * Complex.I)

noncomputable def fire {n : ℕ} (θ : ℝ) (i : Fin n) (ψ : (Fin n → Bool) → ℂ) :
    (Fin n → Bool) → ℂ := fun x => phase θ (x i) * ψ x

theorem phase_overlap (θ : ℝ) (b c : Bool) :
    (star (phase θ b) * phase θ c).re = if b = c then 1 else Real.cos (2 * θ) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have phase_neg (q : ℂ) (hq : star q = q) : star (q * Complex.I) = -(q * Complex.I) := by
    rw [star_mul, hq, Complex.star_def, Complex.conj_I]
    ring
  change (Complex.exp (star ((if b then 1 else -1) * (θ : ℂ) * Complex.I) +
    (if c then 1 else -1) * (θ : ℂ) * Complex.I)).re = _
  rw [phase_neg _ (by cases b <;> simp)]
  cases b <;> cases c <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, one_mul]
  · rw [show -(-1 * (θ : ℂ) * Complex.I) + -1 * (θ : ℂ) * Complex.I = 0 by ring]
    simp
  · rw [show -(-1 * (θ : ℂ) * Complex.I) + (θ : ℂ) * Complex.I =
        ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  · rw [show -((θ : ℂ) * Complex.I) + -1 * (θ : ℂ) * Complex.I =
        ((-(2 * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  · simp

theorem fired_overlap {n : ℕ} (θ : ℝ) (ψ : (Fin n → Bool) → ℂ) (i j : Fin n) :
    star (fire θ i ψ) ⬝ᵥ fire θ j ψ =
      ∑ x, (Complex.normSq (ψ x) : ℂ) * (star (phase θ (x i)) * phase θ (x j)) := by
  apply Finset.sum_congr rfl
  intro x _
  change star (phase θ (x i) * ψ x) * (phase θ (x j) * ψ x) = _
  rw [star_mul, Complex.normSq_eq_conj_mul_self]
  change _ = (star (ψ x) * ψ x) * _
  ring

theorem fired_overlap_re {n : ℕ} (θ : ℝ) (ψ : (Fin n → Bool) → ℂ) (i j : Fin n) :
    (star (fire θ i ψ) ⬝ᵥ fire θ j ψ).re =
      ∑ x, Complex.normSq (ψ x) * if x i = x j then 1 else Real.cos (2 * θ) := by
  simp only [fired_overlap, Complex.re_sum, Complex.re_ofReal_mul, phase_overlap]

theorem fired_normalized {n : ℕ} (θ : ℝ) (ψ : (Fin n → Bool) → ℂ)
    (hψ : ∑ x, Complex.normSq (ψ x) = 1) (i : Fin n) :
    star (fire θ i ψ) ⬝ᵥ fire θ i ψ = 1 := by
  have hr : (star (fire θ i ψ) ⬝ᵥ fire θ i ψ).re = 1 := by
    simpa [hψ] using fired_overlap_re θ ψ i i
  have hs := (RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg (fire θ i ψ))).2
  exact Complex.ext hr (by simpa using hs)

def weight {n : ℕ} (x : Fin n → Bool) := (Finset.univ.filter fun i => x i = true).card

theorem weight_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) :
    weight (x ∘ σ) = weight x := by
  apply Finset.card_equiv σ
  simp

theorem overlap_perm {n : ℕ} (θ : ℝ) (φ : (Fin n → Bool) → ℂ) (l : ℕ)
    (hl : ∀ x, Complex.normSq (φ x) = if weight x = l then 1 / (n.choose l : ℝ) else 0)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    star (fire θ (σ i) φ) ⬝ᵥ fire θ (σ j) φ =
      star (fire θ i φ) ⬝ᵥ fire θ j φ := by
  simp only [fired_overlap]
  let e := Equiv.arrowCongr σ (Equiv.refl Bool)
  let f (x : Fin n → Bool) :=
    (Complex.normSq (φ x) : ℂ) * (star (phase θ (x (σ i))) * phase θ (x (σ j)))
  change (∑ x, f x) = _
  rw [← Equiv.sum_comp e f]
  apply Finset.sum_congr rfl
  intro x _
  have hw : weight (e x) = weight x := weight_comp_perm σ.symm x
  simp [f, e, hl, hw]

theorem overlap_real {n : ℕ} (θ : ℝ) (φ : (Fin n → Bool) → ℂ) (l : ℕ)
    (hl : ∀ x, Complex.normSq (φ x) = if weight x = l then 1 / (n.choose l : ℝ) else 0)
    (i j : Fin n) :
    (star (fire θ i φ) ⬝ᵥ fire θ j φ).im = 0 := by
  have h := overlap_perm θ φ l hl (Equiv.swap i j) i j
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right, star_dotProduct] at h
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem exists_pair_perm {α : Type*} [DecidableEq α] {i j a b : α}
    (hij : i ≠ j) (hab : a ≠ b) : ∃ σ : Equiv.Perm α, σ i = a ∧ σ j = b := by
  let e := Equiv.swap i a
  have hei : e i = a := Equiv.swap_apply_left i a
  have hea : e j ≠ a := fun h => hij (e.injective (hei.trans h.symm))
  let f := Equiv.swap (e j) b
  refine ⟨e.trans f, ?_, ?_⟩
  · change f (e i) = a
    rw [hei]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hea) hab
  · exact Equiv.swap_apply_left (e j) b

theorem overlap_constant {n : ℕ} (θ : ℝ) (φ : (Fin n → Bool) → ℂ) (l : ℕ)
    (hl : ∀ x, Complex.normSq (φ x) = if weight x = l then 1 / (n.choose l : ℝ) else 0)
    {i j a b : Fin n} (hij : i ≠ j) (hab : a ≠ b) :
    star (fire θ i φ) ⬝ᵥ fire θ j φ = star (fire θ a φ) ⬝ᵥ fire θ b φ := by
  obtain ⟨σ, hi, hj⟩ := exists_pair_perm hij hab
  simpa [hi, hj] using (overlap_perm θ φ l hl σ i j).symm

def layer (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => weight x = k)

noncomputable def layerRatio {n : ℕ} (θ : ℝ) (i j : Fin n) (k : ℕ) :=
  let same := ((layer n k).filter (fun x => x i = x j)).card
  let diff := ((layer n k).filter (fun x => x i ≠ x j)).card
  ((same : ℝ) + Real.cos (2 * θ) * diff) / ((same : ℝ) + diff)

theorem overlap_is_ratio {n : ℕ} (θ : ℝ) (φ : (Fin n → Bool) → ℂ) (l : ℕ)
    (hnorm : ∑ x, Complex.normSq (φ x) = 1)
    (hl : ∀ x, Complex.normSq (φ x) = if weight x = l then 1 / (n.choose l : ℝ) else 0)
    (i j : Fin n) :
    (star (fire θ i φ) ⬝ᵥ fire θ j φ).re = layerRatio θ i j l := by
  have hcard : ((layer n l).card : ℝ) / (n.choose l : ℝ) = 1 := by
    simpa [hl, ← Finset.sum_filter, layer, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      using hnorm
  have heq : ((layer n l).card : ℝ) = (n.choose l : ℝ) := by
    apply (div_eq_one_iff_eq _).mp hcard
    intro hz
    simp [hz] at hcard
  have hcount :=
    Finset.card_filter_add_card_filter_not (s := layer n l) (p := fun x => x i = x j)
  rw [fired_overlap_re]
  simp_rw [hl, ite_mul, zero_mul, ← Finset.sum_filter]
  change (∑ x ∈ layer n l, (1 / (n.choose l : ℝ)) *
    if x i = x j then 1 else Real.cos (2 * θ)) = _
  rw [← Finset.mul_sum]
  have hs :
      (∑ x ∈ layer n l, if x i = x j then (1 : ℝ) else Real.cos (2 * θ)) =
        (((layer n l).filter (fun x => x i = x j)).card : ℝ) +
          Real.cos (2 * θ) * (((layer n l).filter (fun x => x i ≠ x j)).card : ℝ) := by
    rw [Finset.sum_ite]
    simp [mul_comm]
  rw [hs, layerRatio, ← Nat.cast_add, hcount, heq]
  ring

theorem different_pairs {n : ℕ} (x : Fin n → Bool) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, if x i ≠ x j then (1 : ℕ) else 0) =
      2 * weight x * (n - weight x) := by
  have hfalse : (Finset.univ.filter (fun j => x j = false)).card = n - weight x := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j => x j = true)
    simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at h
    change weight x + _ = n at h
    omega
  have hcount (i : Fin n) :
      (∑ j ∈ Finset.univ.erase i, if x i ≠ x j then (1 : ℕ) else 0) =
        if x i then n - weight x else weight x := by
    rw [Finset.sum_erase Finset.univ
      (f := fun j => if x i ≠ x j then (1 : ℕ) else 0) (by simp)]
    rw [← Finset.sum_filter]
    cases hi : x i
    · simp [weight]
    · simp [hfalse]
  simp_rw [hcount]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, Bool.not_eq_true, hfalse]
  change weight x * (n - weight x) + (n - weight x) * weight x = _
  ring

theorem word_overlap_sum {n : ℕ} (c : ℝ) (x : Fin n → Bool) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, if x i = x j then 1 else c) =
      (n : ℝ) * ((n : ℝ) - 1) - (1 - c) * (2 * weight x * (n - weight x) : ℕ) := by
  have h (i j : Fin n) :
      (if x i = x j then 1 else c) = 1 - (1 - c) * (if x i ≠ x j then 1 else 0) := by
    by_cases h : x i = x j <;> simp [h]
  simp_rw [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    Finset.cast_card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, mul_one]
  push_cast [← different_pairs x]
  simp [Finset.sum_const, nsmul_eq_mul]
  ring

theorem competitors_overlap_sum {n : ℕ} (θ : ℝ) (ψ : (Fin n → Bool) → ℂ) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, (star (fire θ i ψ) ⬝ᵥ fire θ j ψ).re) =
      ∑ x, Complex.normSq (ψ x) *
        ((n : ℝ) * ((n : ℝ) - 1) -
          (1 - Real.cos (2 * θ)) * (2 * weight x * (n - weight x) : ℕ)) := by
  simp only [fired_overlap_re]
  calc
    _ = ∑ i, ∑ x, ∑ j ∈ Finset.univ.erase i, Complex.normSq (ψ x) *
          (if x i = x j then 1 else Real.cos (2 * θ)) := by
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ x, ∑ i, ∑ j ∈ Finset.univ.erase i, Complex.normSq (ψ x) *
          (if x i = x j then 1 else Real.cos (2 * θ)) := Finset.sum_comm
    _ = _ := by simp_rw [← Finset.mul_sum, word_overlap_sum]

theorem layer_card (n k : ℕ) : (layer n k).card = n.choose k := by
  let e : (Fin n → Bool) ≃ Finset (Fin n) :=
    { toFun := fun x => Finset.univ.filter fun j => x j = true
      invFun := fun s j => decide (j ∈ s)
      left_inv := by
        intro x
        funext j
        cases h : x j <;> simp [h]
      right_inv := by intro s; ext j; simp }
  have h : (layer n k).card = ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    apply Finset.card_equiv e
    intro x
    rw [layer, Finset.mem_filter, Finset.mem_powersetCard]
    simp only [Finset.mem_univ, Finset.subset_univ, true_and]
    rfl
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem exists_layer_probe {n k : ℕ} (hk : k ≤ n) :
    ∃ φ : (Fin n → Bool) → ℂ, (∑ x, Complex.normSq (φ x) = 1) ∧
      ∀ x, Complex.normSq (φ x) = if weight x = k then 1 / (n.choose k : ℝ) else 0 := by
  let φ (x : Fin n → Bool) : ℂ :=
    if weight x = k then (Real.sqrt (1 / (n.choose k : ℝ)) : ℂ) else 0
  have hφ (x : Fin n → Bool) :
      Complex.normSq (φ x) = if weight x = k then 1 / (n.choose k : ℝ) else 0 := by
    by_cases h : weight x = k
    · simp [φ, h, Complex.normSq_ofReal]
    · simp [φ, h]
  refine ⟨φ, ?_, hφ⟩
  have hpos : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_ne_zero hk)
  simp only [hφ, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change ((layer n k).card : ℝ) * (1 / (n.choose k : ℝ)) = 1
  rw [layer_card]
  field_simp

theorem ratio_times_pairs {n k : ℕ} (hk : k ≤ n) (θ : ℝ) {a b : Fin n} (hab : a ≠ b) :
    (n : ℝ) * ((n : ℝ) - 1) * layerRatio θ a b k =
      (n : ℝ) * ((n : ℝ) - 1) - (1 - Real.cos (2 * θ)) * (2 * k * (n - k) : ℕ) := by
  obtain ⟨φ, hφn, hφ⟩ := exists_layer_probe hk
  have hleft :
      (∑ i, ∑ j ∈ Finset.univ.erase i, (star (fire θ i φ) ⬝ᵥ fire θ j φ).re) =
        (n : ℝ) * ((n : ℝ) - 1) * layerRatio θ a b k := by
    have hc (i j : Fin n) (hj : j ∈ Finset.univ.erase i) :
        (star (fire θ i φ) ⬝ᵥ fire θ j φ).re = layerRatio θ a b k := by
      rw [overlap_constant θ φ k hφ (Finset.mem_erase.mp hj).1.symm hab,
        overlap_is_ratio θ φ k hφn hφ]
    calc
      _ = ∑ i : Fin n, ∑ _j ∈ Finset.univ.erase i, layerRatio θ a b k :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (hc i))
      _ = _ := by
        simp_rw [Finset.sum_const, nsmul_eq_mul, Finset.cast_card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
  rw [← hleft, competitors_overlap_sum]
  calc
    _ = ∑ x, Complex.normSq (φ x) *
        ((n : ℝ) * ((n : ℝ) - 1) - (1 - Real.cos (2 * θ)) * (2 * k * (n - k) : ℕ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : weight x = k
      · simp [hx]
      · simp [hφ x, hx]
    _ = _ := by rw [← Finset.sum_mul, hφn, one_mul]

theorem optimal_layer_overlap {n l : ℕ} (θ : ℝ) {a b : Fin n} (hab : a ≠ b)
    (hl : ∀ k, k ≤ n → layerRatio θ a b l ≤ layerRatio θ a b k)
    (ψ : (Fin n → Bool) → ℂ) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    (n : ℝ) * ((n : ℝ) - 1) * layerRatio θ a b l ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, (star (fire θ i ψ) ⬝ᵥ fire θ j ψ).re := by
  have hn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    cases n with
    | zero => simp
    | succ n => simp; positivity
  have hw (x : Fin n → Bool) : weight x ≤ n := card_finset_fin_le _
  rw [competitors_overlap_sum]
  simp_rw [← ratio_times_pairs (hw _) θ hab]
  calc
    _ = ∑ x, Complex.normSq (ψ x) * ((n : ℝ) * ((n : ℝ) - 1) * layerRatio θ a b l) := by
      rw [← Finset.sum_mul, hψ, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl _ (hw x)) hn) (Complex.normSq_nonneg _)

noncomputable def threshold (n : ℕ) : ℝ :=
  let q : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  Real.arccos (-((q - 1) / q)) / 2

theorem threshold_cos {n : ℕ} (hn : 2 ≤ n) {θ : ℝ}
    (hθ : (0 < θ ∧ θ ≤ threshold n) ∨ (Real.pi - threshold n ≤ θ ∧ θ < Real.pi)) :
    let q : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
    0 < θ ∧ θ < Real.pi ∧ -(q - 1) / q ≤ Real.cos (2 * θ) := by
  let q : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  have hq : 1 ≤ q := by dsimp [q]; exact_mod_cast (by omega : 1 ≤ (n + 1) / 2)
  have hqp : 0 < q := by linarith
  have hT : threshold n ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (Real.arccos_le_pi _) (by norm_num)
  have cosine (x : ℝ) (hx : 0 ≤ x) (hxT : x ≤ threshold n) :
      -(q - 1) / q ≤ Real.cos (2 * x) := by
    rw [← Real.cos_arccos
      ((le_div_iff₀ hqp).2 (by linarith : (-1 : ℝ) * q ≤ -(q - 1)))
      ((div_le_iff₀ hqp).2 (by linarith : -(q - 1) ≤ (1 : ℝ) * q))]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Real.arccos_le_pi _)
    change x ≤ Real.arccos (-((q - 1) / q)) / 2 at hxT
    rw [neg_div]
    linarith
  rcases hθ with h | h
  · exact ⟨h.1, by linarith [Real.pi_pos, h.2], cosine θ h.1.le h.2⟩
  · refine ⟨by linarith [Real.pi_pos, h.1], h.2, ?_⟩
    have hc := cosine (Real.pi - θ) (by linarith [h.2]) (by linarith [h.1])
    rw [show 2 * (Real.pi - θ) = 2 * Real.pi - 2 * θ by ring, Real.cos_two_pi_sub] at hc
    exact hc

theorem pair_bound_at_balance (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) :
    let q : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
    ((2 * k * (n - k) : ℕ) : ℝ) * (2 * q - 1) ≤ q * ((n : ℝ) * ((n : ℝ) - 1)) := by
  let qn := (n + 1) / 2
  let pn := n / 2
  let q : ℝ := qn
  let p : ℝ := pn
  change _ * (2 * q - 1) ≤ q * _
  have hq : 1 ≤ q := by dsimp [q, qn]; exact_mod_cast (by omega : 1 ≤ (n + 1) / 2)
  have hsum : p + q = n := by
    dsimp [p, q, pn, qn]
    exact_mod_cast (by omega : n / 2 + (n + 1) / 2 = n)
  have hbound : (k : ℝ) * ((n : ℝ) - k) ≤ p * q := by
    have hk' : k ≤ pn ∨ qn ≤ k := by
      dsimp [pn, qn]
      omega
    have hpq : p ≤ q := by
      dsimp [p, q, pn, qn]
      exact_mod_cast (by omega : n / 2 ≤ (n + 1) / 2)
    have hh : 0 ≤ ((k : ℝ) - p) * ((k : ℝ) - q) := by
      rcases hk' with h | h
      · have h' : (k : ℝ) ≤ p := by dsimp [p]; exact_mod_cast h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h' : q ≤ (k : ℝ) := by dsimp [q]; exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    rw [← hsum]
    nlinarith only [hh]
  have hidentity : 2 * (p * q) * (2 * q - 1) = q * ((n : ℝ) * ((n : ℝ) - 1)) := by
    have h : n = 2 * pn ∧ pn = qn ∨ n = 2 * qn - 1 ∧ qn = pn + 1 := by
      dsimp [pn, qn]
      omega
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have h₁' : (n : ℝ) = 2 * p := by dsimp [p]; exact_mod_cast h₁
      have h₂' : p = q := by dsimp [p, q]; exact_mod_cast h₂
      rw [h₁', h₂']
      ring
    · have hp' : q = p + 1 := by dsimp [p, q]; exact_mod_cast h₂
      have hn' : (n : ℝ) = 2 * q - 1 := by linarith
      rw [hn', show p = q - 1 by linarith]
      ring
  push_cast [Nat.cast_sub hk]
  calc
    _ ≤ 2 * (p * q) * (2 * q - 1) := by
      rw [mul_assoc 2]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbound (by norm_num)) (by linarith)
    _ = _ := hidentity

theorem optimal_ratio_range {n l : ℕ} (hn : 2 ≤ n) (hln : l ≤ n) {θ : ℝ}
    (hθ : (0 < θ ∧ θ ≤ threshold n) ∨ (Real.pi - threshold n ≤ θ ∧ θ < Real.pi))
    {a b : Fin n} (hab : a ≠ b)
    (hl : ∀ k, k ≤ n → layerRatio θ a b l ≤ layerRatio θ a b k) :
    0 ≤ layerRatio θ a b l ∧ layerRatio θ a b l < 1 := by
  let q : ℝ := (((n + 1) / 2 : ℕ) : ℝ)
  let N : ℝ := (n : ℝ) * ((n : ℝ) - 1)
  let B : ℝ := ((2 * l * (n - l) : ℕ) : ℝ)
  let c := Real.cos (2 * θ)
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hN : 0 < N := mul_pos (by linarith) (by linarith)
  have hqp : 0 < q := by
    dsimp [q]
    exact_mod_cast (by omega : 0 < (n + 1) / 2)
  obtain ⟨hθ₀, hθπ, hc⟩ := threshold_cos hn hθ
  change -(q - 1) / q ≤ c at hc
  have hb := pair_bound_at_balance n l hn hln
  change B * (2 * q - 1) ≤ q * N at hb
  have hcp : (1 - c) * q ≤ 2 * q - 1 := by
    have h := (div_le_iff₀ hqp).mp hc
    nlinarith only [h]
  have hmul := mul_le_mul_of_nonneg_right hcp (by dsimp [B]; positivity : 0 ≤ B)
  have hr : (1 - c) * B ≤ N := by
    apply (mul_le_mul_iff_right₀ hqp).mp
    nlinarith only [hmul, hb]
  constructor
  · apply (mul_le_mul_iff_right₀ hN).mp
    have hs := ratio_times_pairs hln θ hab
    change N * layerRatio θ a b l = N - (1 - c) * B at hs
    linarith only [hs, hr]
  · apply lt_of_le_of_lt (hl 1 (by omega))
    apply (mul_lt_mul_iff_right₀ hN).mp
    have h1 := ratio_times_pairs (by omega : 1 ≤ n) θ hab
    change N * layerRatio θ a b 1 = N - (1 - c) * ((2 * 1 * (n - 1) : ℕ) : ℝ) at h1
    have hc1 : c < 1 := by
      dsimp [c]
      rw [Real.cos_two_mul_eq_one_sub]
      nlinarith [Real.sin_pos_of_pos_of_lt_pi hθ₀ hθπ]
    have hB : 0 < ((2 * 1 * (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 * 1 * (n - 1) by omega)
    have hh := mul_pos (sub_pos.mpr hc1) hB
    linarith only [h1, hh]

theorem overlap_equi {n l : ℕ} (θ : ℝ) (φ : (Fin n → Bool) → ℂ)
    (hnorm : ∑ x, Complex.normSq (φ x) = 1)
    (hl : ∀ x, Complex.normSq (φ x) = if weight x = l then 1 / (n.choose l : ℝ) else 0)
    {a b : Fin n} (hab : a ≠ b) (i j : Fin n) :
    star (fire θ i φ) ⬝ᵥ fire θ j φ =
      if i = j then 1 else (layerRatio θ a b l : ℂ) := by
  by_cases hij : i = j
  · subst j
    simpa using fired_normalized θ φ hnorm i
  · rw [ite_eq_right hij, overlap_constant θ φ l hl hij hab]
    exact Complex.ext (overlap_is_ratio θ φ l hnorm hl a b) (by simpa using overlap_real θ φ l hl a b)

end DickeFiringGram
