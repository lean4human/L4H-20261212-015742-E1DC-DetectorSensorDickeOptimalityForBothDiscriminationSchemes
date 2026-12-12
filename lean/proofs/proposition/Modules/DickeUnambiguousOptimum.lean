import DickeFiringGram
import DickeUnambiguousAttainment
import DickeUnambiguousBound

open Matrix
open scoped ComplexOrder

namespace DickeUnambiguous

open DickeFiringGram

def Unambiguous {n : ℕ} (θ : ℝ) (ψ : (Fin n → Bool) → ℂ)
    (M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  (∀ i, (M i).PosSemidef) ∧
    ((1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) - ∑ k, M k).PosSemidef ∧
    ∀ i j, i ≠ j → (star (fire θ i ψ) ⬝ᵥ M j *ᵥ fire θ i ψ).re = 0

noncomputable def success {n : ℕ} (θ : ℝ) (ψ : (Fin n → Bool) → ℂ)
    (M : Fin n → Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i, (star (fire θ i ψ) ⬝ᵥ M i *ᵥ fire θ i ψ).re

theorem optimal_unambiguous {n l : ℕ} (hn : 3 ≤ n) (hln : l ≤ n) {θ : ℝ}
    (hθ : (0 < θ ∧ θ ≤ threshold n) ∨ (Real.pi - threshold n ≤ θ ∧ θ < Real.pi))
    {a b : Fin n} (hab : a ≠ b)
    (hl : ∀ k, k ≤ n → layerRatio θ a b l ≤ layerRatio θ a b k)
    (φ : (Fin n → Bool) → ℂ) (hφn : ∑ x, Complex.normSq (φ x) = 1)
    (hφ : ∀ x, Complex.normSq (φ x) = if weight x = l then 1 / (n.choose l : ℝ) else 0) :
    ∃ M, Unambiguous θ φ M ∧
      ∀ ψ : (Fin n → Bool) → ℂ, (∑ x, Complex.normSq (ψ x) = 1) →
        ∀ E, Unambiguous θ ψ E → success θ ψ E ≤ success θ φ M := by
  let r := layerRatio θ a b l
  obtain ⟨hr₀, hr₁⟩ := optimal_ratio_range (by omega : 2 ≤ n) hln hθ hab hl
  obtain ⟨M, hM, hR, hprob⟩ :=
    equiOverlap_attainment (fun i => fire θ i φ) r hr₀ hr₁ (overlap_equi θ φ hφn hφ hab)
  use M
  refine ⟨⟨hM, hR, ?_⟩, ?_⟩
  · exact fun i j hij => (hprob i j).trans (ite_eq_right hij)
  intro ψ hψ E hE
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have hN : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  have ht : success θ φ M = 1 - r := by
    simp only [success, hprob, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  rw [ht]
  have hb := mean_success_bound (fun i => fire θ i ψ) E
    (by simpa using (by omega : 1 < n)) (fired_normalized θ ψ hψ) hE.1 hE.2.1 hE.2.2
  simp only [Fintype.card_fin] at hb
  rw [success, one_div, ← div_eq_inv_mul]
  refine hb.trans ?_
  apply sub_le_sub_left
  apply (le_div_iff₀ hN).mpr
  have h := optimal_layer_overlap θ hab hl ψ hψ
  simpa [r, mul_comm] using h

end DickeUnambiguous
