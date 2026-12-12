import DickeUnambiguousOptimum
import DickeOrdinaryOptimum

open Matrix DickeFiringGram DickeOrdinary DickeUnambiguous
open scoped ComplexOrder

namespace DickeBridge

theorem frozen_positive_iff {d : Type*} [Fintype d] (A : Matrix d d ℂ) :
    ((∀ x y, A x y = star (A y x)) ∧
      (∀ v : d → ℂ, 0 ≤ (star v ⬝ᵥ A *ᵥ v).re)) ↔ A.PosSemidef := by
  constructor
  · rintro ⟨h, hn⟩
    exact posSemidef_of_frozen h hn
  · intro h
    exact ⟨fun x y => (h.isHermitian.apply x y).symm,
      fun v => (RCLike.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1⟩

theorem continuous_success {n : ℕ} (θ : ℝ) (φ : (Fin n → Bool) → ℂ) :
    Continuous (success θ φ) := by
  unfold success
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

def MinimumErrorPrior : Prop :=
  ∀ (n : ℕ) (hn : 3 ≤ n) (θ : ℝ),
    ((0 < θ ∧ θ ≤ threshold n) ∨ (Real.pi - threshold n ≤ θ ∧ θ < Real.pi)) →
    let a : Fin n := ⟨0, Nat.zero_lt_of_lt hn⟩
    let b : Fin n := ⟨1, Nat.lt_of_add_left_lt hn⟩
    ∀ l : ℕ, l ≤ n → (∀ k, k ≤ n → layerRatio θ a b l ≤ layerRatio θ a b k) →
      ∀ φ : (Fin n → Bool) → ℂ,
        (∀ x, Complex.normSq (φ x) = if weight x = l then 1 / (n.choose l : ℝ) else 0) →
        ∀ ψ : (Fin n → Bool) → ℂ, (∑ x, Complex.normSq (ψ x) = 1) →
          ∀ M, Complete M → ∃ N, Complete N ∧ success θ ψ M ≤ success θ φ N

end DickeBridge
