import Mathlib

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace DickeOrdinary

variable {h ι : Type*} [Fintype h] [DecidableEq h] [Fintype ι] [DecidableEq ι]

def Complete (M : ι → Matrix h h ℂ) : Prop :=
  (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1

omit [Fintype h] in
theorem effect_le_one {M : ι → Matrix h h ℂ} (hm : Complete M) (i : ι) :
    M i ≤ 1 := by
  have heq : (1 : Matrix h h ℂ) - M i = ∑ j ∈ Finset.univ.erase i, M j := by
    rw [← hm.2, ← Finset.sum_erase_add _ M (Finset.mem_univ i), add_sub_cancel_right]
  rw [Matrix.le_iff, heq]
  exact Matrix.posSemidef_sum _ (fun j _ => hm.1 j)

theorem complete_isCompact : IsCompact {M : ι → Matrix h h ℂ | Complete M} := by
  let : ProperSpace (Matrix h h ℂ) := FiniteDimensional.proper ℂ _
  have hcompact : IsCompact {M : ι → Matrix h h ℂ | ∀ i, M i ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  apply hcompact.of_isClosed_subset
  · have heq :
        {M : ι → Matrix h h ℂ | Complete M} =
          (⋂ i : ι, (fun M : ι → Matrix h h ℂ => M i) ⁻¹' {A | A.PosSemidef}) ∩
            {M | ∑ i, M i = 1} := by
      ext M
      simp [Complete]
    rw [heq]
    refine (isClosed_iInter fun i => Matrix.posSemidef_is_closed.preimage (continuous_apply i)).inter ?_
    exact isClosed_eq (by fun_prop) continuous_const
  · intro M hm i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ (Matrix.nonneg_iff_posSemidef.mpr (hm.1 i))).mpr
      (effect_le_one hm i)

theorem max_complete [Nonempty ι] (objective : (ι → Matrix h h ℂ) → ℝ)
    (hc : Continuous objective) :
    ∃ M, Complete M ∧ ∀ E, Complete E → objective E ≤ objective M := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hn : Set.Nonempty {M : ι → Matrix h h ℂ | Complete M} := by
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    constructor
    · intro j
      change (if j = i then (1 : Matrix h h ℂ) else 0).PosSemidef
      by_cases hj : j = i
      · rw [ite_eq_left hj]
        exact Matrix.PosSemidef.one
      · rw [ite_eq_right hj]
        exact Matrix.PosSemidef.zero
    · simp
  obtain ⟨M, hm, hmax⟩ := complete_isCompact.exists_isMaxOn hn hc.continuousOn
  exact ⟨M, hm, fun E he => hmax he⟩

end DickeOrdinary
