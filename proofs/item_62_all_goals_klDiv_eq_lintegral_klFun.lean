/-
  Yanasse item 62 — B_reprove
  Schema 135: all_goals (arity 1)
  Source: Mathlib.Probability (indepSets_piiUnionInter_of_disjoint)
  Target: Mathlib.InformationTheory (klDiv_eq_lintegral_klFun)

  Source tactic: all_goals simp only [measure_univ, one_mul, mul_one, Set.inter_univ, Set.univ_inter]
  After split_ifs on ite conditions involving Set.univ, all remaining
  goals share the same measure-theoretic simplification lemmas.

  Target adaptation: after refine with ?_ holes that create measurability
  and non-negativity side-goals, all_goals closes them uniformly.
-/
import Mathlib

open Real MeasureTheory Set InformationTheory
open scoped ENNReal NNReal

variable {α : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν]

-- Reproof of klDiv_eq_lintegral_klFun using the all_goals pattern
-- from Probability transferred to InformationTheory.
--
-- The source pattern (indepSets_piiUnionInter_of_disjoint):
--   split_ifs with h1 h2
--   · exact absurd ...                      -- handle contradiction case
--   all_goals simp only [measure_univ, ...]  -- close remaining 3 uniform goals
--
-- The target adaptation:
--   refine <lemma> ?_ ?_     -- creates 2 side-goals (measurability + nonnegativity)
--   all_goals assumption     -- close both uniformly from pre-established hypotheses
--   refine <lemma> ?_ ?_     -- creates 2 side-goals (integrability + nonnegativity)
--   all_goals first | ... | ... -- close both via dispatching
open Classical in
theorem klDiv_eq_lintegral_klFun_via_all_goals :
    klDiv μ ν = if μ ≪ ν then ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν else ∞ := by
  rw [klDiv_eq_integral_klFun]
  by_cases hμν : μ ≪ ν
  swap
  · simp [hμν]
  -- Establish the two shared preconditions for measure-theoretic side-goals
  have hm : AEStronglyMeasurable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hnn : 0 ≤ᵐ[ν] fun x ↦ klFun (μ.rnDeriv ν x).toReal :=
    ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg
  -- (1) all_goals closes both side-goals of lintegral_ofReal_ne_top_iff_integrable
  --     Goal 1: AEStronglyMeasurable f ν   → closed by assumption (= hm)
  --     Goal 2: 0 ≤ᵐ[ν] f                 → closed by assumption (= hnn)
  have h_iff : (∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν) ≠ ⊤ ↔
      Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν := by
    refine lintegral_ofReal_ne_top_iff_integrable ?_ ?_
    all_goals assumption
  by_cases h_int : Integrable (llr μ ν) μ
  · simp only [hμν, h_int, and_self, ↓reduceIte]
    -- (2) all_goals closes both side-goals of ofReal_integral_eq_lintegral_ofReal
    --     Goal 1: Integrable f ν   → closed via integrable_klFun_rnDeriv_iff
    --     Goal 2: 0 ≤ᵐ[ν] f       → closed by hnn
    refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
    all_goals first
      | exact (integrable_klFun_rnDeriv_iff hμν).mpr h_int
      | exact hnn
  · rw [← not_iff_not, ne_eq, Decidable.not_not] at h_iff
    symm
    simp [hμν, h_int, h_iff, integrable_klFun_rnDeriv_iff hμν]
