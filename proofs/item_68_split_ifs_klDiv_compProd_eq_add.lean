/-
  Yanasse B_reprove: item_id=68
  Schema: split_ifs (arity=0, has_with=True, uses_lemma=False)
  Source: paretoPDFReal_nonneg (Mathlib.Probability.Distributions.Pareto)
  Target: klDiv_compProd_eq_add (Mathlib.InformationTheory.KullbackLeibler.ChainRule)

  STATUS: CLOSED

  The source theorem proves nonnegativity of the Pareto PDF by unfolding
  the piecewise definition and using `split_ifs with h` to handle each branch.

  Semantic adaptation: `klDiv` is defined with an if-then-else (checking
  absolute continuity ∧ integrability). After rewriting with `klDiv_def`
  to expose this structure in the chain rule theorem `klDiv_compProd_eq_add`,
  `split_ifs` decomposes the proof into 8 cases: the substantive "good case"
  where all conditions hold plus 7 edge cases. The 7 edge cases close by
  contradiction (conditions are logically linked) or infinity arithmetic.
  The substantive case uses the integral chain rule.

  NOTE: The top-1 QAP-matched target was `integral_llr_compProd_eq_add`,
  but that theorem has no if-then-else (it assumes AC + integrability).
  The actual `split_ifs` transfer targets the OUTER theorem
  `klDiv_compProd_eq_add` which wraps it and DOES have if-then-else via `klDiv`.
  This is a semantically meaningful adaptation: the source's `split_ifs`
  handles piecewise PDFs; here it handles the piecewise definition of `klDiv`.
-/
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

open Real MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {mu nu : Measure X} {kappa eta : Kernel X Y}
  [IsFiniteMeasure mu] [IsFiniteMeasure nu] [IsMarkovKernel kappa] [IsMarkovKernel eta]

/-- Chain rule for KL divergence, proved using `split_ifs` (transferred from
Probability's pattern for piecewise-defined functions).

`klDiv` is defined as `if (μ ≪ ν ∧ Integrable (llr μ ν) μ) then ofReal(...) else ⊤`.
After exposing all three `klDiv` instances via `klDiv_def`, `split_ifs` decomposes
the proof into 8 cases on the truth values of the three conditions.

Of these 8 cases:
- 4 are contradictory (if the compound measure is AC+integrable, so are the
  marginal and conditional; and vice versa)
- 3 close by ENNReal infinity arithmetic (⊤ + x = ⊤, x + ⊤ = ⊤, ⊤ + ⊤ = ⊤)
- 1 is the substantive case where all conditions hold, requiring the integral
  chain rule `integral_llr_compProd_eq_add` plus measure arithmetic -/
theorem klDiv_compProd_eq_add_split_ifs :
    klDiv (mu ⊗ₘ kappa) (nu ⊗ₘ eta) = klDiv mu nu + klDiv (mu ⊗ₘ kappa) (mu ⊗ₘ eta) := by
  -- Expose the if-then-else structure of klDiv
  rw [klDiv_def, klDiv_def, klDiv_def]
  -- Case-split on all three conditions (transferred from Probability's split_ifs pattern)
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  -- Case 1: All conditions hold — the substantive mathematical case
  · rw [← ENNReal.ofReal_add
      (integral_llr_add_sub_measure_univ_nonneg h2.1 h2.2)
      (integral_llr_add_sub_measure_univ_nonneg h3.1 h3.2)]
    congr 1
    have := integral_llr_compProd_eq_add h1.1 h1.2
    simp only [measureReal_def, Measure.compProd_apply_univ]
    linarith
  -- Case 2: Compound OK, marginal OK, conditional fails — contradictory
  · exfalso; apply h3
    exact ⟨(Measure.absolutelyContinuous_compProd_iff.mp h1.1).2,
           ((integrable_llr_compProd_iff h1.1).mp h1.2).2⟩
  -- Case 3: Compound OK, marginal fails — contradictory
  · exfalso; apply h2
    exact ⟨(Measure.absolutelyContinuous_compProd_iff.mp h1.1).1,
           integrable_llr_of_integrable_llr_compProd h1.1 h1.2⟩
  -- Case 4: Compound OK, marginal fails — contradictory (same as 3)
  · exfalso; apply h2
    exact ⟨(Measure.absolutelyContinuous_compProd_iff.mp h1.1).1,
           integrable_llr_of_integrable_llr_compProd h1.1 h1.2⟩
  -- Case 5: Compound fails, marginal+conditional OK — contradictory
  · exfalso; exact h1
      ⟨Measure.absolutelyContinuous_compProd_iff.mpr ⟨h5.1, h6.1⟩,
       (integrable_llr_compProd_iff
         (Measure.absolutelyContinuous_compProd_iff.mpr ⟨h5.1, h6.1⟩)).mpr ⟨h5.2, h6.2⟩⟩
  -- Cases 6-8: At least compound fails, and one other → ⊤ arithmetic
  · simp
  · simp
  · simp
