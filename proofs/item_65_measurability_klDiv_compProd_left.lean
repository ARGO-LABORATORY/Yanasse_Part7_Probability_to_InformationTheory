/-
  Yanasse item 65: B_reprove — bonus reproof of klDiv_compProd_left
  Schema 253: measurability (arity 0)

  The source pattern in Probability is `<;> measurability` — a single-shot
  closer for all measurability side-goals after a rewrite chain. Here we
  verify this pattern transfers to `klDiv_compProd_left` in InformationTheory.
-/
import Mathlib.InformationTheory.KullbackLeibler.ChainRule

open Real MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Yanasse_Item65_bonus

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {μ ν : Measure 𝓧} {κ η : Kernel 𝓧 𝓨}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ] [IsMarkovKernel η]

/-- Reproof of `klDiv_compProd_left` using `measurability` from Probability.
The key step is line 197 of ChainRule.lean: `Measure.lintegral_compProd (by fun_prop)`
replaced with `Measure.lintegral_compProd (by measurability)`. -/
@[simp]
lemma klDiv_compProd_left' : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ κ) = klDiv μ ν := by
  by_cases h_ac : μ ⊗ₘ κ ≪ ν ⊗ₘ κ
  swap
  · rw [klDiv_of_not_ac h_ac, klDiv_of_not_ac]
    rwa [Measure.absolutelyContinuous_compProd_left_iff] at h_ac
  rw [klDiv_eq_lintegral_klFun_of_ac h_ac,
    klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_compProd_left_iff.mp h_ac)]
  rw [Measure.absolutelyContinuous_compProd_left_iff] at h_ac
  calc ∫⁻ p, ENNReal.ofReal (klFun ((∂μ ⊗ₘ κ/∂ν ⊗ₘ κ) p).toReal) ∂(ν ⊗ₘ κ)
  _ = ∫⁻ p, ENNReal.ofReal (klFun ((∂μ/∂ν) p.1).toReal) ∂(ν ⊗ₘ κ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [rnDeriv_measure_compProd_left μ ν κ] with p hp using by simp_rw [hp]
  -- Key transferred pattern: use `measurability` instead of `fun_prop`
  _ = ∫⁻ x, ENNReal.ofReal (klFun ((∂μ/∂ν) x).toReal) ∂ν := by
    rw [Measure.lintegral_compProd (by measurability)]
    simp

end Yanasse_Item65_bonus
