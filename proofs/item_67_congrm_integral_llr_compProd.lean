import Mathlib

open Real MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal

namespace CongrmTransfer

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}
  {μ ν : Measure 𝓧} {κ η : Kernel 𝓧 𝓨}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ] [IsMarkovKernel η]

/-- Re-proof of `integral_llr_compProd_eq_add` using `congrm` (schema 312)
transferred from `Mathlib.Probability.Kernel.IonescuTulcea.PartialTraj`.

In the source area (`lmarginalPartialTraj_succ`), `congrm ∫⁻ x, f (fun i ↦ ?_) ∂_`
drills into an integral by matching its common outer structure and reducing the
goal to proving the differing inner lambda bodies equal. This is "structural
congruence decomposition" — more precise than bare `congr` because it specifies
exactly which subexpressions match and which need proof.

Here we transfer this technique at two levels:
1. `congrm ?_ + _` — pattern-match on the addition structure, automatically closing
   the second summand by definitional equality (llr unfolds to log ∘ toReal ∘ rnDeriv).
2. `congrm ∫ a, ?_ ∂_` — drill into the marginal integral, reducing it to a
   pointwise integrand equality. This is the direct analog of the source's
   `congrm ∫⁻ x, f (fun i ↦ ?_) ∂_` pattern. -/
theorem integral_llr_compProd_eq_add' (h_ac : μ ⊗ₘ κ ≪ ν ⊗ₘ η)
    (h_int : Integrable (llr (μ ⊗ₘ κ) (ν ⊗ₘ η)) (μ ⊗ₘ κ)) :
    ∫ p, llr (μ ⊗ₘ κ) (ν ⊗ₘ η) p ∂μ ⊗ₘ κ =
      ∫ a, llr μ ν a ∂μ + ∫ p, llr (μ ⊗ₘ κ) (μ ⊗ₘ η) p ∂(μ ⊗ₘ κ) := by
  have ⟨h_ac_μν, h_ac_κη⟩ := Measure.absolutelyContinuous_compProd_iff.mp h_ac
  have ⟨h_int_μν, h_int_κη⟩ := (integrable_llr_compProd_iff h_ac).mp h_int
  have h_int1 : Integrable (fun p => log ((∂μ/∂ν) p.1).toReal) (μ ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff]
    · simp only [ne_eq, enorm_ne_top, not_false_eq_true, integrable_const_enorm,
        Filter.eventually_true, integral_const, probReal_univ, smul_eq_mul, one_mul, true_and]
      rwa [← integrable_norm_iff (by fun_prop)] at h_int_μν
    · exact StronglyMeasurable.aestronglyMeasurable (by fun_prop)
  calc ∫ p, llr (μ ⊗ₘ κ) (ν ⊗ₘ η) p ∂μ ⊗ₘ κ
  _ = ∫ p, ((∂(μ ⊗ₘ κ)/∂(ν ⊗ₘ η)) p).toReal *
        log ((∂(μ ⊗ₘ κ)/∂(ν ⊗ₘ η)) p).toReal ∂(ν ⊗ₘ η) := by
    rw [integral_rnDeriv_mul_log h_ac]
  _ = ∫ p, ((∂(μ ⊗ₘ κ)/∂(ν ⊗ₘ η)) p).toReal *
      (log ((∂μ/∂ν) p.1).toReal +
        log ((∂(μ ⊗ₘ κ)/∂(μ ⊗ₘ η)) p).toReal) ∂(ν ⊗ₘ η) :=
    integral_congr_ae (rnDeriv_compProd_mul_log_eq_mul_add h_ac_κη)
  _ = ∫ p, (log ((∂μ/∂ν) p.1).toReal +
        log ((∂(μ ⊗ₘ κ)/∂(μ ⊗ₘ η)) p).toReal) ∂(μ ⊗ₘ κ) :=
    integral_rnDeriv_smul h_ac
  _ = ∫ p, log ((∂μ/∂ν) p.1).toReal ∂(μ ⊗ₘ κ) +
      ∫ p, log ((∂(μ ⊗ₘ κ)/∂(μ ⊗ₘ η)) p).toReal ∂(μ ⊗ₘ κ) := by
    rw [integral_add h_int1]; exact h_int_κη.ofReal
  -- *** Transferred tactic: congrm (schema 312) from Probability ***
  -- Source: congrm ∫⁻ x, f (fun i ↦ ?_) ∂_ drills into integral body
  -- Here: two-level congrm drill:
  --   Level 1: congrm ?_ + _ closes second summand by defeq
  --   Level 2: congrm ∫ a, ?_ ∂_ drills into marginal integral (source pattern)
  _ = ∫ a, llr μ ν a ∂μ +
      ∫ p, llr (μ ⊗ₘ κ) (μ ⊗ₘ η) p ∂(μ ⊗ₘ κ) := by
    congrm ?_ + _                          -- split addition; second summand by defeq
    rw [Measure.integral_compProd h_int1]  -- marginalize to ∫ a, (∫ y, c ∂κ a) ∂μ
    congrm ∫ a, ?_ ∂_                     -- drill into integral (transferred pattern)
    simp [llr]                             -- unfold llr + probability normalization

end CongrmTransfer
