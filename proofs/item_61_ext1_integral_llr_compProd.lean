import Mathlib

open Real MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Ext1Transfer

variable {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {mu nu : Measure X} {kappa eta : Kernel X Y}
  [IsFiniteMeasure mu] [IsFiniteMeasure nu] [IsMarkovKernel kappa] [IsMarkovKernel eta]

/-- Alternative proof of `integral_llr_compProd_eq_add` using `ext1` (schema 95:
`ext1 <var>`, arity 1) transferred from `Mathlib.Probability.Process.Stopping`.

In the source area, `ext1 ω` reduces set equalities point-by-point in σ-algebra
constructions for stopping times. Here we use `ext1 a` to reduce a function equality
to a pointwise statement: after marginalizing the product-measure integral, we need
to show the integrand `∫ y, log ((∂μ/∂ν) a).toReal ∂(κ a)` equals `llr μ ν a` at
each point `a`. The `ext1` tactic applies `funext` to introduce the variable. -/
theorem integral_llr_compProd_eq_add' (h_ac : mu ⊗ₘ kappa ≪ nu ⊗ₘ eta)
    (h_int : Integrable (llr (mu ⊗ₘ kappa) (nu ⊗ₘ eta)) (mu ⊗ₘ kappa)) :
    ∫ p, llr (mu ⊗ₘ kappa) (nu ⊗ₘ eta) p ∂mu ⊗ₘ kappa =
      ∫ a, llr mu nu a ∂mu + ∫ p, llr (mu ⊗ₘ kappa) (mu ⊗ₘ eta) p ∂(mu ⊗ₘ kappa) := by
  have ⟨h_ac_mn, h_ac_kh⟩ := Measure.absolutelyContinuous_compProd_iff.mp h_ac
  have ⟨h_int_mn, h_int_kh⟩ := (integrable_llr_compProd_iff h_ac).mp h_int
  have h_int1 : Integrable (fun p => log ((∂mu/∂nu) p.1).toReal) (mu ⊗ₘ kappa) := by
    rw [Measure.integrable_compProd_iff]
    · simp only [ne_eq, enorm_ne_top, not_false_eq_true, integrable_const_enorm,
        Filter.eventually_true, integral_const, probReal_univ, smul_eq_mul, one_mul, true_and]
      rwa [← integrable_norm_iff (by fun_prop)] at h_int_mn
    · exact StronglyMeasurable.aestronglyMeasurable (by fun_prop)
  calc ∫ p, llr (mu ⊗ₘ kappa) (nu ⊗ₘ eta) p ∂mu ⊗ₘ kappa
  _ = ∫ p, ((∂(mu ⊗ₘ kappa)/∂(nu ⊗ₘ eta)) p).toReal *
        log ((∂(mu ⊗ₘ kappa)/∂(nu ⊗ₘ eta)) p).toReal ∂(nu ⊗ₘ eta) := by
    rw [integral_rnDeriv_mul_log h_ac]
  _ = ∫ p, ((∂(mu ⊗ₘ kappa)/∂(nu ⊗ₘ eta)) p).toReal *
      (log ((∂mu/∂nu) p.1).toReal +
        log ((∂(mu ⊗ₘ kappa)/∂(mu ⊗ₘ eta)) p).toReal) ∂(nu ⊗ₘ eta) :=
    integral_congr_ae (rnDeriv_compProd_mul_log_eq_mul_add h_ac_kh)
  _ = ∫ p, (log ((∂mu/∂nu) p.1).toReal +
        log ((∂(mu ⊗ₘ kappa)/∂(mu ⊗ₘ eta)) p).toReal) ∂(mu ⊗ₘ kappa) :=
    integral_rnDeriv_smul h_ac
  _ = ∫ p, log ((∂mu/∂nu) p.1).toReal ∂(mu ⊗ₘ kappa) +
      ∫ p, log ((∂(mu ⊗ₘ kappa)/∂(mu ⊗ₘ eta)) p).toReal ∂(mu ⊗ₘ kappa) := by
    rw [integral_add h_int1]; exact h_int_kh.ofReal
  -- *** Transferred schema: `ext1 a` from Probability ***
  -- Source: measurableSpace_min uses `ext1 ω` to reduce set equalities point-by-point
  -- Here: after marginalizing the product integral, `ext1 a` reduces the function
  -- equality (integrands) to a pointwise statement at each `a`.
  _ = ∫ a, llr mu nu a ∂mu +
      ∫ p, llr (mu ⊗ₘ kappa) (mu ⊗ₘ eta) p ∂(mu ⊗ₘ kappa) := by
    congr 1
    rw [Measure.integral_compProd h_int1]
    -- Goal: ∫ a, (∫ y, log ((∂mu/∂nu) a).toReal ∂(kappa a)) ∂mu = ∫ a, llr mu nu a ∂mu
    -- We prove the integrands are equal as functions using ext1
    have h_eq : (fun a => ∫ y, log ((∂mu/∂nu) a).toReal ∂(kappa a)) = fun a => llr mu nu a := by
      ext1 a    -- ← transferred schema: pointwise reduction via extensionality
      simp [llr]
    rw [h_eq]

end Ext1Transfer
