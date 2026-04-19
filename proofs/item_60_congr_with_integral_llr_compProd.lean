import Mathlib

open Real MeasureTheory Set ProbabilityTheory InformationTheory
open scoped ENNReal

namespace CongrWithTransfer

variable {X Y : Type*} {mX : MeasurableSpace X} {mY : MeasurableSpace Y}
  {mu nu : Measure X} {kappa eta : Kernel X Y}
  [IsFiniteMeasure mu] [IsFiniteMeasure nu] [IsMarkovKernel kappa] [IsMarkovKernel eta]

/-- Alternative proof of `integral_llr_compProd_eq_add` using `congr with` (schema 138:
`congr` with a `with`-clause) transferred from `Mathlib.Probability.Moments.Covariance`.

In the source area (`covariance_add_left`), `congr with x` reduces an integral equality
to pointwise equality of integrands when both sides share the same measure. Here we apply
the same technique to the chain rule for log-likelihood ratios in information theory.

The original proof's last step uses bare `congr` + `rw` + `simp [llr]`.
This proof uses `congr 1` to split the addition (the second summand closes by definitional
equality), then `rw [Measure.integral_compProd]` to convert the product-measure integral
to a marginal integral, and finally `congr with a` + `simp [llr]` to reduce the remaining
integral equality to a pointwise equality of integrands. -/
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
  -- *** Transferred schema: `congr with a` from Probability ***
  -- Source: covariance_add_left uses `congr with x` to reduce ∫ f = ∫ g to f x = g x
  -- Here: `congr 1` splits the sum, `congr with a` reduces the integral to pointwise
  _ = ∫ a, llr mu nu a ∂mu +
      ∫ p, llr (mu ⊗ₘ kappa) (mu ⊗ₘ eta) p ∂(mu ⊗ₘ kappa) := by
    congr 1
    rw [Measure.integral_compProd h_int1]
    congr with a
    simp [llr]

end CongrWithTransfer
