# Yanasse Part 7: Probability Theory &rarr; Information Theory

New Lean 4 proofs in information theory (KL divergence, coding theory), discovered by transferring tactic invocation patterns from Probability Theory via GPU-accelerated relational analogy matching.

> **Method.** GPU-accelerated NP-hard relational analogy (Deep Vision, running on a MacBook Air via Apple MPS) identifies structurally similar proof states across 217,133 Mathlib-extracted entries; an AI reasoning agent semantically adapts the source tactic pattern to the target theorem. The matching engine is entirely domain-independent.

## Repository contents

| File | Description |
|------|-------------|
| `yanasse_part7.tex` | Paper (LaTeX source) |
| `yanasse_part7.pdf` | Compiled paper |
| `proofs/item_60_congr_with_integral_llr_compProd.lean` | New proof: `congr with` schema &rarr; pointwise integral reduction on KL divergence chain rule (genuine) |
| `proofs/item_61_ext1_integral_llr_compProd.lean` | New proof: `ext1` schema &rarr; function extensionality for integrand equality on chain rule (genuine) |
| `proofs/item_62_all_goals_klDiv_eq_lintegral_klFun.lean` | New proof: `all_goals` schema &rarr; uniform side-goal dispatch on `klDiv_eq_lintegral_klFun` (structural) |
| `proofs/item_64_any_goals_concatFn_injective.lean` | New proof: `any_goals simp` schema &rarr; batch membership side-condition sweeper on `concatFn_injective` (structural) |
| `proofs/item_65_measurability_integral_llr_compProd.lean` | New proof: `measurability` schema &rarr; replaces `fun_prop` in chain rule proof (horizontal automation) |
| `proofs/item_65_measurability_klDiv_compProd_left.lean` | New proof: `measurability` schema &rarr; replaces `fun_prop` in `klDiv_compProd_left` (horizontal automation) |
| `proofs/item_66_by_cases_concatFn_injective.lean` | New proof: `by_cases` schema &rarr; vacuity guard on zero-length tuples in `concatFn_injective` (structural) |
| `proofs/item_67_congrm_integral_llr_compProd.lean` | New proof: `congrm` schema &rarr; two-level pattern-matching congruence on chain rule (**first success after 6 failures**) |
| `proofs/item_68_split_ifs_klDiv_compProd_eq_add.lean` | New proof: `split_ifs` schema &rarr; 8-way case decomposition of piecewise `klDiv` chain rule (genuine) |
| `proofs/item_69_push_neg_epsilon_not_mem.lean` | New proof: `push_neg` schema &rarr; negation normalization on `epsilon_not_mem` (structural) |

## Results

**9 new Lean-verified proofs from 9 successful schema transfers out of 10 attempts (90% schema success rate &mdash; highest in the series).** Zero `sorry` declarations. The proofs target 5 distinct theorems in Information Theory:

- **`integral_llr_compProd_eq_add`** (KullbackLeibler.ChainRule): integral chain rule for log-likelihood ratios of product measures &mdash; 5 different proofs from 5 different schemas.
- **`klDiv_compProd_eq_add`** (KullbackLeibler.ChainRule): KL divergence chain rule for composition-product measures.
- **`klDiv_eq_lintegral_klFun`** (KullbackLeibler.Basic): representation of KL divergence as a Lebesgue integral.
- **`concatFn_injective_of_uniquelyDecodable`** (Coding.KraftMcMillan): codeword concatenation is injective for uniquely decodable codes.
- **`epsilon_not_mem`** (Coding.UniquelyDecodable): the empty string is not in a uniquely decodable code.

| Item | Source schema | Target theorem | Adaptation |
|------|--------------|----------------|------------|
| 60 | `congr with a` | `integral_llr_compProd_eq_add` | Pointwise integral reduction after marginalizing product-measure integral; genuine technique |
| 61 | `ext1 a` | `integral_llr_compProd_eq_add` | Function extensionality producing named intermediate lemma `h_eq`; genuine technique |
| 62 | `all_goals assumption` | `klDiv_eq_lintegral_klFun` | Uniform dispatch of measurability + nonnegativity side-goals; structural |
| 63 | `lift` | `integrable_llr_compProd_iff` | **Partial** &mdash; type-API mismatch: InformationTheory routes through `.toReal` not `lift` |
| 64 | `any_goals simp` | `concatFn_injective` | Batch-close list membership side-conditions; structural |
| 65 | `measurability` | `integral_llr_compProd_eq_add` | Replaces `fun_prop` &mdash; both areas share the same `@[measurability]` lemma database; horizontal automation |
| 66 | `by_cases hr : r = 0` | `concatFn_injective` | Vacuity guard for zero-length tuples; structural-optional |
| 67 | `congrm ∫ a, ?_ ∂_` | `integral_llr_compProd_eq_add` | Two-level pattern-matching congruence drill; **first success for `congrm` in 7 pairs** |
| 68 | `split_ifs` | `klDiv_compProd_eq_add` | 8-way case decomposition of three piecewise `klDiv` definitions; genuine technique |
| 69 | `push_neg` | `epsilon_not_mem` | Contrapositive + negation normalization through 5-layer quantifier nesting; structural |

## Key findings

### Convergence-point phenomenon

5 of 10 schemas independently select the same target theorem (`integral_llr_compProd_eq_add`), each producing a different proof articulation. This is the positive counterpart to Part 6's degenerate-attractor phenomenon: the convergence reflects genuine structural affinity between source and target, not a QAP normalization artifact.

### First success for `congrm`

Schema 312 (`congrm`, pattern-matching congruence) failed in all 6 prior target areas. Information Theory is the first target where it succeeds, because both areas share integral-over-product-measure expressions with shared outer structure and differing inner bodies &mdash; the expression shape that `congrm` is designed for.

### Infrastructure proximity amplifies transfer

The 90% success rate confirms that shared mathematical infrastructure is the dominant factor. Both areas import and use the same `MeasureTheory` substrate: Radon-Nikodym derivatives, product measures, Bochner integrals, Markov kernels.

## Cumulative series results (Parts 1-7)

| Pair | Successes / Attempts | Rate |
|------|---------------------|------|
| Prob &rarr; RepresentationTheory (Part 1) | 4/10 | 40% |
| Prob &rarr; SetTheory (Part 2) | 4/10 | 40% |
| Prob &rarr; Condensed (Part 3) | 2/10 | 20% |
| Prob &rarr; FieldTheory (Part 4) | 4/10 | 40% |
| Prob &rarr; Dynamics (Part 5) | 4/10 | 40% |
| Prob &rarr; ModelTheory (Part 6) | 5/10 | 50% |
| Prob &rarr; InformationTheory (Part 7) | 9/10 | 90% |
| **Total** | **32/70** | **46%** |

34 Lean-verified new proofs across at least 15 distinct theorems in 7 areas of mathematics.

## Citation

```
Linhares, A. "Yanasse: Finding New Proofs from Deep Vision's Analogies --- Part 7:
Probability Theory → Information Theory," Argolab.org Report for Dissemination, 2026.
```

## License

MIT
