/-
  Item 66 — B_reprove
  Schema 106: by_cases (arity=4, has_with=false, uses_lemma=false)
  Source: Mathlib.Probability (MB_PRO_7299, MemLp.uniformIntegrable_of_identDistrib_aux)
  Target: Mathlib.InformationTheory (MB_INF_0252, concatFn_injective_of_uniquelyDecodable)

  Transfer: source uses `by_cases hι : Nonempty ι` to guard against vacuous
  index type in probability uniform integrability. Semantically adapted to
  `by_cases hr : r = 0` to guard against vacuous tuple length in the
  concatenation injectivity proof.
-/
import Mathlib
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.InformationTheory.Coding.UniquelyDecodable

open InformationTheory

variable {α : Type*}

/-- Local copy of concatFn (the original is private in KraftMcMillan.lean). -/
private def myConcatFn {S : Finset (List α)} {r : ℕ} (w : Fin r → S) : List α :=
  (List.ofFn (fun i => (w i).val)).flatten

/-- Reproof of concatFn_injective_of_uniquelyDecodable using `by_cases` (Schema 106).

The `by_cases hr : r = 0` is the semantic analog of the source's
`by_cases hι : Nonempty ι` from MemLp.uniformIntegrable_of_identDistrib_aux:
both guard against vacuity of the function domain before proceeding
to the substantive proof. -/
private lemma myConcatFn_injective_of_uniquelyDecodable {S : Finset (List α)}
    (h : UniquelyDecodable (S : Set (List α))) (r : ℕ) :
    Function.Injective (myConcatFn (S := S) (r := r)) := by
  -- Transferred pattern: vacuity guard via by_cases (Schema 106)
  by_cases hr : r = 0
  · -- r = 0: domain Fin 0 → S is subsingleton, injectivity is vacuous
    subst hr
    intro w₁ w₂ _
    funext i
    exact i.elim0
  · -- r > 0: unique decodability gives injectivity of ofFn → flatten
    intro w₁ w₂ hflat
    funext i
    have := List.ofFn_injective (h _ _ (by simp [myConcatFn]) (by simp [myConcatFn]) hflat)
    exact Subtype.ext (congrArg (fun f => f i) this)
