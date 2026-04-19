/-
  Yanasse item 64: B_reprove
  Schema 320: any_goals (arity 1)
  Source: Mathlib.Probability (any_goals fun_prop — batch-close measurability side conditions)
  Target: Mathlib.InformationTheory (concatFn_injective_of_uniquelyDecodable)

  Semantic adaptation: any_goals fun_prop → any_goals simp
  The structural role is the same: after applying a lemma that creates multiple
  side conditions, batch-close the routine ones while leaving the main goal.
-/
import Mathlib.InformationTheory.Coding.KraftMcMillan

open InformationTheory

namespace YanasseItem64

variable {α : Type*}

/-- Concatenation of `r` codewords into a single string.
    (Copy of the private def from KraftMcMillan.lean.) -/
private def concatFn {S : Finset (List α)} (w : Fin r → S) : List α :=
  (List.ofFn (fun i => (w i).val)).flatten

/-- Original proof (for reference — uses inline `by simp`):

  intro w₁ w₂ hflat
  funext i
  have := List.ofFn_injective (h _ _ (by simp) (by simp) hflat)
  exact Subtype.ext (congrArg (fun f => f i) this)

  Reproof using transferred `any_goals simp` pattern:
  After `apply h`, three goals appear (two membership + one flatten equality).
  `any_goals simp` batch-closes the two membership goals, leaving the flatten
  equality for `exact hflat`. -/
private lemma concatFn_injective_of_uniquelyDecodable_reproof {S : Finset (List α)}
    (h : UniquelyDecodable (S : Set (List α))) (r : ℕ) :
    Function.Injective (concatFn (S := S) (r := r)) := by
  intro w₁ w₂ hflat
  funext i
  have key : List.ofFn (fun i => (w₁ i).val) = List.ofFn (fun i => (w₂ i).val) := by
    apply h
    any_goals simp
    exact hflat
  exact Subtype.ext (congrArg (fun f => f i) (List.ofFn_injective key))

end YanasseItem64
