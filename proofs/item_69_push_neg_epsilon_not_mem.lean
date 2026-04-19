/-
  Yanasse item_69 B_reprove
  Schema 413: push (arity 3)
  Source: Mathlib.Probability (IsStoppingTime.measurableSet_lt_of_isLUB)
  Target: Mathlib.InformationTheory (UniquelyDecodable.epsilon_not_mem)

  Reproof of UniquelyDecodable.epsilon_not_mem using push_neg,
  transferred from Mathlib.Probability's `push _ ∈ _` pattern.

  Original proof (1 line):
    simpa using h [[]] [[], []]

  Transferred proof (contrapositive + push_neg):
    Negate UniquelyDecodable, use push_neg to transform
    ¬∀∀→→→= into ∃∃∧∧∧≠, then supply the witness.
-/

import Mathlib

open InformationTheory

variable {α : Type*} {S : Set (List α)}

theorem epsilon_not_mem_reproof (h : UniquelyDecodable S) : [] ∉ S := by
  suffices hc : [] ∈ S → ¬ UniquelyDecodable S from
    fun hmem => absurd h (hc hmem)
  intro hmem
  unfold UniquelyDecodable
  push_neg
  exact ⟨[[]], [[], []], by simp [hmem], by simp [hmem], by simp, by simp⟩
