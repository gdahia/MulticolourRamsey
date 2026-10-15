/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import MulticolourRamsey.Prereq.Ramsey
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow

/-!
# Monochromatic books

The book `(A, B)` is the graph on `A ∪ B`, for disjoint sets `A` and `B`, whose edges are the
pairs not contained in `B`. A labelling contains a monochromatic copy of it when the edges inside
`A` and the edges between `A` and `B` have the same colour.

## Main definitions

* `SimpleGraph.TopEdgeLabeling.IsMonoBook`: `(A, B)` is a monochromatic book of colour `i`.

## Main statements

* `SimpleGraph.TopEdgeLabeling.IsMonoBook.monochromaticOf_union`: a monochromatic clique of
  colour `i` in the pages `B` of a book of colour `i`, together with `A`, is a monochromatic
  clique.
* `SimpleGraph.TopEdgeLabeling.exists_monochromaticOf_subset_of_ramseyNumber_le`: a set of at
  least `ramseyNumber n` vertices contains a monochromatic clique of some colour `c` with `n c`
  vertices.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V K : Type*}

namespace TopEdgeLabeling

open EdgeLabeling

/-- The pair `(A, B)` is a monochromatic book of colour `i` in the labelling `χ`: the sets `A`
and `B` are disjoint, and the edges inside `A` and between `A` and `B` have colour `i`. -/
def IsMonoBook (χ : TopEdgeLabeling V K) (i : K) (A B : Finset V) : Prop :=
  Disjoint A B ∧ χ.MonochromaticOf A i ∧ χ.MonochromaticBetween A B i

variable {χ : TopEdgeLabeling V K} {i : K} {A B M : Finset V}

lemma IsMonoBook.mono_right (h : χ.IsMonoBook i A B) (hM : M ⊆ B) : χ.IsMonoBook i A M := by
  obtain ⟨hAB, hA, hAB'⟩ := h
  exact ⟨hAB.mono_right hM, hA, hAB'.subset_right (coe_subset.2 hM)⟩

/-- A monochromatic clique of colour `i` in the pages `B` of a book `(A, B)` of colour `i`,
together with `A`, is a monochromatic clique of colour `i`. -/
lemma IsMonoBook.monochromaticOf_union [DecidableEq V] (h : χ.IsMonoBook i A B) (hM : M ⊆ B)
    (hMi : χ.MonochromaticOf M i) : χ.MonochromaticOf ↑(A ∪ M) i := by
  obtain ⟨-, hA, hAB⟩ := h
  rw [coe_union, EdgeLabeling.monochromaticOf_union]
  exact ⟨hA, hMi, hAB.subset_right (coe_subset.2 hM)⟩

lemma IsMonoBook.card_union [DecidableEq V] (h : χ.IsMonoBook i A B) (hM : M ⊆ B) :
    #(A ∪ M) = #A + #M := by
  obtain ⟨hAB, -⟩ := h
  exact card_union_of_disjoint (hAB.mono_right hM)

/-- A set of at least `ramseyNumber n` vertices contains, for some colour `c`, a monochromatic
clique of colour `c` with `n c` vertices. -/
lemma exists_monochromaticOf_subset_of_ramseyNumber_le [Fintype K] [DecidableEq K]
    (χ : TopEdgeLabeling V K) {n : K → ℕ} {W : Finset V} (h : ramseyNumber n ≤ #W) :
    ∃ (M : Finset V) (c : K), M ⊆ W ∧ χ.MonochromaticOf M c ∧ n c ≤ #M := by
  obtain ⟨M, c, hM, hc⟩ :=
    (ramseyNumber_spec (V := W) (by simpa using h)) (χ.pullback (Function.Embedding.subtype _))
  exact ⟨M.map (Function.Embedding.subtype _), c, map_subtype_subset M, MonochromaticOf.map hM,
    by simpa using hc⟩

end TopEdgeLabeling

end SimpleGraph
