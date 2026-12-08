/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MulticolourRamsey.ColNeighbors
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Monochromatic books

The book `(A, B)` is the graph on `A ∪ B`, for disjoint sets `A` and `B`, whose edges are the
pairs not contained in `B`. A labelling contains a monochromatic copy of it when the edges inside
`A` and the edges between `A` and `B` have the same colour.

## Main definitions

* `SimpleGraph.TopEdgeLabeling.IsMonoBook`: `(A, B)` is a monochromatic book of colour `i`.

## Main statements

* `SimpleGraph.TopEdgeLabeling.IsMonoBook.isClique_union`: a clique of colour `i` in the pages
  `B` of a book of colour `i`, together with `A`, is a clique of colour `i`.
-/

@[expose] public section

open Finset

namespace SimpleGraph.TopEdgeLabeling

variable {V K : Type*}

/-- The pair `(A, B)` is a monochromatic book of colour `i` in the labelling `χ`: the sets `A`
and `B` are disjoint, `A` is a clique of colour `i`, and every vertex of `A` is joined in colour
`i` to every vertex of `B`. -/
def IsMonoBook (χ : TopEdgeLabeling V K) (i : K) (A B : Finset V) : Prop :=
  Disjoint A B ∧ (χ.labelGraph i).IsClique (A : Set V) ∧
    ∀ x ∈ A, ∀ y ∈ B, (χ.labelGraph i).Adj x y

variable {χ : TopEdgeLabeling V K} {i : K} {A B M : Finset V}

lemma IsMonoBook.mono_right (h : χ.IsMonoBook i A B) (hM : M ⊆ B) : χ.IsMonoBook i A M := by
  obtain ⟨hAB, hA, hAB'⟩ := h
  refine ⟨hAB.mono_right hM, hA, ?_⟩
  intro x hx y hy
  exact hAB' x hx y (hM hy)

/-- A clique of colour `i` in the pages `B` of a book `(A, B)` of colour `i`, together with `A`,
is a clique of colour `i`. -/
lemma IsMonoBook.isClique_union [DecidableEq V] (h : χ.IsMonoBook i A B) (hM : M ⊆ B)
    (hMi : (χ.labelGraph i).IsClique (M : Set V)) :
    (χ.labelGraph i).IsClique (↑(A ∪ M) : Set V) := by
  obtain ⟨-, hA, hAB⟩ := h
  rw [coe_union, IsClique, Set.pairwise_union]
  refine ⟨hA, hMi, ?_⟩
  intro x hx y hy _
  exact ⟨hAB x hx y (hM hy), (hAB x hx y (hM hy)).symm⟩

lemma IsMonoBook.card_union [DecidableEq V] (h : χ.IsMonoBook i A B) (hM : M ⊆ B) :
    #(A ∪ M) = #A + #M := by
  obtain ⟨hAB, -⟩ := h
  exact card_union_of_disjoint (hAB.mono_right hM)

/-- A vertex `x` joined in colour `i` to every vertex of a monochromatic book `(A, B)` of colour
`i` can be added to `A`. -/
lemma IsMonoBook.insert [Fintype V] [DecidableEq V] [DecidableEq K] {x : V}
    (h : χ.IsMonoBook i A B) (hA : A ⊆ colNeighbors χ i x) (hB : B ⊆ colNeighbors χ i x) :
    χ.IsMonoBook i (insert x A) B := by
  obtain ⟨hAB, hA', hAB'⟩ := h
  refine ⟨disjoint_insert_left.2 ⟨fun hx ↦ notMem_colNeighbors_self (hB hx), hAB⟩, ?_, ?_⟩
  · rw [coe_insert, isClique_insert]
    refine ⟨hA', ?_⟩
    intro y hy _
    exact mem_colNeighbors_iff_adj.1 (hA hy)
  · simp only [mem_insert, forall_eq_or_imp]
    exact ⟨fun y hy ↦ mem_colNeighbors_iff_adj.1 (hB hy), hAB'⟩

end SimpleGraph.TopEdgeLabeling
