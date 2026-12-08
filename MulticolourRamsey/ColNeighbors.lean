/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Colour neighbourhoods

For a labelling `χ` of the edges of the complete graph on `V` and a colour `i`, the paper writes
$N_i(x)$ for the set of the vertices joined to $x$ by an edge of colour $i$. This is
`SimpleGraph.colNeighbors χ i x`, the neighbourhood of `x` in the graph `χ.labelGraph i` of the
edges of colour `i`.

## Main statements

* `SimpleGraph.sum_card_colNeighbors_inter`: the neighbourhoods of the colours partition the
  other vertices, so their intersections with a set `W` have `|W \ {x}|` elements in total.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

/-- The set of the vertices joined to `x` by an edge of colour `k`. -/
def colNeighbors (χ : TopEdgeLabeling V K) (k : K) (x : V) : Finset V :=
  (χ.labelGraph k).neighborFinset x

variable {χ : TopEdgeLabeling V K} {i j k : K} {x y : V}

@[simp]
lemma mem_colNeighbors : y ∈ colNeighbors χ k x ↔ ∃ h : x ≠ y, χ.get x y h = k := by
  simp [colNeighbors]

lemma mem_colNeighbors_iff_adj : y ∈ colNeighbors χ k x ↔ (χ.labelGraph k).Adj x y :=
  mem_neighborFinset _ _ _

lemma notMem_colNeighbors_self : x ∉ colNeighbors χ k x := by
  simp

lemma mem_colNeighbors_comm : y ∈ colNeighbors χ k x ↔ x ∈ colNeighbors χ k y := by
  simp [colNeighbors, adj_comm]

lemma colNeighbors_disjoint (hij : i ≠ j) (x : V) :
    Disjoint (colNeighbors χ i x) (colNeighbors χ j x) := by
  rw [Finset.disjoint_left]
  grind [mem_colNeighbors]

/-- Every vertex other than `x` is a neighbour of `x` in exactly one colour. -/
lemma biUnion_colNeighbors [Fintype K] (χ : TopEdgeLabeling V K) (x : V) :
    univ.biUnion (colNeighbors χ · x) = univ.erase x := by
  ext y
  simp only [mem_biUnion, mem_univ, mem_colNeighbors, true_and, mem_erase, and_true]
  grind

/-- The intersections of the neighbourhoods of `x` with a set `W` have `|W \ {x}|` elements in
total. -/
lemma sum_card_colNeighbors_inter [Fintype K] (χ : TopEdgeLabeling V K) (x : V) (W : Finset V) :
    ∑ i, #(colNeighbors χ i x ∩ W) = #(W.erase x) := by
  rw [← card_biUnion, ← biUnion_inter, biUnion_colNeighbors, erase_inter, univ_inter]
  intro i _ j _ hij
  exact (colNeighbors_disjoint hij x).mono inter_subset_left inter_subset_left

end SimpleGraph
