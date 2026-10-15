/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Colour neighbourhoods and minimum colour densities

For a labelling `χ` of the edges of the complete graph on `V`, a colour `i` and sets of vertices
`X` and `Y`, the paper writes `N_i(x)` for the set of the vertices joined to `x` by an edge of
colour `i`, and

`p_i(X, Y) = min {|N_i(x) ∩ Y| / |Y| : x ∈ X}`.

## Main definitions

* `SimpleGraph.colNeighbors`: the neighbourhood `N_i(x)`. This is the definition of the same name
  in Mehta's formalization of the bound of Campos, Griffiths, Morris and Sahasrabudhe.
* `SimpleGraph.TopEdgeLabeling.minColDensity`: the minimum density `p_i(X, Y)`. It is `1` if `X`
  is empty, so that it is antitone in `X`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

/-- The set of neighbours of `x` which are joined to it by edges labelled `k`. -/
def colNeighbors (χ : TopEdgeLabeling V K) (k : K) (x : V) : Finset V :=
  neighborFinset (χ.labelGraph k) x

@[simp]
lemma mem_colNeighbors {χ : TopEdgeLabeling V K} {k : K} {x y : V} :
    y ∈ colNeighbors χ k x ↔ ∃ h : x ≠ y, χ.get x y h = k := by
  simp [colNeighbors]

lemma notMem_colNeighbors_self {χ : TopEdgeLabeling V K} {k : K} {x : V} :
    x ∉ colNeighbors χ k x := by
  simp

lemma mem_colNeighbors_comm {χ : TopEdgeLabeling V K} {k : K} {x y : V} :
    y ∈ colNeighbors χ k x ↔ x ∈ colNeighbors χ k y := by
  simp only [mem_colNeighbors]
  exact ⟨fun ⟨h, hk⟩ ↦ ⟨h.symm, by rwa [EdgeLabeling.get_comm]⟩,
    fun ⟨h, hk⟩ ↦ ⟨h.symm, by rwa [EdgeLabeling.get_comm]⟩⟩

lemma colNeighbors_disjoint {χ : TopEdgeLabeling V K} {i j : K} (hij : i ≠ j) (x : V) :
    Disjoint (colNeighbors χ i x) (colNeighbors χ j x) := by
  rw [Finset.disjoint_left]
  simp only [mem_colNeighbors]
  grind

/-- Every vertex other than `x` is a neighbour of `x` in exactly one colour. -/
lemma biUnion_colNeighbors [Fintype K] (χ : TopEdgeLabeling V K) (x : V) :
    (univ : Finset K).biUnion (fun i ↦ colNeighbors χ i x) = univ.erase x := by
  ext y
  simp only [mem_biUnion, mem_univ, mem_colNeighbors, true_and, mem_erase, and_true]
  exact ⟨fun ⟨_, h, _⟩ ↦ h.symm, fun h ↦ ⟨_, Ne.symm h, rfl⟩⟩

namespace TopEdgeLabeling

variable (χ : TopEdgeLabeling V K) (i : K) {X X' Y : Finset V}

/-- The minimum over `x ∈ X` of the density `|N_i(x) ∩ Y| / |Y|` of the neighbourhood of `x` of
colour `i` in `Y`. It is `1` if `X` is empty. This is `p_i(X, Y)` in the paper. -/
noncomputable def minColDensity (X Y : Finset V) : ℝ :=
  if h : X.Nonempty then X.inf' h fun x ↦ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y else 1

variable {χ i}

lemma minColDensity_empty : χ.minColDensity i ∅ Y = 1 := by
  simp [minColDensity]

lemma le_minColDensity_iff (hX : X.Nonempty) {q : ℝ} :
    q ≤ χ.minColDensity i X Y ↔ ∀ x ∈ X, q ≤ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y := by
  simp [minColDensity, hX]

lemma minColDensity_le {x : V} (hx : x ∈ X) :
    χ.minColDensity i X Y ≤ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y :=
  (le_minColDensity_iff ⟨x, hx⟩).1 le_rfl x hx

lemma exists_mem_minColDensity_eq (hX : X.Nonempty) :
    ∃ x ∈ X, χ.minColDensity i X Y = (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y := by
  simpa [minColDensity, hX, eq_comm] using
    X.exists_mem_eq_inf' hX fun x ↦ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y

lemma minColDensity_nonneg : 0 ≤ χ.minColDensity i X Y := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [minColDensity_empty]
  · exact (le_minColDensity_iff hX).2 fun x _ ↦ by positivity

lemma minColDensity_le_one : χ.minColDensity i X Y ≤ 1 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [minColDensity_empty]
  · exact (minColDensity_le hx).trans
      (div_le_one_of_le₀ (mod_cast card_le_card inter_subset_right) (by positivity))

/-- The minimum density does not decrease when `X` is replaced by a subset. -/
lemma minColDensity_anti (h : X' ⊆ X) : χ.minColDensity i X Y ≤ χ.minColDensity i X' Y := by
  rcases X'.eq_empty_or_nonempty with rfl | hX'
  · exact minColDensity_empty (χ := χ) ▸ minColDensity_le_one
  · exact (le_minColDensity_iff hX').2 fun x hx ↦ minColDensity_le (h hx)

/-- The minimum density of colour `i` from `X` to `Y`, times `|Y|`, is the minimum over `x ∈ X`
of the number of neighbours of `x` of colour `i` in `Y`. -/
lemma minColDensity_mul_card_le {x : V} (hx : x ∈ X) :
    χ.minColDensity i X Y * #Y ≤ #(colNeighbors χ i x ∩ Y) := by
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  · exact (le_div_iff₀ (by simpa using hY.card_pos)).1 (minColDensity_le hx)

lemma exists_mem_minColDensity_mul_card_eq (hX : X.Nonempty) :
    ∃ x ∈ X, χ.minColDensity i X Y * #Y = #(colNeighbors χ i x ∩ Y) := by
  obtain ⟨x, hx, h⟩ := exists_mem_minColDensity_eq (χ := χ) (i := i) (Y := Y) hX
  refine ⟨x, hx, ?_⟩
  rcases Y.eq_empty_or_nonempty with rfl | hY
  · simp
  · rw [h, div_mul_cancel₀ _ (by simpa using hY.ne_empty)]

end TopEdgeLabeling

end SimpleGraph
