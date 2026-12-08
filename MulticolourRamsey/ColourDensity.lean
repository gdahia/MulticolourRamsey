/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import MulticolourRamsey.ColNeighbors
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Minimum colour densities

For a labelling `χ` of the edges of the complete graph on `V`, a colour `i` and sets of vertices
`X` and `Y`, the paper writes

$$p_i(X, Y) = \min \lbrace |N_i(x) \cap Y| / |Y| : x \in X \rbrace.$$

This is `SimpleGraph.TopEdgeLabeling.minColDensity χ i X Y`. It is `1` if `X` is empty, so that
it is antitone in `X`.
-/

@[expose] public section

open Finset

namespace SimpleGraph.TopEdgeLabeling

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

/-- The minimum over `x ∈ X` of the density `|N_i(x) ∩ Y| / |Y|` of the neighbourhood of `x` of
colour `i` in `Y`. It is `1` if `X` is empty. This is `p_i(X, Y)` in the paper. -/
noncomputable def minColDensity (χ : TopEdgeLabeling V K) (i : K) (X Y : Finset V) : ℝ :=
  if X.Nonempty then sInf ((fun x ↦ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y) '' X) else 1

variable {χ : TopEdgeLabeling V K} {i : K} {X X' Y : Finset V}

lemma minColDensity_empty : χ.minColDensity i ∅ Y = 1 := by
  simp [minColDensity]

lemma minColDensity_of_nonempty (hX : X.Nonempty) :
    χ.minColDensity i X Y = X.inf' hX fun x ↦ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y := by
  simp [minColDensity, hX, inf'_eq_csInf_image]

lemma le_minColDensity_iff (hX : X.Nonempty) {q : ℝ} :
    q ≤ χ.minColDensity i X Y ↔ ∀ x ∈ X, q ≤ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y := by
  simp [minColDensity_of_nonempty hX]

lemma minColDensity_le {x : V} (hx : x ∈ X) :
    χ.minColDensity i X Y ≤ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y :=
  (le_minColDensity_iff ⟨x, hx⟩).1 le_rfl x hx

lemma exists_mem_minColDensity_eq (hX : X.Nonempty) :
    ∃ x ∈ X, χ.minColDensity i X Y = (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y := by
  simpa [minColDensity_of_nonempty hX, eq_comm] using
    X.exists_mem_eq_inf' hX fun x ↦ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y

lemma minColDensity_nonneg : 0 ≤ χ.minColDensity i X Y := by
  rcases X.eq_empty_or_nonempty with rfl | hX
  · simp [minColDensity_empty]
  · rw [le_minColDensity_iff hX]
    intro x _
    positivity

lemma minColDensity_le_one : χ.minColDensity i X Y ≤ 1 := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [minColDensity_empty]
  · exact (minColDensity_le hx).trans
      (div_le_one_of_le₀ (mod_cast card_le_card inter_subset_right) (by positivity))

/-- The minimum density does not decrease when `X` is replaced by a subset. -/
lemma minColDensity_anti (h : X' ⊆ X) : χ.minColDensity i X Y ≤ χ.minColDensity i X' Y := by
  rcases X'.eq_empty_or_nonempty with rfl | hX'
  · simpa [minColDensity_empty] using minColDensity_le_one
  · rw [le_minColDensity_iff hX']
    intro x hx
    exact minColDensity_le (h hx)

/-- The minimum density of colour `i` from `X` to `Y`, times `|Y|`, is at most the number of
neighbours of colour `i` in `Y` of every `x ∈ X`. -/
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

end SimpleGraph.TopEdgeLabeling
