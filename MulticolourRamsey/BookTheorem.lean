/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MulticolourRamsey.ColourDensity
public import MulticolourRamsey.MonoBook
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Positivity.Finset
import MulticolourRamsey.BookAlgorithm.Termination

/-!
# The book theorem

Theorem 2.1 of the paper: a labelling in which every vertex of a large set `X` has many
neighbours of colour `i` in a large set `Y i`, for every colour `i`, contains a large monochromatic
book.

The proof runs the multicolour book algorithm from `X` and the sets `Y i`, with `δ = p / μ ^ 2`
and `λ₀ = (μ * log (1 / δ) / (8 * C)) ^ 2`. A state is reached in at most `2 * r * t` steps, and
the set `X` of a state is nonempty, so the algorithm reaches a state in which some `T i` has `t`
elements. The set `Y i` of this state has at least `m` elements.
-/

public section

open Finset Real

namespace MulticolourRamsey

open SimpleGraph

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- **Theorem 2.1**, the book theorem. Let `χ` be a labelling of the edges of the complete graph
on `V` with `r` colours, let `X` be a set of vertices and, for each colour `i`, let `Y i` be a
nonempty set of vertices. Let `p > 0`, `μ ≥ 2 ^ 10 * r ^ 3` and `t ≥ μ ^ 5 / p ^ 2`. If every
`x ∈ X` has at least `p * |Y i|` neighbours of colour `i` in `Y i` for every `i`, and
`|X| ≥ (μ ^ 2 / p) ^ (μ * r * t)` and `|Y i| ≥ (exp (2 ^ 13 * r ^ 3 / μ ^ 2) / p) ^ t * m`, then
`χ` contains a monochromatic book `(A, B)` with `|A| = t` and `|B| = m`. -/
theorem exists_isMonoBook_card_eq [Nonempty K] (χ : TopEdgeLabeling V K) (X : Finset V)
    (Y : K → Finset V) (hY : ∀ i, (Y i).Nonempty) {p μ : ℝ} {t m : ℕ} (hp : 0 < p)
    (hμ : 2 ^ 10 * Fintype.card K ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t)
    (hdeg : ∀ i, ∀ x ∈ X, p * #(Y i) ≤ #(colNeighbors χ i x ∩ Y i))
    (hXcard : (μ ^ 2 / p) ^ (μ * Fintype.card K * t) ≤ #X)
    (hYcard : ∀ i, (exp (2 ^ 13 * Fintype.card K ^ 3 / μ ^ 2) / p) ^ t * m ≤ #(Y i)) :
    ∃ (i : K) (A B : Finset V), χ.IsMonoBook i A B ∧ #A = t ∧ #B = m := by
  have hK : 0 < Fintype.card K := Fintype.card_pos
  have hμ' := two_pow_ten_le hK hμ
  have hYpos (i : K) : (0 : ℝ) < #(Y i) := mod_cast (hY i).card_pos
  obtain ⟨x, hx⟩ : X.Nonempty := card_pos.1 (Nat.cast_pos (α := ℝ).1
    ((rpow_pos_of_pos (by positivity) _).trans_le hXcard))
  have hp1 : p ≤ 1 :=
    le_of_mul_le_mul_right (((hdeg (Classical.arbitrary K) x hx).trans
      (Nat.cast_le.2 (card_le_card inter_subset_right))).trans_eq (one_mul _).symm) (hYpos _)
  obtain ⟨s, hs | ⟨i, hi⟩⟩ := BookState.exists_steps_eq_or_exists_card_T_eq hp hp1 hμ ht hXcard
    (fun i ↦ (TopEdgeLabeling.le_minColDensity_iff ⟨x, hx⟩).2
      fun y hy ↦ (le_div_iff₀ (hYpos i)).2 (hdeg i y hy)) (2 * Fintype.card K * t + 1)
  · grind [s.steps_le hK hp hp1 hμ ht]
  · obtain ⟨B, hB, hBcard⟩ :=
      exists_subset_card_eq (s.le_card_Y_of_le hK hp hp1 hμ ht (hYcard i))
    exact ⟨i, s.T i, B, ⟨(s.disjoint_Y i).mono_right hB, s.monochromaticOf i,
      (s.monochromaticBetween_Y i).subset_right (coe_subset.2 hB)⟩, hi, hBcard⟩

end MulticolourRamsey
