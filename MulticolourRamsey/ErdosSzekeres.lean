/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import MulticolourRamsey.ColourDensity
public import MulticolourRamsey.MonoBook
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős–Szekeres steps

Lemma 5.2 of the paper. Starting from a set `U` of vertices, repeat the following step while some
vertex `x ∈ U` has fewer than `(1 / r - ε) * |U| - 1` neighbours in `U` in some colour: choose a
colour `j` in which `x` has at least `(1 + ε) / r * |U|` neighbours in `U`, add `x` to the set
`S j`, and replace `U` by the set of these neighbours. The process ends with a set `W` in which
every colour has density close to `1 / r` at every vertex, and `(S i, W)` is a monochromatic book
of colour `i` for every `i`.

## Main statements

* `MulticolourRamsey.exists_isMonoBook_colNeighbors_ge`: Lemma 5.2.
-/

public section

open Finset
open Fintype (card)

namespace SimpleGraph.TopEdgeLabeling

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

open EdgeLabeling

/-- A vertex `x` joined in colour `j` to every vertex of a monochromatic book `(A, W)` of colour
`j` can be added to `A`. -/
lemma IsMonoBook.insert {χ : TopEdgeLabeling V K} {j : K} {A W : Finset V} {x : V}
    (h : χ.IsMonoBook j A W) (hA : A ⊆ colNeighbors χ j x) (hW : W ⊆ colNeighbors χ j x) :
    χ.IsMonoBook j (insert x A) W := by
  obtain ⟨hAW, hA', hAW'⟩ := h
  refine ⟨disjoint_insert_left.2 ⟨fun hx ↦ notMem_colNeighbors_self (hW hx), hAW⟩, ?_, ?_⟩
  · rw [coe_insert, monochromaticOf_insert fun hx ↦ notMem_colNeighbors_self (hA (mem_coe.1 hx))]
    exact ⟨hA', fun y hy ↦ (mem_colNeighbors.1 (hA (mem_coe.1 hy))).2⟩
  · rw [coe_insert, Set.insert_eq, monochromaticBetween_union_left,
      monochromaticBetween_singleton_left]
    exact ⟨fun y hy _ ↦ (mem_colNeighbors.1 (hW (mem_coe.1 hy))).2, hAW'⟩

end SimpleGraph.TopEdgeLabeling

namespace MulticolourRamsey

open SimpleGraph

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- A vertex `x ∈ U` has `|U| - 1` neighbours in `U`, counted over all colours. -/
lemma sum_card_colNeighbors_inter (χ : TopEdgeLabeling V K) {U : Finset V} {x : V} (hx : x ∈ U) :
    ∑ i, #(colNeighbors χ i x ∩ U) = #U - 1 := by
  rw [← card_biUnion fun i _ j _ hij ↦
      (colNeighbors_disjoint hij x).mono inter_subset_left inter_subset_left,
    ← biUnion_inter, biUnion_colNeighbors, erase_inter, univ_inter, card_erase_of_mem hx]

/-- If `x ∈ U` has fewer than `(1 / r - ε) * |U| - 1` neighbours of colour `ℓ` in `U`, then it has
at least `(1 + ε) / r * |U|` neighbours in `U` in some colour. -/
lemma exists_le_card_colNeighbors_inter {χ : TopEdgeLabeling V K} {ε : ℝ} (hε : 0 ≤ ε)
    {U : Finset V} {x : V} (hx : x ∈ U) {ℓ : K}
    (hℓ : (#(colNeighbors χ ℓ x ∩ U) : ℝ) < (1 / card K - ε) * #U - 1) :
    ∃ j, (1 + ε) / card K * #U ≤ #(colNeighbors χ j x ∩ U) := by
  by_contra! h
  have hK : (1 : ℝ) ≤ card K := mod_cast (Fintype.card_pos_iff.2 ⟨ℓ⟩ : 0 < card K)
  have hsum : (#U : ℝ) - 1 = ∑ i, (#(colNeighbors χ i x ∩ U) : ℝ) := by
    rw [← Nat.cast_sum, sum_card_colNeighbors_inter χ hx, Nat.cast_pred (card_pos.2 ⟨x, hx⟩)]
  have hrest : ∑ i ∈ univ.erase ℓ, (#(colNeighbors χ i x ∩ U) : ℝ) ≤
      (card K - 1) * ((1 + ε) / card K * #U) := by
    refine (sum_le_sum fun i _ ↦ (h i).le).trans_eq ?_
    rw [sum_const, card_erase_of_mem (mem_univ ℓ), card_univ, nsmul_eq_mul,
      Nat.cast_pred (Fintype.card_pos_iff.2 ⟨ℓ⟩)]
  rw [← add_sum_erase univ _ (mem_univ ℓ)] at hsum
  have hident : (1 / card K - ε) * #U + (card K - 1) * ((1 + ε) / card K * #U) =
      (1 - ε / card K) * #U := by
    field_simp
    ring
  nlinarith [mul_nonneg (div_nonneg hε (by positivity : (0 : ℝ) ≤ card K))
    (Nat.cast_nonneg (α := ℝ) #U)]

/-- **Lemma 5.2**. For every set `U` of vertices and every `ε ≥ 0` there are sets `S i`, for each
colour `i`, and `W ⊆ U` such that `(S i, W)` is a monochromatic book of colour `i` for every `i`,
`|W| ≥ ((1 + ε) / r) ^ (∑ i, |S i|) * |U|`, and every `w ∈ W` has at least
`(1 / r - ε) * |W| - 1` neighbours of colour `i` in `W` for every `i`. -/
lemma exists_isMonoBook_colNeighbors_ge (χ : TopEdgeLabeling V K) {ε : ℝ} (hε : 0 ≤ ε)
    (U : Finset V) :
    ∃ (S : K → Finset V) (W : Finset V), W ⊆ U ∧ (∀ i, S i ⊆ U) ∧
      (∀ i, χ.IsMonoBook i (S i) W) ∧ ((1 + ε) / card K) ^ (∑ i, #(S i)) * #U ≤ #W ∧
      ∀ i, ∀ w ∈ W, (1 / card K - ε) * #W - 1 ≤ #(colNeighbors χ i w ∩ W) := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases h : ∀ i, ∀ w ∈ U, (1 / card K - ε) * #U - 1 ≤ #(colNeighbors χ i w ∩ U)
    · exact ⟨fun _ ↦ ∅, U, Subset.rfl, fun _ ↦ empty_subset _,
        fun _ ↦ ⟨disjoint_empty_left _, by simp, by simp⟩, by simp, h⟩
    · push Not at h
      obtain ⟨ℓ, x, hx, hℓ⟩ := h
      obtain ⟨j, hj⟩ := exists_le_card_colNeighbors_inter hε hx hℓ
      have hxU : x ∉ colNeighbors χ j x ∩ U :=
        fun h ↦ notMem_colNeighbors_self (mem_of_mem_inter_left h)
      obtain ⟨S, W, hW, hS, hbook, hcard, hdeg⟩ :=
        ih (colNeighbors χ j x ∩ U) ⟨inter_subset_right, fun h ↦ hxU (h hx)⟩
      refine ⟨Function.update S j (insert x (S j)), W, hW.trans inter_subset_right, ?_, ?_, ?_,
        hdeg⟩
      · intro i
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]
          exact insert_subset hx ((hS i).trans inter_subset_right)
        · rw [Function.update_of_ne hij]
          exact (hS i).trans inter_subset_right
      · intro i
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]
          exact (hbook i).insert ((hS i).trans inter_subset_left) (hW.trans inter_subset_left)
        · rw [Function.update_of_ne hij]
          exact hbook i
      · rw [← add_sum_erase univ _ (mem_univ j), Function.update_self,
          card_insert_of_notMem fun h ↦ hxU (hS j h),
          sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (ne_of_mem_erase hi)],
          add_right_comm, add_sum_erase univ (fun i ↦ #(S i)) (mem_univ j), pow_succ, mul_assoc]
        exact (mul_le_mul_of_nonneg_left hj (by positivity)).trans hcard

end MulticolourRamsey
