/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import MulticolourRamsey.MonoBook
public import MulticolourRamsey.UpperBound.Numerics
public import TauCeti.Combinatorics.Ramsey.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import MulticolourRamsey.BookTheorem
import MulticolourRamsey.ErdosSzekeres
import MulticolourRamsey.RamseyBounds

/-!
# The upper bound for multicolour Ramsey numbers

Theorems 1.1 and 5.1 of the paper: for `r ≥ 2` colours, `δ = 2 ^ (-160) * r ^ (-12)` and
`k ≥ 2 ^ 200 * r ^ 20`, the Ramsey number `R_r(k)` is at most `exp (-δ * k) * r ^ (r * k)`.

Let `χ` be a labelling of the complete graph on at least `exp (-δ * k) * r ^ (r * k) / 2`
vertices. The Erdős–Szekeres steps of Lemma 5.2, with `ε = 2 ^ (-50) * r ^ (-4)`, give
monochromatic books `(S i, W)`, one of each colour `i`. If some `S i` has `k` elements, it is a
clique of colour `i`, that is, a clique of `χ.labelGraph i`. If the sets `S i` have at least
`ε ^ 2 * k` elements in total, then `W` has at least `r ^ (r * k - ∑ i, |S i|)` elements, which by
the bound of Erdős and Szekeres is at least the Ramsey number of `(k - |S i|)_i` (Lemma 5.3).
Otherwise the book theorem, applied with `X = Y i = W`, gives a monochromatic book `(A, B)` with
`|A| = t` and `|B|` at least the Ramsey number of `(k, …, k, k - t)`. In both cases a clique of
some colour in `W` extends one of the books to a clique with `k` vertices.

## Main statements

* `SimpleGraph.ramseyNumber_le_exp_mul_pow`: Theorem 5.1.
* `SimpleGraph.exists_eventually_ramseyNumber_le_exp_mul_pow`: Theorem 1.1.
* `SimpleGraph.exists_eventually_ramseyNumber_fin_two_le_exp_mul_pow`: the case of two colours,
  for the diagonal Ramsey numbers `ramseyNumber ![k, k]`.
-/

public section

open Finset Real TauCeti
open Fintype (card)

namespace MulticolourRamsey

open SimpleGraph UpperBound

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

omit [Fintype V] [DecidableEq V] [DecidableEq K] in
/-- The case of many Erdős–Szekeres steps: if the sets `S i` of the books `(S i, W)` have at least
`ε ^ 2 * k` elements in total, then `χ` has a clique of some colour with `k` vertices. -/
lemma exists_isClique_of_epsilon_sq_mul_le (hK : 2 ≤ card K) {k : ℕ}
    (hk : 2 ^ 200 * card K ^ 20 ≤ k) {χ : TopEdgeLabeling V K} {S : K → Finset V} {W : Finset V}
    (hbook : ∀ i, χ.IsMonoBook i (S i) W) (hS : ∀ i, #(S i) ≤ k)
    (hs : epsilon (card K) ^ 2 * k ≤ (∑ i, #(S i) : ℕ))
    (hW : ((1 + epsilon (card K)) / card K) ^ (∑ i, #(S i)) *
      (exp (-(δ (card K) * k)) * (card K : ℝ) ^ (card K * k) / 2) ≤ #W) :
    ∃ (c : K) (M : Finset V), (χ.labelGraph c).IsClique (M : Set V) ∧ k ≤ #M := by
  classical
  have hsum : ∑ i, (k - #(S i)) = card K * k - ∑ i, #(S i) := by
    rw [sum_tsub_distrib _ fun i _ ↦ hS i, sum_const, card_univ, smul_eq_mul]
  have hsk : ∑ i, #(S i) ≤ card K * k := by
    rw [← card_univ, ← smul_eq_mul]
    apply sum_le_card_nsmul
    intro i _
    exact hS i
  have hR : ramseyNumber (fun i ↦ k - #(S i)) ≤ #W := by
    refine Nat.cast_le (α := ℝ).1 ((Nat.cast_le.2 (ramseyNumber_le_card_pow_sum hK _)).trans ?_)
    rw [hsum, Nat.cast_pow]
    exact (pow_sub_le_of_epsilon_sq_mul_le hK hk hs hsk).trans hW
  obtain ⟨c, M, hM, hMc⟩ := (ramseyProp_ramseyNumber _).exists_isNClique_subset χ hR
  exact ⟨c, S c ∪ M, (hbook c).isClique_union hM hMc.isClique,
    by grind [(hbook c).card_union hM, hMc.card_eq]⟩

/-- The case of few Erdős–Szekeres steps: the book theorem gives a monochromatic `(t, m)`-book
with `m` at least `ramseyNumber (k, …, k, k - t)`, and hence a clique of some colour with `k`
vertices. -/
lemma exists_isClique_of_le_epsilon_sq_mul (hK : 2 ≤ card K) {k : ℕ}
    (hk : 2 ^ 200 * card K ^ 20 ≤ k) {χ : TopEdgeLabeling V K} {W : Finset V} {s : ℕ}
    (hs : s ≤ epsilon (card K) ^ 2 * k)
    (hW : ((1 + epsilon (card K)) / card K) ^ s *
      (exp (-(δ (card K) * k)) * (card K : ℝ) ^ (card K * k) / 2) ≤ #W)
    (hdeg : ∀ i, ∀ w ∈ W,
      (1 / (card K : ℝ) - epsilon (card K)) * #W - 1 ≤ #(colNeighbors χ i w ∩ W)) :
    ∃ (c : K) (M : Finset V), (χ.labelGraph c).IsClique (M : Set V) ∧ k ≤ #M := by
  have : Nonempty K := Fintype.card_pos_iff.1 (by grind)
  have hR : (2 : ℝ) ≤ card K := mod_cast hK
  have hw := (pow_sub_le_of_le_epsilon_sq_mul hK hk hs).trans hW
  have hεW := one_le_epsilon_mul hK hk hs hw
  obtain ⟨i, A, B, hbook, hA, hB⟩ := exists_isMonoBook_card_eq χ W (fun _ ↦ W)
    (fun _ ↦ card_pos.1 (Nat.cast_pos (α := ℝ).1 (lt_of_lt_of_le (by positivity) hw)))
    (m := ⌊exp (-((t (card K) k : ℝ) ^ 2 / (6 * k))) *
      (card K : ℝ) ^ (card K * k - t (card K) k)⌋₊)
    (sub_two_mul_epsilon_pos hK)
    (mul_le_mul_of_nonneg_right (by grind) (by positivity)) (pow_div_le_t hK hk)
    (fun i x hx ↦ by linarith [hdeg i x hx]) (div_rpow_le hK hk hs hw)
    fun _ ↦ (exp_div_pow_mul_le hK hk hs (Nat.floor_le (by positivity))).trans hW
  obtain ⟨c, M, hM, hMc⟩ := (ramseyProp_ramseyNumber _).exists_isNClique_subset χ
    (f := Function.update (fun _ ↦ k) i (k - t (card K) k)) (A := B)
    (hB ▸ Nat.le_floor (ramseyNumber_update_const_le hK i (three_le_t hK hk) (t_le _ k)))
  rcases eq_or_ne c i with rfl | hci
  · exact ⟨c, A ∪ M, hbook.isClique_union hM hMc.isClique,
      by grind [hbook.card_union hM, hMc.card_eq, Function.update_self, t_le (card K) k]⟩
  · exact ⟨c, M, hMc.isClique, by simp [hMc.card_eq, hci]⟩

omit [DecidableEq V] [DecidableEq K] in
/-- Every labelling with `r ≥ 2` colours of the complete graph on at least
`exp (-δ * k) * r ^ (r * k) / 2` vertices has a clique of some colour with `k` vertices, if
`k ≥ 2 ^ 200 * r ^ 20`. -/
lemma exists_isClique_card_ge (hK : 2 ≤ card K) {k : ℕ} (hk : 2 ^ 200 * card K ^ 20 ≤ k)
    (χ : TopEdgeLabeling V K)
    (hV : exp (-(δ (card K) * k)) * (card K : ℝ) ^ (card K * k) / 2 ≤ card V) :
    ∃ (c : K) (M : Finset V), (χ.labelGraph c).IsClique (M : Set V) ∧ k ≤ #M := by
  classical
  obtain ⟨S, W, -, -, hbook, hcard, hdeg⟩ :=
    exists_isMonoBook_colNeighbors_ge χ (epsilon_pos hK).le univ
  have hW := (mul_le_mul_of_nonneg_left (hV.trans_eq (by rw [card_univ])) (pow_nonneg
    (div_nonneg (by linarith [epsilon_pos hK]) (Nat.cast_nonneg _)) _)).trans hcard
  by_cases hS : ∃ i, k ≤ #(S i)
  · obtain ⟨i, hi⟩ := hS
    obtain ⟨-, hSi, -⟩ := hbook i
    exact ⟨i, S i, hSi, hi⟩
  · push Not at hS
    rcases le_total (epsilon (card K) ^ 2 * k) (∑ i, #(S i) : ℕ) with hs | hs
    · exact exists_isClique_of_epsilon_sq_mul_le hK hk hbook (fun i ↦ (hS i).le) hs hW
    · exact exists_isClique_of_le_epsilon_sq_mul hK hk hs hW hdeg

end MulticolourRamsey

namespace SimpleGraph

open MulticolourRamsey MulticolourRamsey.UpperBound

/-- **Theorem 5.1**. Let `r ≥ 2` be the number of colours, and let `δ = 2 ^ (-160) * r ^ (-12)`.
Then `R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for every `k ≥ 2 ^ 200 * r ^ 20`. -/
theorem ramseyNumber_le_exp_mul_pow {K : Type*} [Fintype K] {k : ℕ} (hr : 2 ≤ card K)
    (hk : 2 ^ 200 * card K ^ 20 ≤ k) :
    ramseyNumber (fun _ : K ↦ k) ≤ exp (-δ (card K) * k) * card K ^ (card K * k) := by
  classical
  have hx := two_le_exp_neg_mul_pow (k := k) hr
    (le_trans (Nat.pos_of_ne_zero (by positivity)) hk)
  rw [neg_mul]
  refine le_trans (Nat.cast_le.2 (RamseyProp.ramseyNumber_le ?_))
    (Nat.floor_le (le_trans (by grind) hx))
  rw [ramseyProp_iff]
  intro χ
  refine (exists_isClique_card_ge hr hk χ ?_).elim ?_
  · rw [Fintype.card_fin]
    linarith [Nat.sub_one_lt_floor (exp (-(δ (card K) * k)) * (card K : ℝ) ^ (card K * k))]
  · rintro c ⟨M, hM, hkM⟩
    obtain ⟨s, hsM, hs⟩ := exists_subset_card_eq hkM
    exact ⟨c, s, hM.subset (coe_subset.2 hsM), hs⟩

/-- **Theorem 1.1**. For every `r ≥ 2` there is `δ > 0` such that
`R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for every sufficiently large `k`. -/
theorem exists_eventually_ramseyNumber_le_exp_mul_pow {r : ℕ} (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ramseyNumber (fun _ : Fin r ↦ k) ≤ exp (-δ * k) * r ^ (r * k) := by
  refine ⟨δ r, δ_pos hr,Filter.eventually_atTop.2 ⟨2 ^ 200 * r ^ 20, ?_⟩⟩
  intro k hk
  simpa using ramseyNumber_le_exp_mul_pow (K := Fin r) (k := k) (by simpa using hr)
    (by simpa using hk)

/-- The diagonal Ramsey numbers satisfy `R(k) ≤ exp (-δ * k) * 4 ^ k` for some `δ > 0` and every
sufficiently large `k`. This is the theorem of Campos, Griffiths, Morris and Sahasrabudhe. -/
theorem exists_eventually_ramseyNumber_fin_two_le_exp_mul_pow :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop, ramseyNumber ![k, k] ≤ exp (-δ * k) * 4 ^ k := by
  obtain ⟨δ, hδ, h⟩ := exists_eventually_ramseyNumber_le_exp_mul_pow (le_refl 2)
  refine ⟨δ, hδ, h.mono ?_⟩
  intro k hk
  rw [(funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) : ![k, k] = fun _ : Fin 2 ↦ k),
    (by norm_num [pow_mul] : (4 : ℝ) ^ k = ((2 : ℕ) : ℝ) ^ (2 * k))]
  exact hk

end SimpleGraph
