/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Combinatorics.Ramsey.Basic
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Combinatorics.Ramsey.UpperBound

/-!
# The bounds of Erdős and Szekeres for multicolour Ramsey numbers

The recursion `TauCeti.ramseyNumber_add_card_le` bounds the Ramsey number of `n : K → ℕ` by
the sum of the Ramsey numbers obtained by decreasing one coordinate of `n`. The multinomial
coefficient satisfies the same recursion with equality, and so does `r ^ ∑ c, n c` up to a factor,
where `r` is the number of colours. Both therefore bound the Ramsey number when `r ≥ 2`.

## Main statements

* `SimpleGraph.ramseyNumber_le_card_pow_sum`: `ramseyNumber n ≤ r ^ ∑ c, n c`.
* `SimpleGraph.ramseyNumber_le_multinomial`: `ramseyNumber n` is at most the multinomial
  coefficient of `n`.
* `SimpleGraph.multinomial_update_const_le`: Lemma A.1 of the paper, a bound for the multinomial
  coefficient of `(k, …, k, k - t)`.
* `SimpleGraph.ramseyNumber_update_const_le`: the Ramsey number of `(k, …, k, k - t)` is at most
  `exp (-t ^ 2 / (6 * k)) * r ^ (r * k - t)`.
-/

public section

open Finset Real TauCeti
open Fintype (card)

namespace SimpleGraph

variable {K : Type*} [Fintype K] [DecidableEq K]

lemma sum_update_pred_add_one {n : K → ℕ} {c : K} (hc : 1 ≤ n c) :
    ∑ x, Function.update n c (n c - 1) x + 1 = ∑ x, n x := by
  rw [sum_update_of_mem (mem_univ c), ← add_sum_erase univ n (mem_univ c),
    sdiff_singleton_eq_erase]
  grind

omit [DecidableEq K] in
/-- The bound of Erdős and Szekeres: with `r ≥ 2` colours, the Ramsey number of `n` is at most
`r ^ ∑ c, n c`. -/
lemma ramseyNumber_le_card_pow_sum (hK : 2 ≤ card K) (n : K → ℕ) :
    ramseyNumber n ≤ card K ^ ∑ c, n c := by
  classical
  induction hs : ∑ c, n c using Nat.strong_induction_on generalizing n with
  | _ s ih =>
    by_cases h : ∃ c, n c ≤ 1
    · exact (ramseyNumber_le_one_iff.2 h).trans (Nat.one_le_pow _ _ (by grind))
    · push Not at h
      obtain ⟨c₀⟩ : Nonempty K := Fintype.card_pos_iff.1 (by grind)
      have hsum : ∑ c, ramseyNumber (Function.update n c (n c - 1)) ≤ card K ^ s := by
        refine (sum_le_card_nsmul _ _ (card K ^ (s - 1)) ?_).trans_eq ?_
        · intro c _
          exact ih (s - 1) (by grind [sum_update_pred_add_one (h c₀).le]) _
            (by grind [sum_update_pred_add_one (h c).le])
        · rw [card_univ, smul_eq_mul, ← pow_succ',
            (by grind [sum_update_pred_add_one (h c₀).le] : s - 1 + 1 = s)]
      grind [ramseyNumber_add_card_le n h]

/-- Decreasing the coordinate `c` of `n` multiplies the multinomial coefficient by
`n c / ∑ x, n x`. -/
lemma mul_multinomial_eq_sum_mul_multinomial_update {n : K → ℕ} {c : K} (hc : 1 ≤ n c) :
    n c * Nat.multinomial univ n =
      (∑ x, n x) * Nat.multinomial univ (Function.update n c (n c - 1)) := by
  have hprod : ∏ x, (n x).factorial =
      n c * ∏ x, (Function.update n c (n c - 1) x).factorial := by
    simp only [Function.apply_update fun _ ↦ Nat.factorial]
    rw [prod_update_of_mem (mem_univ c), sdiff_singleton_eq_erase, ← mul_assoc,
      Nat.mul_factorial_pred (by grind), mul_prod_erase univ (fun x ↦ (n x).factorial) (mem_univ c)]
  refine Nat.eq_of_mul_eq_mul_left (n := ∏ x, (Function.update n c (n c - 1) x).factorial)
    (prod_pos fun x _ ↦ Nat.factorial_pos _) ?_
  rw [← mul_assoc, mul_comm _ (n c), ← hprod, Nat.multinomial_spec, mul_left_comm,
    Nat.multinomial_spec, ← sum_update_pred_add_one hc, Nat.factorial_succ]

/-- The recursion for multinomial coefficients. -/
lemma sum_multinomial_update [Nonempty K] {n : K → ℕ} (h : ∀ c, 1 ≤ n c) :
    ∑ c, Nat.multinomial univ (Function.update n c (n c - 1)) = Nat.multinomial univ n := by
  obtain ⟨c₀⟩ := ‹Nonempty K›
  refine Nat.eq_of_mul_eq_mul_left (n := ∑ x, n x)
    (Nat.lt_of_lt_of_le (h c₀) (single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ c₀))) ?_
  rw [mul_sum, sum_mul]
  congr with c
  exact (mul_multinomial_eq_sum_mul_multinomial_update (h c)).symm

omit [DecidableEq K] in
/-- With `r ≥ 2` colours, the Ramsey number of `n` is at most the multinomial coefficient of
`n`. -/
lemma ramseyNumber_le_multinomial (hK : 2 ≤ card K) (n : K → ℕ) :
    ramseyNumber n ≤ Nat.multinomial univ n := by
  classical
  induction hs : ∑ c, n c using Nat.strong_induction_on generalizing n with
  | _ s ih =>
    by_cases h : ∃ c, n c ≤ 1
    · exact (ramseyNumber_le_one_iff.2 h).trans (Nat.multinomial_pos _ _)
    · push Not at h
      have : Nonempty K := Fintype.card_pos_iff.1 (by grind)
      have hsum : ∑ c, ramseyNumber (Function.update n c (n c - 1)) ≤
          ∑ c, Nat.multinomial univ (Function.update n c (n c - 1)) := by
        apply sum_le_sum
        intro c _
        exact ih _ (by grind [sum_update_pred_add_one (h c).le]) _ rfl
      rw [← sum_multinomial_update fun c ↦ (h c).le]
      grind [ramseyNumber_add_card_le n h]

omit [DecidableEq K] in
lemma multinomial_le_card_pow_sum (n : K → ℕ) :
    Nat.multinomial univ n ≤ card K ^ ∑ c, n c := by
  classical
  have h := sum_pow_eq_sum_piAntidiag (univ : Finset K) (fun _ ↦ (1 : ℕ)) (∑ c, n c)
  simp only [sum_const, card_univ, smul_eq_mul, mul_one, one_pow, prod_const_one] at h
  rw [h]
  exact single_le_sum (f := fun k ↦ Nat.multinomial univ k) (fun _ _ ↦ Nat.zero_le _)
    (by simp [mem_piAntidiag])

/-! ### The multinomial coefficient of `(k, …, k, k - t)` -/

lemma sum_update_const {k t : ℕ} (i : K) (ht : t ≤ k) :
    ∑ x, Function.update (fun _ : K ↦ k) i (k - t) x = card K * k - t := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos_iff.2 ⟨i⟩ : 0 < card K)
  rw [sum_update_of_mem (mem_univ i), sum_const, sdiff_singleton_eq_erase,
    card_erase_of_mem (mem_univ i), card_univ, smul_eq_mul, hr]
  grind

omit [DecidableEq K] in
lemma le_card_mul (k : ℕ) (i : K) : k ≤ card K * k :=
  Nat.le_mul_of_pos_left k (Fintype.card_pos_iff.2 ⟨i⟩)

/-- Decreasing the last coordinate of `(k, …, k, k - t)` multiplies the multinomial coefficient
by `(k - t) / (r * k - t)`. -/
lemma cast_multinomial_update_const_succ {k t : ℕ} (i : K) (ht : t < k) :
    (Nat.multinomial univ (Function.update (fun _ : K ↦ k) i (k - (t + 1))) : ℝ) =
      Nat.multinomial univ (Function.update (fun _ : K ↦ k) i (k - t)) *
        ((k - t) / (card K * k - t)) := by
  have h := mul_multinomial_eq_sum_mul_multinomial_update
    (n := Function.update (fun _ : K ↦ k) i (k - t)) (c := i) (by grind [Function.update_self])
  rw [Function.update_self, Function.update_idem, sum_update_const i ht.le, Nat.sub_sub] at h
  have hle : (k : ℝ) ≤ card K * k := mod_cast le_card_mul k i
  rw [mul_div_assoc', eq_div_iff (by linarith [(Nat.cast_lt (α := ℝ)).2 ht])]
  have hcast := congr(($h : ℝ))
  push_cast [Nat.cast_sub ht.le, Nat.cast_sub (ht.le.trans (le_card_mul k i))] at hcast
  linarith

lemma sub_div_sub_le_inv_mul_exp {r k t : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (htk : t < k) :
    (k - t) / (r * k - t) ≤ r⁻¹ * exp (-((r - 1) * t / (r * k))) := by
  have hk : 0 < k := ht.trans_lt htk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_le_exp_neg _) (by positivity))
  rw [div_le_iff₀ (by nlinarith), (by field_simp : r⁻¹ * (1 - (r - 1) * t / (r * k)) *
    (r * k - t) = (r * k - (r - 1) * t) * (r * k - t) / (r * (r * k))), le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sq_nonneg t)]

/-- **Lemma A.1**: the multinomial coefficient of `(k, …, k, k - t)` is at most
`exp (-(r - 1) * t * (t - 1) / (2 * r * k)) * r ^ (r * k - t)`. -/
lemma multinomial_update_const_le {k t : ℕ} (i : K) (ht : t ≤ k) :
    (Nat.multinomial univ (Function.update (fun _ : K ↦ k) i (k - t)) : ℝ) ≤
      exp (-(((card K : ℝ) - 1) * (t * (t - 1)) / (2 * card K * k))) *
        (card K : ℝ) ^ (card K * k) / (card K : ℝ) ^ t := by
  have hK : (1 : ℝ) ≤ card K := mod_cast (Fintype.card_pos_iff.2 ⟨i⟩ : 0 < card K)
  induction t with
  | zero =>
    simpa using (Nat.cast_le (α := ℝ)).2 (multinomial_le_card_pow_sum fun _ : K ↦ k)
  | succ t ih =>
    have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.succ_le_of_lt (Nat.zero_lt_of_lt ht))
    rw [cast_multinomial_update_const_succ i ht]
    refine (mul_le_mul (ih (Nat.le_of_succ_le ht))
      (sub_div_sub_le_inv_mul_exp hK t.cast_nonneg (Nat.cast_lt.2 ht)) (div_nonneg
        (sub_nonneg.2 (Nat.cast_le.2 (Nat.le_of_succ_le ht))) (by
          nlinarith [(Nat.cast_lt (α := ℝ)).2 ht])) (by positivity)).trans_eq ?_
    push_cast
    rw [(by ring : -(((card K : ℝ) - 1) * (((t : ℝ) + 1) * ((t : ℝ) + 1 - 1)) /
      (2 * card K * k)) = -(((card K : ℝ) - 1) * (t * (t - 1)) / (2 * card K * k)) +
        -(((card K : ℝ) - 1) * t / (card K * k))), exp_add, pow_succ]
    field_simp

/-- With `r ≥ 2` colours and `3 ≤ t ≤ k`, the Ramsey number of `(k, …, k, k - t)` is at most
`exp (-t ^ 2 / (6 * k)) * r ^ (r * k - t)`. -/
lemma ramseyNumber_update_const_le (hK : 2 ≤ card K) {k t : ℕ} (i : K) (ht : 3 ≤ t)
    (htk : t ≤ k) :
    (ramseyNumber (Function.update (fun _ : K ↦ k) i (k - t)) : ℝ) ≤
      exp (-((t : ℝ) ^ 2 / (6 * k))) * (card K : ℝ) ^ (card K * k - t) := by
  have hr : (2 : ℝ) ≤ card K := mod_cast hK
  have ht' : (3 : ℝ) ≤ t := mod_cast ht
  have hk : (0 : ℝ) < k := by exact_mod_cast (by grind : 0 < k)
  refine ((Nat.cast_le (α := ℝ)).2 (ramseyNumber_le_multinomial hK _)).trans
    ((multinomial_update_const_le i htk).trans ?_)
  rw [pow_sub₀ _ (by positivity) (htk.trans (le_card_mul k i)), mul_div_assoc, ← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hkt : (0 : ℝ) ≤ k * t := by positivity
  nlinarith [mul_nonneg hkt (mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 ht')),
    mul_nonneg hkt (sub_nonneg.2 hr), mul_nonneg hkt (sub_nonneg.2 ht')]

end SimpleGraph
