/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import MulticolourRamsey.GeometricLemma.Constants
public import MulticolourRamsey.GeometricLemma.SpecialFunction
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The tail estimate of the geometric lemma

Let `P` be a finite set with weights `W p ≥ 0` of total `1`, and let `D i : P → ℝ` for `i` in a
set of `r` colours. Suppose that the weighted sum of `f(3 * r * D 1 p, …, 3 * r * D r p)` is
nonnegative, where `f` is the special function of the paper. Then there are `λ ≥ -1` and a colour
`i` such that the set of the `p` with `D i p ≥ λ` and `D j p ≥ -1` for every `j ≠ i` has weight
at least `β * exp (-C * √(λ + 1))`. In the geometric lemma, `P` is the set of pairs `(x, y)`, the
weight of `(x, y)` is `w x * w y` and `D i (x, y)` is the inner product of `σ i x` and `σ i y`.

The paper bounds the expectation of `exp (c * √(M + 1))` on the event `E` that `D i ≥ -1` for
every `i`, where `M` is the maximum of the `D i` and `c = √3 * r ^ (3 / 2)`, by an integral of
the tail probabilities of `M`. Here the elements of `E` are divided according to the integer part
`j` of `∑ i, √(3 * r * D i p + 3 * r)`. For the elements with a given `j`, some `D i p` is at
least `j ^ 2 / (3 * r ^ 3) - 1`, and the bounds for the weights of these sets are summed as a
geometric series.

## Main statements

* `MulticolourRamsey.exists_beta_mul_exp_le_sum_filter`: the statement above.
-/

public section

open Finset Real

namespace MulticolourRamsey

lemma two_mul_le_C_mul_sqrt_sq_div {r : ℕ} (hr : 0 < r) (j : ℕ) :
    2 * (j : ℝ) ≤ C r * √((j : ℝ) ^ 2 / (3 * (r : ℝ) ^ 3)) := by
  have hr' : (0 : ℝ) < r := mod_cast hr
  have h : (j : ℝ) / (2 * r * √r) ≤ √((j : ℝ) ^ 2 / (3 * (r : ℝ) ^ 3)) := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, mul_pow, mul_pow, sq_sqrt hr'.le]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [pow_pos hr' 3])
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h (C_nonneg r))
  rw [C]
  field_simp
  ring

lemma exp_add_one_mul_exp_neg_le (j : ℕ) : exp (j + 1) * exp (-(2 * j)) ≤ 3 * (1 / 2) ^ j := by
  have h1 : exp (-1) ≤ 1 / 2 := by
    rw [exp_neg, one_div]
    exact inv_anti₀ two_pos (by linarith [add_one_le_exp 1])
  rw [← exp_add, (by ring : (j : ℝ) + 1 + -(2 * j) = 1 + j * (-1)), exp_add, exp_natCast_mul]
  exact mul_le_mul exp_one_lt_three.le (pow_le_pow_left₀ (exp_pos _).le h1 j) (by positivity)
    (by norm_num)

lemma sq_mul_three_pow_le_twelve_pow (r : ℕ) : (r : ℝ) ^ 2 * 3 ^ r ≤ 12 ^ r := by
  rw [(by norm_num : (12 : ℝ) = 2 ^ 2 * 3), mul_pow, ← pow_mul, mul_comm 2 r, pow_mul]
  gcongr
  exact_mod_cast Nat.lt_two_pow_self.le

lemma one_add_six_mul_lt_three_pow {r : ℕ} (hr : 0 < r) :
    1 + 6 * ((r : ℝ) ^ 2 * 3 ^ r) < 3 ^ (4 * r) := by
  rw [pow_mul, (by norm_num : (3 : ℝ) ^ 4 = 12 * (27 / 4)), mul_pow]
  linarith [sq_mul_three_pow_le_twelve_pow r, le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 12) hr.ne',
    mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 27 / 4) hr.ne')
      (by positivity : (0 : ℝ) ≤ 12 ^ r)]

/-- The inequality `β + 3 ^ r * r * (6 * r * β) < 1`, which ends the proof of the geometric
lemma. -/
lemma beta_add_lt_one {r : ℕ} (hr : 0 < r) :
    beta r + 3 ^ r * r * (6 * r * beta r) < 1 := by
  rw [beta]
  field_simp
  linarith [one_add_six_mul_lt_three_pow hr]

variable {γ K : Type*} [Fintype K]

/-- The sum `∑ i, √(3 * r * D i p + 3 * r)` in the exponent of the first bound of Lemma 3.3. -/
noncomputable def sqrtSum (D : K → γ → ℝ) (p : γ) : ℝ :=
  ∑ i, √(3 * Fintype.card K * D i p + 3 * Fintype.card K)

lemma sqrtSum_nonneg (D : K → γ → ℝ) (p : γ) : 0 ≤ sqrtSum D p :=
  sum_nonneg fun _ _ ↦ sqrt_nonneg _

/-- If `D i p ≥ -1` for every `i` and `∑ i, √(3 * r * D i p + 3 * r) ≥ j`, then some `D i p` is
at least `j ^ 2 / (3 * r ^ 3) - 1`. -/
lemma exists_sq_div_sub_one_le [Nonempty K] {D : K → γ → ℝ} {p : γ} {j : ℕ}
    (hD : ∀ i, -1 ≤ D i p) (hj : (j : ℝ) ≤ sqrtSum D p) :
    ∃ i, (j : ℝ) ^ 2 / (3 * (Fintype.card K : ℝ) ^ 3) - 1 ≤ D i p := by
  have hr : (0 : ℝ) < Fintype.card K := mod_cast Fintype.card_pos
  obtain ⟨i, -, hi⟩ := exists_le_of_sum_le univ_nonempty
    (f := fun _ : K ↦ (j : ℝ) / Fintype.card K)
    (g := fun i ↦ √(3 * Fintype.card K * D i p + 3 * Fintype.card K))
    (by simpa [sqrtSum, mul_div_cancel₀ _ hr.ne'] using hj)
  have h := (le_sqrt (by positivity) (by nlinarith [hD i])).1 hi
  rw [div_pow, div_le_iff₀ (by positivity)] at h
  refine ⟨i, ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  linarith

variable [DecidableEq K] {P : Finset γ} {W : γ → ℝ} {D : K → γ → ℝ}

/-- Lemma 3.3 at the point `(3 * r * D i p)_i`, multiplied by a weight `w ≥ 0`. -/
lemma mul_specialFun_le_ite [Nonempty K] {w : ℝ} (hw : 0 ≤ w) {p : γ} :
    w * specialFun (fun i ↦ 3 * Fintype.card K * D i p) ≤
      if ∀ i, -1 ≤ D i p then
        3 ^ Fintype.card K * Fintype.card K * (w * exp (sqrtSum D p)) else -w := by
  have hr : (0 : ℝ) < Fintype.card K := mod_cast Fintype.card_pos
  split_ifs with h
  · rw [sqrtSum]
    linarith [mul_le_mul_of_nonneg_left (specialFun_le (fun i ↦ 3 * Fintype.card K * D i p)
      (a := 3 * Fintype.card K) (by positivity)) hw]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hi' : 3 * Fintype.card K * D i p < -(3 * Fintype.card K) := by nlinarith
    linarith [mul_le_mul_of_nonneg_left
      (specialFun_le_neg_one (z := fun i ↦ 3 * Fintype.card K * D i p) hi') hw]

/-- The inequality `1 - ℙ(E) ≤ 3 ^ r * r * 𝔼[exp (∑ i, √(Z_i + 3 * r)) 𝟙_E]` of the proof of
Lemma 3.1, which follows from Lemma 3.3 and `𝔼 f(Z_1, …, Z_r) ≥ 0`. -/
lemma one_sub_sum_filter_le [Nonempty K] (hW : ∀ p ∈ P, 0 ≤ W p) (hW1 : ∑ p ∈ P, W p = 1)
    (hf : 0 ≤ ∑ p ∈ P, W p * specialFun fun i ↦ 3 * Fintype.card K * D i p) :
    1 - ∑ p ∈ P with ∀ i, -1 ≤ D i p, W p ≤ 3 ^ Fintype.card K * Fintype.card K *
      ∑ p ∈ P with ∀ i, -1 ≤ D i p, W p * exp (sqrtSum D p) := by
  have h : 0 ≤ ∑ p ∈ P, if ∀ i, -1 ≤ D i p then
      3 ^ Fintype.card K * Fintype.card K * (W p * exp (sqrtSum D p)) else -W p := by
    refine hf.trans ?_
    apply sum_le_sum
    intro p hp
    exact mul_specialFun_le_ite (hW p hp)
  rw [sum_ite, sum_neg_distrib, ← mul_sum] at h
  linarith [sum_filter_add_sum_filter_not P (fun p ↦ ∀ i, -1 ≤ D i p) W]

/-- The weight of the event `E` is at most `β` if the conclusion of Lemma 3.1 fails for
`λ = -1`. -/
lemma sum_filter_forall_le [Nonempty K]
    (H : ∀ (l : ℝ) (i : K), -1 ≤ l → ∑ p ∈ P with l ≤ D i p ∧ ∀ j, j ≠ i → -1 ≤ D j p, W p ≤
      beta (Fintype.card K) * exp (-C (Fintype.card K) * √(l + 1))) :
    ∑ p ∈ P with ∀ i, -1 ≤ D i p, W p ≤ beta (Fintype.card K) := by
  obtain ⟨i⟩ := ‹Nonempty K›
  have h := H (-1) i le_rfl
  rw [neg_add_cancel, sqrt_zero, mul_zero, exp_zero, mul_one] at h
  refine (le_of_eq ?_).trans h
  congr 1
  apply filter_congr
  grind

/-- The elements `p` of `E` with `⌊∑ i, √(3 * r * D i p + 3 * r)⌋ = j` have
`D i p ≥ j ^ 2 / (3 * r ^ 3) - 1` for some colour `i`, so their weight is at most the sum over
`i` of the weights of these sets. -/
lemma sum_filter_floor_eq_le_sum [Nonempty K] (hW : ∀ p ∈ P, 0 ≤ W p) (j : ℕ) :
    ∑ p ∈ P with (∀ i, -1 ≤ D i p) ∧ ⌊sqrtSum D p⌋₊ = j, W p ≤
      ∑ i, ∑ p ∈ P with (j : ℝ) ^ 2 / (3 * (Fintype.card K : ℝ) ^ 3) - 1 ≤ D i p ∧
        ∀ j, j ≠ i → -1 ≤ D j p, W p := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  split_ifs with h
  · obtain ⟨hD, rfl⟩ := h
    obtain ⟨i, hi⟩ := exists_sq_div_sub_one_le hD (Nat.floor_le (sqrtSum_nonneg D p))
    refine le_trans ?_ (single_le_sum (fun i _ ↦ ite_nonneg (hW p hp) le_rfl) (mem_univ i))
    simp [hi, hD]
  · apply sum_nonneg
    intro i _
    exact ite_nonneg (hW p hp) le_rfl

/-- The weight of the set of the elements of `E` with `⌊∑ i, √(3 * r * D i p + 3 * r)⌋ = j` is at
most `r * β * exp (-2 * j)` if the conclusion of Lemma 3.1 fails. -/
lemma sum_filter_floor_eq_le [Nonempty K] (hW : ∀ p ∈ P, 0 ≤ W p)
    (H : ∀ (l : ℝ) (i : K), -1 ≤ l → ∑ p ∈ P with l ≤ D i p ∧ ∀ j, j ≠ i → -1 ≤ D j p, W p ≤
      beta (Fintype.card K) * exp (-C (Fintype.card K) * √(l + 1))) (j : ℕ) :
    ∑ p ∈ P with (∀ i, -1 ≤ D i p) ∧ ⌊sqrtSum D p⌋₊ = j, W p ≤
      Fintype.card K * beta (Fintype.card K) * exp (-(2 * j)) := by
  refine (sum_filter_floor_eq_le_sum hW j).trans <|
    (sum_le_sum (g := fun _ ↦ beta (Fintype.card K) * exp (-(2 * j))) ?_).trans_eq
      (by simp [mul_assoc])
  intro i _
  refine (H _ i (by linarith [(by positivity : (0 : ℝ) ≤ j ^ 2 / (3 * Fintype.card K ^ 3))]))
    |>.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (beta_pos _).le)
  rw [sub_add_cancel]
  linarith [two_mul_le_C_mul_sqrt_sq_div (Fintype.card_pos (α := K)) j]

/-- The elements of `E` with `⌊∑ i, √(3 * r * D i p + 3 * r)⌋ = j` contribute at most
`3 * r * β * 2 ^ (-j)` to `𝔼[exp (⌊∑ i, √(Z_i + 3 * r)⌋ + 1) 𝟙_E]` if the conclusion of
Lemma 3.1 fails. -/
lemma sum_filter_floor_eq_mul_exp_le [Nonempty K] (hW : ∀ p ∈ P, 0 ≤ W p)
    (H : ∀ (l : ℝ) (i : K), -1 ≤ l → ∑ p ∈ P with l ≤ D i p ∧ ∀ j, j ≠ i → -1 ≤ D j p, W p ≤
      beta (Fintype.card K) * exp (-C (Fintype.card K) * √(l + 1))) (j : ℕ) :
    ∑ p ∈ P.filter (fun p ↦ ∀ i, -1 ≤ D i p) with ⌊sqrtSum D p⌋₊ = j,
      W p * exp (⌊sqrtSum D p⌋₊ + 1) ≤
        3 * (Fintype.card K * beta (Fintype.card K)) * (1 / 2) ^ j := by
  have h : ∑ p ∈ P with (∀ i, -1 ≤ D i p) ∧ ⌊sqrtSum D p⌋₊ = j,
      W p * exp (⌊sqrtSum D p⌋₊ + 1) =
        exp (j + 1) * ∑ p ∈ P with (∀ i, -1 ≤ D i p) ∧ ⌊sqrtSum D p⌋₊ = j, W p := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    obtain ⟨-, -, hj⟩ := mem_filter.1 hp
    rw [hj, mul_comm]
  rw [filter_filter, h]
  nlinarith [mul_le_mul_of_nonneg_left (sum_filter_floor_eq_le hW H j) (exp_pos (j + 1)).le,
    mul_le_mul_of_nonneg_left (exp_add_one_mul_exp_neg_le j)
      (mul_nonneg (Nat.cast_nonneg (Fintype.card K)) (beta_pos (Fintype.card K)).le)]

/-- The bound `𝔼[exp (∑ i, √(Z_i + 3 * r)) 𝟙_E] ≤ 6 * r * β` if the conclusion of Lemma 3.1
fails. -/
lemma sum_filter_mul_exp_sqrtSum_le [Nonempty K] (hW : ∀ p ∈ P, 0 ≤ W p)
    (H : ∀ (l : ℝ) (i : K), -1 ≤ l → ∑ p ∈ P with l ≤ D i p ∧ ∀ j, j ≠ i → -1 ≤ D j p, W p ≤
      beta (Fintype.card K) * exp (-C (Fintype.card K) * √(l + 1))) :
    ∑ p ∈ P with ∀ i, -1 ≤ D i p, W p * exp (sqrtSum D p) ≤
      6 * Fintype.card K * beta (Fintype.card K) := by
  have h : ∑ p ∈ P with ∀ i, -1 ≤ D i p, W p * exp (sqrtSum D p) ≤
      ∑ p ∈ P with ∀ i, -1 ≤ D i p, W p * exp (⌊sqrtSum D p⌋₊ + 1) := by
    gcongr with p hp
    · exact hW p (mem_of_mem_filter p hp)
    · exact (Nat.lt_floor_add_one _).le
  rw [← sum_fiberwise_of_maps_to (g := fun p ↦ ⌊sqrtSum D p⌋₊)
    (t := (P.filter fun p ↦ ∀ i, -1 ≤ D i p).image fun p ↦ ⌊sqrtSum D p⌋₊)
    (fun p hp ↦ mem_image_of_mem _ hp) fun p ↦ W p * exp (⌊sqrtSum D p⌋₊ + 1)] at h
  refine h.trans ((sum_le_sum fun j _ ↦ sum_filter_floor_eq_mul_exp_le hW H j).trans ?_)
  rw [← mul_sum]
  nlinarith [mul_le_mul_of_nonneg_left ((summable_geometric_two.sum_le_tsum
    ((P.filter fun p ↦ ∀ i, -1 ≤ D i p).image fun p ↦ ⌊sqrtSum D p⌋₊)
      fun _ _ ↦ by positivity).trans_eq tsum_geometric_two)
    (mul_nonneg (Nat.cast_nonneg (Fintype.card K)) (beta_pos (Fintype.card K)).le)]

/-- The tail estimate of the geometric lemma: if the weighted sum of the special function at
`3 * r * D i p` is nonnegative, then there are `λ ≥ -1` and a colour `i` such that the set of the
`p` with `D i p ≥ λ` and `D j p ≥ -1` for every `j ≠ i` has weight at least
`β * exp (-C * √(λ + 1))`. -/
lemma exists_beta_mul_exp_le_sum_filter [Nonempty K] (hW : ∀ p ∈ P, 0 ≤ W p)
    (hW1 : ∑ p ∈ P, W p = 1)
    (hf : 0 ≤ ∑ p ∈ P, W p * specialFun fun i ↦ 3 * Fintype.card K * D i p) :
    ∃ (l : ℝ) (i : K), -1 ≤ l ∧
      beta (Fintype.card K) * exp (-C (Fintype.card K) * √(l + 1)) ≤
        ∑ p ∈ P with l ≤ D i p ∧ ∀ j, j ≠ i → -1 ≤ D j p, W p := by
  by_contra! H
  linarith [one_sub_sum_filter_le hW hW1 hf, sum_filter_forall_le fun l i hl ↦ (H l i hl).le,
    beta_add_lt_one (Fintype.card_pos (α := K)),
    mul_le_mul_of_nonneg_left (sum_filter_mul_exp_sqrtSum_le hW fun l i hl ↦ (H l i hl).le)
      (by positivity : (0 : ℝ) ≤ 3 ^ Fintype.card K * Fintype.card K)]

end MulticolourRamsey
