/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import MulticolourRamsey.GeometricLemma.GramKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# The special function of the geometric lemma

The paper defines `cosh √x` for every real `x` by the power series `∑ x ^ n / (2 * n)!`, and

`f(x_1, …, x_r) = ∑ j, x_j * ∏ i ≠ j, (2 + cosh √(x_i))`.

The coefficients of the power series of `f` are nonnegative. Lemma 3.3 of the paper states that
`f(x) ≤ 3 ^ r * r * exp (∑ i, √(x_i + 3 * r))` if `x_i ≥ -3 * r` for every `i`, and that
`f(x) ≤ -1` otherwise.

## Main definitions

* `MulticolourRamsey.coshSqrt`: the function `cosh √x`, equal to `cos √(-x)` for `x < 0`.
* `MulticolourRamsey.specialFun`: the function `f`, for a finite type of colours.
* `MulticolourRamsey.specialFunTrunc`: the function `f` with the power series truncated.

## Main statements

* `MulticolourRamsey.hasSum_coshSqrt`: the power series of `coshSqrt`.
* `MulticolourRamsey.specialFun_le`, `MulticolourRamsey.specialFun_le_neg_one`: Lemma 3.3. The
  first bound holds for every `x`, with the convention `√y = 0` for `y < 0`.
* `MulticolourRamsey.sum_mul_mul_specialFun_nonneg`: the sum of `w x * w y * f(k x y)` over the
  pairs of elements of a finite set is nonnegative if `k i` is a Gram kernel for every `i`.
-/

@[expose] public section

open Finset Real Filter Topology
open scoped Nat

namespace MulticolourRamsey

/-- The function `cosh √x`, defined for every real `x` by the power series
`∑ x ^ n / (2 * n)!`. For `x < 0` it is `cos √(-x)`. -/
noncomputable def coshSqrt (x : ℝ) : ℝ := if 0 ≤ x then cosh √x else cos √(-x)

lemma coshSqrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) : coshSqrt x = cosh √x := by
  simp [coshSqrt, hx]

lemma coshSqrt_of_neg {x : ℝ} (hx : x < 0) : coshSqrt x = cos √(-x) := by
  simp [coshSqrt, hx.not_ge]

lemma hasSum_coshSqrt (x : ℝ) : HasSum (fun n : ℕ ↦ x ^ n / (2 * n)!) (coshSqrt x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [coshSqrt_of_nonneg hx]
    convert hasSum_cosh √x using 3 with n
    rw [pow_mul, sq_sqrt hx]
  · rw [coshSqrt_of_neg hx]
    convert hasSum_cos √(-x) using 3 with n
    rw [pow_mul, sq_sqrt (neg_nonneg.2 hx.le), ← mul_pow, neg_one_mul, neg_neg]

/-- For `x ≥ 0`, the partial sums of the power series of `coshSqrt` are lower bounds. -/
lemma sum_range_le_coshSqrt {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ n ∈ range N, x ^ n / (2 * n)! ≤ coshSqrt x :=
  sum_le_hasSum _ (fun _ _ ↦ by positivity) (hasSum_coshSqrt x)

lemma one_le_two_add_coshSqrt (x : ℝ) : 1 ≤ 2 + coshSqrt x := by
  rcases le_or_gt 0 x with hx | hx
  · linarith [sum_range_le_coshSqrt hx 0]
  · linarith [coshSqrt_of_neg hx, neg_one_le_cos √(-x)]

lemma two_add_coshSqrt_le_three {x : ℝ} (hx : x < 0) : 2 + coshSqrt x ≤ 3 := by
  linarith [coshSqrt_of_neg hx, cos_le_one √(-x)]

lemma two_add_coshSqrt_le (x : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    2 + coshSqrt x ≤ 3 * exp √(x + a) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [coshSqrt_of_nonneg hx, cosh_eq]
    linarith [exp_le_exp.2 (sqrt_le_sqrt (le_add_of_nonneg_right ha : x ≤ x + a)),
      one_le_exp (sqrt_nonneg x), exp_le_exp.2 (neg_le_self (sqrt_nonneg x))]
  · linarith [two_add_coshSqrt_le_three hx, one_le_exp (sqrt_nonneg (x + a))]

lemma le_two_add_coshSqrt (x : ℝ) : x ≤ 2 + coshSqrt x := by
  rcases le_or_gt 0 x with hx | hx
  · have h := sum_range_le_coshSqrt hx 3
    norm_num [sum_range_succ, Nat.factorial] at h
    nlinarith [sq_nonneg (x - 6)]
  · linarith [one_le_two_add_coshSqrt x]

variable {K : Type*} [Fintype K]

lemma one_le_prod_two_add_coshSqrt (z : K → ℝ) : 1 ≤ ∏ i, (2 + coshSqrt (z i)) :=
  one_le_prod₀ fun _ _ ↦ one_le_two_add_coshSqrt _

lemma prod_two_add_coshSqrt_le (z : K → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    ∏ i, (2 + coshSqrt (z i)) ≤ 3 ^ Fintype.card K * exp (∑ i, √(z i + a)) := by
  rw [exp_sum, Fintype.card, ← prod_const, ← prod_mul_distrib]
  apply prod_le_prod₀ <;> intro i _
  · linarith [one_le_two_add_coshSqrt (z i)]
  · exact two_add_coshSqrt_le _ ha

lemma div_two_add_coshSqrt_le_one (x : ℝ) : x / (2 + coshSqrt x) ≤ 1 :=
  div_le_one_of_le₀ (le_two_add_coshSqrt x) (zero_le_one.trans (one_le_two_add_coshSqrt x))

variable [DecidableEq K]

/-- The function `f(x) = ∑ j, x_j * ∏ i ≠ j, (2 + cosh √(x_i))` of the paper. -/
noncomputable def specialFun (z : K → ℝ) : ℝ :=
  ∑ j, z j * ∏ i ∈ univ.erase j, (2 + coshSqrt (z i))

/-- The function `specialFun` with the power series of `cosh √x` replaced by its first `N`
terms. It is a polynomial with nonnegative coefficients. -/
noncomputable def specialFunTrunc (N : ℕ) (z : K → ℝ) : ℝ :=
  ∑ j, z j * ∏ i ∈ univ.erase j, (2 + ∑ n ∈ range N, z i ^ n / (2 * n)!)

lemma tendsto_specialFunTrunc (z : K → ℝ) :
    Tendsto (fun N ↦ specialFunTrunc N z) atTop (𝓝 (specialFun z)) :=
  tendsto_finsetSum _ fun _ _ ↦ tendsto_const_nhds.mul <| tendsto_finsetProd _ fun i _ ↦
    tendsto_const_nhds.add (hasSum_coshSqrt (z i)).tendsto_sum_nat

lemma specialFun_eq (z : K → ℝ) :
    specialFun z = (∏ i, (2 + coshSqrt (z i))) * ∑ j, z j / (2 + coshSqrt (z j)) := by
  rw [specialFun, mul_sum]
  congr 1 with j
  have hj := one_le_two_add_coshSqrt (z j)
  rw [← mul_prod_erase univ _ (mem_univ j)]
  field_simp

/-- **Lemma 3.3**, the first bound. -/
lemma specialFun_le (z : K → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    specialFun z ≤ 3 ^ Fintype.card K * Fintype.card K * exp (∑ i, √(z i + a)) := by
  rw [specialFun_eq]
  nlinarith [prod_two_add_coshSqrt_le z ha, one_le_prod_two_add_coshSqrt z,
    (Nat.cast_nonneg (Fintype.card K) : (0 : ℝ) ≤ _),
    (by simpa using sum_le_sum fun j (_ : j ∈ univ) ↦ div_two_add_coshSqrt_le_one (z j) :
      ∑ j, z j / (2 + coshSqrt (z j)) ≤ Fintype.card K)]

/-- **Lemma 3.3**, the second bound. -/
lemma specialFun_le_neg_one {z : K → ℝ} {i : K} (hi : z i < -(3 * Fintype.card K)) :
    specialFun z ≤ -1 := by
  have hrest : ∑ j ∈ univ.erase i, z j / (2 + coshSqrt (z j)) ≤ Fintype.card K - 1 := by
    simpa [card_erase_of_mem, Nat.cast_pred (Fintype.card_pos_iff.2 ⟨i⟩)] using
      sum_le_sum fun j (_ : j ∈ univ.erase i) ↦ div_two_add_coshSqrt_le_one (z j)
  have hi' : z i / (2 + coshSqrt (z i)) ≤ z i / 3 := by
    rw [div_le_div_iff₀ (zero_lt_one.trans_le (one_le_two_add_coshSqrt _)) three_pos]
    nlinarith [two_add_coshSqrt_le_three (hi.trans_le (by simp))]
  rw [specialFun_eq, ← add_sum_erase univ _ (mem_univ i)]
  nlinarith [one_le_prod_two_add_coshSqrt z]

/-- The truncations of `specialFun` map Gram kernels to a Gram kernel. -/
lemma IsGram.specialFunTrunc {α : Type*} {k : K → α → α → ℝ} (hk : ∀ i, IsGram (k i)) (N : ℕ) :
    IsGram fun x y ↦ specialFunTrunc N fun i ↦ k i x y := by
  simp only [MulticolourRamsey.specialFunTrunc, div_eq_mul_inv]
  exact IsGram.sum fun j _ ↦ (hk j).mul <| IsGram.prod fun i _ ↦
    (IsGram.const zero_le_two).add <| IsGram.sum fun n _ ↦
      ((hk i).pow n).mul (IsGram.const (by positivity))

/-- The sum of `w x * w y * specialFun (fun i ↦ k i x y)` over the pairs of elements of a finite
set is nonnegative if every `k i` is a Gram kernel. This is the inequality
`𝔼 f(Z_1, …, Z_r) ≥ 0` in the proof of Lemma 3.1. -/
lemma sum_mul_mul_specialFun_nonneg {α : Type*} {k : K → α → α → ℝ} (hk : ∀ i, IsGram (k i))
    (s : Finset α) (w : α → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * specialFun fun i ↦ k i x y :=
  ge_of_tendsto'
    (tendsto_finsetSum _ fun _ _ ↦ tendsto_finsetSum _ fun _ _ ↦
      (tendsto_specialFunTrunc _).const_mul _)
    fun N ↦ (IsGram.specialFunTrunc hk N).sum_mul_mul_nonneg s w

end MulticolourRamsey
