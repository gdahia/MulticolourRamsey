/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The numerical estimates of the proof of the upper bound

The proof of Theorem 5.1 of the paper, for `r ≥ 2` colours and `k ≥ 2 ^ 200 * r ^ 20`, uses the
constants `ε = 2 ^ (-50) * r ^ (-4)`, `δ = 2 ^ (-160) * r ^ (-12)`, `μ = 2 ^ 30 * r ^ 3`,
`p = 1 / r - 2 * ε` and `t = 2 ^ (-40) * r ^ (-3) * k`. This file contains the inequalities
between real numbers that the proof needs. Here `t` is the integer part of
`2 ^ (-40) * r ^ (-3) * k`, so that `k / (2 ^ 41 * r ^ 3) ≤ t ≤ k / (2 ^ 40 * r ^ 3)`.

## Main definitions

* `MulticolourRamsey.UpperBound.epsilon`: the constant `ε`.
* `MulticolourRamsey.UpperBound.delta`: the constant `δ`.
* `MulticolourRamsey.UpperBound.t`: the integer `t`.

## Main statements

* `MulticolourRamsey.UpperBound.pow_sub_le_of_epsilon_sq_mul_le`: the estimate for the case of
  many Erdős–Szekeres steps.
* `MulticolourRamsey.UpperBound.pow_div_le_t`, `MulticolourRamsey.UpperBound.div_rpow_le` and
  `MulticolourRamsey.UpperBound.exp_div_pow_mul_le`: the three numerical hypotheses of the book
  theorem.
-/

@[expose] public section

open Real

namespace MulticolourRamsey.UpperBound

/-- The constant `ε = 2 ^ (-50) * r ^ (-4)` of the proof of Theorem 5.1. -/
noncomputable def epsilon (r : ℕ) : ℝ := ((2 : ℝ) ^ 50 * (r : ℝ) ^ 4)⁻¹

/-- The constant `δ = 2 ^ (-160) * r ^ (-12)` of Theorem 5.1. -/
noncomputable def delta (r : ℕ) : ℝ := ((2 : ℝ) ^ 160 * (r : ℝ) ^ 12)⁻¹

/-- The size `t` of the clique of the book in the proof of Theorem 5.1: the integer part of
`2 ^ (-40) * r ^ (-3) * k`. -/
def t (r k : ℕ) : ℕ := k / (2 ^ 40 * r ^ 3)

/-! ### Two bounds for the exponential -/

lemma exp_half_le_one_add {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) : exp (y / 2) ≤ 1 + y := by
  refine (exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma exp_neg_le_one_sub {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    exp (-z) ≤ 1 - 2 / 3 * z := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos z)]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp z) (by linarith : 0 ≤ 1 - 2 / 3 * z)]

/-! ### Three identities and inequalities between products -/

lemma le_div_mul_of_two_le_mul {Q Rs O D : ℝ} (hQ : 0 ≤ Q) (hRs : 0 < Rs) (h : 2 ≤ O * D) :
    Q ≤ O / Rs * (D * (Q * Rs) / 2) := by
  rw [(by field_simp : O / Rs * (D * (Q * Rs) / 2) = O * D / 2 * Q)]
  exact le_mul_of_one_le_left hQ (by linarith)

lemma le_div_mul_of_one_le_mul {Q Rk Rs R O D : ℝ} (hQ : 0 ≤ Q) (hRs : 0 < Rs) (hR : 2 ≤ R)
    (hO : 1 ≤ O) (hD : 1 ≤ D * Rk) : Q ≤ O / Rs * (D * (Q * (Rk * Rs * R)) / 2) := by
  rw [(by field_simp : O / Rs * (D * (Q * (Rk * Rs * R)) / 2) = O * (D * Rk) * (R / 2) * Q)]
  exact le_mul_of_one_le_left hQ
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hO hD) (by linarith))

lemma div_mul_le_div_mul_of_mul_le {E P G Q Rt Rs O D : ℝ} (hP : 0 < P) (hRs : 0 < Rs)
    (hQ : 0 ≤ Q) (hRt : 0 ≤ Rt) (hD : 0 ≤ D) (hO : 1 ≤ O)
    (h : E * G * 2 * Rs ≤ D * (P * Rt)) : E / P * (G * Q) ≤ O / Rs * (D * (Q * Rt) / 2) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hP hRs]
  nlinarith [mul_le_mul_of_nonneg_right h hQ,
    mul_nonneg (sub_nonneg.2 hO) (mul_nonneg (mul_nonneg hD (mul_nonneg hP.le hRt)) hQ)]

variable {r k : ℕ}

/-! ### The constants -/

lemma epsilon_pos (hr : 2 ≤ r) : 0 < epsilon r := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  unfold epsilon
  positivity

lemma delta_pos (hr : 2 ≤ r) : 0 < delta r := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  unfold delta
  positivity

lemma epsilon_mul_cast_le (hr : 2 ≤ r) : epsilon r * r ≤ (2 ^ 50)⁻¹ := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  rw [epsilon, inv_mul_le_iff₀ (by positivity)]
  nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ r) (by norm_num : 1 ≤ 4)]

lemma epsilon_le (hr : 2 ≤ r) : epsilon r ≤ (2 ^ 50)⁻¹ := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  nlinarith [epsilon_mul_cast_le hr, epsilon_pos hr]

lemma epsilon_pow_three (hr : 2 ≤ r) : epsilon r ^ 3 = 2 ^ 10 * delta r := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  unfold epsilon delta
  field_simp

lemma one_le_delta_mul (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) : 1 ≤ delta r * k := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hκ : (2 : ℝ) ^ 200 * (r : ℝ) ^ 20 ≤ k := mod_cast hk
  rw [delta, inv_mul_eq_div, one_le_div (by positivity)]
  nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ r) (by norm_num : 12 ≤ 20),
    pow_pos (by linarith : (0 : ℝ) < r) 20]

lemma exp_delta_mul_le (hr : 2 ≤ r) (k : ℕ) : exp (delta r * k) ≤ (r : ℝ) ^ k := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hδ : delta r ≤ 1 / 2 := by
    rw [delta, one_div]
    refine inv_anti₀ (by norm_num) ?_
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ r) (n := 12)]
  rw [mul_comm, exp_nat_mul]
  refine pow_le_pow_left₀ (exp_pos _).le (le_trans ?_ hR) k
  refine (exp_bound_div_one_sub_of_interval (delta_pos hr).le (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma two_le_exp_neg_mul_pow (hr : 2 ≤ r) (hk : 1 ≤ k) :
    2 ≤ exp (-(delta r * k)) * (r : ℝ) ^ (r * k) := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hle : k + 1 ≤ r * k := by grind [Nat.mul_le_mul_right k hr]
  have h1 : 1 ≤ exp (-(delta r * k)) * (r : ℝ) ^ k := by
    rw [exp_neg, inv_mul_eq_div, one_le_div (exp_pos _)]
    exact exp_delta_mul_le hr k
  rw [← Nat.sub_add_cancel hle, pow_add, pow_succ]
  linarith [mul_le_mul (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith : (1 : ℝ) ≤ r) (n := r * k - (k + 1))) h1) hR (by norm_num)
    (by positivity)]

/-- The density `p = 1 / r - 2 * ε` is at least `1 / (2 * r)`. -/
lemma inv_two_mul_le (hr : 2 ≤ r) : (2 * (r : ℝ))⁻¹ ≤ 1 / r - 2 * epsilon r := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have h := epsilon_mul_cast_le hr
  rw [(by ring : (1 : ℝ) / r = (2 * (r : ℝ))⁻¹ + (2 * (r : ℝ))⁻¹), le_sub_iff_add_le,
    add_le_add_iff_left, ← one_div, le_div_iff₀ (by positivity)]
  nlinarith

lemma sub_two_mul_epsilon_pos (hr : 2 ≤ r) : 0 < 1 / (r : ℝ) - 2 * epsilon r := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  exact lt_of_lt_of_le (by positivity) (inv_two_mul_le hr)

lemma exp_neg_le_sub_mul (hr : 2 ≤ r) :
    exp (-(3 * epsilon r * r)) ≤ (1 / (r : ℝ) - 2 * epsilon r) * r := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have h := epsilon_mul_cast_le hr
  have hε := epsilon_pos hr
  refine (exp_neg_le_one_sub (by positivity) (by nlinarith)).trans_eq ?_
  field_simp

/-! ### The number `t` -/

lemma t_le (r k : ℕ) : t r k ≤ k :=
  Nat.div_le_self _ _

lemma mul_t_le (r k : ℕ) : (2 : ℝ) ^ 40 * (r : ℝ) ^ 3 * t r k ≤ k := by
  rw [mul_comm]
  exact_mod_cast Nat.div_mul_le_self k (2 ^ 40 * r ^ 3)

lemma le_mul_t (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    (k : ℝ) ≤ 2 ^ 41 * (r : ℝ) ^ 3 * t r k := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hκ : (2 : ℝ) ^ 200 * (r : ℝ) ^ 20 ≤ k := mod_cast hk
  have hlt : (k : ℝ) < 2 ^ 40 * (r : ℝ) ^ 3 * (t r k + 1) :=
    mod_cast Nat.lt_mul_div_succ k (by positivity : 0 < 2 ^ 40 * r ^ 3)
  nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ r) (by norm_num : 3 ≤ 20),
    pow_pos (by linarith : (0 : ℝ) < r) 20]

lemma le_t (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    (2 : ℝ) ^ 159 * (r : ℝ) ^ 17 ≤ t r k := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hκ : (2 : ℝ) ^ 200 * (r : ℝ) ^ 20 ≤ k := mod_cast hk
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 ^ 41 * (r : ℝ) ^ 3)
  exact le_trans (le_of_eq (by ring)) (hκ.trans (le_mul_t hr hk))

lemma three_le_t (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) : 3 ≤ t r k := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  exact_mod_cast le_trans (by nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ r) (n := 17)] :
    (3 : ℝ) ≤ 2 ^ 159 * (r : ℝ) ^ 17) (le_t hr hk)

lemma epsilon_mul_le_t (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    epsilon r * k ≤ t r k := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hε := epsilon_pos hr
  have h1 : epsilon r * (2 ^ 41 * (r : ℝ) ^ 3) ≤ 1 := by
    rw [epsilon, inv_mul_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ r) (by norm_num : 3 ≤ 4),
      pow_pos (by linarith : (0 : ℝ) < r) 4]
  nlinarith [mul_le_mul_of_nonneg_left (le_mul_t hr hk) hε.le,
    mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) (t r k))]

/-- The first numerical hypothesis of the book theorem: `t ≥ μ ^ 5 / p ^ 2`. -/
lemma pow_div_le_t (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    (2 ^ 30 * (r : ℝ) ^ 3) ^ 5 / (1 / (r : ℝ) - 2 * epsilon r) ^ 2 ≤ t r k := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hp := sub_two_mul_epsilon_pos hr
  have hp2 : ((2 * (r : ℝ))⁻¹) ^ 2 ≤ (1 / (r : ℝ) - 2 * epsilon r) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (inv_two_mul_le hr) 2
  rw [div_le_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul (le_t hr hk) hp2 (by positivity) (Nat.cast_nonneg _))
  rw [(by field_simp : (2 : ℝ) ^ 159 * (r : ℝ) ^ 17 * ((2 * (r : ℝ))⁻¹) ^ 2 =
    2 ^ 157 * (r : ℝ) ^ 15)]
  nlinarith [pow_pos (by linarith : (0 : ℝ) < r) 15]

/-! ### Many Erdős–Szekeres steps -/

lemma two_mul_exp_le_one_add_pow (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) {s : ℕ}
    (hs : epsilon r ^ 2 * k ≤ s) :
    2 * exp (delta r * k) ≤ (1 + epsilon r) ^ s := by
  have hε := epsilon_pos hr
  have h3 : epsilon r ^ 3 * k = 2 ^ 10 * delta r * k := by rw [epsilon_pow_three hr]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le
    (exp_half_le_one_add hε.le ((epsilon_le hr).trans (by norm_num))) s)
  rw [← exp_nat_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1) (exp_pos _).le) ?_
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ epsilon r / 2),
    one_le_delta_mul hr hk]

/-- If at least `ε ^ 2 * k` Erdős–Szekeres steps were taken, the remaining set is larger than
the bound of Erdős and Szekeres for the Ramsey number that is left. -/
lemma pow_sub_le_of_epsilon_sq_mul_le (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) {s : ℕ}
    (hs : epsilon r ^ 2 * k ≤ s) (hsk : s ≤ r * k) :
    (r : ℝ) ^ (r * k - s) ≤ ((1 + epsilon r) / r) ^ s *
      (exp (-(delta r * k)) * (r : ℝ) ^ (r * k) / 2) := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have h := two_mul_exp_le_one_add_pow hr hk hs
  rw [div_pow, ← Nat.sub_add_cancel hsk, pow_add, Nat.add_sub_cancel]
  refine le_div_mul_of_two_le_mul (by positivity) (by positivity) ?_
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact h

/-! ### Few Erdős–Szekeres steps -/

lemma epsilon_sq_mul_le (hr : 2 ≤ r) (k : ℕ) : epsilon r ^ 2 * k ≤ k / 4 := by
  have hε := epsilon_pos hr
  nlinarith [mul_le_mul (epsilon_le hr) (epsilon_le hr) hε.le (by positivity),
    Nat.cast_nonneg (α := ℝ) k]

/-- If fewer than `ε ^ 2 * k` Erdős–Szekeres steps were taken, at most a quarter of `k`
were. -/
lemma four_mul_le (hr : 2 ≤ r) {s : ℕ} (hs : s ≤ epsilon r ^ 2 * k) : 4 * s ≤ k := by
  exact_mod_cast (by linarith [epsilon_sq_mul_le hr k] : (4 : ℝ) * s ≤ k)

lemma add_add_one_le (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) {s : ℕ}
    (hs : s ≤ epsilon r ^ 2 * k) : k + s + 55 ≤ r * k := by
  grind [four_mul_le hr hs, Nat.mul_le_mul_right k hr,
    le_trans (Nat.le_mul_of_pos_right (2 ^ 200) (by positivity : 0 < r ^ 20)) hk]

/-- A lower bound for the size of the set left after fewer than `ε ^ 2 * k` Erdős–Szekeres
steps. -/
lemma pow_sub_le_of_le_epsilon_sq_mul (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) {s : ℕ}
    (hs : s ≤ epsilon r ^ 2 * k) :
    (r : ℝ) ^ (r * k - (k + s + 1)) ≤ ((1 + epsilon r) / r) ^ s *
      (exp (-(delta r * k)) * (r : ℝ) ^ (r * k) / 2) := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hle : k + s + 1 ≤ r * k := by grind [add_add_one_le hr hk hs]
  rw [div_pow, ← Nat.sub_add_cancel hle, pow_add, Nat.add_sub_cancel, pow_succ, pow_add]
  refine le_div_mul_of_one_le_mul (by positivity) (by positivity) hR
    (one_le_pow₀ (by linarith [epsilon_pos hr])) ?_
  rw [exp_neg, inv_mul_eq_div, one_le_div (exp_pos _)]
  exact exp_delta_mul_le hr k

/-- After fewer than `ε ^ 2 * k` Erdős–Szekeres steps, the set `W` that is left satisfies
`ε * |W| ≥ 1`. -/
lemma one_le_epsilon_mul (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) {s : ℕ} {w : ℝ}
    (hs : s ≤ epsilon r ^ 2 * k) (hw : (r : ℝ) ^ (r * k - (k + s + 1)) ≤ w) :
    1 ≤ epsilon r * w := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  rw [epsilon, inv_mul_eq_div, one_le_div (by positivity)]
  refine le_trans ?_ ((pow_le_pow_right₀ (by linarith)
    (by grind [add_add_one_le hr hk hs] : 54 ≤ r * k - (k + s + 1))).trans hw)
  rw [(by ring : (r : ℝ) ^ 54 = (r : ℝ) ^ 50 * (r : ℝ) ^ 4)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hR 50) (by positivity)

/-- The base `μ ^ 2 / p` of the second numerical hypothesis of the book theorem is at most
`r ^ 68`. -/
lemma sq_div_sub_two_mul_epsilon_le (hr : 2 ≤ r) :
    (2 ^ 30 * (r : ℝ) ^ 3) ^ 2 / (1 / (r : ℝ) - 2 * epsilon r) ≤ (r : ℝ) ^ 68 := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  rw [div_le_iff₀ (sub_two_mul_epsilon_pos hr)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv_two_mul_le hr) (by positivity))
  rw [(by field_simp : (r : ℝ) ^ 68 * (2 * (r : ℝ))⁻¹ = (r : ℝ) ^ 61 * (r : ℝ) ^ 6 / 2)]
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hR 61)
    (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 6)]

/-- The second numerical hypothesis of the book theorem: `|X| ≥ (μ ^ 2 / p) ^ (μ * r * t)`. -/
lemma div_rpow_le (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) {s : ℕ} {w : ℝ}
    (hs : s ≤ epsilon r ^ 2 * k) (hw : (r : ℝ) ^ (r * k - (k + s + 1)) ≤ w) :
    ((2 ^ 30 * (r : ℝ) ^ 3) ^ 2 / (1 / (r : ℝ) - 2 * epsilon r)) ^
      (2 ^ 30 * (r : ℝ) ^ 3 * r * t r k) ≤ w := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hp := sub_two_mul_epsilon_pos hr
  have h4 : (4 : ℝ) * s ≤ k := mod_cast four_mul_le hr hs
  have hκ : (2 : ℝ) ≤ k :=
    mod_cast le_trans (by norm_num) (le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hk)
  refine le_trans (rpow_le_rpow (by positivity)
    ((sq_div_sub_two_mul_epsilon_le hr).trans_eq (rpow_natCast _ 68).symm)
    (by positivity)) ?_
  rw [← rpow_mul (by positivity)]
  refine le_trans (rpow_le_rpow_of_exponent_le (by linarith) ?_) ((rpow_natCast _ _).trans_le hw)
  push_cast [Nat.cast_sub (by grind [add_add_one_le hr hk hs] : k + s + 1 ≤ r * k)]
  nlinarith [mul_le_mul_of_nonneg_left (mul_t_le r k) (by linarith : (0 : ℝ) ≤ r),
    mul_le_mul_of_nonneg_right hR (by linarith : (0 : ℝ) ≤ k)]

lemma pow_le_exp_mul (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) {s : ℕ}
    (hs : s ≤ epsilon r ^ 2 * k) :
    (r : ℝ) ^ s ≤ exp (epsilon r * r * t r k) := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hε := epsilon_pos hr
  refine (pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (r : ℝ)] :
    (r : ℝ) ≤ exp r) s).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ r),
    mul_le_mul_of_nonneg_left (epsilon_mul_le_t hr hk)
      (by positivity : 0 ≤ epsilon r * r)]

lemma two_pow_thirteen_mul_div_sq_eq_inv (hr : 2 ≤ r) :
    (2 : ℝ) ^ 13 * (r : ℝ) ^ 3 / (2 ^ 30 * (r : ℝ) ^ 3) ^ 2 = (2 ^ 47 * (r : ℝ) ^ 3)⁻¹ := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  field_simp

lemma epsilon_mul_cast_eq (hr : 2 ≤ r) :
    epsilon r * r = (2 ^ 47 * (r : ℝ) ^ 3)⁻¹ / 8 := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  unfold epsilon
  field_simp
  ring

lemma one_le_inv_mul_t (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    1 ≤ (2 ^ 47 * (r : ℝ) ^ 3)⁻¹ * (t r k : ℝ) := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  rw [inv_mul_eq_div, one_le_div (by positivity)]
  nlinarith [le_t hr hk,
    pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ r) (by norm_num : 3 ≤ 17),
    pow_pos (by linarith : (0 : ℝ) < r) 17]

lemma delta_mul_le_inv_mul_t (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    delta r * k ≤ (2 ^ 47 * (r : ℝ) ^ 3)⁻¹ * t r k := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have ht0 : (0 : ℝ) ≤ t r k := Nat.cast_nonneg _
  rw [delta, inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (le_mul_t hr hk)
      (by positivity : (0 : ℝ) ≤ 2 ^ 47 * (r : ℝ) ^ 3),
    mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ r) (by norm_num : 6 ≤ 12)) ht0,
    mul_nonneg ht0 (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 12)]

lemma ten_mul_inv_mul_t_le (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    10 * ((2 ^ 47 * (r : ℝ) ^ 3)⁻¹ * t r k) ≤ (t r k : ℝ) ^ 2 / (6 * k) := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hk0 : (0 : ℝ) < k := mod_cast lt_of_lt_of_le (by positivity) hk
  have h60 : 60 * ((2 ^ 47 * (r : ℝ) ^ 3)⁻¹ * (k : ℝ)) ≤ (t r k : ℝ) := by
    rw [inv_mul_eq_div, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [le_mul_t hr hk]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h60 (Nat.cast_nonneg (α := ℝ) (t r k))]

/-- The inequality between the exponents: `t / (6 * k) ≥ 2 ^ 13 * r ^ 3 / μ ^ 2 + 4 * ε * r +
(δ * k + 1) / t`, multiplied by `t`. -/
lemma exponent_le (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    t r k * (2 ^ 13 * (r : ℝ) ^ 3 / (2 ^ 30 * (r : ℝ) ^ 3) ^ 2) +
      4 * (epsilon r * r * t r k) + delta r * k + 1 ≤
        (t r k : ℝ) ^ 2 / (6 * k) := by
  rw [two_pow_thirteen_mul_div_sq_eq_inv hr, epsilon_mul_cast_eq hr]
  linarith [one_le_inv_mul_t hr hk, delta_mul_le_inv_mul_t hr hk,
    ten_mul_inv_mul_t_le hr hk]

/-- The inequality at the centre of the third numerical hypothesis of the book theorem. -/
lemma exp_pow_mul_exp_mul_le (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) {s : ℕ}
    (hs : s ≤ epsilon r ^ 2 * k) :
    exp (2 ^ 13 * (r : ℝ) ^ 3 / (2 ^ 30 * (r : ℝ) ^ 3) ^ 2) ^ t r k *
        exp (-((t r k : ℝ) ^ 2 / (6 * k))) * 2 * (r : ℝ) ^ s ≤
      exp (-(delta r * k)) *
        ((1 / (r : ℝ) - 2 * epsilon r) ^ t r k * (r : ℝ) ^ t r k) := by
  rw [← mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le (exp_neg_le_sub_mul hr) _) (exp_pos _).le)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1) (by positivity))
    (pow_le_exp_mul hr hk hs) (by positivity) (by positivity)) ?_
  rw [← exp_nat_mul, ← exp_nat_mul]
  simp only [← exp_add]
  rw [exp_le_exp]
  linarith [exponent_le hr hk]

/-- The third numerical hypothesis of the book theorem:
`|Y i| ≥ (exp (2 ^ 13 * r ^ 3 / μ ^ 2) / p) ^ t * m`, for every `m` that is at most
`exp (-t ^ 2 / (6 * k)) * r ^ (r * k - t)`. -/
lemma exp_div_pow_mul_le (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) {s : ℕ} {m : ℝ}
    (hs : s ≤ epsilon r ^ 2 * k)
    (hm : m ≤ exp (-((t r k : ℝ) ^ 2 / (6 * k))) * (r : ℝ) ^ (r * k - t r k)) :
    (exp (2 ^ 13 * (r : ℝ) ^ 3 / (2 ^ 30 * (r : ℝ) ^ 3) ^ 2) /
        (1 / (r : ℝ) - 2 * epsilon r)) ^ t r k * m ≤
      ((1 + epsilon r) / r) ^ s * (exp (-(delta r * k)) * (r : ℝ) ^ (r * k) / 2) := by
  have hR : (2 : ℝ) ≤ r := mod_cast hr
  have hp := sub_two_mul_epsilon_pos hr
  have hle : t r k ≤ r * k :=
    (t_le r k).trans (Nat.le_mul_of_pos_left k (by grind))
  refine le_trans (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
  rw [div_pow, div_pow, ← Nat.sub_add_cancel hle, pow_add, Nat.add_sub_cancel]
  exact div_mul_le_div_mul_of_mul_le (by positivity) (by positivity) (by positivity)
    (by positivity) (exp_pos _).le (one_le_pow₀ (by linarith [epsilon_pos hr]))
    (exp_pow_mul_exp_mul_le hr hk hs)

end MulticolourRamsey.UpperBound
