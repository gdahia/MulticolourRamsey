/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MulticolourRamsey.BookAlgorithm.State
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The parameters of the proof of the book theorem

The book theorem has parameters `p`, `μ ≥ 2 ^ 10 * r ^ 3` and `t ≥ μ ^ 5 / p ^ 2`, where `r` is
the number of colours. Its proof runs the multicolour book algorithm with

`δ = p / μ ^ 2` and `λ₀ = (μ * log (1 / δ) / (8 * C)) ^ 2`,

where `C = 4 * r ^ (3 / 2)`. This file contains the inequalities between these numbers that the
proof uses. Here `log (1 / δ)` is written `log (μ ^ 2 / p)`.

## Main definitions

* `BookAlgorithm.delta`: the number `δ`.
* `BookAlgorithm.lambda₀`: the number `λ₀`.

## Main statements

* `BookAlgorithm.five_mul_lambda₀_div_delta_le`: `5 * λ₀ / δ ≤ t`.
* `BookAlgorithm.four_mul_log_mul_div_lambda₀_le`: `4 * log (1 / δ) * t / λ₀ ≤ t`.
* `BookAlgorithm.exp_neg_le_epsilon`: `ε ≥ exp (-2 * C * √λ₀)`, where
  `2 * C * √λ₀ = μ * log (1 / δ) / 4`.
* `BookAlgorithm.le_of_sub_pow_mul_le`: the lower bound for `|Y i|` of Lemma 4.4 is at least `m`.
* `BookAlgorithm.epsilon_pow_mul_exp_mul_sub_pos`: the lower bound for `|X|` of Lemma 4.5 is
  positive.
-/

@[expose] public section

open Real

namespace MulticolourRamsey

variable {r : ℕ} {p μ : ℝ} {t : ℕ}

/-! ### The constant `C` -/

lemma C_sq (r : ℕ) : C r ^ 2 = 16 * (r : ℝ) ^ 3 := by
  rw [C, mul_pow, sq_sqrt (Nat.cast_nonneg r)]
  ring

lemma four_mul_le_C (hr : 0 < r) : 4 * (r : ℝ) ≤ C r :=
  le_mul_of_one_le_right (by positivity) (one_le_sqrt.2 (mod_cast hr))

lemma C_pos (hr : 0 < r) : 0 < C r :=
  lt_of_lt_of_le (by positivity) (four_mul_le_C hr)

lemma C_le (hr : 0 < r) : C r ≤ 4 * (r : ℝ) ^ 3 := by
  have h1 : (1 : ℝ) ≤ r := mod_cast hr
  have h2 : √(r : ℝ) ≤ r := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  unfold C
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ r),
    mul_nonneg (sq_nonneg (r : ℝ)) (sub_nonneg.2 h1)]

lemma two_pow_ten_le (hr : 0 < r) (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) : (2 : ℝ) ^ 10 ≤ μ :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (mod_cast hr))).trans hμ

lemma thirtyTwo_mul_C_le (hr : 0 < r) (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) :
    32 * C r ≤ μ := by
  linarith [C_le hr, pow_pos (Nat.cast_pos (α := ℝ).2 hr) 3]

namespace BookAlgorithm

/-- The number `δ = p / μ ^ 2` of the proof of the book theorem, in Section 4 of the paper. -/
noncomputable def delta (p μ : ℝ) : ℝ := p / μ ^ 2

/-- The number `λ₀ = (μ * log (1 / δ) / (8 * C)) ^ 2` of the proof of the book theorem, in
Section 4 of the paper: the cut-off between colour steps and density-boost steps. -/
noncomputable def lambda₀ (r : ℕ) (p μ : ℝ) : ℝ :=
  (μ * log (μ ^ 2 / p) / (8 * C r)) ^ 2

/-! ### The number `δ` -/

lemma delta_pos (hp0 : 0 < p) (hμ : 2 ^ 10 ≤ μ) : 0 < delta p μ :=
  div_pos hp0 (by positivity)

lemma delta_le (hp1 : p ≤ 1) (hμ : 2 ^ 10 ≤ μ) : delta p μ ≤ 1 / 5 := by
  rw [delta, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma three_mul_delta_div_four_le (hp0 : 0 < p) (hμ : 2 ^ 10 ≤ μ) :
    3 * delta p μ / 4 ≤ p := by
  unfold delta
  linarith [div_le_self hp0.le (by nlinarith : 1 ≤ μ ^ 2)]

lemma one_div_delta (p μ : ℝ) : 1 / delta p μ = μ ^ 2 / p :=
  one_div_div _ _

lemma one_le_log_sq_div (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : 2 ^ 10 ≤ μ) :
    1 ≤ log (μ ^ 2 / p) := by
  rw [le_log_iff_exp_le (by positivity)]
  refine exp_one_lt_three.le.trans ?_
  rw [le_div_iff₀ hp0]
  nlinarith

lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 4 * √√x := by
  have h := log_le_sub_one_of_pos (sqrt_pos.2 (sqrt_pos.2 hx))
  rw [log_sqrt (sqrt_nonneg x), log_sqrt hx.le] at h
  linarith

lemma log_sq_mul_le (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : 2 ^ 10 ≤ μ) :
    log (μ ^ 2 / p) ^ 2 * p ≤ 16 * μ := by
  have hμ0 : 0 ≤ μ := by linarith
  have h := pow_le_pow_left₀ (zero_le_one.trans (one_le_log_sq_div hp0 hp1 hμ))
    (log_le_four_mul_sqrt_sqrt (by positivity : 0 < μ ^ 2 / p)) 2
  rw [mul_pow, sq_sqrt (sqrt_nonneg _), sqrt_div (sq_nonneg μ), sqrt_sq hμ0] at h
  have h' := mul_le_mul_of_nonneg_right h hp0.le
  rw [mul_assoc, div_mul_eq_mul_div, mul_div_assoc, div_sqrt] at h'
  linarith [mul_le_mul_of_nonneg_left (sqrt_le_one.2 hp1) hμ0]

/-! ### The number `λ₀` -/

lemma sqrt_lambda₀ (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : 2 ^ 10 ≤ μ) :
    √(lambda₀ r p μ) = μ * log (μ ^ 2 / p) / (8 * C r) :=
  sqrt_sq (div_nonneg (mul_nonneg (by linarith) (zero_le_one.trans (one_le_log_sq_div hp0 hp1 hμ)))
    (mul_nonneg (by norm_num) (C_pos hr).le))

lemma lambda₀_nonneg (r : ℕ) (p μ : ℝ) : 0 ≤ lambda₀ r p μ :=
  sq_nonneg _

lemma four_mul_log_le_sqrt_lambda₀ (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) : 4 * log (μ ^ 2 / p) ≤ √(lambda₀ r p μ) := by
  rw [sqrt_lambda₀ hr hp0 hp1 (two_pow_ten_le hr hμ),
    le_div_iff₀ (mul_pos (by norm_num) (C_pos hr))]
  linarith [mul_le_mul_of_nonneg_right (thirtyTwo_mul_C_le hr hμ)
    (zero_le_one.trans (one_le_log_sq_div hp0 hp1 (two_pow_ten_le hr hμ)))]

lemma four_le_sqrt_lambda₀ (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) : 4 ≤ √(lambda₀ r p μ) := by
  linarith [four_mul_log_le_sqrt_lambda₀ hr hp0 hp1 hμ,
    one_le_log_sq_div hp0 hp1 (two_pow_ten_le hr hμ)]

lemma one_le_lambda₀ (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) : 1 ≤ lambda₀ r p μ := by
  rw [← sq_sqrt (lambda₀_nonneg r p μ)]
  nlinarith [four_le_sqrt_lambda₀ hr hp0 hp1 hμ]

lemma lambda₀_le (hr : 0 < r) (p μ : ℝ) :
    lambda₀ r p μ ≤ μ ^ 2 * log (μ ^ 2 / p) ^ 2 / 1024 := by
  rw [lambda₀, div_pow, mul_pow, mul_pow, C_sq]
  refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
  linarith [one_le_pow₀ (n := 3) (Nat.one_le_cast (α := ℝ).2 hr)]

lemma five_mul_lambda₀_div_delta_le (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t) :
    5 * lambda₀ r p μ / delta p μ ≤ t := by
  refine le_trans ?_ ht
  rw [delta, div_div_eq_mul_div, div_le_div_iff₀ hp0 (pow_pos hp0 2)]
  have hμ0 : 0 ≤ μ := by linarith
  linarith [mul_le_mul_of_nonneg_right (lambda₀_le hr p μ)
      (by positivity : 0 ≤ 5 * μ ^ 2 * p ^ 2),
    mul_le_mul_of_nonneg_left (log_sq_mul_le hp0 hp1 hμ) (by positivity : 0 ≤ μ ^ 4 * p),
    (by positivity : 0 ≤ μ ^ 5 * p)]

lemma lambda₀_le_cast (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : 2 ^ 10 ≤ μ)
    (ht : μ ^ 5 / p ^ 2 ≤ t) : lambda₀ r p μ ≤ t := by
  refine le_trans ?_ (five_mul_lambda₀_div_delta_le hr hp0 hp1 hμ ht)
  rw [le_div_iff₀ (delta_pos hp0 hμ)]
  nlinarith [lambda₀_nonneg r p μ, delta_le hp1 hμ]

lemma two_le_of_div_le (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : 2 ^ 10 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t) :
    2 ≤ t := by
  refine Nat.cast_le (α := ℝ).1 (le_trans ?_ ht)
  rw [Nat.cast_ofNat, le_div_iff₀ (pow_pos hp0 2)]
  nlinarith [pow_le_pow_left₀ (by norm_num) hμ 5, pow_le_one₀ (n := 2) hp0.le hp1]

/-- The bound `4 * log (1 / δ) * t / λ₀` for the number of density-boost steps of a colour is at
most `t`. -/
lemma four_mul_log_mul_div_lambda₀_le (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) (t : ℕ) :
    4 * log (μ ^ 2 / p) * t / lambda₀ r p μ ≤ t := by
  have hL := one_le_log_sq_div hp0 hp1 (two_pow_ten_le hr hμ)
  have hs := four_mul_log_le_sqrt_lambda₀ hr hp0 hp1 hμ
  rw [div_le_iff₀ (by linarith [one_le_lambda₀ hr hp0 hp1 hμ]),
    ← sq_sqrt (lambda₀_nonneg r p μ)]
  have h : 4 * log (μ ^ 2 / p) ≤ √(lambda₀ r p μ) ^ 2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) t)]

lemma four_mul_log_sq_div_lambda₀ (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 ≤ μ) :
    4 * log (μ ^ 2 / p) ^ 2 / lambda₀ r p μ = 2 ^ 12 * (r : ℝ) ^ 3 / μ ^ 2 := by
  have hL := one_le_log_sq_div hp0 hp1 hμ
  have hC := C_pos hr
  rw [lambda₀, div_pow, mul_pow, mul_pow, C_sq, div_eq_div_iff (by positivity)
    (by positivity)]
  field_simp
  ring

lemma eight_mul_log_mul_div_sqrt_lambda₀ (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 ≤ μ) (t : ℕ) :
    8 * log (μ ^ 2 / p) * t / √(lambda₀ r p μ) = 64 * C r * t / μ := by
  have hL := one_le_log_sq_div hp0 hp1 hμ
  have hC := C_pos hr
  rw [sqrt_lambda₀ hr hp0 hp1 hμ]
  field_simp
  ring

/-! ### The constant `ε` -/

lemma exp_neg_nine_mul_le (hr : 0 < r) : exp (-(9 * (r : ℝ))) ≤ beta r / r := by
  have h8 : exp 2 ^ (4 * r) = exp (8 * r) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  have h9 : exp (8 * r) * exp r = exp (9 * r) := by
    rw [← exp_add]
    congr 1
    ring
  rw [beta, exp_neg, div_eq_mul_inv, ← mul_inv, ← h9]
  exact inv_anti₀ (by positivity) (mul_le_mul
    ((pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (2 : ℝ)]) (4 * r)).trans_eq h8)
    (by linarith [add_one_le_exp (r : ℝ)]) (Nat.cast_nonneg r) (exp_nonneg _))

lemma sqrt_add_one_le_sqrt_add_one {x : ℝ} (hx : 0 ≤ x) : √(x + 1) ≤ √x + 1 :=
  sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_sqrt hx, sqrt_nonneg x]⟩

/-- The constant `ε` is at least `exp (-2 * C * √λ₀)`. -/
lemma exp_neg_le_epsilon (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) :
    exp (-(μ * log (μ ^ 2 / p) / 4)) ≤ epsilon r (lambda₀ r p μ) := by
  have hC := C_pos hr
  have hs := sqrt_lambda₀ hr hp0 hp1 (two_pow_ten_le hr hμ)
  have h4 := four_le_sqrt_lambda₀ hr hp0 hp1 hμ
  have hμL : μ * log (μ ^ 2 / p) = 8 * C r * √(lambda₀ r p μ) := by
    rw [hs]
    field_simp
  rw [epsilon, hμL]
  refine le_trans ?_ (mul_le_mul (exp_neg_nine_mul_le hr) (exp_le_exp.2
    (mul_le_mul_of_nonpos_left (sqrt_add_one_le_sqrt_add_one (lambda₀_nonneg r p μ))
      (neg_nonpos.2 hC.le))) (exp_nonneg _) (div_nonneg (beta_pos r).le (Nat.cast_nonneg r)))
  rw [← exp_add, exp_le_exp]
  nlinarith [four_mul_le_C hr, mul_le_mul_of_nonneg_left h4 hC.le]

/-! ### The lower bound for the sets `Y i` -/

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    exp (-(2 * x)) ≤ 1 - x := by
  rw [exp_neg]
  refine (inv_anti₀ (by linarith) (by linarith [add_one_le_exp (2 * x)] : 1 + 2 * x ≤ _)).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma exp_neg_le_pow_of_le (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1) (hμ : 2 ^ 10 ≤ μ) {b : ℕ}
    (hb : (b : ℝ) ≤ 4 * log (μ ^ 2 / p) * t / lambda₀ r p μ) :
    exp (-(2 ^ 12 * (r : ℝ) ^ 3 * t / μ ^ 2)) ≤ p ^ b := by
  have hL := one_le_log_sq_div hp0 hp1 hμ
  have hlog : -log (μ ^ 2 / p) ≤ log p := by
    rw [log_div (by positivity) hp0.ne']
    linarith [log_nonneg (by nlinarith : 1 ≤ μ ^ 2)]
  have h := mul_le_mul_of_nonneg_right hb (zero_le_one.trans hL)
  rw [(by ring : 4 * log (μ ^ 2 / p) * t / lambda₀ r p μ * log (μ ^ 2 / p) =
      4 * log (μ ^ 2 / p) ^ 2 / lambda₀ r p μ * t),
    four_mul_log_sq_div_lambda₀ hr hp0 hp1 hμ] at h
  rw [← exp_log hp0, ← exp_nat_mul, exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) b),
    div_mul_eq_mul_div ((2 : ℝ) ^ 12 * (r : ℝ) ^ 3) (μ ^ 2) (t : ℝ)]

lemma exp_neg_le_one_sub_pow (hμ : 2 ^ 10 ≤ μ) {n : ℕ} (hn : n ≤ 2 * t) :
    exp (-(3 * t / μ ^ 2)) ≤ (1 - 3 / 4 / μ ^ 2) ^ n := by
  have hμ2 : (2 : ℝ) ^ 20 ≤ μ ^ 2 := by nlinarith
  have hx0 : 0 ≤ 3 / 4 / μ ^ 2 := by positivity
  have hx : 3 / 4 / μ ^ 2 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine le_trans ?_ (pow_le_pow_of_le_one (by linarith) (by linarith) hn)
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (exp_nonneg _)
    (exp_neg_two_mul_le_one_sub hx0 hx) (2 * t))
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

lemma sub_pow_mul_exp_div_pow_eq (p μ c : ℝ) (n t : ℕ) :
    (p - 3 * delta p μ / 4) ^ n * (exp c / p) ^ t =
      p ^ n / p ^ t * ((1 - 3 / 4 / μ ^ 2) ^ n * exp (t * c)) := by
  rw [exp_nat_mul, delta, (by ring : p - 3 * (p / μ ^ 2) / 4 = p * (1 - 3 / 4 / μ ^ 2)),
    mul_pow, div_pow]
  ring

lemma pow_le_pow_add_div_pow (hp0 : 0 < p) (hp1 : p ≤ 1) {T b : ℕ} (hT : T ≤ t) :
    p ^ b ≤ p ^ (T + b) / p ^ t := by
  rw [le_div_iff₀ (pow_pos hp0 t), ← pow_add]
  exact pow_le_pow_of_le_one hp0.le hp1 (by grind)

/-- The product of the losses in `|Y i|` and of the factor `(exp (2 ^ 13 * r ^ 3 / μ ^ 2) / p) ^ t`
in the hypothesis of the book theorem is at least `1`. -/
lemma one_le_sub_pow_mul_pow (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) {T b : ℕ} (hT : T ≤ t)
    (hb : (b : ℝ) ≤ 4 * log (μ ^ 2 / p) * t / lambda₀ r p μ) :
    1 ≤ (p - 3 * delta p μ / 4) ^ (T + b) *
      (exp (2 ^ 13 * (r : ℝ) ^ 3 / μ ^ 2) / p) ^ t := by
  have hμ' := two_pow_ten_le hr hμ
  have hbt : b ≤ t := Nat.cast_le (α := ℝ).1
    (hb.trans (four_mul_log_mul_div_lambda₀_le hr hp0 hp1 hμ t))
  rw [sub_pow_mul_exp_div_pow_eq]
  refine le_trans ?_ (mul_le_mul (pow_le_pow_add_div_pow hp0 hp1 hT)
    (mul_le_mul_of_nonneg_right (exp_neg_le_one_sub_pow hμ' (by grind : T + b ≤ 2 * t))
      (exp_nonneg _)) (by positivity) (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (exp_neg_le_pow_of_le hr hp0 hp1 hμ' hb)
    (by positivity))
  rw [← exp_add, ← exp_add, one_le_exp_iff,
    (by ring : -(2 ^ 12 * (r : ℝ) ^ 3 * t / μ ^ 2) + (-(3 * t / μ ^ 2) +
      t * (2 ^ 13 * (r : ℝ) ^ 3 / μ ^ 2)) = (2 ^ 12 * (r : ℝ) ^ 3 - 3) * t / μ ^ 2)]
  exact div_nonneg (mul_nonneg (by linarith [one_le_pow₀ (n := 3) (Nat.one_le_cast (α := ℝ).2 hr)])
    (Nat.cast_nonneg t)) (sq_nonneg μ)

/-- If `|Y₀| ≥ (exp (2 ^ 13 * r ^ 3 / μ ^ 2) / p) ^ t * m`, then the lower bound for `|Y|` of
Lemma 4.4 is at least `m`. -/
lemma le_of_sub_pow_mul_le (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) {T b : ℕ} (hT : T ≤ t)
    (hb : (b : ℝ) ≤ 4 * log (μ ^ 2 / p) * t / lambda₀ r p μ) {m y₀ y : ℝ} (hm : 0 ≤ m)
    (hy₀ : (exp (2 ^ 13 * (r : ℝ) ^ 3 / μ ^ 2) / p) ^ t * m ≤ y₀)
    (hy : (p - 3 * delta p μ / 4) ^ (T + b) * y₀ ≤ y) : m ≤ y := by
  have hnn : 0 ≤ (p - 3 * delta p μ / 4) ^ (T + b) :=
    pow_nonneg (sub_nonneg.2 (three_mul_delta_div_four_le hp0 (two_pow_ten_le hr hμ))) _
  have h := mul_le_mul_of_nonneg_right (one_le_sub_pow_mul_pow hr hp0 hp1 hμ hT hb) hm
  linarith [mul_le_mul_of_nonneg_left hy₀ hnn]

/-! ### The lower bound for the set `X` -/

/-- After at most `2 * r * t` steps, the factor `ε ^ n` is at least
`exp (-μ * log (1 / δ) * r * t / 2)`. -/
lemma exp_neg_le_epsilon_pow (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) {n : ℕ} (hn : n ≤ 2 * r * t) :
    exp (-(μ * log (μ ^ 2 / p) * r * t / 2)) ≤ epsilon r (lambda₀ r p μ) ^ n := by
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (exp_nonneg _)
    (exp_neg_le_epsilon hr hp0 hp1 hμ) (2 * r * t)).trans
    (pow_le_pow_of_le_one (epsilon_pos hr _).le (epsilon_le_one hr _) hn))
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

/-- If the sum `S` of the `√(λ + 1)` is at most `r * 8 * log (1 / δ) * t / √λ₀`, then the factor
`exp (-C * S)` is at least `exp (-r * t)`. -/
lemma exp_neg_le_exp_neg_C_mul (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) {S : ℝ}
    (hS : S ≤ r * (8 * log (μ ^ 2 / p) * t / √(lambda₀ r p μ))) :
    exp (-(r * t : ℝ)) ≤ exp (-C r * S) := by
  have hμ' := two_pow_ten_le hr hμ
  rw [exp_le_exp, neg_mul, neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_left hS (C_pos hr).le).trans ?_
  rw [eight_mul_log_mul_div_sqrt_lambda₀ hr hp0 hp1 hμ',
    ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by linarith),
    (by ring : C r * (r * (64 * C r * t)) = 64 * C r ^ 2 * r * t),
    C_sq]
  nlinarith [mul_le_mul_of_nonneg_left hμ (by positivity : (0 : ℝ) ≤ r * t)]

/-- If `|X₀| ≥ (μ ^ 2 / p) ^ (μ * r * t)`, then the lower bound for `|X|` of Lemma 4.5 is
positive. -/
lemma epsilon_pow_mul_exp_mul_sub_pos (hr : 0 < r) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * (r : ℝ) ^ 3 ≤ μ) {n c : ℕ} (hn : n ≤ 2 * r * t) (hc : c ≤ r * t) {S x₀ : ℝ}
    (hS : S ≤ r * (8 * log (μ ^ 2 / p) * t / √(lambda₀ r p μ)))
    (hx₀ : (μ ^ 2 / p) ^ (μ * r * t) ≤ x₀) :
    0 < epsilon r (lambda₀ r p μ) ^ n * exp (-C r * S) * x₀ - c := by
  have hμ' := two_pow_ten_le hr hμ
  have hL := one_le_log_sq_div hp0 hp1 hμ'
  have h := mul_le_mul (mul_le_mul (exp_neg_le_epsilon_pow hr hp0 hp1 hμ hn)
    (exp_neg_le_exp_neg_C_mul hr hp0 hp1 hμ hS) (exp_nonneg _)
    (pow_nonneg (epsilon_pos hr _).le n))
    ((rpow_def_of_pos (by positivity) _).symm.trans_le hx₀) (exp_nonneg _)
    (mul_nonneg (pow_nonneg (epsilon_pos hr _).le n) (exp_nonneg _))
  rw [← exp_add, ← exp_add] at h
  have hle : (r * t : ℝ) ≤ -(μ * log (μ ^ 2 / p) * r * t / 2) + -(r * t : ℝ) +
      log (μ ^ 2 / p) * (μ * r * t) := by
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (4 : ℝ) ≤ μ * log (μ ^ 2 / p))
      (by positivity : (0 : ℝ) ≤ r * t)]
  linarith [add_one_le_exp (r * t : ℝ), (mod_cast hc : (c : ℝ) ≤ r * t), exp_le_exp.2 hle]

end BookAlgorithm

end MulticolourRamsey
