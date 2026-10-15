/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity.Finset

/-!
# Bounds for the density-boost steps

In the multicolour book algorithm, the density-boost steps of a colour have values
`λ(j) > λ₀`, and Lemma 4.1 of the paper gives

`(δ / 4) * ∏ j, (1 + λ(j) / t) ≤ 1 + δ`.

This file contains the consequences of this inequality for a list `Λ` of real numbers greater
than `λ₀`, which are Lemmas 4.3 and 4.6 of the paper.

## Main statements

* `quarter_le_one_sub_inv_pow`: `(1 - 1 / t) ^ s ≥ 1 / 4` if `s ≤ t` and `t ≥ 2`.
* `length_le_of_quarter_mul_prod_le`: the list has at most `4 * log (1 / δ) * t / λ₀` elements,
  if `λ₀ ≤ t` and `δ ≤ 1 / 5`.
* `sum_map_sqrt_add_one_le`: the sum of `√(λ + 1)` over the list is at most
  `8 * log (1 / δ) * t / √λ₀`, if `λ₀ ≥ 1`, `t ≥ 5 * λ₀ / δ` and `δ ≤ 1 / 5`.

The paper has `δ ≤ 1 / 4` and `t ≥ λ₀ / δ` in these lemmas. The hypotheses here are those that
hold when the lemmas are applied in the proof of the book theorem.
-/

public section

open Real

namespace MulticolourRamsey

/-- `(1 - 1 / t) ^ s ≥ 1 / 4` if `s ≤ t` and `t ≥ 2`. -/
lemma quarter_le_one_sub_inv_pow {t s : ℕ} (ht : 2 ≤ t) (hs : s ≤ t) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (t : ℝ)) ^ s := by
  have ht' : (2 : ℝ) ≤ t := mod_cast ht
  have h0 : 0 ≤ 1 - 1 / (t : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  refine le_trans ?_ (pow_le_pow_of_le_one h0 (by simp) hs)
  have hb := one_add_mul_self_le_rpow_one_add (s := -(1 / (t : ℝ)))
    (by linarith [sub_nonneg.1 h0]) (p := t / 2) (by linarith)
  rw [mul_neg, mul_one_div, div_div_cancel_left' (by positivity), ← sub_eq_add_neg,
    ← sub_eq_add_neg] at hb
  have hsq : ((1 - 1 / (t : ℝ)) ^ ((t : ℝ) / 2)) ^ 2 = (1 - 1 / (t : ℝ)) ^ t := by
    rw [← rpow_natCast (_ ^ _), ← rpow_mul h0, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      rpow_natCast]
  rw [← hsq]
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 2)

lemma one_le_list_prod {F : List ℝ} (hF : ∀ x ∈ F, 1 ≤ x) : 1 ≤ F.prod := by
  induction F with
  | nil => simp
  | cons a F ih =>
    rw [List.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hF a List.mem_cons_self)
      (ih fun x hx ↦ hF x (List.mem_cons_of_mem a hx))

lemma le_list_prod_of_mem {F : List ℝ} (hF : ∀ x ∈ F, 1 ≤ x) {x : ℝ} (hx : x ∈ F) :
    x ≤ F.prod := by
  induction F with
  | nil => simp at hx
  | cons a F ih =>
    have ha := hF a List.mem_cons_self
    have hF' : ∀ y ∈ F, 1 ≤ y := fun y hy ↦ hF y (List.mem_cons_of_mem a hy)
    rw [List.prod_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_mul_of_one_le_right (by linarith) (one_le_list_prod hF')
    · exact (ih hF' hx).trans (le_mul_of_one_le_left (by linarith [one_le_list_prod hF']) ha)

lemma sum_map_log_eq_log_prod {F : List ℝ} (hF : ∀ x ∈ F, 1 ≤ x) :
    (F.map log).sum = log F.prod := by
  induction F with
  | nil => simp
  | cons a F ih =>
    have hF' : ∀ y ∈ F, 1 ≤ y := fun y hy ↦ hF y (List.mem_cons_of_mem a hy)
    rw [List.map_cons, List.sum_cons, List.prod_cons, ih hF',
      log_mul (by linarith [hF a List.mem_cons_self]) (by linarith [one_le_list_prod hF'])]

lemma half_le_log_one_add {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ log (1 + x) := by
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by linarith))
  rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by linarith)]
  nlinarith

lemma one_half_le_log_one_add {x : ℝ} (hx : 1 ≤ x) : 1 / 2 ≤ log (1 + x) := by
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (by linarith))
  rw [le_sub_comm, inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

variable {Λ : List ℝ} {t lam0 δ l : ℝ}

lemma one_le_of_mem_map_one_add_div (ht : 0 < t) (hΛ : ∀ l ∈ Λ, 0 ≤ l) :
    ∀ x ∈ Λ.map fun l ↦ 1 + l / t, 1 ≤ x := by
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro l hl
  linarith [div_nonneg (hΛ l hl) ht.le]

/-- The product of the factors `1 + λ / t` is at least `1`. -/
lemma one_le_prod_map_one_add_div (ht : 0 < t) (hΛ : ∀ l ∈ Λ, 0 ≤ l) :
    1 ≤ (Λ.map fun l ↦ 1 + l / t).prod :=
  one_le_list_prod (one_le_of_mem_map_one_add_div ht hΛ)

/-- If `(δ / 4) * ∏ (1 + λ / t) ≤ 1 + δ` and `δ ≤ 1 / 5`, then every `λ` is at most
`5 * t / δ`. -/
lemma le_five_mul_div_of_mem (ht : 0 < t) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5) (hΛ : ∀ l ∈ Λ, 0 ≤ l)
    (hP : δ / 4 * (Λ.map fun l ↦ 1 + l / t).prod ≤ 1 + δ) (hl : l ∈ Λ) : l ≤ 5 * t / δ := by
  have h := le_list_prod_of_mem (one_le_of_mem_map_one_add_div ht hΛ)
    (List.mem_map_of_mem (f := fun l ↦ 1 + l / t) hl)
  have h' := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ δ / 4)).trans hP
  rw [le_div_iff₀ hδ, ← div_mul_cancel₀ l ht.ne']
  nlinarith [div_nonneg (hΛ l hl) ht.le]

/-- If `(δ / 4) * ∏ (1 + λ / t) ≤ 1 + δ` and `δ ≤ 1 / 5`, then the sum of `log (1 + λ / t)` is
at most `2 * log (1 / δ)`. -/
lemma sum_map_log_one_add_div_le (ht : 0 < t) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5)
    (hΛ : ∀ l ∈ Λ, 0 ≤ l) (hP : δ / 4 * (Λ.map fun l ↦ 1 + l / t).prod ≤ 1 + δ) :
    (Λ.map fun l ↦ log (1 + l / t)).sum ≤ 2 * log (1 / δ) := by
  have h := sum_map_log_eq_log_prod (one_le_of_mem_map_one_add_div ht hΛ)
  simp only [List.map_map, Function.comp_def] at h
  rw [h]
  refine (log_le_log (by linarith [one_le_prod_map_one_add_div ht hΛ])
    (?_ : _ ≤ (1 / δ) ^ 2)).trans_eq (by rw [log_pow, Nat.cast_ofNat])
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 4 * δ)]

/-- **Lemma 4.3** of the paper. If `(δ / 4) * ∏ (1 + λ / t) ≤ 1 + δ` and every `λ` is greater
than `λ₀`, then there are at most `4 * log (1 / δ) * t / λ₀` values `λ`. -/
lemma length_le_of_quarter_mul_prod_le (hlam : 0 < lam0) (hlt : lam0 ≤ t) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 5) (hΛ : ∀ l ∈ Λ, lam0 < l)
    (hP : δ / 4 * (Λ.map fun l ↦ 1 + l / t).prod ≤ 1 + δ) :
    (Λ.length : ℝ) ≤ 4 * log (1 / δ) * t / lam0 := by
  have ht : 0 < t := hlam.trans_le hlt
  have hterm : ∀ x ∈ Λ.map fun l ↦ log (1 + l / t), lam0 / t / 2 ≤ x := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro l hl
    refine (half_le_log_one_add (by positivity) ((div_le_one ht).2 hlt)).trans
      (log_le_log (by positivity) ?_)
    gcongr
    exact (hΛ l hl).le
  have hlen := List.length_nsmul_le_sum _ _ hterm
  rw [List.length_map, nsmul_eq_mul] at hlen
  rw [le_div_iff₀ hlam]
  have h := mul_le_mul_of_nonneg_right (hlen.trans (sum_map_log_one_add_div_le ht hδ hδ'
    (fun l hl ↦ hlam.le.trans (hΛ l hl).le) hP)) (by positivity : 0 ≤ 2 * t)
  field_simp at h
  linarith

/-- The bound of `sqrt_add_one_le_mul_log` for `λ ≤ t`. -/
lemma two_mul_sqrt_le_mul_log_of_le (hlam : 1 ≤ lam0) (ht : 0 < t) (hl : lam0 ≤ l)
    (hlt : l ≤ t) : 2 * √l ≤ 4 * t / √lam0 * log (1 + l / t) := by
  have hl0 : 0 < l := by linarith
  have h := mul_le_mul_of_nonneg_left (sqrt_le_sqrt hl) (sqrt_nonneg l)
  rw [mul_self_sqrt hl0.le] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (half_le_log_one_add (by positivity) ((div_le_one ht).2 hlt)) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos.2 (by linarith)),
    (by grind : 4 * t * (l / t / 2) = 2 * l)]
  linarith

/-- The bound of `sqrt_add_one_le_mul_log` for `λ > t`. -/
lemma two_mul_sqrt_le_mul_log_of_lt (hlam : 1 ≤ lam0) (hδ : 0 < δ) (ht : 5 * lam0 / δ ≤ t)
    (hlt : l ≤ 5 * t / δ) (htl : t < l) : 2 * √l ≤ 4 * t / √lam0 * log (1 + l / t) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (one_half_le_log_one_add ((one_le_div ht0).2 htl.le)) (by positivity))
  rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos.2 (by linarith)), mul_assoc,
    ← sqrt_mul (by linarith)]
  rw [le_div_iff₀ hδ] at hlt
  rw [div_le_iff₀ hδ] at ht
  linarith [sqrt_le_iff.2 ⟨ht0.le, (by nlinarith : l * lam0 ≤ t ^ 2)⟩]

lemma sqrt_add_one_le_mul_log (hlam : 1 ≤ lam0) (hδ : 0 < δ) (ht : 5 * lam0 / δ ≤ t)
    (hl : lam0 ≤ l) (hlt : l ≤ 5 * t / δ) : √(l + 1) ≤ 4 * t / √lam0 * log (1 + l / t) := by
  have hl0 : 0 < l := by linarith
  have h : √(l + 1) ≤ 2 * √l :=
    sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, sq_sqrt hl0.le]; linarith⟩
  refine h.trans ?_
  rcases le_or_gt l t with hlt' | hlt'
  · exact two_mul_sqrt_le_mul_log_of_le hlam (lt_of_lt_of_le (by positivity) ht) hl hlt'
  · exact two_mul_sqrt_le_mul_log_of_lt hlam hδ ht hlt hlt'

/-- **Lemma 4.6** of the paper. If `(δ / 4) * ∏ (1 + λ / t) ≤ 1 + δ` and every `λ` is greater
than `λ₀`, then the sum of `√(λ + 1)` is at most `8 * log (1 / δ) * t / √λ₀`. -/
lemma sum_map_sqrt_add_one_le (hlam : 1 ≤ lam0) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 5)
    (ht : 5 * lam0 / δ ≤ t) (hΛ : ∀ l ∈ Λ, lam0 < l)
    (hP : δ / 4 * (Λ.map fun l ↦ 1 + l / t).prod ≤ 1 + δ) :
    (Λ.map fun l ↦ √(l + 1)).sum ≤ 8 * log (1 / δ) * t / √lam0 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hΛ0 : ∀ l ∈ Λ, 0 ≤ l := fun l hl ↦ by linarith [hΛ l hl]
  refine (List.sum_le_sum fun l hl ↦ sqrt_add_one_le_mul_log hlam hδ ht (hΛ l hl).le
    (le_five_mul_div_of_mem ht0 hδ hδ' hΛ0 hP hl)).trans ?_
  rw [List.sum_map_mul_left]
  refine (mul_le_mul_of_nonneg_left (sum_map_log_one_add_div_le ht0 hδ hδ' hΛ0 hP)
    (by positivity)).trans (le_of_eq ?_)
  ring

end MulticolourRamsey
