/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import MulticolourRamsey.BookAlgorithm.Parameters
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import MulticolourRamsey.BookAlgorithm.BoostBounds
import MulticolourRamsey.BookAlgorithm.Step

/-!
# The states of the algorithm in the proof of the book theorem

Let `p`, `μ` and `t` be as in the book theorem, and run the multicolour book algorithm with
`δ = p / μ ^ 2` and `λ₀ = (μ * log (1 / δ) / (8 * C)) ^ 2`. This file bounds the number of
density-boost steps and the sizes of the sets of a state.

## Main statements

* `BookState.length_boosts_le`: Lemma 4.3 of the paper, the bound for the number of density-boost
  steps of a colour.
* `BookState.sum_sqrt_boosts_le`: Lemma 4.6 of the paper, the bound for the sum of `√(λ + 1)` over
  the density-boost steps of a colour.
* `BookState.steps_le`: a state is reached in at most `2 * r * t` steps.
* `BookState.le_card_Y_of_le`: the sets `Y i` of a state have at least `m` elements.
* `BookState.X_nonempty`: the set `X` of a state is nonempty.
* `BookState.exists_steps_eq_or_exists_card_T_eq`: for every `n`, the algorithm reaches a state
  after `n` steps or a state in which some `T i` has `t` elements.
-/

public section

open Finset Real

namespace MulticolourRamsey

open SimpleGraph BookAlgorithm

namespace BookState

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  {χ : TopEdgeLabeling V K} {X₀ : Finset V} {Y₀ : K → Finset V} {p μ : ℝ} {t : ℕ}
  (s : BookState χ X₀ Y₀ p (delta p μ) (lambda₀ (Fintype.card K) p μ) t)

/-- **Lemma 4.3** of the paper: a colour has at most `4 * log (1 / δ) * t / λ₀` density-boost
steps. -/
lemma length_boosts_le (hK : 0 < Fintype.card K) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * Fintype.card K ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t) (i : K) :
    ((s.boosts i).length : ℝ) ≤
      4 * log (μ ^ 2 / p) * t / lambda₀ (Fintype.card K) p μ := by
  have hμ' := two_pow_ten_le hK hμ
  have hδ := delta_pos hp0 hμ'
  exact one_div_delta p μ ▸ length_le_of_quarter_mul_prod_le
    (zero_lt_one.trans_le (one_le_lambda₀ hK hp0 hp1 hμ))
    (lambda₀_le_cast hK hp0 hp1 hμ' ht) hδ (delta_le hp1 hμ') (s.lt_of_mem_boosts i)
    (s.quarter_mul_prod_le (two_le_of_div_le hp0 hp1 hμ' ht) hδ.le (lambda₀_nonneg _ _ _)
      hp0.le i)

/-- **Lemma 4.6** of the paper: the sum of `√(λ + 1)` over the density-boost steps of a colour is
at most `8 * log (1 / δ) * t / √λ₀`. -/
lemma sum_sqrt_boosts_le (hK : 0 < Fintype.card K) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * Fintype.card K ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t) (i : K) :
    ((s.boosts i).map fun l ↦ √(l + 1)).sum ≤
      8 * log (μ ^ 2 / p) * t / √(lambda₀ (Fintype.card K) p μ) := by
  have hμ' := two_pow_ten_le hK hμ
  have hδ := delta_pos hp0 hμ'
  exact one_div_delta p μ ▸ sum_map_sqrt_add_one_le (one_le_lambda₀ hK hp0 hp1 hμ) hδ
    (delta_le hp1 hμ') (five_mul_lambda₀_div_delta_le hK hp0 hp1 hμ' ht)
    (s.lt_of_mem_boosts i)
    (s.quarter_mul_prod_le (two_le_of_div_le hp0 hp1 hμ' ht) hδ.le (lambda₀_nonneg _ _ _)
      hp0.le i)

/-- A state is reached in at most `2 * r * t` steps. -/
lemma steps_le (hK : 0 < Fintype.card K) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * Fintype.card K ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t) :
    s.steps ≤ 2 * Fintype.card K * t := by
  have hlen : ∑ i, (s.boosts i).length ≤ Fintype.card K * t :=
    (sum_le_card_nsmul _ _ _ fun i _ ↦ Nat.cast_le (α := ℝ).1
      ((s.length_boosts_le hK hp0 hp1 hμ ht i).trans
        (four_mul_log_mul_div_lambda₀_le hK hp0 hp1 hμ t))).trans_eq (by simp)
  unfold steps
  linarith [s.sum_card_T_le]

/-- The sets `Y i` of a state have at least `m` elements. -/
lemma le_card_Y_of_le (hK : 0 < Fintype.card K) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * Fintype.card K ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t) {m : ℕ} {i : K}
    (hY₀ : (exp (2 ^ 13 * Fintype.card K ^ 3 / μ ^ 2) / p) ^ t * m ≤ #(Y₀ i)) :
    m ≤ #(s.Y i) :=
  Nat.cast_le (α := ℝ).1 (le_of_sub_pow_mul_le hK hp0 hp1 hμ (s.card_T_le i)
    (s.length_boosts_le hK hp0 hp1 hμ ht i) (Nat.cast_nonneg m) hY₀ (s.le_card_Y i))

/-- The set `X` of a state is nonempty. -/
lemma X_nonempty (hK : 0 < Fintype.card K) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * Fintype.card K ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t)
    (hX₀ : (μ ^ 2 / p) ^ (μ * Fintype.card K * t) ≤ #X₀) : s.X.Nonempty := by
  rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
  refine (epsilon_pow_mul_exp_mul_sub_pos hK hp0 hp1 hμ (s.steps_le hK hp0 hp1 hμ ht)
    s.sum_card_T_le ?_ hX₀).trans_le s.le_card_X
  exact (sum_le_card_nsmul _ _ _ fun i _ ↦ s.sum_sqrt_boosts_le hK hp0 hp1 hμ ht i).trans_eq
    (by simp)

omit s in
/-- For every `n`, the algorithm reaches a state after `n` steps or a state in which some `T i`
has `t` elements. -/
lemma exists_steps_eq_or_exists_card_T_eq [Nonempty K] (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hμ : 2 ^ 10 * Fintype.card K ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t)
    (hX₀ : (μ ^ 2 / p) ^ (μ * Fintype.card K * t) ≤ #X₀)
    (hpX₀ : ∀ i, p ≤ χ.minColDensity i X₀ (Y₀ i)) (n : ℕ) :
    ∃ s : BookState χ X₀ Y₀ p (delta p μ) (lambda₀ (Fintype.card K) p μ) t,
      s.steps = n ∨ ∃ i, #(s.T i) = t := by
  have hK : 0 < Fintype.card K := Fintype.card_pos
  have hμ' := two_pow_ten_le hK hμ
  induction n with
  | zero => exact ⟨init hpX₀, Or.inl (steps_init _)⟩
  | succ n ih =>
    obtain ⟨s, hs | hs⟩ := ih
    · by_cases h : ∃ i, #(s.T i) = t
      · exact ⟨s, Or.inr h⟩
      · push Not at h
        obtain ⟨s', hs'⟩ := s.exists_steps_eq_succ (two_le_of_div_le hp0 hp1 hμ' ht)
          (delta_pos hp0 hμ') (three_mul_delta_div_four_le hp0 hμ')
          (lambda₀_nonneg _ _ _) (s.X_nonempty hK hp0 hp1 hμ ht hX₀)
          fun i ↦ (s.card_T_le i).lt_of_ne (h i)
        exact ⟨s', Or.inl (by rw [hs', hs])⟩
    · exact ⟨s, Or.inr hs⟩

end BookState

end MulticolourRamsey
