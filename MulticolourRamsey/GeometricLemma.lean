/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Mul
public import MulticolourRamsey.GeometricLemma.Constants
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import MulticolourRamsey.GeometricLemma.TailEstimate

/-!
# The geometric lemma

Lemma 3.1 of the paper. Let `U` and `U'` be independent random elements of a finite set with the
same distribution, and let `σ i`, for `i` in a set of `r` colours, be functions from that set to
`ℝ ^ n`. There are `λ ≥ -1` and a colour `i` such that, with probability at least
`β * exp (-C * √(λ + 1))`, the inner product of `σ i U` and `σ i U'` is at least `λ` and the
inner product of `σ j U` and `σ j U'` is at least `-1` for every `j ≠ i`.

The distribution is given by weights `w` on a finite set `s`, and the probability of an event is
the sum of `w x * w y` over the pairs `(x, y)` in the event.

The functions `fun x y ↦ 3 * r * σ i x ⬝ᵥ σ i y` are Gram kernels, so the expectation of the
special function of the paper at these inner products is nonnegative
(`sum_mul_mul_specialFun_nonneg`). The lemma then follows from the tail estimate
`exists_beta_mul_exp_le_sum_filter`.
-/

public section

open Finset Real

namespace MulticolourRamsey

/-- **Lemma 3.1**, the geometric lemma. -/
theorem exists_beta_mul_exp_le_sum_dotProduct_ge {α ι K : Type*} [Fintype ι] [Fintype K]
    [DecidableEq K] [Nonempty K] (s : Finset α) (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hw1 : ∑ x ∈ s, w x = 1) (σ : K → α → ι → ℝ) :
    ∃ (l : ℝ) (i : K), -1 ≤ l ∧
      beta (Fintype.card K) * exp (-C (Fintype.card K) * √(l + 1)) ≤
        ∑ p ∈ s ×ˢ s with l ≤ σ i p.1 ⬝ᵥ σ i p.2 ∧ ∀ j, j ≠ i → -1 ≤ σ j p.1 ⬝ᵥ σ j p.2,
          w p.1 * w p.2 := by
  have hf := sum_mul_mul_specialFun_nonneg
    (k := fun (i : K) x y ↦ 3 * Fintype.card K * (σ i x ⬝ᵥ σ i y))
    (fun i ↦ (IsGram.const (by positivity)).mul (IsGram.dotProduct (σ i))) s w
  rw [← sum_product'] at hf
  refine exists_beta_mul_exp_le_sum_filter ?_ ?_ hf
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := mem_product.1 hp
    exact mul_nonneg (hw x hx) (hw y hy)
  · rw [sum_product' (f := fun x y ↦ w x * w y), ← sum_mul_sum, hw1, mul_one]

end MulticolourRamsey
