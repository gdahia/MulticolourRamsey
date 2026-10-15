/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Real.Sqrt

/-!
# Gram kernels

A function `k : α → α → ℝ` is a Gram kernel if `k x y` is the inner product of `F x` and `F y`
for some function `F` from `α` to a finite dimensional real vector space. If `U` and `U'` are
independent random elements of a finite set with the same distribution, then the expectation of
`k U U'` is the squared norm of the expectation of `F U`, so it is nonnegative.

Lemma 3.2 of the paper states that the expectation of a product of powers of the inner products of
`σ i U` and `σ i U'` is nonnegative. Its proof shows that such a product is a Gram kernel, with
`F` a tensor product. Here the same fact is the closure of Gram kernels under products.

## Main definitions

* `MulticolourRamsey.IsGram`: the function `k` is a Gram kernel.

## Main statements

* `MulticolourRamsey.IsGram.sum_mul_mul_nonneg`: the sum of `w x * w y * k x y` over the pairs of
  elements of a finite set is nonnegative.
* `MulticolourRamsey.IsGram.add`, `MulticolourRamsey.IsGram.mul`, `MulticolourRamsey.IsGram.sum`,
  `MulticolourRamsey.IsGram.prod`, `MulticolourRamsey.IsGram.pow`: Gram kernels are closed under
  sums and products.
* `MulticolourRamsey.IsGram.dotProduct`: the function `fun x y ↦ σ x ⬝ᵥ σ y` is a Gram kernel.
-/

@[expose] public section

open Finset

namespace MulticolourRamsey

variable {α : Type*}

/-- The function `k` is a Gram kernel: there are a finite type `ι` and `F : α → ι → ℝ` such that
`k x y` is the dot product of `F x` and `F y`. -/
def IsGram (k : α → α → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (F : α → ι → ℝ), ∀ x y, k x y = ∑ a, F x a * F y a

namespace IsGram

variable {k k₁ k₂ : α → α → ℝ}

/-- **Lemma 3.2** for Gram kernels: the sum of `w x * w y * k x y` over the pairs of elements of
a finite set is a sum of squares. -/
lemma sum_mul_mul_nonneg (hk : IsGram k) (s : Finset α) (w : α → ℝ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * k x y := by
  obtain ⟨ι, _, F, hF⟩ := hk
  convert sum_nonneg fun a (_ : a ∈ univ) ↦ sq_nonneg (∑ x ∈ s, w x * F x a) using 1
  simp_rw [hF, sq, sum_mul_sum, mul_sum]
  rw [sum_comm (s := univ)]
  congr 1 with x
  rw [sum_comm (s := univ)]
  congr 1 with y
  congr 1 with a
  ring

lemma const {c : ℝ} (hc : 0 ≤ c) : IsGram fun _ _ : α ↦ c :=
  ⟨Unit, inferInstance, fun _ _ ↦ √c, fun _ _ ↦ by simp [Real.mul_self_sqrt hc]⟩

lemma add (h₁ : IsGram k₁) (h₂ : IsGram k₂) : IsGram fun x y ↦ k₁ x y + k₂ x y := by
  obtain ⟨ι₁, _, F₁, hF₁⟩ := h₁
  obtain ⟨ι₂, _, F₂, hF₂⟩ := h₂
  exact ⟨ι₁ ⊕ ι₂, inferInstance, fun x ↦ Sum.elim (F₁ x) (F₂ x), fun x y ↦ by simp [hF₁, hF₂]⟩

lemma mul (h₁ : IsGram k₁) (h₂ : IsGram k₂) : IsGram fun x y ↦ k₁ x y * k₂ x y := by
  obtain ⟨ι₁, _, F₁, hF₁⟩ := h₁
  obtain ⟨ι₂, _, F₂, hF₂⟩ := h₂
  refine ⟨ι₁ × ι₂, inferInstance, fun x (a, b) ↦ F₁ x a * F₂ x b, ?_⟩
  intro x y
  simp only [hF₁, hF₂, sum_mul_sum, Fintype.sum_prod_type]
  congr with a
  congr with b
  ring

lemma pow (hk : IsGram k) (n : ℕ) : IsGram fun x y ↦ k x y ^ n := by
  induction n with
  | zero => simpa using const (α := α) zero_le_one
  | succ n ih => simpa [pow_succ] using ih.mul hk

lemma sum {β : Type*} {t : Finset β} {k : β → α → α → ℝ} (hk : ∀ b ∈ t, IsGram (k b)) :
    IsGram fun x y ↦ ∑ b ∈ t, k b x y := by
  induction t using Finset.cons_induction with
  | empty => simpa using const (α := α) le_rfl
  | cons b t hb ih =>
    simp only [sum_cons]
    exact (hk b (mem_cons_self b t)).add (ih fun c hc ↦ hk c (mem_cons_of_mem hc))

lemma prod {β : Type*} {t : Finset β} {k : β → α → α → ℝ} (hk : ∀ b ∈ t, IsGram (k b)) :
    IsGram fun x y ↦ ∏ b ∈ t, k b x y := by
  induction t using Finset.cons_induction with
  | empty => simpa using const (α := α) zero_le_one
  | cons b t hb ih =>
    simp only [prod_cons]
    exact (hk b (mem_cons_self b t)).mul (ih fun c hc ↦ hk c (mem_cons_of_mem hc))

lemma dotProduct {ι : Type*} [Fintype ι] (σ : α → ι → ℝ) : IsGram fun x y ↦ σ x ⬝ᵥ σ y :=
  ⟨Fin (Fintype.card ι), inferInstance, fun x a ↦ σ x ((Fintype.equivFin ι).symm a),
    fun x y ↦ ((Fintype.equivFin ι).symm.sum_comp fun a ↦ σ x a * σ y a).symm⟩

end IsGram

end MulticolourRamsey
