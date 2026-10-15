/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import MulticolourRamsey.ColourDensity
public import MulticolourRamsey.GeometricLemma.Constants
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset
import MulticolourRamsey.GeometricLemma

/-!
# The key lemma

Lemma 2.2 of the paper, which is applied in each step of the multicolour book algorithm. It
follows from the geometric lemma, applied to a uniform random element of `X` and to the functions

`σ i x = (𝟙_{N'_i(x)} - p_i * 𝟙_{Y i}) / √(α i * p_i * |Y i|)`,

where `p_i = p_i(X, Y i)` and `N'_i(x)` is a set of exactly `p_i * |Y i|` neighbours of `x` of
colour `i` in `Y i`. The inner product of `σ i x` and `σ i y` is at least `λ` if and only if
`N'_i(x)` and `N'_i(y)` have at least `(p_i + λ * α i) * p_i * |Y i|` common elements.
-/

public section

open Finset Real

namespace MulticolourRamsey

open SimpleGraph

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

/-- Every `x ∈ X` has a set of exactly `p_i(X, Y) * |Y|` neighbours of colour `i` in `Y`. -/
lemma exists_subset_colNeighbors_card_eq (χ : TopEdgeLabeling V K) (i : K) {X : Finset V}
    (Y : Finset V) {x : V} (hx : x ∈ X) :
    ∃ N ⊆ colNeighbors χ i x ∩ Y, (#N : ℝ) = χ.minColDensity i X Y * #Y := by
  obtain ⟨x₀, -, h₀⟩ :=
    TopEdgeLabeling.exists_mem_minColDensity_mul_card_eq (χ := χ) (i := i) (Y := Y) ⟨x, hx⟩
  obtain ⟨N, hN, hcard⟩ := exists_subset_card_eq (s := colNeighbors χ i x ∩ Y)
    (Nat.cast_le (α := ℝ).1 (h₀.symm.trans_le (TopEdgeLabeling.minColDensity_mul_card_le hx)))
  exact ⟨N, hN, by rw [hcard, h₀]⟩

/-- The sum over `z` of the product of `𝟙_A z - p * 𝟙_Y z` and `𝟙_B z - p * 𝟙_Y z`, for subsets
`A` and `B` of `Y`. -/
private lemma sum_indicator_sub_mul_indicator_sub {A B Y : Finset V} (hA : A ⊆ Y) (hB : B ⊆ Y)
    (p : ℝ) :
    ∑ z, ((if z ∈ A then (1 : ℝ) else 0) - p * if z ∈ Y then 1 else 0) *
        ((if z ∈ B then (1 : ℝ) else 0) - p * if z ∈ Y then 1 else 0) =
      #(A ∩ B) - p * #A - p * #B + p ^ 2 * #Y := by
  have hterm (z : V) : ((if z ∈ A then (1 : ℝ) else 0) - p * if z ∈ Y then 1 else 0) *
      ((if z ∈ B then (1 : ℝ) else 0) - p * if z ∈ Y then 1 else 0) =
      (if z ∈ A ∩ B then (1 : ℝ) else 0) - p * (if z ∈ A then 1 else 0) -
        p * (if z ∈ B then 1 else 0) + p ^ 2 * if z ∈ Y then 1 else 0 := by
    grind
  rw [Fintype.sum_congr _ _ hterm]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_boole, filter_mem_eq_inter,
    univ_inter]

/-- The vector `σ_i(x) = (𝟙_N - p * 𝟙_Y) / √c` of the proof of the key lemma, with
`N = N'_i(x)`. -/
private noncomputable def sigma (N Y : Finset V) (p c : ℝ) (z : V) : ℝ :=
  ((if z ∈ N then (1 : ℝ) else 0) - p * if z ∈ Y then 1 else 0) / √c

private lemma sigma_dotProduct {A B Y : Finset V} (hA : A ⊆ Y) (hB : B ⊆ Y) {p c : ℝ}
    (hc : 0 ≤ c) :
    sigma A Y p c ⬝ᵥ sigma B Y p c =
      (#(A ∩ B) - p * #A - p * #B + p ^ 2 * #Y) / c := by
  simp only [dotProduct, sigma, div_mul_div_comm, ← sum_div, mul_self_sqrt hc,
    sum_indicator_sub_mul_indicator_sub hA hB]

/-- The inequality on the densities that a lower bound for the inner product gives. -/
private lemma add_mul_le_div_of_le_div {q c n p a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hp : D = 0 → p = 0) (hq : q ≤ (c - p * D) / (a * D)) (hc : c ≤ n) : p + q * a ≤ n / D := by
  rcases hD.eq_or_lt with rfl | hD
  · simp only [mul_zero, sub_zero, div_zero] at hq ⊢
    nlinarith [hp rfl]
  · rw [le_div_iff₀ hD]
    nlinarith [(le_div_iff₀ (mul_pos ha hD)).1 hq]

/-- If the inner products of the vector of `x` with the vectors of the elements of `X'` are at
least `q`, then the minimum density from `X'` to the chosen neighbourhood `N x` of `x` is at least
`p_i(X, Y) + q * a`. -/
private lemma minColDensity_add_mul_le {χ : TopEdgeLabeling V K} {i : K} {X X' Y : Finset V}
    {a q : ℝ} (ha : 0 < a) {N : V → Finset V} (hNsub : ∀ x ∈ X, N x ⊆ colNeighbors χ i x ∩ Y)
    (hNcard : ∀ x ∈ X, (#(N x) : ℝ) = χ.minColDensity i X Y * #Y) {x : V} (hx : x ∈ X)
    (hX' : X' ⊆ X) (hX'ne : X'.Nonempty)
    (hq : ∀ y ∈ X', q ≤
      sigma (N x) Y (χ.minColDensity i X Y) (a * (χ.minColDensity i X Y * #Y)) ⬝ᵥ
        sigma (N y) Y (χ.minColDensity i X Y) (a * (χ.minColDensity i X Y * #Y))) :
    χ.minColDensity i X Y + q * a ≤ χ.minColDensity i X' (N x) := by
  obtain ⟨x₀, -, h₀⟩ :=
    TopEdgeLabeling.exists_mem_minColDensity_eq (χ := χ) (i := i) (Y := Y) ⟨x, hx⟩
  have hD : 0 ≤ χ.minColDensity i X Y * #Y :=
    mul_nonneg TopEdgeLabeling.minColDensity_nonneg (Nat.cast_nonneg _)
  refine (TopEdgeLabeling.le_minColDensity_iff hX'ne).2 ?_
  intro y hy
  rw [hNcard x hx]
  refine add_mul_le_div_of_le_div (c := #(N x ∩ N y)) ha hD ?_ ((hq y hy).trans_eq ?_)
    (Nat.cast_le.2 (card_le_card (subset_inter
      (inter_subset_right.trans ((hNsub y (hX' hy)).trans inter_subset_left)) inter_subset_left)))
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · rw [h₀, h, div_zero]
  · rw [sigma_dotProduct ((hNsub x hx).trans inter_subset_right)
      ((hNsub y (hX' hy)).trans inter_subset_right) (mul_nonneg ha.le hD), hNcard x hx,
      hNcard y (hX' hy)]
    ring

omit [Fintype V] [DecidableEq V] in
/-- If the pairs of elements of `X` with the property `P` have density at least `B` in `X × X`,
then some `x ∈ X` forms such a pair with at least `B * |X|` elements of `X`. -/
private lemma exists_mul_card_le_card_filter {X : Finset V} (hX : X.Nonempty) {P : V × V → Prop}
    [DecidablePred P] {B : ℝ} (h : B ≤ ∑ q ∈ X ×ˢ X with P q, (#X : ℝ)⁻¹ * (#X : ℝ)⁻¹) :
    ∃ x ∈ X, B * #X ≤ #{y ∈ X | P (x, y)} := by
  have hXpos : (0 : ℝ) < #X := mod_cast hX.card_pos
  by_contra! hlt
  refine h.not_gt ?_
  rw [sum_filter, sum_product]
  refine (sum_lt_sum_of_nonempty hX (g := fun _ ↦ B / #X) ?_).trans_eq
    (by simp [mul_div_cancel₀ _ hXpos.ne'])
  intro x hx
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv, ← div_eq_mul_inv,
    div_lt_div_iff_of_pos_right hXpos, div_lt_iff₀ hXpos]
  exact hlt x hx

/-- **Lemma 2.2**, the key lemma. Let `X` be a nonempty set of vertices, let `Y i` be a set of
vertices for each colour `i`, and let `α i > 0`. There are a vertex `x ∈ X`, a colour `ℓ`, sets
`X' ⊆ X` and `Y' i ⊆ N_i(x) ∩ Y i`, and `λ ≥ -1` such that
`|X'| ≥ β * exp (-C * √(λ + 1)) * |X|`, `p_ℓ(X', Y' ℓ) ≥ p_ℓ(X, Y ℓ) + λ * α ℓ`, and for every
colour `i`, `|Y' i| = p_i(X, Y i) * |Y i|` and `p_i(X', Y' i) ≥ p_i(X, Y i) - α i`. -/
theorem exists_minColDensity_boost [Fintype K] [Nonempty K] (χ : TopEdgeLabeling V K)
    {X : Finset V} (hX : X.Nonempty) (Y : K → Finset V) {α : K → ℝ} (hα : ∀ i, 0 < α i) :
    ∃ x ∈ X, ∃ (ℓ : K) (X' : Finset V) (Y' : K → Finset V) (l : ℝ), X' ⊆ X ∧ -1 ≤ l ∧
      (∀ i, Y' i ⊆ colNeighbors χ i x ∩ Y i) ∧
      beta (Fintype.card K) * exp (-C (Fintype.card K) * √(l + 1)) * #X ≤ #X' ∧
      χ.minColDensity ℓ X (Y ℓ) + l * α ℓ ≤ χ.minColDensity ℓ X' (Y' ℓ) ∧
      ∀ i, #(Y' i) = χ.minColDensity i X (Y i) * #(Y i) ∧
        χ.minColDensity i X (Y i) - α i ≤ χ.minColDensity i X' (Y' i) := by
  choose! N hNsub hNcard using fun (i : K) (x : V) (hx : x ∈ X) ↦
    exists_subset_colNeighbors_card_eq χ i (Y i) hx
  have hXpos : (0 : ℝ) < #X := mod_cast hX.card_pos
  obtain ⟨l, ℓ, hl, hsum⟩ := exists_beta_mul_exp_le_sum_dotProduct_ge X
    (fun _ ↦ (#X : ℝ)⁻¹) (fun _ _ ↦ by positivity) (by simp [hXpos.ne'])
    fun i x ↦ sigma (N i x) (Y i) (χ.minColDensity i X (Y i))
      (α i * (χ.minColDensity i X (Y i) * #(Y i)))
  obtain ⟨x, hx, hxcard⟩ := exists_mul_card_le_card_filter hX hsum
  have hX' := card_pos.1 (Nat.cast_pos.1 ((mul_pos (mul_pos (beta_pos (Fintype.card K))
    (exp_pos (-C (Fintype.card K) * √(l + 1)))) hXpos).trans_le hxcard))
  refine ⟨x, hx, ℓ, _, fun i ↦ N i x, l, filter_subset _ _, hl, fun i ↦ hNsub i x hx, hxcard,
    ?_, ?_⟩
  · refine minColDensity_add_mul_le (hα ℓ) (hNsub ℓ) (hNcard ℓ) hx (filter_subset _ _) hX' ?_
    intro y hy
    obtain ⟨-, hyℓ, -⟩ := mem_filter.1 hy
    exact hyℓ
  · intro i
    refine ⟨hNcard i x hx, ?_⟩
    rw [sub_eq_add_neg, ← neg_one_mul]
    refine minColDensity_add_mul_le (hα i) (hNsub i) (hNcard i) hx (filter_subset _ _) hX' ?_
    intro y hy
    obtain ⟨-, hyℓ, hyj⟩ := mem_filter.1 hy
    rcases eq_or_ne i ℓ with rfl | hi
    · exact hl.trans hyℓ
    · exact hyj i hi

end MulticolourRamsey
