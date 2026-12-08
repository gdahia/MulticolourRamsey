/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import MulticolourRamsey.ColourDensity
public import MulticolourRamsey.GeometricLemma.Constants
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import MulticolourRamsey.BookAlgorithm.BoostBounds

/-!
# States of the multicolour book algorithm

The multicolour book algorithm starts from sets `X₀` and `Y₀ i`, one for each colour `i`, and
parameters `t`, `λ₀` and `δ`. It keeps a set `X`, sets `Y i` and cliques `T i` of colour `i`,
each vertex of `T i` joined in colour `i` to every vertex of `X` and of `Y i`. A colour step adds
a vertex to some `T j`, and a density-boost step of colour `ℓ` with value `λ > λ₀` increases
`p_ℓ(X, Y ℓ)`.

A state records these sets, the values `λ` of the density-boost steps of each colour, and the
bounds that the paper proves by induction on the number of steps: Lemma 4.1 for `p_i(X, Y i)`,
Lemma 4.4 for `|Y i|` and Lemma 4.5 for `|X|`. The lower bound `p₀` for the initial densities is
a parameter `p`.

## Main definitions

* `BookAlgorithm.epsilon`: the constant `ε = (β / r) * exp (-C * √(λ₀ + 1))` of the paper.
* `BookState`: a state of the algorithm.
* `BookState.steps`: the number of steps taken to reach a state.
* `BookState.init`: the initial state.

## Main statements

* `BookState.quarter_mul_prod_le`: `(δ / 4) * ∏ (1 + λ / t) ≤ 1 + δ`, where the product is over
  the density-boost steps of one colour.
* `BookState.sub_le_minColDensity`: `p_i(X, Y i) ≥ p - 3 * δ / 4`, the first part of Lemma 4.2.
-/

@[expose] public section

open Finset Real

namespace MulticolourRamsey

open SimpleGraph

namespace BookAlgorithm

/-- The constant `ε = (β / r) * exp (-C * √(λ₀ + 1))` of Section 4 of the paper: a colour step
keeps at least this proportion of `X`, up to one vertex. -/
noncomputable def epsilon (r : ℕ) (lam0 : ℝ) : ℝ :=
  beta r / r * exp (-C r * √(lam0 + 1))

lemma epsilon_pos {r : ℕ} (hr : 0 < r) (lam0 : ℝ) : 0 < epsilon r lam0 :=
  mul_pos (div_pos (beta_pos r) (mod_cast hr)) (exp_pos _)

lemma epsilon_le_beta {r : ℕ} (hr : 0 < r) (lam0 : ℝ) : epsilon r lam0 ≤ beta r :=
  (mul_le_mul (div_le_self (beta_pos r).le (mod_cast hr))
    (exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (C_nonneg r))
      (sqrt_nonneg _))) (exp_nonneg _) (beta_pos r).le).trans_eq (mul_one _)

lemma epsilon_le_one {r : ℕ} (hr : 0 < r) (lam0 : ℝ) : epsilon r lam0 ≤ 1 :=
  (epsilon_le_beta hr lam0).trans (beta_le_one r)

end BookAlgorithm

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- The sum over `K` of a function of `Function.update g j v`. -/
lemma sum_apply_update {β M : Type*} [AddCommMonoid M] (F : β → M) (g : K → β) (j : K) {v : β}
    {c : M} (h : F v = F (g j) + c) :
    ∑ i, F (Function.update g j v i) = ∑ i, F (g i) + c := by
  simp only [Function.apply_update fun _ ↦ F]
  rw [sum_update_of_mem (mem_univ j), h, sdiff_singleton_eq_erase, add_right_comm,
    add_sum_erase _ (fun i ↦ F (g i)) (mem_univ j)]

/-- A state of the multicolour book algorithm for the labelling `χ`, started from the sets `X₀`
and `Y₀ i` with parameters `p`, `δ`, `λ₀` and `t`. -/
structure BookState (χ : TopEdgeLabeling V K) (X₀ : Finset V) (Y₀ : K → Finset V)
    (p δ lam0 : ℝ) (t : ℕ) where
  /-- The reservoir. -/
  X : Finset V
  /-- The pages of the book of each colour. -/
  Y : K → Finset V
  /-- The set `T i` of the book of each colour `i`, a clique of colour `i`. -/
  T : K → Finset V
  /-- The values `λ` of the density-boost steps of each colour. -/
  boosts : K → List ℝ
  isClique : ∀ i, (χ.labelGraph i).IsClique (T i : Set V)
  adj_Y : ∀ i, ∀ x ∈ T i, ∀ y ∈ Y i, (χ.labelGraph i).Adj x y
  adj_X : ∀ i, ∀ x ∈ T i, ∀ y ∈ X, (χ.labelGraph i).Adj x y
  disjoint_Y : ∀ i, Disjoint (T i) (Y i)
  disjoint_X : ∀ i, Disjoint (T i) X
  card_T_le : ∀ i, #(T i) ≤ t
  lt_of_mem_boosts : ∀ i, ∀ l ∈ boosts i, lam0 < l
  le_minColDensity : ∀ i,
    δ * (1 - 1 / (t : ℝ)) ^ #(T i) * ((boosts i).map fun l ↦ 1 + l / (t : ℝ)).prod ≤
      χ.minColDensity i X (Y i) - p + δ
  le_card_Y : ∀ i, (p - 3 * δ / 4) ^ (#(T i) + (boosts i).length) * #(Y₀ i) ≤ #(Y i)
  le_card_X :
    BookAlgorithm.epsilon (Fintype.card K) lam0 ^ (∑ i, #(T i) + ∑ i, (boosts i).length) *
        exp (-C (Fintype.card K) * ∑ i, ((boosts i).map fun l ↦ √(l + 1)).sum) * #X₀ -
      (∑ i, #(T i) : ℕ) ≤ #X

namespace BookState

variable {χ : TopEdgeLabeling V K} {X₀ : Finset V} {Y₀ : K → Finset V} {p δ lam0 : ℝ} {t : ℕ}

/-- The number of steps taken to reach a state: the colour steps and the density-boost steps. -/
def steps (s : BookState χ X₀ Y₀ p δ lam0 t) : ℕ :=
  ∑ i, #(s.T i) + ∑ i, (s.boosts i).length

/-- The initial state of the algorithm. -/
def init (hp : ∀ i, p ≤ χ.minColDensity i X₀ (Y₀ i)) : BookState χ X₀ Y₀ p δ lam0 t where
  X := X₀
  Y := Y₀
  T _ := ∅
  boosts _ := []
  isClique := by simp
  adj_Y := by simp
  adj_X := by simp
  disjoint_Y := by simp
  disjoint_X := by simp
  card_T_le := by simp
  lt_of_mem_boosts := by simp
  le_minColDensity i := by simpa using hp i
  le_card_Y := by simp
  le_card_X := by simp

@[simp]
lemma steps_init (hp : ∀ i, p ≤ χ.minColDensity i X₀ (Y₀ i)) :
    (init hp : BookState χ X₀ Y₀ p δ lam0 t).steps = 0 := by
  simp [steps, init]

variable (s : BookState χ X₀ Y₀ p δ lam0 t)

lemma nonneg_of_mem_boosts (hlam : 0 ≤ lam0) (i : K) : ∀ l ∈ s.boosts i, 0 ≤ l :=
  fun l hl ↦ hlam.trans (s.lt_of_mem_boosts i l hl).le

lemma one_le_prod_boosts (ht : 0 < t) (hlam : 0 ≤ lam0) (i : K) :
    1 ≤ ((s.boosts i).map fun l ↦ 1 + l / (t : ℝ)).prod :=
  one_le_prod_map_one_add_div (mod_cast ht) (s.nonneg_of_mem_boosts hlam i)

lemma quarter_mul_prod_le_minColDensity (ht : 2 ≤ t) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam0) (i : K) :
    δ / 4 * ((s.boosts i).map fun l ↦ 1 + l / (t : ℝ)).prod ≤
      χ.minColDensity i s.X (s.Y i) - p + δ := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_
    (zero_le_one.trans (s.one_le_prod_boosts (by grind) hlam i))) (s.le_minColDensity i)
  linarith [mul_le_mul_of_nonneg_left (quarter_le_one_sub_inv_pow ht (s.card_T_le i)) hδ]

/-- The inequality `(δ / 4) * ∏ (1 + λ / t) ≤ 1 + δ` for the density-boost steps of a colour. -/
lemma quarter_mul_prod_le (ht : 2 ≤ t) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam0) (hp : 0 ≤ p) (i : K) :
    δ / 4 * ((s.boosts i).map fun l ↦ 1 + l / (t : ℝ)).prod ≤ 1 + δ := by
  linarith [s.quarter_mul_prod_le_minColDensity ht hδ hlam i,
    TopEdgeLabeling.minColDensity_le_one (χ := χ) (i := i) (X := s.X) (Y := s.Y i)]

/-- The first part of **Lemma 4.2**: `p_i(X, Y i) ≥ p - 3 * δ / 4`. -/
lemma sub_le_minColDensity (ht : 2 ≤ t) (hδ : 0 ≤ δ) (hlam : 0 ≤ lam0) (i : K) :
    p - 3 * δ / 4 ≤ χ.minColDensity i s.X (s.Y i) := by
  linarith [s.quarter_mul_prod_le_minColDensity ht hδ hlam i,
    mul_le_mul_of_nonneg_left (s.one_le_prod_boosts (by grind) hlam i)
      (by positivity : 0 ≤ δ / 4)]

lemma minColDensity_sub_add_pos (ht : 2 ≤ t) (hδ : 0 < δ) (hlam : 0 ≤ lam0) (i : K) :
    0 < χ.minColDensity i s.X (s.Y i) - p + δ := by
  linarith [s.sub_le_minColDensity ht hδ.le hlam i]

lemma sum_card_T_le : ∑ i, #(s.T i) ≤ Fintype.card K * t :=
  (sum_le_card_nsmul _ _ _ fun i _ ↦ s.card_T_le i).trans_eq (by simp)

end BookState

end MulticolourRamsey
