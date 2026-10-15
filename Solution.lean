/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MulticolourRamsey.ColourDensity
public import MulticolourRamsey.Prereq.Ramsey
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Positivity.Finset
import MulticolourRamsey.BookTheorem
import MulticolourRamsey.GeometricLemma
import MulticolourRamsey.KeyLemma
import MulticolourRamsey.UpperBound

/-!
# Upper bounds for multicolour Ramsey numbers: proofs

Proofs of the statements of `Challenge.lean`. The definitions of monochromatic sets, of the Ramsey
numbers and of the colour neighbourhoods, and Ramsey's theorem `SimpleGraph.ramsey_fin_exists`,
are those of `MulticolourRamsey.Prereq.Ramsey` and `MulticolourRamsey.ColourDensity`. The six
statements of the paper are `exists_beta_mul_exp_le_sum_dotProduct_ge`,
`exists_minColDensity_boost`, `exists_isMonoBook_card_eq`, `ramseyNumber_le_exp_mul_pow`,
`exists_eventually_ramseyNumber_le_exp_mul_pow` and
`exists_eventually_diagonalRamsey_le_exp_mul_pow` of the library, with the definitions `beta`
(`β`), `C` and `IsMonoBook` unfolded.
-/

public section

open Finset Real
open Fintype (card)

namespace MulticolourRamsey

open SimpleGraph

/-- **Lemma 3.1**, the geometric lemma. Let `w` be the weights of a probability distribution on
a finite set `s`, and let `σ i`, for `i` in a nonempty set of `r` colours, be functions with
values in `ℝ ^ ι`. There are `λ ≥ -1` and a colour `i` such that the pairs `(x, y)` with
`⟨σ i x, σ i y⟩ ≥ λ` and `⟨σ j x, σ j y⟩ ≥ -1` for every `j ≠ i` have total weight at least
`3 ^ (-4 * r) * exp (-4 * r ^ (3 / 2) * √(λ + 1))`, where the weight of `(x, y)` is
`w x * w y`. -/
theorem exists_le_sum_dotProduct_ge {α ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq K]
    [Nonempty K] (s : Finset α) (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x) (hw1 : ∑ x ∈ s, w x = 1)
    (σ : K → α → ι → ℝ) :
    ∃ (l : ℝ) (i : K), -1 ≤ l ∧
      ((3 : ℝ) ^ (4 * card K))⁻¹ * exp (-(4 * card K * √(card K)) * √(l + 1)) ≤
        ∑ p ∈ s ×ˢ s with l ≤ σ i p.1 ⬝ᵥ σ i p.2 ∧ ∀ j, j ≠ i → -1 ≤ σ j p.1 ⬝ᵥ σ j p.2,
          w p.1 * w p.2 :=
  exists_beta_mul_exp_le_sum_dotProduct_ge s w hw hw1 σ

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- **Lemma 2.2**, the key lemma. Let `χ` be a labelling of the edges of the complete graph on
`V` with a nonempty set of `r` colours, let `X` be a nonempty set of vertices, let `Y i` be a set
of vertices for each colour `i`, and let `α i > 0`. Write `β = 3 ^ (-4 * r)` and
`C = 4 * r ^ (3 / 2)`. There are a vertex `x ∈ X`, a colour `ℓ`, sets `X' ⊆ X` and
`Y' i ⊆ N_i(x) ∩ Y i`, and `λ ≥ -1` such that `|X'| ≥ β * exp (-C * √(λ + 1)) * |X|`,
`p_ℓ(X', Y' ℓ) ≥ p_ℓ(X, Y ℓ) + λ * α ℓ`, and for every colour `i`,
`|Y' i| = p_i(X, Y i) * |Y i|` and `p_i(X', Y' i) ≥ p_i(X, Y i) - α i`. -/
theorem exists_minColDensity_add_mul_le [Nonempty K] (χ : TopEdgeLabeling V K) {X : Finset V}
    (hX : X.Nonempty) (Y : K → Finset V) {α : K → ℝ} (hα : ∀ i, 0 < α i) :
    ∃ x ∈ X, ∃ (ℓ : K) (X' : Finset V) (Y' : K → Finset V) (l : ℝ), X' ⊆ X ∧ -1 ≤ l ∧
      (∀ i, Y' i ⊆ colNeighbors χ i x ∩ Y i) ∧
      ((3 : ℝ) ^ (4 * card K))⁻¹ * exp (-(4 * card K * √(card K)) * √(l + 1)) * #X ≤ #X' ∧
      χ.minColDensity ℓ X (Y ℓ) + l * α ℓ ≤ χ.minColDensity ℓ X' (Y' ℓ) ∧
      ∀ i, #(Y' i) = χ.minColDensity i X (Y i) * #(Y i) ∧
        χ.minColDensity i X (Y i) - α i ≤ χ.minColDensity i X' (Y' i) :=
  exists_minColDensity_boost χ hX Y hα

/-- **Theorem 2.1**, the book theorem. Let `χ` be a labelling of the edges of the complete graph
on `V` with a nonempty set of `r` colours, let `X` be a set of vertices and, for each colour `i`,
let `Y i` be a nonempty set of vertices. Let `p > 0`, `μ ≥ 2 ^ 10 * r ^ 3` and
`t ≥ μ ^ 5 / p ^ 2`. If every `x ∈ X` has at least `p * |Y i|` neighbours of colour `i` in `Y i`
for every `i`, and `|X| ≥ (μ ^ 2 / p) ^ (μ * r * t)` and
`|Y i| ≥ (exp (2 ^ 13 * r ^ 3 / μ ^ 2) / p) ^ t * m`, then `χ` contains a monochromatic book
`(A, B)` with `|A| = t` and `|B| = m`: the sets `A` and `B` are disjoint, and the edges inside
`A` and between `A` and `B` have the same colour. -/
theorem exists_monochromatic_book_card_eq [Nonempty K] (χ : TopEdgeLabeling V K) (X : Finset V)
    (Y : K → Finset V) (hY : ∀ i, (Y i).Nonempty) {p μ : ℝ} {t m : ℕ} (hp : 0 < p)
    (hμ : 2 ^ 10 * card K ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t)
    (hdeg : ∀ i, ∀ x ∈ X, p * #(Y i) ≤ #(colNeighbors χ i x ∩ Y i))
    (hXcard : (μ ^ 2 / p) ^ (μ * card K * t) ≤ #X)
    (hYcard : ∀ i, (exp (2 ^ 13 * card K ^ 3 / μ ^ 2) / p) ^ t * m ≤ #(Y i)) :
    ∃ (i : K) (A B : Finset V), Disjoint A B ∧ χ.MonochromaticOf A i ∧
      χ.MonochromaticBetween A B i ∧ #A = t ∧ #B = m := by
  obtain ⟨i, A, B, ⟨hAB, hA, hB⟩, hAt, hBm⟩ :=
    exists_isMonoBook_card_eq χ X Y hY hp hμ ht hdeg hXcard hYcard
  exact ⟨i, A, B, hAB, hA, hB, hAt, hBm⟩

/-- **Theorem 5.1**. Let `r ≥ 2` and `k ≥ 2 ^ 200 * r ^ 20`. Then
`R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` with `δ = 2 ^ (-160) * r ^ (-12)`. -/
theorem ramseyNumber_le_exp_mul_pow_of_le {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    ramseyNumber (fun _ : Fin r ↦ k) ≤ exp (-((2 : ℝ) ^ 160 * r ^ 12)⁻¹ * k) * r ^ (r * k) := by
  simpa using ramseyNumber_le_exp_mul_pow (K := Fin r) (k := k) (by simpa using hr)
    (by simpa using hk)

/-- **Theorem 1.1**. For each `r ≥ 2` there is `δ > 0` such that
`R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for all sufficiently large `k`. -/
theorem exists_eventually_ramseyNumber_le_exp_mul_pow {r : ℕ} (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ramseyNumber (fun _ : Fin r ↦ k) ≤ exp (-δ * k) * r ^ (r * k) :=
  SimpleGraph.exists_eventually_ramseyNumber_le_exp_mul_pow hr

/-- The case `r = 2` of Theorem 1.1, the theorem of Campos, Griffiths, Morris and Sahasrabudhe:
there is `δ > 0` such that `R(k, k) ≤ exp (-δ * k) * 4 ^ k` for all sufficiently large `k`. -/
theorem exists_eventually_diagonalRamsey_le_exp_mul_pow :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop, diagonalRamsey k ≤ exp (-δ * k) * 4 ^ k :=
  SimpleGraph.exists_eventually_diagonalRamsey_le_exp_mul_pow

end MulticolourRamsey
