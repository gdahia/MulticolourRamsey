/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import MulticolourRamsey.RamseyNumber
public import MulticolourRamsey.UpperBound.Numerics
import Mathlib.Tactic.TypeStar
import MulticolourRamsey.UpperBound

/-!
# Upper bounds for multicolour Ramsey numbers

The statements of `Challenge.lean`, each proved by the library theorem with the same name without
the prime. The definitions `ramseyNumber`, `diagonalRamsey` and `δ` are those of the library.
-/

public section

open Finset Real
open Fintype (card)

namespace SimpleGraph

open MulticolourRamsey

/-- **Theorem 5.1**. Let `r ≥ 2` be the number of colors, and let `δ = 2 ^ (-160) * r ^ (-12)`.
Then `R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for every `k ≥ 2 ^ 200 * r ^ 20`. -/
theorem ramseyNumber_le_exp_mul_pow' {K : Type*} [Fintype K] {k : ℕ} (hr : 2 ≤ card K)
    (hk : 2 ^ 200 * card K ^ 20 ≤ k) :
    ramseyNumber (fun _ : K ↦ k) ≤ exp (-δ (card K) * k) * card K ^ (card K * k) :=
  ramseyNumber_le_exp_mul_pow hr hk

/-- The case of two colors of Theorem 1.1, the theorem of Campos, Griffiths, Morris and
Sahasrabudhe: there is `δ > 0` such that `R(k, k) ≤ exp (-δ * k) * 4 ^ k` for every sufficiently
large `k`. -/
theorem exists_eventually_diagonalRamsey_le_exp_mul_pow' :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop, diagonalRamsey k ≤ exp (-δ * k) * 4 ^ k :=
  exists_eventually_diagonalRamsey_le_exp_mul_pow

end SimpleGraph
