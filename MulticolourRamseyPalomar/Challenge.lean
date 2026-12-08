/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Combinatorics.Ramsey.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.TypeStar

/-!
# Upper bounds for multicolour Ramsey numbers

The main results of Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba,
*Upper bounds for multicolour Ramsey numbers*, J. Amer. Math. Soc. 39 (2026), 765–780,
[doi:10.1090/jams/1069](https://doi.org/10.1090/jams/1069), with the theorems numbered as in
[arXiv:2410.17197v2](https://arxiv.org/abs/2410.17197v2): for `r ≥ 2` colors,
`δ r = 2 ^ (-160) * r ^ (-12)` and `k ≥ 2 ^ 200 * r ^ 20`, the `r`-color Ramsey number satisfies
`R_r(k) ≤ exp (-δ r * k) * r ^ (r * k)` (Theorem 5.1, the explicit form of Theorem 1.1), and there
is `δ > 0` such that `R(k, k) ≤ exp (-δ * k) * 4 ^ k` for all sufficiently large `k` (the case of
two colors of Theorem 1.1). The Ramsey number `TauCeti.ramseyNumber n` of `n : K → ℕ` is the
least `N` such that every labeling of the edges of the complete graph on `Fin N` with colors in
`K` has, for some color `c`, a clique of `n c` vertices all of whose edges have color `c`, and
`R(k, k)` is `TauCeti.ramseyNumber ![k, k]`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Finset Real TauCeti
open Fintype (card)

/-- The constant `δ = 2 ^ (-160) * r ^ (-12)` of Theorem 5.1. -/
noncomputable def MulticolourRamsey.δ (r : ℕ) : ℝ :=
  ((2 : ℝ) ^ 160 * (r : ℝ) ^ 12)⁻¹

namespace SimpleGraph

open MulticolourRamsey

/-- **Theorem 5.1**. Let `r ≥ 2` be the number of colors, and let `δ = 2 ^ (-160) * r ^ (-12)`.
Then `R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for every `k ≥ 2 ^ 200 * r ^ 20`. -/
theorem ramseyNumber_le_exp_mul_pow' {K : Type*} [Fintype K] {k : ℕ} (hr : 2 ≤ card K)
    (hk : 2 ^ 200 * card K ^ 20 ≤ k) :
    ramseyNumber (fun _ : K ↦ k) ≤ exp (-δ (card K) * k) * card K ^ (card K * k) :=
  sorry

/-- The case of two colors of Theorem 1.1, the theorem of Campos, Griffiths, Morris and
Sahasrabudhe: there is `δ > 0` such that `R(k, k) ≤ exp (-δ * k) * 4 ^ k` for every sufficiently
large `k`. -/
theorem exists_eventually_ramseyNumber_fin_two_le_exp_mul_pow' :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop, ramseyNumber ![k, k] ≤ exp (-δ * k) * 4 ^ k :=
  sorry

end SimpleGraph
