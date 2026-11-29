/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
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
two colors of Theorem 1.1). A labeling of the edges of the complete graph on `V` with colors in
`K` is a `SimpleGraph.TopEdgeLabeling V K`, and a clique of color `c` is a clique of the graph
`χ.labelGraph c` of the edges of color `c`.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Finset Real
open Fintype (card)

namespace SimpleGraph

/-- The Ramsey number of `n : K → ℕ`: the least `N` such that every labeling of the edges of the
complete graph on `Fin N` with colors in `K` has, for some color `c`, a clique of color `c` with
`n c` vertices. -/
noncomputable def ramseyNumber {K : Type*} (n : K → ℕ) : ℕ :=
  sInf {N | ∀ χ : TopEdgeLabeling (Fin N) K, ∃ (c : K) (s : Finset (Fin N)),
    (χ.labelGraph c).IsClique (s : Set (Fin N)) ∧ n c ≤ #s}

/-- The diagonal Ramsey number `R(k, k)`. -/
noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  ramseyNumber ![k, k]

end SimpleGraph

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
theorem exists_eventually_diagonalRamsey_le_exp_mul_pow' :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop, diagonalRamsey k ≤ exp (-δ * k) * 4 ^ k :=
  sorry

end SimpleGraph
