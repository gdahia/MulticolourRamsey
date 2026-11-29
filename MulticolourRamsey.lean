/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module  -- shake: keep-all

public import MulticolourRamsey.BookAlgorithm.BoostBounds
public import MulticolourRamsey.BookAlgorithm.Parameters
public import MulticolourRamsey.BookAlgorithm.State
public import MulticolourRamsey.BookAlgorithm.Step
public import MulticolourRamsey.BookAlgorithm.Termination
public import MulticolourRamsey.BookTheorem
public import MulticolourRamsey.ColNeighbors
public import MulticolourRamsey.ColourDensity
public import MulticolourRamsey.ErdosSzekeres
public import MulticolourRamsey.GeometricLemma
public import MulticolourRamsey.GeometricLemma.Constants
public import MulticolourRamsey.GeometricLemma.GramKernel
public import MulticolourRamsey.GeometricLemma.SpecialFunction
public import MulticolourRamsey.GeometricLemma.TailEstimate
public import MulticolourRamsey.KeyLemma
public import MulticolourRamsey.MonoBook
public import MulticolourRamsey.RamseyBounds
public import MulticolourRamsey.RamseyNumber
public import MulticolourRamsey.UpperBound
public import MulticolourRamsey.UpperBound.Numerics

/-!
# Upper bounds for multicolour Ramsey numbers

The exponential improvement of the upper bound of Erdős and Szekeres for the `r`-colour Ramsey
numbers, from Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba,
*Upper bounds for multicolour Ramsey numbers*, J. Amer. Math. Soc. 39 (2026), 765–780,
[doi:10.1090/jams/1069](https://doi.org/10.1090/jams/1069). The results are numbered as in
[arXiv:2410.17197v2](https://arxiv.org/abs/2410.17197v2).

## Main statements

* `SimpleGraph.exists_eventually_ramseyNumber_le_exp_mul_pow`: Theorem 1.1. For each `r ≥ 2`
  there is `δ > 0` such that `R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for all sufficiently large
  `k`.
* `SimpleGraph.ramseyNumber_le_exp_mul_pow`: Theorem 5.1, the bound with
  `δ = 2 ^ (-160) * r ^ (-12)` for `k ≥ 2 ^ 200 * r ^ 20`.
* `SimpleGraph.exists_eventually_diagonalRamsey_le_exp_mul_pow`: the case of two colours.
* `MulticolourRamsey.exists_isMonoBook_card_eq`: Theorem 2.1, the book theorem.
* `MulticolourRamsey.exists_minColDensity_boost`: Lemma 2.2, the key lemma.
* `MulticolourRamsey.exists_beta_mul_exp_le_sum_dotProduct_ge`: Lemma 3.1, the geometric lemma.
* `MulticolourRamsey.exists_isMonoBook_colNeighbors_ge`: Lemma 5.2.
* `SimpleGraph.exists_isClique_le_card_of_ramseyNumber_le`: Ramsey's theorem.
-/
