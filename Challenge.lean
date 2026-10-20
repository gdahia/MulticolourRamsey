/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib

/-!
# Upper bounds for multicolour Ramsey numbers

Results of Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba,
*Upper bounds for multicolour Ramsey numbers*, arXiv:2410.17197v2: for each $r \ge 2$ there is
$\delta > 0$ such that the $r$-colour Ramsey number satisfies $R_r(k) \le e^{-\delta k} r^{rk}$
for all sufficiently large $k$, with the explicit $\delta$ of Theorem 5.1, together with the book
theorem, the key lemma and the geometric lemma of the paper.

A labelling of the edges of the complete graph on `V` with colours in `K` is a
`SimpleGraph.TopEdgeLabeling V K`, and a clique of colour `c` is a clique of the graph
`χ.labelGraph c` of the edges of colour `c`. The Ramsey number is the least `N` for which every
labelling of the complete graph on `Fin N` has the required clique, so Ramsey's theorem is stated
as well.

The proofs are in `Solution.lean`.
-/

@[expose] public section

open Finset Real
open Fintype (card)

namespace SimpleGraph

/-- The Ramsey number of `n : K → ℕ`: the least `N` such that every labelling of the edges of the
complete graph on `Fin N` with colours in `K` has, for some colour `c`, a clique of colour `c`
with `n c` vertices. -/
noncomputable def ramseyNumber {K : Type*} (n : K → ℕ) : ℕ :=
  sInf {N | ∀ χ : TopEdgeLabeling (Fin N) K, ∃ (c : K) (s : Finset (Fin N)),
    (χ.labelGraph c).IsClique (s : Set (Fin N)) ∧ n c ≤ #s}

/-- The diagonal Ramsey number `R(k, k)`. -/
noncomputable def diagonalRamsey (k : ℕ) : ℕ :=
  ramseyNumber ![k, k]

section

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

/-- The set `N_k(x)` of the vertices joined to `x` by an edge of colour `k`. -/
def colNeighbors (χ : TopEdgeLabeling V K) (k : K) (x : V) : Finset V :=
  (χ.labelGraph k).neighborFinset x

end

namespace TopEdgeLabeling

section

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

/-- The minimum over `x ∈ X` of the density `|N_i(x) ∩ Y| / |Y|` of the neighbourhood of `x` of
colour `i` in `Y`. It is `1` if `X` is empty. This is `p_i(X, Y)` in the paper. -/
noncomputable def minColDensity (χ : TopEdgeLabeling V K) (i : K) (X Y : Finset V) : ℝ :=
  if X.Nonempty then sInf ((fun x ↦ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y) '' X) else 1

end

variable {V K : Type*}

/-- The pair `(A, B)` is a monochromatic book of colour `i` in the labelling `χ`: the sets `A`
and `B` are disjoint, `A` is a clique of colour `i`, and every vertex of `A` is joined in colour
`i` to every vertex of `B`. -/
def IsMonoBook (χ : TopEdgeLabeling V K) (i : K) (A B : Finset V) : Prop :=
  Disjoint A B ∧ (χ.labelGraph i).IsClique (A : Set V) ∧
    ∀ x ∈ A, ∀ y ∈ B, (χ.labelGraph i).Adj x y

end TopEdgeLabeling

end SimpleGraph

namespace MulticolourRamsey

/-- The constant `β = 3 ^ (-4 * r)` of the paper. -/
noncomputable def beta (r : ℕ) : ℝ := ((3 : ℝ) ^ (4 * r))⁻¹

/-- The constant `C = 4 * r ^ (3 / 2)` of the paper. -/
noncomputable def C (r : ℕ) : ℝ := 4 * r * √r

/-- The constant `δ = 2 ^ (-160) * r ^ (-12)` of Theorem 5.1. -/
noncomputable def UpperBound.delta (r : ℕ) : ℝ := ((2 : ℝ) ^ 160 * (r : ℝ) ^ 12)⁻¹

end MulticolourRamsey

namespace SimpleGraph

open MulticolourRamsey

/-- **Theorem 1.1**. For every `r ≥ 2` there is `δ > 0` such that
`R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for every sufficiently large `k`. -/
theorem exists_eventually_ramseyNumber_le_exp_mul_pow' {r : ℕ} (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ramseyNumber (fun _ : Fin r ↦ k) ≤ exp (-δ * k) * r ^ (r * k) :=
  sorry

/-- **Theorem 5.1**. Let `r ≥ 2` be the number of colours, and let `δ = 2 ^ (-160) * r ^ (-12)`.
Then `R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for every `k ≥ 2 ^ 200 * r ^ 20`. -/
theorem ramseyNumber_le_exp_mul_pow' {K : Type*} [Fintype K] {k : ℕ} (hr : 2 ≤ card K)
    (hk : 2 ^ 200 * card K ^ 20 ≤ k) :
    ramseyNumber (fun _ : K ↦ k) ≤
      exp (-UpperBound.delta (card K) * k) * card K ^ (card K * k) :=
  sorry

/-- The case of two colours of Theorem 1.1, the theorem of Campos, Griffiths, Morris and
Sahasrabudhe: there is `δ > 0` such that `R(k, k) ≤ exp (-δ * k) * 4 ^ k` for every sufficiently
large `k`. -/
theorem exists_eventually_diagonalRamsey_le_exp_mul_pow' :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop, diagonalRamsey k ≤ exp (-δ * k) * 4 ^ k :=
  sorry

/-- **Ramsey's theorem**: if `K` is finite, every labelling of the edges of the complete graph on
at least `ramseyNumber n` vertices has, for some colour `c`, a clique of colour `c` with `n c`
vertices. -/
theorem exists_isClique_le_card_of_ramseyNumber_le' {V K : Type*} {n : K → ℕ} [Fintype V]
    [Finite K] (χ : TopEdgeLabeling V K) (h : ramseyNumber n ≤ card V) :
    ∃ (c : K) (s : Finset V), (χ.labelGraph c).IsClique (s : Set V) ∧ n c ≤ #s :=
  sorry

end SimpleGraph

namespace MulticolourRamsey

open SimpleGraph

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- **Theorem 2.1**, the book theorem. Let `χ` be a labelling of the edges of the complete graph
on `V` with `r` colours, let `X` be a set of vertices and, for each colour `i`, let `Y i` be a
nonempty set of vertices. Let `p > 0`, `μ ≥ 2 ^ 10 * r ^ 3` and `t ≥ μ ^ 5 / p ^ 2`. If every
`x ∈ X` has at least `p * |Y i|` neighbours of colour `i` in `Y i` for every `i`, and
`|X| ≥ (μ ^ 2 / p) ^ (μ * r * t)` and `|Y i| ≥ (exp (2 ^ 13 * r ^ 3 / μ ^ 2) / p) ^ t * m`, then
`χ` contains a monochromatic book `(A, B)` with `|A| = t` and `|B| = m`. -/
theorem exists_isMonoBook_card_eq' [Nonempty K] (χ : TopEdgeLabeling V K) (X : Finset V)
    (Y : K → Finset V) (hY : ∀ i, (Y i).Nonempty) {p μ : ℝ} {t m : ℕ} (hp : 0 < p)
    (hμ : 2 ^ 10 * card K ^ 3 ≤ μ) (ht : μ ^ 5 / p ^ 2 ≤ t)
    (hdeg : ∀ i, ∀ x ∈ X, p * #(Y i) ≤ #(colNeighbors χ i x ∩ Y i))
    (hXcard : (μ ^ 2 / p) ^ (μ * card K * t) ≤ #X)
    (hYcard : ∀ i, (exp (2 ^ 13 * card K ^ 3 / μ ^ 2) / p) ^ t * m ≤ #(Y i)) :
    ∃ (i : K) (A B : Finset V), χ.IsMonoBook i A B ∧ #A = t ∧ #B = m :=
  sorry

/-- **Lemma 2.2**, the key lemma. Let `χ` be a labelling of the edges of the complete graph on
`V` with a nonempty set of `r` colours, let `X` be a nonempty set of vertices, let `Y i` be a set
of vertices for each colour `i`, and let `α i > 0`. There are a vertex `x ∈ X`, a colour `ℓ`, sets
`X' ⊆ X` and `Y' i ⊆ N_i(x) ∩ Y i`, and `λ ≥ -1` such that
`|X'| ≥ β * exp (-C * √(λ + 1)) * |X|`, `p_ℓ(X', Y' ℓ) ≥ p_ℓ(X, Y ℓ) + λ * α ℓ`, and for every
colour `i`, `|Y' i| = p_i(X, Y i) * |Y i|` and `p_i(X', Y' i) ≥ p_i(X, Y i) - α i`. -/
theorem exists_minColDensity_boost' [Nonempty K] (χ : TopEdgeLabeling V K) {X : Finset V}
    (hX : X.Nonempty) (Y : K → Finset V) {α : K → ℝ} (hα : ∀ i, 0 < α i) :
    ∃ x ∈ X, ∃ (ℓ : K) (X' : Finset V) (Y' : K → Finset V) (l : ℝ), X' ⊆ X ∧ -1 ≤ l ∧
      (∀ i, Y' i ⊆ colNeighbors χ i x ∩ Y i) ∧
      beta (card K) * exp (-C (card K) * √(l + 1)) * #X ≤ #X' ∧
      χ.minColDensity ℓ X (Y ℓ) + l * α ℓ ≤ χ.minColDensity ℓ X' (Y' ℓ) ∧
      ∀ i, #(Y' i) = χ.minColDensity i X (Y i) * #(Y i) ∧
        χ.minColDensity i X (Y i) - α i ≤ χ.minColDensity i X' (Y' i) :=
  sorry

/-- **Lemma 3.1**, the geometric lemma. Let `w` be the weights of a probability distribution on
a finite set `s`, and let `σ i`, for `i` in a nonempty set of `r` colours, be functions with
values in `ℝ ^ ι`. There are `λ ≥ -1` and a colour `i` such that the pairs `(x, y)` with
`⟨σ i x, σ i y⟩ ≥ λ` and `⟨σ j x, σ j y⟩ ≥ -1` for every `j ≠ i` have total weight at least
`β * exp (-C * √(λ + 1))`, where the weight of `(x, y)` is `w x * w y`. -/
theorem exists_beta_mul_exp_le_sum_dotProduct_ge' {α ι K : Type*} [Fintype ι] [Fintype K]
    [DecidableEq K] [Nonempty K] (s : Finset α) (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hw1 : ∑ x ∈ s, w x = 1) (σ : K → α → ι → ℝ) :
    ∃ (l : ℝ) (i : K), -1 ≤ l ∧
      beta (card K) * exp (-C (card K) * √(l + 1)) ≤
        ∑ p ∈ s ×ˢ s with l ≤ σ i p.1 ⬝ᵥ σ i p.2 ∧ ∀ j, j ≠ i → -1 ≤ σ j p.1 ⬝ᵥ σ j p.2,
          w p.1 * w p.2 :=
  sorry

end MulticolourRamsey
