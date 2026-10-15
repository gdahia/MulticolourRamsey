/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Matrix.Mul

/-!
# Upper bounds for multicolour Ramsey numbers: statements

The results of Balister, Bollobás, Campos, Griffiths, Hurley, Morris, Sahasrabudhe and Tiba,
*Upper bounds for multicolour Ramsey numbers*, arXiv:2410.17197v2. This module imports Mathlib
alone; the proofs are supplied by the companion `Solution` module.

* `exists_eventually_ramseyNumber_le_exp_mul_pow`: Theorem 1.1. For each `r ≥ 2` there is `δ > 0`
  such that `R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for all sufficiently large `k`.
* `ramseyNumber_le_exp_mul_pow_of_le`: Theorem 5.1. The bound holds with
  `δ = 2 ^ (-160) * r ^ (-12)` for every `k ≥ 2 ^ 200 * r ^ 20`.
* `exists_eventually_diagonalRamsey_le_exp_mul_pow`: the case `r = 2`, which is the theorem of
  Campos, Griffiths, Morris and Sahasrabudhe.
* `exists_monochromatic_book_card_eq`: Theorem 2.1, the book theorem.
* `exists_minColDensity_add_mul_le`: Lemma 2.2, the key lemma.
* `exists_le_sum_dotProduct_ge`: Lemma 3.1, the geometric lemma.

Edge labellings are those of Mathlib (`SimpleGraph.EdgeLabeling`, `SimpleGraph.TopEdgeLabeling`).
The definitions of monochromatic sets, of the Ramsey numbers `SimpleGraph.ramseyNumber` and
`SimpleGraph.diagonalRamsey`, and of the colour neighbourhoods `SimpleGraph.colNeighbors` are
those of Bhavik Mehta's formalization of the theorem of Campos, Griffiths, Morris and
Sahasrabudhe, <https://github.com/b-mehta/ExponentialRamsey>. The Ramsey number is defined
with `Nat.find`, so its definition needs Ramsey's theorem, `SimpleGraph.ramsey_fin_exists`, which
is stated here and proved in the `Solution` module.
-/

@[expose] public section

open Finset Real
open Fintype (card)

namespace SimpleGraph

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {K K' : Type*}

/-! ### Monochromatic sets and Ramsey numbers -/

namespace EdgeLabeling

/-- `χ.MonochromaticOf m c` says that every edge in `m` is assigned the colour `c` by `m`. -/
def MonochromaticOf (C : EdgeLabeling G K) (m : Set V) (c : K) : Prop :=
  ∀ ⦃x⦄, x ∈ m → ∀ ⦃y⦄, y ∈ m → (h : G.Adj x y) → C.get x y h = c

theorem monochromaticOf_iff_pairwise (C : EdgeLabeling G K) {m : Set V}
    {c : K} :
    C.MonochromaticOf m c ↔ m.Pairwise fun x y => ∀ h : G.Adj x y, C.get x y h = c := by
  refine forall₄_congr fun _ _ _ _ => ⟨fun _ _ => by simpa, fun ne ad => ?_⟩
  simp only [ne_eq] at ne
  exact (ne (G.ne_of_adj ad)) ad

end EdgeLabeling

instance [DecidableEq K] [DecidableEq V] [DecidableRel G.Adj] (C : EdgeLabeling G K) (m : Finset V)
    (c : K) : Decidable (C.MonochromaticOf m c) :=
  decidable_of_iff' _ C.monochromaticOf_iff_pairwise

namespace EdgeLabeling

/-- The predicate `χ.MonochromaticBetween X Y k` says every edge between `X` and `Y` is labelled
`k` by the labelling `χ`. -/
def MonochromaticBetween (C : EdgeLabeling G K) (X Y : Set V) (k : K) : Prop :=
  ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ Y → (h : G.Adj x y) → C.get x y h = k

end EdgeLabeling

open EdgeLabeling

/-- The predicate `is_ramsey_valid V n` says that the type `V` is large enough to guarantee a
clique of size `n k` for some colour `k : K`.
-/
def IsRamseyValid (V : Type*) (n : K → ℕ) : Prop :=
  ∀ C : TopEdgeLabeling V K, ∃ (m : Finset V) (c : _), C.MonochromaticOf m c ∧ n c ≤ m.card

instance [DecidableEq K] [Fintype K] [DecidableEq V] [Fintype V] (n : K → ℕ) :
    Decidable (IsRamseyValid V n) :=
  Fintype.decidableForallFintype

/-- **Ramsey's theorem**: for every tuple `n` of natural numbers indexed by a finite set of
colours, every labelling of the edges of a sufficiently large complete graph contains, for some
colour `k`, a set of `n k` vertices all of whose edges have colour `k`. -/
theorem ramsey_fin_exists [Finite K] (n : K → ℕ) : ∃ N, IsRamseyValid (Fin N) n :=
  sorry

variable [DecidableEq K] [Fintype K]

/-- Given a tuple `n : K → ℕ` of naturals indexed by `K`, define the ramsey number as the smallest
`N` such that any labelling of the complete graph on `N` vertices with `K` labels contains a
subset of size `n k` in which every edge is labelled `k`.
While this definition is computable, it is not at all efficient to compute.
-/
def ramseyNumber (n : K → ℕ) : ℕ :=
  Nat.find (ramsey_fin_exists n)

/-- The diagonal ramsey number, defined by R(k, k). -/
def diagonalRamsey (k : ℕ) : ℕ :=
  ramseyNumber ![k, k]

end SimpleGraph

/-! ### Colour neighbourhoods and minimum colour densities -/

namespace SimpleGraph

variable {V K : Type*} [Fintype V] [DecidableEq V] [DecidableEq K]

/-- The set of neighbours of `x` which are joined to it by edges labelled `k`. -/
def colNeighbors (χ : TopEdgeLabeling V K) (k : K) (x : V) : Finset V :=
  neighborFinset (χ.labelGraph k) x

/-- The minimum over `x ∈ X` of the density `|N_i(x) ∩ Y| / |Y|` of the neighbourhood of `x` of
colour `i` in `Y`. It is `1` if `X` is empty. This is `p_i(X, Y)` in the paper. -/
noncomputable def TopEdgeLabeling.minColDensity (χ : TopEdgeLabeling V K) (i : K)
    (X Y : Finset V) : ℝ :=
  if h : X.Nonempty then X.inf' h fun x ↦ (#(colNeighbors χ i x ∩ Y) : ℝ) / #Y else 1

end SimpleGraph

namespace MulticolourRamsey

open SimpleGraph

/-! ### Statements -/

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
  sorry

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
  sorry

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
      χ.MonochromaticBetween A B i ∧ #A = t ∧ #B = m :=
  sorry

/-- **Theorem 5.1**. Let `r ≥ 2` and `k ≥ 2 ^ 200 * r ^ 20`. Then
`R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` with `δ = 2 ^ (-160) * r ^ (-12)`. -/
theorem ramseyNumber_le_exp_mul_pow_of_le {r k : ℕ} (hr : 2 ≤ r) (hk : 2 ^ 200 * r ^ 20 ≤ k) :
    ramseyNumber (fun _ : Fin r ↦ k) ≤ exp (-((2 : ℝ) ^ 160 * r ^ 12)⁻¹ * k) * r ^ (r * k) :=
  sorry

/-- **Theorem 1.1**. For each `r ≥ 2` there is `δ > 0` such that
`R_r(k) ≤ exp (-δ * k) * r ^ (r * k)` for all sufficiently large `k`. -/
theorem exists_eventually_ramseyNumber_le_exp_mul_pow {r : ℕ} (hr : 2 ≤ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ramseyNumber (fun _ : Fin r ↦ k) ≤ exp (-δ * k) * r ^ (r * k) :=
  sorry

/-- The case `r = 2` of Theorem 1.1, the theorem of Campos, Griffiths, Morris and Sahasrabudhe:
there is `δ > 0` such that `R(k, k) ≤ exp (-δ * k) * 4 ^ k` for all sufficiently large `k`. -/
theorem exists_eventually_diagonalRamsey_le_exp_mul_pow :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in Filter.atTop, diagonalRamsey k ≤ exp (-δ * k) * 4 ^ k :=
  sorry

end MulticolourRamsey
