/-
Copyright (c) 2023 Bhavik Mehta, 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta, Gabriel Dahia
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.DFinsupp.WellFounded
import MulticolourRamsey.ColNeighbors

/-!
# Ramsey numbers

The Ramsey number `SimpleGraph.ramseyNumber n` of `n : K → ℕ` is the least $N$ such that every
labelling of the edges of the complete graph on `Fin N` with colours in `K` has, for some colour
$c$, a clique of colour $c$ with $n(c)$ vertices. A clique of colour $c$ is a clique of the graph
`χ.labelGraph c` of the edges of colour $c$. The definitions follow Bhavik Mehta's formalization
of the theorem of Campos, Griffiths, Morris and Sahasrabudhe.

## Main definitions

* `SimpleGraph.ramseyNumber`: the Ramsey number $R(n)$.
* `SimpleGraph.diagonalRamsey`: the diagonal Ramsey number $R(k, k)$.

## Main statements

* `SimpleGraph.exists_isClique_le_card_of_ramseyNumber_le`: Ramsey's theorem. If `K` is finite,
  every labelling of the edges of the complete graph on at least `ramseyNumber n` vertices has,
  for some colour `c`, a clique of colour `c` with `n c` vertices.
* `SimpleGraph.ramseyNumber_le_sum_add_two_sub_card`: the recursion of Erdős and Szekeres,
  $R(n) \le \sum_k R(n - e_k) + 2 - r$ if $n(k) \ge 2$ for every colour $k$.
-/

@[expose] public section

open Finset Function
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

variable {V V' K : Type*} {n : K → ℕ}

namespace TopEdgeLabeling

lemma labelGraph_pullback (χ : TopEdgeLabeling V K) (f : V' ↪ V) (c : K) :
    (χ.pullback f).labelGraph c = (χ.labelGraph c).comap f := by
  ext x y
  simp only [labelGraph_adj, comap_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
  rfl

/-- A clique of colour `c` of the labelling induced by `χ` through an embedding `f` is mapped by
`f` to a clique of colour `c` of `χ`. -/
lemma isClique_map_of_pullback {χ : TopEdgeLabeling V K} {f : V' ↪ V} {c : K} {s : Finset V'}
    (hs : ((χ.pullback f).labelGraph c).IsClique (s : Set V')) :
    (χ.labelGraph c).IsClique (s.map f : Set V) := by
  rw [labelGraph_pullback] at hs
  rw [coe_map]
  exact hs.map.mono (map_comap_le f _)

end TopEdgeLabeling

open TopEdgeLabeling

section Step

variable [Finite V] [Fintype K] [DecidableEq K] (χ : TopEdgeLabeling V K)

/-- The step of the argument of Erdős and Szekeres. Suppose that for every colour `k`, every set of
at least `N k` vertices contains a clique of some colour `c` with `n c` vertices, or with
`n k - 1` vertices if `c = k`. Then every set of at least `∑ k, (N k - 1) + 2` vertices contains
a clique of some colour `c` with `n c` vertices. -/
lemma exists_isClique_subset_of_sum_le {N : K → ℕ}
    (hN : ∀ k (W : Finset V), N k ≤ #W → ∃ c, ∃ s ⊆ W,
      (χ.labelGraph c).IsClique (s : Set V) ∧ update n k (n k - 1) c ≤ #s)
    {W : Finset V} (hW : ∑ k, (N k - 1) + 2 ≤ #W) :
    ∃ c, ∃ s ⊆ W, (χ.labelGraph c).IsClique (s : Set V) ∧ n c ≤ #s := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨x, hx⟩ : W.Nonempty := card_pos.1 (by grind)
  obtain ⟨k, -, hk⟩ := exists_lt_of_sum_lt (s := univ) (f := fun k ↦ N k - 1)
    (g := fun k ↦ #(colNeighbors χ k x ∩ W))
    (by rw [sum_card_colNeighbors_inter, card_erase_of_mem hx]; grind)
  obtain ⟨c, s, hsW, hs, hcs⟩ := hN k (colNeighbors χ k x ∩ W) (by grind)
  have hsx (y : V) (hy : y ∈ s) : y ∈ colNeighbors χ k x := (mem_inter.1 (hsW hy)).1
  rcases eq_or_ne c k with rfl | hck
  · refine ⟨c, insert x s, insert_subset hx (hsW.trans inter_subset_right), ?_, ?_⟩
    · rw [coe_insert, isClique_insert]
      refine ⟨hs, ?_⟩
      intro y hy _
      exact mem_colNeighbors_iff_adj.1 (hsx y hy)
    · rw [card_insert_of_notMem fun h ↦ notMem_colNeighbors_self (hsx x h)]
      grind [update_self]
  · exact ⟨c, s, hsW.trans inter_subset_right, hs, by simpa [hck] using hcs⟩

end Step

/-- Ramsey's theorem for sets of vertices of `Fin M`, with a bound `N` that does not depend on
`M`. -/
lemma exists_forall_exists_isClique_subset [Finite K] (n : K → ℕ) :
    ∃ N, ∀ (M : ℕ) (χ : TopEdgeLabeling (Fin M) K) (W : Finset (Fin M)), N ≤ #W →
      ∃ c, ∃ s ⊆ W, (χ.labelGraph c).IsClique (s : Set (Fin M)) ∧ n c ≤ #s := by
  classical
  have := Fintype.ofFinite K
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    by_cases h : ∃ k, n k = 0
    · obtain ⟨k, hk⟩ := h
      exact ⟨0, fun M χ W _ ↦ ⟨k, ∅, empty_subset W, by simp, by simp [hk]⟩⟩
    · choose N hN using fun k ↦ ih (update n k (n k - 1))
        (update_lt_self_iff.2 (by grind))
      exact ⟨∑ k, (N k - 1) + 2, fun M χ W hW ↦
        exists_isClique_subset_of_sum_le χ (fun k ↦ hN k M χ) hW⟩

lemma ramseyNumber_mem [Finite K] (n : K → ℕ) :
    ramseyNumber n ∈ {N | ∀ χ : TopEdgeLabeling (Fin N) K, ∃ (c : K) (s : Finset (Fin N)),
      (χ.labelGraph c).IsClique (s : Set (Fin N)) ∧ n c ≤ #s} := by
  obtain ⟨N, hN⟩ := exists_forall_exists_isClique_subset n
  refine Nat.sInf_mem ⟨N, ?_⟩
  intro χ
  obtain ⟨c, s, -, hs, hcs⟩ := hN N χ univ (by simp)
  exact ⟨c, s, hs, hcs⟩

/-- Ramsey's theorem for a set of vertices: if `K` is finite, every set of at least
`ramseyNumber n` vertices contains, for some colour `c`, a clique of colour `c` with `n c`
vertices. -/
lemma exists_isClique_subset_of_ramseyNumber_le [Finite K] (χ : TopEdgeLabeling V K)
    {W : Finset V} (h : ramseyNumber n ≤ #W) :
    ∃ c, ∃ s ⊆ W, (χ.labelGraph c).IsClique (s : Set V) ∧ n c ≤ #s := by
  let f := (Fin.castLEEmb (by simpa using h)).trans
    (W.equivFin.symm.toEmbedding.trans (Embedding.subtype (· ∈ W)))
  obtain ⟨c, s, hs, hcs⟩ := ramseyNumber_mem n (χ.pullback f)
  refine ⟨c, s.map f, ?_, isClique_map_of_pullback hs, by simpa using hcs⟩
  intro x hx
  obtain ⟨y, -, rfl⟩ := mem_map.1 hx
  simp [f]

/-- **Ramsey's theorem**: if `K` is finite, every labelling of the edges of the complete graph on
at least `ramseyNumber n` vertices has, for some colour `c`, a clique of colour `c` with `n c`
vertices. -/
theorem exists_isClique_le_card_of_ramseyNumber_le [Fintype V] [Finite K]
    (χ : TopEdgeLabeling V K) (h : ramseyNumber n ≤ card V) :
    ∃ (c : K) (s : Finset V), (χ.labelGraph c).IsClique (s : Set V) ∧ n c ≤ #s := by
  obtain ⟨c, s, -, hs, hcs⟩ := exists_isClique_subset_of_ramseyNumber_le χ (W := univ) (by simpa)
  exact ⟨c, s, hs, hcs⟩

/-- If every labelling of the edges of the complete graph on `V` has, for some colour `c`, a
clique of colour `c` with `n c` vertices, then `ramseyNumber n ≤ |V|`. -/
lemma ramseyNumber_le_card [Fintype V]
    (h : ∀ χ : TopEdgeLabeling V K, ∃ (c : K) (s : Finset V),
      (χ.labelGraph c).IsClique (s : Set V) ∧ n c ≤ #s) :
    ramseyNumber n ≤ card V := by
  apply Nat.sInf_le
  intro χ
  obtain ⟨c, s, hs, hcs⟩ := h (χ.pullback (Fintype.equivFin V).toEmbedding)
  exact ⟨c, s.map _, isClique_map_of_pullback hs, by simpa using hcs⟩

lemma ramseyNumber_le_one (h : ∃ c, n c ≤ 1) : ramseyNumber n ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  simpa using ramseyNumber_le_card (V := Fin 1) fun _ ↦ ⟨c, {0}, by simp, by simpa⟩

lemma one_le_ramseyNumber [Finite K] (h : ∀ c, 1 ≤ n c) : 1 ≤ ramseyNumber n := by
  by_contra! h0
  obtain ⟨c, s, -, hcs⟩ := (Nat.lt_one_iff.1 h0 ▸ ramseyNumber_mem n)
    isEmptyElim
  grind [card_le_univ s, Fintype.card_fin]

/-- The recursion of Erdős and Szekeres: if `n k ≥ 2` for every colour `k`, then `ramseyNumber n`
is at most the sum over `k` of the Ramsey numbers of `n` with `n k` decreased by one, plus `2`,
minus the number of colours. -/
lemma ramseyNumber_le_sum_add_two_sub_card [Fintype K] [DecidableEq K] (h : ∀ k, 2 ≤ n k) :
    ramseyNumber n ≤ ∑ k, ramseyNumber (update n k (n k - 1)) + 2 - card K := by
  have hsum : ∑ k, ramseyNumber (update n k (n k - 1)) =
      ∑ k, (ramseyNumber (update n k (n k - 1)) - 1) + card K := by
    rw [Fintype.card_eq_sum_ones, ← sum_add_distrib]
    congr with k
    grind [one_le_ramseyNumber (n := update n k (n k - 1)) fun c ↦ by grind [update_apply]]
  refine (ramseyNumber_le_card
    (V := Fin (∑ k, (ramseyNumber (update n k (n k - 1)) - 1) + 2)) ?_).trans ?_
  · intro χ
    simpa using exists_isClique_subset_of_sum_le χ
      (fun k _ hW ↦ exists_isClique_subset_of_ramseyNumber_le χ hW) (W := univ) (by simp)
  · simp only [Fintype.card_fin]
    grind

end SimpleGraph
