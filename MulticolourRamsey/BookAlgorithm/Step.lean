/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import MulticolourRamsey.BookAlgorithm.State
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity.Finset
import MulticolourRamsey.KeyLemma

/-!
# Steps of the multicolour book algorithm

A step of the algorithm applies the key lemma to the sets `X` and `Y i` of a state, with

`α i = (p_i(X, Y i) - p + δ) / t`.

The key lemma gives a vertex `x ∈ X`, a colour `ℓ`, sets `X'` and `Y' i`, and `λ ≥ -1`. If
`λ ≤ λ₀`, the step is a colour step: for a colour `j` such that `N_j(x) ∩ X'` has at least
`(|X'| - 1) / r` elements, it replaces `X` by `N_j(x) ∩ X'` and `Y j` by `Y' j`, and adds `x` to
`T j`. If `λ > λ₀`, it is a density-boost step: it replaces `X` by `X'` and `Y ℓ` by `Y' ℓ`.

## Main statements

* `BookState.exists_steps_eq_succ`: a state in which `X` is nonempty and every `T i` has fewer
  than `t` elements has a successor.
-/

public section

open Finset Real

namespace MulticolourRamsey

open SimpleGraph BookAlgorithm

namespace BookAlgorithm

/-- In a colour step, `ε * |X| - 1 ≤ (|X'| - 1) / r` if `λ ≤ λ₀` and
`|X'| ≥ β * exp (-C * √(λ + 1)) * |X|`. -/
lemma epsilon_mul_sub_one_le {r : ℕ} (hr : 0 < r) {l lam0 x x' : ℝ} (hl : l ≤ lam0)
    (hx : 0 ≤ x) (h : beta r * exp (-C r * √(l + 1)) * x ≤ x') :
    epsilon r lam0 * x - 1 ≤ (x' - 1) / r := by
  have hexp : exp (-C r * √(lam0 + 1)) ≤ exp (-C r * √(l + 1)) :=
    exp_le_exp.2 (mul_le_mul_of_nonpos_left (sqrt_le_sqrt (by linarith))
      (neg_nonpos.2 (C_nonneg _)))
  have hr' : (1 : ℝ) ≤ r := mod_cast hr
  rw [le_div_iff₀ (by positivity), epsilon, sub_mul,
    (by field_simp : beta r / r * exp (-C r * √(lam0 + 1)) * x * r =
      beta r * x * exp (-C r * √(lam0 + 1)))]
  linarith [mul_le_mul_of_nonneg_left hexp (mul_nonneg (beta_pos r).le hx)]

/-- In a density-boost step with value `λ`, the lower bound `A - T` for `|X|` becomes
`ε * exp (-C * √(λ + 1)) * A - T`. -/
lemma epsilon_mul_exp_mul_sub_le {r : ℕ} (hr : 0 < r) {lam0 l A T x x' : ℝ} (hT : 0 ≤ T)
    (hx : 0 ≤ x) (hA : A - T ≤ x) (h : beta r * exp (-C r * √(l + 1)) * x ≤ x') :
    epsilon r lam0 * exp (-C r * √(l + 1)) * A - T ≤ x' := by
  have hε := (epsilon_pos hr lam0).le
  have he := exp_pos (-C r * √(l + 1))
  have he1 : exp (-C r * √(l + 1)) ≤ 1 :=
    exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (C_nonneg _))
      (sqrt_nonneg _))
  linarith [mul_le_mul_of_nonneg_left hA (mul_nonneg hε he.le),
    mul_nonneg (sub_nonneg.2 ((mul_le_mul (epsilon_le_one hr lam0) he1 he.le
      zero_le_one).trans_eq (mul_one 1))) hT,
    mul_le_mul_of_nonneg_right (epsilon_le_beta hr lam0) (mul_nonneg he.le hx)]

end BookAlgorithm

variable {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
  {χ : TopEdgeLabeling V K} {X₀ : Finset V} {Y₀ : K → Finset V} {p δ lam0 : ℝ} {t : ℕ}

/-- The elements of `X` other than `x` are neighbours of `x` in some colour. -/
lemma card_sub_one_le_sum_card_colNeighbors_inter (χ : TopEdgeLabeling V K) (x : V)
    (X : Finset V) : #X - 1 ≤ ∑ j, #(colNeighbors χ j x ∩ X) := by
  refine (pred_card_le_card_erase (a := x)).trans ((card_le_card ?_).trans card_biUnion_le)
  rw [← biUnion_inter, biUnion_colNeighbors]
  exact subset_inter (erase_subset_erase x (subset_univ X)) (erase_subset x X)

/-- For every vertex `x` there is a colour `j` such that at least `(|X| - 1) / r` elements of `X`
are neighbours of `x` of colour `j`. -/
lemma exists_sub_one_div_le_card_colNeighbors_inter [Nonempty K] (χ : TopEdgeLabeling V K)
    (x : V) (X : Finset V) :
    ∃ j, ((#X : ℝ) - 1) / Fintype.card K ≤ #(colNeighbors χ j x ∩ X) := by
  have hsum : ∑ _j : K, ((#X : ℝ) - 1) / Fintype.card K ≤
      ∑ j, (#(colNeighbors χ j x ∩ X) : ℝ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity), ← Nat.cast_sum,
      sub_le_iff_le_add, ← Nat.cast_add_one, Nat.cast_le, ← tsub_le_iff_right]
    exact card_sub_one_le_sum_card_colNeighbors_inter χ x X
  obtain ⟨j, -, hj⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨j, hj⟩

namespace BookState

variable (s : BookState χ X₀ Y₀ p δ lam0 t)

/-- A colour step: the vertex `x ∈ X` is added to `T j`, the set `Y j` is replaced by a subset
`Y'` of `N_j(x) ∩ Y j` and `X` by `N_j(x) ∩ X'`. -/
lemma exists_steps_eq_succ_of_colourStep (hK : 0 < Fintype.card K) (ht : 2 ≤ t) (hδ : 0 ≤ δ)
    (hδp : 3 * δ / 4 ≤ p) (hlam : 0 ≤ lam0) {x : V} (hx : x ∈ s.X) {j : K} (hj : #(s.T j) < t)
    {X' Y' : Finset V} (hX' : X' ⊆ s.X) (hY' : Y' ⊆ colNeighbors χ j x ∩ s.Y j)
    (hcardY : (#Y' : ℝ) = χ.minColDensity j s.X (s.Y j) * #(s.Y j))
    (hdens : χ.minColDensity j s.X (s.Y j) - (χ.minColDensity j s.X (s.Y j) - p + δ) / t ≤
      χ.minColDensity j X' Y')
    (hcardX : epsilon (Fintype.card K) lam0 * #s.X - 1 ≤ #(colNeighbors χ j x ∩ X')) :
    ∃ s' : BookState χ X₀ Y₀ p δ lam0 t, s'.steps = s.steps + 1 := by
  have hxT : x ∉ s.T j := fun h ↦ disjoint_left.1 (s.disjoint_X j) h hx
  have hcard : ∑ i, #(Function.update s.T j (insert x (s.T j)) i) = ∑ i, #(s.T i) + 1 :=
    sum_apply_update card s.T j (card_insert_of_notMem hxT)
  refine ⟨{
    X := colNeighbors χ j x ∩ X'
    Y := Function.update s.Y j Y'
    T := Function.update s.T j (insert x (s.T j))
    boosts := s.boosts
    monochromaticOf := ?_
    monochromaticBetween_Y := ?_
    monochromaticBetween_X := ?_
    disjoint_Y := ?_
    disjoint_X := ?_
    card_T_le := ?_
    lt_of_mem_boosts := s.lt_of_mem_boosts
    le_minColDensity := ?_
    le_card_Y := ?_
    le_card_X := ?_ }, ?_⟩
  · intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, coe_insert, TopEdgeLabeling.monochromaticOf_insert (by simpa)]
      refine ⟨s.monochromaticOf i, ?_⟩
      intro y hy
      rw [EdgeLabeling.get_comm]
      exact s.monochromaticBetween_X i hy (mem_coe.2 hx) _
    · rw [Function.update_of_ne hij]
      exact s.monochromaticOf i
  · intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Function.update_self]
      intro a ha b hb hab
      obtain ⟨hbx, hbY⟩ := mem_inter.1 (hY' hb)
      rcases mem_insert.1 (mem_coe.1 ha) with rfl | ha
      · exact (mem_colNeighbors.1 hbx).2
      · exact s.monochromaticBetween_Y i ha (mem_coe.2 hbY) hab
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      exact s.monochromaticBetween_Y i
  · intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self]
      intro a ha b hb hab
      obtain ⟨hbx, hbX⟩ := mem_inter.1 hb
      rcases mem_insert.1 (mem_coe.1 ha) with rfl | ha
      · exact (mem_colNeighbors.1 hbx).2
      · exact s.monochromaticBetween_X i ha (mem_coe.2 (hX' hbX)) hab
    · rw [Function.update_of_ne hij]
      exact (s.monochromaticBetween_X i).subset_right
        (coe_subset.2 (inter_subset_right.trans hX'))
  · intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Function.update_self, disjoint_insert_left]
      exact ⟨fun h ↦ notMem_colNeighbors_self (mem_of_mem_inter_left (hY' h)),
        (s.disjoint_Y i).mono_right (hY'.trans inter_subset_right)⟩
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      exact s.disjoint_Y i
  · intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, disjoint_insert_left]
      exact ⟨fun h ↦ notMem_colNeighbors_self (mem_of_mem_inter_left h),
        (s.disjoint_X i).mono_right (inter_subset_right.trans hX')⟩
    · rw [Function.update_of_ne hij]
      exact (s.disjoint_X i).mono_right (inter_subset_right.trans hX')
  · intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, card_insert_of_notMem hxT]
      exact hj
    · rw [Function.update_of_ne hij]
      exact s.card_T_le i
  · intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Function.update_self, card_insert_of_notMem hxT, pow_succ]
      have hu : (0 : ℝ) ≤ 1 - 1 / t := by
        rw [sub_nonneg, div_le_one (by positivity)]
        exact_mod_cast (by grind : 1 ≤ t)
      linarith [mul_le_mul_of_nonneg_right (s.le_minColDensity i) hu,
        div_eq_mul_one_div (χ.minColDensity i s.X (s.Y i) - p + δ) (t : ℝ),
        TopEdgeLabeling.minColDensity_anti (χ := χ) (i := i) (Y := Y')
          (inter_subset_right (s₁ := colNeighbors χ i x) (s₂ := X'))]
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      linarith [s.le_minColDensity i, TopEdgeLabeling.minColDensity_anti (χ := χ) (i := i)
        (Y := s.Y i) ((inter_subset_right (s₁ := colNeighbors χ j x)).trans hX')]
  · intro i
    rcases eq_or_ne i j with rfl | hij
    · rw [Function.update_self, Function.update_self, card_insert_of_notMem hxT, hcardY,
        add_right_comm, pow_succ]
      linarith [mul_le_mul_of_nonneg_left (s.le_card_Y i) (sub_nonneg.2 hδp),
        mul_le_mul_of_nonneg_right (s.sub_le_minColDensity ht hδ hlam i)
          (Nat.cast_nonneg #(s.Y i))]
    · rw [Function.update_of_ne hij, Function.update_of_ne hij]
      exact s.le_card_Y i
  · rw [hcard, add_right_comm, pow_succ, Nat.cast_add_one]
    linarith [mul_le_mul_of_nonneg_left s.le_card_X (epsilon_pos hK lam0).le,
      mul_nonneg (sub_nonneg.2 (epsilon_le_one hK lam0))
        (Nat.cast_nonneg (α := ℝ) (∑ i, #(s.T i)))]
  · simp only [steps, hcard]
    ring

/-- A density-boost step of colour `ℓ` with value `l > λ₀`: the set `Y ℓ` is replaced by a subset
`Y'` and `X` by a subset `X'`. -/
lemma exists_steps_eq_succ_of_boostStep (hK : 0 < Fintype.card K) (ht : 2 ≤ t) (hδ : 0 ≤ δ)
    (hδp : 3 * δ / 4 ≤ p) (hlam : 0 ≤ lam0) {ℓ : K} {l : ℝ} (hl : lam0 < l) {X' Y' : Finset V}
    (hX' : X' ⊆ s.X) (hY' : Y' ⊆ s.Y ℓ)
    (hcardY : (#Y' : ℝ) = χ.minColDensity ℓ s.X (s.Y ℓ) * #(s.Y ℓ))
    (hdens : χ.minColDensity ℓ s.X (s.Y ℓ) + l * ((χ.minColDensity ℓ s.X (s.Y ℓ) - p + δ) / t) ≤
      χ.minColDensity ℓ X' Y')
    (hcardX : beta (Fintype.card K) * exp (-C (Fintype.card K) * √(l + 1)) * #s.X ≤
      #X') :
    ∃ s' : BookState χ X₀ Y₀ p δ lam0 t, s'.steps = s.steps + 1 := by
  have hlen : ∑ i, (Function.update s.boosts ℓ (l :: s.boosts ℓ) i).length =
      ∑ i, (s.boosts i).length + 1 :=
    sum_apply_update List.length s.boosts ℓ List.length_cons
  have hsqrt : ∑ i, ((Function.update s.boosts ℓ (l :: s.boosts ℓ) i).map fun l ↦ √(l + 1)).sum =
      ∑ i, ((s.boosts i).map fun l ↦ √(l + 1)).sum + √(l + 1) :=
    sum_apply_update (fun L : List ℝ ↦ (L.map fun l ↦ √(l + 1)).sum) s.boosts ℓ
      (by rw [List.map_cons, List.sum_cons, add_comm])
  refine ⟨{
    X := X'
    Y := Function.update s.Y ℓ Y'
    T := s.T
    boosts := Function.update s.boosts ℓ (l :: s.boosts ℓ)
    monochromaticOf := s.monochromaticOf
    monochromaticBetween_Y := ?_
    monochromaticBetween_X := fun i ↦ (s.monochromaticBetween_X i).subset_right (coe_subset.2 hX')
    disjoint_Y := ?_
    disjoint_X := fun i ↦ (s.disjoint_X i).mono_right hX'
    card_T_le := s.card_T_le
    lt_of_mem_boosts := ?_
    le_minColDensity := ?_
    le_card_Y := ?_
    le_card_X := ?_ }, ?_⟩
  · intro i
    rcases eq_or_ne i ℓ with rfl | hi
    · rw [Function.update_self]
      exact (s.monochromaticBetween_Y i).subset_right (coe_subset.2 hY')
    · rw [Function.update_of_ne hi]
      exact s.monochromaticBetween_Y i
  · intro i
    rcases eq_or_ne i ℓ with rfl | hi
    · rw [Function.update_self]
      exact (s.disjoint_Y i).mono_right hY'
    · rw [Function.update_of_ne hi]
      exact s.disjoint_Y i
  · intro i
    rcases eq_or_ne i ℓ with rfl | hi
    · rw [Function.update_self]
      intro l' hl'
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact hl
      · exact s.lt_of_mem_boosts i l' hl'
    · rw [Function.update_of_ne hi]
      exact s.lt_of_mem_boosts i
  · intro i
    rcases eq_or_ne i ℓ with rfl | hi
    · rw [Function.update_self, Function.update_self, List.map_cons, List.prod_cons]
      linarith [mul_le_mul_of_nonneg_right (s.le_minColDensity i)
          (add_nonneg zero_le_one (div_nonneg (hlam.trans hl.le) (Nat.cast_nonneg t))),
        mul_div_left_comm l (χ.minColDensity i s.X (s.Y i) - p + δ) (t : ℝ)]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      linarith [s.le_minColDensity i,
        TopEdgeLabeling.minColDensity_anti (χ := χ) (i := i) (Y := s.Y i) hX']
  · intro i
    rcases eq_or_ne i ℓ with rfl | hi
    · rw [Function.update_self, Function.update_self, hcardY, List.length_cons, ← add_assoc,
        pow_succ]
      linarith [mul_le_mul_of_nonneg_left (s.le_card_Y i) (sub_nonneg.2 hδp),
        mul_le_mul_of_nonneg_right (s.sub_le_minColDensity ht hδ hlam i)
          (Nat.cast_nonneg #(s.Y i))]
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
      exact s.le_card_Y i
  · rw [hlen, hsqrt, ← add_assoc, pow_succ, mul_add, exp_add]
    linarith [epsilon_mul_exp_mul_sub_le hK (lam0 := lam0) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) s.le_card_X hcardX]
  · simp only [steps, hlen]
    ring

/-- A state in which `X` is nonempty and every `T i` has fewer than `t` elements has a
successor. -/
lemma exists_steps_eq_succ [Nonempty K] (ht : 2 ≤ t) (hδ : 0 < δ) (hδp : 3 * δ / 4 ≤ p)
    (hlam : 0 ≤ lam0) (hX : s.X.Nonempty) (hT : ∀ i, #(s.T i) < t) :
    ∃ s' : BookState χ X₀ Y₀ p δ lam0 t, s'.steps = s.steps + 1 := by
  have hK : 0 < Fintype.card K := Fintype.card_pos
  obtain ⟨x, hx, ℓ, X', Y', l, hX', -, hY', hcardX, hboost, hall⟩ :=
    exists_minColDensity_boost χ hX s.Y
      (α := fun i ↦ (χ.minColDensity i s.X (s.Y i) - p + δ) / t)
      fun i ↦ div_pos (s.minColDensity_sub_add_pos ht hδ hlam i) (by positivity)
  rcases le_or_gt l lam0 with hle | hgt
  · obtain ⟨j, hj⟩ := exists_sub_one_div_le_card_colNeighbors_inter χ x X'
    obtain ⟨hcardY, hdens⟩ := hall j
    exact s.exists_steps_eq_succ_of_colourStep hK ht hδ.le hδp hlam hx (hT j) hX' (hY' j)
      hcardY hdens ((epsilon_mul_sub_one_le hK hle (Nat.cast_nonneg _) hcardX).trans hj)
  · obtain ⟨hcardY, -⟩ := hall ℓ
    exact s.exists_steps_eq_succ_of_boostStep hK ht hδ.le hδp hlam hgt hX'
      ((hY' ℓ).trans inter_subset_right) hcardY hboost hcardX

end BookState

end MulticolourRamsey
