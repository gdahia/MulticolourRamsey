/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

/-!
# The constants of the geometric lemma

The paper fixes the number `r` of colours and sets `β = 3 ^ (-4 * r)` and `C = 4 * r ^ (3 / 2)`.
The geometric lemma and the key lemma give a set of density at least
`β * exp (-C * √(λ + 1))`.

## Main definitions

* `MulticolourRamsey.beta`: the constant `β`.
* `MulticolourRamsey.C`: the constant `C`.
-/

@[expose] public section

namespace MulticolourRamsey

/-- The constant `β = 3 ^ (-4 * r)` of the paper. -/
noncomputable def beta (r : ℕ) : ℝ := ((3 : ℝ) ^ (4 * r))⁻¹

/-- The constant `C = 4 * r ^ (3 / 2)` of the paper. -/
noncomputable def C (r : ℕ) : ℝ := 4 * r * √r

lemma beta_pos (r : ℕ) : 0 < beta r := by
  unfold beta
  positivity

lemma beta_le_one (r : ℕ) : beta r ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma C_nonneg (r : ℕ) : 0 ≤ C r := by
  unfold C
  positivity

end MulticolourRamsey
