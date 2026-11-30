/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Four.Groups.Prepared
public import QL.P01.Stab.Scaled
import QL.P01.Four.Stage.PolyStage
import QL.P01.Four.Stage.Main

/-! # The circuit of Theorem 37.13, if `Prep` is multiplied by a number -/

public section

namespace QL.Four

open Matrix Sieve F2 Stab Staged

variable {c b d n κ : ℕ} {N : Type} [Zero N] [Enc N] {F : Staged (Fam c b d × N) (Fam c b d × N)}
  {start start' : Preparation (V n)} {i j : ℕ} {S : Strings n} {elt : (Fin (c + b) → ℕ) → V n}
  {z : ℂ}

/-- One factor `z` for each of `h` applications. -/
private abbrev Rel (z : ℂ) {m : ℕ} (h : ℕ) (P P' : Preparation (V m)) : Prop := Preparation.Scaled (z ^ h) P P'

private theorem node {m m' : ℕ} {C : Type} [Enc C] {P P' : Preparation (V m)} {h : ℕ} (w : ℕ)
    (W : Staged (Fin w → V m) (V m' × C)) (hP : Rel z h P P') : Rel z (w * h) (P.node w W) (P'.node w W) := by
  rw [Rel, pow_mul']
  exact hP.node w W

section
variable (base : Preparation.Scaled (z ^ 1) start start')
include base

omit [Zero N] [Enc N] in
private theorem rel_top : ∀ t, Rel z ((c + b + 1) ^ t) (top S elt κ start t) (top S elt κ start' t)
  | 0 => base
  | t + 1 => pow_succ' (c + b + 1) t ▸ node _ _ (rel_top t)

private theorem rel_double {i : ℕ} (hi : i + 2 ≤ κ) :
    Rel z (pairCount c b d (κ - 2 - i)) (double S elt F κ start i) (double S elt F κ start' i) := by
  rw [double, double.eq_1 S elt F κ start']
  split
  · rw [show κ - 2 - i = κ - 2 - (i + 2) + 2 by omega, pairCount, ← card_regs,
      ← Enumeration.card_eq]
    exact node _ _ (rel_double (i := i + 2) (by omega))
  · have upper : Rel z ((c + 1) * ((c + 1) * 1))
        (converted S elt (converted S elt start S.regular 0 c (κ - 1)) S.regular 0 c (κ - 2))
        (converted S elt (converted S elt start' S.regular 0 c (κ - 1)) S.regular 0 c (κ - 2)) :=
      node _ _ (node _ _ base)
    unfold bottom
    split
    · exact (show 2 * ((c + 1) * ((c + 1) * 1)) = pairCount c b d (κ - 2 - i) by simp [*, pairCount, sq]) ▸
        node 2 _ upper
    · exact (show 2 * ((c + 1) * ((b + 1) * ((c + 1) * ((c + 1) * 1)))) = pairCount c b d (κ - 2 - i) by
        rw [show κ - 2 - i = 1 by omega, pairCount]; ring) ▸ node 2 _ (node _ _ (node _ _ upper))
termination_by κ - i

private theorem rel_middle (hj : j + 4 ≤ κ) : Rel z ((b + 1) ^ 2 * (c + 1) * pairCount c b d (κ - 2 - j))
    (middle S elt F κ start j) (middle S elt F κ start' j) := by
  rw [show (b + 1) ^ 2 * (c + 1) * pairCount c b d (κ - 2 - j) =
    (b + 1) * ((b + 1) * ((c + 1) * pairCount c b d (κ - 2 - j))) by ring]
  exact node _ _ (node _ _ (node _ _ (rel_double base (by omega))))

private theorem rel_preparation (hκ : 7 ≤ κ) (hj : 2 ≤ j) :
    Rel z (singleCount c b d κ j) (preparation S elt F κ start j) (preparation S elt F κ start' j) := by
  unfold preparation singleCount
  split_ifs <;> try omega
  · exact rel_top base _
  · obtain rfl : j = 2 := by omega
    exact node _ _ (rel_middle base (by omega))
  · rw [max_eq_left ‹_›, one_mul]
    exact rel_middle base (by omega)

end

/-- The circuit of Theorem 37.13 is multiplied by one factor for each application of `Prep`. -/
theorem scaled_stabilizer (hκ : 7 ≤ κ) (G : ZMod 2 → Staged N N) {Λ : Type} [Enc Λ] (U : Action (V n) Λ)
    {prep prep' : Staged Unit Λ} (h : prep'.mat = z • prep.mat) : Trial.Scaled (z ^ prepCount₂ c b d κ)
      (stabilizer G S elt d κ U prep) (stabilizer G S elt d κ U prep') := by
  have scaled := S.scaled_find (ℓ := κ - 1) (μ := fun _ => c + b) (z := z)
    (fun j => window elt 0 (c + b) (j + 1)) fun l =>
    rel_preparation (S := S) (elt := elt) (F := fourierS G _ _) (d := d)
      (start := embedded U prep) (start' := embedded U prep')
      ((pow_one z).symm ▸ scaled_embedded U h) hκ
      (Nat.le_add_left 2 l)
  simpa only [prepCount₂, stabilizer, muBar_const hκ, muBelow_const] using scaled

end QL.Four
