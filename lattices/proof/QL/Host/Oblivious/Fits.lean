/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Load
public import QL.Host.Oblivious.Decode
public import Crypto.Circuit.Measured
public import Crypto.Circuit.Register
public import Crypto.Circuit.Bitwise
public import Crypto.Lang.Program.Host
import Crypto.Lang.Program.GrowthSound
public import Crypto.Lang.Program.Growth

/-! # `Stmt.Fits` for the procedures on vectors and on the heap; the tactic that applies its rules -/

public section

theorem Crypto.Lang.Stmt.Fits.below {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W Q t o k} {S T : Stmt Θ R W Q} (h : S.Below k T)
    (h' : T.Fits t o) : S.Fits t (k * o) :=
  ((h.measured h'.toMeasured).mono le_rfl le_rfl le_rfl (Nat.le_mul_of_pos_left _ h.pos)
    (Nat.le_mul_of_pos_left _ h.pos)).fits

/-! ## Statements whose sizes are bounded by one number -/

namespace QL.Machine

open Crypto Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {x u t n : ℕ}

/-- The unit of work `u` and the bound `t` on the numbers handled are enough for sizes up to `x`. -/
structure Suffice (x u t : ℕ) : Prop where
  pos : 1 ≤ x
  unit : 2 ^ 42 * x ^ 13 ≤ u
  top : 2 ^ 65 * x ^ 4 ≤ t

/-- The test on the polynomials. -/
@[expose] noncomputable def mild (g : Growth) : Bool :=
  g.work.under (2 ^ 40) 10 && g.extent.under (2 ^ 65) 5 && g.space.under (2 ^ 40) 10 && g.given.isEmpty

theorem _root_.Crypto.Lang.Stmt.Fits.of_growth {R W Q} {S : Stmt Θ R W Q} (hx : Suffice x u t) (L : Majorants)
    (hR : R.Below L.R x) (hW : W.Below L.W x) (h : mild (S.growth L)) : S.Fits t u :=
  have unit : 2 ^ 40 * x ^ 9 ≤ u :=
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hx.pos (by decide))).trans hx.unit
  ((Stmt.Measured.of_growth hx.pos L hR hW h).mono hx.unit unit hx.top unit unit).fits

theorem Suffice.facts (h : Suffice x u t) : 1 ≤ x ∧ 2 ^ 42 * x ≤ u ∧ 2 ^ 65 * x ≤ t :=
  ⟨h.pos, (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) x)).trans h.unit,
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) x)).trans h.top⟩

theorem Suffice.mono {u' : ℕ} (h : Suffice x u t) (hu : u ≤ u') : Suffice x u' t := ⟨h.pos, h.unit.trans hu, h.top⟩

section
variable {M k : ℕ} (hx : Suffice x u t)
include hx

theorem fits_copy (hn : n ≤ x) : (copy (Θ := Θ) (n := n)).Fits t u :=
  .of_growth hx ⟨[.X, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_xorInto (hn : n ≤ x) : (xorInto (Θ := Θ) (n := n)).Fits t u :=
  .of_growth hx ⟨[.X, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_packBits {h} (hn : n ≤ x) (hk : k ≤ x) : (packBits (Θ := Θ) (n := n) (k := k) h).Fits t u :=
  .of_growth hx ⟨[.X, .X, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_unpackBits {h} (hn : n ≤ x) (hk : k ≤ x) : (unpackBits (Θ := Θ) (n := n) (k := k) h).Fits t u :=
  .of_growth hx ⟨[.X, .X, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_measureBits (hn : n ≤ x) : (measureBits (Θ := Θ) (n := n)).Fits t u :=
  .of_growth hx ⟨[.X], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_xorVec (hn : n ≤ x) : (Circ.xorVec (Θ := Θ) (n := n)).toStmt.Fits t u :=
  .of_growth hx ⟨[.X], []⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_init (hM : M ≤ x) : (init (Θ := Θ) M).Fits t u :=
  .of_growth hx ⟨[.X], [0, 0, 0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_get (hM : M ≤ x) : (Machine.get (Θ := Θ) (M := M)).Fits t u :=
  .of_growth hx ⟨[.X, 0, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_advance (hM : M ≤ x) : (advance (Θ := Θ) M).Fits t u :=
  .of_growth hx ⟨[.X, 0], [0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

theorem fits_load (c : BinaryTree) (hM : M ≤ x) : (Machine.load (Θ := Θ) M c).Fits t (2 * textSize c * u) := by
  refine (Stmt.Fits.below (below_load c) ?_).mono (Nat.mul_le_mul_right _ (by omega))
  exact .of_growth hx ⟨[.X, 0], [0, 0, 0, 0]⟩ (by simp [*]) (by simp) (by kernel_rfl)

end

/-- A side condition of a rule. -/
macro "side" : tactic => `(tactic| (
  try dsimp only [static, Stmt.calls, Stmt.peak, Stmt.stack, Stmt.ancillas, Nat.reduceAdd, Nat.reduceMul]
  try simp only [static, Nat.cast_le, QSig.callSteps, Pi.one_apply, List.length_cons, List.length_nil,
    List.ofFn_succ, List.ofFn_zero, Circ.toStmt, Gate.numQubits, ← Nat.mul_max_mul_left]
  try simp only [Asm.addendOps_def, words, wordBits, Asm.maxWord, Nat.add_sub_cancel]
  omega))

open Stmt in
/-- The statement is taken apart by the rules, which allow `v` for each piece of glue; parts with a bound among the
hypotheses and procedures of the library stay whole. It remains to bound the sum. -/
macro "fits " hx:term ", " v:term : tactic => `(tactic| (
  apply Fits.mono (ht := le_rfl)
  on_goal 1 => repeat' first
    | (guard_target =~ _ ∧ _; side)
    | with_reducible first
      | apply_assumption -exfalso -symm
      | (first
          | apply fits_copy $hx | apply fits_xorInto $hx | apply fits_packBits $hx | apply fits_unpackBits $hx
          | apply fits_measureBits $hx | apply fits_xorVec $hx | apply fits_init $hx | apply fits_get $hx
          | apply fits_advance $hx) <;> omega
    | apply Takes.conj | apply Takes.cseq | apply Takes.cinvoke (v := $v) | apply Takes.ceach (v := $v)
    | apply Takes.anc (v := $v)
    | exact Takes.skip | apply Takes.seq | apply Takes.invoke (v := $v) | apply Takes.letW (v := $v)
    | apply Takes.letR (v := $v) | apply Takes.each (v := $v) | apply Takes.eachUntil (v := $v)
    | apply Takes.ite (v := $v) | apply Takes.fresh (v := $v)
    | apply Takes.leaf (v := $v)))

end QL.Machine
