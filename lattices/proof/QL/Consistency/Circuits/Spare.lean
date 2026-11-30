/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
import QL.Quantum.Player.Branches.Comps
import QL.Quantum.Stages.Rules.Forms
import QL.Consistency.Circuits.Banks

/-! # A reset does not stand for a coin, also not after a Hadamard gate

A circuit keeps its input bit `x` and a coin. The machine computes `¬x` and resets it instead of uncomputing it; it
never tosses the coin, and the reset is to count as the measurement of the coin. -/

namespace QL.Consistency.Spare

open Crypto Crypto.Quantum Matrix QAct Staged Banks
open scoped ComplexOrder

variable (w : Bool → ℂ)

/-- A coin with the amplitudes `w` that is tossed and stays; beside it the input bit may stay. -/
private noncomputable def coin (x : Bool) : Trial Unit :=
  ⟨Bool, step (.of fun b _ => w b), fun _ => (), fun c p => bif p.1.isEmpty then x else c⟩

/-- The value `¬x` is computed, held and uncomputed around the coin. -/
private noncomputable def negated : InputTrial Unit :=
  ⟨Bool, fun x => [x], fun x => .knowing (!x) fun _ => coin w x, false, True⟩

private theorem amp_negated (x c : Bool) : ((negated w).R x).circuit.mat c () = w c := by
  simp only [negated, Trial.knowing, mat_map_seq, mat_seq_holds_seq, mat_seq_adj_map, mat_heldBy, mat_ctl]
  exact blockDiagonal'_apply_eq (fun _ => (coin w x).circuit.mat) (!x) c ()

variable {w}

/-- The NOT gate on the only qubit. -/
private def flip : QAct := gate .x fun _ => 0

private theorem after_flip (σ : QState 1) : QAct.apply ⟨1, σ⟩ flip = ⟨1, σ.submatrix (· ^^^ 1#1) (· ^^^ 1#1)⟩ := by
  have e : (fun _ : Fin 1 => 0) = (Fin.val : Fin 1 → ℕ) := funext fun i => by omega
  have inv : ∀ u v : BitVec 1, u = v ^^^ 1#1 ↔ v = u ^^^ 1#1 := by decide
  rw [flip, apply_eq]
  change (⟨1, sandwich (onWires Gate.x.mat (fun _ : Fin 1 => 0) 1) σ⟩ : QBank) = _
  rw [e, onWires_val]
  congr 1
  ext u v
  simp [mul_apply, Gate.mat, classicalU, inv]

private theorem reset_eq : Branches.reset [0] = {[read 0 false], [read 0 true, flip]} := by
  ext l
  constructor
  · rintro ⟨_ | ⟨⟨q, b⟩, _ | _⟩, h, rfl⟩
    · cases h
    · cases h; cases b <;> simp [flip, group]
    · cases h
  · rintro (rfl | rfl)
    · exact ⟨[(0, false)], rfl, rfl⟩
    · exact ⟨[(0, true)], rfl, rfl⟩

/-- `QAct.Twins` can be met by different branches: the two branches of a reset. -/
example : Twins 1 [read 0 false] (1 * single 0 0 1) [read 0 true, flip] (1 * single 0 1 1) := by
  have two : ∀ u : BitVec 1, u = 0#1 ∨ u = 1#1 := by decide
  have entries (a b u v : BitVec 1) : (single a b 1 : QState 1) u v = 0 ∨ (single a b 1 : QState 1) u v = 1 :=
    (ite_eq_or_eq ..).symm
  refine Twins.nil.apart (g := [_]) (g' := [_, _]) ⟨fun σ => ?_, ⟨[([(0, false)], true)], rfl⟩, entries _ _⟩
    ⟨fun σ => ?_, ⟨[([(0, true)], true)], rfl⟩, entries _ _⟩
  all_goals
    simp only [List.foldl_cons, List.foldl_nil, after_read, after_flip]
    congr 1
    ext u v
    rcases two u with rfl | rfl <;> rcases two v with rfl | rfl <;> simp [QState.conj, mul_apply, single_apply]

/-- What is discarded: the input bit and the coin. -/
private abbrev J := Bool × Bool

/-- The qubit holds `¬x`. -/
private def computed : Layout (BitVec 1 × J) fun _ : Bool => Σ _ : Bool, Unit :=
  fun t => if t.2.1 = !t.1 then some (.ofBool t.2.1, false, false) else none

/-- The coin counts as discarded. -/
private def tossed : Layout (BitVec 1 × J) fun _ : Bool => Σ _ : Bool, Bool :=
  fun t => if t.2.1 = !t.1 then some (.ofBool t.2.1, false, t.2.2) else none

/-- CONSISTENCY of `Branches.Separate`. No act, no coin: it does not count as tossed and discarded. -/
example : ¬(banks 1 J).applies {[]}
    (fun _ : Σ _ : Bool, Bool => (.of fun b _ => if b then 4 / 5 else 3 / 5 : Matrix Bool Unit ℂ))
    (fun a => computed ⟨a.1.1, a.1.2, a.2⟩) fun b => tossed ⟨b.1.1, b.1.2, b.2⟩ := fun h => by
  obtain ⟨⟨x, c⟩, part⟩ := h.2.1.2 [] rfl ⟨true, false⟩ () (0, false, false) rfl
    fun zero => by simpa [channel_nil] using congrFun₂ zero 0 0
  have entry := congrFun₂ part 0 0
  cases x <;> cases c <;>
    simp [channel_nil, vecMulVec_apply, Layout.part, tossed, finsum_eq_if, finsum_eq_sum_of_fintype] at entry <;>
    norm_num [map_ofNat] at entry

/-- The acts: a flip, then the branches `p`. -/
private def body (p : Branches) : Branches := (flip :: ·) '' p

/-- Wherever the states lie, `InputTrial.ErasedBy` refuses these acts: on the input «true» the reset finds a zero with
certainty, and no side of the coin has weight one. -/
example {J : Type} {lay : Layout (BitVec 1 × J) fun _ : Bool => Bool}
    (apart : ∀ t t' s, lay t = some s → lay t' = some s → t = t') :
    ¬(negated fun b => if b then 4 / 5 else 3 / 5).ErasedBy (body (.reset [0])) BitVec.ofBool lay := fun erased => by
  have sure : Branches.channel {[flip, read 0 false]} (single (.ofBool true) (.ofBool true) 1 : QState 1) 0 0 = 1 := by
    rw [Branches.channel, finsum_mem_singleton, List.foldl_cons, List.foldl_cons, List.foldl_nil, after_flip,
      after_read, traceTo_self]
    simp
  obtain ⟨c, weight⟩ := weight_eq_born erased apart (l := [flip, read 0 false]) (by simp [body, reset_eq])
    (x := true) (sure.trans_ne one_ne_zero)
  have one := sure.symm.trans (weight.trans (congrArg (fun z => z * star z) (amp_negated _ true c)))
  cases c <;> norm_num [map_ofNat] at one

/-! ## A fair coin -/

/-- The Hadamard gate on the only qubit. -/
private def turn : QAct := gate .h fun _ => 0

private theorem half : ((√2 : ℝ)⁻¹ : ℂ) * ((√2 : ℝ)⁻¹ : ℂ) = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat, one_div]

/-- The gate, then a reset. -/
private def spend : Branches := {[turn, read 0 false], [turn, read 0 true, flip]}

/-- The value is not uncomputed but turned and reset, which is to count as the measurement of a fair coin. The outcomes
have the right law; `InputTrial.ErasedBy` refuses the acts by the phase. -/
example {J : Type} {lay : Layout (BitVec 1 × J) fun _ : Bool => Bool} :
    ¬(negated fun _ => (√2 : ℝ)⁻¹).ErasedBy (body spend) BitVec.ofBool lay := fun ⟨_, _, _, _, branches⟩ => by
  obtain ⟨K, K', twins, leaves, leaves'⟩ := branches [flip, turn, read 0 false] (by simp [body, spend])
    [flip, turn, read 0 true, flip] (by simp [body, spend])
  have cross : K 0 0 * star (K' 0 0) = -(1 / 2) := by
    have e : (fun _ : Fin 1 => 0) = (Fin.val : Fin 1 → ℕ) := funext fun i => by omega
    have two : (Finset.univ : Finset (BitVec 1)) = {0#1, 1#1} := by decide
    have entry := congrFun₂ (cross_of_twins twins (by simp [InPlace, flip, turn]) (by simp [InPlace, flip, turn])
      (single 0 0 1)) 0 0
    simp only [gateProduct, flip, turn] at entry
    erw [e, onWires_val, onWires_val] at entry
    simpa [mul_apply, two, Gate.mat, classicalU, measP, half] using entry
  have occurs : K 0 0 * star (K' 0 0) ≠ 0 := cross.trans_ne (by norm_num)
  obtain ⟨_, part, -⟩ := leaves false fun zero => left_ne_zero_of_mul occurs (congrFun zero 0)
  obtain ⟨_, part', -⟩ := leaves' false fun zero => star_ne_zero.1 (right_ne_zero_of_mul occurs) (congrFun zero 0)
  have nonneg {P : Bool → Prop} : 0 ≤ ∑ᶠ (t) (_ : P t), ((negated fun _ => (√2 : ℝ)⁻¹).R false).circuit.mat t () :=
    finsum_nonneg fun t => finsum_nonneg fun _ => (amp_negated _ false t).ge.trans' (by positivity)
  have sign : 0 ≤ K 0 0 * star (K' 0 0) :=
    mul_nonneg (nonneg.trans_eq (congrFun part 0).symm) (star_nonneg_iff.2 (nonneg.trans_eq (congrFun part' 0).symm))
  rw [cross] at sign
  norm_num [Complex.le_def] at sign

end QL.Consistency.Spare
