/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Poly

/-! # Finite circuits: the wires in use, the sizes of the gates `xor`, spare ancillas -/

public section

namespace QL

open QL.BinaryTree

variable {ι κ : Type}

/-- Wires with the same codes give gates with the same codes. -/
theorem Circ.map_enc_on [Enc ι] [Enc κ] {e : ι → κ} (he : ∀ w, enc (e w) = enc w) (C : Circ ι) :
    (C.on e).map enc = C.map enc := by
  have wires (l : List ι) : enc (l.map e) = enc l := by simp only [enc_eq_list, List.map_map, Function.comp_def, he]
  refine (List.map_map ..).trans (List.map_congr_left fun g _ => ?_)
  cases g with
  | h i => exact congrArg (ofUnary 0 ⫶ ·) (he i)
  | t i => exact congrArg (ofUnary 1 ⫶ ·) (he i)
  | xor c fuel ins outs => exact congrArg₂ (ofUnary 2 ⫶ c ⫶ ofUnary fuel ⫶ · ⫶ ·) (wires ins) (wires outs)
  | ccx cs i => exact congrArg₂ (ofUnary 4 ⫶ allCode ⫶ ofUnary 20 ⫶ · ⫶ ·) (wires cs) (wires [i])
  | ext f b ins outs => exact congrArg₂ (ofUnary 3 ⫶ enc f ⫶ enc b ⫶ · ⫶ ·) (wires ins) (wires outs)

/-! ## The program of a gate `xor` contains the parameters -/

/-- The program `c`, which is given `a` beside the bits that the gate reads. -/
@[expose] def BinaryTree.beside (a c : BinaryTree) : BinaryTree := .comp (.pair (.quote a) .id) c

theorem PolyT.beside {Γ : Ctx} {a : Γ.ι → BinaryTree} (ha : PolyT Γ a) (c : BinaryTree) :
    PolyT Γ fun i => (a i).beside c :=
  (PolyT.const _).cons (((PolyT.const _).cons (((PolyT.const _).cons ha).cons (.const _))).cons (.const _))

theorem Eval.answer_beside {a c : BinaryTree} {x y : List Bool} {t f : ℕ} (h : Eval c (a ⫶ enc x) (enc y) t)
    (le : t + 6 ≤ f) :
    answer (a.beside c) f x = y := by
  simp only [enc_bits] at h
  rw [BinaryTree.beside, (((Eval.quote.pair .id).comp h).mono (by omega)).answer_eq, unbits_bits]

/-! ## The budget for carrying out a gate `xor` by elementary gates -/

/-- A bound for the number of gates that carry out a gate `xor`. -/
@[expose] def gateBound (B : ℕ) : ℕ := 2 ^ 31 * (B + 1) ^ 3

/-- A bound for the number of ancillas. -/
@[expose] def ancBound (B : ℕ) : ℕ := 2 ^ 29 * (B + 1) ^ 3

instance {B : ℕ} : NeZero (ancBound B) := ⟨by simp [ancBound]⟩

theorem gateBound_pos (B : ℕ) : 0 < gateBound B := by simp [gateBound]

@[poly] theorem PBd.gateBound {Γ : Ctx} {B : Γ.ι → ℕ} (h : PBd Γ B) : PBd Γ fun i => gateBound (B i) := by
  poly [QL.gateBound]

derive_poly bd ancBound

/-- A bound for the number of elementary gates that replace a gate `xor` of size `s`. -/
@[expose] def xorCost (s : ℕ) : ℕ := 2 ^ 27 * (s + 2) ^ 3

theorem xorCost_mono {s s' : ℕ} (h : s ≤ s') : xorCost s ≤ xorCost s' := by unfold xorCost; gcongr

theorem add_two_le_xorCost (s : ℕ) : s + 2 ≤ xorCost s :=
  (Nat.le_self_pow three_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by decide))

theorem PBd.xorCost {Γ : Ctx} {s : Γ.ι → ℕ} (h : PBd Γ s) : PBd Γ fun i => xorCost (s i) := by poly [QL.xorCost]

/-- A bound for the numbers of elementary gates and of ancilla qubits that replace a gate. -/
@[expose] def Gate.cost : Gate ι → ℕ
  | .xor c fuel ins outs => xorCost (c.size + fuel + ins.length + outs.length)
  | _ => 1

@[simp] theorem Gate.cost_ccx (cs : List ι) (i : ι) : (ccx cs i).cost = 1 := rfl

/-- The steps that the gates take. -/
@[expose] def Circ.cost (C : Circ ι) : ℕ := (C.map Gate.cost).sum

@[simp] theorem Circ.cost_on (C : Circ ι) (e : ι → κ) : (C.on e).cost = C.cost := by
  refine congrArg List.sum (List.map_map.trans (List.map_congr_left fun g _ => ?_))
  cases g <;> simp [Gate.map, Gate.cost]

/-- The gate is not a program of the tree machine. -/
@[expose, simp] def Gate.Elem : Gate ι → Prop
  | .xor .. => False
  | _ => True

theorem Gate.Elem.map {g : Gate ι} (h : g.Elem) (e : ι → κ) : (g.map e).Elem := by cases g <;> exact h

/-- The program, its steps and the numbers of wires read and written are at most `B`. -/
@[expose] def Gate.Within (B : ℕ) : Gate ι → Prop
  | xor c fuel ins outs => c.size ≤ B ∧ (xor c fuel ins outs).Fits B
  | ccx cs i => (ccx cs i).Fits B
  | _ => True

theorem Gate.within_map {B : ℕ} {g : Gate ι} {e : ι → κ} : (g.map e).Within B ↔ g.Within B := by
  cases g <;> simp [map, Within, Fits]

theorem Gate.Within.mono {B B' : ℕ} {g : Gate ι} (h : g.Within B) (le : B ≤ B') : g.Within B' := by
  cases g with
  | xor => exact ⟨h.1.trans le, h.2.mono le⟩
  | ccx => exact le_trans h le
  | _ => trivial

theorem Gate.within_leafCount [Enc ι] (g : Gate ι) : g.Within (leafCount g) := by
  cases g with
  | xor c fuel ins outs =>
    have parts :
        leafCount (xor c fuel ins outs) =
          _ + (c.size + ((BinaryTree.ofUnary fuel).size + (leafCount ins + leafCount outs))) :=
          rfl
    have := length_lt_leafCount ins
    have := length_lt_leafCount outs
    have := BinaryTree.size_ofUnary fuel
    exact ⟨by omega, by omega, by omega, by omega⟩
  | ccx => exact le_add_left (le_add_left (le_add_right (by decide)))
  | _ => trivial

/-- The first `ancBound B` of the wires `a j` are distinct and are not among the wires `used`. -/
structure FreeAnc (B : ℕ) (a : ℕ → ι) (used : ι → Prop) : Prop where
  inj : ∀ i < ancBound B, ∀ j < ancBound B, a i = a j → i = j
  free : ∀ j < ancBound B, ¬used (a j)

end QL
