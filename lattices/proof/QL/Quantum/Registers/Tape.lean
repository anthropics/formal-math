/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Registers.Lined
public import QLStatement.Base.Registers.Qubits
public import QL.Quantum.Ops.Act
public import QL.Data.Basic.Enc
import QL.Data.Basic.Compare
import QL.Poly.Tactic.Enc.Derive

/-! # Registers (P01 Convention A.9, Registers)

The wires of a circuit are arranged in tapes; `lay T` is the basis state in which the tape `t` holds the tree `T t`,
the tree `nil` being the state `|0⟩`. -/

public section

namespace QL

open QL.BinaryTree

/-- The content of a register that holds the tree `v`. -/
@[expose] def store (n : ℕ) (v : BinaryTree) : Bits n := fun i => if v.prefixCode.getD i false then 1 else 0

/-- The tree that a register holds. -/
@[expose] def load {n : ℕ} (w : Bits n) : BinaryTree := parse (List.ofFn fun i => decide (w i = 1))

theorem load_store {n : ℕ} {v : BinaryTree} (h : 2 * v.size ≤ n + 1) : load (store n v) = v := by
  refine .trans (congrArg parse (List.ext_getElem (by simp [pad]) fun i _ _ => ?_)) (parse_pad h)
  simp [pad, store]

/-- The wire at the position `pos` of the tape `tape`. -/
structure Wire : Type where
  tape : ℕ
  pos : ℕ
deriving @[expose] DecidableEq

@[fields] instance : Enc Wire := ⟨fun w => enc (UnaryNumber.mk w.tape, UnaryNumber.mk w.pos)⟩

/-- The same position on another tape. -/
@[expose] def Wire.tapes (ρ : ℕ → ℕ) (w : Wire) : Wire := ⟨ρ w.tape, w.pos⟩

theorem Wire.tapes_injective {ρ : ℕ → ℕ} (h : ρ.Injective) : (Wire.tapes ρ).Injective := by
  rintro ⟨_, _⟩ ⟨_, _⟩ e; simpa [tapes, h.eq_iff] using e

/-- The tapes `0`, `1` become `s`, `t`, and the others move up by two. -/
abbrev retape (s t x : ℕ) : ℕ := if x = 0 then s else if x = 1 then t else x + 2

theorem retape_injective {s t : ℕ} (h : s ≠ t ∧ s < 4 ∧ t < 4) : (retape s t).Injective := fun x y => by grind

/-- The basis state in which the tape `t` holds `T t`. -/
@[expose] def lay (T : ℕ → BinaryTree) : Wire → Bool := fun w => (T w.tape).prefixCode.getD w.pos false

/-- The contents of the first tapes; the others are blank. -/
@[expose] def tapes (l : List BinaryTree) : ℕ → BinaryTree := (l.getD · nil)

theorem getD_prefixCode_nil (k : ℕ) : nil.prefixCode.getD k false = false := by cases k <;> rfl

theorem extend_lay {ρ : ℕ → ℕ} (h : ρ.Injective) (T T' : ℕ → BinaryTree) :
    Function.extend (Wire.tapes ρ) (lay T) (lay T') = lay (Function.extend ρ T T') := by
  funext ⟨t, k⟩
  by_cases ht : ∃ s, ρ s = t
  · obtain ⟨s, rfl⟩ := ht
    exact ((Wire.tapes_injective h).extend_apply _ _ ⟨s, k⟩).trans (by simp [lay, h.extend_apply])
  · rw [Function.extend_apply' _ _ _ fun ⟨w, e⟩ => ht ⟨_, congrArg Wire.tape e⟩, lay, lay,
      Function.extend_apply' _ _ _ ht]

theorem lay_injective : lay.Injective := by
  intro T T' e
  funext t
  exact (parse_pad (n := 2 * ((T t).size + (T' t).size)) (by omega)).symm.trans
    ((congrArg parse (List.map_congr_left fun k _ => congrFun e ⟨t, k⟩)).trans (parse_pad (v := T' t) (by omega)))

/-- The first `L` wires of the tape `t`. -/
@[expose] def tapeRow (t L : ℕ) : List Wire := (List.range L).map (⟨t, ·⟩)

theorem nodup_tapeRow (t L : ℕ) : (tapeRow t L).Nodup := List.nodup_range.map fun _ _ e => congrArg Wire.pos e

theorem flip_tapeRow {c fuel t L} {ins : List Wire} {z : Wire → Bool} {y : List Bool}
    (h : answer c fuel (ins.map z) = y) (hy : y.length ≤ L) :
    Gate.flip c fuel ins (tapeRow t L) z = fun w => z w ^^ (decide (w.tape = t) && y.getD w.pos false) := by
  funext ⟨s, k⟩
  rw [Gate.flip, h]
  by_cases hk : s = t ∧ k < L
  · obtain ⟨rfl, hk⟩ := hk
    have : (tapeRow s L).idxOf ⟨s, k⟩ = k := by
      simpa [tapeRow] using (nodup_tapeRow s L).idxOf_getElem k (by simpa [tapeRow])
    rw [this]; simp [tapeRow, hk]
  · have : y.getD k false = true → k < L := fun h => by grind
    simp [tapeRow]; grind

/-- The gate that adds to the first `L` wires of the tape `t` what `c` computes from those of the tapes `s`, `s'`. -/
@[expose] def tapeGate (c : BinaryTree) (fuel L s s' t : ℕ) : Gate Wire :=
  .xor c fuel ((List.range L).flatMap fun k => [⟨s, k⟩, ⟨s', k⟩]) ((List.range L).map fun k => ⟨t, k⟩)

variable [Extra]

theorem tapeGate_wf [Phase] {c fuel L s s' t} (hs : s ≠ t) (hs' : s' ≠ t) : (tapeGate c fuel L s s' t).WF := by
  refine ⟨nodup_tapeRow t L, fun w h h' => ?_⟩
  grind

/-- The bits that `tapeGate` reads. -/
@[expose]
def mix (L : ℕ) (u v : BinaryTree) : List Bool :=
  (List.range L).flatMap fun k => [u.prefixCode.getD k false, v.prefixCode.getD k false]

theorem act_tapeGate {c fuel L s s' t} (hs : s ≠ t) (hs' : s' ≠ t) {T : ℕ → BinaryTree} {y : BinaryTree}
    (blank : T t = nil) (hy : 2 * y.size ≤ L + 1)
    (h : Eval c (BinaryTree.bits (mix L (T s) (T s'))) (BinaryTree.bits y.prefixCode) fuel) :
    (tapeGate c fuel L s s' t).act (.ket (lay T)) = .ket (lay (Function.update T t y)) := by
  rw [tapeGate, Gate.act_xor_ket (tapeGate_wf hs hs')]
  have e : ((List.range L).flatMap fun k => [(⟨s, k⟩ : Wire), ⟨s', k⟩]).map (lay T) = mix L (T s) (T s') := by
    simp [mix, List.map_flatMap, lay]
  have := y.length_prefixCode
  refine congrArg _ ((flip_tapeRow (y := y.prefixCode) (by rw [e, h.answer_eq, unbits_bits]) (by omega)).trans ?_)
  funext ⟨x, k⟩
  obtain rfl | hx := eq_or_ne x t
  · cases k <;> simp [lay, blank, prefixCode]
  · simp [lay, hx]

/-- With the input `x` on the first tape, the circuit `C` applies `U` to the register on the second tape; all other
qubits begin and end in the state `|0⟩`. -/
@[expose] def Impl {A B : Type} [Enc A] [Enc B] [Fintype B] (C : Circ Wire) (x : BinaryTree) (U : Matrix B A ℂ) :
    Prop :=
  ∀ a, C.act (.ket (lay (tapes [x, enc a]))) = ∑ b, U b a • .ket (lay (tapes [x, enc b]))

instance : Lined Wire := ⟨fun d w w' => w'.tape = w.tape ∧ w'.pos = w.pos + d⟩

end QL
