/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Units.Single
public import QLStatement.Base.Tie.Circuit.Written

/-! # A value that is held stands on the qubits

A block of ones beside a block of zeros does not hold the list `0, 1`: the bits cannot be sent to suitable qubits one by
one. What was computed from a register and not erased is seen by `Only`. -/

public section

namespace QL.Consistency

open QL.BinaryTree

/-- A bit that is held lies on a qubit, always the same one, or does not depend on the basis state. -/
theorem Holding.bit {A : Type} {n : ℕ} {b : A → Bool} {lay : A → Option (BitVec n)}
    {spared : ℕ → Prop} (h : Holding (fun x => enc (b x)) lay spared) :
    (∃ q, spared q ∧ ∀ x, ∀ s ∈ lay x, s.getLsbD q = b x) ∨ ∃ c, ∀ x, ∀ s ∈ lay x, b x = c := by
  obtain ⟨a, d, len, _ | m, -, row, h⟩ := h
  · have first x s (hs : s ∈ lay x) : (decide (0 < len) && s.getLsbD a) = b x := by
      have read := h x s hs 0
      revert read
      cases e : b x <;> simp [e, prefixCode]
    obtain rfl | pos := len.eq_zero_or_pos
    exacts [.inr ⟨false, fun x s hs => (first x s hs).symm⟩,
      .inl ⟨a, row 0 pos, fun x s hs => by simpa [pos] using first x s hs⟩]
  · refine .inr ⟨decide (0 < m), fun x s hs => ?_⟩
    have read := h x s hs
    cases m <;> cases e : b x <;> simp_all [ReadOff, List.range_succ_eq_map]

/-- Ones first, then zeros: the list `0, 1` is not held. So two constant qubits do not stand for a register. -/
theorem not_holding_sorted {n : ℕ} {s : BitVec n} (sorted : ∀ i j, i ≤ j → s.getLsbD j → s.getLsbD i) :
    ¬Holding (fun _ : Unit => enc [false, true]) fun _ => some s := by
  rintro ⟨a, d, len, way, -, -, h⟩
  have descends i (zero : (decide (i < len) && s.getLsbD (a + d * i)) = false) :
      (decide (i + 1 < len) && s.getLsbD (a + d * (i + 1))) = false := by
    have earlier := sorted (a + d * i) (a + d * (i + 1)) (by gcongr; omega)
    grind
  obtain _ | m := way
  · exact nomatch (descends 1 (h () s rfl 1 (by decide))).symm.trans (h () s rfl 2 (by decide))
  · have row := enc_inj.1 (h () s rfl)
    have first := congrArg (·[0]?) row
    have second := congrArg (·[1]?) row
    simp [List.getElem?_map, Option.map_eq_some_iff, List.getElem?_eq_some_iff, eq_comm (a := some _)] at first second
    have falls := descends 0
    grind

/-- CONSISTENCY of the last stage `holds` in `given`, `computing` and `Trial.knowing`: once `a ∧ b` has been erased
beside `a` and `b`, it is not held; so it cannot be uncomputed before the circuit that it controls has ended. -/
theorem not_holding_erased :
    ¬Holding (fun p : Bool × Bool => enc (p.1 && p.2)) fun p => some (.ofFnLE ![p.1, p.2, false] : BitVec 3) := by
  intro h
  obtain ⟨q, -, held⟩ | ⟨c, same⟩ := Holding.bit h
  · have both := held (true, true) _ rfl
    have first := held (true, false) _ rfl
    have second := held (false, true) _ rfl
    rcases q with _ | _ | _ | q
    exacts [absurd first (by decide), absurd second (by decide), absurd both (by decide), by simp at both]
  · exact nomatch (same (true, true) _ rfl).trans (same (false, false) _ rfl).symm

/-- CONSISTENCY of the stage `guarded`: a bit that stands on the first of two qubits, beside a blank one, does not
control a list of gates one of which has this qubit as a target, whatever the operator of the list. -/
theorem not_guards {G : Type} [Gates G] [Gates.Matrices G] {l : List (Placed 2 G)} {g : Placed 2 G} (mem : g ∈ l)
    (target : 0 ∈ Common.target g) :
    ¬(Placed.hardware 2 G).guards l (fun b : Bool => enc b) fun b => some (.ofFnLE ![b, false]) := by
  intro h
  obtain ⟨q, spared, held⟩ | ⟨c, same⟩ := Holding.bit (b := id) (h _ rfl)
  · have one := held true _ rfl
    rcases q with _ | _ | q
    exacts [spared g mem 0 target rfl, absurd one (by decide), by simp at one]
  · exact nomatch (same true _ rfl).trans (same false _ rfl).symm

/-- Two qubits do not hold the register of a Toffoli gate. -/
theorem not_holding_toffoli {lay : Bool × Bool → Option (BitVec 2)} (occurs : (lay (true, true)).isSome) :
    ¬Holding (fun p : Bool × Bool => enc [p.1, p.2, p.1 && p.2]) lay := by
  rintro ⟨a, d, len, way, pos, -, h⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 occurs
  have beyond i (le : 2 ≤ i) : s.getLsbD (a + d * i) = false := BitVec.getLsbD_of_ge _ _ (by nlinarith)
  obtain _ | m := way
  · simpa [beyond, enc, BinaryTree.bit, prefixCode] using h _ s hs 4 (by decide)
  · have third := congrArg (·[2]?) (enc_inj.1 (h _ s hs))
    simp [List.getElem?_map, beyond, List.getElem?_eq_some_iff, eq_comm (a := some _)] at third

/-- Beside two bits, their sum modulo two has been left on a third qubit. -/
example : ¬Only (fun y : Bool × Bool × Bool => ![y.1, y.2.1, y.2.2]) (fun a : Bool × Bool => (enc a).bitAt) ⊤
    fun a => some (a.1, a.2, a.1 ^^ a.2) := fun h => by
  obtain ⟨⟨path, i⟩, held⟩ | same := h 2
  · have bit a b : (a ^^ b) = (enc (a, b)).bitAt (path, i) := held (a, b) _ rfl
    obtain _ | ⟨_ | _, path⟩ := path
    · have both := bit true true
      have first := bit true false
      have second := bit false true
      rcases i with _ | _ | _ | _ | _ | i <;>
        simp [bitAt, subtree, enc, BinaryTree.bit, prefixCode] at both first second
    · exact nomatch (bit false false).trans (bit false true).symm
    · exact nomatch (bit false false).trans (bit true false).symm
  · exact nomatch same (false, false) (false, true) trivial _ rfl _ rfl

/-- Beside a controlling bit `r` and an active bit `a`, the bit `r ∧ a` has been left on a third qubit. -/
example : ¬Only (fun y : Bool × Bool × Bool => ![y.1, y.2.1, y.2.2]) (fun x : Σ _ : Bool, Bool => (enc x.2).bitAt)
    (Sigma.Lex ⊥ fun _ => ⊤) fun x => some (x.1, x.2, x.1 && x.2) := fun h => by
  obtain ⟨p, held⟩ | same := h 2
  · exact nomatch (held ⟨true, true⟩ _ rfl).trans (held ⟨false, true⟩ _ rfl).symm
  · exact nomatch same ⟨true, false⟩ ⟨true, true⟩ (.right _ _ trivial) _ rfl _ rfl

/-- CONSISTENCY of the stage `cleanBut` at the end of a round of `Universal.Plan` and after a step of `Template.trial`.
Beside a configuration `c` and a block with the one qubit `x`, the bit `c ∧ x` has been left on a third qubit. -/
example : ¬Only (fun y : Bool × Bool × Bool => ![y.1, y.2.1, y.2.2])
    (fun a : Bool × (Fin 1 → Bool) => (enc a.2).bitAt) (fun a a' => a.1 = a'.1)
    fun a => some (a.1, a.2 0, a.1 && a.2 0) := fun h => by
  obtain ⟨p, held⟩ | same := h 2
  · exact nomatch (held (true, fun _ => true) _ rfl).trans (held (false, fun _ => true) _ rfl).symm
  · exact nomatch same (true, fun _ => false) (true, fun _ => true) rfl _ rfl _ rfl

end QL.Consistency
