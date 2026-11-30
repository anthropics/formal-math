/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Expand.Text
public import QL.Quantum.Listing.Reversible.Flips
public import QL.Quantum.GateSets.Templates.Letters
import Batteries.Data.BitVec.Lemmas
public import QLStatement.Base.Model.Listing
import QL.Comb.List.Blocks

/-! # A template with copies of a circuit, written out line by line; the laws of the procedures on records

The qubits are numbered as follows: the registers (the copies of the advice), a port through which the given circuit
reads its input and writes its output, the wires of the template, the partial conjunctions of a test for zero. -/

public section

namespace QL.Expand

/-! ## Lines -/

section
open Common

/-- The lengths `a`, `o`, `w` of the registers of the given circuit; `r` registers and `t` wires of the template;
`code n` is the number of the NOT gate with `n` controls. -/
structure Frame : Type where
  (a o w r t : ℕ)
  code : ℕ → ℕ

namespace Frame

variable (F : Frame)

/-- The qubit `j` of the register `k`. -/
@[expose] def hidden (k j : ℕ) : ℕ := F.w * k + j
/-- The qubit `q` of the port. -/
@[expose] def port (q : ℕ) : ℕ := F.w * F.r + q
/-- The wire `i` of the template. -/
@[expose] def wire (i : ℕ) : ℕ := F.port (F.a + F.o + i)
/-- The conjunction of the first `j` tests. -/
@[expose] def conj (j : ℕ) : ℕ := F.wire (F.t + j)
/-- The number of qubits outside the registers. -/
@[expose] def further : ℕ := F.a + F.o + F.t + (F.w + 1)
/-- The place of the qubit `q` of the given circuit in a call on the register `k`. -/
@[expose] def place (k q : ℕ) : ℕ := if q < F.a + F.o then F.port q else F.hidden k (q - (F.a + F.o))
/-- NOT -/
@[expose] def not₁ (x : ℕ) : List ℕ := [1, F.code 0, x]
/-- Controlled NOT -/
@[expose] def cnot (c x : ℕ) : List ℕ := [1, F.code 1, c, x]
/-- Toffoli -/
@[expose] def toffoli (c d x : ℕ) : List ℕ := [1, F.code 2, c, d, x]

end Frame

/-- What is written for all gates of the given circuit, or for all qubits of a register. -/
inductive Long : Type
  | none
  /-- the gates of the given circuit on the register `k`, or their inverses in reverse order -/
  | copy (inv : Bool) (k : ℕ)
  /-- the conjunctions for the register `k` are computed, or uncomputed -/
  | chain (back : Bool) (k : ℕ)
  /-- the registers are exchanged if the wire `c` holds one -/
  | swap (c k k' : ℕ)

namespace Frame

variable (F : Frame) {G : Type} [Gates G] [Enc G]

/-- The three gates for the qubit `j` in a test for zero. -/
@[expose] def link (k j : ℕ) : List (List ℕ) :=
  [F.not₁ (F.hidden k j), F.toffoli (F.hidden k j) (F.conj j) (F.conj (j + 1)), F.not₁ (F.hidden k j)]

/-- The three gates for the qubit `j` in an exchange. -/
@[expose] def exchange (c k k' j : ℕ) : List (List ℕ) :=
  [F.cnot (F.hidden k' j) (F.hidden k j), F.toffoli (F.wire c) (F.hidden k j) (F.hidden k' j),
    F.cnot (F.hidden k' j) (F.hidden k j)]

/-- The lines of a long piece. -/
@[expose] def long {n : ℕ} (C : List (Placed n G)) : Long → List (List ℕ)
  | .none => []
  | .copy inv k => (bif inv then C.reverse else C).map (gateLine inv fun q => F.place k q)
  | .chain back k => (bif back then (List.range F.w).reverse else List.range F.w).flatMap (F.link k)
  | .swap c k k' => (List.range F.w).flatMap (F.exchange c k k')

/-- The wires `l` are exchanged with the qubits of the port. -/
@[expose] def plug (l : List ℕ) : List (List ℕ) := l.zipIdx.flatMap fun p =>
  [F.cnot (F.wire p.1) (F.port p.2), F.cnot (F.port p.2) (F.wire p.1), F.cnot (F.wire p.1) (F.port p.2)]

/-- A step as three short lists of lines, the first two with a long piece behind them. -/
@[expose] def parts {w r : ℕ} : Template.Step w r G → (List (List ℕ) × Long) × (List (List ℕ) × Long) × List (List ℕ)
  | .gate g => (([gateLine false (fun i => F.wire i) g], .none), ([], .none), [])
  | .call inv ins outs k => ((F.plug ((ins ++ outs).map (·.1)), .copy inv k), ([], .none),
      (F.plug ((ins ++ outs).map (·.1))).reverse)
  | .zero k t => (([F.not₁ (F.conj 0)], .chain false k), ([F.cnot (F.conj F.w) (F.wire t)], .chain true k),
      [F.not₁ (F.conj 0)])
  | .swap c k k' => (([], .swap c k k'), ([], .none), [])

/-- The lines of a step. -/
@[expose] def piece {w r n : ℕ} (C : List (Placed n G)) (s : Template.Step w r G) : List (List ℕ) :=
  let p := F.parts s
  p.1.1 ++ F.long C p.1.2 ++ (p.2.1.1 ++ F.long C p.2.1.2) ++ p.2.2

/-- The first lines. -/
@[expose] def head : List (List ℕ) := [4, 0, F.r, F.further] :: (List.range F.t).map fun i => [5, 0, F.wire i]

end Frame

variable {G : Type} [Gates G]

/-- The step is a call, a test or an exchange. -/
@[expose] def isOther {w r : ℕ} : Template.Step w r G → Bool
  | .gate _ => false
  | _ => true

/-- The number of steps that are not gates. -/
@[expose] def _root_.QL.Common.Template.others (T : Template G) : ℕ := T.steps.countP isOther

theorem _root_.QL.Common.Template.others_le (T : Template G) : T.others ≤ T.steps.length := List.countP_le_length

theorem _root_.QL.Common.Template.calls_le_others (T : Template G) : T.calls ≤ T.others :=
  List.countP_mono_left fun s _ => by cases s <;> simp [isOther]

variable [Gates.Matrices G] [Enc G] [Letters G]

variable (G) in
/-- The letter for the NOT gate with `n` controls. -/
@[expose] def flipLetter (n : ℕ) : G :=
  (Letters.letter (flipGate n)).get (Letters.basic _ (.tail _ (flipGate_mem n)))

theorem is_flipLetter (n : ℕ) : Gates.Is (flipLetter G n) (Gates.control (flipGate n)) (flipGate n).mat :=
  Letters.is_letter (Option.some_get _).symm

variable (G) in
/-- The number of the NOT gate with `n` controls. -/
@[expose] def flipCode (n : ℕ) : ℕ := gateNumber (flipLetter G n)

/-- The frame for the template `T` and the circuit `D`. -/
@[expose] def frame (T : Template G) (D : QuantumCircuit G) : Frame :=
  ⟨D.inputQubits, D.outputQubits, D.otherQubits, T.registerCount, T.qubits, flipCode G⟩

/-- All lines. -/
@[expose] def lines (T : Template G) (D : QuantumCircuit G) : List (List ℕ) :=
  (frame T D).head ++ T.steps.flatMap ((frame T D).piece D.gates)

omit [Gates.Matrices G] [Letters G] in
theorem _root_.QL.Common.QuantumCircuit.length_lines_le (D : QuantumCircuit G) : D.lines.length ≤ D.size + 1 := by
  simp [QuantumCircuit.lines, QuantumCircuit.size]

variable (G) in
/-- Records of `5 + x` numbers of more than `x` words have room for the gates. -/
@[expose] def Narrow (x : ℕ) : Prop := ∀ g : G, Gates.arity g ≤ 3 + x ∧ gateNumber g < 2 ^ (64 * (x + 1))

end

open Crypto Crypto.Lang Common

variable {ρ x ω n G : ℕ}

/-! ## Lists of records -/

/-- The content of a record. -/
abbrev Cells (ρ ω : ℕ) : Type := Fin ρ → Fin ω → Word

/-- The words of a record. -/
@[expose] def flat (r : Cells ρ ω) : List Word := (List.finRange ρ).flatMap fun s => List.ofFn (r s)

/-- The words of several records. -/
@[expose] def flats (x : Fin n → Cells ρ ω) : List Word := (List.finRange n).flatMap fun i => flat (x i)

/-- The record that holds a line. -/
@[expose] def cells (ρ ω : ℕ) (v : List ℕ) : Cells ρ ω := fun s => wordsOfNat ω (v.getD s 0)

/-- The records that hold the first lines of a list. -/
@[expose] def rows (ρ ω : ℕ) (l : List (List ℕ)) : Fin n → Cells ρ ω := fun i => cells ρ ω (l.getD i [])

theorem _root_.QL.Common.Lists.append {u u' l l'} (h : Lists ρ ω u l) (h' : Lists ρ ω u' l') :
    Lists ρ ω (u ++ u') (l ++ l') := by
  induction h with
  | nil => exact h'
  | skip len zero _ ih => exact List.append_assoc .. ▸ .skip len zero ih
  | line len pre small _ ih => exact List.append_assoc .. ▸ .line len pre small ih

theorem lists_flatMap {ι : Type} {l : List ι} {f : ι → List Word} {g : ι → List (List ℕ)}
    (h : ∀ i ∈ l, Lists ρ ω (f i) (g i)) : Lists ρ ω (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact (h i (.head _)).append (ih fun j hj => h j (.tail _ hj))

theorem length_flat (r : Cells ρ ω) : (flat r).length = ρ * ω := by
  simp [flat, List.length_flatMap]

private theorem toWords_ofNat (x : ℕ) : toWords (BitVec.ofNat (64 * ω) x) = List.ofFn (wordsOfNat ω x) :=
  (ofFn_words _).symm.trans (congrArg _ (wordsOfNat_mod ..))

theorem numbers_eq (v : List ℕ) : numbers ω v = v.flatMap fun x => List.ofFn (wordsOfNat ω x) :=
  List.flatMap_congr fun x _ => toWords_ofNat x

private theorem numbers_prefix {r : Cells ρ ω} {v : List ℕ} (len : v.length ≤ ρ)
    (h : ∀ s : Fin ρ, s.1 < v.length → r s = wordsOfNat ω (v.getD s 0)) : numbers ω v <+: flat r := by
  induction ρ generalizing v with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 len), numbers]
  | succ ρ ih =>
    cases v with
    | nil => exact List.nil_prefix
    | cons a v =>
      have rest := ih (r := fun s => r s.succ) (Nat.le_of_succ_le_succ len) fun s hs => h s.succ (Nat.succ_lt_succ hs)
      simpa [numbers, flat, List.finRange_succ, List.flatMap_map, toWords_ofNat, h 0 v.length.succ_pos] using rest

/-- A record that begins with the numbers of a line. -/
theorem lists_line {r : Cells ρ ω} {v : List ℕ} (len : v.length ≤ ρ) (small : ∀ x ∈ v, x < 2 ^ (64 * ω))
    (h : ∀ s : Fin ρ, s.1 < v.length → r s = wordsOfNat ω (v.getD s 0)) : Lists ρ ω (flat r) [v] :=
  List.append_nil (flat r) ▸ .line (length_flat r) (numbers_prefix len h) small .nil

/-- A record that begins with zero. -/
theorem lists_skip {r : Cells ρ ω} (pos : 0 < ρ) (h : r ⟨0, pos⟩ = fun _ => 0) : Lists ρ ω (flat r) [] :=
  List.append_nil (flat r) ▸ .skip (length_flat r) (numbers_prefix pos fun s hs => by
    obtain rfl : s = ⟨0, pos⟩ := Fin.ext (by simpa using hs)
    simpa using h) .nil

/-- The lines are short and their numbers fit. -/
@[expose] def Fit (ρ ω : ℕ) (l : List (List ℕ)) : Prop := ∀ v ∈ l, v.length ≤ ρ ∧ ∀ x ∈ v, x < 2 ^ (64 * ω)

private theorem flatMap_getElem? {α : Type} {l : List α} (h : l.length ≤ n) :
    (List.finRange n).flatMap (fun i => l[i.1]?.toList) = l := by
  simpa only [← List.map_coe_finRange_eq_range, List.flatMap_map] using List.flatMap_range_getElem? h

theorem lists_rows {l : List (List ℕ)} (pos : 0 < ρ) (fit : Fit ρ ω l) (len : l.length ≤ n) :
    Lists ρ ω (flats (n := n) (rows ρ ω l)) l := by
  conv => rhs; rw [← flatMap_getElem? len]
  refine lists_flatMap fun i _ => ?_
  by_cases hi : i.1 < l.length
  · have ⟨short, small⟩ := fit _ (List.getElem_mem hi)
    simpa [rows, hi] using lists_line (r := cells ρ ω _) short small fun _ _ => rfl
  · simpa [rows, Nat.not_lt.1 hi] using lists_skip pos (by simp [cells])

theorem lists_zero (pos : 0 < ρ) : Lists ρ ω (flats (ρ := ρ) (ω := ω) (n := n) fun _ _ _ => 0) [] :=
  List.flatMap_eq_nil_iff.2 (fun _ _ => rfl) ▸ lists_flatMap (g := fun _ => []) fun _ _ => lists_skip pos rfl

private theorem length_numbers (v : List ℕ) : (numbers ω v).length = v.length * ω := by
  simp [numbers, toWords_ofNat, List.length_flatMap]

/-- CONSISTENCY of `listing`: lines that fit are listed by it. -/
theorem lists_listing {l : List (List ℕ)} (fit : Fit ρ ω l) : Lists ρ ω (listing ρ ω l) l := by
  induction l with
  | nil => exact .nil
  | cons v l ih =>
    have ⟨short, small⟩ := fit v (.head _)
    have len : (numbers ω v).length ≤ ρ * ω := (length_numbers v).trans_le (Nat.mul_le_mul_right ω short)
    exact .line (by simp [len]) (List.prefix_append ..) small (ih fun v hv => fit v (.tail _ hv))

private theorem length_record {l : List (List ℕ)} (fit : Fit ρ ω l) :
    ∀ v ∈ l, ((numbers ω v).rightpad (ρ * ω) 0).length = ρ * ω := fun v hv => by
  simpa [length_numbers] using Nat.add_sub_cancel' (Nat.mul_le_mul_right ω (fit v hv).1)

/-- Zeros after the input make no difference. -/
theorem start_of_getD {l l' : List Word} (same : ∀ v, l.getD v 0 = l'.getD v 0) (ps : List ℕ) :
    Prog.Store.start ps l = .start ps l' :=
  congrArg (fun μ => ({ mem := μ, input := μ, aregs := writeAt (fun _ => 0) 1 ps } : Prog.Store)) (funext same)

theorem length_listing {l : List (List ℕ)} (fit : Fit ρ ω l) : (listing ρ ω l).length = l.length * (ρ * ω) :=
  List.length_flatMap_of_forall (length_record fit)

/-- A listing in memory. -/
theorem read_listing {l : List (List ℕ)} (fit : Fit ρ ω l) :
    (Shape.vec n (.vec ρ (.vec ω .one))).read (memOf (listing ρ ω l)) 0 = rows ρ ω l := by
  funext i s j
  have inside : s * ω + j < ρ * ω := mul_add_lt s.2 j.2
  have number (v : List ℕ) : ((numbers ω v).rightpad (ρ * ω) 0)[s * ω + j]?.getD 0 = wordsOfNat ω (v.getD s 0) j := by
    have := List.getElem?_flatMap_of_forall (l := v) (f := fun x => List.ofFn (wordsOfNat ω x))
      (fun _ _ => List.length_ofFn) j.2 s
    refine .trans ?_ ((congrArg (·.getD 0) this).trans ?_)
    · simp only [numbers, toWords_ofNat, List.rightpad, List.getElem?_append]
      split
      · rfl
      · rw [List.getElem?_eq_none (l := List.flatMap ..) (by omega), List.getElem?_replicate]
        split <;> rfl
    · cases e : v[s.1]? <;> simp [List.getD_eq_getElem?_getD, e]
  simp only [Lang.Shape.read, Lang.Shape.size, Nat.mul_one, Nat.zero_add, Nat.add_assoc, memOf, listing, rows, cells,
    List.getD_eq_getElem?_getD (l := List.flatMap ..), List.getElem?_flatMap_of_forall (length_record fit) inside]
  cases e : l[i.1]? <;> simp only [List.getD_eq_getElem?_getD (l := l), e]
  exacts [by simp, number _]

/-! ## The procedures -/

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

@[den] theorem den_copyRecords (z y : Fin n → Cells (5 + x) ω) :
    ⟦copyRecords (Θ := Θ)⟧ { z } { y } = .done { y := z } := by
  have one (a b : Cells (5 + x) ω) : ⟦copyRecords.one (Θ := Θ)⟧ { a } { b } = .done { b := a } := by
    run_proc [copyRecords.one]
  run_proc [copyRecords, one]

@[den] theorem den_addRecords (z y : Fin n → Cells (5 + x) ω) : ⟦addRecords (Θ := Θ)⟧ { z } { y } =
    .done { y := fun i s => wordsOfNat ω (natOfWords (y i s) + natOfWords (z i s)) } := by
  have number (c d : Fin ω → Word) : ⟦addRecords.number (Θ := Θ)⟧ { c } { d } =
      .done { d := wordsOfNat ω (natOfWords d + natOfWords c) } := by
    run_proc [addRecords.number]
  have one (a b : Cells (5 + x) ω) : ⟦addRecords.one (Θ := Θ)⟧ { a } { b } =
      .done { b := fun s => wordsOfNat ω (natOfWords (b s) + natOfWords (a s)) } := by
    run_proc [addRecords.one, number]
  run_proc [addRecords, one]

theorem den_packRecords (f : Fin n → Fin (5 + x) → ℕ) {y : Fin (n * ((5 + x) * (64 * ω))) → Word}
    (hy : ∀ i s j, y (finProdFinEquiv (i, finProdFinEquiv (s, j))) = bitW ((f i s).testBit j)) (u) :
    ⟦packRecords (Θ := Θ)⟧ { y } { u } = .done { u := fun i s => wordsOfNat ω (f i s) } := by
  have number (x : ℕ) (h z) : ⟦packBits (Θ := Θ) (n := 64 * ω) (k := ω) h⟧ { m := fun j => bitW (x.testBit j) }
      { y := z } = .done { y := wordsOfNat ω x } := by
    rw [den_packBits]
    exact congrArg (fun x => ITree.done (x, ())) (words_ext fun j i hi => by
      simp [hi, BitVec.getElem_ofFnLE, show 64 * j.1 + i < 64 * ω by omega])
  have digits (i s) : (Shape.Iso.chunk (5 + x) _ .one).hom ((Shape.Iso.chunk n _ .one).hom y i) s =
      fun j : Fin (64 * ω) => bitW ((f i s).testBit j) := funext (hy i s)
  have one (i z) : ⟦packRecords.one (Θ := Θ)⟧ { b := (Shape.Iso.chunk n _ .one).hom y i } { z } =
      .done { z := fun s => wordsOfNat ω (f i s) } := by
    run_proc [packRecords.one, digits, number]
  run_proc [packRecords, one]

theorem den_move (c lo hi q z : Fin ω → Word) : ⟦move (Θ := Θ)⟧ { c, lo, hi, q } { z } =
    .done { z := wordsOfNat ω (natOfWords q + if natOfWords q < natOfWords c then natOfWords lo
      else natOfWords hi) } := by
  by_cases h : natOfWords q < natOfWords c <;> run_proc [move, h] <;> simp [bitW]

/-- The number at the place `s` of a record. -/
@[expose] def entry (r : Cells ρ ω) (s : ℕ) : ℕ := if h : s < ρ then natOfWords (r ⟨s, h⟩) else 0

/-- The lowest word of the first number. -/
@[expose] def first (pos : 0 < ω) (r : Cells (5 + x) ω) : Word := r ⟨0, by omega⟩ ⟨0, pos⟩

/-- What is written for the record `g`, if the pattern is `p`. -/
@[expose] def moved (flip : Word) (pos : 0 < ω) (d g : Cells (5 + x) ω) (p : Fin 3 → Cells (5 + x) ω) :
    Fin 3 → Cells (5 + x) ω :=
  if first pos g - 1 < 2 then Function.update (fun _ _ _ => 0) ⟨0, by omega⟩ fun s =>
    if s.1 = 0 then Function.update (fun _ => 0) ⟨0, pos⟩ (first pos g ^^^ flip) else if s.1 = 1 then g s else
      wordsOfNat ω (natOfWords (g s) + if natOfWords (g s) < entry d 1 then entry d 2 else entry d 3)
  else if first pos g = 3 then
    Function.update p ⟨0, by omega⟩ (Function.update (p ⟨0, by omega⟩) ⟨2, by omega⟩ (g ⟨2, by omega⟩))
  else fun _ _ _ => 0

/-- `BitVec.xor_eq_zero_iff` for the numeral `0`, on which it does not rewrite. -/
theorem xor_eq_zero (a b : Word) : a ^^^ b = 0 ↔ a = b := BitVec.xor_eq_zero_iff

theorem den_moveStep (flip : Word) (pos : 0 < ω) (d g : Cells (5 + x) ω) (step p : Fin 3 → Cells (5 + x) ω) :
    ⟦moveStep (Θ := Θ) flip pos⟧ { d, g, step } { p, o := fun _ _ _ => 0 } = .done {
      p := fun i s => wordsOfNat ω (natOfWords (p i s) + natOfWords (step i s))
      o := moved flip pos d g p } := by
  by_cases gate : first pos g - 1 < 2
  · have other : ¬first pos g = 3 := fun e => absurd (e ▸ gate) (by decide)
    simp only [first] at gate other
    run_proc [moveStep, den_move, xor_eq_zero, moved, first, gate, other, ite_true, ite_false, Function.update_idem,
      Function.update_self]
    refine congrArg (fun r => ITree.done (_, Function.update _ _ r, ())) (funext fun s => ?_)
    have := s.2
    simp only [splice, slice, entry, Function.update_apply, Fin.ext_iff]
    grind
  · simp only [first] at gate
    by_cases measured : first pos g = 3 <;> simp only [first] at measured <;>
      run_proc [moveStep, xor_eq_zero, moved, first, gate, measured, BitVec.reduceSub, BitVec.reduceLT, ite_true,
        ite_false]

theorem den_stamp (w one j : Fin ω → Word) (step p o : Fin 3 → Cells (5 + x) ω) :
    ⟦stamp (Θ := Θ)⟧ { w, one, step } { j, p, o } = .done {
      j := wordsOfNat ω (natOfWords j + natOfWords one)
      p := fun i s => wordsOfNat ω (natOfWords (p i s) + natOfWords (step i s))
      o := if natOfWords j < natOfWords w then p else o } := by
  by_cases h : natOfWords j < natOfWords w <;> run_proc [stamp, h] <;> simp [bitW]

/-! ## The long pieces -/

theorem entry_cells {s : ℕ} (v : List ℕ) (h : s < ρ) : entry (cells ρ ω v) s = v.getD s 0 % 2 ^ (64 * ω) := by
  simp [entry, cells, h]

theorem first_cells (pos : 0 < ω) (v : List ℕ) : first pos (cells (5 + x) ω v) = .ofNat _ (v.getD 0 0) := by
  simp [first, cells, wordsOfNat]

/-- A gate, inverted or not, on the qubits `f q`; for a measurement the gate `code` of the kind `k` from the measured
qubit to the qubit `t` (nothing if `k = 0`); nothing for other lines. -/
@[expose] def copyLine (inv : Bool) (f : ℕ → ℕ) (k code t : ℕ) (v : List ℕ) : List (List ℕ) :=
  if v.getD 0 0 = 1 ∨ v.getD 0 0 = 2 then
    [(bif inv then 3 - v.getD 0 0 else v.getD 0 0) :: v.getD 1 0 :: (v.drop 2).map f]
  else if v.getD 0 0 = 3 ∧ k ≠ 0 then [[k, code, v.getD 2 0, t]] else []

private theorem lists_update {r : Cells (5 + x) ω} {l} (p : Fin 3 → Cells (5 + x) ω)
    (blank : ∀ i : Fin 3, i ≠ 0 → p i = fun _ _ => 0) (h : Lists (5 + x) ω (flat r) l) :
    Lists (5 + x) ω (flats (Function.update p ⟨0, by omega⟩ r)) l := by
  have skip := lists_skip (r := fun _ _ => 0) (ω := ω) (show 0 < 5 + x by omega) rfl
  simpa [flats, List.finRange_succ, blank] using h.append (skip.append skip)

private theorem lists_moved {c lo hi k code t t' : ℕ} {f : ℕ → ℕ} (inv : Bool) (pos : 0 < ω) {d : Cells (5 + x) ω}
    {v : List ℕ} (hd : entry d 1 = c ∧ entry d 2 = lo ∧ entry d 3 = hi) (head : v.getD 0 0 < 2 ^ 64)
    (small : ∀ q ∈ v, q < 2 ^ (64 * ω)) (fit : Fit (5 + x) ω (copyLine inv f k code t v))
    (hf : ∀ q, (q + if q < c then lo else hi) % 2 ^ (64 * ω) = f q % 2 ^ (64 * ω))
    (ht : v.getD 0 0 = 3 → t' % 2 ^ (64 * ω) = t % 2 ^ (64 * ω)) :
    Lists (5 + x) ω (flats (moved (bif inv then 3 else 0) pos d (cells _ ω v) (rows _ ω [[k, code, 0, t']])))
      (copyLine inv f k code t v) := by
  have gate : BitVec.ofNat wordBits (v.getD 0 0) - 1 < 2 ↔ v.getD 0 0 = 1 ∨ v.getD 0 0 = 2 := by
    rw [BitVec.lt_def, BitVec.toNat_sub, BitVec.toNat_ofNat, show BitVec.toNat (1 : Word) = 1 from rfl,
      show BitVec.toNat (2 : Word) = 2 from rfl]
    simp only [wordBits]
    omega
  have measured : BitVec.ofNat wordBits (v.getD 0 0) = 3 ↔ v.getD 0 0 = 3 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt head]; rfl
  simp only [moved, copyLine, first_cells, gate, measured] at fit ⊢
  split
  next h =>
    obtain ⟨short, fits⟩ := fit _ (by rw [ite_eq_left h]; exact List.mem_singleton_self _)
    refine lists_update _ (fun _ _ => rfl) (lists_line short fits ?_)
    rintro ⟨_ | _ | s, lt⟩ hs
    · refine words_ext fun j i hi => ?_
      have high {y : ℕ} (hy : y < 4) (j) : y.testBit (64 * (j + 1) + i) = false := Nat.testBit_lt_two_pow
        (hy.trans_le (Nat.pow_le_pow_right two_pos (show 2 ≤ 64 * (j + 1) + i by omega)))
      obtain ⟨_ | j, hj⟩ := j <;> obtain h | h := h <;> cases inv <;> simp only [h]
      iterate 4 rfl
      all_goals simp [high]
    · rfl
    · have lt' : s + 2 < v.length := by simp at hs; omega
      have q : natOfWords (cells (5 + x) ω v ⟨s + 1 + 1, lt⟩) = v[s + 2] := by
        simp [cells, lt', Nat.mod_eq_of_lt (small _ (List.getElem_mem lt'))]
      simp only [q, hd.1, hd.2.1, hd.2.2]
      rw [ite_eq_right (by simp), ite_eq_right (by simp), ← wordsOfNat_mod, hf, wordsOfNat_mod]
      simp [lt', Nat.add_comm 2]
  next other =>
    by_cases h : v.getD 0 0 = 3
    case neg => simpa only [h, false_and, ite_false] using lists_zero (by omega)
    rw [ite_eq_right other] at fit
    simp only [h, true_and, ite_true] at fit ⊢
    refine lists_update _ (fun i hi => funext fun s => by fin_cases i <;> simp [rows, cells] at hi ⊢) ?_
    split
    next kept =>
      obtain ⟨short, fits⟩ := fit _ (by rw [ite_eq_left kept]; exact List.mem_singleton_self _)
      refine lists_line short fits ?_
      rintro ⟨_ | _ | _ | _ | s, lt⟩ hs
      iterate 3 rfl
      · exact (wordsOfNat_mod ..).symm.trans ((congrArg _ (ht h)).trans (wordsOfNat_mod ..))
      · exact absurd hs (by simp)
    next dropped => exact lists_skip (by omega) (by simp [rows, cells, not_not.1 dropped])

/-- The words of a long piece. -/
@[expose] def flatLong (out : Fin G → Fin 3 → Cells ρ ω) : List Word := (List.finRange G).flatMap fun i => flats (out i)

/-- Pieces in their order or in the reverse order; the pieces from `w` on are empty. -/
private theorem lists_flatLong {w : ℕ} {out : Fin G → Fin 3 → Cells ρ ω} {f : ℕ → List (List ℕ)} (hw : w ≤ G)
    (h : ∀ i : Fin G, Lists ρ ω (flats (out i)) (if i < w then f i else [])) (back : Bool) :
    Lists ρ ω (flatLong (bif back then out ∘ Fin.rev else out))
      ((bif back then (List.range w).reverse else List.range w).flatMap f) := by
  have one (i : Fin G) : (if i < w then f i else []) = (List.range w)[i.1]?.toList.flatMap f := by
    by_cases lt : i < w <;> simp [lt]
  have single (i : Fin G) : (List.range w)[i.1]?.toList.reverse = (List.range w)[i.1]?.toList := by
    cases (List.range w)[i.1]? <;> rfl
  rw [← flatMap_getElem? (l := List.range w) (List.length_range.trans_le hw)]
  cases back
  · simpa only [flatLong, Bool.cond_false, List.flatMap_assoc, ← one] using lists_flatMap fun i _ => h i
  · simpa only [flatLong, Bool.cond_true, List.reverse_flatMap, List.finRange_reverse, List.flatMap_map,
      List.flatMap_assoc, Function.comp_def, single, ← one] using lists_flatMap fun i _ => h (Fin.rev i)

private theorem update_rev {α : Type} (z : Fin G → α) (i : Fin G) (a : α) :
    Function.update (z ∘ Fin.rev) i.rev a = Function.update z i a ∘ Fin.rev := by
  funext j
  simp only [Function.update_apply, Function.comp, Fin.rev_eq_iff]

section
variable {p : ℕ → List (List ℕ)} {step : List (List ℕ)} {one : Fin ω → Word}
  (next : ∀ j i s, ((p (j + 1)).getD i []).getD s 0 = ((p j).getD i []).getD s 0 + (step.getD i []).getD s 0)
include next

private theorem advance (j : ℕ) : (fun (i : Fin 3) (s : Fin (5 + x)) => wordsOfNat ω
    (natOfWords (rows (5 + x) ω (p j) i s) + natOfWords (rows (5 + x) ω step i s))) = rows _ ω (p (j + 1)) := by
  refine funext₂ fun i s => ?_
  simp only [rows, cells, natOfWords_wordsOfNat, next]
  rw [← wordsOfNat_mod, ← Nat.add_mod, wordsOfNat_mod]

private theorem den_longPiece_copy (pos : 0 < ω) (g : Fin G → Cells (5 + x) ω) (back : Bool) {d : Cells (5 + x) ω}
    (kind : ∀ h h', d ⟨0, h⟩ ⟨0, h'⟩ = bif back then 2 else 1) :
    let out (i : Fin G) := moved (bif back then 3 else 0) pos d (g i) (rows _ ω (p i))
    ⟦longPiece (Θ := Θ) pos⟧ { one, g, d, step := rows _ ω step } { p := rows _ ω (p 0), out := fun _ _ _ _ => 0 } =
    .done { p := rows _ ω (p G), out := bif back then out ∘ Fin.rev else out } := by
  intro out
  cases back <;> run_proc [longPiece, kind, xor_eq_zero, Bool.cond_false, Bool.cond_true, BitVec.reduceEq, ite_true,
    ite_false]
  · rw [forM_pass (x := fun _ _ _ _ => 0) (y := out) (fun z i => (fun _ => (0 : Word), rows _ ω (p i), z, ())) (by rfl)
      fun i z hz => by run_proc [longPiece.there, hz, den_moveStep, advance next]]
    rfl
  · rw [forM_pass (x := fun _ _ _ _ => 0) (y := out)
      (fun z i => (fun _ => (0 : Word), rows _ ω (p i), z ∘ Fin.rev, ())) (by rfl) fun i z hz => by
        run_proc [longPiece.back, Function.comp_apply, Fin.rev_rev, hz, den_moveStep, advance next, update_rev]]
    rfl

private theorem den_longPiece_pattern {w : ℕ} (unit : natOfWords one = 1) (hw : w < 2 ^ (64 * ω))
    (hG : G ≤ 2 ^ (64 * ω)) (pos : 0 < ω) (g : Fin G → Cells (5 + x) ω) (back : Bool) {d : Cells (5 + x) ω}
    (kind : ∀ h h', d ⟨0, h⟩ ⟨0, h'⟩ = bif back then 4 else 3) (count : ∀ h, d ⟨4, h⟩ = wordsOfNat ω w) :
    let out (i : Fin G) : Fin 3 → Cells (5 + x) ω := if i < w then rows _ ω (p i) else fun _ _ _ => 0
    ⟦longPiece (Θ := Θ) pos⟧ { one, g, d, step := rows _ ω step } { p := rows _ ω (p 0), out := fun _ _ _ _ => 0 } =
    .done { p := rows _ ω (p G), out := bif back then out ∘ Fin.rev else out } := by
  intro out
  have number (i : Fin G) : natOfWords (wordsOfNat ω i) = i :=
    (natOfWords_wordsOfNat ..).trans (Nat.mod_eq_of_lt (i.2.trans_le hG))
  have bound : natOfWords (wordsOfNat ω w) = w := (natOfWords_wordsOfNat ..).trans (Nat.mod_eq_of_lt hw)
  cases back <;> run_proc [longPiece, kind, xor_eq_zero, Bool.cond_false, Bool.cond_true, BitVec.reduceEq, ite_true,
    ite_false]
  · rw [forM_pass (x := fun _ _ _ _ => 0) (y := out) (fun z i => (wordsOfNat ω i, rows _ ω (p i), z, ())) (by simp)
      fun i z hz => by run_proc [longPiece.up, count, hz, den_stamp, number, bound, unit, advance next]]
    rfl
  · rw [forM_pass (x := fun _ _ _ _ => 0) (y := out)
      (fun z i => (wordsOfNat ω i, rows _ ω (p i), z ∘ Fin.rev, ())) (by simp; rfl) fun i z hz => by
        run_proc [longPiece.down, count, Function.comp_apply, Fin.rev_rev, hz, den_stamp, number, bound, unit,
          advance next, update_rev]]
    rfl

end

/-! ## Orders for a long piece -/

variable (Θ x G) in
/-- With the lines `l` of the given circuit, the seven lines `u` order the long piece with the lines `long`. -/
@[expose] def Orders (pos : 0 < ω) (l u long : List (List ℕ)) : Prop := ∀ one, natOfWords one = 1 → ∃ p out,
  ⟦longPiece (Θ := Θ) (G := G) (x := x) pos⟧
    { one, g := rows _ _ l, d := cells _ _ (u.getD 0 []), step := rows _ _ (u.drop 4) }
    { p := rows _ _ (u.drop 1), out := fun _ _ _ _ => 0 } = .done { p, out } ∧ Lists (5 + x) ω (flatLong out) long

variable {pos : 0 < ω} {l : List (List ℕ)}

theorem Orders.none : Orders x G Θ pos l [] [] := fun _ _ => by
  refine ⟨rows _ _ [], fun _ _ _ _ => 0, ?_,
    List.flatMap_eq_nil_iff.2 (fun _ _ => rfl) ▸ lists_flatMap (g := fun _ => []) fun _ _ => lists_zero (by omega)⟩
  have kind (h h') : cells (5 + x) ω (([] : List (List ℕ)).getD 0 []) ⟨0, h⟩ ⟨0, h'⟩ = 0 := first_cells h' []
  run_proc [longPiece, kind, xor_eq_zero, BitVec.reduceEq, ite_true, ite_false, List.drop_nil]

/-- The patterns number `0, …, w - 1`, in this order or in the reverse order. -/
theorem Orders.pattern {w : ℕ} {p : ℕ → List (List ℕ)} {step : List (List ℕ)} (back : Bool)
    (three : ∀ j, (p j).length = 3)
    (next : ∀ j i s, ((p (j + 1)).getD i []).getD s 0 = ((p j).getD i []).getD s 0 + (step.getD i []).getD s 0)
    (fit : Fit (5 + x) ω ((bif back then (List.range w).reverse else List.range w).flatMap p)) (hw : w < G)
    (hG : G ≤ 2 ^ (64 * ω)) : Orders x G Θ pos l ([bif back then 4 else 3, 0, 0, 0, w] :: p 0 ++ step)
      ((bif back then (List.range w).reverse else List.range w).flatMap p) := fun one unit => by
  have start : rows (n := 3) (5 + x) ω (([bif back then 4 else 3, 0, 0, 0, w] :: p 0 ++ step).drop 1) =
      rows _ _ (p 0) := funext fun i => by simp [rows, List.getElem?_append_left, three]
  rw [start, List.drop_left' (l₂ := step) (by simp [three])]
  refine ⟨_, _, den_longPiece_pattern next unit (hw.trans_le hG) hG pos _ back
    (fun _ _ => by cases back <;> rfl) fun _ => rfl, lists_flatLong hw.le (fun i => ?_) back⟩
  split
  · exact lists_rows (by omega) (fun v hv => fit v (List.mem_flatMap_of_mem (by cases back <;> simpa) hv)) (three i).le
  · exact lists_zero (by omega)

/-- The orders for a copy: qubits below `c` are moved by `lo`, the others by `hi`; a measurement in the line number `i`
becomes the gate `code` of the kind `k` with the target `t + i`. -/
@[expose] def copyOrders (inv : Bool) (c lo hi k code t : ℕ) : List (List ℕ) :=
  [[bif inv then 2 else 1, c, lo, hi], [k, code, 0, t], [], [], [0, 0, 0, 1]]

/-- The steps among the given lines, in their order, or inverted and in the reverse order. -/
theorem Orders.copy {c lo hi k code t : ℕ} {f τ : ℕ → ℕ} (inv : Bool) (len : l.length ≤ G) (given : Fit (5 + x) ω l)
    (head : ∀ v ∈ l, v.getD 0 0 < 2 ^ 64) (hc : c < 2 ^ (64 * ω))
    (hf : ∀ q, (q + if q < c then lo else hi) % 2 ^ (64 * ω) = f q % 2 ^ (64 * ω))
    (ht : ∀ i, (l.getD i []).getD 0 0 = 3 → (t + i) % 2 ^ (64 * ω) = τ i % 2 ^ (64 * ω)) :
    let long := (bif inv then l.zipIdx.reverse else l.zipIdx).flatMap fun p => copyLine inv f k code (τ p.2) p.1
    Fit (5 + x) ω long → Orders x G Θ pos l (copyOrders inv c lo hi k code t) long := fun fit one _ => by
  have indexed : l.zipIdx = (List.range l.length).map fun i => (l.getD i [], i) :=
    List.ext_getElem (by simp) fun i _ hi => by simp [show i < l.length by simpa using hi]
  have long : (bif inv then l.zipIdx.reverse else l.zipIdx).flatMap (fun p => copyLine inv f k code (τ p.2) p.1) =
      (bif inv then (List.range l.length).reverse else List.range l.length).flatMap
        fun i => copyLine inv f k code (τ i) (l.getD i []) := by
    cases inv <;> simp only [indexed, Bool.cond_false, Bool.cond_true, ← List.map_reverse, List.flatMap_map]
  have start : rows (n := 3) (5 + x) ω ((copyOrders inv c lo hi k code t).drop 1) = rows _ _ [[k, code, 0, t + 0]] :=
    funext fun i => by fin_cases i <;> rfl
  rw [long] at fit ⊢
  rw [start]
  refine ⟨_, _, den_longPiece_copy (p := fun i => [[k, code, 0, t + i]]) (fun j i s => ?_) pos _ inv
    fun _ _ => by cases inv <;> rfl, lists_flatLong len (fun i => ?_) inv⟩
  · rcases i with _ | i <;> rcases s with _ | _ | _ | _ | s <;> simp [copyOrders, Nat.add_assoc]
  have moves (q : ℕ) : (q + if q < c % 2 ^ (64 * ω) then lo % 2 ^ (64 * ω) else hi % 2 ^ (64 * ω)) % 2 ^ (64 * ω) =
      f q % 2 ^ (64 * ω) := by
    rw [← hf, Nat.mod_eq_of_lt hc]
    split <;> exact Nat.add_mod_mod ..
  have entries := And.intro (entry_cells (ω := ω) [bif inv then 2 else 1, c, lo, hi] (show 1 < 5 + x by omega))
    (And.intro (entry_cells (ω := ω) [bif inv then 2 else 1, c, lo, hi] (show 2 < 5 + x by omega))
      (entry_cells (ω := ω) [bif inv then 2 else 1, c, lo, hi] (show 3 < 5 + x by omega)))
  split
  next lt =>
    have mem : l.getD i [] ∈ l := by simp [lt]
    exact lists_moved inv pos entries (head _ mem) (given _ mem).2
      (fun v hv => fit v (List.mem_flatMap_of_mem (by cases inv <;> simpa) hv)) moves (ht i)
  next ge =>
    have blank : l.getD i [] = [] := by simp [Nat.not_lt.1 ge]
    simp only [rows, blank]
    exact lists_moved (v := []) (t := 0) inv pos entries (by simp) nofun nofun moves nofun

end QL.Expand

