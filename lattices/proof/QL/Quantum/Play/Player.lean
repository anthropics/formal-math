/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Measured
public import Crypto.Lang.Lib.Vec
public import Crypto.Quantum.Gate
public import QLStatement.Base.Machine.Bits
public import QLStatement.Base.Registers.Hiding
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Model.Lawful
import Crypto.Asm.MacroSound
import Crypto.Asm.Lift
import Crypto.Asm.Alloc
import Crypto.Words.Memory
public import PaperDetails.Common.Gates

/-! # A tape of orders is played on new qubits

An order is a gate or a measurement, with the numbers of its qubits in words. A loop loads these numbers into address
registers, so that an order costs the words that it takes and not the number of qubits. -/

public section

namespace QL.Play

open Crypto Crypto.Lang Crypto.Comp Crypto.Asm Asm.Code Asm.Code.Reaches
open Prog (Store awt)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-! ## Orders -/

/-- What is to be done, and to which qubits. -/
structure Order : Type where
  kind : Word
  qubit : Fin 3 → ℕ

/-- The kind of order that applies the gate. -/
@[expose] def gateKind (g : Gate) : Word := .ofNat _ (Gates.number g + 1)

/-- The kind of order that measures. -/
abbrev readKind : Word := 7

/-- The gates of the machine. -/
abbrev sixGates : List Gate := [.x, .h, .s, .t, .cnot, .ccx]

namespace Order

variable (o : Order)

/-- The qubits of a gate are the first ones. -/
@[expose] def on (g : Gate) (j : Fin g.numQubits) : ℕ := o.qubit (j.castLE g.numQubits_le)

/-- The qubits are among the first `k`, and those of a gate are distinct. -/
structure Valid (k : ℕ) : Prop where
  lt : ∀ j, o.qubit j < k
  distinct : ∀ g, o.kind = gateKind g → (o.on g).Injective

/-- The order is carried out, if its kind is that of a gate in `l` or of a measurement. -/
@[expose] def runAmong : List Gate → Comp Θ (List Bool)
  | [] => if o.kind = readKind then .ask .measure (o.qubit 0) fun b : Bool => .done [b] else .done []
  | g :: l => if o.kind = gateKind g then .ask (.gate g) (o.on g) fun _ => .done [] else runAmong l

end Order

/-- The orders one after the other; the result is the list of the outcomes. -/
@[expose] def playing : List Order → Comp Θ (List Bool)
  | [] => .done []
  | o :: l => (o.runAmong sixGates).bind fun y => (playing l).map (y ++ ·)

/-- The order in the four numbers of `ω` words at the address `v`. -/
@[expose] def orderAt (μ : ℕ → Word) (ω v : ℕ) : Order :=
  ⟨μ v, fun j => wordsNum (readWords μ (v + (j + 1) * ω) ω)⟩

/-- The first `n` orders from the address `v` on. -/
@[expose] def ordersAt (μ : ℕ → Word) (ω : ℕ) : (v n : ℕ) → List Order
  | _, 0 => []
  | v, n + 1 => orderAt μ ω v :: ordersAt μ ω (v + 4 * ω) n

private theorem ordersAt_congr {μ μ' : ℕ → Word} {ω v n : ℕ} (pos : 0 < ω)
    (h : ∀ i < n * (4 * ω), μ (v + i) = μ' (v + i)) :
    ordersAt μ ω v n = ordersAt μ' ω v n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul] at h
    refine congrArg₂ _ (congrArg₂ _ (h 0 (by omega)) (funext fun j => congrArg _ (List.map_congr_left fun i hi => ?_)))
      (ih fun i hi => Nat.add_assoc .. ▸ h _ (by omega))
    have inside : (j + 1) * ω ≤ 3 * ω := Nat.mul_le_mul_right _ j.2
    rw [Nat.add_assoc]
    exact h _ (by have := List.mem_range.1 hi; omega)

/-! ## The code

Address registers from `a` on: the place on the tape, its end, the place for the next outcome, three qubits, the number
of qubits, the length of a number. -/

section
variable (d a : ℕ)

/-- The place moves on by a number. -/
@[expose] def hop : Code Empty Empty := (Macro.addA a (.reg (a + 7)) (d + 1) (a + 8)).body

/-- The next number is loaded. -/
@[expose] def fetchOne (j : ℕ) : Code Empty Empty := hop d a ;; atom (.ald (a + 3 + j) (.reg a) (.reg (a + 7)))

/-- An order is read. -/
@[expose] def fetch : Code Empty Empty :=
  atom (.ld d (.reg a)) ;; fetchOne d a 0 ;; fetchOne d a 1 ;; fetchOne d a 2 ;; hop d a

/-- `c` if the kind is `x`, else `c'`. -/
@[expose] def ifKind (x : Word) (c c' : Code Ω Ξ) : Code Ω Ξ :=
  atom (.op .eq (d + 1) (.reg d) (.lit x)) ;; .ite (.zero (d + 1)) c' c

/-- The order is carried out. -/
@[expose] def dispatch : List Gate → Code Ω Ξ
  | [] => ifKind d readKind
      (.measure d (.reg (a + 3)) ;; atom (.st (.reg (a + 2)) (.reg d)) ;; atom (.aadd (a + 2) (.lit 1))) .skip
  | g :: l => ifKind d (gateKind g) (.gate g fun j => .reg (a + 3 + j)) (dispatch l)

/-- For each pair `(i, e)` the register `a + i` is set to `e`. -/
@[expose] def setup (l : List (ℕ × Arith)) : Block := l.flatMap fun x => x.2.toA (a + x.1) d (a + 8)

/-- All orders up to the end of the tape. -/
@[expose] def loop : Code Ω Ξ := whileNot (.eq (.reg a) (.reg (a + 1))) ((fetch d a).lift ;; dispatch d a sixGates)

end

/-! ## The code plays the tape -/

variable {d a k w ω : ℕ} {C : Store} {O : Set ℕ} {p : Prices Ω Ξ}

/-- The registers and the cells `O` for the outcomes. -/
private abbrev room (d a : ℕ) (O : Set ℕ) : WriteSet := ⟨cells (.Ici d) (.Ici a) O, 0⟩

private theorem reaches_hop (len : C.aregs (a + 7) = ω) : Reaches (.addr a (d + 1) (a + 8)) (hop d a) C fun D n =>
    D.aregs a = C.aregs a + ω ∧ n ≤ 4 + ω := by
  refine (Macro.reaches_addA (T := ω) (N := ω) (b := .reg (a + 7)) (by omega) ?_ rfl len (.inl le_rfl) le_rfl).mono
    fun _ _ h =>
    ⟨h.1, h.2.trans ?_⟩
  · rintro r hr ⟨⟩
    simp at hr
  · simp only [Macro.cost, Macro.addSteps, min_self]
    omega

private theorem reaches_fetchOne {j : ℕ} (hj : j < 3) (len : C.aregs (a + 7) = ω)
    (small : wordsNum (readWords C.mem (C.aregs a + ω) ω) ≤ C.aregs (a + 6)) :
    Reaches ⟨cells (.Ici (d + 1)) ({a, a + 3 + j} ∪ .Ici (a + 8)) ∅, 0⟩ (fetchOne d a j) C fun D n =>
      D.aregs a = C.aregs a + ω ∧ D.aregs (a + 3 + j) = wordsNum (readWords C.mem (C.aregs a + ω) ω) ∧
        n ≤ 5 + 2 * ω := by
  refine seq ((reaches_hop len).use (by write_set) fun D n ⟨moved, steps⟩ frame => ?_)
  have mem : D.mem = C.mem := funext fun v => frame.mem v (by simp)
  have kept (i) (lo : 0 < i) (hi : i < 8) : D.aregs (a + i) = C.aregs (a + i) := frame.aregs _ (by simp; omega)
  have len' := (kept 7 (by decide) (by decide)).trans len
  refine .atom ⟨by simp, .inl ⟨a + 6, by simpa [mem, moved, len', kept]⟩⟩ ?_
  simp [mem, moved, len', show a ≠ a + 3 + j by omega]
  omega

private theorem reaches_fetch (len : C.aregs (a + 7) = ω)
    (small : ∀ j, (orderAt C.mem ω (C.aregs a)).qubit j ≤ C.aregs (a + 6)) :
    Reaches ⟨cells (.Ici d) ({a, a + 3, a + 4, a + 5} ∪ .Ici (a + 8)) ∅, 0⟩ (fetch d a) C fun D n =>
      D.aregs a = C.aregs a + 4 * ω ∧ D.regs d = C.mem (C.aregs a) ∧
        (∀ j : Fin 3, D.aregs (a + 3 + j) = (orderAt C.mem ω (C.aregs a)).qubit j) ∧ n ≤ 20 + 7 * ω := by
  have first := small 0
  have second := small 1
  have third := small 2
  simp only [orderAt, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_mul, Nat.zero_mul, Nat.one_mul,
    Nat.two_mul, ← Nat.add_assoc] at first second third
  refine atom_seq (by simp)
    (seq ((reaches_fetchOne (ω := ω) (j := 0) (by decide) (by simpa) (by simpa)).use (by write_set)
    fun D₁ _ ⟨at₁, got₁, steps₁⟩ frame₁ => ?_))
  have mem₁ : D₁.mem = C.mem := funext fun v => frame₁.mem v id
  have kept₁ (i) (lo : 3 < i) (hi : i < 8) : D₁.aregs (a + i) = C.aregs (a + i) := frame₁.aregs _ (by simp; omega)
  simp only [Atom.act, Store.setReg_aregs, Store.setReg_mem] at at₁ got₁
  refine seq ((reaches_fetchOne (ω := ω) (j := 1) (by decide) (by simp [kept₁, len]) (by simpa [mem₁, at₁, kept₁])).use
    (by write_set) fun D₂ _ ⟨at₂, got₂, steps₂⟩ frame₂ => ?_)
  have mem₂ : D₂.mem = C.mem := funext fun v => (frame₂.mem v id).trans (congrFun mem₁ v)
  have kept₂ (i) (lo : 4 < i) (hi : i < 8) : D₂.aregs (a + i) = C.aregs (a + i) :=
    (frame₂.aregs _ (by simp; omega)).trans (kept₁ i (by omega) hi)
  refine seq ((reaches_fetchOne (ω := ω) (j := 2) (by decide) (by simp [kept₂, len])
    (by simpa [mem₂, at₂, at₁, kept₂])).use
    (by write_set) fun D₃ _ ⟨at₃, got₃, steps₃⟩ frame₃ => ?_)
  refine (reaches_hop ((frame₃.aregs _ (by simp)).trans ((kept₂ 7 (by decide) (by decide)).trans len))).use
    (by write_set) fun D₄ _ ⟨at₄, steps₄⟩ frame₄ => ⟨by omega, ?_, ?_, by simp only [Atom.steps]; omega⟩
  · simp [frame₄.regs d, frame₃.regs d, frame₂.regs d, frame₁.regs d]
  · rw [mem₁, at₁] at got₂
    rw [mem₂, at₂, at₁] at got₃
    rintro ⟨_ | _ | _ | _, hj⟩ <;> simp only [orderAt, Nat.add_mul, Nat.zero_mul, Nat.one_mul, ← Nat.add_assoc]
    · exact (frame₄.aregs _ (by simp)).trans ((frame₃.aregs _ (by simp)).trans ((frame₂.aregs _ (by simp)).trans got₁))
    · exact (frame₄.aregs _ (by simp; omega)).trans ((frame₃.aregs _ (by simp; omega)).trans got₂)
    · exact (frame₄.aregs _ (by simp; omega)).trans got₃
    · omega

private theorem exec_setup {T N : ℕ} {v : ℕ → ℕ} {l : List (ℕ × Arith)}
    (h : ∀ x ∈ l, x.1 < 8 ∧ x.2.Evaluates d a T N false C (v x.1)) :
    ∃ D, Exec (setup d a l) (temps d a) T C D N ∧ (∀ x ∈ l, D.aregs (a + x.1) = v x.1) ∧
      ∀ i < 8, C.aregs (a + i) = v i → D.aregs (a + i) = v i := by
  induction l generalizing C with
  | nil => exact ⟨C, .nil, nofun, fun _ _ => id⟩
  | cons x l ih =>
    obtain ⟨⟨low, value⟩, rest⟩ := List.forall_mem_cons.1 h
    obtain ⟨D, first, set⟩ := value.exec_toA (td := d) (Nat.le_add_right ..) (Nat.add_lt_add_left low a)
    have wide := first.enlarge (S' := temps d a) (by write_set)
    obtain ⟨F, later, all, kept⟩ := ih fun y hy => (rest y hy).imp_right (·.congr wide.agree)
    refine ⟨F, wide.append later, List.forall_mem_cons.2 ⟨kept _ low set, all⟩, fun i hi held => kept i hi ?_⟩
    by_cases same : i = x.1
    exacts [same ▸ set, (first.agree.aregs _ (by simp; omega)).trans held]

/-- The outcomes `y` have been written, one a word; of the address registers only the place for them has moved. -/
private structure Wrote (a : ℕ) (C D : Store) (y : List Bool) : Prop where
  mem : D.mem = writeAt C.mem (C.aregs (a + 2)) (y.map bitW)
  place : D.aregs (a + 2) = C.aregs (a + 2) + y.length
  kept : ∀ i ≠ a + 2, D.aregs i = C.aregs i

private theorem runs_ifKind {x : Word} {c c' : Code Ω Ξ} {α : Type} {s : Comp Θ α} {Q}
    (h : ∀ v, Runs Θ p (room d a O) w (if C.regs d = x then c else c') (C.setReg (d + 1) v) s (after 3 Q))
    (up : ∀ y D m n, m ≤ n → Q y D n → Q y D m) : Runs Θ p (room d a O) w (ifKind d x c c') C s Q := by
  refine .atom_seq (by simp) ?_
  by_cases same : C.regs d = x
  · exact .ite_neg (by simp [Op.eval, same])
      ((ite_eq_left same ▸ h _).mono fun _ _ _ e => up _ _ _ _ (by simp; omega) e)
  · exact .ite_pos (by simp [Op.eval, same])
      ((ite_eq_right same ▸ h _).mono fun _ _ _ e => up _ _ _ _ (by simp; omega) e)

private theorem runs_dispatch {o : Order} (valid : o.Valid w) (l : List Gate) (kind : C.regs d = o.kind)
    (qubit : ∀ j : Fin 3, C.aregs (a + 3 + j) = o.qubit j) (free : C.aregs (a + 2) ∈ O) :
    Runs Θ p (room d a O) w (dispatch d a l) C (o.runAmong l) fun y D n =>
      Wrote a C D y ∧ y.length ≤ 1 ∧ n ≤ 3 * l.length + 6 := by
  induction l generalizing C with
  | nil =>
    refine runs_ifKind (fun v => ?_) fun _ _ _ _ le e => ⟨e.1, e.2.1, le.trans e.2.2⟩
    rw [kind, Order.runAmong]
    split
    · refine .seq (k := fun b : Bool => .done [b]) (.measure (by exact qubit 0) (valid.lt 0) (by simp) fun b => ?_)
      refine .atom_seq (by simpa) (.atom (by simp) ⟨⟨?_, by simp, fun i hi => by simp [hi]⟩, le_rfl, by simp⟩)
      cases b <;> simp [bitW, Store.write]
    · exact .skip ⟨⟨by simp, rfl, fun _ _ => rfl⟩, by simp, by simp⟩
  | cons g l ih =>
    refine runs_ifKind (fun v => ?_) fun _ _ _ _ le e => ⟨e.1, e.2.1, le.trans e.2.2⟩
    rw [kind, Order.runAmong]
    split
    · next same =>
      refine .map (f := fun _ : Unit => ([] : List Bool))
        (.gate (q := o.on g) (fun j => by exact qubit (j.castLE g.numQubits_le))
        (fun _ => valid.lt _) (valid.distinct g same) ⟨⟨by simp, rfl, fun _ _ => rfl⟩, by simp, by simp⟩)
    · exact (ih (C := C.setReg (d + 1) v) (by simpa) qubit free).mono fun _ _ _ ⟨wrote, few, steps⟩ =>
        ⟨⟨wrote.mem, wrote.place, wrote.kept⟩, few, by simp only [List.length_cons]; omega⟩

private theorem runs_loop {n : ℕ} (wide : k ≤ w) (pos : 0 < ω) (ends : C.aregs (a + 1) = C.aregs a + n * (4 * ω))
    (bound : C.aregs (a + 6) = k) (len : C.aregs (a + 7) = ω) (valid : ∀ o ∈ ordersAt C.mem ω (C.aregs a) n, o.Valid k)
    (free : ∀ i < n, C.aregs (a + 2) + i ∈ O) (apart : ∀ i < n * (4 * ω), C.aregs a + i ∉ O) :
    Runs Θ p (room d a O) w (loop d a) C (playing (ordersAt C.mem ω (C.aregs a) n)) fun y D m =>
      D.mem = writeAt C.mem (C.aregs (a + 2)) (y.map bitW) ∧ y.length ≤ n ∧ m ≤ n * (46 + 7 * ω) + 1 := by
  induction n generalizing C with
  | zero => exact .loop_exit (by simpa using ends.symm) ⟨by simp, le_rfl, by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul] at ends apart
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 valid
    refine .whileNot_body (by simp; omega) ?_
    obtain ⟨D, _, run, moved, kind, qubit, steps⟩ := reaches_fetch (d := d) len fun j => (first.lt j).le.trans bound.ge
    have mem : D.mem = C.mem := funext fun v => run.agree.mem v id
    have kept (i) (hi : i = 1 ∨ i = 2 ∨ i = 6 ∨ i = 7) : D.aregs (a + i) = C.aregs (a + i) :=
      run.agree.aregs _ (by simp; omega)
    have place := kept 2 (by decide)
    refine .seq_pure (run.runs (by write_set) ((runs_dispatch ⟨fun j => (first.lt j).trans_le wide, first.distinct⟩
      sixGates kind qubit (place ▸ free 0 n.succ_pos)).frame.mono ?_))
    rintro y F m ⟨⟨wrote, few, steps'⟩, frame⟩
    have here : F.aregs a = C.aregs a + 4 * ω := (wrote.kept a (by omega)).trans moved
    have same : ordersAt F.mem ω (F.aregs a) n = ordersAt C.mem ω (C.aregs a + 4 * ω) n :=
      here ▸ ordersAt_congr pos fun i hi =>
        (frame.mem _ (by simpa [here, Nat.add_assoc] using apart (4 * ω + i) (by omega))).trans (congrFun mem _)
    have later (i) (hi : i = 1 ∨ i = 6 ∨ i = 7) : F.aregs (a + i) = C.aregs (a + i) :=
      (wrote.kept _ (by omega)).trans (kept i (by omega))
    rw [← same] at rest ⊢
    refine .map ((ih (C := F) (by rw [later 1 (by decide), here]; omega) ((later 6 (by decide)).trans bound)
      ((later 7 (by decide)).trans len) rest (fun i hi => ?_) fun i hi => ?_).mono ?_)
    · rw [wrote.place, place, Nat.add_assoc]
      exact free _ (by omega)
    · rw [here, Nat.add_assoc]
      exact apart _ (by omega)
    · rintro y' G m' ⟨written, few', steps''⟩
      refine ⟨?_, by rw [List.length_append]; omega, ?_⟩
      · rw [written, wrote.mem, wrote.place, mem, place, List.map_append, ← writeAt_append, List.length_map]
      · simp only [Nat.succ_mul, Test.size, List.length_cons, List.length_nil] at *
        omega

/-! ## The tape as a variable -/

/-- Four numbers of `ω` words. -/
abbrev order (ω : ℕ) : Shape := .vec 4 (.vec ω .one)

/-- The order that four numbers spell. -/
@[expose] def orderOf (c : Fin 4 → Fin ω → Word) : Order :=
  ⟨.ofNat _ (natOfWords (c 0)), fun j => natOfWords (c j.succ)⟩

private theorem ordersAt_eq (pos : 0 < ω) (μ : ℕ → Word) (n v : ℕ) :
    ordersAt μ ω v n = List.ofFn fun i => orderOf ((Shape.vec n (order ω)).read μ v i) := by
  have number (u : ℕ) : natOfWords (fun j : Fin ω => μ (u + j)) = wordsNum (readWords μ u ω) :=
    congrArg wordsNum (List.ext_getElem (by simp) fun j _ _ => by simp [readWords])
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [ordersAt, ih, List.ofFn_succ]
    simp only [orderOf, orderAt, Shape.read, Shape.size, Nat.mul_one, number, Fin.val_succ, Fin.val_zero, Nat.zero_mul,
      Nat.add_zero, Nat.succ_mul (m := 4 * ω), Nat.add_assoc, Nat.add_comm (4 * ω)]
    obtain ⟨ω, rfl⟩ := Nat.exists_eq_add_one.2 pos
    simp only [← number, Nat.add_assoc]
    congr 2
    refine BitVec.eq_of_toNat_eq ?_
    rw [natOfWords_succ]
    simpa using (Nat.mod_eq_of_lt (μ v).isLt).symm

variable {l : List Order} (valid : ∀ o ∈ l, o.Valid k)
include valid

private theorem behaves_playing : (playing (Θ := Θ) l).Behaves k False 0 0 := by
  have one {o : Order} (valid : o.Valid k) (gates) : (o.runAmong (Θ := Θ) gates).Behaves k False 0 0 := by
    induction gates with
    | nil =>
      rw [Order.runAmong]
      split
      exacts [.measure (valid.lt 0) fun _ => .done, .done]
    | cons g _ ih =>
      rw [Order.runAmong]
      split
      exacts [.gate (fun _ => valid.lt _) (valid.distinct g ‹_›) .done, ih]
  induction l with
  | nil => exact .done
  | cons o l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 valid
    exact (one first _).bind fun _ => (ih rest).map _

/-- Only the names of the first `k` qubits matter. -/
private theorem rename_playing {ρ σ : ℕ → ℕ} (same : ∀ j < k, ρ j = σ j) :
    rename ρ (playing (Θ := Θ) l) = rename σ (playing l) := by
  have one {o : Order} (valid : o.Valid k) (gates) :
      rename ρ (o.runAmong (Θ := Θ) gates) = rename σ (o.runAmong gates) := by
    induction gates <;> rw [Order.runAmong] <;> split <;> simp [renameQuery, Order.on, same _ (valid.lt _), *]
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 valid
    simp only [playing, rename_bind, rename_map, one first, ih rest]

omit valid

/-- No wires, in a scope in which new ones may be taken. -/
abbrev unwired : List Shape := [.vec 0 .one]

section
variable {R W : Ctx} {P B : ℕ} (tape : Var W (.data (.vec P (order ω)))) (outs : Var W (.vec B)) (zk : Sz R W k)
  (zω : Sz R W ω) (zl : Sz R W (P * (4 * ω)))

/-- The orders on the tape. -/
@[expose] def ordersOn (w : W.Val) : List Order := List.ofFn fun i => orderOf (tape.get w i)

/-- The outcomes are written at the start of `outs`, one a word. -/
@[expose] def noted (w : W.Val) (y : List Bool) : W.Val :=
  outs.set w (splice 0 (outs.get w) fun i : Fin y.length => bitW y[i])

/-- What the registers are set to. -/
@[expose] def operands (E : Env) : List (ℕ × Arith) :=
  [(0, .ofAOp (tape.loc E.W).base), (1, .mkAdd (.ofAOp (tape.loc E.W).base) (zl.e.erase E)),
    (2, .ofAOp (outs.loc E.W).base), (6, zk.e.erase E), (7, zω.e.erase E)]

/-- The tape is played on `k` new qubits. -/
@[expose] def playCode (E : Env) : Code Ω Ξ :=
  (setup E.nd E.na (operands tape outs zk zω zl E)).andThen (alloc (.reg (E.na + 6)) (loop E.nd E.na))

/-- The largest number that is handled for the sizes. -/
@[expose, static] def playPeak : ℕ := max zk.e.peak (max zω.e.peak zl.e.peak)

/-- The largest operand of arithmetic on addresses. -/
@[expose, static] def playAddend : ℕ := max (zk.e.addend false) (max (zω.e.addend false) (zl.e.addend true))

/-- The steps for the tape. -/
@[expose] def playCost (E : Env) (A : Bounds) : ℕ :=
  (setup E.nd E.na (operands tape outs zk zω zl E)).cost (A.upTo (playPeak zk zω zl)) (playAddend zk zω zl) +
    (allocCost k + (P * (46 + 7 * ω) + 1))

/-- The operations for the tape. -/
@[expose, static] def playWork : Work ℕ :=
  .block (2 * (4 + zk.e.ops + zω.e.ops + zl.e.ops)) false (playAddend zk zω zl) + .copyFree (1 + k + P * (2 + ω))

variable {tape outs zk zω zl} {E : Env} {A : Bounds} {n wd : ℕ} {r : R.Val} {w : W.Val}

private theorem playCost_le {T stack anc : ℕ} (within : A.Within T stack anc) (peak : playPeak zk zω zl ≤ T) :
    playCost tape outs zk zω zl E A ≤ (playWork zk zω zl).steps T := by
  have short : (setup E.nd E.na (operands tape outs zk zω zl E)).length ≤ 2 * (4 + zk.e.ops + zω.e.ops + zl.e.ops) := by
    have length (e : Arith) (t) := (e.small_gen.toA t E.nd (E.na + 8)).length
    have size {m} (z : Sz R W m) := z.e.size_erase (E := E)
    have sum := Arith.size_mkAdd (x := .ofAOp (tape.loc E.W).base) (y := zl.e.erase E)
    simp only [setup, operands, List.flatMap_cons, List.flatMap_nil, List.length_append, List.length_nil]
    grw [length, length, length, length, length, sum, size, size, size, Arith.size_ofAOp, Arith.size_ofAOp]
    omega
  have orders : P * (46 + 7 * ω) ≤ P * (2 + ω) * 30 := Nat.mul_assoc .. ▸ Nat.mul_le_mul_left _ (by omega)
  have := Nat.log2_le_self k
  rw [playWork, Work.steps_add, Work.steps_copyFree]
  refine Nat.add_le_add (Block.cost_le_copying _ (within.upTo_le peak) short _) ?_
  simp only [allocCost, awt, Prog.wt_eq_log2, words_eq]
  omega

private theorem runs_play (h : E.Models C n A wd unwired r w) (pos : 0 < k) (word : 0 < ω) (long : P ≤ B)
    (apart : tape.ix ≠ outs.ix) (valid : ∀ o ∈ ordersOn tape w, o.Valid k) :
    (playCode tape outs zk zω zl E).Runs Θ p ⟨E.writes C n W, ⊤⟩ wd C
      (place (window C unwired E.Q) (numQubits unwired) wd
        ((withQubits k (playing (ordersOn tape w))).map (noted outs w)))
      fun w' D m => W.Holds E.W D w' ∧ m ≤ playCost tape outs zk zω zl E A := by
  obtain ⟨t, tapeAt, -⟩ := h.keptW.laid.mem tape
  have cell (j) : site E.W C tape.ix j = .inl (.mem, (tape.loc E.W).base.eval C.aregs + j) := by
    unfold site
    rw [← Var.loc, tapeAt]
    rfl
  have size : W.sizeAt tape.ix = P * (4 * ω) := by simp [tape.sizeAt_ix]
  have ends {s peak} (v : Var W (.data s)) (ne : s ≠ .one) : (v.loc E.W).base.eval C.aregs + s.size ≤ A.upTo peak := by
    obtain ⟨b, e, le⟩ := h.keptW.laid.mem v ne
    exact e ▸ le.trans Bounds.within_upTo.mem
  have read : (Shape.vec P (order ω)).read C.mem ((tape.loc E.W).base.eval C.aregs) = tape.get w :=
    Shape.ext_flat 0 fun j hj => (Shape.flat_read hj).trans (BitVec.eq_of_toNat_eq (by
      simpa [cell, Spot.get, Cell.get, Kind.flat] using
        (h.holdsW tape.ix j (by simpa [size] using hj)).trans (tape.flat_get w j).symm))
  obtain ⟨D, run, set, -⟩ := exec_setup (d := E.nd) (a := E.na) (C := C) (l := operands tape outs zk zω zl E)
    (T := A.upTo (playPeak zk zω zl)) (N := playAddend zk zω zl)
    (v := fun | 0 => (tape.loc E.W).base.eval C.aregs | 1 => (tape.loc E.W).base.eval C.aregs + P * (4 * ω)
              | 2 => (outs.loc E.W).base.eval C.aregs | 6 => k | _ => ω) <| by
    have first := ends (peak := playPeak zk zω zl) tape nofun
    have second := ends (peak := playPeak zk zω zl) outs nofun
    have base {κ T N} (v : Var W κ) := Arith.Evaluates.base (C := C) (T := T) (N := N) (b := (v.loc E.W).base)
      ((Loc.Stable.getD h.keptW.stable v.ix).memBase.mono Env.temps_subset_writes)
    have number {m T N c} (z : Sz R W m) (peak : z.e.peak ≤ T) (addend : z.e.addend c ≤ N) :=
      (z.evaluates h Bounds.within_upTo (peak.trans Bounds.le_upTo) c).mono (hN := addend)
    simp only [Shape.size, Nat.mul_one, playPeak] at first second
    simp only [operands, List.forall_mem_cons, playPeak, playAddend]
    exact ⟨⟨by decide, base tape (.inl (by omega))⟩, ⟨by decide, ((base (N := 0) tape (.inl (by omega))).add
        (number zl (by omega) le_rfl) (.inl (by omega))).mono le_rfl le_rfl le_rfl (by omega)⟩,
      ⟨by decide, base outs (.inl (by omega))⟩, ⟨by decide, number zk (by omega) (by omega)⟩,
      ⟨by decide, number zω (by omega) (by omega)⟩, nofun⟩
  simp only [operands, List.forall_mem_cons, Nat.add_zero] at set
  obtain ⟨here, last, place, bound, width, -⟩ := set
  have mem : D.mem = C.mem := funext fun v => run.agree.mem v id
  let O := {v | ∃ i < B, v = (outs.loc E.W).base.eval C.aregs + i}
  have inside : room E.nd E.na O ≤ ⟨E.writes C n W, ⊤⟩ :=
    ⟨fun | (.data, _), hx | (.addr, _), hx => Env.temps_subset_writes hx
         | (.mem, _), ⟨i, hi, e⟩ => e ▸ h.covers_vec (hosted := ⊤) outs le_rfl i hi, bot_le⟩
  have orders : ordersAt D.mem ω (D.aregs E.na) P = ordersOn tape w := by rw [ordersAt_eq word, mem, here, read]; rfl
  have loop := runs_loop (Θ := Θ) (p := p) (d := E.nd) (O := O) (Nat.le_add_right k wd) word (here ▸ last) bound width
    (orders ▸ valid) (fun i hi => ⟨i, by omega, place ▸ rfl⟩) fun i hi ⟨i', hi', e⟩ =>
      apart (h.injW _ i (size ▸ hi) _ i' (by simpa [outs.sizeAt_ix]) (by rw [cell, h.site_vec, ← e, here])).1
  rw [Comp.place, rename_map]
  refine run.runs temps_le fun j hj => .map ((Runs.alloc pos (by exact bound)
    (N := ⟨E.writes C n W, ⊤⟩) (.inr (.inr rfl)) le_rfl le_top ((orders ▸ loop).use inside ?_)).congr ?_)
  · rw [rename_withQubits]
    exact congrArg _ (rename_playing valid fun j hj => by simp [placement, exchange, hj, Nat.add_comm])
  · rintro y F m ⟨written, few, steps⟩ frame
    obtain ⟨agree, holds⟩ := h.write_vec outs (few.trans long) fun i : Fin y.length => bitW y[i]
    refine ⟨((h.step agree holds).scratch (D := F.setAddr 0 0)
      ⟨fun x hx => (frame.regs x hx).trans (run.agree.regs x hx), fun x hx =>
        (Function.update_of_ne (fun e => hx (.inr e)) ..).trans ((frame.aregs x fun e => hx (.inl e)).trans
          (run.agree.aregs x fun e => hx (.inl e))), fun x _ => congrFun (written.trans ?_) x⟩).holdsW,
      by rw [playCost]; omega⟩
    rw [mem, place]
    exact congrArg _ (List.ext_getElem (by simp) fun _ _ _ => by simp)

variable (tape outs zk zω zl) (S : Stmt Θ R W unwired) (pos : 0 < k) (word : 0 < ω) (long : P ≤ B)
  (apart : tape.ix ≠ outs.ix) (valid : ∀ r w, ∃ w', ⟦S⟧ r w = .done w' ∧ ∀ o ∈ ordersOn tape w', o.Valid k)

/-- `S` writes the tape, which is then played on `k` new qubits. -/
@[expose] def play : Stmt Θ R W unwired := .prim
  { code E := S.code E ;; playCode tape outs zk zω zl E
    den := .mk fun r w => (⟦S⟧ r w).bind fun w' => (withQubits k (playing (ordersOn tape w'))).map (noted outs w')
    cost E A p := playCost tape outs zk zω zl E A + S.cost p E A
    calls := S.calls
    stack := S.stack
    hosted := ⊤
    ancillas := max k S.ancillas
    realizes E A p wd C r w h := by
      obtain ⟨w', written, good⟩ := valid r w
      have first := S.realizes.runs (p := p) h (M := ⟨E.writes C S.stack W, ⊤⟩) ⟨le_rfl, le_top⟩
      rw [written] at first
      rw [Erased.out_mk, written]
      refine .seq_pure (first.at_result.mono fun _ D j ⟨models, same, steps⟩ => ?_)
      exact (h.seen same (runs_play models pos word long apart good)).mono fun _ _ _ e =>
        ⟨e.1, (Nat.add_le_add steps e.2).trans_eq (Nat.add_comm ..)⟩
    behaves r w := by
      obtain ⟨w', written, good⟩ := valid r w
      rw [Erased.out_mk, written, ITree.done_bind, ← withFresh_zero]
      exact ((Behaves.withFresh (w := 0) (behaves_playing good)).map _).mono (fun _ => Nat.zero_le _) le_sup_left nofun
    avoids E := by simp [playCode, Code.alloc, loop, dispatch, ifKind, S.handsNone_code]
    work := .cast (playWork zk zω zl) + S.work
    peak := max (playPeak zk zω zl) S.peak
    cost_le _ _ _ _ wires within peak := by
      exact Work.cast_add_le (playCost_le within (le_of_max_le_left peak))
        (S.cost_le wires (within.mono le_rfl le_sup_right) (le_of_max_le_right peak)) }

theorem den_play (r w) : ⟦play tape outs zk zω zl S pos word long apart valid⟧ r w =
    (⟦S⟧ r w).bind fun w' => (withQubits k (playing (ordersOn tape w'))).map (noted outs w') := by
  simp only [play, Stmt.den_prim, Erased.out_mk]

variable {tape outs zk zω zl S pos word long apart valid}

theorem takes_play {t o c v v' : ℕ} (h : S.Takes t o c)
    (side : (playWork zk zω zl).Within v v' ∧ playPeak zk zω zl ≤ t) :
    (play tape outs zk zω zl S pos word long apart valid).Takes t (v + o) (v' + c) :=
  have qubits : k ≤ (playWork zk zω zl).ops := by simp only [playWork, Work.add_ops, Work.copyFree_ops]; omega
  ⟨⟨Stmt.Takes.add_le_cast side.1.1 h.ops, le_add_left h.calls, max_le side.2 h.peak, le_add_left h.stack,
    max_le (le_add_right (qubits.trans side.1.1)) (le_add_left h.ancillas)⟩, Stmt.Takes.add_le_cast side.1.2 h.copies⟩

end

end QL.Play
