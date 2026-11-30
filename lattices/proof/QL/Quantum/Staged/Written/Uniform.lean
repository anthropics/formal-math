/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Applied
import Batteries.Data.BitVec.Lemmas
public import QL.Close.Long.Hosted
import QL.Quantum.Listing.Trusted.Given
import QL.Quantum.Stages.Rules.Mat
public import QL.Quantum.Listing.Written.Gates
import QL.Comb.Fun
import QL.Comb.List.Blocks
public import QL.Quantum.Staged.LongRules.Uniform
public import QL.Quantum.Staged.Long.CStg
import QL.Quantum.Staged.Long.Cells
import QL.Comb.Digits

/-! # Uniform circuits are written out: one program writes the gates that carry out the stages -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree Common

/-! ## Lists that are computed member by member -/

theorem Common.InTurn.mono {P : Prog Empty Empty} {T T' : ℝ} {s l} (h : InTurn P T s l) (le : T ≤ T') :
    InTurn P T' s l := by
  induction h with
  | stop last => exact .stop (last.mono le le fun _ same => same)
  | next run short _ ih => exact .next (run.mono le le fun _ same => same) (short.trans le) ih

/-- In `t` steps the program `c` computes `result` from `note`, which has size at most `b`. -/
private structure Turn (c : BinaryTree) (t b : ℕ) : Type where
  (note result : BinaryTree)
  eval : Eval c note result t
  note_le : note.size ≤ b
  result_le : result.size ≤ t + 1

/-- One program that is given `x i` computes the members one after the other. -/
theorem Streams.exists_lists {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {sz : ι → ℕ}
    {l : ∀ i, List (β i)} (h : Streams (Tape.shown x sz) l) (hx : PBd (Tape.bare sz) fun i => leafCount (x i)) :
    ∃ᵈ (s : Tape.Source) (a : ℕ × ℕ), ∀ i,
      InTurn s.det (Machine.roundsAt a (sz i)) (enc ((), x i)) ((l i).map enc) := by
  obtain ⟨c, t, ht, emits⟩ := h.emits
  let Round := Σ i, Turn c (t i) (t i + leafCount (x i) + 1)
  have time {Γ : Round → BinaryTree} : PBd ⟨Round, Γ, fun r => sz r.1⟩ fun r => t r.1 :=
    ht.via (Γ := ⟨Round, Γ, fun r => sz r.1⟩) (·.1) .sz
  have round : Poly (Tape.shown (fun r : Round => r.2.note) fun r => sz r.1) fun r => r.2.result :=
    ⟨⟨c, _, time, (·.2.eval)⟩, (time.add (.const 1)).of_le (·.2.result_le)⟩
  obtain ⟨s, C, run⟩ := round.exists_dtime_rounds
    (((time.add (hx.via (fun r : Round => r.1) .sz)).add (.const 1)).of_le (·.2.note_le))
  obtain ⟨a, more⟩ := ((PBd.sz.roundsAt C).max ((PBd.const 2).mul ht)).exists_roundsAt
  refine ⟨s, a, fun i => ?_⟩
  have time := Nat.cast_le (α := ℝ).2 (le_of_max_le_left (more i))
  have slower {m y : BinaryTree}
      (run : DeterministicTime s.det m (Machine.roundsAt C (sz i)) (· = y)) :=
    run.mono time time fun _ same => same
  have lists {m l} (h : Emits c (t i) m l) (small : m.size ≤ t i + leafCount (x i) + 1) :
      InTurn s.det (Machine.roundsAt a (sz i)) m l := by
    induction h with
    | stop last => exact .stop (slower (run ⟨i, _, nil, last, small, Nat.le_add_left ..⟩))
    | @next _ _ m' _ step short _ ih =>
      have note : bitSize m' + 1 = 2 * m'.size := length_bitsOf m'
      have room : 2 * t i ≤ Machine.roundsAt a (sz i) := le_of_max_le_right (more i)
      rw [size_cons] at short
      exact .next (slower (run ⟨i, _, _ ⫶ _, step, small, short.trans (Nat.le_succ _)⟩))
        (Nat.cast_le.2 (by omega)) (ih (by omega))
  exact lists (emits i) (by change 1 + leafCount (x i) ≤ _; omega)

/-- The numbers of qubits are computed, and the operations one after the other. -/
structure Common.QuantumCircuit.Listed (Γ : Ctx) {𝒢 : GateSet} (C : Γ.ι → Common.QuantumCircuit 𝒢.Gate) : Prop where
  qubits : Poly Γ fun i => ((C i).inputQubits, (C i).outputQubits, (C i).otherQubits)
  steps : Streams Γ fun i => (C i).steps

private theorem Poly.gate_probed {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {γ : ∀ i, Gate (ι i)} (h : Poly Γ γ) :
    Poly Γ fun i => (γ i).probed :=
  have view {i} (γ : Gate (ι i)) : γ.view.elim (fun _ => []) (Sum.elim (fun _ => []) (Sum.elim
      (fun x => if x.2.2.2 = [] then x.2.2.1 else []) fun _ => [])) = γ.probed := by
    rcases γ with _ | _ | ⟨_, _, _, _ | _⟩ | _ <;> rfl
  (sum_elim h.gate_view nil (by poly)).congr fun i => view (γ i)

private theorem Gate.Within.length_probed {ι : Type} {γ : Gate ι} {B : ℕ} (h : γ.Within B) : γ.probed.length ≤ B := by
  rcases γ with _ | _ | ⟨_, _, _, _ | _⟩ | _ <;> simp_all [probed, Within, Fits]

/-! ## The cells are numbered -/

/-- The work cells follow the input register; then come the local cells and the trash. -/
private def Site.number (n b : ℕ) (s : Site) : ℕ :=
  (1 + (if s.1.1 = .work then 0 else if s.1.1 = .loc then n else 2 * n) + s.1.2) * b + s.2

private derive_poly Site.number

/-- The input register and the cells. -/
abbrev Wires (n b : ℕ) : Type := Fin b ⊕ Cells n b

section
variable {n b o A : ℕ}

private theorem number_lt (w : Cells n b) : Site.number n b w.1 < b + n * 3 * b := by
  obtain ⟨⟨⟨z, c⟩, k⟩, hc, hk⟩ := w
  have bound {r : ℕ} (hr : r ≤ n * 3) : r * b + k < b + n * 3 * b := by
    nlinarith [Nat.mul_le_mul_right b hr]
  change c < n at hc
  exact bound (by dsimp only; split_ifs <;> omega)

private theorem le_number (s : Site) : b ≤ Site.number n b s :=
  (Nat.le_mul_of_pos_left _ (by split_ifs <;> omega)).trans (Nat.le_add_right ..)

/-- The qubit of a wire. -/
def Wires.qubit (o A : ℕ) : Wires n b → Fin (b + o + (n * 3 * b + A)) :=
  Sum.elim (fun k => ⟨k, by omega⟩) fun w => ⟨Site.number n b w.1, (number_lt w).trans_le (by omega)⟩

/-- The last qubits. -/
private def Wires.spare (n b o A : ℕ) : List (Fin (b + o + (n * 3 * b + A))) :=
  (List.finRange A).map fun j : Fin A => ⟨b + o + (n * 3 * b + j.1), by omega⟩

private theorem number_injective {w w' : Cells n b} (e : Site.number n b w.1 = Site.number n b w'.1) : w = w' := by
  obtain ⟨⟨⟨z, c⟩, k⟩, hc, hk⟩ := w
  obtain ⟨⟨⟨z', c'⟩, k'⟩, hc', hk'⟩ := w'
  obtain ⟨row, rfl⟩ := Nat.eq_of_mul_add_eq hk hk' (by simpa only [Site.number, mul_comm b] using e)
  obtain ⟨rfl, rfl⟩ : z = z' ∧ c = c' := by cases z <;> cases z' <;> simp at row ⊢ <;> grind
  rfl

theorem Wires.qubit_injective : (Wires.qubit (n := n) (b := b) o A).Injective := by
  rintro (k | w) (k' | w') e <;> replace e := congrArg Fin.val e
  · exact congrArg _ (Fin.ext e)
  · exact absurd (e.trans_ge (le_number _)) k.2.not_ge
  · exact absurd (e.symm.trans_ge (le_number _)) k'.2.not_ge
  · exact congrArg _ (number_injective e)

theorem Wires.keeps_qubit : Lined.Keeps (Wires.qubit (n := n) (b := b) o A) := .of fun d _ _ step => by
  cases step with
  | inl step => exact step
  | @inr w w' step =>
    change Site.number n b w'.1 = Site.number n b w.1 + d
    rw [Site.number, Site.number, step.1, show w'.1.2 = w.1.2 + d from step.2, ← Nat.add_assoc]

private theorem qubit_not_mem (w : Wires n b) : w.qubit o A ∉ Wires.spare n b o A := fun h => by
  obtain ⟨j, -, e⟩ := List.mem_map.1 h
  obtain k | w := w
  · have : b + o + (n * 3 * b + j) = k := congrArg Fin.val e
    omega
  · have := number_lt w
    have : b + o + (n * 3 * b + j) = Site.number n b w.1 := congrArg Fin.val e
    omega

private theorem qubit_succ : Fin.castLE (Nat.le_succ _) ∘ Wires.qubit o A = Wires.qubit (n := n) (b := b) o (A + 1) :=
  funext fun w => by cases w <;> rfl

variable (pos : 0 < n) (c : BinaryTree) (fuel : ℕ) {𝒢 : GateSet} {word : 𝒢.Wording}

/-- The program `c` fills the local cell from the input register. -/
private def Wires.load : Gate (Wires n b) :=
  .xor c fuel ((List.finRange b).map .inl) ((List.finRange b).map fun k : Fin b => .inr ⟨((.loc, 0), k), pos, k.2⟩)

/-- The local cell is filled from the input register, the gates `D` act on the cells, and the local cell is erased. -/
def Wires.framed (D : Circ (Cells n b)) : Circ (Wires n b) := load pos c fuel :: D.on .inr ++ [load pos c fuel]

/-- The gates that replace a gate; the words borrow the last qubit. -/
private noncomputable abbrev Wires.write (word : 𝒢.Wording) (o A : ℕ) :
    Gate (Wires n b) → List (Placed (b + o + (n * 3 * b + (A + 1))) 𝒢.Gate) :=
  word.write (Nat.lt_succ_self _) (Wires.qubit o A) (Wires.spare n b o A)

/-- The wires on which measurements are marked, if `m` says that they are carried out. -/
private def Wires.kept (m : Bool) (w : Wires n b) : Bool := m && w.elim (fun _ => false) (·.1.kept)

/-- The operations that replace a gate. -/
private noncomputable abbrev Wires.operations (word : 𝒢.Wording) (o A : ℕ) (m : Bool) :
    Gate (Wires n b) → List (Placed (b + o + (n * 3 * b + (A + 1))) 𝒢.Gate ⊕ Fin (b + o + (n * 3 * b + (A + 1)))) :=
  Gate.operations (Wires.qubit o (A + 1)) (Wires.write word o A) (Wires.kept m ·)

/-- The gates, written out; the output register has `o` qubits. -/
private noncomputable abbrev Wires.circuit (word : 𝒢.Wording) (o A : ℕ) (m : Bool) (D : Circ (Wires n b)) :
    Common.QuantumCircuit 𝒢.Gate := ⟨b, o, n * 3 * b + (A + 1), D.flatMap (Wires.operations word o A m)⟩

variable {pos c fuel} {D : Circ (Cells n b)} {m : Bool}

private theorem steps_circuit {D : Circ (Wires n b)} :
    (Wires.circuit word o A false D).steps = (D.flatMap (Wires.write word o A)).map .inl := by
  rw [List.map_flatMap]
  exact List.flatMap_congr fun _ _ => by simp [Gate.operations, Wires.kept]

private theorem gates_circuit {D : Circ (Wires n b)} :
    (Wires.circuit word o A false D).gates = D.flatMap (Wires.write word o A) :=
  (congrArg (List.filterMap _) steps_circuit).trans ((List.filterMap_map ..).trans (List.filterMap_some ..))

private theorem mem_operations {γ : Gate (Wires n b)} {s} : s ∈ Wires.operations word o A m γ ↔
    (∃ g ∈ Wires.write word o A γ, .inl g = s) ∨ ∃ w, (w ∈ γ.probed ∧ w.kept m) ∧ .inr (w.qubit o (A + 1)) = s := by
  simp [Gate.operations]

private theorem plain_load : ∀ w ∈ (Wires.load (b := b) pos c fuel).probed, ¬w.kept m := fun w hw kept => by
  obtain ⟨k, rfl | rfl⟩ : ∃ k : Fin b, w = .inl k ∨ w = .inr ⟨((.loc, 0), k), pos, k.2⟩ := by
    simpa [Wires.load, Gate.wires, exists_or, eq_comm] using Gate.probed_subset_wires _ hw
  all_goals simp [Wires.kept, Site.kept] at kept

private theorem reads_load : ∀ γ ∈ Wires.load pos c fuel :: D.on .inr, ∀ k, .inl k ∉ γ.targets := by
  refine List.forall_mem_cons.2 ⟨by simp [Wires.load, Gate.targets], List.forall_mem_map.2 fun γ _ => ?_⟩
  cases γ <;> simp [Gate.map, Gate.targets]

theorem Wires.reads_framed : ∀ γ ∈ framed pos c fuel D, ∀ k, .inl k ∉ γ.targets :=
  List.forall_mem_append.2 ⟨reads_load, List.forall_mem_singleton.2 (reads_load (D := []) _ (.head _))⟩

theorem Wires.length_framed : (framed pos c fuel D).length = D.length + 2 := by simp [framed, Circ.on]

private theorem spares_load (h : D.Pairwise (Gate.Spares (·.1.kept))) :
    (Wires.load pos c fuel :: D.on .inr).Pairwise (Gate.Spares (Wires.kept m ·)) := by
  refine .cons (fun _ _ w hw kept => (plain_load w hw kept).elim) (List.pairwise_map.2 (h.imp fun h w hw kept => ?_))
  obtain ⟨w, read, rfl⟩ := List.mem_map.1 (Gate.probed_map .. ▸ hw)
  simpa [Gate.targets_map] using h w read (by simpa using (Bool.and_eq_true_iff.1 kept).2)

/-- A cell wire that is in use after the input has been copied is in use in the circuit on the cells. -/
private theorem mem_inUse_load {u : ℕ} {w : Cells n b}
    (early : .inr w ∈ Circ.wires ((Wires.load pos c fuel :: D.on .inr).take (u + 1)))
    (late : .inr w ∈ Circ.wires ((Wires.load pos c fuel :: D.on .inr).drop u)) :
    w.1 ∈ (D.on Subtype.val).inUse (Site.cell (.loc, 0) b) ∅ (u - 1) := by
  have site {l : Circ (Cells n b)} (h : Sum.inr (α := Fin b) w ∈ (l.on .inr).wires) :
      w.1 ∈ (l.on Subtype.val).wires := by
    simp only [Circ.wires_on, List.mem_map] at h ⊢
    obtain ⟨_, mem, ⟨⟩⟩ := h
    exact ⟨w, mem, rfl⟩
  rw [List.take_succ_cons, Circ.wires, List.flatMap_cons, List.mem_append] at early
  obtain loaded | early := early
  · obtain ⟨k, rfl⟩ : ∃ k : Fin b, ⟨((.loc, 0), k), pos, k.2⟩ = w := by simpa [Wires.load, Gate.wires] using loaded
    exact Circ.mem_inUse.2 (.inl (by simp [Site.cell]))
  · obtain _ | u := u
    · cases early
    · rw [List.drop_succ_cons, Circ.on, ← List.map_drop] at late
      rw [Circ.on, ← List.map_take] at early
      rw [Circ.mem_inUse, Circ.on, ← List.map_take, ← List.map_drop]
      exact .inr (.inl ⟨site early, .inl (site late)⟩)

theorem eq_join (C : Common.QuantumCircuit 𝒢.Gate) (z : BitVec (C.inputQubits + C.outputQubits + C.otherQubits))
    {x y : List Bool} (hx : ∀ i < C.inputQubits, z.getLsbD i = x.getD i false)
    (hy : ∀ i < C.outputQubits, z.getLsbD (C.inputQubits + i) = y.getD i false) :
    z = C.join x y (z.extractLsb' (C.inputQubits + C.outputQubits) _) := BitVec.eq_of_getLsbD_eq fun j hj => by
  rw [QuantumCircuit.join, BitVec.getLsbD_ofFnLE, dite_eq_left hj]
  dsimp only
  split_ifs with first second
  · exact hx j first
  · rw [← hy _ (by omega), Nat.add_sub_cancel' (by omega)]
  · rw [BitVec.getLsbD_extractLsb', Nat.add_sub_cancel' (by omega), decide_eq_true (by omega), Bool.true_and]

private theorem getLsbD_qubit (y : Wires n b → Bool) (w : Wires n b) :
    (wordAt (Wires.qubit o A) y).getLsbD (w.qubit o A) = y w :=
  (BitVec.getLsbD_eq_getElem (w.qubit o A).2).trans
    ((getElem_wordAt _ y (w.qubit o A)).trans (Wires.qubit_injective.extend_apply ..))

/-- Beside the cells, the input register holds bits `θ t` that may remain. -/
private theorem only_beside {T : Type} {v : T → List Bool × ℕ → Bool} {lay : T → Option (Unit × (Cells n b → Bool))}
    (h : Only (·.2) v ⊤ lay) {θ : T → Fin b → Bool} (input : ∀ k, ∃ p, ∀ t, θ t k = v t p) :
    Only (·.2) v ⊤ fun t => (lay t).map fun y => ((), Sum.elim (θ t) y.2) := by
  simp only [Only, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  rintro (k | w)
  exacts [.inl ((input k).imp fun _ same t _ _ => same t), h w]

/-- The work cells, one after the other, hold `u`; the other cells are blank. -/
private def Cells.row (u : List Bool) (w : Cells n b) : Bool :=
  decide (w.1.1.1 = .work) && u.getD (w.1.1.2 * b + w.1.2) false

/-- The string `u` consists of the first `b` bits of each work cell, up to zeros at the end. -/
structure Lay.Row {C : Type} (γ : Lay C) (b : ℕ) (x : C) (u : List Bool) : Prop where
  short : u.length ≤ γ.w * b
  bits : ∀ c < γ.w, ∀ k < b, u.getD (c * b + k) false = γ.work x c k

theorem Lay.Row.cell {C : Type} [Enc C] {x : C} (h : 2 * leafCount x ≤ b) : (Lay.cell (A := C)).Row b x (bitsOf x) :=
  ⟨((Nat.le_succ _).trans (length_prefixCode _).le).trans (h.trans_eq (one_mul b).symm), fun c hc k _ => by
    obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
    rw [zero_mul, zero_add]
    rfl⟩

theorem Lay.Row.mark {A C : Type} [Enc C] {c : A → C} {γ : Lay A} {x : A} (flat : γ.w = 0)
    (h : 2 * leafCount (c x) ≤ b) :
    (Lay.mark c γ).Row b x (bitsOf (c x)) :=
  have one : (Lay.mark c γ).w = 1 := congrArg (1 + ·) flat
  ⟨one ▸ (cell h).short, fun k hk => by
    obtain rfl : k = 0 := Nat.lt_one_iff.1 (one ▸ hk)
    exact (cell h).bits 0 one_pos⟩

private theorem Lay.Row.seat {C : Type} {γ : Lay C} {x : C} {u : List Bool} (h : γ.Row b x u) (clean : γ.g = 0)
    (v : BinaryTree) :
    γ.seat (tapes [v]) x ∘ Subtype.val = fun w : Cells n b => Cells.row u w ^^ Site.start v w.1 := by
  funext ⟨⟨⟨z, c⟩, k⟩, _, hk⟩
  cases z
  case work =>
    obtain inside | outside := lt_or_ge c γ.w
    · simp [Lay.seat, Cells.row, Site.start, inside, ← h.bits c inside k hk]
    · have beyond : u.length ≤ c * b + k := h.short.trans ((Nat.mul_le_mul_right b outside).trans (Nat.le_add_right ..))
      simp [Lay.seat, Cells.row, Site.start, outside.not_gt, beyond]
  case loc => simp [Lay.seat_loc, Cells.row]
  simp [Lay.seat, Cells.row, Site.start, clean]

private theorem wordAt_row {D : Circ (Wires n b)} (x : List Bool) {u : List Bool} (short : u.length ≤ min o (n * b)) :
    wordAt (Wires.qubit o (A + 1)) (Sum.elim (x.getD · false) (Cells.row u)) =
      (Wires.circuit word o A m D).join x u 0 :=
  BitVec.eq_of_getLsbD_eq fun j hj => by
  rw [QuantumCircuit.join, BitVec.getLsbD_ofFnLE, dite_eq_left hj]
  by_cases first : j < b
  · exact (getLsbD_qubit (o := o) (A := A + 1) _ (.inl ⟨j, first⟩)).trans (ite_eq_left first).symm
  have beyond {i : ℕ} (far : min o (n * b) ≤ i) : u.getD i false = false := List.getD_eq_default _ _ (short.trans far)
  refine .trans (b := u.getD (j - b) false) ?_ ?_
  · rw [BitVec.getLsbD_eq_getElem hj]
    refine (getElem_wordAt _ _ ⟨j, hj⟩).trans ?_
    by_cases found : ∃ w : Wires n b, w.qubit o (A + 1) = ⟨j, hj⟩
    · obtain ⟨k | w, e⟩ := found
      · exact (first ((congrArg Fin.val e).ge.trans_lt k.2)).elim
      · have number : Site.number n b w.1 = j := congrArg Fin.val e
        rw [← e, Wires.qubit_injective.extend_apply, Sum.elim_inr, Cells.row, ← number, Site.number]
        by_cases work : w.1.1.1 = .work
        · simp [work, add_mul, add_assoc]
        · rw [beyond (i := _ - b) (min_le_of_right_le (by split_ifs <;> simp only [add_mul, mul_assoc] <;> omega))]
          simp [work]
    · rw [Function.extend_apply' _ _ _ found, beyond (min_le_of_right_le (not_lt.1 fun inside => found ?_))]
      have pos : 0 < b := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt inside)
      refine ⟨.inr ⟨((.work, (j - b) / b), (j - b) % b), Nat.div_lt_of_lt_mul (mul_comm n b ▸ inside),
        Nat.mod_lt _ pos⟩, Fin.ext ?_⟩
      have := Nat.div_add_mod' (j - b) b
      simp only [Wires.qubit, Site.number, Sum.elim_inr, ite_true, add_mul]
      omega
  · by_cases second : j < b + o
    · simp [first, second]
    · simp [first, second, -List.getD_eq_getElem?_getD, beyond (min_le_of_left_le (show o ≤ j - b by omega))]

private theorem wf_load [Allowed] : (Wires.load (b := b) pos c fuel).WF :=
  ⟨(List.nodup_finRange b).map fun _ _ e => Fin.ext (congrArg (·.1.2) (Sum.inr.inj e)), by simp [List.disjoint_left]⟩

theorem Wires.wf_framed [Allowed] (wf : D.WF) : (framed pos c fuel D).WF :=
  Circ.wf_append.2 ⟨Circ.wf_cons.2 ⟨wf_load, wf.on Sum.inr_injective⟩, List.forall_mem_singleton.2 wf_load⟩

section
variable [Extra] [Allowed] [Extra.In 𝒢]

/-- A qubit of a written gate is an ancilla or the qubit of a wire. -/
private theorem mem_write {γ : Gate (Wires n b)} (wf : γ.WF) {p} (h : p ∈ Wires.write word o A γ) {q}
    (hq : q ∈ Set.range p.qubit) : q ∈ Wires.spare n b o (A + 1) ∨
      ∃ w ∈ γ.wires, w.qubit o (A + 1) = q ∧ (q ∈ Common.target p → w ∈ γ.targets) := by
  obtain last | ⟨_, ancilla, same⟩ | ⟨w, hw, same, target⟩ :=
    GateSet.Wording.mem_write wf Wires.qubit_injective h hq
  · exact .inl (List.mem_map.2 ⟨.last A, List.mem_finRange _, Fin.ext last.symm⟩)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 ancilla
    exact .inl (List.mem_map.2 ⟨j.castSucc, List.mem_finRange _, same⟩)
  · exact .inr ⟨w, hw, (congrFun qubit_succ w).symm.trans same, target⟩

private theorem targets_write {E : Circ (Wires n b)} (wf : E.WF) : ∀ γ ∈ E, ∀ p ∈ Wires.write word o A γ, ∀ w,
    Wires.qubit o (A + 1) w ∈ Common.target p → w ∈ γ.targets := fun γ hγ _ written w hq =>
  have ⟨_, _, same, target⟩ :=
    (mem_write (wf γ hγ) written (have ⟨j, _, e⟩ := hq; ⟨j, e⟩)).resolve_left (qubit_not_mem w)
  Wires.qubit_injective same ▸ target hq

end

private theorem wf_circuit [Extra] [Allowed] [Extra.In 𝒢] {D : Circ (Wires n b)} (wf : D.WF)
    (reads : ∀ γ ∈ D, ∀ k, .inl k ∉ γ.targets)
    (spares : D.Pairwise (Gate.Spares (Wires.kept m ·))) : (Wires.circuit word o A m D).WellFormed := by
  refine ⟨fun g hg q hq => ?_, List.pairwise_flatMap.2 ⟨fun γ _ => List.pairwise_append.2
    ⟨List.pairwise_map.2 (List.pairwise_of_forall fun _ _ _ _ => nofun),
      List.pairwise_map.2 (List.pairwise_of_forall fun _ _ _ _ _ => nofun), ?_⟩,
    spares.imp_of_mem fun {γ γ'} _ hγ' spare s hs s' hs' q g measured gate hq => ?_⟩⟩
  rotate_left
  · rintro _ first _ _ _ _ rfl
    simp at first
  · subst measured gate
    obtain ⟨w, ⟨read, kept⟩, ⟨⟩⟩ := (mem_operations.1 hs).resolve_left (by simp)
    obtain ⟨_, written, ⟨⟩⟩ := (mem_operations.1 hs').resolve_right (by simp)
    exact spare w read kept (targets_write wf γ' hγ' _ written w hq)
  obtain ⟨γ, hγ, hg⟩ := List.mem_flatMap.1 hg
  obtain ⟨_, hg, ⟨⟩⟩ := (mem_operations.1 hg).resolve_right (by simp)
  obtain spare | ⟨k | w, -, rfl, target⟩ := mem_write (wf γ hγ) hg (have ⟨j, _, e⟩ := hq; ⟨j, e⟩)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 spare
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  · exact (reads γ hγ k (target hq)).elim
  · exact le_number _

/-- The gates stand in words, or they are foreign gates that may be applied. -/
private theorem gate_circuit [Extra] [al : Allowed] [Extra.In 𝒢] {D : Circ (Wires n b)} (wf : D.WF) :
    ∀ p ∈ (Wires.circuit word o A m D).gates,
      (∃ g, ∃ q ∈ word.word g, q.gate = p.gate) ∨ ∃ f b, al.ok f b ∧ enc p.gate = f.code b := fun p hp => by
  obtain ⟨s, hs, left⟩ := List.mem_filterMap.1 hp
  obtain rfl := Sum.getLeft?_eq_some_iff.1 left
  obtain ⟨γ, hγ, hs⟩ := List.mem_flatMap.1 hs
  obtain ⟨_, written, ⟨⟩⟩ := (mem_operations.1 hs).resolve_right (by simp)
  exact GateSet.Wording.gate_write (wf γ hγ) Wires.qubit_injective written

/-! ### The space -/

/-- Besides the wires that are in use there are the two registers and the ancillas. -/
private theorem spaceLe_circuit [Extra] [Allowed] [Extra.In 𝒢] (wf : Circ.WF (Wires.load pos c fuel :: D.on .inr)) :
    (Wires.circuit word o A m (Wires.load pos c fuel :: D.on .inr)).SpaceAtMost
      ((D.on Subtype.val).space (Site.cell (.loc, 0) b) ∅ + (b + o + (A + 1)) : ℕ) := fun t => by
  have cell := @mem_inUse_load n b pos c fuel D
  have length : (Wires.load pos c fuel :: D.on .inr).length = (D.on Subtype.val).length + 1 := by simp [Circ.on]
  generalize Wires.load pos c fuel :: D.on .inr = E at cell length wf
  obtain ⟨u, le, before, after⟩ := List.exists_block (Wires.operations word o A m) E t
  have wire {l} {l' : Circ (Wires n b)} (sub : l' ⊆ E) (h : ∀ x ∈ l, ∃ γ ∈ l', x ∈ Wires.operations word o A m γ)
      {q} (touch : QuantumCircuit.Touches l q) (off : q ∉ Wires.spare n b o (A + 1)) :
      ∃ w ∈ l'.wires, w.qubit o (A + 1) = q := by
    obtain ⟨x, hx, hq⟩ := touch
    obtain ⟨γ, hγ, written⟩ := h x hx
    obtain ⟨w, ⟨read, -⟩, rfl⟩ | ⟨_, gate, rfl⟩ := (mem_operations.1 written).symm
    · exact ⟨w, List.mem_flatMap.2 ⟨γ, hγ, γ.probed_subset_wires read⟩, hq⟩
    obtain ⟨w, hw, same, -⟩ := (mem_write (wf γ (sub hγ)) gate hq).resolve_left off
    exact ⟨w, List.mem_flatMap.2 ⟨γ, hγ, hw⟩, same⟩
  let used := (D.on Subtype.val).inUse (Site.cell (.loc, 0) b) ∅ (u - 1)
  have inside : Fin.val '' (Wires.circuit word o A m E).inUse t ⊆ ↑(used.image (Site.number n b) ∪
      (Finset.range (b + o) ∪ ((Wires.spare n b o (A + 1)).map Fin.val).toFinset)) := by
    rintro _ ⟨q, hq, rfl⟩
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_range, List.mem_toFinset, Finset.mem_image]
    by_cases off : q ∈ Wires.spare n b o (A + 1)
    · exact .inr (.inr (List.mem_map_of_mem off))
    obtain low | ⟨first, last | low⟩ | ⟨-, low⟩ := hq
    · exact .inr (.inl (Nat.lt_add_right _ low))
    · obtain ⟨w, early, rfl⟩ := wire (List.take_subset ..) before first off
      obtain ⟨w', late, same⟩ := wire (List.drop_subset ..) after last off
      obtain rfl := Wires.qubit_injective same
      obtain k | w := w'
      exacts [.inr (.inl (Nat.lt_add_right _ k.2)), .inl ⟨w.1, cell early late, rfl⟩]
    · exact .inr (.inl low)
    · exact .inr (.inl low)
  have count := Set.ncard_le_ncard inside
  rw [Set.ncard_image_of_injective _ Fin.val_injective, Set.ncard_coe_finset] at count
  have now : used.card ≤ (D.on Subtype.val).space (Site.cell (.loc, 0) b) ∅ :=
    Finset.le_sup (f := fun t => ((D.on Subtype.val).inUse (Site.cell (.loc, 0) b) ∅ t).card)
      (Finset.mem_range.2 (by omega))
  grw [Finset.card_union_le, Finset.card_image_le, now, Finset.card_union_le, List.toFinset_card_le] at count
  exact_mod_cast count.trans_eq (by simp [Wires.spare])

/-- What `Wires.load` does to a basis state. -/
private abbrev Wires.toggle (pos : 0 < n) (c : BinaryTree) (fuel : ℕ) : (Wires n b → Bool) → Wires n b → Bool :=
  Gate.flip c fuel ((List.finRange b).map .inl) ((List.finRange b).map fun k : Fin b => .inr ⟨((.loc, 0), k), pos, k.2⟩)

/-- From `x` in the input register the program computes the bits of `v`. -/
def Fills (b : ℕ) (c : BinaryTree) (fuel : ℕ) (x : List Bool) (v : BinaryTree) : Prop :=
  ∀ k < b, (answer c fuel (.ofFn fun k : Fin b => x.getD k false)).getD k false = v.prefixCode.getD k false

theorem Fills.id {v : BinaryTree} : Fills b .id 1 v.prefixCode v := fun k hk => by
  simp [Eval.id.answer_eq, unbits_bits, hk]

private theorem toggle_eq [Extra] {x : List Bool} {v : BinaryTree} (fills : Fills b c fuel x v) (y : Cells n b → Bool) :
    Wires.toggle pos c fuel (Sum.elim (x.getD · false) y) =
      Sum.elim (fun k : Fin b => x.getD k false) fun w => y w ^^ Site.start v w.1 := by
  funext w
  have input : ((List.finRange b).map Sum.inl).map (Sum.elim (fun k : Fin b => x.getD k false) y) =
      .ofFn fun k : Fin b => x.getD k false := by simp [List.ofFn_eq_map]
  rw [Wires.toggle, Gate.flip, input]
  obtain k | ⟨⟨a, k⟩, hc, hk⟩ := w
  · simp
  by_cases cell : a = (.loc, 0)
  · subst cell
    have place := @List.Nodup.idxOf_getElem _ instBEqOfDecidableEq _ _
      (wf_load (pos := pos) (c := c) (fuel := fuel)).1 k (by simpa)
    simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] at place
    rw [place, fills k hk]
    simpa [Site.start] using fun _ => ⟨⟨k, hk⟩, rfl⟩
  · simp [Site.start, cell, Ne.symm cell]

variable {X : Type} {Y : X → Type} [∀ x, Enc (Y x)] {input : X → List Bool} {R : ∀ x, Trial (Y x)}

/-- At the end the local cell holds the parameters `par` and the input, the work cells hold the output, and the trash
holds what is kept. -/
private theorem only_seat {v inp : X → BinaryTree} {par : BinaryTree} {β : ∀ x, Lay (R x).T} {P : ∀ x, (R x).T → Prop}
    {output : ∀ x, Y x → List Bool} {w : ℕ} {final : Layout (Unit × (Cells n b → Bool)) fun x => (R x).T}
    (ends : ∀ x t y, final ⟨x, t⟩ = some y → P x t ∧ y.2 = (β x).seat (tapes [inp x]) t ∘ Subtype.val)
    (split : ∀ x, inp x = par ⫶ v x) (row : ∀ x t, P x t → (β x).w = w ∧ (β x).Row b t (output x ((R x).out t)))
    (trash : BitsOf (fun _ => ()) P (fun x t s => (β x).bits t (true, s)) fun x => (R x).keeping.kept) :
    Only (·.2) (remaining (fun x => (v x).prefixCode) R output) ⊤ final := by
  have cells : BitsOf (fun _ => ()) P (fun x t (s : Cells n b) => (β x).seat (tapes [inp x]) t s)
      fun x t => remaining (fun x => (v x).prefixCode) R output ⟨x, t⟩ := by
    rintro - ⟨⟨⟨_ | _ | _, c⟩, k⟩, -, hk⟩
    · have bit x t : (β x).seat (tapes [inp x]) t ((.loc, c), k) =
          (decide (c = 0) && ((true :: par.prefixCode) ++ (v x).prefixCode).getD k false) := by
            simp [Lay.seat_loc, Site.start, split, prefixCode]
      obtain rfl | other := eq_or_ne c 0
      · obtain low | high := lt_or_ge k (true :: par.prefixCode).length
        · exact .inr ⟨_, fun x t _ _ => (bit x t).trans (List.getD_append _ _ _ _ low)⟩
        · exact .inl ⟨([false], _), fun x t _ _ => (bit x t).trans (List.getD_append_right _ _ _ _ high)⟩
      · exact .inr ⟨false, fun x t _ _ => (bit x t).trans (by simp [other])⟩
    · obtain inside | outside := lt_or_ge c w
      · refine .inl ⟨([true, false], c * b + k), fun x t _ occurs => ?_⟩
        obtain ⟨width, -, bits⟩ := row x t occurs
        exact .trans (by simp [Lay.seat, width, inside]) (bits c (width ▸ inside) k hk).symm
      · exact .inr ⟨false, fun x t _ occurs => by simp [Lay.seat, (row x t occurs).1, outside.not_gt]⟩
    · have bit x t : (β x).seat (tapes [inp x]) t ((.trash, c), k) = (β x).bits t (true, c, k) := by
        simp [Lay.seat, Lay.bits]
      obtain ⟨p, held⟩ | ⟨_, same⟩ := trash () (c, k)
      · exact .inl ⟨(true :: true :: p.1, p.2), fun x t _ occurs => (bit x t).trans (held x t rfl occurs)⟩
      · exact .inr ⟨_, fun x t _ occurs => (bit x t).trans (same x t rfl occurs)⟩
  have held {s : Cells n b} {c x t y} (hy : y ∈ final ⟨x, t⟩)
      (bit : P x t → (β x).seat (tapes [inp x]) t s = c) : y.2 s = c :=
    (congrFun (ends x t y hy).2 s).trans (bit (ends x t y hy).1)
  exact fun s => (cells () s).imp (.imp fun p bit ⟨x, t⟩ y hy => held hy (bit x t rfl))
    fun ⟨_, bit⟩ ⟨x, t⟩ ⟨x', t'⟩ _ y hy y' hy' => (held hy (bit x t rfl)).trans (held hy' (bit x' t' rfl)).symm

section
variable {A B : X → Type} {U : ∀ x, Staged (A x) (B x)} {inp : X → BinaryTree} [Extra] (inj : inp.Injective)
  (fit : ∀ x, 2 * (inp x).size ≤ b) (fills : ∀ x, Fills b c fuel (input x) (inp x))
  {first : ∀ x, A x → Cells n b → Bool} (blank : ∀ x a w, w.1.1 = (.loc, 0) → first x a w = false)
  (apart : ∀ x, (first x).Injective) {final}
  (h : Compiles ((Gate.ops (Cells n b) False (·.1.kept)).hardware Unit False) D U
    (fun a => some ((), fun w => first a.1 a.2 w ^^ Site.start (inp a.1) w.1)) final)
include inj fit fills blank apart h

/-- The local cell is filled from the input register; then the gates on the cells carry out `U x`. -/
private theorem compiles_load :
    Compiles ((Gate.ops (Wires n b) False (Wires.kept true ·)).hardware Unit False)
      (Wires.load pos c fuel :: D.on .inr) U
      (fun a => some ((), Sum.elim ((input a.1).getD · false) (first a.1 a.2)))
      fun t => (final t).map fun y => ((), Sum.elim ((input t.1).getD · false) y.2) := by
  have beside (θ : Fin b → Bool) (y : Cells n b → Bool) :
      Function.extend Sum.inr y (Sum.elim θ fun _ => false) = Sum.elim θ y :=
    funext fun j => by cases j <;> simp [Sum.inr_injective.extend_apply]
  have tagged := h.repeated (φ := id) (τ := fun x (k : Fin b) => (input x).getD k false) fun _ _ => congrArg Prod.fst
  have moved := tagged.on (out := fun θ => Sum.elim θ fun _ => false)
    (tag := fun _ => ()) Sum.inr_injective (fun _ _ same _ => funext fun k => same (.inl k) (by simp))
    (.of fun _ _ _ => Sum.LiftRel.inr) False (Wires.kept true ·) (by simp [Wires.kept])
  simp only [Option.map_map, Option.map_some, Ops.Place.among, Function.comp_def, beside] at moved
  refine .before (p := [_]) ⟨.move ?_ ?_ fun _ _ _ => ?_, nofun⟩ moved
  · rintro ⟨x, a⟩ ⟨x', a'⟩ _ ⟨⟩ same
    have cells w := congrFun (Prod.mk.inj (Option.some.inj same)).2 (.inr w)
    have bits (k : Fin b) : (inp x').prefixCode.getD k false = (inp x).prefixCode.getD k false := by
      simpa [Site.start, blank] using cells ⟨((.loc, 0), k), pos, k.2⟩
    obtain rfl : x = x' := inj (by
      rw [← parse_ofFn ((fit x).trans b.le_succ), ← funext bits, parse_ofFn ((fit x').trans b.le_succ)])
    exact congrArg _ (apart x (funext fun w => by simpa using (cells w).symm))
  · rintro x _ _ ⟨⟩
    exact ⟨_, rfl,
      (Gate.act_xor_ket (wf_load (pos := pos)) _).trans (congrArg _ (toggle_eq (pos := pos) (fills x) _))⟩
  · exact List.forall_mem_singleton.2 (plain_load (m := true))

/-- The local cell is filled from the input register, the gates on the cells carry out `U x`, and the gate that has
filled the local cell is applied again. -/
theorem Wires.compiles_framed : Compiles ((Gate.ops (Wires n b)).hardware Unit False) (framed pos c fuel D) U
    (fun a => some ((), Sum.elim ((input a.1).getD · false) (first a.1 a.2))) fun t => (final t).map fun y =>
      ((), Sum.elim ((input t.1).getD · false) fun w => y.2 w ^^ Site.start (inp t.1) w.1) := by
  have loaded := (compiles_load (pos := pos) inj fit fills blank apart h).defer (O' := Gate.ops _)
  have toggles : (Wires.toggle (b := b) pos c fuel).Injective :=
    Function.Involutive.injective (Gate.flip_flip (wf_load (pos := pos)))
  simpa only [Option.map_map, Function.comp_def, Prod.map, toggle_eq (fills _)] using!
    loaded.after (q := [load pos c fuel]) ⟨.move
      ((Acts.fuse_forward loaded).apart.map (Function.injective_id.prodMap toggles))
      fun x t y hy => ⟨_, congrArg (Option.map _) hy, Gate.act_xor_ket (wf_load (pos := pos)) _⟩, nofun⟩

end

variable [Extra] [Allowed] [Extra.In 𝒢]

private theorem circuitOp_write {E : Circ (Wires n b)} (wf : E.WF) (anc : E.anc ≤ A) : ∀ γ ∈ E, ∀ ψ : Amp (Wires n b),
    circuitOperator (Wires.write word o A γ) *ᵥ funMatrix (wordAt (Wires.qubit o (A + 1))) *ᵥ ψ =
      funMatrix (wordAt (Wires.qubit o (A + 1))) *ᵥ γ.act ψ := fun γ hγ => qubit_succ ▸
  GateSet.Wording.circuitOp_write (wf γ hγ) Wires.qubit_injective
    ((List.nodup_finRange A).map fun _ _ e => Fin.ext (by simpa using congrArg Fin.val e)) qubit_not_mem
    (((Circ.anc_le_of_mem hγ).trans anc).trans_eq (by simp [Wires.spare]))

/-- The work cells hold the basis state, and the other cells are blank. -/
private theorem appliesOn {E : Circ (Wires n b)} (wf : E.WF) (reads : ∀ γ ∈ E, ∀ k, .inl k ∉ γ.targets)
    (anc : E.anc ≤ A) (short : ∀ x, (input x).length ≤ b) (le : o ≤ n * b) {B B' : X → Type}
    {U : ∀ x, Staged (B x) (B' x)} {src : ∀ x, B x → List Bool} {tgt : ∀ x, B' x → List Bool}
    (fits : ∀ x a, (src x a).length ≤ o) {final}
    (h : Compiles ((Gate.ops (Wires n b)).hardware Unit False) E U
      (fun a => some ((), Sum.elim ((input a.1).getD · false) (Cells.row (src a.1 a.2)))) final)
    (out : ∀ x t, ∀ y ∈ final ⟨x, t⟩,
      (tgt x t).length ≤ o ∧ y.2 = Sum.elim (fun k : Fin b => (input x).getD k false) (Cells.row (tgt x t))) :
    (Wires.circuit word o A false E).AppliesOn input U src tgt := by
  have placed := h.spelt Wires.qubit_injective Wires.keeps_qubit (circuitOp_write (word := word) (o := o) wf anc)
    (targets_write wf)
  simp only [Option.map_some, fun x y a =>
    wordAt_row (word := word) (A := A) (D := E) (m := false) y (le_min (fits x a) ((fits x a).trans le))] at placed
  refine ⟨wf_circuit wf reads (List.pairwise_of_forall fun _ _ _ _ => nofun),
    fun _ mem => have ⟨_, _, e⟩ := List.mem_map.1 (steps_circuit ▸ mem); e ▸ rfl, short, fits, _,
    gates_circuit ▸ placed,
    fun x t _ hz => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨len, cells⟩ := out x t y hy
  exact ⟨len, cells ▸ wordAt_row _ (le_min len (len.trans le))⟩

/-- The first `w` work cells hold the output. -/
private theorem carriesOut {E : Circ (Wires n b)} (wf : E.WF) (reads : ∀ γ ∈ E, ∀ k, .inl k ∉ γ.targets)
    (spares : E.Pairwise (Gate.Spares (Wires.kept true ·))) (anc : E.anc ≤ A) (x₀ : X)
    (short : ∀ x, (input x).length ≤ b) {final : Layout (Ops.Place Unit (Cells n b)) fun x => (R x).T}
    (h : Compiles ((Gate.ops (Wires n b) False (Wires.kept true ·)).hardware Unit False) E (fun x => (R x).circuit)
      (fun a => some ((), Sum.elim ((input a.1).getD · false) (Cells.row [])))
      fun t => (final t).map fun y => ((), Sum.elim ((input t.1).getD · false) y.2))
    {w : ℕ} (le : w ≤ n) {output : ∀ x, Y x → List Bool}
    (out : ∀ x t, ∀ y ∈ final ⟨x, t⟩, (output x ((R x).out t)).length ≤ w * b ∧ ∀ c (hc : c < w) k hk,
      y.2 ⟨((.work, c), k), hc.trans_le le, hk⟩ = (output x ((R x).out t)).getD (c * b + k) false)
    (erased : Only (·.2) (remaining input R output) ⊤ final) :
    (Wires.circuit word (w * b) A true E).CarriesOut input R output := by
  have placed := h.spelt_measuring ⟨⟨x₀, ()⟩, rfl⟩ Wires.qubit_injective Wires.keeps_qubit
    (circuitOp_write (word := word) (o := w * b) wf anc) (targets_write wf)
  simp only [Option.map_some, wordAt_row (word := word) (D := E) (m := true) (u := []) _ (Nat.zero_le _)] at placed
  refine ⟨wf_circuit wf reads spares, short, _, placed, fun x t _ hz => ?_,
    (only_beside erased fun k => ⟨([false], k), fun _ => rfl⟩).wordAt Wires.qubit_injective⟩
  simp only [Option.map_map, Option.mem_def, Option.map_eq_some_iff] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨len, cells⟩ := out x t y hy
  refine ⟨_, _, List.prefix_refl _, len,
    eq_join (Wires.circuit word (w * b) A true E) _ (fun k hk => ?_) fun k hk => ?_⟩
  · exact getLsbD_qubit (o := w * b) (A := A + 1) _ (.inl ⟨k, hk⟩)
  · have cell : k / b < w := Nat.div_lt_of_lt_mul (mul_comm w b ▸ hk)
    have bit : k % b < b := Nat.mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hk))
    refine .trans ?_ ((cells _ cell _ bit).trans (by rw [Nat.div_add_mod']))
    simpa [Wires.qubit, Site.number, add_mul, add_assoc, Nat.div_add_mod'] using getLsbD_qubit (o := w * b) (A := A + 1)
      (Sum.elim ((input x).getD · false) y.2) (.inr ⟨((.work, k / b), k % b), cell.trans_le le, bit⟩)

end

variable {G : Type} [Gates G]

theorem Common.QuantumCircuit.SpaceAtMost.mono {C : Common.QuantumCircuit G} {s s' : ℝ} (h : C.SpaceAtMost s) (le : s ≤
    s') :
    C.SpaceAtMost s' :=
  fun t => (h t).trans le

/-- PAPER. After P01 Definition 32.1: the space of a circuit is at most its number of qubits. -/
theorem Common.QuantumCircuit.spaceLe_qubits (C : Common.QuantumCircuit G) :
    C.SpaceAtMost (C.inputQubits + C.outputQubits + C.otherQubits : ℕ) := fun t =>
  Nat.cast_le.2 ((Set.ncard_le_card (C.inUse t)).trans_eq (Nat.card_fin _))

/-- PAPER. After P01 Definition 32.1: the quantum space of an algorithm, the largest space of its circuits `𝒞`, is at
most its number of qubits. -/
theorem Common.QuantumCircuit.spaceLe_of_qubits {𝒞 : Set (Common.QuantumCircuit G)} {q : ℝ}
    (few : ∀ C ∈ 𝒞, (C.inputQubits + C.outputQubits + C.otherQubits : ℕ) ≤ q) :
    ∀ C ∈ 𝒞, C.SpaceAtMost q := fun C mem => C.spaceLe_qubits.mono (few C mem)

/-- PAPER. After P01 Definition 32.1: the space can be smaller than the number of qubits, though no qubit is idle. -/
theorem Common.QuantumCircuit.exists_spaceLe_lt_qubits :
    ∃ (C : Common.QuantumCircuit) (s : ℕ), (∀ q, Touches C.steps q) ∧ C.SpaceAtMost s ∧
      s < C.inputQubits + C.outputQubits + C.otherQubits := by
  let hadamard (q : Fin 2) : Placed 2 := ⟨.h, ![q], Function.injective_of_subsingleton (α := Fin 1) _⟩
  refine ⟨⟨0, 1, 1, [.inl (hadamard 1), .inl (hadamard 0)]⟩, 1, fun q => ?_, fun t => ?_, one_lt_two⟩
  · fin_cases q <;> simp [Common.QuantumCircuit.Touches, hadamard]
  refine mod_cast (Set.ncard_le_one_iff_subsingleton.2 fun a ha b hb => ?_)
  rcases t with _ | _ | t <;> fin_cases a <;> fin_cases b <;>
    simp [Common.QuantumCircuit.inUse, Common.QuantumCircuit.Touches, hadamard] at ha hb ⊢

/-! ## The program that writes the circuit -/

/-- One program computes the operations one after the other. -/
theorem Common.QuantumCircuit.Listed.exists_listedBy {𝒢 : GateSet} {Γ : Ctx} {C : Γ.ι → Common.QuantumCircuit 𝒢.Gate}
    {q : Γ.ι → ℕ} (h : QuantumCircuit.Listed Γ C) (short : PBd Γ fun i => (Γ.inp i).size) (hq : PBd Γ q)
    {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {sz : ι → ℕ}
    {φ : ι → Γ.ι} (hφ : (Tape.shown x sz).Le Γ φ) (hx : PBd (Tape.bare sz) fun i => leafCount (x i)) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i, (C (φ i)).IsUniform s.det (x i) ((sz i + 2) ^ c : ℕ) ∧
      q (φ i) ≤ (sz i + 2) ^ c := by
  obtain ⟨qubits, steps⟩ := h
  have operations := steps.flatMap short (f := fun i s => [enc s]) (Poly.var.enc.cons .nil) fun _ _ _ => nofun
  obtain ⟨s, a, lists⟩ := ((operations.cons short qubits.enc).le hφ).exists_lists hx
  obtain ⟨c, hc⟩ := ((PBd.sz.roundsAt a).max ((hq.le hφ).via (Γ := Tape.bare sz) (·) .sz)).exists_le
  refine ⟨s, c, fun i => ⟨?_, le_of_max_le_right (hc i)⟩⟩
  have same := (lists i).mono (Nat.cast_le.2 (le_of_max_le_left (hc i)))
  rw [QuantumCircuit.IsUniform]
  simp only [List.map_cons, List.map_map, ← List.map_eq_flatMap] at same ⊢
  exact same

theorem Wires.poly_qubit {Γ : Ctx} {n b o A : Γ.ι → ℕ} (hn : Poly Γ n) (hb : Poly Γ b) :
    Poly (Γ.ext (fun i => Wires (n i) (b i)) fun _ _ => True) fun x => Wires.qubit (o x.1) (A x.1) x.2.1 :=
  Poly.var.sum_elim (.fin_mk Poly.var.fin_val) (.fin_mk (Site.number.poly hn.weaken⁺ hb.weaken⁺ Poly.var.val))

/-- The operations that replace a gate are computed from the gate and from the lengths of the registers. -/
private theorem Wires.poly_operations [Extra] [Allowed] {𝒢 : GateSet} [Extra.In 𝒢] {word : 𝒢.Wording}
    {table : BinaryTree}
    (known : word.table = table) {Γ : Ctx} {n b o A : Γ.ι → ℕ} (hn : Poly Γ n) (hb : Poly Γ b) (ho : Poly Γ o)
    (hA : PolyU Γ A) {γ : ∀ i, Gate (Wires (n i) (b i))} (hγ : Poly Γ γ) (wf : ∀ i, (γ i).WF) (m : Bool) :
    Poly Γ fun i => Wires.operations word (o i) (A i) m (γ i) := by
  have registers := hb.nat_add ho
  have cells := (hn.nat_mul (.const 3)).nat_mul hb
  have all := registers.nat_add (cells.nat_add (PolyU.toPoly hA))
  have names : Small _ (fun i => Fin (b i + o i + (n i * 3 * b i + A i))) fun _ _ => True :=
    .of_le ((PBd.const 2).mul all.leafCount) fun _ j _ => leafCount_nat_mono j.2.le
  have qubit := (Wires.poly_qubit (o := o) (A := A) hn hb).resize_small names.weaken fun _ => trivial
  have listed : Poly _ fun i => Wires.spare (n i) (b i) (o i) (A i) :=
    (Poly.map_range (f := fun i k => b i + o i + (n i * 3 * b i + k)) hA
      (registers.weaken.nat_add (cells.weaken.nat_add (PolyU.toPoly .var)))).of_enc fun i => by
      simp only [Wires.spare, enc_eq_list, List.map_map, ← List.map_coe_finRange_eq_range]
      rfl
  have spare := listed.resize_small (names.list (PolyU.bd hA)) fun i => by simp [Wires.spare]
  have gates := GateSet.Wording.poly_write known hγ wf (fun _ => Wires.qubit_injective) all qubit spare
    (names.mono fun _ _ _ => trivial) (lt := fun _ => Nat.lt_succ_self _)
  have kept := hγ.gate_probed.list_filter (q := fun _ w => decide (Wires.kept m w))
    ((Poly.const m).bool_and (Poly.var.sum_elim (.const false)
      (Poly.var.val.fst.fst.eq (.const Zone.trash)).decide)).eq_true.decide
  let reading i (w : Wires (n i) (b i)) := enc (Sum.inr (α := Unit) (w.qubit (o i) (A i)))
  have measured := kept.list_map (f := reading)
    ((qubit.inr (α := fun _ => Unit)).enc.extMono fun _ _ _ => trivial)
  exact ((gates.list_map (f := fun _ g => enc (Sum.inl (β := Unit) g)) Poly.var.inl.enc).list_append measured).of_enc
    fun i => by simp only [Gate.operations, enc_eq_list, List.map_append, List.map_map, ← qubit_succ]; rfl

variable [Extra] {Q : QCtx} {N W e m : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞} {𝒢 : GateSet} {table : BinaryTree}

section
variable [Allowed] {b n p : Q.occ.ι → ℕ} {D : ∀ i, Circ (Cells (n i) (b i))} (h : Streamed Q N b n p D) (hQ : Q.Fine)
include h hQ

omit [Extra] in
/-- The gate that fills the local cell from the input register, and the gates after it. -/
private theorem Streamed.load {c : Q.occ.ι → BinaryTree} {fuel : Q.occ.ι → ℕ} (hc : Poly Q.occ c)
    (hf : PolyU Q.occ fuel) :
    (Poly Q.occ fun i => Wires.load (b := b i) (h.pos i) (c i) (fuel i)) ∧
      Streams Q.occ fun i => Wires.load (h.pos i) (c i) (fuel i) :: (D i).on .inr := by
  have row := Poly.list_finRange h.width
  have load : Poly Q.occ fun i => Wires.load (b := b i) (h.pos i) (c i) (fuel i) :=
    .gate_xor hc hf (row.list_map Poly.var.inl) (row.list_map
      (.inr (((Poly.const (Zone.loc, 0)).mk Poly.var.fin_val).of_enc fun _ => rfl)))
  have cells := h.streams.flatMap hQ.short.weakenSub (f := fun i γ => Circ.on [γ] (Sum.inr (α := Fin (b i))))
    ((Poly.var.cons .nil).circ_on Poly.var.inr) fun _ _ _ => nofun
  exact ⟨load, .cons (cells.of_enc fun i => by simp [Circ.on, List.map_eq_flatMap]) hQ.short.weakenSub load⟩

omit [Extra] in
theorem Streamed.framed {c : Q.occ.ι → BinaryTree} {fuel : Q.occ.ι → ℕ} (hc : Poly Q.occ c) (hf : PolyU Q.occ fuel) :
    Streams Q.occ fun i => Wires.framed (h.pos i) (c i) (fuel i) (D i) :=
  have ⟨gate, streams⟩ := h.load hQ hc hf
  streams.concat gate

omit [Extra] in
/-- The program that fills the local cell from the input register, which holds `v j`. -/
private theorem Streamed.exists_fills {v : Q.all.ι → BinaryTree} (split : ∀ j, Q.all.inp j = Q.par.inp (Q.π j) ⫶ v j) :
    ∃ (c : Q.occ.ι → BinaryTree) (fuel : Q.occ.ι → ℕ), Poly Q.occ c ∧ PolyU Q.occ fuel ∧ ∀ (i : Q.occ.ι) (j : Q.Over i),
      2 * (Q.all.inp j).size ≤ b i ∧ (v j).prefixCode.length ≤ b i ∧
        Fills (b i) (c i) (fuel i) (v j).prefixCode (Q.all.inp j) := by
  have parameters : Poly Q.occ Q.occ.inp := ⟨.inp, hQ.short.weakenSub⟩
  obtain ⟨c, fuel, hc, hf, fills⟩ := exists_code hQ.ok.unary_occ parameters.2 (T := fun i => Fin (b i) → Bool)
    (x := fun _ => .ofFn) (y := fun i u => true :: ((Q.occ.inp i).prefixCode ++ .ofFn u)) h.width.bd (by simp)
    fun le hx => (Poly.const true).cons ((parameters.le le).val_prefixCode.list_append hx)
  refine ⟨c, fuel, hc, hf, fun i j => ?_⟩
  have fit : 2 * (Q.all.inp j).size ≤ b i := (h.input_le j).trans_eq (congrArg b (Subtype.ext j.2))
  have parts : (Q.all.inp j).prefixCode = true :: ((Q.occ.inp i).prefixCode ++ (v j).prefixCode) := by
    rw [split, j.2]
    rfl
  refine ⟨fit, ?_, fun k hk => ?_⟩
  · have := length_prefixCode (Q.all.inp j)
    have := congrArg List.length parts
    simp only [List.length_cons, List.length_append] at this
    omega
  · rw [fills, parts, ← List.cons_append, ← List.cons_append]
    obtain low | high := lt_or_ge k (true :: (Q.occ.inp i).prefixCode).length
    · rw [List.getD_append _ _ _ _ low, List.getD_append _ _ _ _ low]
    · rw [List.getD_append_right _ _ _ _ high, List.getD_append_right _ _ _ _ high]
      simp [(Nat.sub_le ..).trans_lt hk]

private theorem Streamed.written [Extra.In 𝒢] {word : 𝒢.Wording} (known : word.table = table) (hn : Poly Q.occ n)
    {o : Q.occ.ι → ℕ} (ho : Poly Q.occ o) (le : ∀ i, o i ≤ n i * b i) {E : ∀ i, Circ (Wires (n i) (b i))}
    (streams : Streams Q.occ E) (wf : ∀ i, (E i).WF) (few : ∀ i, (E i).length ≤ (D i).length + 2) (m : Bool) :
    ∃ A q : Q.occ.ι → ℕ, PBd Q.occ q ∧ QuantumCircuit.Listed Q.occ (fun i => Wires.circuit word (o i) (A i) m (E i)) ∧
      ∀ i, Circ.anc (E i) ≤ A i ∧ b i + b i + (A i + 1) ≤ q i ∧ (Wires.circuit word (o i) (A i) m (E i)).size ≤
        (n i + N i + 1) * q i := by
  have length i : (E i).length ≤ (N i + 1) * (p i + 2) := by
    have := h.length_le i
    have := few i
    rw [mul_add]
    omega
  obtain ⟨τ, hτ, short⟩ := streams.small
  obtain ⟨A, hA, anc⟩ := hQ.ok.unary_occ _ hτ.xorCost
  have room i γ (hγ : γ ∈ E i) : γ.cost ≤ A i := γ.cost_le_leafCount.trans ((xorCost_mono (short i γ hγ)).trans (anc i))
  have hb := h.width.toPoly
  have steps := streams.flatMap hQ.short.weakenSub (f := fun i => Wires.operations word (o i) (A i) m)
    (Wires.poly_operations known hn.weaken hb.weaken ho.weaken hA.weaken .var (fun γ => wf _ _ γ.2.2) m)
    fun i γ hγ empty => GateSet.Wording.write_ne_nil (wf i γ hγ) Wires.qubit_injective
      ((Circ.anc_le_of_cost (List.forall_mem_singleton.2 (room i γ hγ))).trans_eq (by simp [Wires.spare]))
      (List.map_eq_nil_iff.1 (List.append_eq_nil_iff.1 empty).1)
  refine ⟨A, fun i => 5 * b i + (A i + 1) + (p i + 2) * (10 * gateBound (τ i) + τ i),
    (((PBd.const 5).mul h.width.bd).add (hA.bd.add (.const 1))).add
      ((h.factor.add (.const 2)).mul (((PBd.const 10).mul hτ.gateBound).add hτ)),
    ⟨hb.mk (ho.mk (((hn.nat_mul (.const 3)).nat_mul hb).nat_add hA.toPoly).nat_succ), steps⟩,
    fun i => ⟨Circ.anc_le_of_cost (room i), by dsimp only; omega, ?_⟩⟩
  have len : ((E i).flatMap (Wires.operations word (o i) (A i) m)).length ≤
      (E i).length * (10 * gateBound (τ i) + τ i) := by
    refine List.length_flatMap_le_mul fun γ hγ => ?_
    have within := γ.within_leafCount.mono (short i γ hγ)
    simp only [Gate.operations, List.length_append, List.length_map]
    exact add_le_add (GateSet.Wording.length_write within) ((List.length_filter_le ..).trans within.length_probed)
  refine (Nat.add_le_add_left (len.trans (Nat.mul_le_mul_right _ (length i)))
    (b i + o i + (n i * 3 * b i + (A i + 1)))).trans ?_
  dsimp only
  generalize 10 * gateBound (τ i) + τ i = g, A i + 1 = a
  nlinarith [le i, Nat.zero_le (N i * b i), Nat.zero_le ((n i + N i) * a), Nat.zero_le (n i * b i),
    Nat.zero_le (n i * ((p i + 2) * g))]

end

variable {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] {R : ∀ j, Trial (Y j)} (hN : Poly Q.par N)
  (inj : ∀ j j', Q.π j = Q.π j' → Q.all.inp j = Q.all.inp j' → j = j') {v : Q.all.ι → BinaryTree}
  (split : ∀ j, Q.all.inp j = Q.par.inp (Q.π j) ⫶ v j) [Sockets] [Extra.In (al := Sockets.allowed) 𝒢]
  (words : 𝒢.Worded table)
include hN inj split words

/-- A long circuit whose `w` cells hold the output at the end is written out; the input register holds `v j`. The cells
have `b ≥ m` qubits. -/
private theorem LStg.written {β : ∀ j, Lay (R j).T} {P : ∀ j, (R j).T → Prop} {w : Q.par.ι → ℕ}
    {output : ∀ j, ℕ → Y j → List Bool} (h : LStg Q False N S e (fun _ => .unit) ⊤ β P fun j => (R j).circuit)
    (finite : ∀ i, S i ≠ ⊤) (hm : PBd Q.par m) (hw : Poly Q.par w) (hβ : ∀ j, (β j).w = w (Q.π j))
    (rows : ∀ j t b, P j t → m (Q.π j) ≤ b → (β j).Row b t (output j b ((R j).out t)))
    (tidy : BitsOf Q.π P (fun j t s => (β j).bits t (true, s)) fun j => (R j).keeping.kept) :
    ∃ (C : Q.occ.ι → Common.QuantumCircuit 𝒢.Gate) (b q : Q.occ.ι → ℕ), PBd Q.occ q ∧ QuantumCircuit.Listed Q.occ C ∧
      ∀ i : Q.occ.ι,
      (C i ∈ 𝒢.forward table ∧ m i ≤ b i ∧ (C i).outputQubits = w i * b i) ∧ (C i).size ≤ (N i + e i + 1) * q i ∧
        (∀ s : ℕ, S i = s → (C i).SpaceAtMost ((s + e i + 1) * q i : ℕ)) ∧
        (C i).CarriesOut (fun j : Q.Over i => (v j).prefixCode) (fun j => R j) fun j => output j (b i) := by
  obtain ⟨b, n, p, D, streamed, hn, le, space, spares, run⟩ :=
    h.exists_gates hN (fun _ => rfl) hm (fun _ => .unit) inj
  have fine := h.fine
  have inside (i : Q.occ.ι) : w i ≤ e i := by
    obtain ⟨_, j, rfl⟩ := i
    exact (hβ j).ge.trans (h.tgt_le j)
  let _ := Sockets.allowed
  obtain ⟨c, fuel, hc, hf, load⟩ := streamed.exists_fills fine split
  obtain ⟨word, known⟩ := words
  have wf i := Circ.wf_cons.2
    ⟨wf_load (pos := streamed.pos i) (c := c i) (fuel := fuel i), (streamed.wf i).on Sum.inr_injective⟩
  obtain ⟨A, q, hq, listed, size⟩ := streamed.written fine known hn (by poly)
    (fun i => Nat.mul_le_mul_right _ ((inside i).trans (le i).2.1)) (streamed.load fine hc hf).2 wf
    (fun i => by simp [Circ.on]) true
  have cells (i : Q.occ.ι) : n i + N i + 1 ≤ (p i + 2) * (N i + e i + 1) := by
    nlinarith [(le i).2.2, Nat.zero_le (p i * e i)]
  have registers (i : Q.occ.ι) : b i + w i * b i + (A i + 1) ≤ (e i + 1) * q i := by
    nlinarith [(size i).2.1, Nat.mul_le_mul (inside i) (show b i ≤ q i by have := (size i).2.1; omega)]
  refine ⟨_, b, fun i => (p i + 2) * (q i + 1), (streamed.factor.add (.const 2)).mul (hq.add (.const 1)), listed,
    fun i => ⟨⟨fun g hg => (gate_circuit (wf i) g hg).imp_left (⟨_, known, ·⟩),
      (le i).1, rfl⟩,
      (size i).2.2.trans ((Nat.mul_le_mul (cells i) (Nat.le_add_right _ 1)).trans_eq (by ring)),
      fun s hs => (spaceLe_circuit (wf i)).mono
        (Nat.cast_le.2 ((Nat.add_le_add (space i s hs) (registers i)).trans ?_)), ?_⟩⟩
  · dsimp only
    ring_nf
    omega
  obtain ⟨final, compiles, ends⟩ := run i
  have row (j : Q.Over i) t (occurs : P j t) : (β j).w = w i ∧ (β j).Row (b i) t (output j (b i) ((R j).out t)) :=
    ⟨(hβ j).trans (congrArg w j.2), rows j t _ occurs ((congrArg m j.2).trans_le (le i).1)⟩
  refine carriesOut (final := final) (wf i) reads_load (spares_load (spares i (finite i))) (size i).1
    ⟨i.2.choose, i.2.choose_spec⟩ (fun j => (load i j).2.1)
    (compiles_load (input := fun j : Q.Over i => (v j).prefixCode) (first := fun _ _ => Cells.row [])
      (fun j j' e => Subtype.ext (inj _ _ (j.2.trans j'.2.symm) e)) (fun j => (load i j).1)
      (fun j => (load i j).2.2) (by simp [Cells.row]) (fun _ _ _ _ => rfl)
      (by simpa [Cells.row, Lay.seat_unit, Function.comp_def] using compiles)) ((inside i).trans (le i).2.1)
          (fun j t y hy => ?_)
    (only_seat (fun j t y hy => (ends j t y hy).imp_right (·.1)) (fun j => j.2 ▸ split j) row
      (tidy.pull (fun _ => i) fun j t occurs => ⟨j, t, j.2, occurs, rfl, rfl⟩))
  obtain ⟨occurs, place, -⟩ := ends j t y hy
  obtain ⟨width, short, bits⟩ := row j t occurs
  exact ⟨width ▸ short, fun c hc k hk => by simp [place, Lay.seat, width, hc, ← bits c (width ▸ hc) k hk]⟩

/-- A circuit that leaves no trash is written out; the output register consists of its cells, and at the end the local
cell is blank again. -/
theorem LStg.appliedOn {A B : Q.all.ι → Type} {α : ∀ j, Lay (A j)} {β : ∀ j, Lay (B j)} {P : ∀ j, B j → Prop}
    {U : ∀ j, Staged (A j) (B j)} (h : LStg Q False N S e α ⊤ β P U) (hm : PBd Q.par m)
    (hα : ∀ j, (α j).g = 0 ∧ (α j).Narrow (m (Q.π j))) (hβ : ∀ j, (β j).g = 0) :
    ∃ (C : Q.occ.ι → Common.QuantumCircuit 𝒢.Gate) (b q : Q.occ.ι → ℕ), PBd Q.occ q ∧ QuantumCircuit.Listed Q.occ C ∧
      ∀ i : Q.occ.ι,
      (C i ∈ 𝒢.forward table ∧ m i ≤ b i) ∧ (C i).size ≤ (N i + e i + 1) * q i ∧ ∀ src tgt,
        (∀ j a, (α j.1).Row (b i) a (src j a)) →
        (∀ j t, P j.1 t → (β j.1).Row (b i) t (tgt j t)) →
        (C i).AppliesOn (fun j : Q.Over i => (v j).prefixCode) (fun j => U j) src tgt := by
  obtain ⟨b, n, p, D, streamed, hn, le, -, -, run⟩ :=
    h.exists_gates hN (fun j => (hα j).1) hm (fun j => (hα j).2) inj
  have fine := h.fine
  have src_le := h.src_le
  have tgt_le := h.tgt_le
  have src_inj := h.src_inj
  let _ := Sockets.allowed
  obtain ⟨c, fuel, hc, hf, load⟩ := streamed.exists_fills fine split
  have room (i : Q.occ.ι) : e i * b i ≤ n i * b i := Nat.mul_le_mul_right _ (le i).2.1
  obtain ⟨word, known⟩ := words
  have wf i := Wires.wf_framed (pos := streamed.pos i) (c := c i) (fuel := fuel i) (streamed.wf i)
  obtain ⟨a, q, hq, listed, size⟩ := streamed.written fine known hn (by poly)
    room (streamed.framed fine hc hf) wf (fun i => Wires.length_framed.le) false
  refine ⟨_, b, fun i => (p i + 2) * q i, (streamed.factor.add (.const 2)).mul hq, listed, fun i =>
    ⟨⟨fun g hg => (gate_circuit (wf i) g hg).imp_left (⟨_, known, ·⟩), (le i).1⟩,
    (size i).2.2.trans ((Nat.mul_le_mul_right _ (show _ ≤ (N i + e i + 1) * (p i + 2) by
      nlinarith [(le i).2.2, Nat.zero_le (p i * e i)])).trans_eq (mul_assoc ..)), fun src tgt hsrc htgt => ?_⟩⟩
  obtain ⟨final, compiles, ends⟩ := run i
  have fits {C : Type} {γ : Lay C} {x u} (row : γ.Row (b i) x u) (j : Q.Over i) (few : γ.w ≤ e (Q.π j)) :
      u.length ≤ e i * b i := row.short.trans (Nat.mul_le_mul_right _ (few.trans_eq (congrArg e j.2)))
  have framed := Wires.compiles_framed (pos := streamed.pos i) (input := fun j : Q.Over i => (v j).prefixCode)
    (first := fun j x => Cells.row (src j x)) (fun j j' e => Subtype.ext (inj _ _ (j.2.trans j'.2.symm) e))
    (fun j => (load i j).1) (fun j => (load i j).2.2) (by simp +contextual [Cells.row]) ?_
    (by simpa [fun j a => (hsrc j a).seat (n := n i) (hα j).1] using compiles)
  · refine appliesOn (wf i) Wires.reads_framed (size i).1 (fun j => (load i j).2.1) (room i)
      (fun j a => fits (hsrc j a) j (src_le j)) framed ?_
    simp only [Option.mem_def, Option.map_eq_some_iff]
    rintro j t _ ⟨y, hy, rfl⟩
    obtain ⟨occurs, place, -⟩ := ends j t y hy
    exact ⟨fits (htgt j t occurs) j (tgt_le j), by rw [place, (htgt j t occurs).seat (hβ j)]; simp⟩
  · intro j x x' same
    refine Subtype.mk.inj (src_inj j ⟨x, trivial⟩ ⟨x', trivial⟩ (fun c hc => funext fun k => ?_)
      fun _ hc => absurd hc ((hα j).1 ▸ Nat.not_lt_zero _))
    change (α j).work x c k = (α j).work x' c k
    obtain inside | outside := lt_or_ge k (b i)
    · have cell : c < n i := hc.trans_le (((src_le j).trans_eq (congrArg e j.2)).trans (le i).2.1)
      rw [← (hsrc j x).bits c hc k inside, ← (hsrc j x').bits c hc k inside]
      simpa [Cells.row] using congrFun same ⟨((.work, c), k), cell, inside⟩
    · have far : m (Q.π j) ≤ k := ((congrArg m j.2).trans_le (le i).1).trans outside
      rw [((hα j).2 x c k far).1, ((hα j).2 x' c k far).1]

variable {β : ∀ j, Lay (R j).T} {P : ∀ j, (R j).T → Prop} {w : Q.par.ι → ℕ} {output : ∀ j, ℕ → Y j → List Bool}
  (h : CStg Q False N W (fun _ => .unit) ⊤ β P fun j => (R j).circuit) (hm : PBd Q.par m) (hw : Poly Q.par w)
  (hβ : ∀ j, (β j).w = w (Q.π j)) (rows : ∀ j t b, P j t → m (Q.π j) ≤ b → (β j).Row b t (output j b ((R j).out t)))
  (tidy : BitsOf Q.π P (fun j t s => (β j).bits t (true, s)) fun j => (R j).keeping.kept)
include h hm hw hβ rows tidy

/-- A uniform circuit that measures is written out. -/
private theorem CStg.written :
    ∃ (C : Q.occ.ι → Common.QuantumCircuit 𝒢.Gate) (b q : Q.occ.ι → ℕ), PBd Q.occ q ∧ QuantumCircuit.Listed Q.occ C ∧
      ∀ i : Q.occ.ι,
      (C i ∈ 𝒢.forward table ∧ m i ≤ b i ∧ (C i).outputQubits = w i * b i) ∧ (C i).size ≤ (N i + W i + 1) * q i ∧
        (C i).SpaceAtMost ((W i + 1) * q i : ℕ) ∧
        (C i).CarriesOut (fun j : Q.Over i => (v j).prefixCode) (fun j => R j) fun j => output j (b i) := by
  obtain ⟨-, p, hp, h⟩ := h
  obtain ⟨C, b, q, hq, listed, carries⟩ :=
    LStg.written hN inj split words h (fun _ => ENat.natCast_ne_top _) hm hw hβ rows tidy
  have factor := ((PBd.const 2).mul (hp.bd.weakenSub (R := (· ∈ Set.range Q.π)))).add (.const 5)
  have window (i : Q.occ.ι) : N i + (p i + 2) * (W i + 1) + 1 ≤ (2 * p i + 5) * (N i + W i + 1) := by
    ring_nf
    omega
  have space (i : Q.occ.ι) : (p i + 2) * (W i + 1) + (p i + 2) * (W i + 1) + 1 ≤ (W i + 1) * (2 * p i + 5) := by
    ring_nf
    omega
  refine ⟨C, b, fun i => (2 * p i + 5) * q i, factor.mul hq, listed, fun i => ?_⟩
  obtain ⟨wide, short, narrow, carried⟩ := carries i
  exact ⟨wide, short.trans ((Nat.mul_le_mul_right _ (window i)).trans_eq (by ring)),
    (narrow _ rfl).mono (Nat.cast_le.2 ((Nat.mul_le_mul_right _ (space i)).trans_eq (mul_assoc ..))), carried⟩

/-- The closing over the gates `𝒢`. One program is given `x i`, from which the parameters `φ i` are computed, and
computes the operations one after the other. The output register consists of `w` cells of `b ≥ m` qubits. -/
theorem CStg.constructs {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {sz : ι → ℕ}
    {φ : ι → Q.occ.ι} (hφ : (Tape.shown x sz).Le Q.occ φ) (hx : PBd (Tape.bare sz) fun i => leafCount (x i)) :
    ∃ᵈ (s : Tape.Source) (c : ℕ), ∀ i, ∃ (C : Common.QuantumCircuit 𝒢.Gate) (b : ℕ),
      (C ∈ 𝒢.forward table ∧ m (φ i) ≤ b ∧ C.outputQubits = w (φ i) * b) ∧
        C.IsUniform s.det (x i) ((sz i + 2) ^ c : ℕ) ∧
        C.size ≤ (N (φ i) + W (φ i) + 1) * (sz i + 2) ^ c ∧ C.SpaceAtMost ((W (φ i) + 1) * (sz i + 2) ^ c : ℕ) ∧
          C.CarriesOut (fun j : Q.Over (φ i) => (v j).prefixCode) (fun j => R j) fun j => output j b := by
  obtain ⟨C, b, q, hq, listed, carries⟩ := CStg.written hN inj split words h hm hw hβ rows tidy
  obtain ⟨s, c, lists⟩ := listed.exists_listedBy h.fine.short.weakenSub hq hφ hx
  refine ⟨s, c, fun i => ?_⟩
  obtain ⟨wide, size, space, carries⟩ := carries (φ i)
  obtain ⟨listed, factor⟩ := lists i
  exact ⟨C (φ i), _, wide, listed, size.trans (Nat.mul_le_mul_left _ factor),
    space.mono (Nat.cast_le.2 (Nat.mul_le_mul_left _ factor)), carries⟩

end QL
