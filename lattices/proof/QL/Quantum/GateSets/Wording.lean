/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Elementary
public import QL.Quantum.GateSets.Templates.Letters
import Batteries.Data.BitVec.Lemmas
import QL.Comb.List.Blocks
public import QL.Ket.Operator.Embeds

/-! # Circuits over the gates of the machine are written over a set of gates of P01 Definition A.8

Each gate is replaced by its word, which borrows one further qubit. -/

public section

namespace QL

open Crypto Matrix Common

/-- A time in a list of blocks lies in one block. -/
theorem List.exists_block {α β : Type} (F : α → List β) : ∀ (l : List α) (t : ℕ), ∃ u ≤ l.length,
    (∀ x ∈ (l.flatMap F).take (t + 1), ∃ a ∈ l.take (u + 1), x ∈ F a) ∧
      ∀ x ∈ (l.flatMap F).drop t, ∃ a ∈ l.drop u, x ∈ F a
  | [], _ => ⟨0, le_rfl, by simp, by simp⟩
  | a :: l, t => by
    by_cases inside : t < (F a).length
    · refine ⟨0, Nat.zero_le _, fun x hx => ⟨a, .head _, ?_⟩, fun x hx => List.mem_flatMap.1 (List.mem_of_mem_drop hx)⟩
      rw [List.flatMap_cons, List.take_append_of_le_length inside] at hx
      exact List.mem_of_mem_take hx
    obtain ⟨u, le, before, after⟩ := exists_block F l (t - (F a).length)
    refine ⟨u + 1, Nat.succ_le_succ le, fun x hx => ?_, fun x hx => ?_⟩
    · rw [List.flatMap_cons, List.take_append, List.mem_append] at hx
      obtain hx | hx := hx
      · exact ⟨a, .head _, List.mem_of_mem_take hx⟩
      · obtain ⟨b, hb, mem⟩ := before x (by rwa [← Nat.sub_add_comm (not_lt.1 inside)])
        exact ⟨b, .tail _ hb, mem⟩
    · rw [List.flatMap_cons, List.drop_append, List.drop_eq_nil_of_le (not_lt.1 inside), List.nil_append] at hx
      exact after x hx

variable {n m : ℕ}

/-- Further qubits in the state `0` are idle. -/
theorem embeds_castLE (le : n ≤ m) (V : Matrix (BitVec n) (BitVec n) ℂ) :
    Ket.Embeds (BitVec.setWidth m) (onQubits V (Fin.castLE le)) V :=
  funext (setWidth_eq_setBits le) ▸ onQubits_mul_setBits (Fin.castLE_injective le) V 0

/-- The qubits of the gate among `m > n` qubits, and the qubit `n`. -/
@[expose] def Placed.lend (lt : n < m) (p : Placed n) : Fin (p.gate.numQubits + 1) → Fin m :=
  Fin.snoc (α := fun _ => Fin m) (Fin.castLE lt.le ∘ p.qubit) ⟨n, lt⟩

theorem Placed.lend_injective (lt : n < m) (p : Placed n) : (p.lend lt).Injective :=
  Fin.snoc_injective_iff.2 ⟨(Fin.castLE_injective _).comp p.distinct,
    fun ⟨j, e⟩ => (p.qubit j).2.ne (congrArg Fin.val e)⟩

namespace GateSet.Wording

variable {𝒢 : GateSet} (W : 𝒢.Wording) (lt : n < m)

/-- The word for the gate `p`; it borrows the qubit `n`. -/
@[expose] noncomputable def gate (p : Placed n) : List (Placed m 𝒢.Gate) :=
  (W.word p.gate).map (·.move (p.lend_injective lt))

/-- No gate of the machine is the identity. -/
theorem gate_ne_nil (p : Placed n) : W.gate lt p ≠ [] := fun empty => by
  have same := W.exact p.gate
  rw [List.map_eq_nil_iff.1 empty] at same
  have ones : pick Fin.castSucc (.allOnes (p.gate.numQubits + 1)) = .allOnes _ := by
    ext j hj
    simp [pick, BitVec.getElem_ofFnLE]
  have entry : p.gate.mat (.allOnes _) (.allOnes _) = 1 := by
    simpa [circuitOperator, onQubits, AgreeOff, ones] using (congrFun₂ same (.allOnes _) (.allOnes _)).symm
  generalize p.gate = g at entry
  cases g <;> simp +decide [Crypto.Gate.mat, classicalU, Complex.ext_iff] at entry
  linarith [Real.sqrt_nonneg 2]

/-- The words for the gates, one after the other. -/
@[expose] noncomputable def list (l : List (Placed n)) : List (Placed m 𝒢.Gate) := l.flatMap (W.gate lt)

theorem length_list (l : List (Placed n)) : (W.list lt l).length ≤ 10 * l.length :=
  (List.length_flatMap_le_mul fun p _ => (List.length_map _).trans_le (W.short p.gate)).trans_eq (mul_comm ..)

theorem circuitOp_list (l : List (Placed n)) :
    circuitOperator (W.list lt l) = onQubits (circuitOperator l) (Fin.castLE lt.le) := by
  induction l with
  | nil => exact (onQubits_one _).symm
  | cons p l ih =>
    have own : p.lend lt ∘ Fin.castSucc = Fin.castLE lt.le ∘ p.qubit := Fin.snoc_comp_castSucc
    rw [list, List.flatMap_cons, circuitOp_append, ← list, ih, gate, circuitOp_move, W.exact,
      onQubits_onQubits (p.lend_injective lt), own, circuitOperator, onQubits_mul (Fin.castLE_injective _),
      onQubits_onQubits (Fin.castLE_injective _)]
    rfl

/-- The words act as the gates, the further qubits holding `0`. -/
theorem embeds_list (l : List (Placed n)) :
    Ket.Embeds (BitVec.setWidth m) (circuitOperator (W.list lt l)) (circuitOperator l) :=
  W.circuitOp_list lt l ▸ embeds_castLE lt.le _

variable {W lt} in
theorem qubit_gate {p : Placed n} {g} (h : g ∈ W.gate lt p) {q} (hq : q ∈ Set.range g.qubit) :
    q.1 = n ∨ ∃ i ∈ Set.range p.qubit, Fin.castLE lt.le i = q := by
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
  obtain ⟨j, rfl⟩ := hq
  change (p.lend lt (g.qubit j)).1 = n ∨ ∃ i ∈ _, _ = p.lend lt (g.qubit j)
  cases g.qubit j using Fin.lastCases <;> simp [Placed.lend]

theorem target_gate {W : 𝒢.Wording} {lt : n < m} {p : Placed n} {g} (h : g ∈ W.gate lt p) {q}
    (hq : q ∈ Common.target g) :
    q.1 = n ∨ ∃ i ∈ Common.target p, Fin.castLE lt.le i = q := by
  obtain ⟨g, mem, rfl⟩ := List.mem_map.1 h
  obtain ⟨j, hj, rfl⟩ := target_comp g (p.lend_injective lt) ▸ hq
  cases j using Fin.lastCases with
  | last => simp [Placed.lend]
  | cast j => exact .inr ⟨_, ⟨j, W.target _ g mem j hj, rfl⟩, by simp [Placed.lend]⟩

/-! ## The program -/

/-- The words, in the order of the numbers of the gates of the machine. -/
private noncomputable def numbered : List (List (BinaryTree × List ℕ)) :=
  [Crypto.Gate.x, .h, .s, .t, .cnot, .ccx].map fun g => (W.word g).map Placed.numbered

/-- The table that a program knows: the words, the gate of order 16 and its inverse, the controlled Hadamard gate, the
inverses of all gates. -/
noncomputable def table : BinaryTree := enc (W.numbered, W.phase, W.inv W.phase, W.had, List.ofFn (n := 𝒢.card) W.inv)

/-- The table in numbers. -/
@[expose] noncomputable def numbers : List (List (ℕ × List ℕ)) × ℕ × ℕ × ℕ × List ℕ :=
  ([Crypto.Gate.x, .h, .s, .t, .cnot, .ccx].map fun g => (W.word g).map fun p => (p.gate.1, .ofFn fun j => p.qubit j),
    W.phase.1, (W.inv W.phase).1, W.had.1, .ofFn fun g => (W.inv g).1)

theorem table_eq : W.table = enc W.numbers := by
  refine congrArg₂ _ ?_ (congrArg (_ ⫶ _ ⫶ _ ⫶ ·) ?_)
  · simp only [numbered, numbers, enc_eq_list, List.map_map, Function.comp_def]
    rfl
  · simp only [numbers, enc_eq_list]
    exact congrArg _ (List.map_ofFn.trans (List.map_ofFn (f := fun g => (W.inv g).1) (g := enc)).symm)

/-- The table shows codes of gates only. -/
theorem table_eq_iff {𝒢' : GateSet} {W' : 𝒢'.Wording} : W.table = W'.table ↔
    (∀ g, (W.word g).map enc = (W'.word g).map enc) ∧ enc W.phase = enc W'.phase ∧
      enc (W.inv W.phase) = enc (W'.inv W'.phase) ∧ enc W.had = enc W'.had ∧
      enc (List.ofFn (n := 𝒢.card) W.inv) = enc (List.ofFn (n := 𝒢'.card) W'.inv) := by
  have words : enc W.numbered = enc W'.numbered ↔ ∀ g, (W.word g).map enc = (W'.word g).map enc := by
    simp only [numbered, enc_eq_list, List.map_map, Function.comp_def, Placed.enc_numbered,
      BinaryTree.list_injective.eq_iff, List.map_inj_left]
    exact ⟨fun same g => same g (by cases g <;> simp), fun same g _ => same g⟩
  rw [← words]
  exact ⟨fun same => ⟨congrArg BinaryTree.hd same, congrArg (·.tl.hd) same, congrArg (·.tl.tl.hd) same,
      congrArg (·.tl.tl.tl.hd) same, congrArg (·.tl.tl.tl.tl) same⟩,
    fun ⟨a, b, c, d, e⟩ => congrArg₂ _ a (congrArg₂ _ b (congrArg₂ _ c (congrArg₂ _ d e)))⟩

private theorem names {γ γ' : 𝒢.Gate} {U} (inverts : 𝒢.Inverts γ γ') (two : 𝒢.arity γ = 2)
    (mat : ∀ y x, 𝒢.mat γ (Common.word _ y) (Common.word _ x) = U (Common.word 2 y) (Common.word 2 x)) :
    @Extra.Names 𝒢.extra (enc γ ⫶ enc γ') U := by
  have is {k} (e : 𝒢.arity γ = k) : 𝒢.extra.env.Is ⟨enc γ ⫶ enc γ', 0, k⟩ false (𝒢.mat γ) := e ▸ is_foreign
  exact @Extra.Names.mk 𝒢.extra _ _ ⟨γ, γ', by rw [foreign, two], inverts⟩
    ⟨rfl, rfl, fun _ _ _ => ((is two).2.2 ..).trans (mat ..)⟩

variable {W} {table : BinaryTree} (known : W.table = table) {Γ : Ctx} {n m : Γ.ι → ℕ}
include known

theorem poly_gate {lt : ∀ i, n i < m i} {p : ∀ i, Placed (n i)} (hn : Poly Γ n) (hp : Poly Γ p) :
    Poly Γ fun i => W.gate (lt i) (p i) := by
  have words : Poly Γ fun _ => W.numbered := (Poly.const table).val_hd.of_enc fun _ => known ▸ rfl
  have number : Poly Γ fun i => Gates.number (p i).gate := hp.placed_gate.of_enc fun _ => rfl
  have word : Poly Γ fun i => (W.word (p i).gate).map Placed.numbered :=
    (words.list_getD number .nil).congr fun i => by cases (p i).gate <;> rfl
  have wires : Poly Γ fun i => (List.ofFn (p i).qubit).map Fin.val ++ [n i] :=
    (hp.placed_qubits.list_map Poly.var.fin_val).list_append (hn.cons .nil)
  have moved := word.list_map
    (f := fun i g => (g.1, g.2.map fun j => ((List.ofFn (p i).qubit).map Fin.val ++ [n i]).getD j 0))
    (Poly.var.fst.mk (Poly.var.snd.list_map (wires.weaken.weaken.list_getD .var (.const 0))))
  refine moved.of_enc fun i => ?_
  have wire (j : Fin ((p i).gate.numQubits + 1)) :
      ((List.ofFn (p i).qubit).map Fin.val ++ [n i]).getD j 0 = (p i).lend (lt i) j := by
    cases j using Fin.lastCases <;> simp [Placed.lend]
  simp only [gate, enc_eq_list, List.map_map]
  refine congrArg _ (List.map_congr_left fun g _ => .trans ?_ (Placed.enc_numbered _))
  exact congrArg enc (Prod.ext rfl ((List.map_ofFn ..).trans (congrArg _ (funext fun j => wire (g.qubit j)))))

theorem isPhase16 : @Extra.Names 𝒢.extra (table.tl.hd ⫶ table.tl.tl.hd) phase16 :=
  known ▸ names (W.inverts _) W.phase_arity W.phase_mat

theorem isHadamard : @Extra.Names 𝒢.extra (table.tl.tl.tl.hd ⫶ table.tl.tl.tl.hd) controlledHadamard :=
  known ▸ names ⟨rfl, fun y x => by rw [W.had_mat, W.had_mat]; exact (congrFun₂ adjoint_controlledHadamard ..).symm⟩
    W.had_arity W.had_mat

theorem poly_had : Poly Γ fun _ => W.had :=
  (Poly.const table).val_tl.val_tl.val_tl.val_hd.of_enc fun _ => known ▸ rfl

theorem poly_inv {γ : Γ.ι → 𝒢.Gate} (h : Poly Γ γ) : Poly Γ fun i => W.inv (γ i) := by
  have inverses : Poly Γ fun _ => List.ofFn (n := 𝒢.card) W.inv :=
    (Poly.const table).val_tl.val_tl.val_tl.val_tl.of_enc fun _ => known ▸ rfl
  exact (inverses.list_getD (Poly.fin_val (n := fun _ => 𝒢.card) h) h).congr fun i =>
    (List.getD_eq_getElem _ _ (List.length_ofFn.symm ▸ (γ i).2)).trans (List.getElem_ofFn _)

/-- A gate is carried out as the foreign gate with its name. -/
theorem native {S} {al : Allowed} {good : 𝒢.Gate → Prop} (allows : ∀ γ, good γ → al.ok (foreign γ (W.inv γ)) false) :
    @Gates.Native _ _ _ _ ⟨𝒢.extra.env, S⟩ al good := by
  let _ : Extra := ⟨𝒢.extra.env, S⟩
  let own {n} (p : Placed n 𝒢.Gate) : QL.Gate (Fin n) := .ext (foreign p.gate (W.inv p.gate)) false [] (.ofFn p.qubit)
  refine ⟨fun _ l hl => ⟨fun _ p => [own p], hl.list_flatMap (.cons (.gate_ext (Foreign.poly_of
    (Poly.var.placed_gate.enc.val_cons (poly_inv known Poly.var.placed_gate).enc) (.const 0)
    (Poly.var.placed_qubits.list_length.congr fun _ => List.length_ofFn)) (.const false) .nil
    Poly.var.placed_qubits) .nil), fun _ p fine => ⟨?_, ?_⟩⟩⟩
  · exact List.forall_mem_singleton.2 ⟨allows _ fine, rfl, List.length_ofFn, .nil, List.nodup_ofFn.2 p.distinct, nofun⟩
  · simpa [gatesOp, wordProd, circuitOperator] using Gate.op_ext_placed (p := p) (same := by exact is_foreign)

end GateSet.Wording

/-- `table` is the table of some words for the gates of the machine. -/
@[expose] def GateSet.Worded (𝒢 : GateSet) (table : BinaryTree) : Prop := ∃ W : 𝒢.Wording, W.table = table

theorem GateSet.Worded.isPhase16 {𝒢 : GateSet} {table : BinaryTree} (h : 𝒢.Worded table) :
    @Extra.Names 𝒢.extra (table.tl.hd ⫶ table.tl.tl.hd) phase16 := have ⟨_, known⟩ := h; Wording.isPhase16 known

/-- The controlled Hadamard gate of the set is applied as it is. -/
theorem GateSet.Worded.had {𝒢 : GateSet} {table : BinaryTree} (h : 𝒢.Worded table) : @Extra.Had 𝒢.extra :=
  have ⟨_, known⟩ := h; @Extra.Names.had 𝒢.extra _ (Wording.isHadamard known)

theorem GateSet.Worded.native {𝒢 : GateSet} {table : BinaryTree} (h : 𝒢.Worded table) :
    @Gates.Native 𝒢.Gate _ _ _ 𝒢.extra 𝒢.extra.allowed ⊤ :=
  have ⟨W, known⟩ := h; Wording.native known fun γ _ => ⟨_, _, rfl, W.inverts γ⟩

/-- The names of the gates are not longer than the table, up to a constant factor. -/
theorem GateSet.Worded.leafCount_gate_le {𝒢 : GateSet} {table : BinaryTree} (h : 𝒢.Worded table) (g : 𝒢.Gate) :
    leafCount g ≤ 2 * leafCount table + 1 := by
  obtain ⟨W, rfl⟩ := h
  have few : 𝒢.card ≤ leafCount W.table :=
    (List.length_ofFn.ge.trans (length_lt_leafCount (List.ofFn (n := 𝒢.card) W.inv)).le).trans
      (by change _ ≤ _ + (_ + (_ + (_ + leafCount (List.ofFn W.inv)))); omega)
  exact leafCount_nat_le_of_lt ((g.2.trans_le few).trans Nat.lt_two_pow_self)

theorem GateSet.Elementary.exists_worded {𝒢 : GateSet} (h : 𝒢.Elementary) : ∃ table, 𝒢.Worded table :=
  have ⟨W⟩ := h.nonempty_wording
  ⟨_, W, rfl⟩

/-- The words for `nine`: a gate is written as its number and its qubits; S is T twice. -/
@[expose] def GateSet.nineNumbers : List (List (ℕ × List ℕ)) × ℕ × ℕ × ℕ × List ℕ :=
  ([[(0, [0])], [(1, [0])], [(2, [0]), (2, [0])], [(2, [0])], [(3, [0, 1])], [(4, [0, 1, 2])]], 6, 8, 5,
    [0, 1, 7, 3, 4, 5, 8, 2, 6])

/-- The table for `nine`. -/
@[expose] def GateSet.nineTable : BinaryTree := enc nineNumbers

theorem GateSet.worded_nine : nine.Worded nineTable := by
  let own (i : Fin 9) (n : ℕ) : List (Placed (nine.arity i + 1) nine.Gate) :=
    .replicate n ⟨i, Fin.castSucc, Fin.castSucc_injective _⟩
  have target (i : Fin 9) (n : ℕ) {control : Fin (nine.arity i) → Bool}
      (keeps : ∀ j x y, control j → nine.mat i x y ≠ 0 → x[j] = y[j]) :
      ∀ p ∈ own i n, ∀ j, j.castSucc ∈ Common.target p → control j = false := by
    intro p mem j hj
    obtain rfl := List.eq_of_mem_replicate mem
    obtain ⟨_, changes, e⟩ := hj
    obtain rfl := Fin.castSucc_injective _ e
    exact Bool.eq_false_iff.2 fun h => @of_decide_eq_false _ (_) changes fun x y => keeps _ x y h
  have twice : Crypto.Gate.t.mat * Crypto.Gate.t.mat = Crypto.Gate.s.mat := by
    have two (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by decide +revert
    ext x y
    obtain rfl | rfl := two x <;> obtain rfl | rfl := two y <;> simp [Crypto.Gate.mat, mul_apply, ← sq, ← Lang.ω₈.eq_1]
  refine ⟨⟨fun | .x => own 0 1 | .h => own 1 1 | .s => own 2 2 | .t => own 2 1 | .cnot => own 3 1 | .ccx => own 4 1,
    fun g => ?_, fun g => ?_, fun g => ?_, (6 : Fin 9), rfl, fun _ _ => rfl, (5 : Fin 9), rfl, fun _ _ => rfl,
    nineInv, fun γ => ?_, rfl⟩, rfl⟩
  · cases g <;> exact List.length_replicate.trans_le (by omega)
  · cases g with
    | s =>
      rw [← twice, onQubits_mul (Fin.castSucc_injective _)]
      exact congrArg (· * _) (Matrix.one_mul _)
    | _ => exact Matrix.one_mul _
  · have keeps := Gates.Lawful.keeps (G := Crypto.Gate)
    cases g
    exacts [target 0 1 (keeps .x), target 1 1 (keeps .h), target 2 2 (keeps .t), target 2 1 (keeps .t),
      target 3 1 (keeps .cnot), target 4 1 (keeps .ccx)]
  · obtain ⟨e, adjoint⟩ := nine_adjoint γ
    have cast (l) : (Common.word _ l).cast e = Common.word _ l := by ext; simp [Common.word]
    exact ⟨e, fun y x => by rw [adjoint, cast, cast, conjTranspose_apply]⟩

end QL
