/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Gates.Table
public import QL.Quantum.Play.Orders
import QL.Quantum.Expand.Routine
import Crypto.Words.Pack

/-! # One table of words for the gates of a set

The law of a circuit whose gates are replaced by the words, and the program that writes the table. -/

public section

namespace QL

open Crypto Quantum Matrix Ket Density Common Expand

private theorem mixed_zero {n : ℕ} : mixed (fun _ : Unit => Pi.single (0 : BitVec n) 1) = QState.basis 0 := by
  ext x y
  simp only [mixed, QState.basis, Pi.single_apply, of_apply, ite_and, Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> simp

private theorem yields_pure {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {n : ℕ} {C : Density.StepList n G}
    (pure : ∀ s ∈ C, s.Pure) (out : List (Fin n)) : Yields (fun _ : Unit => C.matrix *ᵥ Pi.single 0 1)
      (fun y => out.map (y[·])) ((results out (C.act (.basis 0))).map List.ofFn) := by
  rw [← mixed_zero, StepList.act_mixed pure]
  exact yields_results (by simp only [nsq_mulVec_of_isometry _ (StepList.isUnitary C)]; simp) out

private theorem extend_copies_zero (a k b : ℕ) : (copies (.basis (0 : BitVec a)) k).extend b = .basis 0 := by
  have zero (x : BitVec (a * k)) : (∀ j, blocks x j = 0) ↔ x = 0 :=
    have blank (j) : blocks (0 : BitVec (a * k)) j = 0 := by ext; simp [blocks]
    ⟨fun all => (pack_blocks x).symm.trans
      ((congrArg pack (funext fun j => (all j).trans (blank j).symm)).trans (pack_blocks 0)), fun e => e ▸ blank⟩
  have copied : copies (.basis (0 : BitVec a)) k = .basis 0 := by
    ext x y
    simp only [copies, QState.basis, of_apply, Finset.prod_boole, Finset.mem_univ, true_imp_iff, forall_and, zero]
  rw [copied, ← mixed_zero, extend_mixed, ← mixed_zero]
  simp only [funMatrix_mulVec_single, BitVec.setWidth_zero, BitVec.ofNat_eq_ofNat]

namespace Common.WordTable

variable {G : Type} [Gates G] [Gates.Matrices G] {δ : ℝ} (W : WordTable G δ) {a n : ℕ}

/-- The law of the outcomes when the circuit `R` is run by words, on the first of `n` qubits. -/
@[expose] noncomputable def law (R : Routine a G) (fits : a * R.copyCount + R.zeroQubits ≤ n) : PMF (List Bool) :=
  Play.born ((R.circuit.map (Step.along (Fin.castLEEmb fits))).flatMap W.gates) (R.out.map (Fin.castLE fits))

/-- The errors of the words add up. -/
theorem tv_law_le [Gates.Lawful G] (h₀ : 0 ≤ δ) {R : Routine a G} (gates : ∀ i, .measure i ∉ R.circuit)
    (fits : a * R.copyCount + R.zeroQubits ≤ n) :
    (W.law R fits).totalVariation (R.law (.basis 0)) ≤ R.circuit.length * δ := by
  have pure : ∀ s ∈ R.circuit, s.Pure := by rintro (_ | _ | i) hs; exacts [trivial, trivial, gates i hs]
  let e := Fin.castLEEmb fits
  have words := W.near_circuit h₀ (R.circuit.map (Step.along e))
  have spelt := yields_pure (C := ((R.circuit.map (Step.along e)).flatMap W.gates).map .gate)
    (List.forall_mem_map.2 fun _ _ => trivial) (R.out.map e)
  have exact := yields_pure pure R.out
  rw [List.length_map, StepList.matrix_along] at words
  rw [StepList.matrix_gates] at spelt
  rw [Routine.law, extend_copies_zero]
  refine Yields.tv_le words (by simp) spelt ?_
  have inj : (setBits e · (0 : BitVec n)).Injective := fun u v same => by
    simpa [pick_setBits e.injective] using congrArg (pick e) same
  refine ((Yields.funMatrix inj).2 (exact.congr fun _ u _ => ?_)).of_eq fun _ => ?_
  · rw [List.map_map]
    exact List.map_congr_left fun j _ => (getElem_setBits_at e.injective u 0 j rfl).symm
  · rw [mulVec_mulVec, ← onQubits_mul_setBits e.injective, ← mulVec_mulVec, funMatrix_mulVec_single]
    exact congrArg (_ *ᵥ Pi.single · 1) ((BitVec.setWidth_zero ..).symm.trans (setWidth_eq_setBits fits 0))

end Common.WordTable

/-! ## The table -/

namespace Play

variable {G : Type} [Gates G] [Enc G]

/-- The place of the qubit number `j` of the letter `p`; the first qubit stands for those that it does not have. -/
@[expose] def place {k : ℕ} (p : Placed k) (j : ℕ) : ℕ :=
  (List.ofFn fun i => (p.qubit i).1).getD j ((List.ofFn fun i => (p.qubit i).1).getD 0 0)

/-- The row for the letter `p` in the word for `g` or its inverse: the first two numbers of the lines for which it is
meant, the gate of the machine, and the places of its qubits among those of `g`. -/
@[expose] def row (inv : Bool) (g : G) (p : Placed (Gates.arity g)) : List ℕ :=
  [bif inv then 2 else 1, gateNumber g, Gates.number p.gate + 1, place p 0, place p 1, place p 2]

private theorem place_eq {k : ℕ} (p : Placed k) (j : Fin p.gate.numQubits) : place p j = p.qubit j :=
  (List.getD_eq_getElem _ _ (by simp)).trans (List.getElem_ofFn _)

private theorem exists_place {k : ℕ} (p : Placed k) (j : ℕ) : ∃ i, place p j = p.qubit i := by
  by_cases used : j < p.gate.numQubits
  · exact ⟨_, place_eq p ⟨j, used⟩⟩
  have pos : 0 < p.gate.numQubits := by cases p.gate <;> decide
  exact ⟨⟨0, pos⟩, (List.getD_eq_default _ _ (by simpa using used)).trans
    ((List.getD_eq_getElem _ _ (by simpa)).trans (List.getElem_ofFn _))⟩

/-- The rows `tab` hold the words: those that are meant for a gate or its inverse spell its word. -/
@[expose] def Holds (tab : List (List ℕ)) (word : Bool → ∀ g : G, List (Placed (Gates.arity g))) : Prop :=
  (∀ v ∈ tab, ∃ inv, ∃ g : G, ∃ p, v = row inv g p) ∧ ∀ inv g,
    (tab.filter fun v => v.getD 0 0 = (bif inv then 2 else 1) ∧ v.getD 1 0 = gateNumber g) =
      (word inv g).map (row inv g)

/-- The rows for the gates in `l`. -/
private def table (l : List G) (word : Bool → ∀ g : G, List (Placed (Gates.arity g))) : List (List ℕ) :=
  l.flatMap fun g => (word false g).map (row false g) ++ (word true g).map (row true g)

private theorem holds_table [Enc.Injective G] {l : List G} (all : ∀ g, g ∈ l) (once : l.Nodup) (word) :
    Holds (table l word) word := by
  classical
  refine ⟨fun v hv => ?_, fun inv g => ?_⟩
  · simp only [table, List.mem_flatMap, List.mem_append, List.mem_map] at hv
    obtain ⟨g, -, ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩⟩ := hv <;> exact ⟨_, g, p, rfl⟩
  obtain ⟨before, after, rfl⟩ := List.append_of_mem (all g)
  have meant (inv' g') : (((word inv' g').map (row inv' g')).filter fun v =>
      v.getD 0 0 = (bif inv then 2 else 1) ∧ v.getD 1 0 = gateNumber g) =
        if inv' = inv ∧ g' = g then (word inv' g').map (row inv' g') else [] := by
    split
    · next same => exact List.filter_eq_self.2 (List.forall_mem_map.2 fun p _ => by simp [row, same.1, same.2])
    · next other =>
      refine List.filter_eq_nil_iff.2 (List.forall_mem_map.2 fun p _ => ?_)
      cases inv <;> cases inv' <;> simp_all [row, gateNumber_injective.eq_iff]
  have others {l : List G} (off : g ∉ l) : ((table l word).filter fun v =>
      v.getD 0 0 = (bif inv then 2 else 1) ∧ v.getD 1 0 = gateNumber g) = [] := by
    rw [table, List.filter_flatMap, List.flatMap_eq_nil_iff]
    intro g' hg'
    have ne : g' ≠ g := fun same => off (same ▸ hg')
    simp only [List.filter_append, meant, ne, and_false, ite_false, List.append_nil]
  have apart := List.nodup_middle.1 once
  rw [List.nodup_cons, List.mem_append, not_or] at apart
  rw [table, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append, ← table, ← table,
    others apart.1.1, others apart.1.2, List.filter_append, meant, meant]
  cases inv <;> simp

variable (G) in
/-- Within `(n + 2) ^ C'` steps the program `c` writes `(n + 2) ^ C` records, which begin with a table of words within
`2⁻¹ ^ π` of the gates. -/
@[expose] def Tabulates [Gates.Matrices G] (c : BinaryTree) (C C' : ℕ) : Prop :=
  ∀ π, ∃ (W : WordTable G (2⁻¹ ^ π)) (tab : List (List ℕ)), Holds tab W.word ∧ ∀ n ω, π ≤ n → ω ≤ n →
    tab.length ≤ (n + 2) ^ C ∧ ∀ J, (n + 2) ^ C' ≤ J → answer c J (tableInput n π ω) = spelt 6 ω ((n + 2) ^ C) tab

private theorem poly_row {Γ : Ctx} (inv : Bool) {g : Γ.ι → G} {p : ∀ i, Placed (Gates.arity (g i))} (hg : Poly Γ g)
    (hp : Poly Γ p) : Poly Γ fun i => row inv (g i) (p i) := by
  have number : Poly Γ fun i => gateNumber (g i) := hg.bitsOf.nat_ofBits
  have kind : Poly Γ fun i => Gates.number (p i).gate := PolyT.hd hp
  have places : Poly Γ fun i => List.ofFn fun j => ((p i).qubit j).1 :=
    (hp.placed_qubits.list_map (f := fun _ j => j.1) Poly.var.fin_val).congr fun _ => List.map_ofFn
  poly [row, place]

/-- One program writes the tables for all precisions. -/
theorem exists_tabulates [Gates.Matrices G] [Enc.Injective G] [Letters G] [Gates.Equipped G] :
    ∃ᵈ (c : BinaryTree) (C : ℕ) (C' : ℕ), Tabulates G c C C' := by
  classical
  obtain ⟨_, _, _, words⟩ := Gates.Compiled.exists_compiles (G := G)
  obtain ⟨l, all, known⟩ := Gates.Equipped.exists_list (G := G)
  let word (π : ℕ) := (words.table π).word
  have fast {Γ : Ctx} {π : Γ.ι → ℕ} (hπ : PolyU Γ π) : Poly Γ fun i => table l.dedup (word (π i)) := by
    refine known.list_dedup.list_flatMap (Poly.list_append ?_ ?_)
    · exact (words.poly_up hπ.weaken .var).list_map (poly_row false Poly.var.weaken .var)
    · exact (words.poly_up hπ.weaken .var).placed_undoAll.list_map (poly_row true Poly.var.weaken .var)
  obtain ⟨d, short⟩ := (fast (Γ := .given UnaryNumber.mk) (π := id) .given).un_length.bd.exists_le
  let ι := {p : ℕ × ℕ × ℕ // p.2.1 ≤ p.1 ∧ p.2.2 ≤ p.1}
  let rows (i : ι) := tableInput i.1.1 i.1.2.1 i.1.2.2
  have len i : (rows i).length = i.1.1 * 4 := by simp [rows, tableInput]; omega
  have hn : PolyU (.given rows) fun i => i.1.1 :=
    ((Poly.given (x := rows)).un_length.un_div (.const 4)).congr fun i => congrArg _ (by simp [len])
  have ones {k n : ℕ} (le : k ≤ n) : ((List.ofFn (padTo n (.replicate k true))).filter id).length = k := by
    simp [ofFn_padTo (show (List.replicate k true).length ≤ n by simpa)]
  have hπ : PolyU (.given rows) fun i => i.1.2.1 :=
    ((hn.list_take_un .given).list_filter (q := fun _ b => b) .var).un_length.congr fun i => congrArg _
      (.trans (by simp [rows, tableInput]; rfl) (ones i.2.1))
  have hω : PolyU (.given rows) fun i => i.1.2.2 :=
    ((hn.list_drop_un (hn.list_drop_un (hn.list_drop_un .given))).list_filter (q := fun _ b => b)
      .var).un_length.congr fun i => congrArg _ (.trans (by simp [rows, tableInput]; rfl) (ones i.2.2))
  have records : PolyU (.given rows) fun i => (i.1.1 + 2) ^ (2 * d) := by poly
  have written := fast hπ
  obtain ⟨c, C', writes⟩ := exists_code len
    (f := fun i => spelt 6 i.1.2.2 ((i.1.1 + 2) ^ (2 * d)) (table l.dedup (word i.1.2.1))) (by poly [spelt])
  refine ⟨c, 2 * d, C', fun π => ⟨words.table π, _,
    holds_table (fun g => List.mem_dedup.2 (all g)) (List.nodup_dedup l) _, fun n ω hπ hω =>
      ⟨(short π).trans ?_, writes ⟨(n, π, ω), hπ, hω⟩⟩⟩⟩
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ d
  change (BinaryTree.ofUnary π).size + 2 ≤ _
  rw [BinaryTree.size_ofUnary]
  nlinarith

/-! ## The lines of a circuit -/

section
variable {tab : List (List ℕ)} {word : Bool → ∀ g : G, List (Placed (Gates.arity g))} (h : Holds tab word)
include h

theorem Holds.kinds : ∀ v ∈ tab, (v.getD 0 0 = 1 ∨ v.getD 0 0 = 2) ∧ v.getD 2 0 ≤ 6 := fun v hv => by
  obtain ⟨inv, g, ⟨γ, _, _⟩, rfl⟩ := h.1 v hv
  cases inv <;> cases γ <;> simp [row, Gates.number]

theorem Holds.fit {x ω : ℕ} (narrow : Narrow G x) (wide : x < ω) : Expand.Fit (5 + 1) ω tab := fun v hv => by
  obtain ⟨inv, g, p, rfl⟩ := h.1 v hv
  have large : 64 * ω < 2 ^ (64 * ω) := Nat.lt_two_pow_self
  have code := (h.kinds _ hv).2
  have arity := (narrow g).1
  have places j : place p j < 2 ^ (64 * ω) := by
    obtain ⟨i, e⟩ := exists_place p j
    have := (p.qubit i).2
    omega
  have number := (narrow g).2.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left 64 wide))
  cases inv <;> simp [row, places, number] at code ⊢ <;> omega

/-- A line that is not that of a gate asks for no gate. -/
private theorem Holds.tabled_nil {n : ℕ} {v : List ℕ} (long : 2 ≤ v.length) (kind : 3 ≤ v.getD 0 0) :
    Tabled (n := n) tab v [] := by
  refine ⟨long, List.forall₂_nil_right_iff.2 (List.filter_eq_nil_iff.2 fun u hu => ?_)⟩
  have := (h.kinds u hu).1
  simp only [decide_eq_true_eq]
  omega

/-- The line of a gate asks for its word. -/
private theorem Holds.tabled_gate {m n : ℕ} (le : m ≤ n) (inv : Bool) (g : Placed m G) :
    Tabled tab (gateLine inv Fin.val g) ((word inv g.gate).map
      (·.move ((Fin.castLE_injective le).comp g.distinct))) := by
  refine ⟨by simp [gateLine], ?_⟩
  refine (h.2 inv g.gate).symm ▸ (?_ : List.Forall₂ _ ((word inv g.gate).map (row inv g.gate)) _)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro p _
  have wire (i : Fin (Gates.arity g.gate)) : 2 + i.1 < (gateLine inv Fin.val g).length ∧
      (gateLine inv Fin.val g).getD (2 + i) 0 = g.qubit i := by
    simp [gateLine, Nat.add_comm 2]
  have entry j (hj : j < 3) : (row inv g.gate p).getD (3 + j) 0 = place p j := by interval_cases j <;> rfl
  refine ⟨rfl, fun j hj => ?_, fun j : Fin p.gate.numQubits => ?_⟩
  · obtain ⟨i, e⟩ := exists_place p j
    rw [entry j hj, e, (wire _).2]
    exact ⟨(wire _).1, (g.qubit _).2.trans_le le⟩
  · rw [entry j (j.2.trans_le (by cases p.gate <;> decide)), place_eq, (wire _).2]
    rfl

end

variable [Gates.Matrices G] {δ : ℝ} {W : WordTable G δ} {D : Dims}

/-- For the listing of a circuit, the host applies the words of its steps and measures its last qubits. -/
theorem Holds.circuit {tab : List (List ℕ)} (h : Holds tab W.word) (narrow : Narrow G D.x) (wide : D.x < D.ω)
    (short : tab.length ≤ D.S) {q : BitVec (64 * D.total)} {a : ℕ} {R : Routine a G}
    (lists : Lists (5 + D.x) D.ω (toWords q) R.lines) (pure : ∀ i, .measure i ∉ R.circuit)
    (fits : a * R.copyCount + R.zeroQubits ≤ D.q) :
    D.gates tab q = (R.circuit.map (Step.along (Fin.castLEEmb fits))).flatMap W.gates ∧
      D.reads q = R.out.map (Fin.castLE fits) := by
  have both := circuit_of_lists (h.fit narrow wide) short (fun v hv => by have := (h.kinds v hv).1; omega) lists
    (ws := [] :: R.out.map (fun _ => []) ++ R.circuit.map fun s => W.gates (s.along (Fin.castLEEmb fits)))
    (us := [] :: R.out.map (fun i => [i.castLE fits]) ++ R.circuit.map fun _ => []) ?_ ?_
  · refine ⟨both.1.trans ?_, both.2.trans ?_⟩
    · simp [List.flatMap_def, Function.comp_def]
    · simp [← List.flatMap_def, ← List.map_eq_flatMap]
  · refine .cons (h.tabled_nil (by simp) (by simp)) (List.rel_append ?_ ?_) <;>
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    · exact fun _ _ => h.tabled_nil (by simp) (by simp)
    · rintro (g | g | i) hs
      exacts [h.tabled_gate fits false g, h.tabled_gate fits true g, (pure _ hs).elim]
  · refine .cons (by simp [Watched]) (List.rel_append ?_ ?_) <;>
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    · exact fun _ _ => by simp [Watched]
    · rintro (g | g | i) - <;> simp [Watched, stepLine, gateLine]

end Play

end QL
