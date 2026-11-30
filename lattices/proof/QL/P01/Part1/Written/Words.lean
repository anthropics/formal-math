/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Uniform
public import PaperDetails.P01.Preparation
public import QLStatement.P01.Circuits.Input
import QL.Run.Long.Library.Lists.Tables
public import QL.Quantum.GateSets.Wording
import QL.Quantum.Long.Closings.Prints
import QL.Quantum.Staged.Long.Cells
import QL.Quantum.Listing.Written.Counted
import QL.Quantum.Staged.Written.Uniform
import Crypto.Words.Pack
import Batteries.Data.BitVec.Lemmas
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
public import QL.Run.Long.Rules.Basic
public import QLStatement.Base.Data.WordBits
import QL.Quantum.Stages.Rules.Mat
public import QL.Ket.Distance.Gap

/-! # A state that a long circuit prepares, with its output in machine words and all other qubits zero

The gates of the machine are computed one after the other, on qubits with computed numbers. -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket MLWE Machine

/-! ## Circuits that prepare the state on their first wires -/

variable {𝒢 : GateSet} {W : 𝒢.Wording}

private theorem zero_append_injective {a b : ℕ} : Function.Injective fun u : BitVec b => 0#a ++ u := fun u v e =>
  congrArg Prod.snd ((Crypto.BitVec.append_bijective a b).1 (a₁ := (_, u)) (a₂ := (_, v)) e)

section
variable {a κ m : ℕ} {D : List (Placed (a + wordBits * κ * m) 𝒢.Gate)} {μ : PMF (Fin m → ℤ)} {ε : ℝ}

private theorem registerValue_injective : (registerValue : BitVec (wordBits * κ * m) → _).Injective := fun x y h => by
  rw [← pack_blocks x, ← pack_blocks y]
  exact congrArg _ (funext fun k => BitVec.toInt_inj.1 (congrFun h k))

private theorem prepares_iff_gap : Prepares D μ.real ε ↔ gap (fun u : BitVec (wordBits * κ * m) => 0#a ++ u)
    registerValue (fun b => circuitOperator D b 0) (squareRootState μ) ≤ ε := by
  have append := (Crypto.BitVec.append_bijective a (wordBits * κ * m)).1
  have entry (φ : BitVec (wordBits * κ * m) → ℂ) (x : BitVec a) (y : BitVec (wordBits * κ * m)) :
      (funMatrix (fun u : BitVec (wordBits * κ * m) => 0#a ++ u) *ᵥ φ) (x ++ y) = if x = 0 then φ y else 0 := by
    split_ifs with hx
    · exact hx ▸ funMatrix_mulVec_apply zero_append_injective φ y
    · exact funMatrix_mulVec_of_ne (fun u e => hx (congrArg Prod.fst (append (a₁ := (x, y)) (a₂ := (_, u)) e))) φ
  refine iff_of_eq (congrArg (· ≤ ε) (congrArg _ (congrArg₂ _ ?_ (tsum_congr fun y => (norm_root_sq ..).symm))))
  rw [nsq, ← (Crypto.BitVec.append_bijective _ _).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Pi.sub_apply, entry]
  split_ifs <;> rfl

/-- Fact A.10 (c): a measurement of the low qubits has a law within `ε` of `μ`. -/
theorem Prepares.measured (h : Prepares D μ.real ε) :
    measuredProbability D .univ = 1 ∧ ∀ S, |measuredProbability D S - μ.prob S| ≤ ε := by
  classical
  let read (b : BitVec (a + wordBits * κ * m)) : Fin m → ℤ := registerValue (κ := κ) (b.setWidth _)
  have low (x : BitVec a) (y : BitVec (wordBits * κ * m)) : read (x ++ y) = registerValue y := by
    simp [read, BitVec.setWidth_append]
  have unit : nsq (fun b => circuitOperator D b 0) = 1 := by
    simpa using! (nsq_mulVec_of_isometry _ (circuitOp_isUnitary D) (ket 0)).trans (nsq_ket _)
  have law S : ((born fun b => circuitOperator D b 0).map read).prob S = measuredProbability D S := by
    rw [PMF.pr_map, pr_born unit, Ket.weight, Finset.sum_filter, ← (Crypto.BitVec.append_bijective _ _).sum_comp,
      Fintype.sum_prod_type]
    simp only [measuredProbability, Set.mem_preimage, low]
  refine ⟨law _ ▸ PMF.pr_univ _, fun S => law S ▸ (PMF.abs_pr_sub_le_tv ..).trans (le_trans ?_ (prepares_iff_gap.1 h))⟩
  exact tv_map_born_le_gap zero_append_injective
    registerValue_injective (low _) unit μ

end

section
variable {S Y : Type} [Fintype S] {a κ m : ℕ} {U : List (Placed (a + wordBits * κ * m) 𝒢.Gate)} {final : Y → S}
  {val : Y → Fin m → ℤ} {ψ : S → ℂ}

variable (U final val ψ) in
/-- The circuit maps `|0⟩` to `ψ`, which vanishes outside `P`, holding the basis state `s` as `place s` and `final y` as
the words of `val y` with all other qubits zero; no other words occur with all other qubits zero. -/
private def HoldsInWords : Prop :=
  ∃ (P : Set S) (place : S → BitVec (a + wordBits * κ * m)) (words : Y → BitVec (wordBits * κ * m)), P.InjOn place ∧
    (∀ s, ψ s ≠ 0 → s ∈ P) ∧ (fun b => circuitOperator U b 0) = funMatrix place *ᵥ ψ ∧
    (∀ y, final y ∈ P ∧ registerValue (words y) = val y ∧ place (final y) = 0#a ++ words y) ∧
    ∀ s u, place s = 0#a ++ u → u ∈ Set.range words

/-- The circuit is as close to a superposition as the state that it holds. -/
private theorem HoldsInWords.prepares [DecidableEq S] [Fintype Y] (h : HoldsInWords U final val ψ)
    (hval : val.Injective) {μ : PMF (Fin m → ℤ)} {ε : ℝ} (near : gap final val ψ (squareRootState μ) ≤ ε) :
    Prepares U μ.real ε := by
  classical
  obtain ⟨P, place, words, inj, supp, state, last, only⟩ := h
  have restricted : ψ = funMatrix (Subtype.val : P → S) *ᵥ fun s => ψ s := funext fun s => by
    by_cases mem : s ∈ P
    · exact (funMatrix_mulVec_apply Subtype.val_injective (fun s : P => ψ s) ⟨s, mem⟩).symm
    · rw [funMatrix_mulVec_of_ne fun (t : P) (e : s = t) => mem (e ▸ t.2), not_not.1 (mt (supp s) mem)]
  rw [restricted, mulVec_mulVec, funMatrix_mul] at state
  rw [restricted, show final = (↑) ∘ fun y => (⟨final y, (last y).1⟩ : P) from rfl,
    gap_funMatrix Subtype.val_injective, ← gap_funMatrix inj.injective] at near
  refine prepares_iff_gap.2 (le_of_eq_of_le ?_ near)
  rw [state, gap_of_vanish (g := words) zero_append_injective
    registerValue_injective
    (fun y y' e => hval ((last y).2.1.symm.trans ((congrArg registerValue e).trans (last y').2.1)))
    (fun u hu => funMatrix_mulVec_of_ne (fun (s : P) same => hu (only s u same.symm)) _)
    (hasSum_norm_root_sq _).summable]
  congr 1
  exacts [funext fun y => (last y).2.2.symm, funext fun y => (last y).2.1]

end

/-! ## The numbers of the qubits -/

variable {ι : Type} {k K M : ℕ} {num : ι → Fin k}

variable (num K M) in
/-- The `M` qubits of the words come first, then the wires in the order of their numbers. -/
private def qubit : Fin M ⊕ ι → Fin (k + K + M) :=
  Sum.elim (fun j => ⟨j, by omega⟩) fun i => ⟨M + num i, by omega⟩

variable (k K M) in
/-- The `K` ancillas come last. -/
private def ancillas : List (Fin (k + K + M)) := (List.finRange K).map fun j : Fin K => ⟨M + k + j, by omega⟩

private theorem qubit_injective (inj : num.Injective) : (qubit K M num).Injective := by
  rintro (j | i) (j' | i') <;> simp [qubit, Fin.val_inj, inj.eq_iff] <;> omega

private theorem keeps_qubit [Lined ι] (keeps : Lined.Keeps num) : Lined.Keeps (qubit K M num) :=
  .of fun d _ _ step => by
    cases step with
    | inl step => exact step
    | inr step => exact (congrArg (M + ·) (mul_one d ▸ keeps.2 d _ _ step)).trans (Nat.add_assoc ..).symm

private theorem qubit_notMem (i : Fin M ⊕ ι) : qubit K M num i ∉ ancillas k K M := by
  cases i <;> simp [qubit, ancillas] <;> omega

private theorem nodup_ancillas : (ancillas k K M).Nodup :=
  (List.nodup_finRange K).map fun _ _ => by simp [Fin.val_inj]

private theorem wordAt_qubit (inj : num.Injective) (u : BitVec M) :
    wordAt (qubit K M num) (Sum.elim (bitsEquiv _ u) fun _ => false) = 0#_ ++ u := by
  refine BitVec.eq_of_getElem_eq fun j hj => (getElem_wordAt _ _ ⟨j, hj⟩).trans ?_
  rw [BitVec.getElem_append]
  split
  · next low => exact (qubit_injective inj).extend_apply _ _ (.inl ⟨j, low⟩)
  · next high =>
    by_cases h : ∃ i, qubit K M num i = ⟨j, hj⟩
    · obtain ⟨i | i, eq⟩ := h
      · exact (high ((congrArg Fin.val eq).symm.trans_lt i.2)).elim
      · simp [← eq, (qubit_injective inj).extend_apply]
    · simp [Function.extend_apply' _ _ _ h]

private theorem lt_qubits : k + K + M < k + (K + 1) + M := by omega

private theorem qubit_succ : Fin.castLE lt_qubits.le ∘ qubit K M num = qubit (K + 1) M num :=
  funext fun i => by cases i <;> rfl

private theorem wordAt_zero {ι : Type} {w : ℕ} (e : ι → Fin w) : wordAt e (fun _ => false) = 0 := by
  ext
  simp [wordAt]

variable {κ m B : ℕ}

/-! ## The output is moved into words -/

private theorem flip_apply [DecidableEq ι] {c fuel} {ins outs : List ι} {x z : ι → Bool}
    (h : answer c fuel (ins.map x) = outs.map z) (j : ι) :
    Gate.flip c fuel ins outs x j = (x j ^^ (decide (j ∈ outs) && z j)) := by
  by_cases hj : j ∈ outs <;> simp [Gate.flip, h, hj, List.idxOf_lt_length_of_mem]

/-- The basis state `s` is held as `emb s`, and the members of `P` are told apart; `final y` holds `y`, which stands for
`val y`, on the wires `row` and is zero elsewhere. The program `c₁` computes the words of `val y` from these wires, and
`c₂` computes them from the words. -/
private structure Cleans {S Y : Type} (κ : ℕ) (P : Set S) (emb : S → ι → Bool) (final : Y → S) (val : Y → Fin m → ℤ)
    (row : List ι) (c₁ c₂ : BinaryTree) (f₁ f₂ : ℕ) : Prop where
  apart : P.InjOn emb
  mem : ∀ y, final y ∈ P
  nodup : row.Nodup
  some : ∀ s, ∃ y, answer c₁ f₁ (row.map (emb s)) = rowsBits κ [val y]
  read : ∀ y, answer c₁ f₁ (row.map (emb (final y))) = rowsBits κ [val y]
  back : ∀ y, answer c₂ f₂ (rowsBits κ [val y]) = row.map (emb (final y))
  clear : ∀ y, ∀ j ∉ row, emb (final y) j = false

section
variable {Y : Type} {val : Y → Fin m → ℤ} {row : List ι} {c₁ c₂ : BinaryTree} {f₁ f₂ : ℕ}

/-- The wires for the words. -/
private abbrev low (ι : Type) (M : ℕ) : List (Fin M ⊕ ι) := (List.finRange M).map .inl

/-- The words of a vector. -/
private def words (κ : ℕ) (v : Fin m → ℤ) : BitVec (wordBits * κ * m) := word _ (rowsBits κ [v])

private theorem registerValue_words (hκ : 1 ≤ κ) {v : Fin m → ℤ} (h : ∀ j, |v j| < 2 ^ (64 * κ - 1)) :
    registerValue (words κ v) = v := by
  refine .trans (funext fun j => congrArg BitVec.toInt (BitVec.eq_of_getLsbD_eq fun b _ => ?_))
    (mat_word (r := 1) (rows := [v]) hκ (by simpa using h) 0)
  simp [blocks, words, word, BitVec.getLsbD_ofFnLE]

private theorem map_low (v : Fin m → ℤ) (w : ι → Bool) :
    (low ι _).map (Sum.elim (bitsEquiv _ (words κ v)) w) = rowsBits κ [v] :=
  List.ext_getElem (by simp [rowsBits, intBits, wordBits, mul_comm]) fun i h h' => by
    simp [words, word, h']

private theorem flip_write [DecidableEq ι] {x : ι → Bool} {v : Fin m → ℤ}
    (h : answer c₁ f₁ (row.map x) = rowsBits κ [v]) :
    Gate.flip c₁ f₁ (row.map .inr) (low ι _) (Sum.elim (fun _ => false) x) = Sum.elim (bitsEquiv _ (words κ v)) x := by
  have adds := flip_apply (x := Sum.elim (fun _ => false) x) (ins := row.map .inr)
    ((congrArg _ (List.map_map ..)).trans (h.trans (map_low v x).symm))
  funext j
  cases j <;> simp [adds]

private theorem flip_erase [DecidableEq ι] {x : ι → Bool} {v : Fin m → ℤ}
    (h : answer c₂ f₂ (rowsBits κ [v]) = row.map x) (clear : ∀ j ∉ row, x j = false) :
    Gate.flip c₂ f₂ (low ι _) (row.map .inr) (Sum.elim (bitsEquiv _ (words κ v)) x) =
      Sum.elim (bitsEquiv _ (words κ v)) fun _ => false := by
  have adds := flip_apply (z := Sum.elim (bitsEquiv _ (words κ v)) x) (outs := row.map .inr)
    ((congrArg _ (map_low v x)).trans (h.trans (by simp [Function.comp_def])))
  funext j
  obtain j | j := j
  · simp [adds]
  · by_cases hj : j ∈ row <;> simp [adds, hj, clear]

/-- The words are written and the wires `row` are erased. -/
private def cleaning (M : ℕ) (row : List ι) (c₁ c₂ : BinaryTree) (f₁ f₂ : ℕ) : Circ (Fin M ⊕ ι) :=
  [.xor c₁ f₁ (row.map .inr) (low ι M), .xor c₂ f₂ (low ι M) (row.map .inr)]

/-- The gates of `𝒢` for a gate; the words borrow the last qubit. -/
private noncomputable abbrev spell (W : 𝒢.Wording) (K M : ℕ) (num : ι → Fin k) :
    Gate (Fin M ⊕ ι) → List (Placed (k + (K + 1) + M) 𝒢.Gate) :=
  W.write lt_qubits (qubit K M num) (ancillas k K M)

/-- NOT gates on the wires `ones`. -/
private noncomputable abbrev negate (W : 𝒢.Wording) (K M : ℕ) (num : ι → Fin k) (ones : List ι) :
    List (Placed (k + (K + 1) + M) 𝒢.Gate) :=
  W.list lt_qubits (Placed.nots ((ones.map .inr).map (qubit K M num)))

private theorem circuitOp_not (i : ι) :
    circuitOperator (negate W K M num [i]) = onQubits Crypto.Gate.x.mat fun _ => qubit (K + 1) M num (.inr i) := by
  have one {w : ℕ} (j : Fin w) : circuitOperator (Placed.nots [j]) = onQubits Crypto.Gate.x.mat fun _ => j := by
    simp [Placed.nots, Gate.placed_machine, Gate.native, Placed.on, circuitOperator]
    rfl
  rw [W.circuitOp_list, List.map_singleton, List.map_singleton, one, onQubits_onQubits (Fin.castLE_injective _)]
  rfl

private theorem length_not (i : ι) : (negate W K M num [i]).length = 1 := by
  simpa [GateSet.Wording.list, GateSet.Wording.gate, Placed.nots, Gate.placed_machine, Gate.native, Placed.on]
    using W.single

/-- A wire that is no target of the gates `D` is no target of what is written for them. -/
private theorem targets_spell [Extra] [Extra.In 𝒢] (inj : num.Injective) {D : Circ (Fin M ⊕ ι)} (wf : D.WF) :
    ∀ γ ∈ D, ∀ g ∈ spell W K M num γ, ∀ i, qubit (K + 1) M num i ∈ Common.target g → i ∈ γ.targets := by
  intro γ hγ g hg i hq
  have used : _ ∈ Set.range g.qubit := have ⟨j, _, e⟩ := hq; ⟨j, e⟩
  have same := congrFun (qubit_succ (K := K) (M := M) (num := num))
  obtain last | ⟨_, spare, e⟩ | ⟨w, -, e, target⟩ :=
    GateSet.Wording.mem_write (wf γ hγ) (qubit_injective inj) hg used
  · exact ((qubit K M num i).2.ne ((congrArg Fin.val (same i)).trans last)).elim
  · exact (qubit_notMem _ (Fin.castLE_injective _ (e.trans (same _).symm) ▸ spare)).elim
  · exact qubit_injective inj ((same w).symm.trans e) ▸ target hq

private theorem notMem_target [Extra] [Extra.In 𝒢] (inj : num.Injective) {D : Circ (Fin M ⊕ ι)} (wf : D.WF) {i : ι}
    (reads : ∀ γ ∈ D, .inr i ∉ γ.targets) :
    ∀ g ∈ D.flatMap (spell W K M num), qubit (K + 1) M num (.inr i) ∉ Common.target g :=
  List.forall_mem_flatMap.2 fun γ hγ g hg hq => reads γ hγ (targets_spell inj wf γ hγ g hg _ hq)

variable (W K M row c₁ c₂ f₁ f₂) in
/-- The circuit `C` and the gates that move its output into words, the input being written on the wires `cell`. -/
private noncomputable abbrev reader (inj : num.Injective) {n : ℕ} (cell : Fin n ↪ ι) (C : Circ ι)
    (controls : ∀ i, ∀ g ∈ (C.on Sum.inr ++ cleaning M row c₁ c₂ f₁ f₂).flatMap (spell W K M num),
      qubit (K + 1) M num (.inr (cell i)) ∉ Common.target g) : InputCircuit M 𝒢.Gate :=
  ⟨k + (K + 1), n, cell.trans ⟨_, (qubit_injective inj).comp Sum.inr_injective⟩, fun i => negate W K M num [cell i],
    fun _ => ⟨length_not _, circuitOp_not _⟩, _, fun g hg i => controls i g hg⟩

variable {C : Circ ι} {ones : List ι} {n : ℕ} {cell : Fin n ↪ ι} {inj : num.Injective}

variable (cell) in
/-- The wires of the input register on which `x` has a one. -/
private abbrev marked (x : List Bool) : List ι := ((List.finRange n).filter fun i : Fin n => x.getD i false).map cell

private theorem gates_reader {controls} (x : List Bool) :
    (reader W K M row c₁ c₂ f₁ f₂ inj cell C controls).gates x = negate W K M num (marked cell x) ++
      ((C.on Sum.inr ++ cleaning M row c₁ c₂ f₁ f₂).flatMap (spell W K M num) ++ negate W K M num (marked cell x)) := by
  simp only [InputCircuit.gates, reader, Placed.nots, GateSet.Wording.list, List.flatMap_map, List.flatMap_assoc,
    List.map_singleton, List.flatMap_singleton]

private theorem wf_cleaning [Extra] (nodup : row.Nodup) :
    (Gate.xor c₁ f₁ (row.map .inr) (low ι M)).WF ∧ (Gate.xor c₂ f₂ (low ι M) (row.map .inr)).WF :=
  ⟨⟨(List.nodup_finRange _).map Sum.inl_injective, by simp [List.disjoint_left]⟩,
    nodup.map Sum.inr_injective, by simp [List.disjoint_left]⟩

private theorem within_core (within : ∀ g ∈ C, g.Within B)
    (small : ∀ x ∈ [c₁.size, c₂.size, f₁, f₂, row.length, M], x ≤ B) :
    ∀ g ∈ C.on .inr ++ cleaning M row c₁ c₂ f₁ f₂, Gate.Within B g :=
  List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun g hg => Gate.within_map.2 (within g hg),
    by simp_all [cleaning, Gate.Within, Gate.Fits]⟩

private theorem wf_core [Extra] (wf : C.WF) (nodup : row.Nodup) :
    Circ.WF (C.on .inr ++ cleaning M row c₁ c₂ f₁ f₂) := by
  have last := wf_cleaning (M := M) (c₁ := c₁) (c₂ := c₂) (f₁ := f₁) (f₂ := f₂) nodup
  simp [wf.on Sum.inr_injective, cleaning, last]

private theorem notMem_targets_core {i : ι} (reads : ∀ γ ∈ C, i ∉ γ.targets) (apart : i ∉ row) :
    ∀ γ ∈ C.on .inr ++ cleaning M row c₁ c₂ f₁ f₂, .inr i ∉ γ.targets := by
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun γ hγ => ?_, ?_⟩
  · simpa [Gate.targets_map] using reads γ hγ
  · simp [cleaning, Gate.targets, apart]

private theorem length_core (within : ∀ g ∈ C.on .inr ++ cleaning M row c₁ c₂ f₁ f₂, Gate.Within B g) :
    ((C.on Sum.inr ++ cleaning M row c₁ c₂ f₁ f₂).flatMap (spell W K M num)).length ≤
      (C.length + 2) * (10 * gateBound B) :=
  (GateSet.Wording.length_flatMap_write within).trans_eq (by simp [Circ.on, cleaning])

private theorem length_gates {controls} (within : ∀ g ∈ C.on .inr ++ cleaning M row c₁ c₂ f₁ f₂, Gate.Within B g)
    (x : List Bool) : ((reader W K M row c₁ c₂ f₁ f₂ inj cell C controls).gates x).length ≤
      20 * n + (C.length + 2) * (10 * gateBound B) := by
  have few : (marked cell x).length ≤ n := by simpa using List.length_filter_le _ (List.finRange n)
  rw [gates_reader, List.length_append, List.length_append]
  grw [W.length_list, Placed.length_nots, length_core within, List.length_map, List.length_map, few]
  exact le_of_eq (by ring)

private theorem extend_inr (u : ι → Bool) :
    Function.extend Sum.inr u (fun _ => false) = Sum.elim (fun _ : Fin M => false) u :=
  funext fun j => by cases j <;> simp [Sum.inr_injective.extend_apply]

variable [DecidableEq ι]

/-- The basis state after the output has been moved. -/
private def moved (M : ℕ) (row : List ι) (c₁ c₂ : BinaryTree) (f₁ f₂ : ℕ) (y : Fin M ⊕ ι → Bool) : Fin M ⊕ ι → Bool :=
  Gate.flip c₂ f₂ (low ι M) (row.map .inr) (Gate.flip c₁ f₁ (row.map .inr) (low ι M) y)

private theorem moved_injective [Extra] (nodup : row.Nodup) : (moved M row c₁ c₂ f₁ f₂).Injective :=
  have ⟨write, erase⟩ := wf_cleaning nodup
  (Function.LeftInverse.injective (Gate.flip_flip erase)).comp (Function.LeftInverse.injective (Gate.flip_flip write))

private theorem flip_toggle {c fuel} {ins outs l : List ι} (apart : ins.Disjoint l) (x : ι → Bool) :
    Gate.flip c fuel ins outs (toggle l x) = toggle l (Gate.flip c fuel ins outs x) := by
  have read : ins.map (toggle l x) = ins.map x := List.map_congr_left fun j hj => by
    simp [toggle, List.disjoint_left.1 apart hj]
  funext j
  simp only [Gate.flip, toggle, read]
  exact Bool.xor_right_comm ..

/-- The output can be moved before the input is erased. -/
private theorem toggle_moved (apart : row.Disjoint ones) (y : Fin M ⊕ ι → Bool) :
    toggle (ones.map .inr) (moved M row c₁ c₂ f₁ f₂ y) = moved M row c₁ c₂ f₁ f₂ (toggle (ones.map .inr) y) := by
  rw [moved, moved, flip_toggle (List.disjoint_map Sum.inr_injective apart), flip_toggle (by simp [List.disjoint_left])]

private theorem toggle_elim (u : ι → Bool) : toggle (ones.map .inr) (Sum.elim (fun _ : Fin M => false) u) =
    Sum.elim (fun _ => false) (toggle ones u) := funext fun j => by cases j <;> simp [toggle]

private theorem start_reader {controls} (x : List Bool) : (reader W K M row c₁ c₂ f₁ f₂ inj cell C controls).start x =
    wordAt (qubit (K + 1) M num) (Sum.elim (fun _ => false) (toggle (marked cell x) fun _ => false)) := by
  have written : toggle (marked cell x) (fun _ => false) = Function.extend cell (x.getD · false) fun _ => false := by
    funext j
    by_cases held : ∃ i, cell i = j
    · obtain ⟨i, rfl⟩ := held
      simp [toggle, cell.injective.extend_apply]
    · simp_all [toggle]
  rw [written, ← extend_inr]
  exact congrArg BitVec.ofFnLE ((cell.injective.extend_comp ((qubit_injective inj).comp Sum.inr_injective) ..).trans
    (Sum.inr_injective.extend_comp (qubit_injective inj) ..))

/-- The input is erased from the word at the end. -/
private theorem moved_xor_start {controls} {x : List Bool} (beyond : row.Disjoint (marked cell x)) (u : ι → Bool) :
    wordAt (qubit (K + 1) M num) (moved M row c₁ c₂ f₁ f₂ (Sum.elim (fun _ => false) (toggle (marked cell x) u))) ^^^
        (reader W K M row c₁ c₂ f₁ f₂ inj cell C controls).start x =
      wordAt (qubit (K + 1) M num) (moved M row c₁ c₂ f₁ f₂ (Sum.elim (fun _ => false) u)) := by
  rw [start_reader, ← toggle_elim, ← toggle_elim, ← toggle_moved beyond]
  refine BitVec.eq_of_getElem_eq fun j hj => ?_
  simp only [BitVec.getElem_xor, wordAt, BitVec.getElem_ofFnLE]
  by_cases wire : ∃ i, qubit (K + 1) M num i = ⟨j, hj⟩
  · obtain ⟨i, same⟩ := wire
    simp [← same, (qubit_injective inj).extend_apply, toggle]
  · simp [Function.extend_apply' _ _ _ wire]

/-- The first qubits hold the words that `c₁` computes. -/
private theorem low_moved (inj : num.Injective) {x : ι → Bool} {v : Fin m → ℤ}
    (h : answer c₁ f₁ (row.map x) = rowsBits κ [v]) {a : BitVec (k + K)} {u : BitVec (wordBits * κ * m)}
    (same : wordAt (qubit K _ num) (moved _ row c₁ c₂ f₁ f₂ (Sum.elim (fun _ => false) x)) = a ++ u) :
    words κ v = u := by
  refine BitVec.eq_of_getElem_eq fun j hj => ?_
  have bit := same ▸ getElem_wordAt _ _ (qubit K _ num (.inl ⟨j, hj⟩))
  rw [(qubit_injective inj).extend_apply, moved, flip_write h] at bit
  simpa [Gate.flip, qubit, BitVec.getElem_append, hj] using bit.symm

/-- Of the state `final y` only the words remain. -/
private theorem Cleans.moved_final {S : Type} {P : Set S} {emb : S → ι → Bool} {final : Y → S}
    (h : Cleans κ P emb final val row c₁ c₂ f₁ f₂) (inj : num.Injective) (y : Y) :
    wordAt (qubit K _ num) (moved _ row c₁ c₂ f₁ f₂ (Sum.elim (fun _ => false) (emb (final y)))) =
      0#_ ++ words κ (val y) := by
  rw [moved, flip_write (h.read y), flip_erase (h.back y) (h.clear y), wordAt_qubit inj]

variable [Fintype ι]

private theorem circuitOp_negate (inj : num.Injective) (nodup : ones.Nodup) (y : Fin M ⊕ ι → Bool) :
    circuitOperator (negate W K M num ones) *ᵥ ket (wordAt (qubit (K + 1) M num) y) =
      ket (wordAt (qubit (K + 1) M num) (toggle (ones.map .inr) y)) := by
  rw [ket, ket, ← funMatrix_mulVec_single, ← funMatrix_mulVec_single, ← funMatrix_mulVec_single (toggle _),
    ← qubit_succ, funMatrix_wordAt_castLE _ (qubit_injective inj), funMatrix_wordAt_castLE _ (qubit_injective inj),
    (W.embeds_list ..).mulVec, Placed.circuitOp_nots (qubit_injective inj) (nodup.map Sum.inr_injective)]

variable [Extra] {X : Type} {S : X → Type} {T : ∀ x, Staged Unit (S x)} {input : X → List Bool}
  {lay : Layout (Unit × (ι → Bool)) S}

/-- The gates between the NOT gates carry out the stages that `C` carries out, and move the output. -/
private theorem carriesOut_reader [Extra.In 𝒢] [Lined ι] {controls}
    (wf : Circ.WF (C.on .inr ++ cleaning M row c₁ c₂ f₁ f₂)) (nodup : row.Nodup)
    (within : ∀ g ∈ C.on .inr ++ cleaning M row c₁ c₂ f₁ f₂, Gate.Within B g) (room : ancBound B ≤ K)
    (keeps : Lined.Keeps num) (short : ∀ x, (input x).length ≤ n)
    (stages : Compiles ((Gate.ops ι).hardware Unit False) C T
      (fun a => some ((), toggle (marked cell (input a.1)) fun _ => false)) lay) :
    (reader W K M row c₁ c₂ f₁ f₂ inj cell C controls).CarriesOut input T fun t => (lay t).map fun y =>
      wordAt (qubit (K + 1) M num) (moved M row c₁ c₂ f₁ f₂ (Sum.elim (fun _ => false) y.2)) := by
  have ⟨write, erase⟩ := wf_cleaning (M := M) (c₁ := c₁) (c₂ := c₂) (f₁ := f₁) (f₂ := f₂) nodup
  have spelt γ (hγ : γ ∈ C.on .inr ++ cleaning M row c₁ c₂ f₁ f₂) ψ : circuitOperator (spell W K M num γ) *ᵥ
      funMatrix (wordAt (qubit (K + 1) M num)) *ᵥ ψ = funMatrix (wordAt (qubit (K + 1) M num)) *ᵥ γ.act ψ :=
    qubit_succ (num := num) ▸ GateSet.Wording.circuitOp_write (wf γ hγ) (qubit_injective inj) nodup_ancillas
      qubit_notMem ((Circ.anc_le (List.forall_mem_singleton.2 (within γ hγ))).trans (by simpa [ancillas] using room)) ψ
  have run y : (Gate.ops _).run (cleaning M row c₁ c₂ f₁ f₂) (Amp.ket y) = Amp.ket (moved M row c₁ c₂ f₁ f₂ y) := by
    simp only [Gate.run_ops, cleaning, moved, Circ.act_cons, Circ.act_nil, Gate.act_xor_ket write,
      Gate.act_xor_ket erase]
  have beside := stages.on (out := fun _ _ => false) (tag := id) (Sum.inr_injective (α := Fin M))
    (fun _ _ _ _ => rfl) (.of fun _ _ _ => Sum.LiftRel.inr)
  have apart := (Acts.fuse_forward beside).apart.map
    (Function.injective_id.prodMap (moved_injective (c₁ := c₁) (c₂ := c₂) (f₁ := f₁) (f₂ := f₂) nodup))
  have whole := by
    classical exact beside.after (.intro (.map (f := fun _ => id) (fun _ _ _ _ => Matrix.one_apply) apart
      (fun _ _ _ hy => ⟨_, congrArg (Option.map _) hy, run _⟩) fun _ _ _ _ _ _ _ => id) nofun)
  refine ⟨short, ?_⟩
  simpa only [start_reader, Option.map_map, Option.map_some, Function.comp_def, Ops.Place.among, extend_inr]
    using! whole.spelt (qubit_injective inj) (keeps_qubit keeps) spelt (targets_spell inj wf)

/-- With the NOT gates that write and erase the input `x`, these gates prepare the state of `T x` in the words. -/
private theorem Cleans.holds {x : X} [Fintype (S x)] {P : Set (S x)} {emb : S x → ι → Bool} {final : Y → S x}
    (h : Cleans κ P emb final val row c₁ c₂ f₁ f₂) {controls}
    (carries : (reader W K _ row c₁ c₂ f₁ f₂ inj cell C controls).CarriesOut input T fun t => (lay t).map fun y =>
      wordAt (qubit (K + 1) (wordBits * κ * m) num) (moved _ row c₁ c₂ f₁ f₂ (Sum.elim (fun _ => false) y.2)))
    (beyond : row.Disjoint (marked cell (input x)))
    (ends : ∀ t, ∀ y ∈ lay ⟨x, t⟩, t ∈ P ∧ y.2 = toggle (marked cell (input x)) (emb t))
    (hκ : 1 ≤ κ) (fits : ∀ y j, |val y j| < 2 ^ (64 * κ - 1)) :
    HoldsInWords ((reader W K _ row c₁ c₂ f₁ f₂ inj cell C controls).gates (input x)) final val ((T x).mat · ()) := by
  let place t :=
    wordAt (qubit (K + 1) _ num) (moved (wordBits * κ * m) row c₁ c₂ f₁ f₂ (Sum.elim (fun _ => false) (emb t)))
  have nots := circuitOp_negate (W := W) (K := K) (M := wordBits * κ * m) (ones := marked cell (input x)) inj
    (((List.nodup_finRange n).filter _).map cell.injective)
  obtain ⟨F, z, supp, places, run⟩ := carries.2.exists_sum (run := fun g ψ => Placed.operator g *ᵥ ψ)
    (fun _ => (mulVecLin _).isLinear) (x := x) (a := ()) rfl
  have erased t (ht : t ∈ F) :
      t ∈ P ∧ circuitOperator (negate W K _ num (marked cell (input x))) *ᵥ ket (z t) = ket (place t) := by
    obtain ⟨y, occurs, held⟩ := Option.map_eq_some_iff.1 (places t ht)
    refine ⟨(ends t y occurs).1, ?_⟩
    rw [← held, nots, toggle_moved beyond, toggle_elim, (ends t y occurs).2, toggle_toggle]
  refine ⟨P, place, fun y => words κ (val y), fun s hs s' hs' same => h.apart hs hs' (funext fun j => congrFun
      (moved_injective h.nodup (wordAt_injective (qubit_injective inj) same)) (.inr j)),
    fun t occurs => (erased t (supp t occurs)).1, ?_,
    fun y => ⟨h.mem y, registerValue_words hκ (fits y), ?_⟩, fun s u same => ?_⟩
  · rw [foldl_op_mulVec, start_reader, ← toggle_elim, ← ket, ← nots, Sum.elim_lam_const_lam_const, wordAt_zero] at run
    refine (mulVec_single_one ..).symm.trans ?_
    rw [gates_reader, circuitOp_append, circuitOp_append, ← mulVec_mulVec, ← mulVec_mulVec]
    refine (congrArg _ run).trans ?_
    rw [mulVec_sum, Finset.sum_congr rfl fun t ht => (mulVec_smul ..).trans (congrArg _ (erased t ht).2),
      Finset.sum_subset F.subset_univ fun t _ ht => smul_eq_zero_of_left (not_not.1 (mt (supp t) ht)) _]
    exact funext fun b => by simp [mulVec, dotProduct, funMatrix_apply, Pi.single_apply]
  · exact h.moved_final inj y
  · obtain ⟨y, hy⟩ := h.some s
    exact ⟨y, low_moved inj hy same⟩

end

/-! ## The programs -/

private theorem length_rowsBits {κ m : ℕ} (v : Fin m → ℤ) : (rowsBits κ [v]).length = 64 * (κ * m) := by
  simp [rowsBits, intBits]; ring

private theorem matAt_rowsBits {κ m : ℕ} (hκ : 1 ≤ κ) {v : Fin m → ℤ} (h : ∀ j, |v j| < 2 ^ (64 * κ - 1)) :
    matAt κ (rowsBits κ [v]) 0 1 m 0 = v := by
  have := matAt_of_infix (κ := κ) (r := 1) (c := m) (o := 0) (L := κ * m) (word _ (rowsBits κ [v])) [] [] rfl (by simp)
  refine Eq.trans ?_ ((congrFun this 0).trans (mat_word hκ (by simpa using h) 0))
  congr 1
  refine List.ext_getElem (by simp [inputBits, length_rowsBits]) fun i h h' => ?_
  have : i < matrixBits κ 1 m := by simpa [length_rowsBits, matrixBits, wordBits, mul_assoc] using h
  simp [inputBits, wordsNum_toWords, word, Nat.testBit_ofBits_lt _ _ this, h]

/-- The programs that compute the words from the first `w` bits of the code of the register, and back. -/
private theorem exists_cleaners {Γ : Ctx} {S Y : Γ.ι → Type} [∀ i, Enc (S i)] {m κ w : Γ.ι → ℕ}
    (unary : Γ.Unary) (short : PBd Γ fun i => (Γ.inp i).size) (hm : PolyU Γ m) (hκ : PolyU Γ κ) (hw : PolyU Γ w)
    (fit : ∀ i (s : S i), 2 * leafCount s ≤ w i + 1) {final : ∀ i, Y i → S i} {read : ∀ i, S i → Y i}
    {val : ∀ i, Y i → Fin (m i) → ℤ} {back : ∀ i, (Fin (m i) → ℤ) → Y i}
    (hval : Poly (Γ.all S) fun p => val p.1 (read p.1 p.2.1))
    (hback : Poly (Γ.ext (fun i => Fin (m i) → ℤ) fun i y => y ∈ Set.range (val i)) fun p => final p.1 (back p.1 p.2.1))
    (back_val : ∀ i y, back i (val i y) = y) (pos : ∀ i, 1 ≤ κ i) (fits : ∀ i y j, |val i y j| < 2 ^ (64 * κ i - 1)) :
    ∃ (c₁ c₂ : Γ.ι → BinaryTree) (f₁ f₂ : Γ.ι → ℕ), Poly Γ c₁ ∧ Poly Γ c₂ ∧ PolyU Γ f₁ ∧ PolyU Γ f₂ ∧ ∀ i,
      (∀ s : S i, answer (c₁ i) (f₁ i) (.ofFn fun k : Fin (w i) => (enc s).prefixCode.getD k false) =
        rowsBits (κ i) [val i (read i s)]) ∧
      ∀ y, answer (c₂ i) (f₂ i) (rowsBits (κ i) [val i y]) =
        .ofFn fun k : Fin (w i) => (enc (final i y)).prefixCode.getD k false := by
  have hM := (PBd.const 64).mul (hκ.bd.mul hm.bd)
  obtain ⟨c₁, f₁, hc₁, hf₁, write⟩ := exists_code unary short
    (x := fun i (s : S i) => List.ofFn fun k : Fin (w i) => (enc s).prefixCode.getD k false)
    (y := fun i s => rowsBits (κ i) [val i (read i s)]) hw.bd (by simp) fun le hx =>
      .rowsBits (hκ.le le) ((hval.feed (f := fun i s => val i (read i s)) le
        (hx.val_parse.of_enc fun k => parse_ofFn (fit _ _)) fun _ => trivial).cons .nil)
  obtain ⟨c₂, f₂, hc₂, hf₂, erase⟩ := exists_code unary short (x := fun i (y : Y i) => rowsBits (κ i) [val i y])
    (y := fun i y => List.ofFn fun k : Fin (w i) => (enc (final i y)).prefixCode.getD k false) hM
    (fun _ _ => (length_rowsBits _).le) fun le hx =>
      (Poly.list_pad (hw.le le) (hback.feed (f := fun i y => final i (back i y)) le
        (((Poly.matAt (hκ.le le) hx (.const (UnaryNumber.mk 0)) (.const (UnaryNumber.mk 1)) (hm.le le)).matrix_app
          (.const (0 : Fin 1))).congr fun k => matAt_rowsBits (pos _) (fits _ _)) fun k => ⟨_, rfl⟩).enc.val_prefixCode
        (.const false)).congr fun k => by rw [back_val]
  exact ⟨c₁, c₂, f₁, f₂, hc₁, hc₂, hf₁, hf₂, fun i => ⟨write i, erase i⟩⟩

/-! ## The gates are computed -/

section
variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {k K M f₁ f₂ : Γ.ι → ℕ} {num : ∀ i, ι i → Fin (k i)}
  {row ones : ∀ i, List (ι i)} {c₁ c₂ : Γ.ι → BinaryTree} {C : ∀ i, Circ (ι i)} {table : BinaryTree}
  (known : W.table = table)

private theorem poly_qubit (hM : Poly Γ M) (hnum : Poly (Γ.ext ι fun _ _ => True) fun p => num p.1 p.2.1) :
    Poly (Γ.ext (fun i => Fin (M i) ⊕ ι i) fun _ _ => True) fun p => qubit (K p.1) (M p.1) (num p.1) p.2.1 := by
  poly [qubit]

include known

/-- The gates between the NOT gates are computed one after the other. -/
private theorem streams_core [Extra] [Extra.In 𝒢] (short : PBd Γ fun i => (Γ.inp i).size) (hk : Poly Γ k)
    (hK : PolyU Γ K) (hM : PolyU Γ M) (inj : ∀ i, (num i).Injective)
    (hnum : Poly (Γ.ext ι fun _ _ => True) fun p => num p.1 p.2.1) (hrow : Poly Γ row) (hc₁ : Poly Γ c₁)
    (hc₂ : Poly Γ c₂) (hf₁ : PolyU Γ f₁) (hf₂ : PolyU Γ f₂) (hC : Streams Γ C)
    (room : ∀ i, ∀ g ∈ (C i).on .inr ++ cleaning (M i) (row i) (c₁ i) (c₂ i) (f₁ i) (f₂ i),
      g.WF ∧ Circ.anc [g] ≤ K i) :
    Streams Γ fun i => ((C i).on Sum.inr ++ cleaning (M i) (row i) (c₁ i) (c₂ i) (f₁ i) (f₂ i)).flatMap
      (spell W (K i) (M i) (num i)) := by
  have names : Small Γ (fun i => Fin (k i + K i + M i)) fun _ _ => True :=
    .of_le ((PBd.const 2).mul ((hk.nat_add hK.toPoly).nat_add hM.toPoly).leafCount) fun _ j _ =>
      leafCount_nat_mono j.2.le
  have place := (poly_qubit (K := K) hM.toPoly hnum).resize_small names.weaken fun _ => trivial
  have listed : Poly Γ fun i => ancillas (k i) (K i) (M i) :=
    (Poly.list_finRange hK).list_map (((hM.toPoly.nat_add hk).weaken.nat_add Poly.var.fin_val).of_enc fun _ => rfl)
  have spare := listed.resize_small (names.list hK.bd) fun i => by simp [ancillas]
  have cell : Poly Γ fun i => (row i).map (Sum.inr (α := Fin (M i))) := hrow.list_map Poly.var.inr
  have words : Poly Γ fun i => low (ι i) (M i) := (Poly.list_finRange hM).list_map Poly.var.inl
  have beside := hC.flatMap short (f := fun i g => Circ.on [g] (.inr : _ → Fin (M i) ⊕ _))
    ((Poly.var.cons .nil).circ_on Poly.var.inr) fun _ _ _ => nofun
  have whole : Streams Γ fun i => (C i).on .inr ++ cleaning (M i) (row i) (c₁ i) (c₂ i) (f₁ i) (f₂ i) :=
    ((beside.concat (.gate_xor hc₁ hf₁ cell words)).concat (.gate_xor hc₂ hf₂ words cell)).of_enc fun i => by
      simp [Circ.on, cleaning, ← List.map_eq_flatMap]
  exact whole.flatMap short (f := fun i => spell W (K i) (M i) (num i))
    (GateSet.Wording.poly_write known .var (fun g => (room _ _ g.2.2).1) (fun g => qubit_injective (inj g.1))
      ((hk.nat_add hK.toPoly).nat_add hM.toPoly).weaken
      (place.feed (f := fun i => qubit (K i) (M i) (num i)) Ctx.Le.refl.ext⁺ .var fun _ => trivial) spare.weaken
      (names.weaken.mono fun _ _ _ => trivial))
    fun i g hg => GateSet.Wording.write_ne_nil (room i g hg).1 (qubit_injective (inj i))
      ((room i g hg).2.trans_eq (by simp [ancillas]))

/-- The NOT gates are computed at once. -/
private theorem poly_negate (hk : Poly Γ k) (hK : Poly Γ K) (hM : Poly Γ M)
    (hnum : Poly (Γ.ext ι fun _ _ => True) fun p => num p.1 p.2.1) (hones : Poly Γ ones) :
    Poly Γ fun i => negate W (K i) (M i) (num i) (ones i) :=
  have wires : Poly Γ fun i => (ones i).map (Sum.inr (α := Fin (M i))) := hones.list_map Poly.var.inr
  (wires.list_map ((poly_qubit (K := K) hM hnum).extMono fun _ _ _ => trivial)).placed_nots.list_flatMap
    (GateSet.Wording.poly_gate known ((hk.nat_add hK).nat_add hM).weaken .var)

end

/-! ## Long circuits -/

/-- The numbers of the qubits of the input register and of the cells. -/
private abbrev index {n b : ℕ} : Wires n b → Fin (b + 0 + (n * 3 * b + 0)) := Wires.qubit 0 0

private theorem poly_index {Γ : Ctx} {n b : Γ.ι → ℕ} (hn : Poly Γ n) (hb : Poly Γ b) :
    Poly (Γ.ext (fun i => Wires (n i) (b i)) fun _ _ => True) fun p => index p.2.1 :=
  Wires.poly_qubit (o := fun _ => 0) (A := fun _ => 0) hn hb

/-- The first `w` qubits of the first work cell. -/
private def firstCell {n b w : ℕ} (pos : 0 < n) (le : w ≤ b) : List (Wires n b) :=
  (List.finRange w).map fun k : Fin w => .inr ⟨((.work, 0), k), pos, k.2.trans_le le⟩

private theorem nodup_firstCell {n b w : ℕ} (pos : 0 < n) (le : w ≤ b) : (firstCell pos le).Nodup :=
  (List.nodup_finRange w).map fun _ _ e => Fin.ext (congrArg (·.1.2) (Sum.inr.inj e))

private theorem inl_notMem_firstCell {n b w : ℕ} {pos : 0 < n} {le : w ≤ b} {k} : .inl k ∉ firstCell pos le := by
  simp [firstCell]

/-- The cells hold `a`, and the input register holds `x`. -/
private abbrev Lay.beside {A : Type} (α : Lay A) {n b : ℕ} (x : List Bool) (a : A) : Wires n b → Bool :=
  Sum.elim (x.getD · false) (α.state a ∘ Subtype.val)

/-- NOT gates on the qubits of the input register on which `x` has a one write `x`. -/
private theorem toggle_input {A : Type} (α : Lay A) (a : A) {n b : ℕ} (x : List Bool) :
    toggle (marked .inl x) (α.beside (n := n) (b := b) [] a) = α.beside x a :=
  funext fun w => by cases w <;> simp [toggle]

/-- The contents of a register that lie in the first `n` cells of `b` qubits. -/
private def Inside {A : Type} (α : Lay A) (n b : ℕ) : Set A :=
  {a | ∀ w : Site, ¬(w.1.2 < n ∧ w.2 < b) → α.state a w = false}

private theorem Lay.state_eq_false {A : Type} {α : Lay A} {a : A} {x : BinaryTree} {w : Site}
    (h : α.seat (tapes [x]) a w = false) : α.state a w = false := by
  obtain ⟨⟨_ | _ | _, _⟩, _⟩ := w
  exacts [α.state_loc .., h, h]

@[simp] private theorem Lay.state_unit (w : Site) : Lay.unit.state () w = false :=
  Lay.state_eq_false (x := .nil) (by obtain ⟨⟨_ | _ | _, _ | _⟩, _ | _⟩ := w <;> rfl)

private theorem injOn_inside {A : Type} {α : Lay A} {n b : ℕ} (inj : α.state.Injective) :
    (Inside α n b).InjOn (α.beside (n := n) (b := b) []) := by
  refine fun a ha a' ha' same => inj (funext fun w => ?_)
  by_cases inside : w.1.2 < n ∧ w.2 < b
  exacts [congrFun same (.inr ⟨w, inside⟩), (ha w inside).trans (ha' w inside).symm]

section
variable [Extra] {Q : QCtx} {A : Q.all.ι → Type} {N e c : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞}
  {α : ∀ j, Lay (A j)} {T : ∀ j, Staged Unit (A j)}

/-- The input is copied to the local cell, the gates on the cells act, and the copy is erased. -/
private abbrev Streamed.reading {n b p D} (h : Streamed Q N b n p D) (i : Q.occ.ι) : Circ (Wires (n i) (b i)) :=
  Wires.framed (h.pos i) .id 1 (D i)

variable (N e c α T) in
/-- The gates on `n i` cells of `b i ≥ c i` qubits carry out `T j` while the input register holds the input `j`
with the parameters `i`; the basis states that occur at the end lie in these cells. -/
private structure OnCells (n b p : Q.occ.ι → ℕ) (D : ∀ i, Circ (Cells (n i) (b i))) : Prop where
  cells : Poly Q.occ n
  few : ∀ i : Q.occ.ι, n i ≤ (N i + 1) * p i + e i
  streamed : Streamed Q N b n p D
  le_width : ∀ i : Q.occ.ι, c i ≤ b i
  stages : ∀ i, ∃ lay, Compiles ((Gate.ops _).hardware Unit False) (streamed.reading i) (fun j : Q.Over i => T j)
      (fun a => some ((), Lay.unit.beside (Q.all.inp a.1).prefixCode ())) lay ∧ ∀ j a, ∀ y ∈ lay ⟨j, a⟩,
    a ∈ Inside (α j) (n i) (b i) ∧ y.2 = (α j).beside (Q.all.inp j).prefixCode a

private theorem LStg.exists_onCells (h : LStg Q False N S e (fun _ => .unit) ⊤ α ⊤ T) (hN : Poly Q.par N)
    (hc : PBd Q.par c) (inj : ∀ j j', Q.π j = Q.π j' → Q.all.inp j = Q.all.inp j' → j = j') :
    ∃ n b p D, OnCells N e c α T n b p D := by
  obtain ⟨b, n, p, D, streamed, hn, sizes, -, -, stages⟩ := h.exists_gates hN (fun _ => rfl) hc (fun _ => .unit) inj
  refine ⟨_, _, _, D, hn, fun i => (sizes i).2.2, streamed, fun i => (sizes i).1, fun i => ?_⟩
  obtain ⟨lay, compiles, ends⟩ := stages i
  have erased {A : Type} (α : Lay A) a x (w : Site) :
      (α.seat (tapes [x]) a w ^^ Site.start x w) = α.state a w := by
    obtain ⟨⟨_ | _ | _, _⟩, _⟩ := w
    · simp [Lay.seat_loc]
    all_goals simp [Lay.state, Lay.seat, Site.start]
  refine ⟨_, Wires.compiles_framed (input := fun j : Q.Over i => (Q.all.inp j).prefixCode)
    (first := fun _ _ => Lay.unit.state () ∘ Subtype.val)
    (fun j j' e => Subtype.ext (inj _ _ (j.2.trans j'.2.symm) e))
    (fun j => (streamed.input_le j).trans_eq (congrArg b (Subtype.ext j.2))) (fun _ => .id)
    (by simp) (fun _ _ _ _ => rfl) (by simpa [Lay.seat_unit, Function.comp_def] using compiles), ?_⟩
  simp only [Option.mem_def, Option.map_eq_some_iff]
  rintro j a _ ⟨y, occurs, rfl⟩
  obtain ⟨-, place, outside⟩ := ends j a y occurs
  refine ⟨fun w out => ?_, congrArg (Sum.elim _) (funext fun w => (congrArg (· w ^^ _) place).trans (erased ..))⟩
  have blank := congrFun outside w
  rw [Function.extend_apply' _ _ _ fun ⟨x, e⟩ => out (e ▸ x.2)] at blank
  exact Lay.state_eq_false blank.symm

private theorem Streamed.length_add_two_le {n b p D} (h : Streamed Q N b n p D) (i : Q.occ.ι) :
    (h.reading i).length + 2 ≤ (p i + 4) * (N i + 1) := by
  rw [Wires.length_framed, add_assoc, add_mul, mul_comm (p i)]
  exact Nat.add_le_add (h.length_le i) (Nat.le_mul_of_pos_right 4 (N i).succ_pos)

/-- The written gates carry out `T j` between the NOT gates that write and erase the input `j`. -/
private theorem OnCells.carriesOut [Extra.In 𝒢] {n b p D} (on : OnCells N e c α T n b p D) (i : Q.occ.ι)
    {row c₁ c₂ f₁ f₂ controls} (nodup : row.Nodup) (room : ancBound B ≤ K)
    (within : ∀ g ∈ (on.streamed.reading i).on .inr ++ cleaning M row c₁ c₂ f₁ f₂, Gate.Within B g) :
    ∃ lay : Layout (Unit × (Wires (n i) (b i) → Bool)) fun j : Q.Over i => A j,
      (reader W K M row c₁ c₂ f₁ f₂ (num := index) Wires.qubit_injective .inl (on.streamed.reading i)
        controls).CarriesOut (fun j : Q.Over i => (Q.all.inp j).prefixCode) (T ·) (fun t => (lay t).map fun y =>
          wordAt (qubit (K + 1) M index) (moved M row c₁ c₂ f₁ f₂ (Sum.elim (fun _ => false) y.2))) ∧
      ∀ j a, ∀ y ∈ lay ⟨j, a⟩, a ∈ Inside (α j) (n i) (b i) ∧ y.2 = (α j).beside (Q.all.inp j).prefixCode a := by
  obtain ⟨lay, stages, ends⟩ := on.stages i
  have start x : toggle (marked .inl x) (fun _ => false) = Lay.unit.beside (n := n i) (b := b i) x () :=
    funext fun w => by cases w <;> simp [toggle]
  refine ⟨lay, carriesOut_reader (wf_core (Wires.wf_framed (on.streamed.wf i)) nodup) nodup within room
    Wires.keeps_qubit (fun j => ?_) (by simpa only [start] using stages), ends⟩
  have := (Q.all.inp j).length_prefixCode
  have := (show Q.at j = i from Subtype.ext j.2) ▸ on.streamed.input_le j
  omega

end

/-- Outside the first `w` qubits of the first work cell the wires are blank. -/
private theorem state_eq_false {R Z : Type} [Enc R] {γ : Lay Z} {r : R} {z : Z} {w : ℕ} (fit : 2 * leafCount r ≤ w + 1)
    (blank : ∀ k n, γ.work z k n = false ∧ γ.trash z k n = false) {x : Site} (out : ∀ k < w, x ≠ ((.work, 0), k)) :
    (Lay.cell.prod γ).state (r, z) x = false := by
  obtain ⟨⟨_ | _ | _, c⟩, k⟩ := x
  · exact Lay.state_loc ..
  · obtain _ | c := c
    · have beyond : (enc r).prefixCode.length ≤ k := by
        have := (enc r).length_prefixCode
        have := not_lt.1 fun hk => out k hk rfl
        unfold leafCount at fit
        omega
      simp [Lay.state, Lay.seat, Lay.prod, Lay.cell, Lay.code, List.getElem?_eq_none beyond]
    · simp [Lay.state, Lay.seat, Lay.prod, Lay.cell, blank]
  · simp [Lay.state, Lay.seat, Lay.prod, Lay.cell, blank]

section
variable {A R Z Y : Type} [Enc R] {u : A ≃ R × Z} {γ : Lay Z} {n b w : ℕ} {pos : 0 < n} {le : w ≤ b}

/-- The first `w` qubits of the first work cell hold the code of the small registers. -/
private theorem map_state_row (a : A) (x : List Bool) :
    (firstCell pos le).map (((Lay.cell.prod γ).comap u).beside x a) =
      .ofFn fun k : Fin w => (enc (u a).1).prefixCode.getD k false := by
  simp [firstCell, List.ofFn_eq_map, Function.comp_def, Lay.state, Lay.seat, Lay.comap, Lay.prod, Lay.cell, Lay.code]

/-- The programs that compute the words from the code and back clean the first work cell. -/
private theorem cleans_row [Enc.Injective R] (inj : γ.Inj) (fit : ∀ r : R, 2 * leafCount r ≤ w) {z₀ : Z}
    (blank : ∀ k n, γ.work z₀ k n = false ∧ γ.trash z₀ k n = false) {final : Y → R} {read : R → Y}
    {val : Y → Fin m → ℤ} (read_final : ∀ y, read (final y) = y) {c₁ c₂ f₁ f₂}
    (write : ∀ r : R, answer c₁ f₁ (.ofFn fun k : Fin w => (enc r).prefixCode.getD k false) = rowsBits κ [val (read r)])
    (erase : ∀ y, answer c₂ f₂ (rowsBits κ [val y]) = .ofFn fun k : Fin w => (enc (final y)).prefixCode.getD k false) :
    Cleans κ (Inside ((Lay.cell.prod γ).comap u) n b) (((Lay.cell.prod γ).comap u).beside [])
      (fun y => u.symm (final y, z₀)) val (firstCell pos le) c₁ c₂ f₁ f₂ :=
  have clear y (x : Site) (out : ∀ k < w, x ≠ ((.work, 0), k)) :
      ((Lay.cell.prod γ).comap u).state (u.symm (final y, z₀)) x = false :=
    (congrArg ((Lay.cell.prod γ).state · x) (u.apply_symm_apply _)).trans
      (state_eq_false ((fit _).trans (Nat.le_succ _)) blank out)
  { apart := injOn_inside ((Lay.inj_cell.prod inj).state.comp u.injective)
    mem y x out := clear y x fun k hk e => out (e ▸ ⟨pos, hk.trans_le le⟩)
    nodup := nodup_firstCell ..
    some a := ⟨_, by rw [map_state_row, write]⟩
    read y := by rw [map_state_row, write, Equiv.apply_symm_apply, read_final]
    back y := by rw [map_state_row, erase, Equiv.apply_symm_apply]
    clear
      | _, .inl _, _ => rfl
      | y, .inr x, out => clear y x fun k hk e =>
        out (List.mem_map.2 ⟨⟨k, hk⟩, List.mem_finRange _, congrArg _ (Subtype.ext e.symm)⟩) }

end

/-- The small registers lie in one cell; in the basis state `(final y, z₀)`, which holds `y`, all other cells are
blank. The circuit is the long circuit, which depends on the parameters only, preceded and followed by the NOT gates
that write and erase its input. -/
theorem LStg.exists_written [Extra] [Extra.In 𝒢] {table : BinaryTree} (worded : 𝒢.Worded table) {Q : QCtx}
    {A R Z Y : Q.par.ι → Type} [∀ i, Enc (R i)] [∀ i, Enc.Injective (R i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Enc (Y i)] [∀ i, Fintype (Y i)] (u : ∀ i, A i ≃ R i × Z i)
    {N e m κ : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞} {γ : ∀ i, Lay (Z i)} {T : ∀ j, Staged Unit (A (Q.π j))}
    (h : LStg Q False N S e (fun _ => .unit) ⊤ (fun j => (Lay.cell.prod (γ (Q.π j))).comap (u (Q.π j))) ⊤ T)
    (hN : Poly Q.par N) {q : Q.par.ι → ℕ} (hq : PBd Q.par q) (window : ∀ i, e i ≤ q i * (N i + 1))
    (apart : ∀ j j', Q.π j = Q.π j' → Q.all.inp j = Q.all.inp j' → j = j')
    (hR : Small Q.par R fun _ _ => True) (inj : ∀ i, (γ i).Inj)
    {z₀ : ∀ i, Z i} (blank : ∀ i k n, (γ i).work (z₀ i) k n = false ∧ (γ i).trash (z₀ i) k n = false)
    (hm : PolyU Q.par m) (hκ : PolyU Q.par κ) {final : ∀ i, Y i → R i} {read : ∀ i, R i → Y i}
    {val : ∀ i, Y i → Fin (m i) → ℤ} {back : ∀ i, (Fin (m i) → ℤ) → Y i}
    (hval : Poly (Q.par.all R) fun p => val p.1 (read p.1 p.2.1))
    (hback : Poly (Q.par.ext (fun i => Fin (m i) → ℤ) fun i y => y ∈ Set.range (val i))
      fun p => final p.1 (back p.1 p.2.1))
    (read_final : ∀ i y, read i (final i y) = y) (back_val : ∀ i y, back i (val i y) = y)
    (pos : ∀ i, 1 ≤ κ i) (fits : ∀ i y j, |val i y j| < 2 ^ (64 * κ i - 1)) :
    ∃ (F : ∀ i : Q.occ.ι, InputCircuit (wordBits * κ i * m i) 𝒢.Gate) (p : Q.occ.ι → ℕ), PBd Q.occ p ∧
      (Poly Q.occ fun i => (F i).frame) ∧ (Streams Q.occ fun i => (F i).core) ∧
      (∀ i : Q.occ.ι, ∃ (last : _) (rest : A i → BitVec (F i).qubits),
        (F i).CarriesOut (fun j : Q.Over i => (Q.all.inp j).prefixCode) (T ·) last ∧
        ∀ j t (x : BitVec (F i).a) (y : BitVec (wordBits * κ i * m i)), last ⟨j, t⟩ = some (x ++ y) →
          List.ofFn (registerValue y) = .ofFn (val _ (read _ (u _ t).1)) ∧
            (x ++ y) ^^^ (F i).start (Q.all.inp j).prefixCode = rest (j.2 ▸ t) ∧
            (u _ t = (final _ (read _ (u _ t).1), z₀ _) → rest (j.2 ▸ t) = 0#_ ++ y)) ∧
      let U j := (F (Q.at j)).gates (Q.all.inp j).prefixCode
      Lng Q.all (fun _ => []) (fun j => N (Q.π j)) (fun _ => ⊤) U ∧
      ∀ j, (U j).length ≤ (N (Q.π j) + 1) * p (Q.at j) ∧ (F (Q.at j)).qubits ≤ (N (Q.π j) + 1) * p (Q.at j) ∧
        ∀ (μ : PMF (Fin (m (Q.π j)) → ℤ)) (ε : ℝ),
          gap (fun y => (u _).symm (final _ y, z₀ _)) (val _) ((T j).mat · ()) (squareRootState μ) ≤ ε →
            Prepares (U j) μ.real ε := by
  obtain ⟨W, known⟩ := worded
  obtain ⟨_, hr, le⟩ := hR
  obtain ⟨w, hw, le'⟩ := h.fine.ok.unary _ ((PBd.const 2).mul hr)
  have fit i (r : R i) : 2 * leafCount r ≤ w i := (Nat.mul_le_mul_left 2 (le i r trivial)).trans (le' i)
  obtain ⟨n, b, p, D, on⟩ := h.exists_onCells hN hw.bd apart
  obtain ⟨c₁, c₂, f₁, f₂, hc₁, hc₂, hf₁, hf₂, programs⟩ := exists_cleaners h.fine.ok.unary h.fine.short hm hκ hw
    (fun i r => (fit i r).trans (Nat.le_succ _)) hval hback back_val pos fits
  have streams : Streams Q.occ on.streamed.reading := on.streamed.framed h.fine (.const _) (.const (UnaryNumber.mk 1))
  obtain ⟨t, ht, small⟩ := streams.small
  have hM : PolyU Q.par fun i => wordBits * κ i * m i := by poly [wordBits]
  let B (i : Q.occ.ι) := t i + ((c₁ i).size + (c₂ i).size + f₁ i + f₂ i + w i + wordBits * κ i * m i)
  have hB : PBd Q.occ B :=
    ht.add (((((hc₁.leafCount.add hc₂.leafCount).add hf₁.bd).add hf₂.bd).add hw.bd).add hM.bd).weakenSub
  obtain ⟨K, hK, room⟩ := h.fine.ok.unary_occ _ (ancBound.bd hB)
  let row i := firstCell (on.streamed.pos i) (on.le_width i)
  have hb := on.streamed.width
  have hk : Poly Q.occ fun i => b i + 0 + (n i * 3 * b i + 0) :=
    hb.toPoly.nat_add ((on.cells.nat_mul (.const 3)).nat_mul hb.toPoly)
  have input : Poly Q.all fun j => (Q.all.inp j).prefixCode := Poly.val_prefixCode ⟨.inp, h.fine.ok.inp⟩
  have occ : Q.all.Le Q.occ Q.at := h.fine.ok.up.toSub _
  have width : PolyU Q.all fun j => b (Q.at j) := hb.le occ
  have within i : ∀ g ∈ on.streamed.reading i, g.Within (B i) := fun g hg =>
    g.within_leafCount.mono ((small i g hg).trans (Nat.le_add_right ..))
  have bounded (i : Q.occ.ι) :
      ∀ x ∈ [(c₁ i).size, (c₂ i).size, f₁ i, f₂ i, (row i).length, wordBits * κ i * m i], x ≤ B i := by
    simp [B, row, firstCell]
    omega
  have inside i := within_core (within i) (bounded i)
  have wf i : Circ.WF ((on.streamed.reading i).on .inr ++
      cleaning (wordBits * κ i * m i) (row i) (c₁ i) (c₂ i) (f₁ i) (f₂ i)) :=
    wf_core (Wires.wf_framed (on.streamed.wf i)) (nodup_firstCell ..)
  have core := streams_core known (num := fun _ => index) (row := row) h.fine.short.weakenSub hk hK hM.weakenSub
    (fun _ => Wires.qubit_injective) (poly_index on.cells hb.toPoly) (by poly [row, firstCell])
    hc₁.weakenSub hc₂.weakenSub hf₁.weakenSub hf₂.weakenSub streams
    fun i g hg => ⟨wf i g hg, (Circ.anc_le (List.forall_mem_singleton.2 (inside i g hg))).trans (room i)⟩
  have nots := poly_negate known (num := fun _ => index) (ones := fun j => marked .inl (Q.all.inp j).prefixCode)
    (hk.le occ)
    (hK.toPoly.le occ) (h.fine.ok.poly hM.toPoly) (poly_index (on.cells.le occ) width.toPoly)
    (show Poly Q.all fun j => ((List.finRange (b (Q.at j))).filter fun k : Fin _ =>
      (Q.all.inp j).prefixCode.getD k false).map Sum.inl by poly)
  have register := poly_negate known (num := fun _ => index) (ones := fun i => (List.finRange (b i)).map .inl) hk
    hK.toPoly hM.toPoly.weakenSub (poly_index on.cells hb.toPoly) (by poly)
  have factor : PBd Q.occ fun i => (p i + 4) * (10 * gateBound (B i)) :=
    (on.streamed.factor.add (.const 4)).mul ((PBd.const 10).mul hB.gateBound)
  have long := (core.le occ).lng (V := fun _ => []) (T := fun j => N (Q.π j)) h.fine.ok.inp
    (.of_nat (factor.le occ) fun j => (length_core (inside _)).trans
      ((Nat.mul_le_mul_right _ (on.streamed.length_add_two_le _)).trans_eq (mul_right_comm ..))) .top
  let wires (i : Q.occ.ι) := (3 * (p i + q i) + 1) * b i + (K i + 1) + wordBits * κ i * m i
  have hwires : PBd Q.occ wires := (((((PBd.const 3).mul (on.streamed.factor.add hq.weakenSub)).add (.const 1)).mul
    hb.bd).add (hK.bd.add (.const 1))).add hM.bd.weakenSub
  have qubits (i : Q.occ.ι) :
      b i + 0 + (n i * 3 * b i + 0) + (K i + 1) + wordBits * κ i * m i ≤ (N i + 1) * wires i := by
    have cells : n i ≤ (N i + 1) * (p i + q i) := by nlinarith [on.few i, window i]
    calc _ ≤ (N i + 1) * b i + (N i + 1) * (p i + q i) * 3 * b i + (N i + 1) * (K i + 1) +
            (N i + 1) * (wordBits * κ i * m i) := by
          simp only [add_zero]
          generalize wordBits * κ i * m i = bits
          gcongr <;> exact Nat.le_mul_of_pos_left _ (N i).succ_pos
      _ = _ := by ring
  have apartFrom i x : (row i).Disjoint (marked .inl x) :=
    fun w read held => have ⟨_, _, cell⟩ := List.mem_map.1 held; inl_notMem_firstCell (cell ▸ read)
  have cleans (i : Q.occ.ι) := cleans_row (u := u i) (pos := on.streamed.pos i) (le := on.le_width i) (inj i)
    (fit i) (blank i) (read_final i) (programs i).1 (programs i).2
  have controls i l := notMem_target (W := W) (K := K i) (num := index) Wires.qubit_injective (wf i)
    (notMem_targets_core (i := .inl l) (fun γ hγ => Wires.reads_framed γ hγ l) inl_notMem_firstCell)
  let F i := reader W (K i) _ (row i) (c₁ i) (c₂ i) (f₁ i) (f₂ i) Wires.qubit_injective .inl (on.streamed.reading i)
    (controls i)
  choose lay carries ends using fun i => on.carriesOut (W := W) i (nodup_firstCell ..) (room i) (inside i)
    (controls := controls i)
  refine ⟨F, fun i => 20 * b i + (p i + 4) * (10 * gateBound (B i)) + wires i,
    (((PBd.const 20).mul hb.bd).add factor).add hwires,
    ((hk.nat_add hK.toPoly.nat_succ).mk register).congr fun i => ?_, core, fun i => ?_,
    ((Lng.small nots).append (long.append (.small nots))).congr fun j => ?_, fun j => ?_⟩
  · simp only [F, InputCircuit.frame, Placed.nots, GateSet.Wording.list, List.flatMap_map,
      List.map_map, List.map_singleton, List.flatMap_singleton, List.flatMap_assoc]
    rfl
  · refine ⟨_, fun t => wordAt (qubit (K i + 1) _ index) (moved _ (row i) (c₁ i) (c₂ i) (f₁ i) (f₂ i)
      (Sum.elim (fun _ => false) (((Lay.cell.prod (γ i)).comap (u i)).beside [] t))), carries i,
      fun ⟨j, over⟩ t x y placed => ?_⟩
    obtain rfl : Q.at j = i := Subtype.ext over
    obtain ⟨held, occurs, placed⟩ := Option.map_eq_some_iff.1 placed
    have value := (programs (Q.π j)).1 (u _ t).1
    rw [← map_state_row (γ := γ _) (pos := on.streamed.pos (Q.at j)) (le := on.le_width (Q.at j)) _
      (Q.all.inp j).prefixCode, ← (ends _ _ t held occurs).2] at value
    have output := low_moved Wires.qubit_injective value placed
    refine ⟨?_, ?_, fun blank => ?_⟩
    · rw [← output, registerValue_words (pos _) (fits _ _)]
    · rw [← placed, (ends _ _ t held occurs).2, ← toggle_input]
      exact moved_xor_start (apartFrom _ _) _
    · have last := (cleans (Q.at j)).moved_final (K := K (Q.at j) + 1) (num := index) Wires.qubit_injective
        (read _ (u _ t).1)
      rwa [← (u _).eq_symm_apply.2 blank, output] at last
  · exact (gates_reader _).symm
  let i := Q.at j
  refine ⟨(length_gates (inside i) _).trans ?_, (qubits i).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)),
    fun μ ε near => ?_⟩
  · calc _ ≤ 20 * b i * (N i + 1) + (p i + 4) * (N i + 1) * (10 * gateBound (B i)) + wires i * (N i + 1) := by
          grw [on.streamed.length_add_two_le i, ← Nat.le_add_right, ← Nat.le_mul_of_pos_right _ (N i).succ_pos]
      _ = _ := by ring
  have holds := Cleans.holds (S := fun j : Q.Over i => A (Q.π j)) (x := ⟨j, rfl⟩) (cleans i) (carries i) (apartFrom i _)
    (fun t y occurs => (ends i _ t y occurs).imp_right (·.trans (toggle_input ..).symm)) (pos i) (fits i)
  exact holds.prepares (Function.LeftInverse.injective (back_val i)) near

end QL
