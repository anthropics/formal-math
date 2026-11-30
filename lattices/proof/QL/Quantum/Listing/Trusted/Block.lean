/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Listing.Trusted.Given
public import QL.Quantum.GateSets.Further
import QL.Quantum.Stages.Rules.Forms
import Batteries.Data.BitVec.Lemmas
public import QLStatement.Base.Tie.Circuit.Swaps
public import QL.Quantum.Ops.Calls.Basic
import QL.Quantum.Listing.Universal.Gate
import QL.Ket.Method.Erase

/-! # The unitary form `𝒞°` of a given circuit as a part of a uniform circuit (P01 Definition A.8)

The gates of `𝒞` are placed one for one; the input register is written from the data, is only a control, and is
erased. -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Common

namespace Common.QuantumCircuit

variable {G : Type} [Gates G] (C : QuantumCircuit G)

/-- What `𝒞°` does if its input register holds `x`. -/
@[expose] noncomputable def block [Gates.Matrices G] (x : Fin C.inputQubits → Bool) : Matrix C.Work C.Work ℂ :=
  .of fun p q =>
  circuitOperator C.gates (C.join (.ofFn x) (.ofFn p.1) (.ofFnLE p.2)) (C.join (.ofFn x) (.ofFn q.1) (.ofFnLE q.2))

/-- The input register holds `x`. -/
private def Given (x : Fin C.inputQubits → Bool) (y : Fin (C.inputQubits + C.outputQubits + C.otherQubits) → Bool) :
    Prop :=
  ∀ i, y (Hole.wires _ _ _ (.inl i)) = x i

/-- The input register is left out. -/
private def drop (y : Fin (C.inputQubits + C.outputQubits + C.otherQubits) → Bool) : C.Work :=
  (fun i => y (Hole.wires _ _ _ (.inr (.inl i))), fun i => y (Hole.wires _ _ _ (.inr (.inr i))))

variable {C}

/-- The other qubits, as one word. -/
private def packed (C : QuantumCircuit G) : C.Work ≃ (Fin C.outputQubits → Bool) × BitVec C.otherQubits :=
  (Equiv.refl _).prodCongr (bitsEquiv _).symm

private theorem place_eq (x : Fin C.inputQubits → Bool) (p : C.Work) (i) :
    C.place x p i = Sum.elim x (Sum.elim p.1 p.2) ((Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm i) := by
  obtain ⟨i | i | i, rfl⟩ := (Hole.wires C.inputQubits C.outputQubits C.otherQubits).surjective i <;>
    rw [Equiv.symm_apply_apply] <;>
    simp [place, join, Hole.wires, BitVec.getElem_ofFnLE]
  omega

private theorem drop_place (x : Fin C.inputQubits → Bool) (p : C.Work) : C.drop (C.place x p) = p := by
  simp [drop, place_eq]

private theorem given_place (x : Fin C.inputQubits → Bool) (p : C.Work) : C.Given x (C.place x p) := by
  simp [Given, place_eq]

private theorem Given.place_drop {x : Fin C.inputQubits → Bool} {y} (h : C.Given x y) : C.place x (C.drop y) = y := by
  funext i
  obtain ⟨i | i | i, rfl⟩ := (Hole.wires C.inputQubits C.outputQubits C.otherQubits).surjective i <;>
    simp [place_eq, drop, h _]

variable [Gates.Matrices G] [Gates.Lawful G]

theorem WellFormed.isUnitary_block (h : C.WellFormed) (x : Fin C.inputQubits → Bool) : IsUnitary (C.block x) :=
  (h.isUnitary x).submatrix C.packed

/-- Deferred measurement: the output of `𝒞` is distributed as the content of the output register after `𝒞°`. -/
theorem WellFormed.law_block (h : C.WellFormed) (x : Fin C.inputQubits → Bool) :
    (born (C.block x *ᵥ ket C.clear)).map Prod.fst = C.law x := by
  have start : ket C.clear = tensorOfTwo (ket fun _ => false) (C.box h C.blank).adv ∘ C.packed := by
    have zero : C.packed C.clear = (fun _ => false, 0) :=
      Prod.ext rfl (by ext i hi; simp [packed, clear, bitsEquiv])
    funext p
    change _ = tensorOfTwo (ket _) (ket (0 : BitVec C.otherQubits)) (C.packed p)
    simp only [tensorOfTwo_single, ← zero, Pi.single_apply, C.packed.injective.eq_iff]
  have run : C.block x *ᵥ ket C.clear =
      ((C.box h C.blank).V x *ᵥ tensorOfTwo (ket fun _ => false) (C.box h C.blank).adv) ∘ C.packed := by
    rw [start]
    refine (submatrix_mulVec_equiv ((C.box h C.blank).V x) _ C.packed C.packed).trans ?_
    exact congrArg (fun ψ => (_ *ᵥ ψ) ∘ _) (funext fun p => congrArg _ (C.packed.apply_symm_apply p))
  rw [← law_box h, HBox.law, run]
  exact map_born_comp_equiv C.packed ((C.box h C.blank).nsq_run x) Prod.fst

/-- The input register keeps its content. -/
private theorem WellFormed.given_iff (h : C.WellFormed) {l} (sub : l ⊆ C.gates) {x : Fin C.inputQubits → Bool} {y z}
    (hy : (circuitOperator l).submatrix .ofFnLE .ofFnLE y z ≠ 0) : C.Given x z ↔ C.Given x y :=
  forall_congr' fun i => by
    have kept := h.input_kept sub hy (i := Hole.wires _ _ _ (.inl i)) i.2
    simp only [Fin.getElem_fin, BitVec.getElem_ofFnLE] at kept
    rw [show y _ = z _ from kept]

omit [Gates.Lawful G] in
/-- The first `k` gates, one in each round; `H` shows the register. -/
theorem mat_rounds {n : ℕ} {H : Staged (Fin n → Bool) (Fin n → Bool)} (shows : H.mat = 1) (l : List (Placed n G))
    (k : ℕ) : (Staged.iter (S := fun _ => Fin n → Bool)
      (fun i => .seq (.step ((circuitOperator l[i]?.toList).submatrix .ofFnLE .ofFnLE)) H) k).mat =
      (circuitOperator (l.take k)).submatrix .ofFnLE .ofFnLE := by
  induction k with
  | zero => exact (Staged.mat_map id).trans (funMatrix_id.trans (submatrix_one_equiv (bitsEquiv n).symm).symm)
  | succ k ih =>
    rw [Staged.iter, Staged.mat_seq, Staged.mat_seq, shows, one_mul, Staged.mat_step, ih, List.take_add_one,
      circuitOp_append]
    exact submatrix_mul_equiv _ _ _ (bitsEquiv n).symm _

omit [Gates.Lawful G] in
theorem mat_staged (x : Fin C.inputQubits → Bool) : (C.staged x).mat = C.block x := by
  have back (z : BitVec (C.inputQubits + C.outputQubits + C.otherQubits)) : BitVec.ofFnLE (z[·]) = z :=
    (bitsEquiv _).left_inv z
  have all := mat_rounds (H := .holdsBits id) (by ext; simp [Staged.holdsBits, one_apply])
    C.gates C.gates.length
  rw [List.take_length] at all
  rw [staged, Staged.mat_map_seq, Staged.mat_seq_adj_map]
  ext p q
  exact (congrFun₂ all _ _).trans (congrArg₂ (circuitOperator C.gates) (back _) (back _))

variable (C) in
theorem nsq_gates : nsq (fun y => (circuitOperator C.gates).submatrix .ofFnLE .ofFnLE y fun _ => false) = 1 := by
  have all := (circuitOp_isUnitary C.gates).submatrix (bitsEquiv _).symm
  have one := (nsq_mulVec_of_isometry _ all _).trans (nsq_ket fun _ => false)
  rw [mulVec_single_one] at one
  exact one

/-- Deferred measurement, for the state of all qubits, which start in `|0⟩`. -/
theorem WellFormed.law_gates (h : C.WellFormed) :
    (born fun y => (circuitOperator C.gates).submatrix .ofFnLE .ofFnLE y fun _ => false).map
      (fun y (k : Fin C.outputQubits) => y ((k.natAdd C.inputQubits).castAdd C.otherQubits)) =
        C.law fun _ => false := by
  let x : Fin C.inputQubits → Bool := fun _ => false
  have back (z : BitVec (C.inputQubits + C.outputQubits + C.otherQubits)) : BitVec.ofFnLE (z[·]) = z :=
    (bitsEquiv _).left_inv z
  have zero : C.place x C.clear = fun _ => false := funext fun i => by
    rw [place_eq]
    rcases (Hole.wires C.inputQubits C.outputQubits C.otherQubits).symm i with _ | _ | _ <;> rfl
  have placed : (fun y => (circuitOperator C.gates).submatrix .ofFnLE .ofFnLE y fun _ => false) ∘ C.place x =
      C.block x *ᵥ ket C.clear := funext fun p => by
    rw [mulVec_single_one, ← zero]
    exact congrArg₂ (circuitOperator C.gates) (back _) (back _)
  have unit : nsq (C.block x *ᵥ ket C.clear) = 1 :=
    (nsq_mulVec_of_isometry _ (h.isUnitary_block x) _).trans (nsq_ket _)
  rw [born_eq_map (Function.LeftInverse.injective (drop_place x)) placed C.nsq_gates unit, PMF.map_comp, ← h.law_block]
  refine congrArg (PMF.map · _) (funext fun p => funext fun k => ?_)
  exact congrFun (congrArg Prod.fst (drop_place x p)) k

end Common.QuantumCircuit

section
variable {Γ : Ctx} {G : Type} [Gates G] [Enc G] {C : Γ.ι → QuantumCircuit G} (hC : Poly Γ C)
include hC

private theorem Poly.circuit_place {x : ∀ i, Fin (C i).inputQubits → Bool} {p : ∀ i, (C i).Work} (hx : Poly Γ x)
    (hp : Poly Γ p) :
    Poly Γ fun i => (C i).place (x i) (p i) :=
  .lam (.fin ((hC.circuit_a.un_add hC.circuit_o).un_add hC.circuit_w)) <| .congr
    (.sum_elim (.hole_wires_symm hC.circuit_a.toPoly.weaken hC.circuit_o.toPoly.weaken .var) (hx.weaken.weaken.app .var)
      (.sum_elim .var (hp.fst.weaken.weaken.weaken.app .var) (hp.snd.weaken.weaken.weaken.app .var)))
    fun _ => (QuantumCircuit.place_eq ..).symm

private theorem Poly.circuit_drop {y : ∀ i, Fin ((C i).inputQubits + (C i).outputQubits + (C i).otherQubits) → Bool}
    (hy : Poly Γ y) :
    Poly Γ fun i => (C i).drop (y i) :=
  have a := hC.circuit_a.toPoly
  have o := hC.circuit_o.toPoly
  .mk (.lam (.fin hC.circuit_o) (hy.weaken.app (.hole_wires a.weaken o.weaken Poly.var.inl.inr)))
    (.lam (.fin hC.circuit_w) (hy.weaken.app (.hole_wires a.weaken o.weaken Poly.var.inr.inr)))

theorem Poly.reg_work : Small Γ (fun i => (C i).Work) ⊤ :=
  QCtx.Reg.prod (Q := .of Γ) (.pi (.fin hC.circuit_o) .bool) (.pi (.fin hC.circuit_w) .bool)

theorem Poly.circuit_clear : Poly Γ fun i => (C i).clear := by
  exact .mk (.lam (.fin hC.circuit_o) (.const false)) (.lam (.fin hC.circuit_w) (.const false))

end

section
variable {n : ℕ} (l : List (Placed n))

/-- The gates of the machine, one for one (S as two T). -/
@[reducible] private def job : HJob := ⟨n, 0, .of (l.flatMap Placed.hgates)⟩

private theorem wf_job : (job l).WF 0 0 :=
  HCirc.all_of.2 fun _ hg => have ⟨p, _, hg⟩ := List.mem_flatMap.1 hg; (p.of_mem_hgates hg).1

private theorem gatesOp_job : gatesOp (job l).toJob.gates = (circuitOperator l).submatrix .ofFnLE .ofFnLE := by
  refine ext_iff_mulVec.2 fun ψ => funext fun y => ?_
  obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective y
  refine ((HJob.act_toJob (wf_job l) rfl .empty (ψ ·.1) _ nofun).symm.trans (Placed.act_flatMap l _ _ y _)).trans ?_
  exact (congrArg _ ((bitsEquiv n).left_inv y)).symm.trans
    (congrFun (submatrix_mulVec_equiv _ ψ _ (bitsEquiv n).symm) _).symm

end

instance : Gates.Native (G := Crypto.Gate) ⊤ where
  gates {Γ n} hn l hl := by
    refine ⟨fun _ p => (job [p]).toJob.gates, hl.list_flatMap ?_, fun _ _ _ => ⟨(wf_job _).toJob, gatesOp_job _⟩⟩
    have gate : Poly (Γ.ext (fun i => Placed (n i)) fun i p => p ∈ l i) fun p => [p.2.1] := Poly.var.cons .nil
    have gates := gate.list_flatMap (f := fun _ p => p.hgates (ρ := Fin 0)) Poly.var.placed_hgates
    refine Poly.hjob_toJob_gates (J := fun p => job [_]) (.hjob_mk hn.weaken (.const _) (.hcirc_of gates)) ?_
    exact ((PBd.const 2).mul hn.bd.weaken).add gates.cost_of

section Plain

variable {X Θ : Type} {A : X → Type} {P : ∀ x, A x → Prop} {τ : X → Θ} {y z : ∀ x, A x → Wire → Bool}

open Classical in
/-- The basis states with `P` occur, and the wires hold `y`. -/
private noncomputable def occurring (P : ∀ x, A x → Prop) (τ : X → Θ) (y : ∀ x, A x → Wire → Bool) :
    Layout (Ops.Place Θ Wire) A := fun a => if P a.1 a.2 then some (τ a.1, y a.1 a.2) else none

private theorem mem_occurring {a w} : w ∈ occurring P τ y a ↔ P a.1 a.2 ∧ (τ a.1, y a.1 a.2) = w := by simp [occurring]

variable [Extra]

private theorem apart_of_moves {K : Circ Wire} (moves : ∀ x a, K.act (.ket (y x a)) = .ket (z x a))
    (apart : Apart (occurring P τ z)) : Apart (occurring P τ y) := fun a a' w h h' => by
  obtain ⟨occurs, rfl⟩ := mem_occurring.1 h
  obtain ⟨occurs', same⟩ := mem_occurring.1 h'
  obtain ⟨tags, bits⟩ := Prod.mk.inj same
  have kets : Amp.ket (z a'.1 a'.2) = Amp.ket (z a.1 a.2) := by rw [← moves, ← moves, bits]
  have wires : z a'.1 a'.2 = z a.1 a.2 := by
    by_contra ne
    simpa [Amp.ket, ne] using congrFun kets (z a'.1 a'.2)
  exact apart _ _ _ (mem_occurring.2 ⟨occurs, rfl⟩) (mem_occurring.2 ⟨occurs', Prod.ext tags wires⟩)

open Classical in
/-- The circuit `K` moves the basis states from one place to another, and its inverse moves them back. -/
private theorem applies_one {K : Circ Wire} (moves : ∀ x a, K.act (.ket (y x a)) = .ket (z x a))
    (back : ∀ x a, K.adj.act (.ket (z x a)) = .ket (y x a)) (apart : Apart (occurring P τ y))
    (apart' : Apart (occurring P τ z)) :
    ((Gate.ops Wire False).hardware Θ True).applies K (fun _ => 1) (occurring P τ y) (occurring P τ z) := by
  refine ⟨.move apart' fun x a _ h => ?_,
    fun _ => .map (f := fun _ => id) (fun _ _ _ _ => by simp [one_apply, eq_comm]) apart fun x a _ h => ?_⟩
  all_goals obtain ⟨occurs, rfl⟩ := mem_occurring.1 h
  · exact ⟨_, mem_occurring.2 ⟨occurs, rfl⟩, by simpa [Gate.run_ops] using moves x a⟩
  · exact ⟨_, mem_occurring.2 ⟨occurs, rfl⟩, by simpa [Gate.run_ops] using back x a⟩

variable {n : X → ℕ} {P : ∀ x, (Fin (n x) → Bool) → Prop} {s : X → List Bool}

/-- The register lies on the third tape, one bit on each wire; the first tape holds `s x`. -/
private noncomputable abbrev plainly (P : ∀ x, (Fin (n x) → Bool) → Prop) (τ : X → Θ) (s : X → List Bool) :=
  occurring P τ fun x a => rawTapes (s x) [] (.ofFn a)

private theorem compiles_holdsBits (apart : Apart (plainly P τ s)) {m : ℕ} (width : ∀ x, n x = m) :
    Compiles ((Gate.ops Wire False).hardware Θ True) [] (fun _ => .holdsBits id) (plainly P τ s) (plainly P τ s) := by
  obtain rfl : n = fun _ => m := funext width
  refine .holds ⟨rfl, apart, Lined.firstOf fun k : Fin m => ⟨2, k⟩, _,
    .firstOf (Lined.Keeps.straight_firstOf (.of fun _ _ _ step => ⟨rfl, step⟩)),
    Lined.apart_firstOf (third_injective _), fun a _ h => ?_⟩
  obtain ⟨-, rfl⟩ := mem_occurring.1 h
  exact Lined.readOff_firstOf fun k => by simp [rawTapes]

/-- Gates on these wires. -/
private theorem applies_gates [al : Allowed] (apart : Apart (plainly P τ s)) {D : ∀ x, Circ (Fin (n x))}
    (wf : ∀ x, (D x).WF)
    {E : Circ Wire} (hE : ∀ x, E = (D x).on fun k => ⟨2, k⟩)
    (keeps : ∀ x a b, gatesOp (D x) b a ≠ 0 → (P x a ↔ P x b)) :
    ((Gate.ops Wire False).hardware Θ True).applies E (fun x => gatesOp (D x)) (plainly P τ s) (plainly P τ s) := by
  have one {D : ∀ x, Circ (Fin (n x))} (wf : ∀ x, (D x).WF (al := .both ⊤)) {E : Circ Wire}
      (hE : ∀ x, E = (D x).on fun k => ⟨2, k⟩)
      (keeps : ∀ x a b, gatesOp (D x) b a ≠ 0 → P x a → P x b) :
      (Gate.ops Wire False).Applies E (fun x => gatesOp (D x)) (plainly P τ s) (plainly P τ s) := by
    refine ⟨apart, fun x a _ h => ?_, by unmeasured⟩
    obtain ⟨occurs, rfl⟩ := mem_occurring.1 h
    refine ⟨Finset.univ.filter (gatesOp (D x) · a ≠ 0), fun b => rawTapes (s x) [] (.ofFn b), by simp,
      fun b hb => mem_occurring.2 ⟨keeps x a b (by simpa using hb) occurs, rfl⟩, ?_⟩
    rw [Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_smul, Gate.run_ops, hE x, ← extend_raw,
      (wf x).act_on_ket (third_injective _)]
    simp only [extend_raw]
  replace wf x : (D x).WF (al := .both ⊤) := (wf x).le fun _ _ _ => trivial
  refine ⟨one wf hE fun x a b ne => (keeps x a b ne).1, fun _ => ?_⟩
  have inverse x := (wf x).gatesOp_adj
  simpa only [inverse] using one (D := fun x => (D x).adj) (fun x => (wf x).adj)
    (fun x => by rw [Gate.adj_ops, hE x, Circ.adj_on]) fun x a b ne => (keeps x b a (by simpa [inverse] using ne)).2

end Plain

/-- The register is unpacked, the circuits `D i p` act on its qubits one after the other, and it is packed again. -/
private theorem QStg.plain [Extra] [Allowed] {Q : QCtx} (hQ : Q.Ok) {n : Q.par.ι → ℕ} (hn : PolyU Q.par n)
    {α : Q.par.ι → Type}
    {l : ∀ i, List (α i)} {D : ∀ i, α i → Circ (Fin (n i))} (hD : Poly Q.par fun i => (l i).flatMap (D i))
    (ok : ∀ i, ∀ p ∈ l i, (D i p).WF) {P : ∀ j, (Fin (n (Q.π j)) → Bool) → Prop} (occ : Q.Occ _ P)
    (keeps : ∀ j, ∀ p ∈ l (Q.π j), ∀ a b, gatesOp (D _ p) b a ≠ 0 → (P j a ↔ P j b)) :
    QStg Q True P P fun j => .iter (S := fun _ => Fin (n (Q.π j)) → Bool)
      (fun k => .seq (.step (gatesOp ((l (Q.π j))[k]?.toList.flatMap (D _)))) (.holdsBits id)) (l (Q.π j)).length := by
  have two := leafCount_bool_le
  obtain ⟨K, wired, wfK, packs⟩ := letI := Extra.none; exists_pack hn (PolyEnum.fin hn).leafCount .nil
    (.rows 0 (.const 0) (.const 0) (by simp)) (by simp) (e := .refl Bool) 2 two .self .self
  have gates := Wired.third hn (hD.circ_on (Poly.var.un_fin_val hn.bd.weaken))
    (hD.leafCount.of_le fun _ => Circ.length_wires_le _)
  have okD i {l' : List (α i)} (part : l' ⊆ l i) : Circ.WF (l'.flatMap (D i)) :=
    List.forall_mem_flatMap.2 fun p hp => ok i p (part hp)
  refine ⟨hQ, occ, occ, Staging.of_gates (wired.around gates) (fun i => List.forall_mem_append.2 ⟨(wfK i).adj.le nofun,
    List.forall_mem_append.2 ⟨(okD i (.refl _)).on (third_injective _), (wfK i).le nofun⟩⟩) fun i X Θ φ τ sep => ?_⟩
  let ψ x := (φ x).1
  have hi x : Q.π (ψ x) = i := (φ x).2
  have held : Seats.places (fun j a => (Q.held P j a).map lay) ψ τ =
      occurring (fun x => P (ψ x)) τ fun x a => lay (tapes [Q.all.inp (ψ x), enc a]) := by
    funext a
    simp [Seats.places, Contents.when, occurring]
  have pack x (a : Fin (n (Q.π (ψ x))) → Bool) : (K i).act (.ket (rawTapes (Q.all.inp (ψ x)).prefixCode [] (.ofFn a))) =
      .ket (lay (tapes [Q.all.inp (ψ x), enc a])) := by
    simpa [lay_eq_raw, hi, (wfK i).act_congr (ex' := .trivial) nofun] using packs _ (Q.all.inp (ψ x)) a
  have unpack x a := (congrArg _ (pack x a).symm).trans ((wfK i).act_adj_act _)
  have packed := held ▸ occ.apart.lay.inj sep
  let raw := plainly (fun x => P (ψ x)) τ fun x => (Q.all.inp (ψ x)).prefixCode
  have plain : Apart raw := apart_of_moves pack packed
  let first (i) (m : ℕ) : Circ Wire := Circ.on (((l i).take m).flatMap (D i)) fun k => ⟨2, k⟩
  have rounds (m : ℕ) : Compiles ((Gate.ops Wire False).hardware Θ True) (first i m) (fun x => .iter
      (S := fun _ => Fin (n (Q.π (ψ x))) → Bool) (fun k => .seq
        (.step (gatesOp ((l (Q.π (ψ x)))[k]?.toList.flatMap (D _)))) (.holdsBits id)) m) raw raw := by
    induction m with
    | zero => exact .relabel (fun _ => .refl _) plain fun _ _ => rfl
    | succ m ih =>
      have gate := applies_gates plain (E := Circ.on ((l i)[m]?.toList.flatMap (D i)) fun k => ⟨2, k⟩)
        (fun x => okD _ (l' := (l (Q.π (ψ x)))[m]?.toList) fun _ h => List.mem_of_getElem? (by simpa using h))
        (fun x => by rw [← hi x]) fun x a b ne => by
          cases h : (l (Q.π (ψ x)))[m]? with
          | none => rw [show b = a by simpa [h, gatesOp, one_apply] using ne]
          | some p => exact keeps _ p (List.mem_of_getElem? h) a b (by simpa [h] using ne)
      simpa [first, List.take_add_one, Circ.on, Staged.iter, Acts.hardware]
        using ih.seq ((Compiles.step gate).seq (compiles_holdsBits plain fun x => congrArg n (hi x)))
  have length x : (l (Q.π (ψ x))).length = (l i).length := by rw [hi]
  refine Compiles.places ?_ (congrFun held.symm) (congrFun held.symm)
  simp only [ψ] at length
  simp only [length]
  refine .before (applies_one unpack (fun x a => by rw [Circ.act_adj_adj, pack]) packed plain)
    (.after ?_ (applies_one pack unpack plain packed))
  simpa [first] using rounds (l i).length

/-- Gates of the machine that are part of the input. -/
theorem QOp.placed {Q : QCtx} (hQ : Q.Ok) {n : Q.all.ι → ℕ} (hn : PolyU Q.all n) {l : ∀ j, List (Placed (n j))}
    (hl : Poly Q.all l) : QOp Q fun j => (circuitOperator (l j)).submatrix .ofFnLE .ofFnLE :=
  have gates := hl.list_flatMap Poly.var.placed_hgates
  have job := Poly.hjob_toJob (J := fun j => QL.job (l j)) (.hjob_mk hn (.const _) (.hcirc_of gates))
    (((PBd.const 2).mul hn.bd).add gates.cost_of)
  share hQ job fun hQ job => (QOp.job hQ job fun _ => (wf_job _).toJob).congr fun _ => gatesOp_job _

section
variable [Extra] {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] {good : G → Prop} {Q : QCtx}
  {rev : Prop} (hQ : Q.Ok) {D : Q.par.ι → QuantumCircuit G} (hD : Poly Q.par D) (wf : ∀ i, (D i).WellFormed)
  {u : ∀ j, Fin (D (Q.π j)).inputQubits → Bool} (hu : Poly Q.all u)
include hQ hD wf hu

/-- The parts of `𝒞°` on the input `u j`: the input register is written, and the gates act. -/
theorem QStg.circuit_parts {al} (native : Gates.Native (al := al) good) (uses : ∀ i, ∀ p ∈ (D i).gates, good p.gate) :
    ∃ P, QStg (al := Extra.allowed) Q True ⊤ P (fun j => .map ((D (Q.π j)).place (u j))) ∧
      QStg (al := al) Q True P P fun j =>
      .iter (S := fun _ => Fin ((D (Q.π j)).inputQubits + (D (Q.π j)).outputQubits + (D (Q.π j)).otherQubits) → Bool)
      (fun l => .seq
        (.step ((circuitOperator (D (Q.π j)).gates[l]?.toList).submatrix .ofFnLE .ofFnLE)) (.holdsBits id))
        (D (Q.π j)).gates.length := by
  have hn := (hD.circuit_a.un_add hD.circuit_o).un_add hD.circuit_w
  obtain ⟨own, written, acts⟩ := native.gates hn hD.circuit_placed
  have all : Q.Occ _ fun j => (D (Q.π j)).Given (u j) :=
    .of_small ((QCtx.Reg.pi (.fin (hQ.poly hn)) .bool).mono fun _ _ _ => trivial)
  have write : QStg (al := Extra.allowed) Q True ⊤ (fun j => (D (Q.π j)).Given (u j)) fun j =>
      .map ((D (Q.π j)).place (u j)) :=
    .map hQ (.of_small (hQ.poly hD).reg_work) all (fun j => (D (Q.π j)).drop)
      ((hQ.poly hD).weaken.circuit_place hu.weaken .var) ((hQ.poly hD).weaken.circuit_drop .var)
      (fun _ _ _ => QuantumCircuit.drop_place ..) (fun _ p _ => QuantumCircuit.given_place _ p) fun _ j y given =>
        ⟨_, trivial, fun p => ⟨fun e => by rw [← e, QuantumCircuit.drop_place], fun e => e ▸ given.place_drop⟩⟩
  have run := QStg.plain hQ hn written (fun i p hp => (acts i p (uses i p hp)).1) all fun j p hp _ _ ne =>
    (wf _).given_iff (x := u j) (by simpa using hp) ((acts _ p (uses _ p hp)).2 ▸ ne)
  have gate i (l : ℕ) : gatesOp ((D i).gates[l]?.toList.flatMap (own i)) =
      (circuitOperator (D i).gates[l]?.toList).submatrix .ofFnLE .ofFnLE := by
    cases h : (D i).gates[l]? with
    | none => exact (submatrix_one_equiv (bitsEquiv _).symm).symm
    | some p => simpa using (acts i p (uses i p (List.mem_of_getElem? h))).2
  simp only [gate] at run
  exact ⟨_, write, run⟩

/-- `𝒞°` on the input `u j`, gate by gate; only the gates that occur are asked for. -/
theorem QStg.circuitOn (native : Gates.Native good) (uses : ∀ i, ∀ p ∈ (D i).gates, good p.gate) :
    QStg Q rev ⊤ ⊤ fun j => (D (Q.π j)).staged (u j) :=
  have ⟨_, write, run⟩ := circuit_parts hQ hD wf hu native uses
  (write.undoing run).oneWay

/-- `𝒞°` on the input `u j`, gate by gate. -/
theorem QStg.circuit [native : Gates.Native (G := G) ⊤] :
    QStg Q rev ⊤ ⊤ fun j => (D (Q.π j)).staged (u j) :=
  circuitOn hQ hD wf hu native fun _ _ _ => trivial

end

/-- A value `f i` is computed from the parameters once; the circuit writes it beside the input and erases it. -/
theorem QStg.known [Extra] [Phase] {Q : QCtx} {rev : Prop} {α : Q.par.ι → Type} [∀ i, Enc (α i)] {f : ∀ i, α i}
    {A B : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop}
    {E : ∀ j, Staged (A j) (B j)} (hQ : Q.Ok) (hf : Poly Q.par f)
    (h : QStg (Q.extPar α fun i a => a = f i) rev (fun p => P p.1) (fun p => P' p.1) fun p => E p.1) :
    QStg Q rev P P' E := by
  let R := Q.extPar α fun i a => a = f i
  have inp : PBd ⟨R.all.ι × BinaryTree, Prod.snd, fun p => R.all.sz p.1⟩ _ := h.ok.inp.pull Prod.fst
  have value : Moves R (κ := R.all.ι × BinaryTree) (·.1) (fun p => tapes [Q.all.inp p.1.1, p.2])
      fun p => tapes [Q.all.inp p.1.1, p.2, enc p.1.2.1, .nil] :=
    Runs.write (t := 2) (Poly.enc (Poly.var (Γ := Q.par) (α := α))) (fun _ => rfl) fun _ => by tapes_rfl
  have input : Moves R (κ := R.all.ι × BinaryTree) (·.1) (fun p => tapes [Q.all.inp p.1.1, p.2, enc p.1.2.1, .nil])
      fun p => tapes [Q.all.inp p.1.1, p.2, enc p.1.2.1, R.all.inp p.1] :=
    .write h.ok (s := 0) (s' := 2) (t := 3) nofun nofun (fun _ => rfl) ⟨.inp, inp⟩ inp fun _ => by tapes_rfl
  have written := h.built.wrap (x := fun p : R.all.ι => Q.all.inp p.1) (w := fun p => enc p.2.1)
    (key' := fun p => Q.all.inp p.1) (value.trans input) (fun _ _ _ => id) h.src.apart h.tgt.apart
  have computed := Ctx.Le.refl.cut (P := fun j a => a = f (Q.π j)) (hQ.poly hf) fun _ => rfl
  exact ⟨hQ, h.src.le computed, h.tgt.le computed,
    Staging.via (written.comp fun _ j => ⟨j, f (Q.π j), rfl⟩)
      (Ctx.Le.refl.cut (P := fun i a => a = f i) hf fun _ => rfl) fun _ => rfl⟩

end QL
