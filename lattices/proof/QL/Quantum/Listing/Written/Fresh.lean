/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Applied
public import QL.Quantum.Uniform.Staged.QStg
import QL.Quantum.Listing.Written.Gates
public import QL.Quantum.Stages.Plug.Plug
import QL.Quantum.Uniform.Calls.QTrial
import Batteries.Data.BitVec.Lemmas
public import QL.Quantum.Listing.Trusted.Given
import QL.Quantum.Stages.Rules.Mat
public import QL.Quantum.Uniform.Flat

/-! # Staged circuits are written out, over any set of gates in which templates can be spelled -/

public section

namespace QL

open Crypto Quantum Matrix Ket

/-- One gate adds a computed string to all wires. -/
private theorem exists_adding [Extra] [Phase] {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) {mask : ∀ i, Fin (n i) → Bool}
    (hm : Poly Γ fun i => List.ofFn (mask i)) : ∃ add : ∀ i, Gate (Fin (n i)), Poly Γ add ∧ ∀ i, (add i).WF ∧
      ∀ u, (Gate.ops _).run [add i] (Amp.ket u) = Amp.ket fun j => u j ^^ mask i j := by
  let add i : Gate (Fin (n i)) := .xor (.quote (enc (List.ofFn (mask i)))) 1 [] (List.finRange _)
  have wf i : (add i).WF := ⟨List.nodup_finRange _, List.disjoint_nil_left _⟩
  refine ⟨add, by poly [BinaryTree.quote], fun i => ⟨wf i, fun u => ?_⟩⟩
  rw [Gate.run_ops, Circ.act_cons, Circ.act_nil, Gate.act_xor_ket (wf i)]
  exact congrArg _ (congrFun (flip_quote _) u)

/-- A staged circuit as one list of gates, from the string of the first register to that of the second. The flat
circuit holds the registers XOR a string `mask`: so `mask` is added before and after it. -/
theorem QStg.exists_flat [Extra] [Phase] {Γ : Ctx} {A B : Γ.ι → Type} [∀ i, Enc (A i)] [∀ i, Enc (B i)]
    {E : ∀ i, Staged (A i) (B i)} (h : QStg (.of Γ) False ⊤ ⊤ E) (inp : Poly Γ Γ.inp) :
    ∃ n, PolyU Γ n ∧ ∃ L : ∀ i, Circ (Fin (n i)), Poly Γ L ∧ ∀ i, (L i).WF ∧
      (∀ a : A i, 2 * (enc a).size ≤ n i + 1) ∧ (∀ b : B i, 2 * (enc b).size ≤ n i + 1) ∧
      Compiles ((Gate.ops _).hardware Unit False) (L i) (fun _ : Unit => E i)
        (fun a => some ((), fun j => (enc a.2).prefixCode.getD j false))
        fun b => some ((), fun j => (enc b.2).prefixCode.getD j false) := by
  classical
  obtain ⟨n, D, mask, hn, hD, wf, ⟨S, hS, hm⟩, fit₀, fit, run⟩ :=
    QCoded.flat (Q := .of Γ) (c₀ := fun _ a => enc a) (c := fun _ b => enc b) (P := ⊤) h
  have hD : Poly Γ D := (hD.circ_on (e := fun _ u => u.n) (PolyU.toPoly .var)).of_enc fun i => by
    rw [Circ.on_on, enc_eq_list, enc_eq_list]
    exact congrArg _ (Circ.map_enc_on (e := Fin.val) (fun _ => rfl) (D i))
  obtain ⟨add, hadd, adds⟩ := exists_adding (Γ := Γ) hn (mask := fun i => mask i (Γ.inp i))
    ((hS.poly.map_lay inp).congr fun i => (hm ..).symm)
  refine ⟨n, hn, fun i => [add i] ++ (D i ++ [add i]),
    have adding := hadd.cons .nil
    adding.list_append (hD.list_append adding),
    fun i => ⟨by simp [(adds i).1, wf], fit₀ i, fun b => fit i b trivial, ?_⟩⟩
  have apart {T : Type} {c : T → BinaryTree} (inj : c.Injective) (fit : ∀ t, 2 * (c t).size ≤ n i + 1) :
      Apart fun t : Σ _ : Unit, T => some ((), fun j : Fin (n i) => (c t.2).prefixCode.getD j false) := by
    rintro ⟨_, t⟩ ⟨_, t'⟩ _ ht ht'
    have same := congrArg (fun y => BinaryTree.parse (.ofFn y.2)) (Option.some.inj (ht.trans ht'.symm))
    rw [inj ((parse_ofFn (fit t)).symm.trans (same.trans (parse_ofFn (fit t'))))]
  have masking : Function.Injective fun y : Unit × (Fin (n i) → Bool) => (y.1, fun j => mask i (Γ.inp i) j ^^ y.2 j) :=
    fun _ _ e => Prod.ext rfl (funext fun j => by simpa using congrFun (congrArg Prod.snd e) j)
  have maskOn : (Gate.ops _).Applies [add i] (fun _ : Unit => (1 : Matrix (A i) (A i) ℂ))
      (fun a => some ((), fun j => (enc a.2).prefixCode.getD j false))
      fun a => some (a.1, fun j => mask i (Γ.inp i) j ^^ (enc a.2).prefixCode.getD j false) := by
    refine .move ((apart (fun a a' => h.src.inj i a a' trivial trivial) (fit₀ i)).map masking) ?_
    rintro _ _ _ ⟨⟩
    exact ⟨_, rfl, ((adds i).2 _).trans (by simp [Bool.xor_comm (mask _ _ _)])⟩
  have maskOff : (Gate.ops _).Applies [add i] (fun _ : Unit => (1 : Matrix (B i) (B i) ℂ))
      (fun b => if (⊤ : ∀ i, B i → Prop) i b.2 then
        some (b.1, fun j => mask i (Γ.inp i) j ^^ (enc b.2).prefixCode.getD j false) else none)
      fun b => some ((), fun j => (enc b.2).prefixCode.getD j false) := by
    refine .move (apart (fun b b' => h.tgt.inj i b b' trivial trivial) fun b => fit i b trivial) fun _ t y hy => ?_
    obtain ⟨-, rfl⟩ := Option.ite_none_right_eq_some.1 hy |>.imp_right Option.some.inj
    exact ⟨_, rfl, ((adds i).2 _).trans (by simp [Bool.xor_comm (mask _ _ _)])⟩
  have masked := run i Unit Unit (fun _ => i) id (fun _ => rfl) fun _ _ => id
  exact .before ⟨maskOn, nofun⟩ (.after masked ⟨maskOff, nofun⟩)

variable {ι : Type} {w : ℕ} (G : Type) [Gates G] [Spelling G]

/-- A circuit over `G` without input register; the ancillas are its further qubits. -/
private def Circ.written {n : ℕ} (T : Circ (Fin n)) : Common.QuantumCircuit G :=
  ⟨0, n, T.anc, (T.placed (fun j => (j.natAdd 0).castAdd _) ((List.finRange T.anc).map (.natAdd _)) G).map .inl⟩

variable {G}

private theorem poly_written [Enc G] [Spelling.Polys G] {Γ : Ctx} {n : Γ.ι → ℕ} {T : ∀ i, Circ (Fin (n i))}
    (hn : PolyU Γ n) (circuit : Poly Γ T) : Poly Γ fun i => (T i).written G := by
  have spare := circuit.circ_anc
  have ancillas : Poly _ fun i => (List.finRange (T i).anc).map (Fin.natAdd (0 + n i)) :=
    (Poly.list_finRange spare).list_map
      (((Poly.const 0).nat_add (PolyU.toPoly hn)).weaken.nat_add Poly.var.fin_val).fin_mk
  exact (Poly.const []).mk ((Poly.unary hn).mk ((Poly.unary spare).mk
    ((circuit.circ_placed (e := fun i j => (j.natAdd 0).castAdd (T i).anc)
      ((Poly.const 0).nat_add Poly.var.fin_val).fin_mk ancillas).list_map Poly.var.inl)))

private theorem Circ.wordAt_written {n : ℕ} (T : Circ (Fin n)) (l : List Bool) :
    wordAt (fun j : Fin n => (j.natAdd 0).castAdd T.anc) (l.getD · false) = (T.written G).join [] l 0 := by
  let e (j : Fin n) := (j.natAdd 0).castAdd T.anc
  have inj : e.Injective := (Fin.castAdd_injective ..).comp (Fin.natAdd_injective ..)
  refine BitVec.eq_of_getElem_eq fun j hj => (getElem_wordAt _ _ ⟨j, hj⟩).trans ?_
  by_cases low : j < n
  · have place : ⟨j, hj⟩ = e ⟨j, low⟩ := Fin.ext (Nat.zero_add j).symm
    rw [place, inj.extend_apply]
    simp [written, Common.QuantumCircuit.join, BitVec.getElem_ofFnLE, low]
  · rw [Function.extend_apply' _ _ _ fun ⟨k, same⟩ => low ((congrArg Fin.val same).ge.trans_lt (by simp))]
    simp [written, Common.QuantumCircuit.join, BitVec.getElem_ofFnLE, low]

private theorem fresh_written {n s : ℕ} (j : Fin n) :
    (j.natAdd 0).castAdd s ∉ (List.finRange s).map (Fin.natAdd (0 + n)) := by
  simp only [List.mem_map, not_exists, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
  omega

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G]

/-- Circuits are computed as circuits over `G` that apply their operators to the output register. -/
theorem Circ.exists_circuit [Enc G] [Spelling.Polys G] (E : HEnv) [Spelling.Sound G E] :
    ∃ C : ∀ {n}, Circ (Fin n) → Common.QuantumCircuit G,
      (∀ {Γ : Ctx} {n : Γ.ι → ℕ} {T : ∀ i, Circ (Fin (n i))}, PolyU Γ n → Poly Γ T → Poly Γ fun i => C (T i)) ∧
      ∀ n (T : Circ (Fin n)) {al}, T.WF (al := al) → (C T).Unitary ∧ (C T).outputQubits = n ∧ ∀ u v : Fin n → Bool,
        circuitOperator (C T).gates ((C T).join [] (.ofFn u) 0) ((C T).join [] (.ofFn v) 0) =
          @gatesOp E _ _ _ T u v := by
  refine ⟨(·.written G), poly_written, fun n T _ wf => ⟨List.forall_mem_map.2 fun _ _ => rfl, rfl, fun u v => ?_⟩⟩
  have inj : Function.Injective fun j : Fin n => (j.natAdd 0).castAdd T.anc :=
    (Fin.castAdd_injective ..).comp (Fin.natAdd_injective ..)
  have laid (u : Fin n → Bool) : (T.written G).join [] (.ofFn u) 0 = wordAt _ u :=
    (T.wordAt_written _).symm.trans (congrArg _ (funext fun _ => by simp))
  have listed : (T.written G).gates = _ := List.filterMap_map.trans List.filterMap_some
  have run := congrFun (circuitOp_placed (G := G) (E := E) wf inj
    ((List.nodup_finRange _).map (Fin.natAdd_injective ..)) fresh_written (by simp) (Pi.single v 1) Hosts.phase)
    ((T.written G).join [] (.ofFn u) 0)
  beta_reduce
  rw [laid, ← wf.gatesOp_mulVec (ex := E)] at run
  replace run := run.trans (funMatrix_mulVec_apply (wordAt_injective inj) _ u)
  rw [laid, laid, listed]
  simpa [mulVec, dotProduct, funMatrix_apply, Pi.single_apply] using! run

/-- A uniform circuit on fresh qubits is computed as a circuit over `G` without input register. -/
theorem QStg.exists_circuit [Enc G] [Spelling.Polys G] [Extra] (hosted : @Extra.Hosted _ (.only E) _) {Γ : Ctx}
    {B : Γ.ι → Type} [∀ i, Enc (B i)] {U : ∀ i, Staged Unit (B i)} (h : QStg (.of Γ) False ⊤ ⊤ U) (inp : Poly Γ Γ.inp) :
    ∃ C : Γ.ι → Common.QuantumCircuit G, Poly Γ C ∧
      ∀ i, (C i).AppliesOn (fun _ : Unit => []) (fun _ => U i) (fun _ _ => []) fun _ => Enc.bitsOf := by
  let _ := Among.only E
  obtain ⟨n, hn, M, hM, flat⟩ := h.exists_flat inp
  let e i (j : Fin (n i)) : Fin (0 + n i + (M i).anc) := (j.natAdd 0).castAdd _
  let A i : List (Fin (0 + n i + (M i).anc)) := (List.finRange (M i).anc).map (.natAdd _)
  refine ⟨_, poly_written (G := G) hn hM, fun i => ?_⟩
  obtain ⟨wf, -, fit, compiles⟩ := flat i
  have inj : (e i).Injective := (Fin.castAdd_injective ..).comp (Fin.natAdd_injective ..)
  have fresh j : e i j ∉ A i := fresh_written j
  have keeps : Lined.Keeps (e i) := .of fun d a b (step : b.1 = a.1 + d) =>
    (congrArg (0 + ·) step).trans (Nat.add_assoc ..).symm
  have placed := Circ.placed_eq (G := G) (A := A i) ▸ compiles.spelt inj keeps (fun g hg ψ => by
    rw [Circ.circuitOp_placed (List.forall_mem_singleton.2 (wf g hg)) inj
      ((List.nodup_finRange _).map (Fin.natAdd_injective ..)) fresh ((Circ.anc_le_of_mem hg).trans_eq (by simp)) ψ
      Hosts.phase]
    exact congrArg _ (LinearMap.congr_fun ((wf g hg).act_congr (ex := E) fun f _ => hosted.same rfl f) ψ))
    fun g hg p hp j hit => by
      obtain ⟨_, ⟨⟩ | ⟨_, ⟨⟩⟩, k, hk, same⟩ := (Circ.target_placed hp hit).resolve_right (fresh j)
      exact inj same ▸ hk
  let C := (M i).written G
  have short (b : B i) : (Enc.bitsOf b).length ≤ n i := by
    have bits : (enc b).prefixCode.length + 1 ≤ n i + 1 := (enc b).length_prefixCode.trans_le (fit b)
    exact Nat.le_of_succ_le_succ bits
  have laid (l : List Bool) : wordAt (e i) (l.getD · false) = C.join [] l 0 := Circ.wordAt_written _ l
  have listed : C.gates = (M i).placed (e i) (A i) G := List.filterMap_map.trans List.filterMap_some
  have blank (j : Fin (n i)) : (enc ()).prefixCode.getD j false = [].getD j false := by obtain ⟨_ | _, _⟩ := j <;> rfl
  have carried := placed.places (fun _ => congrArg some ((congrArg _ (funext blank)).trans (laid [])))
    fun b => congrArg some (laid _)
  refine ⟨.of_gates fun _ _ _ _ => Nat.zero_le _,
    List.forall_mem_map.2 fun _ _ => rfl, fun _ => le_rfl, fun _ _ => Nat.zero_le _, _, listed ▸ carried, ?_⟩
  rintro _ b _ ⟨⟩
  exact ⟨short b, rfl⟩

end QL
