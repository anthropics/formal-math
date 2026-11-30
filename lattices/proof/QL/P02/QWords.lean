/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.QTurns
public import QL.P02.WordOp
public import QL.Quantum.Texts.Gates.Down
public import QL.Quantum.Built.Prepare.Word

/-! # Words for the controlled rotations and phase shifts, in any set of gates that has words for the gate T -/

public section

namespace QL

open Crypto Quantum Matrix Ket OneQubit Function
open scoped Kronecker

attribute [local instance] P02.Turns.machine

variable {a o n : ℕ}

/-! ## Templates that act on one wire -/

namespace HCirc

variable {β : HBox a o} {C D : HCirc (Fin n) (Fin 0)} {E : HEnv}

variable (β C) in
/-- The template applies `U y` to the wire `t`, where `y` is the content of the wires. -/
@[expose] def OnWire (t : Fin n) (U : (Fin n → Bool) → Matrix (ZMod 2) (ZMod 2) ℂ) : Prop :=
  (∀ y b, U (update y t b) = U y) ∧ ∀ ψ y h (b : ZMod 2),
    C.act β ψ (update y t ((finTwoEquiv : ZMod 2 ≃ Bool) b), h) = (U y *ᵥ fun c =>
      ψ (update y t ((finTwoEquiv : ZMod 2 ≃ Bool) c), h)) b

variable {t : Fin n} {U V : (Fin n → Bool) → Matrix (ZMod 2) (ZMod 2) ℂ}

theorem OnWire.append (h : C.OnWire β t U) (h' : D.OnWire β t V) : (C ++ D).OnWire β t fun y => V y * U y :=
  ⟨fun y b => by simp only [h.1, h'.1], fun ψ y v b => by
    rw [act_append, h'.2, ← mulVec_mulVec]
    exact congrArg (V y *ᵥ · <| b) (funext (h.2 ψ y v))⟩

theorem OnWire.adj [HMode] [Phase] (h : C.OnWire β t U) (wf : C.WF a o) (unitary : ∀ y, IsUnitary (U y)) :
    C.adj.OnWire β t fun y => (U y)ᴴ :=
  ⟨fun y b => by simp only [h.1], fun ψ y v b => by
    conv_rhs => rw [← wf.act_act_adj ψ, funext (h.2 _ y v), mulVec_mulVec, unitary, one_mulVec]⟩

theorem OnWire.op_apply (h : C.OnWire (.empty E) t U) (y x : Fin n → Bool) : C.op E y x =
    if ∀ i, i ≠ t → y i =
      x i then U y ((finTwoEquiv : ZMod 2 ≃ Bool).symm (y t)) ((finTwoEquiv : ZMod 2 ≃ Bool).symm (x t)) else 0 := by
  have entry := h.2 (fun p => ket x p.1) y Fin.elim0 ((finTwoEquiv : ZMod 2 ≃ Bool).symm (y t))
  rw [Equiv.apply_symm_apply, update_eq_self] at entry
  refine ((congrFun (mulVec_single_one ..) y).symm.trans (congrFun (op_mulVec _) y)).trans (entry.trans ?_)
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_eq_single (α := ZMod 2) (finTwoEquiv.symm (x t)) fun c ne => ?_]
  · simp [Pi.single_apply, update_eq_iff]
  · exact mul_eq_zero_of_right _ (Pi.single_eq_of_ne
      (fun same => ne (finTwoEquiv.eq_symm_apply.2 (update_eq_iff.1 same).1)) _)

theorem onWire_ccx {cs : List (Fin n)} (apart : t ∉ cs) :
    (of [.ccx cs t]).OnWire β t fun y => notIf (cs.all y = true) := by
  refine ⟨fun y b => by simp only [notIf, Gate.all_update apart], fun ψ y v b => ?_⟩
  beta_reduce
  rw [notIf, funMatrix_mulVec (g := (· + if cs.all y = true then 1 else 0)) (fun _ => by split <;> decide +revert)
    (fun _ => by split <;> decide +revert)]
  change ψ (update (update y t _) t (update y t _ t ^^ cs.all (update y t _)), v) = _
  rw [update_idem, update_self, Gate.all_update apart]
  congr 3
  cases cs.all y <;> decide +revert

theorem onWire_word (w : List Letter) :
    (small (Circ.on (w.flatMap Letter.circ) fun _ => t)).OnWire β t fun _ => wordOp w := by
  refine ⟨fun _ _ => rfl, fun ψ y v b => ?_⟩
  rw [act_small ((wf_flatMap_circ w).on (injective_of_subsingleton _)).act_own, Circ.act_on
    (injective_of_subsingleton _),
    ← (wf_flatMap_circ w).gatesOp_mulVec,
    ← gatesOp_flatMap_circ, submatrix_mulVec_equiv]
  refine congrArg₂ (gatesOp _ *ᵥ ·) (funext fun u => congrArg (ψ ⟨·, v⟩) (funext fun i => ?_)) (funext fun _ => ?_)
  · by_cases same : i = t
    · subst same
      exact ((injective_of_subsingleton fun _ : Fin 1 => i).extend_apply u _ 0).trans
        ((update_self i _ y).trans (finTwoEquiv.apply_symm_apply _)).symm
    · rw [extend_apply' _ _ _ (by simpa using Ne.symm same), update_of_ne same, update_of_ne same]
  · exact update_self ..

end HCirc

namespace P02

open HCirc ByBits

/-! ## Over the gates of the machine -/

/-- `U X U⁻¹ X` on the wire `t`, where `U` is the word `w` and `X` is the NOT gate that the wires `cs` control. -/
@[expose] def twistWord (w : List Letter) (cs : List (Fin n)) (t : Fin n) : HCirc (Fin n) (Fin 0) :=
  let U := small (Circ.on (w.flatMap Letter.circ) fun _ => t)
  of [.ccx cs t] ++ (U.adj ++ (of [.ccx cs t] ++ U))

section
variable {w : List Letter} {cs : List (Fin n)} {t : Fin n}

private theorem wf_word [HMode] : (small (Circ.on (w.flatMap Letter.circ) fun _ => t) : HCirc _ (Fin 0)).WF a o :=
  .small ((wf_flatMap_circ w).on (injective_of_subsingleton _))

theorem wf_twistWord [HMode] (h : cs.length ≤ 2 ∧ cs.Nodup ∧ t ∉ cs) : (twistWord w cs t).WF a o :=
  have not : (of [.ccx cs t] : HCirc _ (Fin 0)).WF a o := all_of.2 (List.forall_mem_singleton.2 h)
  all_append.2 ⟨not, all_append.2 ⟨wf_word.adj, all_append.2 ⟨not, wf_word⟩⟩⟩

private theorem _root_.QL.HCirc.Spares.adj {A : List (Fin n)} {C : HCirc (Fin n) (Fin 0)} (h : C.Spares A) :
    C.adj.Spares A := All.adj h fun g hg g' mem i same => by
  rcases g with (_ | _ | _) | _ <;> simp_all [HGate.inv, Gate.inv]

private theorem spares_twistWord {A : List (Fin n)} (h : t ∉ A) : (twistWord w cs t).Spares A :=
  have not : Spares A (of [.ccx cs t] : HCirc _ (Fin 0)) := all_of.2 (List.forall_mem_singleton.2 nofun)
  have word : Spares A (small (Circ.on (w.flatMap Letter.circ) fun _ => t) : HCirc _ (Fin 0)) :=
    all_of.2 (List.forall_mem_map.2 (List.forall_mem_map.2 fun g _ i same => by cases g <;> cases same; exact h))
  all_append.2 ⟨not, all_append.2 ⟨word.adj, all_append.2 ⟨not, word⟩⟩⟩

private theorem poly_twistWord {Γ : Ctx} {n : Γ.ι → ℕ} {w : Γ.ι → List Letter} {cs : ∀ i, List (Fin (n i))}
    {t : ∀ i, Fin (n i)} (hw : Poly Γ w) (hc : Poly Γ cs) (ht : Poly Γ t) :
    Poly Γ (fun i => twistWord (w i) (cs i) (t i)) ∧ PBd Γ fun i => (twistWord (w i) (cs i) (t i)).cost := by
  have gates : Poly Γ fun i => (w i).flatMap Letter.circ := by poly [Letter.circ]
  have placed : Poly Γ fun i => Circ.on ((w i).flatMap Letter.circ) fun _ => t i := gates.circ_on ht.weaken
  have word := placed.hcirc_small (ρ := fun _ => Fin 0)
  have cost := placed.cost_small (ρ := fun _ => Fin 0)
  have not : Poly Γ fun i => [(HGate.ccx (cs i) (t i) : HGate _ (Fin 0))] := by poly
  refine ⟨word.once fun word =>
      not.hcirc_of.weaken.list_append (word.hcirc_adj.list_append (not.hcirc_of.weaken.list_append word)),
    (not.cost_of.add (((PBd.const 7).mul cost).add (not.cost_of.add cost))).of_le fun i => ?_⟩
  simp only [twistWord, cost_append]
  grw [cost_adj_le]

theorem onWire_twistWord [HMode] (β : HBox a o) (apart : t ∉ cs) :
    (twistWord w cs t).OnWire β t fun y => twist (cs.all y = true) (wordOp w) :=
  (onWire_ccx apart).append (((onWire_word w).adj wf_word fun _ => isUnitary_wordOp w).append
    ((onWire_ccx apart).append (onWire_word w)))

end

/-- The circuits of `Turns.machine` on the first three wires: for a rotation, or (`shift`) for a phase shift. -/
@[expose] noncomputable def machineWord (s : ℕ) (shift : Bool) (e d : ℕ) : HCirc (Fin (s + 3)) (Fin 0) :=
  bif shift then (twistWord (zeroShiftWord (e + 1) (1 / 2 ^ d)) [0, 1] 2).adj
  else twistWord (halfRotationWord (e + 1) (1 / 2 ^ d)) [0] 1

private theorem three_wires {s : ℕ} : let cs : List (Fin (s + 3)) := [0, 1]
    cs.length ≤ 2 ∧ cs.Nodup ∧ 2 ∉ cs := by simp [Fin.ext_iff, show 2 % (s + 3) = 2 from rfl]

theorem wf_machineWord [HMode] (s shift e d) : (machineWord s shift e d).WF a o := by
  cases shift
  · exact wf_twistWord (by simp)
  · exact (wf_twistWord three_wires).adj

private theorem poly_machineWord {Γ : Ctx} {s : ℕ} {k : Γ.ι → Bool} {e d : Γ.ι → ℕ} (hk : Poly Γ k)
    (he : PolyU Γ e) (hd : PolyU Γ d) : Poly Γ (fun i => machineWord s (k i) (e i) (d i)) ∧
      PBd Γ fun i => (machineWord s (k i) (e i) (d i)).cost := by
  have angle : Poly Γ fun i => (1 / 2 ^ d i : ℚ) := (Poly.const 1).rat_div ((Poly.const 2).rat_pow hd)
  have wire (m : ℕ) (lt : m < s + 3) : Poly Γ fun _ => (⟨m, lt⟩ : Fin (s + 3)) := (Poly.const m).fin_mk
  obtain ⟨shift, cost⟩ := poly_twistWord (cs := fun _ => [0, 1]) (t := fun _ => 2)
    (poly_zeroShiftWord he.un_succ angle) ((wire 0 (by omega)).cons ((wire 1 (by omega)).cons .nil)) (wire 2 (by omega))
  obtain ⟨rot, cost'⟩ := poly_twistWord (cs := fun _ => [0]) (t := fun _ => 1) (poly_halfRotationWord he.un_succ angle)
    ((wire 0 (by omega)).cons .nil) (wire 1 (by omega))
  refine ⟨hk.cond_bool shift.hcirc_adj.weakenSub rot.weakenSub, (((PBd.const 7).mul cost).add cost').of_le fun i => ?_⟩
  cases k i
  exacts [Nat.le_add_left .., cost_adj_le.trans (Nat.le_add_right ..)]

/-- The two qubits and the further ones as wires. -/
@[expose] def turnWires (s : ℕ) : Two × Bits s ≃ (Fin (s + 2) → Bool) where
  toFun x := Fin.cons ((finTwoEquiv : ZMod 2 ≃ Bool) x.1.1)
    (Fin.cons ((finTwoEquiv : ZMod 2 ≃ Bool) x.1.2) fun k => finTwoEquiv (x.2 k))
  invFun y := (((finTwoEquiv : ZMod 2 ≃ Bool).symm (y 0), (finTwoEquiv : ZMod 2 ≃ Bool).symm (y (.succ 0))), fun k =>
    (finTwoEquiv : ZMod 2 ≃ Bool).symm (y k.succ.succ))
  left_inv x := by ext <;> exact finTwoEquiv.symm_apply_apply _
  right_inv y := by
    ext i
    induction i using Fin.cases with
    | zero => simp
    | succ i => induction i using Fin.cases <;> simp

/-- All further qubits but the first are idle. -/
private noncomputable def idling {s : ℕ} (X : Apx Two Two (Bits 1)) : Apx Two Two (Bits (s + 1)) :=
  let e (x : Two × Bits (s + 1)) := ((x.1, fun _ : Fin 1 => x.2 0), Fin.tail x.2)
  ⟨(X.op ⊗ₖ 1).submatrix e e, X.ideal⟩

private theorem near_idling {s : ℕ} {X : Apx Two Two (Bits 1)} {ε : ℝ} (h : X.Good ε) :
    Ket.Near (idling (s := s) X).op X.ideal ε := fun φ => by
  let e : Two × Bits (s + 1) ≃ (Two × Bits 1) × Bits s :=
    ⟨fun x => ((x.1, fun _ => x.2 0), Fin.tail x.2), fun p => (p.1.1, Fin.cons (p.1.2 0) p.2), fun x => by simp,
      fun p => by simp [funext_iff, Prod.ext_iff (α := Two × Bits 1), Prod.ext_iff (α := Two)]⟩
  have pad (ψ : Two → ℂ) :
      tensorOfTwo ψ (ket (0 : Bits (s + 1))) = tensorOfTwo (tensorOfTwo ψ (ket 0)) (ket 0) ∘ e := by
    ext ⟨x, u⟩
    simp [tensorOfTwo_apply, e, Pi.single_apply, funext_iff, Fin.forall_fin_succ, ← ite_and, and_comm, Fin.tail]
  rw [pad, pad]
  change knorm ((X.op ⊗ₖ 1).submatrix e e *ᵥ _ - _) ≤ _
  rw [submatrix_mulVec_equiv, comp_assoc, e.self_comp_symm, comp_id, kronecker_mulVec_tensorOfTwo, one_mulVec]
  refine (knorm_comp_equiv e (_ - _)).trans_le ?_
  rw [knorm_tensorOfTwo_sub]
  simpa [knorm] using h.near φ

private theorem op_machineWord (s e d : ℕ) (E : HEnv) :
    ((machineWord s false e d).op E).submatrix (turnWires (s + 1)) (turnWires (s + 1)) =
      (idling (Apx.rotation (e + 1) (1 / 2 ^ d) fun c : ZMod 2 => c = 1)).op ∧
    ((machineWord s true e d).op E).submatrix (turnWires (s + 1)) (turnWires (s + 1)) =
      (idling (Apx.turn (e + 1) (1 / 2 ^ d) fun x : Two => x = (1, 1)).adj).op := by
  let _ := HMode.plain
  have bit (c : ZMod 2) : (finTwoEquiv : ZMod 2 ≃ Bool) c = true ↔ c = 1 := finTwoEquiv.eq_symm_apply.symm
  have same (c c' : ZMod 2) : finTwoEquiv c = finTwoEquiv c' ↔ c = c' := finTwoEquiv.apply_eq_iff_eq
  have back (c : ZMod 2) : finTwoEquiv.symm (finTwoEquiv c) = c := finTwoEquiv.symm_apply_apply c
  have third (x : Two × Bits (s + 1)) : turnWires _ x (2 : Fin (s + 3)) = (finTwoEquiv : ZMod 2 ≃ Bool) (x.2 0) := rfl
  have small : 2 % (s + 1 + 2) = 2 := rfl
  constructor
  · ext ⟨⟨c, t⟩, u⟩ ⟨⟨c', t'⟩, u'⟩
    refine ((onWire_twistWord _ (by simp)).op_apply ..).trans ?_
    simp [turnWires, Fin.forall_fin_succ, idling, Apx.rotation, Apx.aim, Apx.exact, Ket.ctl, one_apply, funext_iff,
      Fin.tail, halfRotation, ← ite_and, and_comm, and_assoc, bit, same, back, Fin.ext_iff (n := s + 1 + 2)]
  · ext ⟨⟨c, t⟩, u⟩ ⟨⟨c', t'⟩, u'⟩
    refine (((onWire_twistWord _ three_wires.2.2).adj (wf_twistWord three_wires) fun _ =>
      isUnitary_twist _ (isUnitary_wordOp _)).op_apply ..).trans ?_
    have both : [0, 1].all (turnWires (s + 1) ((c, t), u)) = true ↔ (c, t) = (1, 1) := by simp [turnWires, bit]
    simp only [twist_congr both, third]
    by_cases two : c = c' ∧ t = t'
    · obtain ⟨rfl, rfl⟩ := two
      simp [turnWires, Fin.forall_fin_succ, idling, Apx.turn, Apx.adj, Ket.ctl, one_apply, funext_iff, Fin.tail,
        zeroShift, Fin.ext_iff (n := s + 1 + 2), small, same, back]
    · simp [turnWires, Fin.forall_fin_succ, idling, Apx.turn, Apx.adj, Ket.ctl, Fin.ext_iff (n := s + 1 + 2), small,
        ← and_assoc, same, two, eq_comm (a := c'), eq_comm (a := t')]

/-! ## Over other gates -/

/-- Among the foreign gates `E` the words `W` apply the operators; they are computed in polynomial time. -/
structure Turns.Worded [mode : HMode] [ph : Phase] [Turns] (E : HEnv)
    (W : Bool → ℕ → ℕ → HCirc (Fin (Turns.spare + 2)) (Fin 0)) : Prop where
  spare : PolyU.Constant Turns.spare
  poly {Γ : Ctx} {k : Γ.ι → Bool} {e d : Γ.ι → ℕ} : Poly Γ k → PolyU Γ e → PolyU Γ d →
    Poly Γ (fun i => W (k i) (e i) (d i)) ∧ PBd Γ fun i => (W (k i) (e i) (d i)).cost
  wf k e d a o : (W k e d).WF a o
  rot e d : Turns.rot e d = ((W false e d).op E).submatrix (turnWires _) (turnWires _)
  shift e d : Turns.shift e d = ((W true e d).op E).submatrix (turnWires _) (turnWires _)

theorem Turns.Worded.mono {mode mode' : HMode} [Phase] [Turns] {E W} (h : Worded (mode := mode) E W)
    (le : mode.Le mode') : Worded (mode := mode') E W := by
  obtain ⟨spare, poly, wf, rot, shift⟩ := h
  exact ⟨spare, poly, fun k e d a o => (wf k e d a o).mono le, rot, shift⟩

/-- The circuits over the gates of the machine. -/
theorem Turns.worded_machine [HMode] (E : HEnv) : @Worded _ .all .machine E (machineWord 0) := by
  have alone (X : Apx Two Two (Bits 1)) : (idling (s := 0) X).op = X.op := by
    ext ⟨x, u⟩ ⟨y, v⟩
    have first (u : Bits 1) : (fun _ : Fin 1 => u 0) = u := funext fun k => congrArg u (Subsingleton.elim ..)
    simp [idling, first, Subsingleton.elim (Fin.tail u) (Fin.tail v)]
  exact ⟨.un_const 1, poly_machineWord, fun k e d _ _ => wf_machineWord 0 k e d, fun e d =>
    ((op_machineWord 0 e d E).1.trans (alone _)).symm, fun e d => ((op_machineWord 0 e d E).2.trans (alone _)).symm⟩

private theorem approximates_of_close [HMode] [Phase] {s : ℕ} {C D : HCirc (Fin (s + 3)) (Fin 0)} {E : HEnv}
    {X : Apx Two Two (Bits 1)} {ε ε' : ℝ} (wf : D.WF 0 0) (close : Close (.empty E) ε D C) (good : X.Good ε')
    (same : (C.op E).submatrix (turnWires (s + 1)) (turnWires (s + 1)) = (idling X).op) : ∃ z : ℂ, ‖z‖ = 1 ∧
      Approximates ((D.op E).submatrix (turnWires (s + 1)) (turnWires (s + 1))) (z • X.ideal) (ε + ε') := by
  obtain ⟨z, hz, near⟩ := close
  let e : Two × Bits (s + 1) ≃ (Fin (s + 3) → Bool) × (Fin 0 → (HBox.empty E).W) :=
    (turnWires (s + 1)).trans (Equiv.prodUnique ..).symm
  have acts (C : HCirc (Fin (s + 3)) (Fin 0)) (ψ : Two × Bits (s + 1) → ℂ) :
      (C.op E).submatrix (turnWires (s + 1)) (turnWires (s + 1)) *ᵥ ψ = C.act (.empty E) (ψ ∘ e.symm) ∘ e :=
    (submatrix_mulVec_equiv ..).trans (funext fun x => (congrFun (op_mulVec _) _).trans
      (congrArg (C.act _ _ ⟨_, ·⟩) (Subsingleton.elim ..)))
  refine ⟨z, hz, approximates_iff.2 ⟨(wf.isUnitary_op E).submatrix _, fun φ => ?_⟩⟩
  have words := knorm_le_of_norm_le near (tensorOfTwo φ (ket 0) ∘ e.symm)
  rw [sub_mulVec, smul_mulVec, mat_mulVec, mat_mulVec, ← knorm_comp_equiv e, knorm_comp_equiv e.symm] at words
  have machine := (near_idling (s := s) good).smul hz φ
  rw [← same, smul_mulVec] at machine
  refine (knorm_sub_le ..).trans ((add_le_add ?_ machine).trans_eq (add_mul ..).symm)
  rw [acts, acts]
  exact words.trans_eq (by simp [knorm])

/-- The T gates of the circuits over the gates of the machine are written as words. -/
theorem Turns.exists_worded [mode : HMode] [ph : Phase] (E : HEnv) [words : TWords E] :
    ∃ (_ : Turns) (W : _), Turns.Worded E W := by
  obtain ⟨s, T, hs, hT, spec⟩ := words.exists_words
  let spare : List (Fin (s + 3)) := (List.finRange s).map (·.addNat 3)
  let digits k e d := e + 1 + (machineWord s k (e + 1) d).count.size
  let W k e d := (machineWord s k (e + 1) d).down (T (digits k e d)) spare
  have nodup : spare.Nodup := (List.nodup_finRange s).map fun _ _ same => by simpa using same
  have spares k e d : (machineWord s k e d).Spares spare := by
    have low {t : Fin (s + 3)} (lt : t.1 < 3) : t ∉ spare := by
      simp only [spare, List.mem_map, not_exists, Fin.ext_iff, Fin.val_addNat]
      omega
    cases k
    exacts [spares_twistWord (low (by simp)), (spares_twistWord (low (show 2 < 3 by decide))).adj]
  have wf k e d a o : (W k e d).WF a o :=
    (wf_machineWord (a := a) (o := o) s k _ d).down (spec _).wf nodup (spares k _ d)
  have close k e d : Close (.empty E) (2⁻¹ ^ (e + 1)) (W k e d) (machineWord s k (e + 1) d) :=
    (Close.down (β := .empty E) (spec _).close (wf_machineWord s k _ d) ((spec _).wf.mono fun _ => trivial) nodup
      (by simp [spare])
      (spares k _ d)).mono (mul_half_pow_add_size_le ((machineWord ..).count_eq ▸ List.countP_le_length) _)
  have sum (e : ℕ) : (2⁻¹ : ℝ) ^ (e + 1) + 2 * 2⁻¹ ^ (e + 1 + 1) = 2⁻¹ ^ e := by ring
  let U k e d := ((W k e d).op E).submatrix (turnWires (s + 1)) (turnWires (s + 1))
  have rot e d := approximates_of_close (wf false e d 0 0) (close false e d) (Apx.good_rotation ..)
    (op_machineWord s (e + 1) d E).1
  have shift e d := approximates_of_close (wf true e d 0 0) (close true e d) (Apx.good_turn ..).adj
    (op_machineWord s (e + 1) d E).2
  simp only [sum, ideal_rotation, ideal_turn, one_smul] at rot shift
  let τ : Turns := ⟨s + 1, U false, U true, rot, shift⟩
  refine ⟨τ, W, hs.un_succ, fun hk he hd => ?_, wf, fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨machine, cost⟩ := poly_machineWord (s := s) hk he.un_succ hd
  have word := hT (he.un_succ.un_add machine.hcirc_count.un_size)
  have wires {Γ : Ctx} : Poly Γ fun _ => spare := .list_map (f := fun _ (k : Fin s) => k.addNat 3)
    (PolyEnum.fin hs) (Poly.var.fin_val.nat_add (.const 3)).fin_mk
  exact ⟨.hcirc_down hs.toPoly word wires machine,
    ((word.circ_cost.add (.const 1)).mul cost).of_le fun _ => cost_down_le⟩

end P02

end QL
