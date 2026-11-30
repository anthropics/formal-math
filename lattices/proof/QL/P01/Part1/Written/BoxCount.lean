/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Part1.Written.Adjoined
import QL.P01.Part1.Written.Lifting
import QL.P01.Stab.GivenPair
import QL.Quantum.Texts.Calls.Trusted
public import QL.Quantum.Staged.Long.Scaled
import QL.Quantum.Listing.Written.Counted

/-! # The applications of `Prep` are counted among the gates

`V` is replaced by `c V` with `|c| = 1`. The program writes the same list; its operator is multiplied by `c` for each
gate `V`, and the operator of the printed circuit by `c` for each copy of `Prep`. -/

namespace QL

open Crypto Matrix Common

public theorem Common.QuantumCircuit.IsUniform.unique {𝒢 : GateSet} {α : Type} [Enc α]
    {U U' : Common.QuantumCircuit 𝒢.Gate} {P} {p : α} {T} (h : U.IsUniform P p T) (h' : U'.IsUniform P p T) : U =
      U' := by
  obtain ⟨a, o, w, steps⟩ := U
  obtain ⟨a', o', w', steps'⟩ := U'
  obtain ⟨registers, operations⟩ := List.cons.inj (InTurn.unique h h')
  cases Enc.Injective.inj (α := ℕ × ℕ × ℕ) registers
  exact congrArg _ (List.map_injective_iff.2 Enc.Injective.inj operations)

/-- From the basis state `z` the gates produce the state of `R`, its basis states lying somewhere. -/
public def Trial.Reached {G Y : Type} [Gates G] [Gates.Matrices G] {w : ℕ} (R : Trial Y) (l : List (Placed w G))
    (z : BitVec w) : Prop := ∃ (F : Finset R.T) (place : R.T → BitVec w), (∀ t, R.amp t ≠ 0 → t ∈ F) ∧
      circuitOperator l *ᵥ Pi.single z 1 = ∑ t ∈ F, R.amp t • Pi.single (place t) 1

theorem Compiles.reached {G X Y : Type} [Gates G] [Gates.Matrices G] {w : ℕ} {R : X → Trial Y} {l : List (Placed w G)}
    {start : (Σ _ : X, Unit) → BitVec w} {final}
    (h : Compiles (Placed.hardware w G) l (fun x => (R x).circuit) (fun a => some (start a)) final) (x : X) :
    (R x).Reached l (start ⟨x, ()⟩) :=
  have ⟨F, place, all, _, run⟩ := h.exists_sum (fun _ => (mulVecLin _).isLinear) (x := x) (a := ()) rfl
  ⟨F, place, all, (foldl_op_mulVec ..).symm.trans run⟩

public theorem Common.QuantumCircuit.CarriesOut.reached {G X Y : Type} [Gates G] [Gates.Matrices G] [Enc Y]
    {U : Common.QuantumCircuit G} {input : X → List Bool} {R : X → Trial Y} {output} (h : U.CarriesOut input R output)
    (x : X) :
    (R x).Reached U.gates (U.join (input x) [] 0) :=
  have ⟨_, _, _, compiles, _⟩ := h
  compiles.unmeasured.reached x

namespace GateSet

variable {𝒢 : GateSet} {l n : ℕ} {V : unitaryGroup (BitVec l) ℂ} (V' : unitaryGroup (BitVec l) ℂ)

/-- The gate with the same number, on the same qubits. -/
def recast (p : Placed n (𝒢.adjoin V).Gate) : Placed n (𝒢.adjoin V').Gate := ⟨p.gate, p.qubit, p.distinct⟩

/-- The circuit with the same description. -/
abbrev recastCircuit (U : Common.QuantumCircuit (𝒢.adjoin V).Gate) : Common.QuantumCircuit (𝒢.adjoin V').Gate :=
  ⟨U.inputQubits, U.outputQubits, U.otherQubits, U.steps.map (Sum.map (recast V') id)⟩

theorem gates_recastCircuit (U : Common.QuantumCircuit (𝒢.adjoin V).Gate) :
    (recastCircuit V' U).gates = U.gates.map (recast V') :=
  (List.filterMap_map ..).trans ((List.filterMap_congr fun s _ => by cases s <;> rfl).trans List.map_filterMap.symm)

theorem listedBy_recastCircuit {α β : Type} [Enc α] [Enc β] {U : Common.QuantumCircuit (𝒢.adjoin V).Gate} {P} {p : α}
    {p' : β} {T} (h : U.IsUniform P p T) (same : enc p = enc p') : (recastCircuit V' U).IsUniform P p' T := by
  have codes : (recastCircuit V' U).steps.map enc = U.steps.map enc :=
    (List.map_map ..).trans (List.map_congr_left fun s _ => by cases s <;> rfl)
  rw [QuantumCircuit.IsUniform, codes, show enc ((), p') = enc ((), p) from congrArg (enc () ⫶ ·) same.symm]
  exact h

variable (V) in
/-- `c V` -/
public noncomputable def turned {c : ℂ} (hc : ‖c‖ = 1) : unitaryGroup (BitVec l) ℂ :=
  ⟨c • V.1, mem_unitaryGroup_iff'.2 (by
    rw [star_smul, smul_mul_smul_comm, V.2.1, RCLike.star_def, Complex.conj_mul', hc]
    simp)⟩

variable {c : ℂ} (hc : ‖c‖ = 1)

theorem circuitOp_recast {C : List (Placed n (𝒢.adjoin V).Gate)} (free : ∀ p ∈ C, p.gate ≠ 𝒢.boxInv V) :
    circuitOperator (C.map (recast (turned V hc))) = c ^ C.countP (·.gate.1 = 0) • circuitOperator C := by
  induction C with
  | nil => exact (one_smul ..).symm.trans (by rw [List.countP_nil, pow_zero]; rfl)
  | cons p C ih =>
    have gate : (recast (turned V hc) p).operator = c ^ (if p.gate.1 = 0 then 1 else 0) • p.operator := by
      obtain ⟨⟨_ | _ | _, _⟩, _, _⟩ := p
      · ext
        exact (ite_congr rfl (fun _ => congrArg (· * _) (pow_one c).symm) fun _ => (mul_zero _).symm).trans
          (mul_ite ..).symm
      · exact (free _ (.head _) rfl).elim
      · exact (one_smul ..).symm
    rw [List.map_cons, circuitOperator, circuitOperator, ih fun p hp => free p (.tail _ hp), gate, List.countP_cons,
      pow_add, smul_mul_smul_comm]
    simp

/-- The number of the gates `V` is the exponent of the factor by which the amplitudes change. -/
theorem countP_eq {C : List (Placed n (𝒢.adjoin V).Gate)} (free : ∀ p ∈ C, p.gate ≠ 𝒢.boxInv V) {Y : Type}
    {R : Trial Y} {z m} (run : R.Reached C z) (turn : ∀ c (hc : ‖c‖ = 1), ∃ R', Trial.Scaled (c ^ m) R R' ∧
      R'.Reached (C.map (recast (turned V hc))) z) : C.countP (·.gate.1 = 0) = m := by
  classical
  obtain ⟨F, place, all, state⟩ := run
  obtain ⟨y, occurs⟩ : ∃ y, (circuitOperator C *ᵥ Pi.single z 1) y ≠ 0 := not_forall.1 fun zero => by
    have back := congrArg ((circuitOperator C)ᴴ *ᵥ ·) (funext zero)
    simp only [mulVec_mulVec, circuitOp_isUnitary C, one_mulVec] at back
    simpa [mulVec] using congrFun back z
  refine eq_of_phases (A := F.powerset.image fun S => ∑ t ∈ S, R.amp t) (Finset.finite_toSet _) occurs fun c hc => ?_
  obtain ⟨R', ⟨e, scaled⟩, F', place', -, state'⟩ := turn c hc
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_powerset.2
    (F.filter_subset fun t => e t ∈ F' ∧ place' (e t) = y)), ?_⟩
  rw [circuitOp_recast hc free, smul_mulVec] at state'
  refine (congrFun state' y).trans ?_
  rw [Finset.sum_apply, Finset.mul_sum]
  refine (Finset.sum_bij_ne_zero (fun t _ _ => e t) (fun t ht _ => (Finset.mem_filter.1 ht).2.1)
    (fun _ _ _ _ _ _ same => e.injective same) (fun t ht nonzero => ?_) fun t ht _ => ?_).symm
  · obtain ⟨t, rfl⟩ := e.surjective t
    obtain ⟨amp, here⟩ : R'.amp (e t) ≠ 0 ∧ y = place' (e t) := by simpa [Pi.single_apply, and_comm] using nonzero
    rw [(scaled t).2] at amp
    exact ⟨t, Finset.mem_filter.2 ⟨all t (right_ne_zero_of_mul amp), ht, here.symm⟩, amp, rfl⟩
  · simp [(Finset.mem_filter.1 ht).2.2, (scaled t).2]

/-- A program that is given the same for `V` and for `c V` lists circuits with `m` gates `V`, if the amplitudes of the
circuit that they carry out change by `c^m`. -/
public theorem countP_of_listed {α : unitaryGroup (BitVec l) ℂ → Type} [∀ V, Enc (α V)] (p : ∀ V, α V)
    (same : ∀ V', enc (p V) = enc (p V')) {P T} {Y : Type} {input : List Bool} {R : Trial Y} {m : ℕ}
    (here : ∃ U ∈ Sieve.forwards 𝒢 V, U.IsUniform P (p V) T ∧ R.Reached U.gates (U.join input [] 0))
    (turn : ∀ c (hc : ‖c‖ = 1), ∃ R', Trial.Scaled (c ^ m) R R' ∧
      ∃ U : Common.QuantumCircuit (𝒢.adjoin (turned V hc)).Gate,
      U.IsUniform P (p (turned V hc)) T ∧ R'.Reached U.gates (U.join input [] 0))
    {U : Common.QuantumCircuit (𝒢.adjoin V).Gate} (listed : U.IsUniform P (p V) T) :
    U.gates.countP (·.gate.1 = 0) = m ∧ U.gates.countP (·.gate.1 = 1) = 0 := by
  obtain ⟨U', free, listed', run⟩ := here
  obtain rfl := listed.unique listed'
  refine ⟨countP_eq free run fun c hc => ?_,
    List.countP_eq_zero.2 fun p hp same => free p hp (Fin.ext (by simpa using same))⟩
  obtain ⟨R', scaled, U', listed', run'⟩ := turn c hc
  obtain rfl := (listedBy_recastCircuit _ listed (same _)).unique listed'
  exact ⟨R', scaled, gates_recastCircuit _ U ▸ run'⟩

/-- PAPER. Corollary 4.6, Theorem 4.11: if each gate `V` is replaced by a circuit for `V`, the gates apply the same
operator, and each `V` adds the size of this circuit. With measurements, this holds between them and for the circuit
without them. -/
public theorem fill_spec {𝒢 : GateSet} {l n : ℕ} {V : unitaryGroup (BitVec l) ℂ} {prep : List (Placed l 𝒢.Gate)}
    (applies : circuitOperator prep = V.1) {C : List (Placed n (𝒢.adjoin V).Gate)}
    (free : ∀ p ∈ C, p.gate ≠ 𝒢.boxInv V) :
    circuitOperator (C.flatMap (fill prep)) = circuitOperator C ∧
      (C.flatMap (fill prep)).length ≤ C.length + C.countP (·.gate.1 = 0) * prep.length := by
  induction C with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons p C ih =>
    obtain ⟨operator, size⟩ := ih fun p hp => free p (.tail _ hp)
    have gate : circuitOperator (fill prep p) = p.operator ∧
        (fill prep p).length ≤ 1 + (if p.gate.1 = 0 then 1 else 0) * prep.length := by
      obtain ⟨⟨_ | _ | _, _⟩, _, distinct⟩ := p
      · exact ⟨(circuitOp_move distinct prep).trans (congrArg (onQubits · _) applies), by simp [fill]⟩
      · exact (free _ (.head _) rfl).elim
      · exact ⟨Matrix.one_mul _, Nat.le_add_right ..⟩
    rw [List.flatMap_cons, circuitOp_append, operator, gate.1, List.length_append, List.countP_cons, add_mul]
    exact ⟨rfl, by simp only [List.length_cons, decide_eq_true_eq]; omega⟩

end GateSet

namespace Sieve

open F2 Staged Stab Gamma Trial

/-! ## The printed circuits -/

section
variable {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {Λ : Type} {Δ : Action (Gamma G k) Λ} {prep prep' : Staged Unit Λ}
  {c : ℂ} (h : prep'.mat = c • prep.mat)
include h

theorem mat_sourceCircuit_smul :
    ∀ n, (sourceCircuit Δ prep' n).mat = c ^ (r * r + 1) ^ n • (sourceCircuit Δ prep n).mat
  | 0 => h.trans (congrArg (· • _) (pow_one c).symm)
  | n + 1 => by
    have children : (each (r * r + 1) fun _ => sourceCircuit Δ prep' n).mat =
        c ^ (r * r + 1) ^ (n + 1) • (each (r * r + 1) fun _ => sourceCircuit Δ prep n).mat := by
      ext
      simp [mat_sourceCircuit_smul n, Crypto.piKron, Finset.prod_mul_distrib, ← pow_mul, ← pow_succ]
    exact mat_seq_smul _ (mat_smul_seq children _)

variable [Enc Λ]

theorem scaled_samplings {D : ℕ} (i : ℕ) (F : V D → Gamma G k) :
    Scaled (c ^ (outcomes r (k + 1) * (r * r + 1) ^ (k - i))) (samplings Δ prep i F) (samplings Δ prep' i F) := by
  rw [pow_mul']
  exact .shown (.each fun _ => .measured (.leaving (.born (mat_smul_seq (mat_sourceCircuit_smul h _) _) _) ..) _) _

theorem scaled_lifting (basis) :
    Scaled (c ^ prepCount r k (k - 1)) (lifting Δ prep basis) (lifting Δ prep' basis) := by
  have rounds j (L : Fin r → Gamma G k) : Scaled _ (nextSamplings Δ prep j L) (nextSamplings Δ prep' j L) :=
    .each fun _ => scaled_samplings h ..
  have total j : c ^ prepCount r k j = c ^ (outcomes r (k + 1) * (r * r + 1) ^ (k - 1)) *
      ∏ i ∈ Finset.range j, (c ^ (outcomes r (k + 1) * (r * r + 1) ^ (k - (0 + i + 2)))) ^ r := by
    induction j with
    | zero => exact (mul_one _).symm
    | succ j ih => rw [prepCount, pow_add, ih, Finset.prod_range_succ, mul_assoc, pow_mul' c r, zero_add]
  exact total _ ▸ (scaled_samplings h ..).bind fun _ => .knowing (.rounds rounds ..)

end

/-! ## The circuits with `c V` -/

open GateSet

section
variable {𝒢 : GateSet} {n : ℕ} {D : Circuits n 𝒢.Gate} {V : unitaryGroup (BitVec (D.a + D.m + 0)) ℂ}
  {c : ℂ} (hc : ‖c‖ = 1)

theorem action_boxed {Γ : Type} (x) (code : Γ → _) : (D.boxed V).action x code = D.action x code := by
  have gates {𝔤 : Type} [Gates 𝔤] (D : Circuits n 𝔤) : D.actCircuit.gates = D.actGates :=
    (List.filterMap_map ..).trans (List.filterMap_some ..)
  funext g
  simp only [Circuits.action, QuantumCircuit.staged, gates, List.length_map, List.getElem?_map, Option.toList_map,
    circuitOp_old]
  rfl

public theorem action_turned {Γ : Type} (x) (code : Γ → _) :
    (D.boxed (turned V hc)).action x code = (D.boxed V).action x code :=
  (action_boxed (V := turned V hc) x code).trans (action_boxed (V := V) x code).symm

/-- PAPER. Corollary 4.6, Theorem 4.11: the program is given nothing of `V`. -/
public theorem enc_boxed {𝒢 : GateSet} {n : ℕ} {D : Circuits n 𝒢.Gate} {V : unitaryGroup (BitVec (D.a + D.m + 0)) ℂ}
    (V') : enc (D.boxed V) = enc (D.boxed V') := by
  have steps : enc (D.boxed V).actCircuit.steps = enc (D.boxed V').actCircuit.steps := by
    simp only [enc_eq_list, List.map_map]
    rfl
  exact congrArg (fun s => enc (D.boxed V).prepCircuit ⫶ _ ⫶ _ ⫶ _ ⫶ s) steps

public theorem mat_prepare_turned (x) : ((D.boxed (turned V hc)).prepare x).mat = c • ((D.boxed V).prepare x).mat := by
  have gate : ((D.boxed (turned V hc)).prepCircuit.staged x).mat = c • ((D.boxed V).prepCircuit.staged x).mat := by
    rw [QuantumCircuit.mat_staged, QuantumCircuit.mat_staged]
    ext p q
    exact (congrFun₂ (circuitOp_recast hc (C := (D.boxed V).prepGates) (D.open_boxed V).prep) _ _).trans
      (congrArg (· * _) (pow_one c))
  exact mat_seq_smul _ (mat_smul_seq gate _)

public theorem wf_turned (wf : (D.boxed V).WF) : (D.boxed (turned V hc)).WF := by
  refine ⟨.of_gates ?_, .of_gates fun g hg => ?_⟩
  · rintro _ (_ | ⟨_, ⟨⟩⟩) _ ⟨j, changes, rfl⟩
    refine wf.1.input _ (.head _) _ ⟨j, ?_, rfl⟩
    exact @decide_eq_false _ (_) fun keeps => @of_decide_eq_false _ (_) changes fun x y entry =>
      keeps x y (right_ne_zero_of_mul entry)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
    exact wf.2.input (old V p) (List.mem_map_of_mem (List.mem_map_of_mem hp))

public theorem size_boxed (V') : (D.boxed V').actCircuit.size = (D.boxed V).actCircuit.size := by
  simp only [Common.QuantumCircuit.size, List.length_map]

public theorem source_turned {Γ : Type} [Group Γ] {x} {code : Γ → _} {Δ H ε₁} (h : (D.boxed V).Source x code Δ H ε₁) :
    ∃ ε, (D.boxed (turned V hc)).Source x code Δ H ε :=
  have ⟨acts, Ψ, hides, _⟩ := h
  ⟨_, fun g y z y' => (congrArg (fun A : Action _ _ => (A g).mat (y, z) (y', fun _ => false))
    (action_turned hc x _)).trans (acts g y z y'), Ψ, hides, le_rfl⟩

end

variable {𝒢 : GateSet} {r k Q : ℕ} {D : Circuits (r * r * k) 𝒢.Gate} {V : unitaryGroup (BitVec (D.a + D.m + 0)) ℂ}
  {c : ℂ} (hc : ‖c‖ = 1)

theorem LiftPar.turned (ok : LiftPar r k Q (D.boxed V)) : LiftPar r k Q (D.boxed (turned V hc)) :=
  ⟨ok.rank, ok.level, wf_turned hc ok.wf, ok.size.1, (size_boxed _).trans_le ok.size.2⟩

/-- The same situation. -/
def LiftData.turned (x : LiftData r k (D.boxed V)) : LiftData r k (D.boxed (turned V hc)) where
  G := x.G
  x := x.x
  form := x.form
  source :=
    have ⟨Δ, _, source⟩ := x.source
    ⟨Δ, source_turned hc source⟩

theorem LiftData.action_turned (x : LiftData r k (D.boxed V)) : (x.turned hc).action = x.action :=
  congrArg (fun A : Action _ _ => fun g => through (·, fun _ => false) (settled (A g))) (Sieve.action_turned hc x.x _)

/-- The operator of `Prep` as one gate. -/
public theorem exists_box {𝒢 : GateSet} {n : ℕ} {D : Circuits n 𝒢.Gate} (wf : D.WF) :
    ∃ V, V.1 = circuitOperator D.prepGates ∧ (D.boxed V).WF ∧ (∀ x, ((D.boxed V).prepare x).mat = (D.prepare x).mat) ∧
      ∀ (Γ : Type) [Group Γ] x (code : Γ → _) Δ H ε₁, D.Source x code Δ H ε₁ → (D.boxed V).Source x code Δ H ε₁ := by
  let V : unitaryGroup (BitVec (D.a + D.m + 0)) ℂ := ⟨_, mem_unitaryGroup_iff'.2 (circuitOp_isUnitary D.prepGates)⟩
  have gates : D.prepCircuit.gates = D.prepGates := (List.filterMap_map ..).trans (List.filterMap_some ..)
  have state x : ((D.boxed V).prepare x).mat = (D.prepare x).mat := by
    have gate : ((D.boxed V).prepCircuit.staged x).mat = (1 : ℂ) • (D.prepCircuit.staged x).mat := by
      rw [QuantumCircuit.mat_staged, QuantumCircuit.mat_staged, one_smul]
      ext p q
      rw [QuantumCircuit.block, QuantumCircuit.block, gates]
      exact congrFun₂ ((Matrix.one_mul _).trans (onQubits_id V.1)) _ _
    exact (mat_seq_smul _ (mat_smul_seq gate _)).trans (one_smul ..)
  refine ⟨V, rfl, ⟨.of_gates ?_, .of_gates fun g hg => ?_⟩, state,
    fun _ _ x _ _ _ _ source => ⟨action_boxed (V := V) x _ ▸ source.acts, state x ▸ source.near⟩⟩
  · rintro _ (_ | ⟨_, ⟨⟩⟩) _ ⟨j, changes, rfl⟩
    exact not_lt.1 fun low => @of_decide_eq_false _ (_) changes fun _ _ entry =>
      wf.1.input_kept (gates ▸ List.Subset.refl _) entry low
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
    exact wf.2.input p (List.mem_map_of_mem hp)

/-- PAPER. Corollary 4.6, Theorem 4.11: every situation of `SourceCircuit` and `LiftCircuit` is one of `SourceBoxed` and
`LiftBoxed`, for the operator `V` of `Prep` and `Q + 1`. -/
public theorem exists_boxed {𝒢 : GateSet} {r k Q : ℕ} {D : Circuits (r * r * k) 𝒢.Gate} (ok : LiftPar r k Q D)
    (x : LiftData r k D) : ∃ V, V.1 = circuitOperator D.prepGates ∧ LiftPar r k (Q + 1) (D.boxed V) ∧
      (∃ y : LiftData r k (D.boxed V), y.G = x.G ∧ y.x = x.x) ∧ (D.boxed V).onRegister x.x Gamma.bits = x.action ∧
      ((D.boxed V).prepare x.x).mat = (D.prepare x.x).mat ∧
      ∀ Δ H ε₁, D.Source x.x (Gamma.bits (G := x.G)) Δ H ε₁ → (D.boxed V).Source x.x Gamma.bits Δ H ε₁ := by
  obtain ⟨V, operator, wf, state, sources⟩ := exists_box ok.wf
  obtain ⟨Δ, ε, source⟩ := x.source
  exact ⟨V, operator, ⟨ok.rank.imp_right Nat.le_succ_of_le, ok.level.imp_right Nat.le_succ_of_le, wf,
      Nat.succ_le_succ ((Nat.le_add_right ..).trans ok.size.1),
      le_of_eq_of_le (by simp only [Common.QuantumCircuit.size, List.length_map]) (Nat.le_succ_of_le ok.size.2)⟩,
    ⟨⟨x.G, x.x, x.form, Δ, ε, sources _ _ _ _ _ _ source⟩, rfl, rfl⟩,
    congrArg (fun A : Action _ _ => fun g => through (·, fun _ => false) (settled (A g))) (action_boxed x.x _),
    state _, sources _ _ _⟩

/-! ## The counts -/

variable {P : Prog Empty Empty} {C : ℕ}

/-- Corollary 4.6, the applications of `Prep` among the gates. -/
public theorem SourceBoxed.of_open (h : ∀ l (V : unitaryGroup (BitVec l) ℂ), SourceOpenAt 𝒢 V P C) :
    SourceBoxed 𝒢 P C := by
  refine fun r k Q D V ok i _ le =>
    ⟨fun X inj some => ?_, fun x => ⟨fun U listed => ?_, fun _ _ => x.preparesHiding ok le⟩⟩
  · obtain ⟨U, -, b, listed, size, short, applies⟩ := h _ V r k Q _ (D.open_boxed V) ok i le X inj some
    exact ⟨U, b, listed, size, nofun, fun _ => short, applies⟩
  have one V (ok : LiftPar r k Q (D.boxed V)) (x : LiftData r k (D.boxed V)) U
      (listed : U.IsUniform P ((UnaryNumber.mk r, UnaryNumber.mk Q, UnaryNumber.mk k, D.boxed V), UnaryNumber.mk i)
        ((Q + 2) ^ C)) : U ∈ forwards 𝒢 V ∧
        (born (x.circuit (k - i)) id).Reached U.gates (U.join (bitsOf x.input) [] 0) := by
    obtain ⟨U', free, b, listed', -, -, -, -, -, -, final, compiles, -⟩ :=
      h _ V r k Q _ (D.open_boxed V) ok i le {x} (Set.injOn_singleton ..) ⟨⟨x, rfl⟩⟩
    obtain rfl := listed.unique listed'
    have ⟨F, place, all, _, run⟩ := compiles.exists_sum (fun _ => (mulVecLin _).isLinear) (x := ⟨x, rfl⟩) (a := ()) rfl
    exact ⟨free, F, place, all, (foldl_op_mulVec ..).symm.trans run⟩
  obtain ⟨free, run⟩ := one V ok x U listed
  refine ⟨countP_eq free run fun c hc => ?_,
    List.countP_eq_zero.2 fun p hp same => free p hp (Fin.ext (by simpa using same))⟩
  have run' := (one _ (ok.turned hc) (x.turned hc) (recastCircuit _ U) (listedBy_recastCircuit _ listed (congrArg
    (fun d => (enc (UnaryNumber.mk r) ⫶ enc (UnaryNumber.mk Q) ⫶ enc (UnaryNumber.mk k) ⫶ d) ⫶ enc (UnaryNumber.mk i))
      (enc_boxed _)))).2
  rw [gates_recastCircuit, LiftData.circuit, x.action_turned hc] at run'
  exact ⟨_, .born (mat_sourceCircuit_smul (mat_prepare_turned hc x.x) _) _, run'⟩

/-- Theorem 4.11, the applications of `Prep` among the gates. -/
public theorem LiftBoxed.of_open [Elimination] (h : ∀ l (V : unitaryGroup (BitVec l) ℂ), LiftOpenAt 𝒢 V P C) :
    LiftBoxed 𝒢 P C := by
  refine fun r k Q D V ok => ⟨fun X inj some => ?_, fun x => ⟨fun U listed => ?_, x.exists_law ok⟩⟩
  · obtain ⟨U, -, listed, size, carries⟩ := h _ V r k Q _ (D.open_boxed V) ok X inj some
    exact ⟨U, listed, trivial, size, carries⟩
  have one V (ok : LiftPar r k Q (D.boxed V)) (x : LiftData r k (D.boxed V)) U
      (listed : U.IsUniform P (UnaryNumber.mk r, UnaryNumber.mk Q, UnaryNumber.mk k, D.boxed V) ((Q + 2) ^ C)) :
        U ∈ forwards 𝒢 V ∧ (x.trial.map fun L l => (L l).mat).Reached U.gates (U.join (bitsOf x.input) [] 0) := by
    obtain ⟨U', free, listed', -, -, -, final, compiles, -⟩ :=
      h _ V r k Q _ (D.open_boxed V) ok {x} (Set.injOn_singleton ..) ⟨⟨x, rfl⟩⟩
    obtain rfl := listed.unique listed'
    exact ⟨free, compiles.unmeasured.reached ⟨x, rfl⟩⟩
  obtain ⟨free, run⟩ := one V ok x U listed
  refine ⟨(countP_eq free run fun c hc => ?_).trans_le prepCount_le,
    List.countP_eq_zero.2 fun p hp same => free p hp (Fin.ext (by simpa using same))⟩
  have run' := (one _ (ok.turned hc) (x.turned hc) (recastCircuit _ U) (listedBy_recastCircuit _ listed
    (congrArg (fun d => enc (UnaryNumber.mk r) ⫶ enc (UnaryNumber.mk Q) ⫶ enc (UnaryNumber.mk k) ⫶ d) (enc_boxed _)))).2
  rw [gates_recastCircuit, LiftData.trial, x.action_turned hc] at run'
  exact ⟨_, (scaled_lifting (mat_prepare_turned hc x.x) _).map _, run'⟩

/-! ## One circuit over the gates of `𝒢` -/

private theorem length_fill_le {U : Common.QuantumCircuit (𝒢.adjoin V).Gate}
    (applies : V.1 = circuitOperator D.prepGates) (free : U.uses (𝒢.boxInv V) = 0) (ok : LiftPar r k Q D) {m : ℕ}
    (few : U.uses (𝒢.box V) ≤ m) {T : ℝ} (size : U.size ≤ T) :
    circuitOperator (U.gates.flatMap (fill D.prepGates)) = circuitOperator U.gates ∧
      ((U.gates.flatMap (fill D.prepGates)).length : ℝ) ≤ T + m * Q := by
  obtain ⟨operator, length⟩ := fill_spec applies.symm (C := U.gates) fun p hp same =>
    List.countP_eq_zero.1 free p hp (by simp [same])
  have prep : D.prepGates.length ≤ Q := ((List.length_map _).ge.trans (Nat.le_add_left ..)).trans ok.size.1
  have gates : U.gates.length ≤ U.size := (List.length_filterMap_le ..).trans (Nat.le_add_left ..)
  exact ⟨operator, le_trans (mod_cast length.trans (add_le_add gates (Nat.mul_le_mul few prep)))
    (add_le_add_left size _)⟩

/-- PAPER. Corollary 4.6, for one circuit `F` over `𝒢`: it arises from `U` as each of the `w^n` gates `V` is replaced by
the gates of `Prep`, has this size, and maps `|0⟩` to the state of `U_i`. The program `P` lists `U`, and the registers
of `U` hold the input and the cells of `b` bits. -/
public theorem SourceBoxed.filled {𝒢 : GateSet} {P : Prog Empty Empty} {C r k Q i : ℕ} (h : SourceBoxed 𝒢 P C)
    {D : Circuits (r * r * k) 𝒢.Gate} (ok : LiftPar r k Q D) (x : LiftData r k D) (pos : 1 ≤ i) (le : i ≤ k) :
    let n := k - i
    let w := r * r + 1
    ∃ (V : _) (U : Common.QuantumCircuit (𝒢.adjoin V).Gate) (b : ℕ), V.1 = circuitOperator D.prepGates ∧
      U.IsUniform P ((UnaryNumber.mk r, UnaryNumber.mk (Q + 1), UnaryNumber.mk k, D.boxed V), UnaryNumber.mk i)
        ((Q + 3) ^ C) ∧ (U.size : ℝ) ≤ (n + 1) ^ 2 * w ^ n * (Q + 3) ^ C ∧
      U.uses (𝒢.box V) = w ^ n ∧ U.uses (𝒢.boxInv V) = 0 ∧ (bitsOf x.input).length ≤ U.inputQubits ∧
      (∀ t, (∀ s ∈ Tree.cells r (Fin D.m → Bool) n t, s.length ≤ b) ∧ ((x.circuit n).mat t () ≠ 0 →
        (inCells b (Tree.cells r (Fin D.m → Bool) n t)).length ≤ U.outputQubits)) ∧
      let F := U.gates.flatMap (fill D.prepGates)
      (F.length : ℝ) ≤ (n + 1) ^ 2 * w ^ n * (Q + 3) ^ C + w ^ n * Q ∧
      circuitOperator F *ᵥ Pi.single (U.join (bitsOf x.input) [] 0) 1 = ∑ᶠ t, (x.circuit n).mat t () •
        Pi.single (U.join (bitsOf x.input) (inCells b (Tree.cells r (Fin D.m → Bool) n t)) 0) 1 := by
  obtain ⟨V, applies, ok', ⟨⟨_, _, form, source⟩, rfl, rfl⟩, action, state, -⟩ := exists_boxed ok x
  let y : LiftData r k (D.boxed V) := ⟨_, _, form, source⟩
  obtain ⟨lists, counts⟩ := h r k (Q + 1) D V ok' i pos le
  obtain ⟨U, b, listed, size, -, short, -, -, input, -, final, compiles, ends⟩ :=
    lists {y} (Set.injOn_singleton ..) ⟨⟨y, rfl⟩⟩
  obtain ⟨boxes, free⟩ := (counts y).1 U listed
  obtain ⟨operator, length⟩ := length_fill_le applies free ok boxes.le size
  obtain ⟨F, place, all, placed, run⟩ :=
    compiles.exists_sum (fun _ => (mulVecLin _).isLinear) (x := ⟨y, rfl⟩) (a := ()) rfl
  have same : (y.circuit (k - i)).mat = (x.circuit (k - i)).mat := by
    have scaled := mat_sourceCircuit_smul (Δ := x.action) (c := 1) (state.trans (one_smul ..).symm) (k - i)
    rw [one_pow, one_smul] at scaled
    exact (congrArg (fun A => (sourceCircuit A _ _).mat) action).trans scaled
  have three : ((Q + 1 : ℕ) + 2 : ℝ) = Q + 3 := by push_cast; ring
  refine ⟨V, U, b, applies, three ▸ listed, three ▸ size, boxes, free, input ⟨y, rfl⟩, fun t =>
    ⟨short ⟨y, rfl⟩ t, fun ne => (ends _ t _ (placed t (all t (same ▸ ne)))).1⟩,
    length.trans_eq (by push_cast; ring), ?_⟩
  rw [operator, finsum_eq_sum_of_support_subset (s := F) _ fun t ne => all t (same ▸ left_ne_zero_of_smul ne), ← same]
  exact ((foldl_op_mulVec ..).symm.trans run).trans
    (Finset.sum_congr rfl fun t ht => by rw [(ends _ t _ (placed t ht)).2]; rfl)

/-- PAPER. Theorem 4.11, for one circuit: `𝒞`, which the program `P` lists, carries out Algorithm 4.10, and if each of
its at most `N` gates `V` is replaced by the gates of `Prep`, its gates `F` are gates of `𝒢`, with this size and the
same operator. -/
public theorem LiftBoxed.filled [Elimination] {𝒢 : GateSet} {P : Prog Empty Empty} {C r k Q : ℕ} (h : LiftBoxed 𝒢 P C)
    {D : Circuits (r * r * k) 𝒢.Gate} (ok : LiftPar r k Q D) (x : LiftData r k D) :
    let N := copies r (k + 1)
    ∃ (V : _) (y : LiftData r k (D.boxed V)) (𝒞 : Common.QuantumCircuit (𝒢.adjoin V).Gate),
      V.1 = circuitOperator D.prepGates ∧ y.G = x.G ∧ y.x = x.x ∧
      𝒞.IsUniform P (UnaryNumber.mk r, UnaryNumber.mk (Q + 1), UnaryNumber.mk k, D.boxed V) ((Q + 3) ^ C) ∧
      𝒞.uses (𝒢.box V) ≤ N ∧ 𝒞.uses (𝒢.boxInv V) = 0 ∧
      𝒞.CarriesOut bitsOf (fun z : ({y} : Set _) => z.1.trial.map fun L l => (L l).mat) ∧
      let F := 𝒞.gates.flatMap (fill D.prepGates)
      (F.length : ℝ) ≤ N * (Q + 3) ^ C + N * Q ∧ circuitOperator F = circuitOperator 𝒞.gates ∧
      ∃ μ, y.trial.HasLaw μ ∧ ∀ Δ ε₁, D.Source y.x Gamma.bits Δ (.closure (Gamma.signs y.G k)) ε₁ →
        1 - 1 / 16 - N * ε₁ ≤ μ.prob {L | ↑(Subgroup.closure (Set.range L)) = Gamma.signs y.G k} := by
  obtain ⟨V, applies, ok', ⟨⟨_, _, form, source⟩, rfl, rfl⟩, -, -, transfer⟩ := exists_boxed ok x
  let y : LiftData r k (D.boxed V) := ⟨_, _, form, source⟩
  obtain ⟨lists, counts⟩ := h r k (Q + 1) D V ok'
  obtain ⟨𝒞, listed, -, size, carries⟩ := lists {y} (Set.injOn_singleton ..) ⟨⟨y, rfl⟩⟩
  obtain ⟨boxes, free⟩ := (counts y).1 𝒞 listed
  obtain ⟨operator, length⟩ := length_fill_le applies free ok boxes size
  obtain ⟨μ, law, bound⟩ := (counts y).2
  have three : ((Q + 1 : ℕ) + 2 : ℝ) = Q + 3 := by push_cast; ring
  exact ⟨V, y, 𝒞, applies, rfl, rfl, three ▸ listed, boxes, free, carries, three ▸ length, operator,
    μ, law, fun Δ ε₁ source => bound Δ ε₁ (transfer _ _ _ source)⟩

end Sieve

end QL
