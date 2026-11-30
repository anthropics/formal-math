/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Play.Player
public import QL.Quantum.Expand.Passed
public import QL.Quantum.Density.Mass
import QL.Quantum.Ops.Jobs
import QL.Quantum.Density.Adversary
import Batteries.Data.BitVec.Lemmas
import Crypto.Probability.Uniform

/-! # A circuit on new qubits as a computation: its law and its events; a host that answers by such circuits -/

public section

namespace QL.Play

open Crypto Crypto.Comp Crypto.Quantum Machine Tape Expand Matrix ITree
open scoped ENNReal

variable {Ω Ξ α β : Type} {Θ : QSig Ω Ξ} {n : ℕ}

/-! ## Gates, then measurements -/

/-- The gates, then `t`. -/
@[expose] def applying (t : Comp Θ α) : List (Placed n) → Comp Θ α
  | [] => t
  | g :: l => .ask (.gate g.gate) (fun j => g.qubit j) fun _ => applying t l

/-- The qubits are measured. -/
@[expose] def reading : List (Fin n) → Comp Θ (List Bool)
  | [] => .done []
  | i :: l => .ask .measure i.1 fun b : Bool => (reading l).map (b :: ·)

/-- New qubits are taken, the gates `l` are applied, the qubits `out` are measured, and the qubits are given back. -/
abbrev trial (l : List (Placed n)) (out : List (Fin n)) : Comp Θ (List Bool) := withQubits n (applying (reading out) l)

open Classical in
/-- The gate that a valid order asks for. -/
@[expose] noncomputable def Order.gate? (n : ℕ) (o : Order) : Option (Placed n) :=
  if h : o.Valid n ∧ ∃ g, o.kind = gateKind g then
    some ⟨h.2.choose, fun j => ⟨o.on _ j, h.1.lt _⟩, fun _ _ e => h.1.distinct _ h.2.choose_spec (congrArg Fin.val e)⟩
  else none

open Classical in
/-- The qubit that a valid order asks to measure. -/
@[expose] noncomputable def Order.read? (n : ℕ) (o : Order) : Option (Fin n) :=
  if h : o.Valid n ∧ o.kind = readKind then some ⟨o.qubit 0, h.1.lt 0⟩ else none

theorem gateKind_inj {g g' : Crypto.Gate} (h : gateKind g = gateKind g') : g = g' := by
  cases g <;> cases g' <;> first | rfl | exact absurd h (by decide)

theorem Order.gate?_eq {o : Order} (valid : o.Valid n) {g : Placed n} (kind : o.kind = gateKind g.gate)
    (on : ∀ j, o.on g.gate j = g.qubit j) : o.gate? n = some g := by
  obtain ⟨γ, q, distinct⟩ := g
  rw [gate?, dite_eq_left ⟨valid, γ, kind⟩]
  generalize_proofs some
  obtain rfl : γ = some.choose := gateKind_inj (kind.symm.trans some.choose_spec)
  congr 2
  exact funext fun j => Fin.ext (on j)

private theorem runAmong_gate {o : Order} {g : Crypto.Gate} (kind : o.kind = gateKind g) {l : List Crypto.Gate}
    (mem : g ∈ l) :
    o.runAmong (Θ := Θ) l = .ask (.gate g) (o.on g) fun _ => .done [] := by
  induction l with
  | nil => cases mem
  | cons g' l ih =>
    rw [Order.runAmong]
    split
    · next same => rw [gateKind_inj (kind.symm.trans same)]
    · next ne => exact ih ((List.mem_cons.1 mem).resolve_left fun e => ne (e ▸ kind))

private theorem runAmong_other {o : Order} (other : ∀ g, o.kind ≠ gateKind g) (l : List Crypto.Gate) :
    o.runAmong (Θ := Θ) l = o.runAmong [] := by
  induction l with
  | nil => rfl
  | cons g l ih => exact (ite_eq_right (other g)).trans ih

private theorem playing_reads {l : List Order} (valid : ∀ o ∈ l, o.Valid n)
    (reads : ∀ o ∈ l, ∀ g, o.kind ≠ gateKind g) :
    playing (Θ := Θ) l = reading (l.filterMap (·.read? n)) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 valid
    obtain ⟨other, others⟩ := List.forall_mem_cons.1 reads
    rw [playing, runAmong_other other, Order.runAmong, ih rest others, List.filterMap_cons, Order.read?]
    by_cases kind : o.kind = readKind
    · simp [kind, first, reading]
    · simp [kind, -BitVec.ofNat_eq_ofNat]

/-- A tape with gates first and then measurements. -/
theorem playing_append {l l' : List Order} (valid : ∀ o ∈ l ++ l', o.Valid n) (gates : ∀ o ∈ l, o.kind ≠ readKind)
    (reads : ∀ o ∈ l', ∀ g, o.kind ≠ gateKind g) :
    playing (Θ := Θ) (l ++ l') = applying (reading (l'.filterMap (·.read? n))) (l.filterMap (·.gate? n)) := by
  induction l with
  | nil => exact playing_reads valid reads
  | cons o l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 valid
    obtain ⟨gate, others⟩ := List.forall_mem_cons.1 gates
    rw [List.cons_append, playing, ih rest others, List.filterMap_cons, Order.gate?]
    by_cases kind : ∃ g, o.kind = gateKind g
    · rw [dite_eq_left ⟨first, kind⟩, runAmong_gate kind.choose_spec (by cases kind.choose <;> decide)]
      simp [applying]
    · rw [dite_eq_right fun h => kind h.2, runAmong_other (not_exists.1 kind), Order.runAmong, ite_eq_right gate]
      simp

theorem scoped_trial (l : List (Placed n)) (out : List (Fin n)) : (applying (Θ := Θ) (reading out) l).Scoped n := by
  induction l with
  | nil =>
    induction out with
    | nil => rfl
    | cons i _ ih => exact ⟨i.2, fun _ => scopedFrom_map.2 ih⟩
  | cons g _ ih => exact ⟨fun j => (g.qubit j).2, Fin.val_injective.comp g.distinct, ih⟩

/-! ## The law -/

/-- The law of the outcomes. -/
@[expose] noncomputable def born (l : List (Placed n)) (out : List (Fin n)) : PMF (List Bool) :=
  (Density.results out (Density.StepList.act (l.map .gate) (.basis 0))).map List.ofFn

section
variable {ar : Arity Ω Empty} {K : OracleLaw ar} {x : Transcript ar}

private theorem worth_applying {t : Comp ar.qsig α} {f} (l : List (Placed n)) {ψ : Ket n} (h : nsq ψ ≠ 0) :
    worth K (applying t l) f x ψ = worth K t f x (circuitOperator l *ᵥ ψ) ∧ nsq (circuitOperator l *ᵥ ψ) = nsq ψ ∧
      Density.StepList.act (l.map .gate) (proj ψ) = proj (circuitOperator l *ᵥ ψ) := by
  induction l generalizing ψ with
  | nil => simp [applying, circuitOperator, Density.StepList.act]
  | cons g l ih =>
    have same : onWires g.gate.mat (fun j => (g.qubit j).1) n = g.operator :=
      onWires_eq _ (fun j => (g.qubit j).2) (Fin.val_injective.comp g.distinct)
    have kept : nsq (g.operator *ᵥ ψ) = nsq ψ := same ▸ nsq_onWires_gate ..
    obtain ⟨value, norm, state⟩ := ih (kept ▸ h)
    rw [circuitOperator, ← mulVec_mulVec, ← value, norm, ← state, ← conj_proj]
    exact ⟨by simp only [applying, worth, Tape.val, drawn, live_of_ne h, same], kept, rfl⟩

private theorem worth_reading (out : List (Fin n)) (f : List Bool → ℝ≥0∞) (ψ : Ket n) :
    worth K (reading out) (fun y _ => f y) x ψ * .ofReal (nsq ψ) =
      ∑ y, Density.mass (Density.read out y (proj ψ)) * f (.ofFn y) := by
  induction out generalizing f ψ with
  | nil => simp [reading, Density.read, Density.mass, mul_comm, proj, trace, nsq, vecMulVec_apply, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]
  | cons i out ih =>
    refine .trans ?_ (((Fin.consEquiv (n := out.length) fun _ => Bool).sum_comp _).symm.trans
      (Fintype.sum_prod_type _)).symm
    simp only [Density.read_cons, Fin.consEquiv, Equiv.coe_fn_mk, Fin.tail_cons, Fin.cons_zero, measured_eq_conj,
        conj_proj,
      List.ofFn_succ, Fin.cons_succ]
    refine .trans ?_ (Finset.sum_congr rfl fun b _ => ih (fun y => f (b :: y)) (measP i b *ᵥ ψ))
    by_cases zero : nsq ψ = 0
    · simp [eq_zero_of_nsq zero, nsq]
    simp only [reading, worth, Tape.val, drawn, live_of_ne zero, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_right_comm, share_mul _ zero, mul_comm]
    exact congrArg (· * _) (worth_map (K := K) (x := x) (f := fun y _ => f y) ..)

private theorem worth_nought {t : Comp ar.qsig α} {f} (φ ψ : Ket 0) : worth K t f x φ = worth K t f x ψ := by
  have one (φ : Ket 0) : worth K t f x φ = worth K t f x (Ket.zero 0) := by
    have scaled : live φ = live φ 0 • Ket.zero 0 := funext fun z => by simp [Subsingleton.elim z 0, Ket.zero]
    rw [← worth_live, scaled, worth_smul fun zero => nsq_live φ (by rw [scaled, zero, zero_smul]; simp [nsq])]
  rw [one φ, one ψ]

/-- What follows a circuit on new qubits is worth its mean over the outcomes. -/
theorem worth_trial (l : List (Placed n)) (out : List (Fin n)) (k : List Bool → Comp ar.qsig β) (f : β → ℝ≥0∞)
    (none : ∀ y : Transcript ar, y = x) (ψ : Ket 0) :
    worth K ((trial l out).bind k) (fun b _ => f b) x ψ = ∑' y, born l out y * worth K (k y) (fun b _ => f b) x ψ := by
  have scope : (trial (Θ := ar.qsig) l out).Scoped 0 := .withQubits (by simpa using scoped_trial l out)
  have first : worth K ((trial l out).bind k) (fun b _ => f b) x ψ =
      worth K (trial l out) (fun y _ => worth K (k y) (fun b _ => f b) x ψ) x ψ := by
    refine (worth_bind_le scope fun _ _ _ y φ => (by rw [none y]; exact (worth_nought ..).le)).antisymm ?_
    rw [worth, worth, val_bind (t := trial l out)]
    refine (averages_drawn.level.val_le (c := 0) scope ?_).trans_eq (zero_add _)
    rintro es a p ⟨y, _, φ⟩ rfl
    rw [zero_add, none y]
    exact (worth_nought ψ φ).le
  have fresh := worth_fresh (K := K) (x := x) (ψ := ψ) (f := fun y _ => worth K (k y) (fun b _ => f b) x ψ)
    (scoped_trial l out)
  have unit : nsq (Ket.zero n) = 1 := nsq_pi_single _
  obtain ⟨value, norm, state⟩ := worth_applying (K := K) (x := x) (t := reading out)
    (f := fun y _ => worth K (k y) (fun b _ => f b) x ψ) l (unit ▸ one_ne_zero)
  have mean := worth_reading (K := K) (x := x) out (fun y => worth K (k y) (fun b _ => f b) x ψ)
    (circuitOperator l *ᵥ Ket.zero n)
  rw [proj_single] at state
  rw [norm, unit, ENNReal.ofReal_one, mul_one, ← state,
    ← Density.mass_mul_lex_results (Density.StepList.act_pos _ (Density.isState_zero n).1).1,
    Density.mass_act _ (Density.isState_zero n).1, (Density.isState_zero n).mass, one_mul] at mean
  rw [show (· + 0) = (id : ℕ → ℕ) from rfl, rename_id] at fresh
  rw [first, fresh, value, mean, born, PMF.tsum_map_mul]

end

/-! ## A coin -/

/-- A Hadamard gate on each qubit. -/
@[expose] def hadamards (n : ℕ) : List (Placed n) :=
  (List.finRange n).map fun i => ⟨.h, fun _ => i, Function.injective_of_subsingleton (α := Fin 1) _⟩

/-- A list of `m` bits is the list of the bits of its word. -/
private theorem eq_ofFn_word {m : ℕ} {y : List Bool} (len : y.length = m) :
    y = List.ofFn fun i : Fin m => (Common.word m y).getLsbD i :=
  List.ext_getElem (by simpa) fun i hi _ => by simp [Common.word, hi]

theorem born_hadamards : (born (hadamards n) (List.finRange n)).map (Common.word n) = .uniformOfFintype _ := by
  have op (l : List (Fin n)) : circuitOperator (l.map fun i => (⟨.h, fun _ => i,
      Function.injective_of_subsingleton (α := Fin 1) _⟩ : Placed n)) =
      (gatesOp (l.map .h)).submatrix (bitsEquiv _) (bitsEquiv _) := by
    rw [Elem.circuitOp_eq_gatesOp, List.flatMap_map, List.map_eq_flatMap]
    rfl
  have weight (z : BitVec n) : ‖(circuitOperator (hadamards n) *ᵥ Ket.zero n) z‖ ^ 2 = (2 ^ n : ℝ)⁻¹ := by
    have := gatesOp_h (List.nodup_finRange n) (ψ := Ket.ket fun _ => false)
      (fun y i _ h => Pi.single_eq_of_ne (by rintro rfl; cases h) _) (bitsEquiv _ z)
    rw [hadamards, op, mulVec_single_one]
    rw [Ket.ket, mulVec_single_one] at this
    simp only [col_apply, submatrix_apply, show bitsEquiv _ (0 : BitVec n) = fun _ => false from
      funext fun _ => BitVec.getElem_zero ..] at this ⊢
    simp [this, pow_right_comm _ n]
  have unit : nsq (Ket.zero n) = 1 := nsq_pi_single _
  obtain ⟨-, -, state⟩ := worth_applying (K := emptyLaw) (x := []) (t := .done ()) (f := 0) (hadamards n)
    (unit ▸ one_ne_zero)
  have back (z : BitVec n) : Common.word n ((List.finRange n).map (bitsEquiv _ z)) = z := by
    simpa [Common.word] using z.ofFnLE_getElem
  have pos := (Density.StepList.act_pos ((hadamards n).map .gate) (Density.isState_zero n).1).1
  ext a
  have mean := Density.mass_mul_lex pos (List.finRange n) fun y => if a = Common.word n y then 1 else 0
  rw [Density.mass_act _ (Density.isState_zero n).1, (Density.isState_zero n).mass, one_mul, ← proj_single,
    state] at mean
  simp only [back, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, proj,
    vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    weight] at mean
  rw [PMF.map_apply, born, ← proj_single, state]
  refine (tsum_congr fun y => by congr).trans (mean.trans ?_)
  simp [ENNReal.ofReal_inv_of_pos]

/-! ## The events -/

/-- What is done to the qubits, if the outcomes are `y`. -/
@[expose] def acts (l : List (Placed n)) (out : List (Fin n)) (y : List Bool) : List QAct :=
  .fresh 0 n :: l.map (fun g => .gate g.gate fun j => g.qubit j) ++ List.zipWith (fun i => .read i.1) out y ++ [.free n]

theorem path_trial {ar : Arity Ω Empty} (pos : 0 < n) {l : List (Placed n)} {out : List (Fin n)}
    {k : List Bool → Comp (Rec ar) β} {p b} (path : ((trial l out).bind k).Path p b) :
    ∃ y p', y.length = out.length ∧ (k y).Path p' b ∧ eventsOf 0 p = (acts l out y).map .act ++ eventsOf 0 p' := by
  have reads (out : List (Fin n)) {γ : Type} {k : List Bool → Comp (Rec ar) γ} {p b}
      (path : ((reading out).bind k).Path p b) : ∃ y p', y.length = out.length ∧ (k y).Path p' b ∧ eventsOf n p =
        (List.zipWith (fun i => QAct.read i.1) out y).map .act ++ eventsOf n p' := by
    induction out generalizing k p with
    | nil => exact ⟨[], p, rfl, path, rfl⟩
    | cons i out ih =>
      obtain ⟨c, p, rfl, rest⟩ := path_ask.1 path
      obtain ⟨y, p', len, rest, events⟩ := ih (ITree.bind_map .. ▸ rest)
      exact ⟨c :: y, p', congrArg _ len, rest, congrArg _ events⟩
  have gates (l : List (Placed n)) {γ δ : Type} {t : Comp (Rec ar) γ} {k : γ → Comp (Rec ar) δ} {p b}
      (path : ((applying t l).bind k).Path p b) : ∃ p', (t.bind k).Path p' b ∧ eventsOf n p =
        (l.map fun g => QAct.gate g.gate fun j => g.qubit j).map .act ++ eventsOf n p' := by
    induction l generalizing p with
    | nil => exact ⟨p, path, rfl⟩
    | cons g l ih =>
      obtain ⟨_, p, rfl, rest⟩ := path_ask.1 path
      obtain ⟨p', rest, events⟩ := ih rest
      exact ⟨p', rest, congrArg _ events⟩
  simp only [trial, withQubits, Comp.alloc, Comp.free, ite_eq_right pos.ne', ITree.bind_assoc, ask_bind, done_bind]
    at path
  obtain ⟨_, _, rfl, rest⟩ := path_ask.1 path
  obtain ⟨_, rest, applied⟩ := gates l rest
  obtain ⟨y, _, len, rest, measured⟩ := reads out rest
  obtain ⟨_, p', rfl, last⟩ := path_ask.1 rest
  exact ⟨y, p', len, last, by simp [eventsOf, eventOf, acts, applied, measured]⟩

/-! ## A handler that answers by circuits -/

section
variable {W U : ℕ} {σ : Type} (gates : BitVec W → List (Placed n)) (reads : BitVec W → List (Fin n))

/-- The answer that holds the first `U` outcomes. -/
@[expose] def answerOf (W U : ℕ) (y : List Bool) : BitVec W := Common.word W (y.take U)

variable (U) in
/-- The oracle that runs the circuit of the query. -/
@[expose] noncomputable def kernel : AnswerLaw W := fun _ q => (born (gates q) (reads q)).map (answerOf W U)

variable (U) in
/-- How an event is carried out: a record is passed on, a coin is tossed, the circuit of a query is run. -/
@[expose] def Performed : QL.Event (oracleAndCoin W) → List (QL.Event .empty) → Prop
  | .note x, l => l = [.note x]
  | .call ⟨none, _, x⟩,
    l => l = (acts (hadamards 64) (List.finRange 64) (List.ofFn fun i : Fin 64 => x.getLsbD i)).map .act
  | .call ⟨some none, q, x⟩, l => ∃ y, y.length = (reads q).length ∧ x = answerOf W U y ∧
      l = (acts (gates q) (reads q) y).map .act
  | _, _ => False

variable (U) in
/-- In the states `Inv`, records are passed on, and coins and answers come from circuits on new qubits. -/
structure Serves (H : Handler (Rec (oracleAndCoin W)) (Rec .empty) σ) (Inv : σ → Prop) : Prop where
  note : ∀ q s, Inv s → ∃ s' : BitVec 0 → σ, (∀ a, Inv (s' a)) ∧
    H.call none q s = .ask (.call none) q fun a => .done (a, s' a)
  coin : ∀ q s, Inv s → ∃ s' : List Bool → σ, (∀ y, Inv (s' y)) ∧
    H.call (some none) q s = (trial (hadamards 64) (List.finRange 64)).map fun y => (Common.word 64 y, s' y)
  ask : ∀ q s, Inv s → ∃ s' : List Bool → σ, (∀ y, Inv (s' y)) ∧
    H.call (some (some none)) q s = (trial (gates q) (reads q)).map fun y => (answerOf W U y, s' y)

variable {gates reads} {H : Handler (Rec (oracleAndCoin W)) (Rec .empty) σ} {Inv : σ → Prop}
  (h : Serves U gates reads H Inv) {t : Comp (Rec (oracleAndCoin W)) α} (ht : t.Classical) {s : σ} (hs : Inv s)

private theorem mute_trial (l : List (Placed n)) (out : List (Fin n)) :
    mute (ar := .empty) (trial l out) = trial l out := by
  have reads : mute (ar := .empty) (reading out) = reading out := by
    induction out <;> simp [reading, mute, mute_map, *]
  have gates : mute (ar := .empty) (applying (reading out) l) = applying (reading out) l := by
    induction l <;> simp [applying, mute, *]
  simp only [trial, withQubits, Comp.alloc, Comp.free]
  split <;> simp [mute, mute_bind, gates]

include h ht hs

/-- The host returns what the guest returns with the oracle that runs the circuits. -/
theorem Serves.worth_eq (f : α → ℝ≥0∞) (x) (ψ : Ket 0) :
    worth emptyLaw (mute (simulate H 0 t s)) (fun r _ => f r.1) [] ψ =
      worth (kernel U gates reads).law (mute t) (fun a _ => f a) x ψ := by
  induction t generalizing x s with
  | done a => rfl
  | ask e q k ih =>
    rcases e with (_ | _ | _ | _ | _) | o | o | _ | _ | _ | _ | _
    · obtain ⟨s', inv, e⟩ := h.note q s hs
      rw [simulate_call, e]
      exact ih _ (ht _) (inv _) x
    · obtain ⟨s', inv, e⟩ := h.coin q s hs
      rw [simulate_call, e, ITree.bind_map, mute_bind, mute_trial,
        worth_trial _ _ _ _ transcript_empty, mute, worth_call, ← tsum_fintype (L := .unconditional _)]
      simp only [AnswerLaw.law, OracleLaw.withCoin, ← born_hadamards, PMF.tsum_map_mul]
      exact tsum_congr fun y => congrArg _ (ih _ (ht _) (inv y) _)
    · obtain ⟨s', inv, e⟩ := h.ask q s hs
      rw [simulate_call, e, ITree.bind_map, mute_bind, mute_trial,
        worth_trial _ _ _ _ transcript_empty, mute, worth_call, ← tsum_fintype (L := .unconditional _)]
      simp only [AnswerLaw.law, OracleLaw.withCoin, kernel, PMF.tsum_map_mul]
      exact tsum_congr fun y => congrArg _ (ih _ (ht _) (inv y) _)
    all_goals first | exact o.elim | exact ht.elim | rfl

/-- A path of the host carries out the events of a path of the guest. -/
theorem Serves.exists_path (pos : 0 < n) {p' r} (path : (simulate H 0 t s).Path p' r) :
    ∃ p, t.Path p r.1 ∧ Grouped (Performed U gates reads) (eventsOf 0 p) (eventsOf 0 p') := by
  induction t generalizing s p' with
  | done a => cases path; exact ⟨[], .done _, .nil⟩
  | ask e q k ih =>
    rcases e with (_ | _ | _ | _ | _) | o | o | _ | _ | _ | _ | _
    · obtain ⟨s', inv, e⟩ := h.note q s hs
      rw [simulate_call, e] at path
      obtain ⟨a, p', rfl, rest⟩ := path_ask.1 path
      obtain rfl : a = 0 := Subsingleton.elim (α := BitVec 0) ..
      obtain ⟨p, run, same⟩ := ih _ (ht _) (inv _) rest
      exact ⟨_, .ask _ run, same.cons (u := [_]) rfl⟩
    · obtain ⟨s', inv, e⟩ := h.coin q s hs
      rw [simulate_call, e, ITree.bind_map] at path
      obtain ⟨y, p', len, rest, events⟩ := path_trial (by decide) path
      obtain ⟨p, run, same⟩ := ih _ (ht _) (inv y) rest
      refine ⟨_, .ask _ run, events ▸ same.cons (congrArg (fun y => (acts _ _ y).map QL.Event.act) ?_)⟩
      exact eq_ofFn_word (len.trans List.length_finRange)
    · obtain ⟨s', inv, e⟩ := h.ask q s hs
      rw [simulate_call, e, ITree.bind_map] at path
      obtain ⟨y, p', len, rest, events⟩ := path_trial pos path
      obtain ⟨p, run, same⟩ := ih _ (ht _) (inv y) rest
      exact ⟨_, .ask _ run, events ▸ same.cons ⟨y, len, rfl, rfl⟩⟩
    all_goals first | exact o.elim | exact ht.elim | exact (not_path_abort path).elim

end

end QL.Play
