/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Universal.Control
public import QL.Quantum.Listing.Universal.Visible
import QL.Quantum.Ops.Calls.Chain
import Batteries.Data.BitVec.Lemmas
public import QL.Quantum.Texts.Calls.Serves
import QL.Quantum.Uniform.Holes.Fresh
import QL.Quantum.Stages.Rules.Numbered

/-! # Jobs with coherent calls as lists of operations of the universal circuit -/

public section

namespace QL

open Matrix Function Crypto Staged Hole Alg

/-! ## The box on the basis states of the text -/

open Classical in
private theorem Plug.Good.isUnitary_text {𝓑 : Plug} {a o : ℕ} [Fintype 𝓑.T] (good : 𝓑.Good a o) (x : Fin a → Bool) :
    Ket.IsUnitary (𝓑.text (o := o) x).mat :=
  have inj : Injective (Prod.map (id : (Fin o → Bool) → _) 𝓑.emb) := injective_id.prodMap 𝓑.emb.injective
  (good.embeds false x).isometry inj inj ((𝓑.box a o).unitary x)

open Classical in
/-- The box on the basis states of the text, with the second subroutine if `two` holds. -/
@[expose, reducible] noncomputable def Plug.inner {𝓑 : Plug} {a o : ℕ} (good : 𝓑.Good a o) (two : Bool := false) :
    HBox a o where
  W := 𝓑.T
  fin := .ofInjective _ 𝓑.emb.injective
  zero := 𝓑.blank
  V x := (𝓑.text x).mat
  unitary := by exact @Good.isUnitary_text _ _ _ (.ofInjective _ 𝓑.emb.injective) good
  adv := Ket.ket 𝓑.blank
  nsq_adv := @Ket.nsq_ket _ (.ofInjective _ 𝓑.emb.injective) _ _
  env := 𝓑.env
  alt x := ⟨(bif two then 𝓑.text₂ x else 𝓑.text x).mat, by
    let _ : Fintype 𝓑.T := .ofInjective _ 𝓑.emb.injective
    cases two
    exacts [good.isUnitary_text x, good.flip.isUnitary_text x]⟩

namespace Universal

open scoped ENNReal

open Ket in
/-- The state after the operations of the job, if each register starts in the state `φ`. -/
@[expose] noncomputable def Job.final {a o n : ℕ} (𝓢 : Given a o) (φ : 𝓢.W → ℂ) (J : Job a o n) : Block 𝓢 n → ℂ :=
  J.ops.foldl (fun ψ g => g.run 𝓢 ψ) (tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => φ))

/-- The bits that are read if the qubits hold `x`. -/
@[expose] def Job.bits {a o n : ℕ} (J : Job a o n) (x : Fin n → Bool) : List Bool := (List.ofFn x).take J.w

section
variable {a o B : ℕ} (β : HBox a o) (C : (Fin a → Bool) → Staged ((Fin o → Bool) × β.W) ((Fin o → Bool) × β.W))
  (U : Option ((Fin a → Bool) → Staged ((Fin o → Bool) × β.W) ((Fin o → Bool) × β.W)))

/-- The circuits `C` and `U` on the register of the box. -/
abbrev sock : Given a o := ⟨⟨β.W, β.zero, C⟩, U⟩

/-- `U` is the second subroutine of the box, if that differs from the first (`k`). -/
@[expose] def Seconds (k : Bool) : Prop :=
  bif k then ∃ C ∈ U, ∀ x, (C x).mat = (β.alt x).1 else U = none ∧ β.Single

variable (E : HEnv)

/-- The operator of a gate that touches no register. -/
@[expose]
noncomputable def matOf (g : HGate (Fin (B + 1)) (Fin (B + 1))) : Matrix (Fin (B + 1) → Bool) (Fin (B + 1) → Bool) ℂ :=
  .of fun y x => g.onWires E (Ket.ket x) y

variable (a o) in
/-- A gate as an operation. -/
@[expose] noncomputable def opOf : HGate (Fin (B + 1)) (Fin (B + 1)) → Op a o (B + 1)
  | .call b ins outs k second => .call second b (ins.getD · 0) (outs.getD · 0) k
  | .zero k t => .zero k t
  | .swap c k k' => .swap c k k'
  | g => .gate (matOf E g)

variable (a o B) in
/-- A job on the work block. -/
@[expose] noncomputable def jobOf (J : HJob) : Job a o (B + 1) :=
  ⟨(J.gates.on (spot B ·) (spot B ·)).unroll.map (opOf a o E), J.w⟩

variable (a o B) in
/-- The control. -/
@[expose] noncomputable def nextOf {Y : Type} (nx : Next holeAns Y) (u : List (List Bool)) : Y ⊕ Job a o (B + 1) :=
  (nx u).map id (jobOf a o B E)

variable {Y : Type} {nx : Next holeAns Y} (c : Hole.Cfg)

theorem flag_opOf (g : Hole.Op B) : flag (g.map id (opOf a o E)) = g.flag := by
  rcases g with _ | _ | _ | _ | _ <;> rfl

private theorem cur_nextOf :
    cur (nextOf a o B E nx) (c.1, c.2.n) = (Hole.cur B nx c).map (Sum.map id (opOf a o E)) := by
  unfold cur Hole.cur nextOf
  rcases nx c.1 with _ | J
  · rfl
  have wait : opOf a o E (idle : HGate (Fin (B + 1)) _) = .gate 1 := congrArg Op.gate (Matrix.ext fun y x => by
    simp [matOf, idle, HGate.onWires, HGate.slot, HGate.flip, flip_idle, Pi.single_apply, one_apply])
  have call g : (flag (.inr (opOf a o E g))).isSome = (HGate.flag (ι := Fin (B + 1)) g).isSome :=
    (congrArg _ (flag_opOf E (.inr g))).trans Option.isSome_map
  simp [jobOf, prog, spaced, ← List.getElem?_map, Function.comp_def, List.map_flatMap, List.flatMap_map, call,
    apply_ite (List.map _), wait]

theorem go_nextOf (σ) :
    go (nextOf a o B E nx) σ (c.1, c.2.n) = (Hole.go B nx σ c).map (Sum.map id (opOf a o E)) := by
  rw [go, cur_nextOf, Hole.go]
  cases Hole.cur B nx c <;> simp [Option.filter, flag_opOf]

theorem rd_nextOf : rd (nextOf a o B E nx) (c.1, c.2.n) = Hole.rd B nx c := by
  rw [rd, cur_nextOf, Hole.rd, nextOf]
  cases nx c.1 <;> simp

theorem nxt_nextOf (σ x) :
    nxt (nextOf a o B E nx) σ (c.1, c.2.n) x = ((Hole.nxt B nx σ c x).1, (Hole.nxt B nx σ c x).2.n) := by
  rw [nxt, rd_nextOf, go_nextOf, Hole.nxt, nextOf, Option.isSome_map]
  split_ifs
  · cases nx c.1 <;> rfl
  all_goals rfl

variable {β C U} {k : Bool} (hC : ∀ x, (C x).mat = β.V x)

theorem act_eq_matOf {g : HGate (Fin (B + 1)) (Fin (B + 1))} (idle : g.regs = []) (ψ p) :
    g.act β ψ p = (matOf β.env g *ᵥ fun y => ψ (y, p.2)) p.1 := by
  have spread : (fun q : (Fin (B + 1) → Bool) × (Fin (B + 1) → β.W) => ψ (q.1, p.2)) =
      ∑ x, ψ (x, p.2) • fun q => Ket.ket x q.1 := funext fun q => by simp [Pi.single_apply]
  rw [HGate.act_eq_onWires idle, ← HGate.act_eq_onWires idle (fun q => ψ (q.1, p.2)) p, spread, map_sum,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun x _ => by rw [map_smul, Pi.smul_apply, HGate.act_eq_onWires idle]; exact mul_comm ..

include hC

theorem dir_sock (b x) : dir (sock β C U) false b x = β.dir b x := by cases b <;> simp [dir, HBox.dir, hC]

theorem dir_second (hU : Seconds β U k) (b x) : dir (sock β C U) true b x = β.flip.dir b x := by
  cases k
  · cases b <;> simp [dir, HBox.dir, hC, hU.1, hU.2 x]
  · obtain ⟨_, rfl, second⟩ := hU
    cases b <;> simp [dir, HBox.dir, second, Option.filter]

theorem isUnitary_dir_sock (hU : bif k then Seconds β U true else U = none) (second x) :
    Ket.IsUnitary (dir (sock β C U) second false x) := by
  cases second
  · exact dir_sock hC false x ▸ β.isUnitary_dir ..
  cases k
  · obtain rfl : U = none := hU
    exact (dir_sock (U := none) hC false x ▸ β.isUnitary_dir .. :)
  · exact dir_second (k := true) hC hU false x ▸ β.flip.isUnitary_dir ..

variable [HMode] [Phase] (second : HMode.two → ∀ b x, dir (sock β C U) true b x = β.flip.dir b x)

include second in
private theorem run_opOf {g : HGate (Fin (B + 1)) (Fin (B + 1))} (wf : g.WF a o) (ψ) :
    (opOf a o β.env g).run (sock β C U) ψ = g.act β ψ := by
  have called (second b ins outs) (k : Fin (B + 1)) (wf : Gate.Ports a o ins outs)
      {V : _ → Matrix _ _ ℂ}
      (hV : ∀ x, dir (sock β C U) second b x = V x) (p) :
      (Op.call second b (ins.getD · 0) (outs.getD · 0) k).run (sock β C U) ψ p = (V (Gate.read a ins p.1) *ᵥ fun u =>
        ψ (Gate.put outs u.1 p.1, update p.2 k u.2)) (Gate.read o outs p.1, p.2 k) := by
    obtain ⟨hi, ho, -, nodup, -⟩ := wf
    obtain ⟨ins, rfl⟩ := List.exists_ofFn hi
    obtain ⟨outs, rfl⟩ := List.exists_ofFn ho
    have listed {k} (f : Fin k → Fin (B + 1)) : (fun i : Fin k => (List.ofFn f).getD i 0) = f := funext fun i => by simp
    rw [listed, listed]
    simp only [Op.run, finsum_eq_sum_of_fintype, hV, Gate.read_ofFn, Gate.put_ofFn (List.nodup_ofFn.1 nodup)]
    rfl
  rcases g with _ | ⟨b, ins, outs, k, _ | _⟩ | _ | _
  case call.false => exact funext fun p => (called _ b ins outs k wf.2 (dir_sock hC b) p).trans (HGate.act_call ..).symm
  case call.true =>
    exact funext fun p => (called _ b ins outs k wf.2 (second (wf.1 rfl).2 b) p).trans
      (HGate.act_call (β := β.flip) ..).symm
  case zero => exact funext fun p => congrArg ψ (by congr!)
  case swap => rfl
  all_goals exact funext fun p => (act_eq_matOf rfl ψ p).symm

open Ket in
include second in
/-- What is read after a job on the work block has the law of the job. -/
theorem sum_final_jobOf {J : HJob} (wf : J.WF a o) (hJ : J.cost ≤ B) (G : List Bool → ℝ≥0∞) :
    ∑ p, ‖(jobOf a o B β.env J).final (sock β C U) β.adv p‖ₑ ^ 2 * G ((jobOf a o B β.env J).bits p.1) =
      ∑' l, J.law β l * G l := by
  have hw : J.w ≤ B := by unfold HJob.cost at hJ; omega
  have hr : J.r ≤ B := by unfold HJob.cost at hJ; omega
  have placed := HCirc.WF.on wf (spot_injective hw) (spot_injective hr)
  have gates (l : List (HGate (Fin (B + 1)) (Fin (B + 1)))) (all : ∀ g ∈ l, g.WF a o) (ψ) :
      (l.map (opOf a o β.env)).foldl (fun ψ g => g.run (sock β C U) ψ) ψ = (HCirc.of l).act β ψ := by
    induction l generalizing ψ with
    | nil => rfl
    | cons g l ih =>
      rw [List.map_cons, List.foldl_cons, HCirc.act_of_cons, run_opOf hC second (all g (by simp)),
        ih fun g hg => all g (by simp [hg])]
  have block : ((J.gates.on (spot B ·) (spot B ·)).law β fun _ => false).map
      (fun x => (List.ofFn x).take J.w) = J.law β := by
    rw [J.law_eq]
    exact HCirc.WF.map_law_on wf (spot_injective hw) (spot_injective hr) β _ List.ofFn fun x =>
      take_ofFn_castLE (by omega) fun i => congrArg x (Fin.ext (min_eq_left (i.2.le.trans hw)).symm)
  rw [Job.final, jobOf, gates _ placed.unroll, HCirc.act_congr β HCirc.unroll_of, ← block, PMF.tsum_map_mul, HCirc.law,
    PMF.tsum_map_mul, tsum_fintype]
  simp [born, placed.nsq_start, ENNReal.ofReal_pow, ← HCirc.start.eq_1, Job.bits]

end

/-- The operations as linear maps. -/
private noncomputable def linear {a o n : ℕ} (𝓢 : Given a o) [Fintype 𝓢.W] (g : Op a o n) :
    (Block 𝓢 n → ℂ) →ₗ[ℂ] Block 𝓢 n → ℂ :=
  ⟨⟨g.run 𝓢, fun _ _ => funext fun _ => by
    cases g <;> simp [Op.run, finsum_eq_sum_of_fintype, mul_add, Finset.sum_add_distrib]⟩, fun _ _ => funext fun _ => by
    cases g <;> simp [Op.run, finsum_eq_sum_of_fintype, Finset.mul_sum, mul_left_comm]⟩

theorem Op.isLinear_run {a o n : ℕ} (𝓢 : Given a o) [Fintype 𝓢.W] (g : Op a o n) : IsLinearMap ℂ (g.run 𝓢) :=
  (linear 𝓢 g).isLinear

/-- What the operations do as linear maps they do as trusted operations. -/
private theorem compiles_hardware {a o n : ℕ} {𝓢 : Given a o} [Fintype 𝓢.W] {X : Type} {A B : X → Type}
    {D : ∀ x, Staged (A x) (B x)} {l lay lay'}
    (h : Compiles ((Acts.numbered (linear 𝓢) fun y => .ofFnLE y.1).hardware Unit False) l D lay lay') :
    Compiles (hardware 𝓢 n) l D (fun a => (lay a).map (·.2)) fun b => (lay' b).map (·.2) :=
  open Classical in Acts.compiles_inOrder h

section
variable {a o B : ℕ} {β : HBox a o} {C : (Fin a → Bool) → Staged ((Fin o → Bool) × β.W) ((Fin o → Bool) × β.W)}
  (hC : ∀ x, (C x).mat = β.V x)
include hC

private theorem fused_sock : fused ⟨β.W, β.zero, C⟩ = (Plug.single β).socket a o :=
  congrArg (Socket.mk _ _)
    (funext fun x => congrArg (fun U => named 0 (step U)) ((hC x).trans (Plug.widen_self β x).symm))

/-- The job on the work block carries out the same circuit. -/
theorem runs [HMode] [Phase] {J : HJob} {Y : Type} {out : List Bool → Y} {R : Trial Y}
    (h : J.Tries (.single β) a o out R) (wf : J.WF a o) (le : J.w ≤ B) (le' : J.r ≤ B)
    {U k} (hU : Seconds β U k) : (jobOf a o B β.env J).Runs (sock β C U) out R := by
  obtain ⟨lay, carries, reads⟩ := h
  have hw : Injective fun i : Fin J.w => spot B i := spot_injective le
  have hr : Injective fun i : Fin J.r => spot B i := spot_injective le'
  let v (p : (Fin J.w → Bool) × (Fin J.r → β.W)) : Block (sock β C U) (B + 1) :=
    (Function.extend (fun i : Fin J.w => spot B i) p.1 fun _ => false,
      Function.extend (fun i : Fin J.r => spot B i) p.2 fun _ => β.zero)
  let O := Acts.numbered (linear (n := B + 1) (sock β C U)) fun y => .ofFnLE y.1
  have bit y i : O.bit y i = y.1 i := BitVec.getElem_ofFnLE ..
  let f (g : HGate (Fin J.w) (Fin J.r)) := [opOf a o β.env (g.map (fun i => spot B i.1) fun i => spot B i.1)]
  have placed g (hg : g ∈ J.gates.unroll) : ((HCirc.of [g]).on (fun i => spot B i.1) fun i => spot B i.1).WF a o :=
    HCirc.WF.on (HCirc.all_of.2 (List.forall_mem_singleton.2 (wf.unroll g hg))) hw hr
  have run g (hg : g ∈ J.gates.unroll) ψ : O.run (f g) ψ =
      ((HCirc.of [g]).on (fun i => spot B i.1) fun i => spot B i.1).act β ψ :=
    (run_opOf hC (fun _ => dir_second hC hU) ((placed g hg).unroll _ (by simp [HCirc.unroll_on])) ψ).trans
      (by simp [HCirc.act, HCirc.unroll_on])
  have pull g (hg : g ∈ J.gates.unroll) χ : O.run (f g) χ ∘ v = g.act β (χ ∘ v) := by
    have pull := HCirc.pulls_on (β := β) (C := .of [g]) hw hr (fun _ => false) (fun _ => β.zero) χ
    rw [← run g hg] at pull
    simpa [HCirc.act] using! pull
  have iso g (hg : g ∈ J.gates.unroll) χ :
      Quantum.nsq (O.run (f g) χ) = Quantum.nsq χ := run g hg χ ▸ (placed g hg).nsq_act χ
  have keeps : Lined.Keeps fun i : Fin J.w => spot B i.1 :=
    .of fun d i j (step : j.1 = i.1 + d) => show min j.1 B = min i.1 B + d by omega
  have compiled := compiles_hardware (carries.of_single wf (O' := O)
    (f := f) (v := v) (wire := fun i => spot B i.1)
    ((extend_injective hw _).prodMap (extend_injective hr _)) pull iso hw
    (fun y i => (bit ..).trans (hw.extend_apply y.1 (fun _ => false) i)) (fun _ row => row.map keeps)
    (fun j off y y' _ => by simp only [bit, v, extend_apply' _ _ _ off])
    fun _ _ _ => trivial)
  have zero : v (fun _ => false, fun _ => β.zero) = (fun _ => false, fun _ => β.zero) := by simp [v]
  have ops : J.gates.unroll.flatMap f = (jobOf a o B β.env J).ops := by
    simp [jobOf, f, HCirc.unroll_on, Function.comp_def, ← List.map_eq_flatMap]
  rw [ops] at compiled
  have starts := (congrArg (fun z => Compiles _ _ _ (fun _ => some z) _) zero).mp compiled
  refine ⟨List.forall_mem_map.2 fun g hg ψ => ?_, _, starts, fun t _ hy => ?_⟩
  · have placed := (HCirc.WF.on wf hw hr).unroll g hg
    have kept := HCirc.WF.nsq_act (C := .of [g]) (HCirc.all_of.2 (List.forall_mem_singleton.2 placed)) (β := β) ψ
    simpa [run_opOf hC (fun _ => dir_second hC hU) placed, finsum_eq_sum_of_fintype, HCirc.act, Quantum.nsq] using kept
  obtain ⟨_, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨y, lies, rfl⟩ := Option.map_eq_some_iff.1 hy'
  refine .trans (congrArg out (List.ext_getElem (by simp [jobOf]; omega) fun i _ hi => ?_)) (reads t y lies)
  have lt : i < J.w := by simpa using hi
  have place (h) : (⟨i, h⟩ : Fin (B + 1)) = spot B (⟨i, lt⟩ : Fin J.w) :=
    Fin.ext (min_eq_left (Nat.le_of_lt_succ h)).symm
  simp only [List.getElem_take, List.getElem_ofFn, v, place]
  exact hw.extend_apply _ _ ⟨i, lt⟩

end

/-- The copy acts on the further qubits and the further register. -/
theorem copy_mulVec {a o n : ℕ} (𝓢 : Given a o) [Fintype 𝓢.W] (input : (Fin n → Bool) → Fin a → Bool) (σ Φ p) :
    ((copy 𝓢 input σ).mat *ᵥ Φ) p = σ.elim (Φ p) fun k => ∑ u : (Fin o → Bool) × 𝓢.W,
      dir 𝓢 k.1 k.2 (input p.1.1) (p.1.2, p.2 (.last n)) u * Φ ((p.1.1, u.1), update p.2 (.last n) u.2) := by
  classical
  obtain _ | ⟨k, b⟩ := σ
  · simp [copy, mulVec, dotProduct, funMatrix_apply, one_apply, ← ite_and, and_comm, ← Prod.ext_iff]
  have moved (u : Fin 1 → 𝓢.W) : Function.extend (fun _ : Fin 1 => Fin.last n) u p.2 =
      update p.2 (Fin.last _) (u 0) := funext fun k => by
    by_cases hk : k = Fin.last _
    · rw [hk, update_self, (injective_of_subsingleton _).extend_apply (a := 0)]
    · rw [update_of_ne hk, extend_apply' _ _ _ fun ⟨_, e⟩ => hk e.symm]
  rw [copy, Option.elim_some, mat_onRegs, mat_guided]
  refine (Hole.onRegs_mulVec (e := fun _ : Fin 1 => Fin.last n) (injective_of_subsingleton _) ..).trans ?_
  cases b <;> simp [Hole.ctl, Ket.ctl, mulVec, dotProduct, Fintype.sum_prod_type, atReg, dir, moved,
    ← (Equiv.funUnique (Fin 1) 𝓢.W).symm.sum_comp]

/-- The jobs of `T` carry out the circuits of a script with `P`. -/
@[expose]
def SpellsAt {a o : ℕ} (𝓢 : Given a o) (E : HEnv) {Y : Type} (P : Script Y → Prop) (T : Alg holeSig Y) : Prop :=
  ∃ s out, P s ∧ ∀ B l y, (∀ e ∈ l, ∀ c ∈ e.getLeft?, HJob.cost c.1 ≤ B) → T.Shown (.aloud holeAns) l (some y) →
    s.text.Shown (seen 𝓢 s out) (l.map (Sum.map (fun e => (jobOf a o B E e.1, e.2)) id)) (some y)

/-- `SpellsAt` for a printed algorithm with one given circuit. -/
@[expose] def Spells (𝓑 : Plug) (a o : ℕ) {Y : Type} (P : Printed Y) (T : Alg holeSig Y) (any : Prop := True) : Prop :=
  ∀ 𝓡, Given.Admits ⟨𝓑.socket a o, none⟩ any 𝓡 → SpellsAt 𝓡 𝓑.env (P (fused 𝓡.toSocket)) T

/-- The circuits `𝓡` are those of a box without advice among the foreign gates `E`, with a second subroutine if `k`
holds. -/
@[expose] def Boxed {a o : ℕ} (𝓡 : Given a o) (E : HEnv) (k : Bool) : Prop := ∃ (β : HBox a o) (C U : _),
  𝓡 = sock β C U ∧ (∀ x, (C x).mat = β.V x) ∧ Seconds β U k ∧ β.Plain ∧ β.env = E

theorem Given.Admits.boxed {a o : ℕ} {𝓢 𝓡 : Given a o} {any E k} (h : 𝓢.Admits any 𝓡) (own : Boxed 𝓢 E k) :
    Boxed 𝓡 E k := by
  obtain rfl | ⟨-, same, _, _, unitary⟩ := h
  · exact own
  obtain ⟨_, _, _, rfl, -, second, -⟩ := own
  obtain ⟨⟨W, zero, C⟩, U⟩ := 𝓡
  refine ⟨⟨W, zero, _, unitary false, Ket.ket zero, Ket.nsq_ket _, E, fun x => ⟨_, unitary true x⟩⟩, C, U, rfl,
    fun _ => by simp [dir], ?_, rfl, rfl⟩
  cases k
  · obtain rfl : U = none := by simpa [second.1] using same
    exact ⟨rfl, fun _ => rfl⟩
  · obtain ⟨_, rfl, -⟩ := second
    cases U
    exacts [(nomatch same), ⟨_, rfl, fun _ => rfl⟩]

theorem boxed_socket {a o : ℕ} {𝓑 : Plug} (good : 𝓑.Good a o) : Boxed ⟨𝓑.socket a o, none⟩ 𝓑.env false :=
  ⟨Plug.inner good, _, _, rfl, fun _ => rfl, ⟨rfl, fun _ => rfl⟩, rfl, rfl⟩

/-- The texts of the subroutines. -/
@[expose] noncomputable def given (a o : ℕ) (𝓑 : Plug) (k : Bool) : Given a o :=
  ⟨𝓑.socket a o, bif k then some 𝓑.text₂ else none⟩

theorem seconds_inner {a o : ℕ} {𝓑 : Plug} (good : 𝓑.Good a o) (k : Bool) :
    Seconds (Plug.inner good k) (given a o 𝓑 k).second k := by
  cases k
  exacts [⟨rfl, fun _ => rfl⟩, ⟨_, rfl, fun _ => rfl⟩]

/-- The algorithm is taken with the given circuit as one step. -/
theorem _root_.QL.Follows.fused [HMode] [Phase] [Among] {a o : ℕ} {Y : Type} {P : Printed Y} {T : Alg holeSig Y}
    (h : Follows a o P T) {β : HBox a o} (plain : β.Plain) {C} (hC : ∀ x, (C x).mat = β.V x)
    (env : Among.ok β.env := by trivial) :
    FollowsAt a o P T (.single β) (fused ⟨β.W, β.zero, C⟩) := fused_sock hC ▸ h _ (Plug.ready_single plain env)

theorem _root_.QL.Server.Serves.spellsAt [HMode] [Phase] {a o : ℕ} {Y : Type} {P : Script Y → Prop} {T : Alg holeSig Y}
    {s : Script Y} {V : Server s.S} {β : HBox a o} {C U k} (hC : ∀ x, (C x).mat = β.V x) (hU : Seconds β U k)
    (printed : P s) (serves : V.Serves a o (.single β) s.circuit s.text T) : SpellsAt (sock β C U) β.env P T := by
  refine ⟨s, V.out, printed, fun B h y cheap run => Alg.Shown.image (fun q l y cheap call => ?_)
    (fun _ _ _ => by exact Or.imp (And.imp_left (congrArg _)) (congrArg _)) cheap
    (serves.shows _ _ Display.answers_aloud ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩ _ _ run)⟩
  obtain ⟨tries, run⟩ := call
  obtain ⟨b, ⟨-, ⟨⟩⟩ | ⟨_, rfl, -, same⟩, rfl⟩ := shown_map.1 run
  obtain rfl := same _ rfl
  have le : 2 * (V.job q).w + (V.job q).r + _ ≤ B := cheap _ (.head _) _ rfl
  exact .inr ⟨_, b, rfl, runs hC tries.2 tries.1 (by omega) (by omega) hU, fun _ e => (Option.some.inj e).symm⟩

theorem _root_.QL.Follows.spells [HMode] [Phase] [Among] {a o : ℕ} {Y : Type} {P : Printed Y} {T : Alg holeSig Y}
    (h : Follows a o P T) {𝓑 : Plug} (good : 𝓑.Good a o) : Spells 𝓑 a o P T := by
  intro 𝓡 admitted
  obtain ⟨β, C, U, rfl, hC, hU, plain, env⟩ := admitted.boxed (boxed_socket good.any)
  obtain ⟨s, V, printed, serves⟩ := h.fused plain hC (env ▸ good.env)
  exact env ▸ serves.spellsAt hC hU printed

/-- The control carries out the script. -/
theorem plays [HMode] [Phase] {a o B : ℕ} {𝓢 : Given a o} {E : HEnv} {Y : Type} {w : Cryptography.Text holeSig Y}
    {T : Alg holeSig Y} (unrolls : w.Unrolls holeAns T) (meek : Meek a o B (w.control holeAns)) {P : Script Y → Prop}
    (spells : SpellsAt 𝓢 E P T) : ∃ s, P s ∧ Plays 𝓢 (nextOf a o B E (w.control holeAns)) w.marks s := by
  obtain ⟨s, out, printed, shows⟩ := spells
  let φ (e : HJob × List Bool) := (jobOf a o B E e.1, e.2)
  have history (l : List (Job a o (B + 1) × List Bool)) : (∀ i (h : i < l.length), nextOf a o B E (w.control holeAns)
      ((l.map Prod.snd).take i) = .inr l[i].1 ∧ l[i].2.length = min l[i].1.w (B + 1)) →
      (w.control holeAns).Seen (l.map Prod.snd) ∧ (w.called (l.map Prod.snd)).map φ = l ∧
        ∀ e ∈ w.called (l.map Prod.snd), e.1.cost ≤ B := by
    induction l using List.reverseRecOn with
    | nil => exact fun _ => ⟨.nil, by simp [Cryptography.Process.called_nil]⟩
    | append_singleton l e ih =>
      intro asked
      obtain ⟨seen, same, cheap⟩ := ih fun i hi => by
        simpa [List.take_append_of_le_length, hi.le, List.getElem_append_left hi] using asked i (by simp; omega)
      obtain ⟨job, len⟩ := asked l.length (by simp)
      simp only [List.map_append, List.getElem_concat_length, List.take_left' (List.length_map _)] at job len
      obtain ⟨J, asks, last⟩ : ∃ J, w.control holeAns (l.map Prod.snd) = .inr J ∧ jobOf a o B E J = e.1 := by
        revert job
        unfold nextOf
        cases w.control holeAns (l.map Prod.snd) <;> simp
      have cost : J.cost ≤ B := (meek.wf _ J seen asks).2
      have narrow : min e.1.w (B + 1) = J.w := by
        have le : 2 * J.w + J.r + _ ≤ B := cost
        exact last ▸ min_eq_left (show J.w ≤ _ by omega)
      rw [List.map_append, List.map_singleton, Cryptography.Process.called_concat asks]
      exact ⟨seen.snoc asks (len.trans narrow), by simp [φ, same, last], List.forall_mem_append.2
        ⟨cheap, List.forall_mem_singleton.2 cost⟩⟩
  refine ⟨s, printed, out, fun l y asked ends => ?_⟩
  obtain ⟨seen, same, cheap⟩ := history l asked
  have halts : (w.control holeAns (l.map Prod.snd)).getLeft? = some y := by
    revert ends
    unfold nextOf
    cases w.control holeAns (l.map Prod.snd) <;> simp
  have left (l : List ((HJob × List Bool) ⊕ BinaryTree)) :
      (l.map (Sum.map φ id)).filterMap Sum.getLeft? = (l.filterMap Sum.getLeft?).map φ := by
    rw [List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun e _ => by cases e <;> rfl
  refine ⟨_, shows B _ y (fun e he c hc => cheap c (List.mem_filterMap.2 ⟨e, he, hc⟩))
    (halts ▸ unrolls.shown seen.called.2), (left _).trans same, fun _ _ e call => ?_⟩
  obtain ⟨l₁, l₂, split, rfl, rfl⟩ := List.map_eq_append_iff.1 e
  have first := Cryptography.Process.log_of_append split fun e he =>
    (Sum.isLeft_map ..).symm.trans (call _ (List.head?_map ▸ Option.mem_map_of_mem _ he))
  rw [left, List.map_map, List.filterMap_map]
  exact (congrArg (List.filterMap Sum.getRight?) first).trans (List.filterMap_congr fun e _ => by cases e <;> rfl)

end Universal

open Common in
/-- An algorithm that runs the box at most `c` times never applies the inverse. -/
theorem Hole.flags_query {I γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [∀ x, Dec (O x)] {a o c : ℕ} {bd : I → ℕ}
    {s : Alg (Ask I O) γ} (calls : (s.subst (query a o bd)).total holeAns HJob.calls ≤ c) {h y}
    (T : (s.subst (query a o bd)).Shown (.aloud holeAns) h y) :
    ((flagsOf h).map (true && ·)).Sublist (.replicate c false) := by
  have once (l) : (Hole.once o l).Asks holeAns (·.gates.flags.count true ≤ 0) :=
    .bind (.ask (by unfold HJob.once; simp [HCirc.flags, HGate.flag, List.filterMap_map, comp_def])) fun _ _ => .pure
  have forward : (s.subst (query a o bd)).Asks holeAns (·.gates.flags.count true ≤ 0) := fun J asked => by
    obtain ⟨_ | x, -, asked⟩ := asked_subst asked
    · obtain ⟨_, -, rfl⟩ := asked_subst (t := QL.toss _) asked
      unfold HJob.ofJob HCirc.small
      simp [HCirc.flags, HGate.flag, comp_def]
    · exact Asks.bind (t := .tick) (fun _ => nofun) (fun _ _ => .bind (.bind (once _) fun _ _ => .pure)
        fun _ _ => .pure) J asked
  have none : ((h.filterMap Sum.getLeft?).map fun e => e.1.gates.flags.count true).sum ≤ 0 := Nat.cast_le.1
    (((T.sum_calls_le _).trans (total_le_events forward)).trans_eq (by simp))
  have len := length_flagsOf h ▸ Nat.cast_le.1 ((T.sum_calls_le HJob.calls).trans calls)
  have zero : (flagsOf h).count true = 0 := by simpa [flagsOf, List.count_flatMap, comp_def] using none
  rw [show (true && ·) = id from rfl, List.map_id, (List.eq_replicate_iff (l := flagsOf h)).2
    ⟨rfl, fun b hb => Bool.eq_false_iff.2 fun e => List.count_eq_zero.1 zero (e ▸ hb)⟩]
  exact (List.replicate_sublist_replicate _).2 len

end QL
