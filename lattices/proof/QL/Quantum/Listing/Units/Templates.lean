/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Units.Single
import QL.Comb.Fun
public import QL.Quantum.Listing.Trusted.Template
import QL.Quantum.Stages.Rules.Numbered

/-! # A job that carries out a circuit does so as a trusted template and as a circuit of the machine -/

public section

namespace QL

open Crypto Matrix Staged Function Ket Common

theorem HJob.le_w_template {G' : Type} [Gates G'] [Spelling G'] (J : HJob) : J.w ≤ (J.template G').qubits :=
  (Nat.le_add_left ..).trans (Nat.le_add_right ..)

variable {a o : ℕ} {Y : Type} {G G' : Type} [Gates G] [Gates G'] [Gates.Matrices G] [Gates.Matrices G']

/-! ## Templates -/

private theorem Plug.list_expand {ι ρ : Type} {𝓑 : Plug} {D : HCirc ι ρ} {spare : List ι} :
    𝓑.list (D.expand spare) = (𝓑.list D).flatMap fun g => (g.1.expand spare).map (·, g.2) := by
  rw [list, list, HCirc.unroll_expand, List.flatMap_assoc, List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  obtain ⟨γ, rfl⟩ | ⟨-, -, kept⟩ := g.expand_cases
  · simp [micro, HGate.lift, HGate.flag, List.flatMap_map, ← List.map_eq_flatMap]
  · rw [kept, List.flatMap_singleton, micro]
    split <;> simp only [List.flatMap_map, List.flatMap_singleton, kept, List.map_singleton, ← List.map_eq_flatMap]

variable [Gates.Lawful G] [mode : HMode] {J : HJob} {out : List Bool → Y} {R : Trial Y}

/-- Each gate of a well-formed template is a well-formed template. -/
theorem HCirc.WF.of_mem [Phase] {ι ρ : Type} {D : HCirc ι ρ} (wf : D.WF a o) {g} (hg : g ∈ D.unroll) :
    (HCirc.of [g]).WF a o := HCirc.all_of.2 (List.forall_mem_singleton.2 (wf.unroll g hg))

section
variable [Phase] [Spelling G'] {E : HEnv} [Spelling.Sound G' E] [Hosts G']
  {C : Common.QuantumCircuit G} {X : Type} {A B : X → Type} {D : ∀ x, Staged (A x) (B x)} {hC : C.WellFormed}
  {φ : C.Advice}

/-- The steps `f g`, which act by the matrices `mat`, do what the elementary gate `g` does. -/
@[expose] def HBox.Writes (β : HBox a o) {w r : ℕ} {S : Type}
    (mat : S → Matrix (BitVec w × (Fin r → β.W)) (BitVec w × (Fin r → β.W)) ℂ) (f : HGate (Fin w) (Fin r) → List S) :
    Prop := ∀ g, g.WF a o → g.Elem → ∀ χ p, (f g).foldl (fun ψ s => mat s *ᵥ ψ) χ (toBV p.1, p.2) =
      g.act β (fun q => χ (toBV q.1, q.2)) p

theorem Common.QuantumCircuit.writes_steps {w r : ℕ} :
    (C.box hC φ E).Writes (fun s : Template.Step w r G' => s.matrix C) HGate.steps := by
  intro g wf elem χ p
  let β := C.box hC φ E
  let one : HJob := ⟨w, r, .of [g]⟩
  have wf' : one.WF C.inputQubits C.outputQubits := HCirc.all_of.2 (List.forall_mem_singleton.2 wf)
  have steps : (one.written G').steps = g.steps := by simp [HJob.steps_written, one]
  have gates : (one.written G').job.gates.act β = g.act β :=
    HJob.act_job_written wf' (HCirc.all_of.2 (List.forall_mem_singleton.2 elem)) rfl fun _ => rfl
  have again := (wf'.written (G := G')).job_in .refl ((em _).imp_right wf'.plain_written)
  have run := congrFun (Template.act_steps hC φ (HCirc.all_of.1 again) fun q => χ (toBV q.1, q.2))
    (toBV p.1, p.2)
  have start : (fun q : BitVec w × (Fin r → BitVec C.otherQubits) => χ (toBV (q.1[·]), q.2)) = χ :=
    funext fun q => congrArg (χ ⟨·, q.2⟩) ((bitsEquiv w).left_inv q.1)
  simp only [Fin.getElem_fin, getElem_toBV] at run
  exact steps ▸ (congrFun (congrArg (List.foldl _ · _) start) _).symm.trans
    (run.symm.trans (congrFun (LinearMap.congr_fun gates _) _))

/-- A job with elementary gates as a list of steps. -/
private theorem Plug.Carries.inOrder {β : HBox a o} {S : Type} {mat} {f : _ → List S} (writes : β.Writes mat f)
    {lay lay'} (h : (single β).Carries (Θ := Unit) a o False J.gates D lay lay') (wf : J.WF a o)
    (elem : J.gates.All HGate.Elem) :
    Compiles (.inOrder (fun s ψ => mat s *ᵥ ψ) (·.1)) (J.gates.unroll.flatMap f) D
      (fun u => (lay u).map fun y => (toBV y.2.1, y.2.2))
      fun u => (lay' u).map fun y => (toBV y.2.1, y.2.2) := by
  let O : Acts S (BitVec J.w × (Fin J.r → β.W)) (Fin J.w) :=
    .numbered (fun s => (mat s).mulVecLin) (·.1)
  let e : (Fin J.w → Bool) × (Fin J.r → β.W) ≃ BitVec J.w × (Fin J.r → β.W) :=
    .prodCongr (bitsEquiv _).symm (.refl _)
  have pull g (hg : g ∈ J.gates.unroll) : Pulls (O.run (f g)) e (g.act β) := fun χ => funext fun p =>
    (congrFun (Acts.run_eq_foldl ..) _).trans (writes g (HCirc.All.unroll wf g hg) (elem.unroll g hg) χ p)
  have iso g (hg : g ∈ J.gates.unroll) χ : Quantum.nsq (O.run (f g) χ) = Quantum.nsq χ :=
    calc Quantum.nsq (O.run (f g) χ)
      _ = Quantum.nsq (O.run (f g) χ ∘ e) := (nsq_comp_equiv e _).symm
      _ = Quantum.nsq (g.act β (χ ∘ e)) := congrArg _ (pull g hg χ)
      _ = Quantum.nsq (χ ∘ e) := (HCirc.WF.of_mem wf hg).nsq_act _
      _ = Quantum.nsq χ := nsq_comp_equiv e χ
  have compiled := Acts.compiles_inOrder (h.of_single (O' := O) wf e.injective pull iso injective_id (fun y i =>
    getElem_toBV y.1 i.2)
      (fun _ row => row.map Lined.keeps_id) (fun j off => (off ⟨j, rfl⟩).elim) fun _ _ _ => trivial)
  simpa only [Option.map_map, comp_def, e, Equiv.prodCongr_apply, Equiv.coe_fn_mk, Equiv.coe_refl, Prod.map, id]
    using! compiled

/-- A job with elementary gates in the trusted format. -/
theorem Plug.Carries.written {lay lay'}
    (h : (single (C.box hC φ E)).Carries (Θ := Unit) C.inputQubits C.outputQubits False J.gates D lay lay')
    (wf : J.WF C.inputQubits C.outputQubits) (elem : J.gates.All HGate.Elem) :
    Compiles (Template.hardware G' C J.w J.r) (J.written G').steps D
      (fun u => (lay u).map fun y => (toBV y.2.1, y.2.2))
      fun u => (lay' u).map fun y => (toBV y.2.1, y.2.2) :=
  HJob.steps_written (G := G') ▸ h.inOrder QuantumCircuit.writes_steps wf elem

/-- Each gate is replaced by elementary gates, which may use the further wires `spare`. -/
private theorem Plug.Carries.expand {ι κ ρ Θ : Type} [Fintype ι] [DecidableEq ι] [Lined ι] [Fintype κ] [DecidableEq κ]
    [Lined κ] [Fintype ρ] [DecidableEq ρ] {𝓑 : Plug} {rev : Prop} {D₀ : HCirc ι ρ} {lay lay'}
    (h : 𝓑.Carries (Θ := Θ) a o rev D₀ D lay lay') (wf : D₀.WF a o) {e : ι → κ} (he : Injective e)
    (keeps : Lined.Keeps e) {spare : List κ} (nodup : spare.Nodup) (fresh : ∀ i, e i ∉ spare)
    (room : D₀.anc ≤ spare.length) : 𝓑.Carries a o rev ((D₀.on e id).expand spare) D
      (fun u => (lay u).map (Prod.map id (HCirc.pad e))) fun u => (lay' u).map (Prod.map id (HCirc.pad e)) := by
  let p (g : HGate ι ρ) := ((HCirc.of [g]).on e id).expand spare
  let f (g : HGate ι ρ × ℕ) := ((g.1.map e id).expand spare).map (·, g.2)
  have unroll g : (p g).unroll = (g.map e id).expand spare := by simp [p, HCirc.unroll_expand, HCirc.unroll_on]
  have inj : Injective (HCirc.pad (W := ρ → 𝓑.W) e) := (extend_injective he _).prodMap injective_id
  have wf' g (hg : g ∈ D₀.unroll) : (p g).WF a o :=
    ((wf.of_mem hg).on he injective_id).expand nodup (HCirc.fresh_on fresh _)
  have run (g : HGate ι ρ × ℕ) (hg : g.1 ∈ D₀.unroll) ψ : (𝓑.acts a o _ _).run (f g) (Acts.push (HCirc.pad e) ψ) =
      Acts.push (HCirc.pad e) ((𝓑.acts a o _ _).act g ψ) := by
    have anc : (HCirc.of [g.1]).anc ≤ spare.length := (Nat.max_zero _).trans_le ((HCirc.anc_le_of_mem hg).trans room)
    rw [run_map, ← unroll, HCirc.act_congr _ HCirc.unroll_of]
    exact ((wf.of_mem hg).pulls_expand he nodup fresh anc (𝓑.stage a o g.2)).pushes inj (wf' _ hg).nsq_act
      (wf.of_mem hg).nsq_act ψ
  have pieces : 𝓑.list ((D₀.on e id).expand spare) = (𝓑.list D₀).flatMap f := by
    simp only [list_expand, list_on, List.flatMap_assoc, List.flatMap_singleton, f]
  have sees : (𝓑.acts a o ι ρ).Sees (𝓑.acts a o κ ρ) (fun _ : Unit => HCirc.pad e) (Sum.map e id) := by
    refine .fixed inj (he.sumMap injective_id) ?_ (fun _ row => Lined.Straight.map row (keeps.sumMap id)) ?_
      fun _ _ near => near
    · rintro y (i | k)
      exacts [he.extend_apply y.1 (fun _ => false) i, rfl]
    rintro (w | k) off y y' -
    · have off : ¬∃ i, e i = w := fun ⟨i, same⟩ => off ⟨.inl i, congrArg Sum.inl same⟩
      exact (extend_apply' y.1 (fun _ => false) w off).trans (extend_apply' y'.1 (fun _ => false) w off).symm
    · exact (off ⟨.inr k, rfl⟩).elim
  rw [Carries, pieces]
  refine Compiles.fixed h (.lax sees (fun g hg _ => run g hg) fun _ g hg _ => Acts.Hom.back_of_undo (run g hg)
    (run_adj (List.forall_mem_map.2 fun g' hg' => (wf' _ hg).unroll g' (unroll _ ▸ hg'))).1 fun ψ => ?_)
    fun _ => fst_mem_of_mem_list
  simpa [Acts.adj] using! (run_adj (𝓑 := 𝓑) (List.forall_mem_singleton.2 (wf.unroll _ hg))).2 ψ

variable {a' o' : ℕ} {U : HUnit a' o'}

section
unseal HUnit.expand

/-- The places of the wires of a unit in its template. -/
private def HUnit.spot (U : HUnit a' o') (i : Fin a' ⊕ Fin o' ⊕ Fin U.w) : Fin (a' + o' + (U.w + U.gates.anc)) :=
  Hole.wires _ _ _ (i.map id (Sum.map id (·.castAdd _)))

omit mode [Phase] in
private theorem HUnit.spot_injective : Injective U.spot :=
  (Hole.wires ..).injective.comp (injective_id.sumMap (injective_id.sumMap (Fin.castAdd_injective ..)))

/-- `expand` for a unit on numbered wires; its gates are those of `D₀` on the wires `e`. -/
private theorem Plug.Carries.expand_job {ι : Type} [Fintype ι] [DecidableEq ι] [Lined ι] {D₀ : HCirc ι (Fin U.r)}
    {𝓑 : Plug} {lay lay'} (h : 𝓑.Carries (Θ := Unit) a o False D₀ D lay lay') (wf₀ : D₀.WF a o)
    {e : ι → Fin a' ⊕ Fin o' ⊕ Fin U.w} (he : Injective e) (keeps : Lined.Keeps (U.spot ∘ e))
    (same : U.gates.unroll = D₀.unroll.map (HGate.map e id)) :
    𝓑.Carries (Θ := Unit) a o False U.expand.job.gates D
      (fun u => (lay u).map fun y => (y.1, HCirc.pad (U.spot ∘ e) y.2))
      fun u => (lay' u).map fun y => (y.1, HCirc.pad (U.spot ∘ e) y.2) := by
  let n := U.gates.anc
  let spare := ((List.finRange n).map fun k => (.inr (.inr (k.natAdd _)) : Fin a' ⊕ Fin o' ⊕ Fin (U.w + n))).map
    (Hole.wires ..)
  have fresh i : (U.spot ∘ e) i ∉ spare := fun mem =>
    HUnit.wider_notMem (e i) ((List.mem_map_of_injective (Hole.wires ..).injective).1 mem)
  have room : D₀.anc ≤ spare.length := by
    have moved : (D₀.on e id).anc ≤ U.gates.anc :=
      HCirc.anc_le_of_forall fun g hg => HCirc.anc_le_of_mem (same ▸ HCirc.unroll_on e id ▸ hg)
    simpa [spare, n] using moved
  have unroll : U.expand.job.gates.unroll = ((D₀.on (U.spot ∘ e) id).expand spare).unroll := by
    simp only [HUnit.job, HUnit.expand, HCirc.expand_on, HCirc.unroll_on, HCirc.unroll_expand, same, List.flatMap_map,
      HGate.map_map]
    rfl
  have padded := h.expand wf₀ (U.spot_injective.comp he) keeps (HUnit.nodup_added.map (Hole.wires ..).injective)
    fresh room
  rwa [Carries, list, ← unroll] at padded

/-- The job with elementary gates. -/
theorem HJob.Tries.expand {β : HBox a o} (h : J.Tries (.single β) a o out R) (wf : J.WF a o) :
    J.expand.Tries (.single β) a o (fun l => out (l.take J.w)) R := by
  obtain ⟨lay, carries, reads⟩ := h
  have inj : Injective fun i => (.inr (.inl i) : Fin 0 ⊕ Fin J.w ⊕ Fin 0) := Sum.inr_injective.comp Sum.inl_injective
  have expanded := Plug.Carries.expand_job (U := J.unit) carries wf inj
    (.of fun _ _ _ step => (congrArg (0 + ·) step).trans (Nat.add_assoc ..).symm) (HCirc.unroll_on ..)
  have zero : Function.extend (J.unit.spot ∘ fun i => .inr (.inl i)) (fun _ => false) (fun _ => false) =
      fun _ => false := by simp
  refine ⟨_, (congrArg (fun v => Plug.Carries _ _ _ _ _ _ (fun _ => some ((), v, _)) _) zero).mp expanded,
    fun t _ hy => ?_⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  refine (congrArg out (take_ofFn_castLE J.le_w_expand fun i => ?_)).trans (reads t y hy')
  have place : i.castLE J.le_w_expand = J.unit.spot (.inr (.inl i)) := Fin.ext (Nat.zero_add _).symm
  rw [place]
  exact (J.unit.spot_injective.comp inj).extend_apply y.2.1 (fun _ => false) i

/-- The job as a trusted template. -/
theorem HJob.Tries.template (h : J.Tries (.single (C.box hC φ E)) C.inputQubits C.outputQubits out R)
    (wf : J.WF C.inputQubits C.outputQubits) :
    (J.template G').Runs C (fun l => out (l.take J.w)) R := by
  obtain ⟨lay, carries, reads⟩ := h.expand wf
  have compiled := carries.written (G' := G') wf.expand (HCirc.elem_on HUnit.elem_expand _ _)
  have zero : toBV (fun _ : Fin J.expand.w => false) = 0 := by simp [BitVec.eq_of_getElem_eq_iff]
  refine ⟨_, (congrArg (fun v => Compiles _ _ _ (fun _ => some (v, _)) _) zero).mp compiled, fun t _ hy => ?_⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  exact (congrArg (fun z => out ((List.ofFn z).take J.w)) ((bitsEquiv _).right_inv _)).trans (reads t y hy')

/-- The bit of the wire `i` lies on the qubit with the number of `e i`, the other qubits are blank, and the registers
keep their order. -/
private theorem Plug.Carries.exists_inOrder {β : HBox a o} {S : Type} {mat} {f : _ → List S} (writes : β.Writes mat f)
    {ι : Type} [Fintype ι] [DecidableEq ι] [Lined ι] {D₀ : HCirc ι (Fin U.r)} {lay lay'}
    (h : (single β).Carries (Θ := Unit) a o False D₀ D lay lay') (wf₀ : D₀.WF a o) (wf : U.WF a o)
    {e : ι → Fin a' ⊕ Fin o' ⊕ Fin U.w} (he : Injective e) (keeps : Lined.Keeps e)
    (same : U.gates.unroll = D₀.unroll.map (HGate.map e id)) :
    ∃ place : (ι → Bool) × (Fin U.r → β.W) → BitVec U.expand.job.w × (Fin U.expand.job.r → β.W),
      (∀ y i, (place y).1.getLsbD (Hole.wires _ _ _ (e i)) = y.1 i) ∧
      (∀ y q, (∀ i, (Hole.wires _ _ _ (e i) : ℕ) ≠ q) → (place y).1.getLsbD q = false) ∧
      (∀ y r, (place y).2 r = y.2 (r.cast HUnit.r_expand)) ∧
      Compiles (.inOrder (fun s ψ => mat s *ᵥ ψ) (·.1)) (U.expand.job.gates.unroll.flatMap f) D
        (fun u => (lay u).map fun y => place y.2) fun u => (lay' u).map fun y => place y.2 := by
  have number i : (U.spot i : ℕ) = Hole.wires _ _ _ i := by rcases i with _ | _ | _ <;> rfl
  have keeps_spot : Lined.Keeps U.spot := .of <| by
    rintro _ _ _ ⟨k, l, rfl, rfl, step⟩
    exact (congrArg (a' + o' + ·) step).trans (Nat.add_assoc ..).symm
  have compiled := (h.expand_job wf₀ he (keeps_spot.comp keeps) same).inOrder writes wf.expand.job
    (HCirc.elem_on HUnit.elem_expand _ _)
  simp only [Option.map_map] at compiled
  refine ⟨fun y => (toBV (Function.extend (U.spot ∘ e) y.1 fun _ => false), y.2), fun y i => ?_, fun y q off => ?_,
    fun _ _ => rfl, compiled⟩
  · rw [← number]
    exact (BitVec.getLsbD_eq_getElem (U.spot (e i)).2).trans
      ((getElem_toBV ..).trans ((U.spot_injective.comp he).extend_apply _ _ i))
  · by_cases lt : q < a' + o' + (U.w + U.gates.anc)
    · exact (BitVec.getLsbD_eq_getElem lt).trans ((getElem_toBV _ lt).trans
        (extend_apply' _ _ _ fun ⟨k, same⟩ => off k ((number _).symm.trans (congrArg Fin.val same))))
    · exact BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt lt)

end

/-- `exists_inOrder` for the steps of the trusted template. -/
theorem Plug.Carries.exists_placed {ι : Type} [Fintype ι] [DecidableEq ι] [Lined ι] {D₀ : HCirc ι (Fin U.r)}
    {lay lay'} (h : (single (C.box hC φ E)).Carries (Θ := Unit) C.inputQubits C.outputQubits False D₀ D lay lay')
    (wf₀ : D₀.WF C.inputQubits C.outputQubits) (wf : U.WF C.inputQubits C.outputQubits)
    {e : ι → Fin a' ⊕ Fin o' ⊕ Fin U.w} (he : Injective e) (keeps : Lined.Keeps e)
    (same : U.gates.unroll = D₀.unroll.map (HGate.map e id)) :
    ∃ place : (ι → Bool) × (Fin U.r → BitVec C.otherQubits) →
        BitVec (U.template G').qubits × (Fin (U.template G').registerCount → BitVec C.otherQubits),
      (∀ y i, (place y).1.getLsbD (Hole.wires _ _ _ (e i)) = y.1 i) ∧
      (∀ y q, (∀ i, (Hole.wires _ _ _ (e i) : ℕ) ≠ q) → (place y).1.getLsbD q = false) ∧
      (∀ y r, (place y).2 r = y.2 (r.cast HUnit.r_template)) ∧
      Compiles (Template.hardware G' C _ _) (U.template G').steps D (fun u => (lay u).map fun y => place y.2)
        fun u => (lay' u).map fun y => place y.2 :=
  have ⟨place, placed⟩ := h.exists_inOrder (QuantumCircuit.writes_steps (G' := G')) wf₀ wf he keeps same
  ⟨place, HJob.steps_written (G := G') ▸ placed⟩

/-- The unit as a list of steps. -/
theorem HUnit.Carries.inOrder {β : HBox a o} {S : Type} {mat} {f : _ → List S} (writes : β.Writes mat f) {𝓢 e}
    (h : U.Carries (.single β) a o 𝓢 e) (wf : U.WF a o) :
    ∃ place : (Fin a' → Bool) → (Fin o' → Bool) × 𝓢.W → BitVec U.expand.job.w × (Fin U.expand.job.r → β.W),
      (∀ x p, ∀ i < a' + o', (place x p).1.getLsbD i = (List.ofFn x ++ .ofFn p.1).getD i false) ∧
      (∀ x, let y := place x (fun _ => false, 𝓢.zero); (y.2 = fun _ => β.zero) ∧ ∀ i ≥ a', y.1.getLsbD i = false) ∧
      Compiles (.inOrder (fun s ψ => mat s *ᵥ ψ) (·.1)) (U.expand.job.gates.unroll.flatMap f) 𝓢.circuit
        (fun p => some (place p.1 p.2)) fun p => some (place p.1 p.2) := by
  obtain ⟨place, bit, blank, regs, compiled⟩ := Plug.Carries.exists_inOrder writes (Compiles.forget h.2 False.elim)
    wf.wf wf injective_id Lined.keeps_id ((congrArg _ (HCirc.on_id _).symm).trans (HCirc.unroll_on ..))
  refine ⟨fun x p => place (U.at' x (p.1, e p.2)), fun x p i hi => ?_,
    fun x => ⟨funext fun r => (regs ..).trans (congrFun (congrArg Prod.snd h.1) _), fun i hi => ?_⟩, compiled⟩
  · by_cases input : i < a'
    · exact (bit _ (.inl ⟨i, input⟩)).trans (by simp [HUnit.at', List.getElem?_append_left, input])
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt input)
      exact (bit _ (.inr (.inl ⟨j, Nat.lt_of_add_lt_add_left hi⟩))).trans
        (by simp [HUnit.at', Nat.lt_of_add_lt_add_left hi])
  · by_cases known : ∃ k, (Hole.wires a' o' U.w k : ℕ) = i
    · obtain ⟨k | k | k, rfl⟩ := known
      · exact absurd k.2 (Nat.not_lt.2 hi)
      · exact bit ..
      · exact (bit ..).trans (congrFun (congrArg Prod.fst h.1) k)
    · exact blank _ _ fun k same => known ⟨k, same⟩

/-- The unit as a trusted template. -/
theorem HUnit.Carries.template {𝓢 e} (h : U.Carries (.single (C.box hC φ E)) C.inputQubits C.outputQubits 𝓢 e)
    (wf : U.WF C.inputQubits C.outputQubits) :
    (U.template G').Carries C 𝓢 :=
  have ⟨place, placed⟩ := h.inOrder (QuantumCircuit.writes_steps (G' := G')) wf
  ⟨place, HJob.steps_written (G := G') ▸ placed⟩

end

variable {C : Common.QuantumCircuit} {w r : ℕ}

/-- The basis state of the wires in which the copies of the given circuit hold what the registers hold. -/
private noncomputable def copies (C : Common.QuantumCircuit) (p : (Fin w → Bool) × (Fin r → BitVec C.otherQubits)) :=
  C.unit.lay HBox.empty.zero (p.1, fun k => (fun i : Fin C.otherQubits => (p.2 k)[i], nofun))

omit mode in
private theorem copies_first (p : (Fin w → Bool) × (Fin r → BitVec C.otherQubits)) (i : Fin w) :
    (copies C p).1 (C.unit.wire (.inl i)) = p.1 i :=
  HUnit.wire_injective.extend_apply (C.unit.spread (W := HBox.empty.W) (p.1, _)).1 (fun _ => false) (.inl i)

omit mode in
private theorem copies_other (j) (off : j ∉ Set.range (C.unit.wire ∘ .inl)) (y y' : Fin w → Bool)
    (h : Fin r → BitVec C.otherQubits) : (copies C (y, h)).1 j = (copies C (y', h)).1 j := by
  by_cases used : ∃ k, C.unit.wire k = j
  · obtain ⟨i | k, rfl⟩ := used
    · exact (off ⟨i, rfl⟩).elim
    · simp only [copies, HUnit.lay, HUnit.wire_injective.extend_apply, HUnit.spread, Sum.elim_inr]
  · simp only [copies, HUnit.lay, extend_apply' _ _ _ used]

private theorem copies_injective (hC : C.WellFormed) : Injective fun p => (copies C (w := w) (r := r) p).1 :=
  fun _ _ e =>
  (injective_id.prodMap (QuantumCircuit.emb_unit hC).inj.comp_left)
    (HUnit.lay_injective HBox.empty.zero (Prod.ext e (funext fun k => k.elim0)))

private theorem run_toJob (wf : J.WF a o) (χ) : (Gate.ops _).run J.toJob.gates χ = gatesOp J.toJob.gates *ᵥ χ := by
  rw [Gate.run_ops, wf.toJob.gatesOp_mulVec]

private theorem pulls_given (hC : C.WellFormed) (wf : J.WF C.inputQubits C.outputQubits) :
    Pulls ((Gate.ops _).run (J.fill C.unit).toJob.gates)
    (fun p => (copies C p).1) (J.gates.act (C.box hC C.blank)) := fun χ => funext fun p => by
  have filled := wf.fill (hC.unit 0 0)
  refine (congrFun (run_toJob filled χ) _).trans ?_
  refine (HJob.act_toJob filled HJob.r_fill .empty (fun z => χ z.1) _ (copies C p).2).symm.trans ?_
  refine (congrFun (HJob.pulls_fill wf (hC.unit 0 0) .empty fun z => χ z.1) (p.1, _)).trans ?_
  exact congrFun ((QuantumCircuit.emb_unit hC).act J.gates _) p

/-- The job with the gates of the given circuit in the place of the calls. -/
theorem HJob.Tries.given {hC : C.WellFormed}
    (h : J.Tries (.single (C.box hC C.blank)) C.inputQubits C.outputQubits out R)
    (wf : J.WF C.inputQubits C.outputQubits) :
    (J.fill C.unit).toJob.Runs (fun l => out (l.take J.w)) R := by
  obtain ⟨lay, carries, reads⟩ := h
  let one (g : HGate (Fin J.w) (Fin J.r)) : HJob := ⟨J.w, J.r, .of [g]⟩
  have one_wf g (hg : g ∈ J.gates.unroll) : (one g).WF C.inputQubits C.outputQubits := HCirc.WF.of_mem wf hg
  have iso g (hg : g ∈ J.gates.unroll) χ :
      Quantum.nsq ((Gate.ops _).run ((one g).fill C.unit).toJob.gates χ) = Quantum.nsq χ := by
    have filled := (one_wf g hg).fill (hC.unit 0 0)
    rw [run_toJob filled]
    exact Quantum.nsq_mulVec_of_isometry _ filled.toJob.isUnitary _
  have compiled := carries.of_single wf (O' := Gate.ops (Fin (J.fill C.unit).w) (watch := false))
    (f := fun g => ((one g).fill C.unit).toJob.gates) (copies_injective hC)
    (fun g hg => (pulls_given hC (one_wf g hg) :)) iso (HUnit.wire_injective.comp Sum.inl_injective) copies_first
    (fun _ row => row.map (HUnit.keeps_wire.comp Lined.keeps_inl)) copies_other fun _ _ _ => trivial
  have gates : (J.fill C.unit).toJob.gates = J.gates.unroll.flatMap fun g => ((one g).fill C.unit).toJob.gates := by
    simp only [HJob.toJob, HCirc.circ, HJob.fill, one, HCirc.unroll_on, HCirc.unroll_fill, HCirc.unroll_of,
      List.flatMap_singleton, List.map_flatMap, List.flatMap_assoc, List.filter_flatMap]
  have zero : (copies C (w := J.w) (r := J.r) (fun _ => false, fun _ => 0)).1 = fun _ => false :=
    (HUnit.lay_fst ..).2 ⟨rfl, fun _ => funext fun _ => BitVec.getElem_zero _⟩
  rw [Job.Runs, gates]
  refine ⟨_, (congrArg (fun z => Compiles _ _ _ (fun _ => some ((), z)) _) zero).mp compiled, fun t _ hy => ?_⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  exact (congrArg out (take_ofFn_castLE HJob.le_w_fill (copies_first y.2))).trans (reads t y hy')

end QL
