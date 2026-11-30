/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Asked
import QL.Quantum.Listing.Units.Templates
public import QL.Quantum.Texts.Gates.Down
import QL.Quantum.Listing.Words.Within
public import QL.Quantum.Texts.Calls.Serves
public import QL.Quantum.Texts.Close.Mixture
import QL.Quantum.Texts.Basic
import QL.Quantum.Texts.Close.Bounds

/-! # Closings over a set of gates: the programs follow printed algorithms, with words for the T gates -/

public section

namespace QL

open Crypto Matrix Common Function Ket Quantum Staged

variable {G G' : Type} [Gates G] [Gates G'] [Gates.Matrices G] [Gates.Matrices G'] {ε : ℝ} {w r a o : ℕ} {p : Prop}

/-- No foreign gates; tests and exchanges are allowed if `p` holds. -/
@[reducible, expose] def HMode.bare (p : Prop) : HMode := ⟨p, fun _ => False, False⟩

variable [Spelling G'] {E : HEnv} [Spelling.Sound G' E] {mode' : HMode} {ph : Phase} [Hosts G' (mode := mode') (ph :=
    ph)]

/-- The word `l` stands for the gate `g` of the machine. -/
private theorem translates_word {g : Gate (Fin w)} {l : Circ (Fin w)} (wf : g.WF (ph := .all)) (elem : g.Elem)
    (word : l.WF (al := .both mode'.ext) (ph := ph)) (elems : ∀ h ∈ l, h.Elem)
    (close : NearUpToPhase ε (@gatesOp E _ _ _ l) (g.op (ex := E))) :
    Template.Translates ε (HGate.gate (ρ := Fin r) g).steps
      ((l.map (HGate.gate (ρ := Fin r))).flatMap (HGate.steps (G := G'))) := by
  have back := wf.gatesOf_native elem (by cases g <;> first | rfl | exact wf.1.elim)
  obtain ⟨p, one⟩ := (HGate.gate (ρ := Fin r) g).exists_placed_eq (G := Crypto.Gate) fun e : g.native = [] => by
    simp [e] at back
  have spelt : (l.map (HGate.gate (ρ := Fin r))).flatMap (HGate.steps (G := G')) =
      (l.flatMap (·.placed G')).map .gate := (List.flatMap_map ..).trans List.map_flatMap.symm
  have own : g.op (ex := E) = @gatesOp .trivial _ _ _ (g.native.flatMap Elem.gatesOf) := by
    rw [back]
    cases g <;> first | exact wf.1.elim | simp [gatesOp, wordProd, Gate.op]
  rw [show (HGate.gate (ρ := Fin r) g).steps = _ from congrArg (List.map _) one, spelt,
    ← List.append_nil ((l.flatMap _).map _)]
  refine add_zero ε ▸ .word (Placed.within_iff.2 ?_) (.nil le_rfl)
  rw [← show g.native = [p] from one, Elem.circuitOp_eq_gatesOp, ← own, word.circuitOp_spelt elems Hosts.phase,
    NearUpToPhase.submatrix_iff]
  exact close

variable (E) in
include E in
/-- A step without a T gate stands for itself. -/
private theorem translates_self {g : HGate (Fin w) (Fin r)}
    (wf : g.WF (mode := .bare p) (ph := .all) a o) (wf' : g.WF (mode := mode') (ph := ph) a o) (elem : g.Elem) :
    Template.Translates 0 g.steps (g.steps (G := G')) := by
  cases g with
  | call => exact .call (.nil le_rfl)
  | zero => exact .zero (.nil le_rfl)
  | swap => exact .swap (.nil le_rfl)
  | gate γ =>
    simpa using translates_word (G' := G') (E := E) (r := r) (l := [γ]) wf elem (List.forall_mem_singleton.2 wf')
      (List.forall_mem_singleton.2 elem) (by simpa [gatesOp, wordProd] using .refl le_rfl)

variable {s : ℕ} {W : Circ (Fin (s + 1))}

/-- One gate of the job. -/
private theorem translates_down (hε : 0 ≤ ε) (words : ForT (mode := mode') (ph := ph) E ε W) {v : ℕ}
    {g : HGate (Fin v) (Fin r)} {S : List (Fin v)} {e : Fin v → Fin w} {A : List (Fin w)} (inj : e.Injective)
    (len : s = S.length) (nodup : ∀ i, g = .gate (.t i) → (i :: S).Nodup)
    (wf : ∀ k ∈ (g.map e id).expand A, k.WF (mode := .bare p) (ph := .all) a o)
    (wf' : ∀ k ∈ (g.down W S).flatMap fun k => (k.map e id).expand A, k.WF (mode := mode') (ph := ph) a o) :
    Template.Translates ε (((g.map e id).expand A).flatMap HGate.steps)
      (((g.down W S).flatMap fun k => (k.map e id).expand A).flatMap (HGate.steps (G := G'))) := by
  obtain ⟨i, rfl⟩ | ⟨-, same⟩ := g.down_cases (W := W) (A := S)
  · have elems : ∀ k ∈ (Circ.place (i :: S) W).on e, k.Elem :=
      List.forall_mem_map.2 (Circ.forall_place fun _ _ _ k hk => ((words.elem k hk).map _).map _)
    have word : (((HGate.gate (.t i)).down W S).flatMap fun k => (k.map e id).expand A) =
        ((Circ.place (i :: S) W).on e).map (HGate.gate (ρ := Fin r)) := by
      refine (List.flatMap_map ..).trans ((List.flatMap_congr fun k hk => HGate.Elem.expand_eq
        (g := .gate (k.map e)) (elems _ (List.mem_map_of_mem hk)) A).trans ?_)
      exact List.map_eq_flatMap.symm.trans (List.map_map (g := HGate.gate) (f := Gate.map e)).symm
    have placed := Circ.WF.place words.wf (nodup i rfl)
    have near := (letI := E; Circ.near_place words.wf words.close (nodup i rfl) len.symm).lift (.along inj)
    rw [word, ← placed.gatesOp_on (ex := _) inj] at *
    refine (List.flatMap_singleton ..).symm ▸ translates_word (g := .t (e i)) trivial trivial (placed.on inj) elems ?_
    exact (Gate.WF.op_map (ex := E) (g := .t i) (al := .both ⊥) (ph := .all) trivial inj).symm ▸ near
  · rw [same, List.flatMap_singleton] at wf' ⊢
    exact (Template.Translates.flatMap fun k hk => translates_self E (wf k hk) (wf' k hk) (HGate.elem_expand hk)).mono
      ((mul_zero _).trans_le hε)

variable [Gates.Lawful G] {C : Common.QuantumCircuit G} {hC : C.WellFormed} {J : HJob} {A B : Type} {D : Staged A B}

/-- The wires are the first qubits of a template; the others hold zero. -/
@[expose]
noncomputable def Hole.widened {v : ℕ} {H : Type} (le : v ≤ w) (y : Unit × (Fin v → Bool) × H) : BitVec w × H :=
  (toBV (Function.extend (Fin.castLE le) y.2.1 fun _ => false), y.2.2)

theorem Hole.widened_blank {v : ℕ} {H : Type} (le : v ≤ w) (g : H) : widened le ((), fun _ => false, g) = (0, g) := by
  simp [widened, BitVec.eq_of_getElem_eq_iff]

theorem Hole.take_widened {v : ℕ} {H : Type} (le : v ≤ w) (y : Unit × (Fin v → Bool) × H) :
    (List.ofFn fun i : Fin w => (widened le y).1[i]).take v = .ofFn y.2.1 :=
  take_ofFn_castLE le fun i => (getElem_toBV ..).trans
    ((Fin.castLE_injective le).extend_apply y.2.1 (fun _ => false) i)

/-- Each gate is replaced by elementary gates, which may use further wires that hold zero before and after. -/
private theorem Plug.Carries.padded [HMode] {lay lay'}
    (h : (single (C.box hC C.blank)).Carries (Θ := Unit) C.inputQubits C.outputQubits False J.gates (fun _ : Unit => D)
      lay lay') (wf : J.WF (ph := .all) C.inputQubits C.outputQubits)
      {p : HGate (Fin J.w) (Fin J.r) → HCirc (Fin w) (Fin J.r)} (le : J.w ≤ w)
    (wf' : ∀ g ∈ J.gates.unroll, (p g).WF (ph := .all) C.inputQubits C.outputQubits) (elem : ∀ g, (p g).All HGate.Elem)
    (pull : ∀ g ∈ J.gates.unroll,
      Pulls ((p g).act (C.box hC C.blank)) (HCirc.pad (Fin.castLE le)) (g.act (C.box hC C.blank))) :
    Compiles (Template.hardware Crypto.Gate C w J.r)
      (HJob.written ⟨w, J.r, .of (J.gates.unroll.flatMap fun g => (p g).unroll)⟩).steps (fun _ : Unit => D)
      (fun u => (lay u).map (Hole.widened le)) fun u => (lay' u).map (Hole.widened le) := by
  let _ := Phase.all
  let β := C.box hC C.blank
  have inj := Fin.castLE_injective le
  have run g (hg : g ∈ J.gates.unroll) :
      ((Plug.single β).acts C.inputQubits C.outputQubits _ _).run ((Plug.single β).list (p g)) = (p g).act β := by
    have same {β' : HBox C.inputQubits C.outputQubits} (e : β' = β) : HEq ((p g).act β') ((p g).act β) := e ▸ .rfl
    exact (Plug.run_list (wf' g hg)).trans (eq_of_heq (same Plug.box_single))
  have wide :=
    h.of_single wf (O' := (Plug.single β).acts C.inputQubits C.outputQubits _ _) (v := HCirc.pad (Fin.castLE le))
    (f := fun g => (Plug.single β).list (p g)) ((extend_injective inj _).prodMap injective_id)
    (fun g hg => run g hg ▸ pull g hg) (fun g hg => run g hg ▸ (wf' g hg).nsq_act)
    (Sum.inl_injective.comp inj) (fun y i => inj.extend_apply y.1 (fun _ => false) i)
    (fun _ row => row.map (Lined.keeps_inl.comp (.of fun _ _ _ step => step))) (Plug.bit_pad _) fun _ _ _ _ => rfl
  have spelt := Plug.Carries.written (G' := Crypto.Gate) (hC := hC) (φ := C.blank)
    (J := ⟨w, J.r, .of (J.gates.unroll.flatMap fun g => (p g).unroll)⟩)
    (by
      rw [Plug.Carries, Plug.list, HCirc.unroll_of]
      exact (congrArg (Compiles _ · _ _ _) (List.flatMap_assoc (f := fun g => (p g).unroll))).mpr wide)
    (HCirc.all_of.2 (List.forall_mem_flatMap.2 fun g hg => (wf' g hg).unroll))
    (HCirc.all_of.2 (List.forall_mem_flatMap.2 fun g _ => (elem g).unroll))
  simpa only [Option.map_map] using! spelt

unseal HUnit.expand in
/-- The job with words for its T gates, as a trusted template: it is the translation of a template over the gates of the
machine that carries out `D`. -/
theorem Plug.Carries.words (hε : 0 ≤ ε) (words : ForT (mode := mode') (ph := ph) E ε W) (le : (HMode.bare p).Le mode')
    {lay lay'} (h : (single (C.box hC C.blank)).Carries (Θ := Unit) C.inputQubits C.outputQubits False J.gates
      (fun _ : Unit => D) lay lay') (wf : J.WF (mode := .bare p) (ph := .all) C.inputQubits C.outputQubits) :
    ∃ (v : ℕ) (fits : J.w ≤ v) (blocks blocks₀ : _), (J.down W).template G' = ⟨v, J.r, blocks⟩ ∧
      let l₀ := (Template.mk v J.r blocks₀).steps
      Compiles (Template.hardware _ C v J.r) l₀ (fun _ : Unit => D) (fun u => (lay u).map (Hole.widened fits))
        (fun u => (lay' u).map (Hole.widened fits)) ∧
      Template.Translates (J.gates.count * ε) l₀ (Template.mk v J.r blocks).steps := by
  let J' := J.down W
  have wf' : J'.WF (mode := mode') (ph := ph) C.inputQubits C.outputQubits :=
    (wf.mono (ph' := .all) le fun _ => trivial).down words.wf
  let n := J'.unit.gates.anc
  let wires := Hole.wires 0 J'.w (0 + n)
  let A := ((List.finRange n).map fun k => (.inr (.inr (k.natAdd 0)) : Fin 0 ⊕ Fin J'.w ⊕ Fin (0 + n))).map wires
  let e (i : Fin (J.w + s)) := wires (.inr (.inl i))
  have fits : J.w ≤ 0 + J'.w + (0 + n) := by change _ ≤ 0 + (J.w + s) + _; omega
  have place (i : Fin J.w) : e (i.castAdd s) = i.castLE fits := Fin.ext (Nat.zero_add _)
  have inj : e.Injective := wires.injective.comp (Sum.inr_injective.comp Sum.inl_injective)
  have nodup : A.Nodup := HUnit.nodup_added.map wires.injective
  have fresh (i : Fin J.w) : i.castLE fits ∉ A := by simp [← place, A, e]
  have lowered : J'.gates.unroll =
      J.gates.unroll.flatMap fun g => (g.map (Fin.castAdd s) id).down W (HJob.spare J.w s) := by
    simp only [J', HJob.down, HCirc.down, HCirc.unroll_replace, HCirc.unroll_on, List.flatMap_map]
  have written : J'.unit.expand.job.gates.unroll = J'.gates.unroll.flatMap fun g => (g.map e id).expand A := by
    simp only [HUnit.job, HUnit.expand, HCirc.expand_on, HCirc.unroll_on, HCirc.unroll_expand, HJob.unit,
      List.flatMap_map, HGate.map_map]
    rfl
  have whole := written.trans ((congrArg _ lowered).trans List.flatMap_assoc)
  have final := List.forall_mem_flatMap.1 (whole ▸ (letI := mode'; letI := ph; wf'.unit.expand.job.unroll) :)
  have spare g (hg : g ∈ J.gates.unroll) : g.anc ≤ A.length := by
    rw [← g.anc_map (Fin.castAdd s) id]
    obtain ⟨i, tee⟩ | ⟨-, same⟩ := (g.map (Fin.castAdd s) id).down_cases (W := W) (A := HJob.spare J.w s)
    · exact tee ▸ Nat.zero_le _
    · have kept := lowered ▸ List.mem_flatMap.2 ⟨g, hg, same ▸ List.mem_singleton_self _⟩
      have most : _ ≤ J'.gates.anc := HCirc.anc_le_of_mem kept
      exact most.trans_eq (by simp [A, n, HJob.unit])
  let _ := HMode.bare p
  let _ := Phase.all
  have cast := Fin.castLE_injective fits
  have each g (hg : g ∈ J.gates.unroll) :
      (((HCirc.of [g]).on (Fin.castLE fits) id).expand A).WF C.inputQubits C.outputQubits :=
    ((HCirc.WF.of_mem wf hg).on cast injective_id).expand nodup (HCirc.fresh_on fresh _)
  have one (g : HGate (Fin J.w) (Fin J.r)) :
      (((HCirc.of [g]).on (Fin.castLE fits) id).expand A).unroll = (g.map (Fin.castLE fits) id).expand A := by
    simp [HCirc.unroll_expand, HCirc.unroll_on]
  have exact g (hg : g ∈ J.gates.unroll) : ∀ k ∈ (g.map (Fin.castLE fits) id).expand A,
      k.WF C.inputQubits C.outputQubits :=
    one g ▸ (each g hg).unroll
  have runs := h.padded wf (p := fun g => ((HCirc.of [g]).on (Fin.castLE fits) id).expand A) fits each
    (fun _ => HCirc.elem_expand) fun g hg => (HCirc.WF.of_mem wf hg).pulls_expand cast nodup fresh
      ((Nat.max_zero _).trans_le (spare g hg)) _
  replace runs := (congrArg (fun f => Compiles _ (HJob.written ⟨_, _, .of (J.gates.unroll.flatMap f)⟩).steps _ _ _)
    (funext one)).mp runs
  refine ⟨_, fits, _, _, rfl, runs, ?_⟩
  rw [HCirc.count_eq]
  change Template.Translates _ (HJob.written ⟨_, _, .of _⟩).steps (J'.unit.expand.job.written G').steps
  rw [HJob.steps_written, HJob.steps_written, whole]
  refine (congrArg (fun l => Template.Translates _ (List.flatMap HGate.steps l) _) HCirc.unroll_of).mpr
    (.parts fun g hg => ?_)
  have moved : g.map (Fin.castLE fits) id = (g.map (Fin.castAdd s) id).map e id := by
    rw [HGate.map_map, ← funext place]
    rfl
  rw [moved]
  refine translates_down hε words inj (by simp [HJob.spare]) (fun i tee => List.nodup_cons.2 ⟨?_, HJob.nodup_spare⟩)
    (moved ▸ exact g hg) (final g hg)
  exact HJob.spares.unroll _ (HCirc.unroll_on .. ▸ List.mem_map_of_mem hg) i tee

@[inherit_doc Plug.Carries.words]
theorem HJob.Tries.words (hε : 0 ≤ ε) (words : ForT (mode := mode') (ph := ph) E ε W) (le : (HMode.bare p).Le mode')
    {Y : Type} {out : List Bool → Y} {R : Trial Y}
    (h : J.Tries (.single (C.box hC C.blank)) C.inputQubits C.outputQubits out R)
    (wf : J.WF (mode := .bare p) (ph := .all) C.inputQubits C.outputQubits) :
    ((J.down W).template G').RunsWithin (J.gates.count * ε) C (fun l => out (l.take J.w)) R := by
  obtain ⟨lay, carries, reads⟩ := h
  obtain ⟨_, fits, _, blocks, same, compiled, close⟩ := carries.words (G' := G') hε words le wf
  have blank := (congrArg (fun y => Compiles _ _ _ (fun _ => some y) _) (Hole.widened_blank ..)).mp compiled
  refine same ▸ ⟨blocks, ⟨_, blank, fun t _ hy => ?_⟩, close⟩
  obtain ⟨y, laid, rfl⟩ := Option.map_eq_some_iff.1 hy
  exact (congrArg out (Hole.take_widened fits y)).trans (reads t y laid)

variable {S : Interface} {V : Server S} {α : Type} {t : Alg S α} {T : Alg holeSig α} {R : ∀ q, Trial (S.Answer q)}

theorem Server.Serves.atMost [HMode] [Phase] {𝓑 : Plug} {n : ℕ} (h : V.Serves a o 𝓑 R t T)
    (few : T.events (.on holeAns) ≤ n) : V.Serves a o 𝓑 R (t.atMost n) T := by
  have count : T.total holeAns 1 ≤ n := (Alg.count_le_events fun _ => le_rfl).trans few
  refine ((h.budget count).bind (K := fun o => o.elim .stuck .pure) ?_).congr fun _ _ _ _ y shown => ?_
  · rintro _ ⟨x, -, rfl⟩
    exact .pure x
  · cases y
    exacts [.inl ⟨.inl ⟨shown, rfl⟩, rfl⟩, Alg.shown_bind.2 ⟨_, _, [], Alg.shown_map.2 ⟨_, shown, rfl⟩,
      Alg.shown_pure.2 ⟨rfl, rfl⟩, (List.append_nil _).symm⟩]

theorem Follows.atMost [HMode] [Phase] {A : Printed α} {n : ℕ} (h : Follows a o A T)
    (few : T.events (.on holeAns) ≤ n) : Follows a o (A.within (Alg.atMost n)) T := fun 𝓑 ready =>
  have ⟨s, V, printed, serves⟩ := h 𝓑 ready
  ⟨⟨s.S, s.text.atMost n, s.circuit⟩, V, ⟨s, printed, rfl⟩, serves.atMost few⟩

/-- The jobs are handed over with words for their T gates. -/
private theorem Server.Serves.words [Enc G'] {L : ℕ} {W : HJob → Circ (Fin (s + 1))}
    (words : ∀ J, ForT (mode := mode') (ph := ph) E (2⁻¹ ^ (L + J.gates.count.size)) (W J))
    (le : (HMode.bare p).Le mode')
    (h : letI := HMode.bare p; letI := Phase.all; V.Serves C.inputQubits C.outputQubits (.single (C.box hC C.blank))
      R t T) {m l y} (run : ((T.subst (Hole.compiled fun J => J.down (W J))).subst (Hole.trusted · G')).Shown
      (askDisplay (fun T : Template G' => T.qubits * 2 + 1) m) l y) :
    t.Shown (wordsDisplay G' (2⁻¹ ^ L) C R (fun q l => V.out q (.ofFn (padTo (V.job q).w l))) m) l y := by
  let _ := HMode.bare p
  let _ := Phase.all
  have wide (J : HJob) : J.w ≤ (J.down (W J)).w := Nat.le_add_right ..
  refine h.through (Alg.subst_subst .. ▸ run) (Display.starts_ask ..) (fun J _ _ shown => ?_)
    fun q _ _ ⟨wf, tries⟩ shown => ⟨((V.job q).down (W (V.job q))).template G', ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨_, rfl⟩ := (Alg.Shown.map_map shown).out_map
    exact List.length_take_of_le ((wide J).trans_eq List.length_ofFn.symm)
  · let _ := mode'
    let _ := ph
    exact ((wf.mono (ph' := .all) le fun _ => trivial).down (words _).wf).template
  · obtain ⟨blocks, ⟨lay, carries, reads⟩, close⟩ := tries.words (G' := G') (by positivity) (words _) le wf
    exact ⟨blocks, ⟨lay, carries, fun t y hy => (congrArg _ (ofFn_padTo_ofFn
      ((wide _).trans (HJob.le_w_template _)))).trans (reads t y hy)⟩,
      close.mono (mul_half_pow_add_size_le le_rfl L)⟩
  · have same (l : List Bool) : (List.ofFn (padTo ((V.job q).down (W (V.job q))).w l)).take (V.job q).w =
        .ofFn (padTo (V.job q).w l) := take_ofFn_castLE (wide _) fun _ => rfl
    simpa only [same] using (Alg.Shown.map_map (Alg.Shown.map_map shown))

variable (G') in
/-- A text that follows `A` and runs at most `n` jobs follows it with words for the T gates, within `2^(-L)` in all. -/
theorem Follows.words [Enc G'] (hC : C.WellFormed) {L n : ℕ} {W : HJob → Circ (Fin (s + 1))}
    {A : Printed α} (words : ∀ J, ForT (mode := mode') (ph := ph) E (2⁻¹ ^ (L + n.size + J.gates.count.size)) (W J))
    (le : (HMode.bare p).Le mode')
    (h : letI := HMode.bare p; letI := Phase.all; Follows C.inputQubits C.outputQubits A T)
    (few : T.events (.on holeAns) ≤ n) :
    ∃ script out, ∃ (N : ℕ) (δ : ℝ), N * δ ≤ 2⁻¹ ^ L ∧ A C.socket script ∧ ∀ m l y,
      ((T.subst (Hole.compiled fun J => J.down (W J))).subst (Hole.trusted · G')).Shown
        (askDisplay (fun T : Template G' => T.qubits * 2 + 1) m) l y →
      (script.text.atMost N).Shown (wordsDisplay G' δ C script.circuit out m) l y := by
  let _ := HMode.bare p
  let _ := Phase.all
  obtain ⟨script, V, printed, serves⟩ := h _ (Plug.ready_single (β := C.box hC C.blank) (QuantumCircuit.plain_box hC))
  exact ⟨script, _, n, _, mul_half_pow_add_size_le le_rfl L, Plug.socket_single hC C.blank _ ▸ printed,
    fun _ _ _ => (serves.atMost few).words words le⟩

/-! ## NOT gates in front of a job -/

include E in
/-- A NOT gate of a job is written as one gate, which has the operator of NOT. -/
private theorem placed_not (t : Fin w) : ∃ g : Placed w G', (HGate.ccx [] t : HGate _ (Fin r)).placed G' = [g] ∧
    ∃ g₀ : Placed w, g₀.gate = .x ∧ g.operator = g₀.operator := by
  let g₀ : Placed w := ⟨.x, fun _ => t, injective_of_subsingleton (α := Fin 1) _⟩
  let blank (_ : Fin r) := (HBox.empty E).zero
  have acts := letI := HMode.plain; letI := Phase.all; HGate.act_placed_of (G := G') (a := 0) (o := 0)
    (g := (.ccx [] t : HGate _ (Fin r))) (β := .empty E) ⟨zero_le_two, .nil, nofun⟩ trivial rfl nofun rfl
  obtain ⟨g, one⟩ := (HGate.ccx [] t : HGate _ (Fin r)).exists_placed_eq (G := G') fun e => by
    have idle := congrFun (LinearMap.congr_fun acts fun q => if q.1 t then 1 else 0) (fun _ => false, blank)
    rw [e] at idle
    simp [HCirc.act, HGate.act_ccx, LinearMap.funLeft_apply] at idle
  have same (φ : BitVec w → ℂ) (y) : (circuitOperator [g] *ᵥ φ) y = (circuitOperator [g₀] *ᵥ φ) y := by
    have spelt := Placed.act_flatMap [g] (.empty E) (fun q => φ (toBV q.1)) y blank
    have native := applies_native (.empty E) [g₀] (fun q => φ (toBV q.1)) y blank
    simp only [toBV, BitVec.ofFnLE_getElem] at spelt native
    exact spelt.symm.trans ((congrFun (LinearMap.congr_fun (one ▸ acts) _) _).trans native)
  exact ⟨g, one, g₀,
    rfl, by simpa [circuitOperator] using Matrix.ext_of_mulVec_single fun y => funext (same (Pi.single y 1))⟩

unseal HUnit.expand in
private theorem HJob.expand_load (J : HJob) :
    ∃ e : Fin J.w → Fin J.expand.w, ∀ l, (J.load l).expand = J.expand.load (l.map e) := by
  refine ⟨fun i => Hole.wires _ _ _ (.inr (.inl i)), fun l => ?_⟩
  let spared (C : HCirc (Fin J.w) (Fin J.r)) (n : ℕ) : HUnit 0 J.w :=
    ⟨0 + n, J.r, ((HJob.mk _ _ C).unit.gates.on (Sum.map id (Sum.map id (·.castAdd _))) id).expand
      ((List.finRange n).map fun k => .inr (.inr (k.natAdd _)))⟩
  have anc : (J.load l).unit.gates.anc = J.unit.gates.anc := by
    simp only [HJob.unit, HCirc.anc_on]
    induction l <;> simp_all [HCirc.anc, HCirc.live, HCirc.of, HGate.anc, Gate.anc]
  have kept {ι κ σ : Type} (e : Fin J.w → ι) (f : ι → κ) (g : κ → σ) (A : List κ) :
      ((((l.map (HGate.ccx (ρ := Fin J.r) [])).map (HGate.map e id)).map (HGate.map f id)).flatMap
        (HGate.expand A)).map (HGate.map g id) = (l.map fun i => g (f (e i))).map (HGate.ccx []) := by
    simp [HGate.map, HGate.lift, Gate.lower, List.flatMap_map, ← List.map_eq_flatMap]
  refine (congrArg (spared _ · |>.job) anc).trans ?_
  refine congrArg (HJob.mk _ _) (congrArg₂ List.cons (Prod.ext rfl ?_) rfl)
  exact kept ..

include E in
unseal HUnit.expand in
/-- The NOT gates stand in front of the template, too. -/
theorem HJob.template_load (J : HJob) : ∃ not : Fin J.w → Placed _ G',
    (∀ i, ∃ g₀ : Placed _, g₀.gate = .x ∧ (not i).operator = g₀.operator) ∧ ∀ l, (J.load l).template G' =
      ⟨_, _, (1, l.map fun i => .gate (not i)) :: (J.template G').blocks⟩ := by
  obtain ⟨e, same⟩ := J.expand_load
  choose not one flips using placed_not (G' := G') (w := J.expand.w) (r := J.r)
  refine ⟨fun i => not (e i), fun _ => flips _, fun l => ?_⟩
  refine (congrArg (·.written G') (same _)).trans ?_
  refine congrArg (Template.mk _ _) (congrArg₂ List.cons (Prod.ext rfl ?_) rfl)
  have steps i : (HGate.ccx [] i : HGate _ (Fin J.r)).steps = [.gate (not i)] := congrArg (List.map _) (one i)
  refine ((List.flatMap_map ..).trans (List.flatMap_map ..)).trans ?_
  exact (List.flatMap_congr fun i _ => steps _).trans List.map_eq_flatMap.symm

omit [Gates.Matrices G'] in
/-- The templates that are handed over for the jobs `Js`. -/
theorem Alg.Lists.trusted {T : Alg holeSig α} {Js : List HJob} (h : T.Lists Js) :
    (T.subst (Hole.trusted · G')).Lists ((Js.map (·.template G')).map Sum.inr) := by
  have handed := h.subst (h := (Hole.trusted · G')) (g := fun J : HJob => [Sum.inr (J.template G')])
    fun _ => .first .ask fun _ => .pure
  simpa [← List.map_eq_flatMap, comp_def] using handed

variable (G') in
/-- The closing in the model of the papers, for mixed advice: the jobs are written as templates over `G'`. -/
theorem HFast.exists_callerM [Enc G'] [Spelling.Polys G'] {ι : Type} {u a o N c : ι → ℕ} {α γ : ι → Type}
    [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {t : ∀ i, Alg holeSig (Option (γ i))}
    (h : HFast (told u x) (mode := mode') (ph := ph) a o N c t) (plain : ¬mode'.allow := by exact id) :
    ∃ᵈ (s : Made) (e : ℕ), ∀ i,
      s.oalg.Executes (u i) (x i) (fun T => T.qubits * 2 + 1) ((t i).subst (Hole.trusted · G')) ∧
      ∀ {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] (C : Common.QuantumCircuit G) (hC : C.WellFormed)
      (_ : a i = C.inputQubits)
        (_ : o i = C.outputQubits) (σ : C.State), (∀ Φ, (∀ μ, (t i).Below (holeLaws (C.boxM hC σ E)) μ → Φ μ) →
          s.oalg.CoherentWithState (G' := G') (u i) (x i) C
            σ (fun S => S.Plain ∧ ((t i).Asks holeAns HJob.Once → S.Once))
            (c i) (N i * (leafCount (x i) + u i + 2) ^ e) Φ) ∧
        ∀ R : ℕ, (t i).total holeAns HJob.r ≤ R →
          s.oalg.Spends (u i) (x i) (C.specWithState σ G') Template.registerCount R := by
  let _ := mode'
  let _ := ph
  obtain ⟨s, H⟩ := h.exists_runs G' (E := E)
  obtain ⟨e, he⟩ := h.exists_cost_le
  refine ⟨s, e, fun i => ⟨(H i).1.executes, fun C hC ha ho σ => ?_⟩⟩
  obtain ⟨regs, calls, size, runs⟩ :=
    (H i).2 _ _ _ _ ha ho rfl (QuantumCircuit.answers_boxM hC σ plain) (QuantumCircuit.total_specM hC σ _)
  exact ⟨fun Φ hΦ => ⟨runs Φ hΦ _ fun J hJ wf => ⟨wf.template, wf.plain_template plain,
    fun once => (once J hJ).template⟩, calls, size _ (he i)⟩, regs⟩

variable (G' mode' ph) in
/-- The closing in the model of the papers, for mixed advice, with words over `G'` for the T gates. -/
theorem HFast.exists_callerM_over [Enc G'] [Spelling.Polys G'] [TWords (mode := mode') (ph := ph) E] {ι : Type}
    {u a o N c L : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i}
    {t : ∀ i, Alg holeSig (Option (γ i))} (h : HFast (told u x) (mode := .plain) (ph := .all) a o N c t)
    (le : HMode.plain.Le mode') (hL : PolyU (told u x) L) (plain : ¬mode'.allow := by exact id) :
    ∃ᵈ (s : Made) (e : ℕ),
      ∀ i {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] (C : Common.QuantumCircuit G) (hC : C.WellFormed)
      (_ : a i = C.inputQubits) (_ : o i = C.outputQubits),
      (∀ σ : C.State, ∃ μ, @Alg.DistWithin _ _ _ .plain .all (t i) (C.boxM hC σ) (2⁻¹ ^ L i) μ ∧ (∀ Φ, Φ μ →
        s.oalg.CoherentWithState (G' := G') (u i) (x i) C σ
          (fun S => S.Plain ∧ ((t i).Asks holeAns HJob.Once → S.Once)) (c i)
          ((N i + 1) * (leafCount (x i) + u i + 2) ^ e) Φ) ∧
        ∀ R : ℕ, (t i).total holeAns HJob.r ≤ R →
          s.oalg.Spends (u i) (x i) (C.specWithState σ G') Template.registerCount R) ∧
      ∀ A, (letI := HMode.plain; letI := Phase.all; Follows C.inputQubits C.outputQubits A (t i)) →
        s.oalg.FollowsOver G' (2⁻¹ ^ L i) C (u
          i) (x i) A := by
  obtain ⟨_, W, n, fast, spec⟩ := h.exists_words (mode' := mode') (ph := ph) (E := E) le .given hL
  let _ := mode'
  let _ := ph
  obtain ⟨s, e, H⟩ := fast.exists_callerM G' (E := E) plain
  refine ⟨s, e, fun i _ _ _ _ C hC ha ho => ⟨fun σ => ?_, fun A follows => ?_⟩⟩
  · obtain ⟨μ, below, only⟩ := fast.exists_law i (C.boxM hC σ E)
    obtain ⟨runs, regs⟩ := (H i).2 C hC ha ho σ
    exact ⟨μ, (spec i).1.law (mode := .plain) (C.boxM hC σ) ha ho nofun μ below,
      fun Φ hΦ => (runs Φ fun ν law => only ν law ▸ hΦ).mono
        (fun _ S => ⟨S.1, fun once => S.2 ((spec i).1.once (mode := .plain) once)⟩) le_rfl le_rfl fun _ => id,
      fun R copies => regs R (((spec i).1.regs (mode := .plain)).trans copies)⟩
  · obtain ⟨script, out, n, δ, small, printed, shown⟩ :=
      Follows.words G' hC (spec i).2.2 le follows (spec i).2.1
    exact ⟨script, out, n, δ, small, printed, fun κ input given => ((H i).1 κ input given).mono
      fun l y _ run result => ⟨y, Behavior.to_loose (shown _ _ _ run), result⟩⟩

end QL
