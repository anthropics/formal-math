/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Units.Single
public import QLStatement.Base.Tie.Given.Control
public import QL.Quantum.Listing.Trusted.Template
import QL.Comb.Fun

/-! # The job of a template carries the template out step by step -/

public section

namespace QL

open Common Matrix Function Staged

variable {G : Type} [Gates G] [Gates.Matrices G] {a o w r : ℕ} {𝓑 : Plug} {rev : Prop} {outs : List (Fin w)} {k : Fin r}

namespace Stepwise

/-- The basis states of the qubits and the registers. -/
abbrev State (𝓑 : Plug) (w r : ℕ) : Type := (Fin w → Bool) × (Fin r → 𝓑.T)

/-- Their places. -/
@[expose] def spot : Layout (𝓑.Place Unit (Fin w) (Fin r)) fun _ : Unit => (Fin w → Bool) × (Fin r → 𝓑.T) :=
  fun p => some ((), p.2.1, 𝓑.emb ∘ p.2.2)

private theorem apart_spot : Apart (spot (𝓑 := 𝓑) (w := w) (r := r)) := by
  rintro ⟨⟨⟩, y, g⟩ ⟨⟨⟩, y', g'⟩ _ ⟨⟩ e
  obtain ⟨bits, regs⟩ := Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).2
  obtain rfl : y' = y := bits
  obtain rfl : g' = g := 𝓑.emb.injective.comp_left regs
  rfl

theorem carries_id [Lined (Fin w)] :
    𝓑.Carries a o rev ([] : HCirc (Fin w) (Fin r)) (fun _ : Unit => map id) spot spot :=
  Compiles.relabel (fun _ => .refl _) apart_spot fun _ _ => rfl

/-- Each wire holds its bit. -/
private theorem carries_clean [Lined (Fin w)] :
    𝓑.Carries a o rev ([] : HCirc (Fin w) (Fin r)) (fun _ : Unit => cleanBut (·.1) (·.2)) spot spot := by
  refine .only ⟨rfl, apart_spot, ?_, ?_⟩
  · rintro (i | k)
    · obtain ⟨path, entry⟩ := BinaryTree.exists_path (β := fun _ => Bool) i
      refine .inl ⟨(path, 0), ?_⟩
      rintro ⟨_, p⟩ _ ⟨⟩
      change p.1 i = (enc p.1).bitAt _
      rw [BinaryTree.bitAt, entry]
      cases p.1 i <;> rfl
    · refine .inr ?_
      rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨_, _, same⟩) _ ⟨⟩ _ ⟨⟩
      exact congrArg (fun g => 𝓑.see (𝓑.emb (g k.1)) k.2) same
  · rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨p, p', same⟩) _ ⟨⟩ _ ⟨⟩
    exact ⟨rfl, fun k => (show p.2 = p'.2 from same) ▸ 𝓑.unseen_refl _⟩

/-- The qubits stand in a row, and nothing else is left. -/
theorem carries_seen : 𝓑.Carries a o False ([] : HCirc (Fin w) (Fin r))
    (fun _ : Unit => holdsBits (·.1) ⨾ cleanBut (·.1) (·.2)) spot spot :=
  .seq (p := [])
    (Acts.holds_firstOf Sum.inl_injective Lined.keeps_inl.straight_firstOf apart_spot (by rintro _ _ ⟨⟩ _; rfl))
    carries_clean

/-- The gates are applied to `|0⟩`, and the qubits are measured. -/
theorem tries_of_carries {D : HCirc (Fin w) (Fin r)} {C : Staged (State 𝓑 w r) (State 𝓑 w r)}
    (h : 𝓑.Carries a o False D (fun _ : Unit => C) spot spot) : (HJob.mk w r D).Tries 𝓑 a o id
      (.born (map (fun _ => (fun _ => false, fun _ => 𝓑.blank)) ⨾ C) fun p => .ofFn p.1) := by
  refine ⟨spot, ?_, by rintro t _ ⟨⟩; rfl⟩
  refine .settled id (.seq (p := []) (.step ⟨.map (f := fun _ _ => (fun _ => false, fun _ => 𝓑.blank))
    (fun _ _ _ _ => by simp) apart_spot fun _ _ y hy => ⟨y.2, ?_, rfl⟩, False.elim⟩) h) (fun _ => .inl rfl)
    (fun _ => .inl rfl) fun _ _ _ _ _ => rfl
  cases hy
  simp [spot, comp_def, 𝓑.emb_blank]

end Stepwise

open Stepwise

variable (G) in
/-- Beside the box, the gates of `G` act by their matrices. -/
@[expose] def HBox.Knows [Spelling G] (β : HBox a o) : Prop := ∀ {w r} (g : Placed w G) ψ (y : BitVec w) h,
  (HCirc.of (ρ := Fin r) g.hgates).act β ψ ((y[·]), h) = (g.operator *ᵥ fun z : BitVec w => ψ ((z[·]), h)) y

/-- What lies outside the wires `outs` and the register `k`. -/
private abbrev Rest (𝓑 : Plug) (outs : List (Fin w)) (k : Fin r) : Type :=
  ({i // i ∉ outs} → Bool) × ({j // j ≠ k} → 𝓑.T)

private noncomputable def Rest.wires (x : Rest 𝓑 outs k) : Fin w → Bool :=
  Function.extend Subtype.val x.1 fun _ => false

private noncomputable def Rest.regs (x : Rest 𝓑 outs k) : Fin r → 𝓑.T :=
  Function.extend Subtype.val x.2 fun _ => 𝓑.blank

private theorem Rest.wires_val (x : Rest 𝓑 outs k) (i : {i // i ∉ outs}) : x.wires i = x.1 i :=
  Subtype.val_injective.extend_apply ..

private theorem Rest.regs_val (x : Rest 𝓑 outs k) (j : {j // j ≠ k}) : x.regs j = x.2 j :=
  Subtype.val_injective.extend_apply ..

variable [HMode] [Phase]

/-- A gate that permutes the basis states. -/
private theorem carries_map [Lined (Fin w)] {g : HGate (Fin w) (Fin r)} (wf : g.WF a o) {f : State 𝓑 w r → State 𝓑 w r}
    (inv : f.Involutive) {F} (act : g.act (𝓑.box a o) = .funLeft ℂ ℂ F) (back : F.Injective)
    (same : ∀ p, F (p.1, 𝓑.emb ∘ p.2) = ((f p).1, 𝓑.emb ∘ (f p).2)) :
    𝓑.Carries a o True (.of [g]) (fun _ : Unit => map f) spot spot := by
  classical
  refine .moves (HCirc.all_of.2 (List.forall_mem_singleton.2 wf)) (fun _ => inv.bijective)
    (place := fun _ p => (p.1, 𝓑.emb ∘ p.2)) (place' := fun _ p => (p.1, 𝓑.emb ∘ p.2)) apart_spot apart_spot
    fun _ p => funext fun z => ?_
  have source : (p.1, 𝓑.emb ∘ p.2) = F ((f p).1, 𝓑.emb ∘ (f p).2) := by rw [same, inv]
  change g.act (𝓑.box a o) (Amp.ket (p.1, 𝓑.emb ∘ p.2)) z = _
  simp only [act, source, LinearMap.funLeft_apply, Amp.ket, Pi.single_apply, back.eq_iff]
  congr

private theorem carries_gate [Spelling G] [Lined (Fin w)] [Gates.Lawful G] {g : Placed w G}
    (wf : (HCirc.of (ρ := Fin r) g.hgates).WF a o) (gates : (𝓑.box a o).Knows G) :
    𝓑.Carries a o True (.of (ρ := Fin r) g.hgates)
      (fun _ : Unit => beside (step (g.operator.submatrix .ofFnLE .ofFnLE))) spot spot := by
  let swap : State 𝓑 w r ≃ Σ _ : Fin r → 𝓑.T, Fin w → Bool := (Equiv.prodComm ..).trans (Equiv.sigmaEquivProd ..).symm
  exact Compiles.renamed (fun _ => swap) (fun _ => swap.symm) apart_spot apart_spot (.ctl (.step
    (Plug.applies_words wf (gates g) g.isUnitary (Crypto.bitsEquiv _).symm
      (bits := id) (Crypto.bitsEquiv _).right_inv (g := fun x : Σ _ : Unit, Fin r → 𝓑.T => 𝓑.emb ∘ x.2)
      fun _ _ e => congrArg (Sigma.mk ()) (𝓑.emb.injective.comp_left e))))

/-- A basis state consists of `Rest` and of what the call acts on. -/
private noncomputable def split (len : outs.length = o) (nodup : outs.Nodup) :
    State 𝓑 w r ≃ Rest 𝓑 outs k × (Fin o → Bool) × 𝓑.T where
  toFun p := ((fun i => p.1 i, fun j => p.2 j), Gate.read o outs p.1, p.2 k)
  invFun q := (Gate.put outs q.2.1 q.1.wires, update q.1.regs k q.2.2)
  left_inv p := by
    refine Prod.ext (.trans (funext fun i => ?_) (Gate.put_read len)) (update_eq_iff.2 ⟨rfl, fun j ne => ?_⟩)
    · exact ite_congr rfl (fun _ => rfl) fun off => Rest.wires_val _ ⟨i, off⟩
    · exact Rest.regs_val _ ⟨j, ne⟩
  right_inv q := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
      (Prod.ext (Gate.read_put len nodup _) (update_self ..))
    exacts [(ite_eq_right i.2).trans (q.1.wires_val i), (update_of_ne j.2 ..).trans (q.1.regs_val j)]

omit [HMode] [Phase] in
private theorem carries_call [Lined (Fin w)] [Among] (good : 𝓑.Good a o) {inv ins}
    (wf : Gate.Ports a o ins outs) :
    𝓑.Carries a o True (.of [.call inv ins outs k])
      (fun _ : Unit => (Template.Step.call (G := G) inv ins outs k).staged (𝓑.socket a o)) spot spot := by
  have ⟨_, length, _, distinct, _⟩ := wf
  let e := split (𝓑 := 𝓑) (k := k) length distinct
  let parts : Layout (𝓑.Place Unit (Fin w) (Fin r)) fun _ : Unit => Rest 𝓑 outs k × (Fin o → Bool) × 𝓑.T :=
    fun q => spot ⟨(), e.symm q.2⟩
  have apart : Apart parts := fun ⟨_, q⟩ ⟨_, q'⟩ _ h h' =>
    congrArg _ (e.symm.injective (eq_of_heq (Sigma.mk.inj (apart_spot _ _ _ h h')).2))
  have forth : Compiles ((𝓑.acts a o _ _).hardware Unit True) [] (fun _ : Unit => map e) spot parts :=
    Compiles.relabel (fun _ => e) apart_spot fun _ p => congrArg (spot ⟨(), ·⟩) (e.symm_apply_apply p)
  have called := good.call (ins := ins) (outs := outs) (k := k) wf (X := Σ _ : Unit, Rest 𝓑 outs k) (fun _ => ())
    (fun x => x.2.wires) (fun x => 𝓑.emb ∘ x.2.regs) fun x x' wires regs _ => congrArg (Sigma.mk ()) <| Prod.ext
      (funext fun i => by simpa only [Rest.wires_val] using wires i i.2)
      (funext fun j => by simpa only [Function.comp_apply, Rest.regs_val, 𝓑.emb.apply_eq_iff_eq] using regs j j.2)
  simp only [← comp_update] at called
  let copy (x : Rest 𝓑 outs k) := 𝓑.text (o := o) (Gate.read a ins x.wires)
  have directed : 𝓑.Carries a o True (.of [.call inv ins outs k])
      (fun x : Σ _ : Unit, Rest 𝓑 outs k => bif inv then (copy x.2).adj else copy x.2)
      (fun q => parts ⟨(), q.1.2, q.2⟩) fun q => parts ⟨(), q.1.2, q.2⟩ := by
    cases inv
    exacts [called, called.adj]
  have middle := Compiles.renamed (fun _ : Unit => (Equiv.sigmaEquivProd ..).symm) (fun _ => Equiv.sigmaEquivProd ..)
    apart apart (.ctl (C := fun _ x => bif inv then (copy x).adj else copy x) directed)
  have whole := forth.seq (middle.seq (Compiles.adj Plug.run_adj_adj forth))
  rw [Plug.Carries, ← List.append_nil (𝓑.list _)]
  exact whole

variable [Spelling G] [Gates.Lawful G] [Among] (good : 𝓑.Good a o) (gates : (𝓑.box a o).Knows G)
include good gates

theorem Stepwise.carries_step [Lined (Fin w)] {s : Template.Step w r G} (wf : ∀ g ∈ s.hgates, g.WF a o) :
    𝓑.Carries a o rev (.of s.hgates) (fun _ : Unit => s.staged (𝓑.socket a o)) spot spot := by
  classical
  refine Compiles.forget (rev' := True) ?_ fun _ => trivial
  cases s with
  | gate g => exact carries_gate (HCirc.all_of.2 wf) gates
  | call => exact carries_call good (wf _ (.head _)).2
  | zero k t =>
    refine carries_map (wf _ (.head _)) (fun p => by simp) rfl (Involutive.injective fun p => by simp) fun p => ?_
    simp [← 𝓑.emb_blank]
  | swap c k k' =>
    refine carries_map (wf _ (.head _)) (fun p => ?_) rfl (Involutive.injective fun p => ?_) fun p => ?_
    all_goals cases e : p.1 c <;> simp [comp_def]

private theorem carries_stages [Lined (Fin w)] {seen} (shown : 𝓑.Carries a o rev [] (fun _ : Unit => seen) spot spot)
    {l : List (Template.Step w r G)} (wf : ∀ g ∈ l.flatMap Template.Step.hgates, g.WF a o) :
    𝓑.Carries a o rev (.of (l.flatMap Template.Step.hgates)) (fun _ : Unit => Template.stages (𝓑.socket a o) seen l)
      spot spot := by
  induction l with
  | nil => simpa [Plug.Carries, Plug.list] using! carries_id
  | cons s l ih =>
    rw [List.flatMap_cons, List.forall_mem_append] at wf
    have both : 𝓑.list (.of (s.hgates ++ l.flatMap Template.Step.hgates)) =
        𝓑.list (.of s.hgates) ++ 𝓑.list (.of (l.flatMap Template.Step.hgates)) := by simp [Plug.list]
    rw [Plug.Carries, List.flatMap_cons, both]
    exact .seq (carries_step good gates wf.1) (.seq (p := []) shown (ih wf.2))

/-- The job of a template carries the template out. -/
theorem Common.Template.tries [Hosts G] {T : Template G} (wf : T.WellFormed a o) (allow : HMode.allow := by trivial) :
    T.job.Tries 𝓑 a o id (T.trial (𝓑.socket a o)) :=
  tries_of_carries (carries_stages good gates carries_seen (HCirc.all_of.1 (wf.job allow)))

/-! ## Units -/

variable {a' o' : ℕ} {U : HUnit a' o'} (wf : U.WF a o) {l : List (Template.Step (a' + o' + U.w) U.r G)}
  (same : l.flatMap Template.Step.hgates = U.job.gates.unroll)
include wf same

/-- The steps on all basis states of the wires. -/
private theorem HUnit.carries_wires : 𝓑.Carries a o True U.gates (fun _ : Unit => Template.stages (𝓑.socket a o)
    (holdsBits (fun p i => p.1 (.natAdd _ i)) ⨾ cleanBut (·.1) (·.2)) l)
    (fun p => some ((), p.2.1 ∘ Hole.wires .., 𝓑.emb ∘ p.2.2))
    fun p => some ((), p.2.1 ∘ Hole.wires .., 𝓑.emb ∘ p.2.2) := by
  let e := Hole.wires a' o' U.w
  let _ : Lined (Fin (a' + o' + U.w)) := ⟨fun d i j => Lined.next d (e.symm i) (e.symm j)⟩
  have row : Lined.Keeps (Fin.natAdd (a' + o') : Fin U.w → _) :=
    .of fun _ k k' step => ⟨k, k', e.symm_apply_apply (.inr (.inr k)), e.symm_apply_apply (.inr (.inr k')), step⟩
  have others : 𝓑.Carries a o True ([] : HCirc _ (Fin U.r))
      (fun _ : Unit => holdsBits fun p i => p.1 (.natAdd (a' + o') i)) spot spot :=
    Acts.holds_firstOf (Sum.inl_injective.comp (Fin.natAdd_injective ..)) (Lined.keeps_inl.comp row).straight_firstOf
      apart_spot (by rintro _ _ ⟨⟩ _; rfl)
  have stepwise := carries_stages good gates (.seq (p := []) others carries_clean)
    (l := l) (same ▸ HCirc.All.unroll wf.job)
  have moved := stepwise.among e.symm.injective (.of fun _ _ _ => id) injective_id (fun _ _ => false)
    (fun _ _ => 𝓑.zero) id fun _ _ _ _ => id
  have listed : ((HCirc.of (l.flatMap Template.Step.hgates)).on e.symm id).unroll = U.gates.unroll := by
    have numbered : (U.gates.on e id).on e.symm id = U.gates := by
      simp only [HCirc.on_on, Equiv.symm_apply_apply, id_eq, HCirc.on_id]
    rw [HCirc.unroll_on, HCirc.unroll_of, same, ← numbered, HCirc.unroll_on]
    rfl
  have bits (y : _ → Bool) : Function.extend e.symm y (fun _ => false) = y ∘ e :=
    e.symm.injective.extend_eq (fun i => congrArg y (e.apply_symm_apply i)) fun i off => (off (e i) (by simp)).elim
  rw [Plug.Carries, Plug.list, listed] at moved
  simpa only [spot, Option.map_some, bits, extend_id, id] using! moved

/-- A unit whose gates are those of the steps `l` carries these steps out one by one. -/
theorem HUnit.carries_socket : U.Carries 𝓑 a o (Template.socket (𝓑.socket a o) l)
    ⟨Prod.map id (𝓑.emb ∘ ·), injective_id.prodMap 𝓑.emb.injective.comp_left⟩ := by
  classical
  let e := Hole.wires a' o' U.w
  let join (x : Fin a' → Bool) (q : (Fin o' → Bool) × State 𝓑 U.w U.r) : State 𝓑 (a' + o' + U.w) U.r :=
    (Fin.append (Fin.append x q.1) q.2.1, q.2.2)
  let part (p : State 𝓑 (a' + o' + U.w) U.r) : (Fin o' → Bool) × State 𝓑 U.w U.r :=
    (p.1 ∘ e ∘ .inr ∘ .inl, p.1 ∘ e ∘ .inr ∘ .inr, p.2)
  have joined x q : (join x q).1 ∘ e = Sum.elim x (Sum.elim q.1 q.2.1) := by
    funext i
    obtain i | i | i := i
    exacts [(Fin.append_left _ _ (i.castAdd _)).trans (Fin.append_left ..),
      (Fin.append_left _ _ (i.natAdd _)).trans (Fin.append_right ..), Fin.append_right ..]
  have part_join x q : part (join x q) = q := by
    simp only [part, ← comp_assoc, joined]
    rfl
  have join_part p : join (p.1 ∘ e ∘ .inl) (part p) = p :=
    Prod.ext (e.surjective.injective_comp_right ((joined ..).trans (funext (by rintro (_ | _ | _) <;> rfl)))) rfl
  let whole : Layout (𝓑.Place Unit _ _) fun _ : Fin a' → Bool => State 𝓑 (a' + o' + U.w) U.r :=
    fun p => U.tagged (p.1, p.2.1 ∘ e, 𝓑.emb ∘ p.2.2)
  let lying (q : (Fin o' → Bool) × State 𝓑 U.w U.r) := (q.1, q.2.1, 𝓑.emb ∘ q.2.2)
  let parts : Layout (𝓑.Place Unit _ _) fun _ : Fin a' → Bool => (Fin o' → Bool) × State 𝓑 U.w U.r :=
    fun q => some ((), U.at' q.1 (lying q.2))
  have placed x q : whole ⟨x, join x q⟩ = parts ⟨x, q⟩ := by
    simp only [whole, joined]
    exact ite_eq_left rfl
  have occurs x p (h : (whole ⟨x, p⟩).isSome) : join x (part p) = p := by
    have input : p.1 ∘ e ∘ .inl = x := by_contra fun off => by simp [whole, HUnit.tagged, comp_assoc, off] at h
    exact input ▸ join_part p
  have apart : Apart parts :=
    HUnit.apart_at (injective_id.prodMap (injective_id.prodMap 𝓑.emb.injective.comp_left))
  have apart' : Apart whole := fun ⟨x, p⟩ ⟨x', p'⟩ _ h h' => by
    have at₁ := occurs x p (Option.isSome_of_mem h)
    have at₂ := occurs x' p' (Option.isSome_of_mem h')
    have parted := apart ⟨x, part p⟩ ⟨x', part p'⟩ _ (by rwa [← placed, at₁]) (by rwa [← placed, at₂])
    obtain ⟨rfl, same⟩ := Sigma.mk.inj parted
    rw [← at₁, eq_of_heq same, at₂]
  have forth : Compiles ((𝓑.acts a o _ _).hardware Unit True) [] (fun x => map (join x)) parts whole := by
    refine .step ⟨.map (f := join) (fun _ _ _ _ => rfl) apart' fun x q y hy => ⟨y.2, (placed x q).trans hy, rfl⟩,
      fun _ => .map (f := fun _ => part) (fun x p q h => ?_) apart fun x p y hy => ⟨y.2, ?_, rfl⟩⟩
    · have : p = join x q ↔ q = part p := ⟨fun e => by rw [e, part_join], fun e => by rw [e, occurs x p h]⟩
      simp [this]
    · rw [← placed, occurs x p (Option.isSome_of_mem hy)]
      exact hy
  have middle := HUnit.carries_tagged (hT := wf) ((carries_wires good gates wf same).repeated
    (φ := fun _ : Fin a' → Bool => ()) (τ := id) fun _ _ => congrArg Prod.snd)
  refine ⟨Prod.ext rfl (funext fun _ => 𝓑.emb_blank), ?_⟩
  rw [Plug.Carries, ← List.append_nil (𝓑.list _)]
  exact forth.seq (middle.seq (Compiles.adj Plug.run_adj_adj forth))

end QL
