/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Plug.Plug
public import QL.Quantum.Ops.Calls.Fill
import QL.Quantum.Stages.Cut

/-! # A unit in the place of a call

The operations of the unit are the stages of the call; a template with copies of the unit carries out what the template
carries out with such calls. -/

public section

namespace QL

open Crypto Matrix Staged Function Ket

/-! ## Lists that stand for lists -/

namespace Acts

variable {G G' Λ Λ' ι ι' Θ X : Type} {O : Acts G Λ ι} {O' : Acts G' Λ' ι'} {rev : Prop} {l : List G}
  {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay : Layout (Θ × Λ) A} {lay' : Layout (Θ × Λ) B}

/-- The list `p`, met in the situation `s`, is carried out by the list `f s p`. -/
theorem mirror {σ : Type} {next : List G → σ → σ} {ok : σ → List G → Prop} {f : σ → List G → List G'}
    {view : Λ → Λ'} {wire : ι → ι'} (seen : Sees O O' (fun _ : Unit => view) wire)
    (next_append : ∀ p q s, next (p ++ q) s = next q (next p s))
    (ok_append : ∀ p q s, ok s (p ++ q) → ok s p ∧ ok (next p s) q)
    (f_append : ∀ s p q, f s (p ++ q) = f s p ++ f (next p s) q) (nil : ∀ s, next [] s = s ∧ f s [] = [])
    (run : ∀ s p, ok s p → ∀ ψ, O'.run (f s p) (push view ψ) = push view (O.run p ψ))
    (undo : ∀ s p, ok s p → (∀ χ, O'.run (O'.adj (f s p)) (O'.run (f s p) χ) = χ) ∧
      ∀ ψ, O.run p (O.run (O.adj p) ψ) = ψ)
    (h : Compiles (O.hardware Θ rev) l C lay lay') (s : σ) (hl : ok s l)
    (idles : O.Plain := by exact ⟨fun _ => trivial⟩) (plain : O'.Plain := by exact ⟨fun _ => trivial⟩)
    (defers : O'.Defers := by exact ⟨trivial⟩) (blind : O'.writes = none := by rfl) :
    Compiles (O'.hardware Θ rev) (f s l) C
      (fun a => (lay a).map (Prod.map id view)) fun b => (lay' b).map (Prod.map id view) := by
  have tells : Tells (fun _ : Unit => view) (fun _ : Θ => ()) id := fun _ _ _ => id
  refine (h.cut (H := O.hardware Θ rev) (H' := O'.hardware Θ rev) (next := next) (R := fun s p p' => p' = f s p)
    (see := fun _ => .map (Prod.map id view)) (ok := ok) next_append ok_append
    (by rintro _ _ _ _ _ rfl rfl; exact (f_append ..).symm) (fun _ _ _ _ => id) (.inl fun _ _ => rfl)
    (fun s p _ _ _ _ _ _ hp h => ⟨_, rfl, seen.applies tells h.1 (fun _ => run s p hp) fun _ g _ => plain.plain g,
      fun r => seen.applies tells (h.2 r) (fun _ ψ => ?_) fun _ g _ => plain.plain g⟩)
    (fun s _ _ _ _ _ h => h.1 ▸ ⟨(nil s).1, _, rfl, (nil s).2 ▸ seen.shows tells h⟩)
    (fun s _ _ _ _ _ _ h => h.1 ▸ ⟨(nil s).1, _, rfl, (nil s).2 ▸ seen.leaves tells h⟩) s hl
    (guards := fun _ _ _ _ _ _ _ _ _ => and_self_iff.2 fun _ hc => nomatch blind ▸ hc)).elim fun _ c => c.1 ▸ c.2
  conv_lhs => rw [← (undo s p hp).2 ψ, ← run s p hp, (undo s p hp).1]

open Classical in
/-- A list that does nothing. -/
private theorem idle (apart : Apart lay) (forth : ∀ ψ, O.run l ψ = ψ) (back : ∀ ψ, O.run (O.adj l) ψ = ψ)
    (plain : O.Plain := by exact ⟨fun _ => trivial⟩) : (O.hardware Θ rev).applies l (fun _ => 1) lay lay :=
  ⟨.idle apart forth, fun _ => by simpa using Applies.idle apart back⟩

/-- An operator that preserves norms and is seen on the states `G s` leaves no amplitude elsewhere. -/
theorem _root_.QL.Pulls.pushes {S S' : Type} [Fintype S] [Fintype S'] {L' : (S' → ℂ) →ₗ[ℂ] S' → ℂ} {G : S → S'}
    {L : (S → ℂ) →ₗ[ℂ] S → ℂ} (h : Pulls L' G L) (inj : G.Injective) (norm' : ∀ χ, Quantum.nsq (L' χ) = Quantum.nsq χ)
    (norm : ∀ ψ, Quantum.nsq (L ψ) = Quantum.nsq ψ) (ψ) : L' (push G ψ) = push G (L ψ) := by
  classical
  have seen : L' (push G ψ) ∘ G = L ψ := (h _).trans (congrArg L (extend_comp inj ..))
  rw [push_eq_mulVec inj (L ψ), ← seen]
  exact eq_funMatrix_of_nsq inj (by
    rw [seen, norm, norm', push_eq_mulVec inj, Quantum.nsq_mulVec_of_isometry _ (funMatrix_isometry inj)])

end Acts

variable [HMode] [Phase] {a o a' o' : ℕ} {ι ρ Θ X : Type} {𝓑 : Plug}

/-- The inverse list undoes the list. -/
theorem Plug.run_adj [DecidableEq ι] [DecidableEq ρ] [Lined ι] {l : List (HGate ι ρ × ℕ)}
    (wf : ∀ g ∈ l, g.1.WF a o) :
    (∀ ψ, (𝓑.acts a o ι ρ).run ((𝓑.acts a o ι ρ).adj l) ((𝓑.acts a o ι ρ).run l ψ) = ψ) ∧
      ∀ ψ, (𝓑.acts a o ι ρ).run l ((𝓑.acts a o ι ρ).run ((𝓑.acts a o ι ρ).adj l) ψ) = ψ := by
  induction l with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons g l ih =>
    have ih := ih fun g hg => wf g (.tail _ hg)
    have one : (HCirc.of [g.1]).WF a o := HCirc.all_of.2 (List.forall_mem_singleton.2 (wf g (.head _)))
    have back : (𝓑.acts a o ι ρ).run ((𝓑.acts a o ι ρ).adj [g]) = (HCirc.of [g.1]).adj.act (𝓑.stage a o g.2) :=
      (congrArg _ (by simp [Acts.adj, acts])).trans ((run_map g.1.inv g.2).trans
        (HCirc.act_congr _ (by simp [HCirc.unroll_adj])))
    simp only [← List.singleton_append (l := l), Acts.adj_append, Acts.run_append, ih.1, back]
    exact ⟨fun ψ => one.act_adj_act (β := 𝓑.stage a o g.2) ψ,
      fun ψ => (congrArg _ (one.act_act_adj (β := 𝓑.stage a o g.2) _)).trans (ih.2 ψ)⟩

/-- A list that applies the unitary operator `M x` to the basis states `z x s`. -/
theorem Plug.applies_of_push [DecidableEq ι] [DecidableEq ρ] [Lined ι] {l : List (HGate ι ρ × ℕ)}
    (wf : ∀ g ∈ l, g.1.WF a o) {S : Type} [Fintype S] [DecidableEq S] {z : X → S → (ι → Bool) × (ρ → 𝓑.W)}
    (apart : Apart fun p : Σ _ : X, S => some ((), z p.1 p.2)) {M : X → Matrix S S ℂ} (unitary : ∀ x, IsUnitary (M x))
    (run : ∀ x ψ, (𝓑.acts a o ι ρ).run l (Acts.push (z x) ψ) = Acts.push (z x) (M x *ᵥ ψ)) :
    ((𝓑.acts a o ι ρ).hardware Unit True).applies l M (fun p => some ((), z p.1 p.2))
      fun p => some ((), z p.1 p.2) := by
  have inj x : (z x).Injective := fun s s' e => sigma_mk_injective (apart ⟨x, s⟩ ⟨x, s'⟩ _ rfl (by rw [e]))
  have every {l} {M : X → Matrix S S ℂ}
      (h : ∀ x ψ, (𝓑.acts a o ι ρ).run l (Acts.push (z x) ψ) = Acts.push (z x) (M x *ᵥ ψ)) :
      (𝓑.acts a o ι ρ).Applies l M (fun p => some ((), z p.1 p.2)) fun p => some ((), z p.1 p.2) := by
    refine ⟨apart, ?_, by unmeasured⟩
    rintro x s _ ⟨⟩
    refine ⟨.univ, z x, by simp, fun _ _ => rfl, ?_⟩
    simp only [← Acts.push_ket (inj x), h, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun v => by simp [Amp.ket, Pi.single_apply])
  refine ⟨every run, fun _ => every fun x ψ => ?_⟩
  conv_lhs => rw [← one_mulVec ψ, ← mul_eq_one_comm.1 (unitary x), ← mulVec_mulVec, ← run, (run_adj wf).1]

/-! ## The stages of a unit -/

/-- `v` for the numbers `a'`, `o'`, and `d` for the others. -/
@[expose] def onlyAt {F : ℕ → ℕ → Type*} (v : F a' o') (d : ∀ a o, F a o) (a o : ℕ) : F a o :=
  if h : a' = a ∧ o' = o then h.1 ▸ h.2 ▸ v else d a o

/-- The plug with `n` stages and the second subroutine `α`, whose text is `t`. -/
@[expose, reducible] def Plug.along (𝓑 : Plug) (n : ℕ) (α : ℕ → ∀ {a o : ℕ}, (Fin a → Bool) →
    {U : Matrix ((Fin o → Bool) × 𝓑.W) ((Fin o → Bool) × 𝓑.W) ℂ // IsUnitary U})
    (t : ∀ {a o : ℕ}, (Fin a → Bool) → Staged ((Fin o → Bool) × 𝓑.T) ((Fin o → Bool) × 𝓑.T)) : Plug :=
  { 𝓑 with len := n, alt := α, text₂ := t }

namespace HUnit

variable (T : HUnit a' o') (𝓑)

/-- The unit that consists of the operation number `i`. -/
@[expose] def slice (i : ℕ) : HUnit a' o' := ⟨T.w, T.r, .of (((𝓑.list T.gates)[i]?).toList.map Prod.fst)⟩

/-- The stage to which the operation number `i` belongs. -/
@[expose] def level (i : ℕ) : ℕ := ((𝓑.list T.gates)[i]?).elim 0 Prod.snd

variable {T}

theorem WF.slice (hT : T.WF a o) (i : ℕ) : (T.slice 𝓑 i).WF a o := by
  have mem (g) (hg : g ∈ ((𝓑.list T.gates)[i]?).toList.map Prod.fst) : g ∈ T.gates.unroll := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
    exact Plug.fst_mem_of_mem_list (List.mem_of_getElem? (Option.mem_toList.1 hp))
  exact ⟨HCirc.all_of.2 fun g hg => hT.wf.unroll g (mem g hg), HCirc.all_of.2 fun g hg => hT.reads.unroll g (mem g hg)⟩

variable (hT : T.WF a o) (𝓢 : Socket a' o') (e : 𝓢.W ↪ (Fin T.w → Bool) × (Fin T.r → 𝓑.W))
  (he : e 𝓢.zero = (fun _ => false, fun _ => 𝓑.zero))

/-- The unit in the place of a call, with the text `𝓢`; `e` says how the register of `𝓢` lies. -/
@[expose, reducible] noncomputable def plug : Plug where
  W := (Fin T.w → Bool) × (Fin T.r → 𝓑.W)
  zero := (fun _ => false, fun _ => 𝓑.zero)
  adv := tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => 𝓑.adv)
  nsq_adv := by simp [𝓑.nsq_adv]
  env := 𝓑.env
  len := (𝓑.list T.gates).length
  V i := @onlyAt _ _ (fun a o => (Fin a → Bool) → Matrix ((Fin o → Bool) × _) ((Fin o → Bool) × _) ℂ)
    ((T.slice 𝓑 i).mat (𝓑.stage a o (T.level 𝓑 i))) fun _ _ _ => 1
  unitary i _ _ x := by
    unfold onlyAt
    split
    · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
      exact (hT.slice 𝓑 i).isUnitary ..
    · exact .one
  T := 𝓢.W
  emb := e
  blank := 𝓢.zero
  emb_blank := he
  text := @onlyAt _ _ (fun a o => (Fin a → Bool) → Staged ((Fin o → Bool) × 𝓢.W) ((Fin o → Bool) × 𝓢.W)) 𝓢.circuit
    fun _ _ _ => map id
  Bit := Fin T.w ⊕ Fin T.r × 𝓑.Bit
  see w := Sum.elim w.1 fun k => 𝓑.see (w.2 k.1) k.2
  see_zero := by rintro (_ | k); exacts [rfl, 𝓑.see_zero k.2]
  lined := inferInstance
  unseen w w' := ∀ k, 𝓑.unseen (w.2 k) (w'.2 k)
  unseen_refl _ _ := 𝓑.unseen_refl _

theorem text_plug : (plug 𝓑 hT 𝓢 e he).text = 𝓢.circuit := dite_eq_left ⟨rfl, rfl⟩

private theorem V_plug (i : ℕ) : (plug 𝓑 hT 𝓢 e he).V i = (T.slice 𝓑 i).mat (𝓑.stage a o (T.level 𝓑 i)) :=
  dite_eq_left ⟨rfl, rfl⟩

theorem socket_plug : (plug 𝓑 hT 𝓢 e he).socket a' o' = 𝓢 := congrArg (Socket.mk 𝓢.W 𝓢.zero) (text_plug ..)

private theorem act_plug [DecidableEq ι] [DecidableEq ρ] [Lined ι] (g : HGate ι ρ) (i ψ) :
    ((plug 𝓑 hT 𝓢 e he).acts a' o' ι ρ).act (g, i) ψ =
      g.act ((T.slice 𝓑 i).box (hT.slice 𝓑 i) (𝓑.stage a o (T.level 𝓑 i))) ψ := by
  have same {β : HBox a' o'} {V u} (e : β.V = V) (one : β.alt = fun x => ⟨β.V x, β.unitary x⟩) (ψ) :
      g.act β ψ = g.act { β with V := V, unitary := u, alt x := ⟨V x, u x⟩ } ψ := by
    subst e
    rw [← one]
  exact same (β := (plug 𝓑 hT 𝓢 e he).stage a' o' i) (V_plug 𝓑 hT 𝓢 e he i) rfl ψ

omit [HMode] [Phase] in
private theorem act_slice {i : ℕ} {g} (hg : (𝓑.list T.gates)[i]? = some g) :
    (T.slice 𝓑 i).gates.act (𝓑.stage a o (T.level 𝓑 i)) = (𝓑.acts a o _ _).act g := by
  rw [level, hg]
  exact HCirc.act_congr (D := .of [g.1]) _ (by simp [slice, hg])

omit [HMode] [Phase] in
private theorem act_slice_of_le {i : ℕ} (hi : (𝓑.list T.gates).length ≤ i) (β : HBox a o) :
    (T.slice 𝓑 i).gates.act β = .id :=
  HCirc.act_congr (D := .of []) _ (by simp [slice, List.getElem?_eq_none hi])

/-- The stages together are the unit; further stages do nothing. -/
theorem upTo_plug {n m α t} (hn : (𝓑.list T.gates).length ≤ n) (x) :
    ((plug 𝓑 hT 𝓢 e he).along m α t).upTo x n = T.mat (𝓑.box a o) x := by
  have part (χ n) : ((plug 𝓑 hT 𝓢 e he).along m α t).upTo x n *ᵥ (χ ∘ T.at' x) =
      (𝓑.acts a o _ _).run ((𝓑.list T.gates).take n) χ ∘ T.at' x := by
    induction n with
    | zero => exact one_mulVec _
    | succ n ih =>
      have step := (hT.slice 𝓑 n).act_at (𝓑.stage a o (T.level 𝓑 n)) x
        ((𝓑.acts a o _ _).run ((𝓑.list T.gates).take n) χ)
      have layer : ((plug 𝓑 hT 𝓢 e he).along m α t).V n = _ := V_plug 𝓑 hT 𝓢 e he n
      rw [Plug.upTo, ← mulVec_mulVec, ih, layer]
      refine step.symm.trans ?_
      by_cases lt : n < (𝓑.list T.gates).length
      · rw [act_slice 𝓑 (List.getElem?_eq_getElem lt), List.take_succ_eq_append_getElem lt, Acts.run_append]
        rfl
      · rw [act_slice_of_le 𝓑 (not_lt.1 lt), List.take_of_length_le (not_lt.1 lt), List.take_of_length_le (by omega)]
        rfl
  refine Matrix.ext_of_mulVec_single fun p => ?_
  have all := part (Acts.push (T.at' x) (Pi.single p 1)) n
  rw [List.take_of_length_le hn, Plug.run_list hT.wf, hT.act_at] at all
  rwa [show Acts.push (T.at' x) (Pi.single p 1) ∘ T.at' x = _ from extend_comp (at'_injective x) ..] at all

theorem box_plug : (plug 𝓑 hT 𝓢 e he).box a' o' = T.box hT (𝓑.box a o) := by
  have same := funext (upTo_plug 𝓑 hT 𝓢 e he (m := (plug 𝓑 hT 𝓢 e he).len)
    (α := (plug 𝓑 hT 𝓢 e he).alt) (t := (plug 𝓑 hT 𝓢 e he).text) le_rfl)
  unfold Plug.box Plug.part box
  congr 1
  exact funext fun x => Subtype.ext (congrFun same x)

/-- The wires and registers of the unit, as a call sees them. -/
private def seen (T : HUnit a' o') {W : Type} : (Fin a' ⊕ Fin o' ⊕ Fin T.w → Bool) × (Fin T.r → W) ≃
    (Fin a' ⊕ Fin o' → Bool) × (Unit → (Fin T.w → Bool) × (Fin T.r → W)) where
  toFun p := (p.1 ∘ Sum.map id .inl, fun _ => (p.1 ∘ .inr ∘ .inr, p.2))
  invFun p := T.at' (p.1 ∘ .inl) (p.1 ∘ .inr, p.2 ())
  left_inv p := Prod.ext (funext (by rintro (_ | _ | _) <;> rfl)) rfl
  right_inv p := Prod.ext (funext (by rintro (_ | _) <;> rfl)) rfl

private theorem act_call₀ {β : HBox a o} (ψ : HAmp _ _ β.W) : (Plug.call₀ a' o').act (T.box hT β)
    (Acts.push T.seen ψ) = Acts.push T.seen (T.gates.act β ψ) := by
  refine funext fun z => ?_
  obtain ⟨p, rfl⟩ := T.seen.surjective z
  have read {n} (e : Fin n → Fin a' ⊕ Fin o') (y) : Gate.read n (.ofFn e) y = y ∘ e :=
    funext fun k => by simp [Gate.read]
  have seen_apply (χ : HAmp _ _ β.W) (y) : Acts.push T.seen χ (T.seen y) = χ y := T.seen.injective.extend_apply ..
  have seen (u) : Acts.push T.seen ψ (Gate.put (.ofFn .inr) u.1 (T.seen p).1, update (T.seen p).2 () u.2) =
      (ψ ∘ T.at' (p.1 ∘ .inl)) u := by
    refine .trans (congrArg _ (Prod.ext (funext ?_) (funext fun () => update_self () u.2 (T.seen p).2)))
      (seen_apply ψ (T.at' (p.1 ∘ .inl) u))
    rintro (i | i)
    · exact ite_eq_right (by simp)
    · exact congrFun ((read _ _).symm.trans (Gate.read_put (by simp) (List.nodup_ofFn.2 Sum.inr_injective) u.1)) i
  refine (HGate.act_call (β := T.box hT β) ..).trans ?_
  rw [seen_apply, read, read]
  exact (congrFun ((congrArg _ (funext seen)).trans (hT.act_at β _ ψ).symm) _).trans (congrArg _ (T.seen.left_inv p))

/-- The stages of the unit carry out the text, whatever the second subroutine is; further stages do nothing. -/
theorem stages_plug (h : T.Carries 𝓑 a o 𝓢 e) {n α t} (hn : (𝓑.list T.gates).length ≤ n) :
    ((plug 𝓑 hT 𝓢 e h.1).along n α t).Stages a' o' := by
  intro X Θ inp τ inj
  let _ := Lined.apart (Fin a' ⊕ Fin o')
  have act i ψ : (((plug 𝓑 hT 𝓢 e h.1).along n α t).acts a' o' _ _).act (Plug.call₀ a' o', i) (Acts.push T.seen ψ) =
      Acts.push T.seen ((T.slice 𝓑 i).gates.act (𝓑.stage a o (T.level 𝓑 i)) ψ) :=
    ((act_plug 𝓑 hT 𝓢 e h.1 ..).trans (act_call₀ (hT.slice 𝓑 i) (β := 𝓑.stage a o _) ψ) :)
  have wf : (Plug.call₀ a' o').WF a' o' := ⟨nofun, Plug.ports₀⟩
  let O := ((plug 𝓑 hT 𝓢 e h.1).along n α t).acts a' o' (Fin a' ⊕ Fin o') Unit
  have sees : (𝓑.acts a o _ _).Sees O (fun _ : Unit => T.seen) (Sum.elim (Sum.elim (.inl ∘ .inl)
      (Sum.elim (.inl ∘ .inr) fun j => .inr ((), .inl j))) fun k => .inr ((), .inr k)) := by
    refine .fixed T.seen.injective (by rintro ((_ | _ | _) | _) ((_ | _ | _) | _) <;> simp)
      (by rintro y ((_ | _ | _) | _) <;> rfl) (fun _ row => Lined.Straight.map row (.of ?_)) ?_ fun _ _ near _ => near
    · rintro d _ _ (⟨k, l, rfl, rfl, step⟩ | step)
      exacts [.inr ⟨rfl, .inl step⟩, .inr ⟨rfl, .inr step⟩]
    · rintro ((i | i) | ⟨_, i | i⟩) off <;> refine (off ?_).elim
      exacts [⟨.inl (.inl i), rfl⟩, ⟨.inl (.inr (.inl i)), rfl⟩, ⟨.inl (.inr (.inr i)), rfl⟩, ⟨.inr i, rfl⟩]
  have part {s p} (hp : p <+: (𝓑.list T.gates).drop s) g (hg : g ∈ p) : g.1.WF a o :=
    hT.wf.unroll _ (Plug.fst_mem_of_mem_list (List.mem_of_mem_drop (hp.subset hg)))
  have moved := Acts.mirror (next := fun p s => s + p.length) (ok := fun s p => p <+: (𝓑.list T.gates).drop s)
    (f := fun s p => (List.range' s p.length).map (Plug.call₀ a' o', ·)) sees (by simp [add_assoc])
    (fun p q s ⟨t, ht⟩ => ⟨⟨q ++ t, by simpa using ht⟩, t, by simp [← List.drop_drop, ← ht]⟩)
    (fun s p q => by rw [List.length_append, ← List.range'_append_1, List.map_append]) (by simp) (fun s p hp ψ => ?_)
    (fun s p hp => ⟨(Plug.run_adj (List.forall_mem_map.2 fun _ _ => wf)).1, (Plug.run_adj (part hp)).2⟩)
    (h.2.repeated inj) 0 (by simp)
  · have idle (l : List ℕ) (late : ∀ i ∈ l, (𝓑.list T.gates).length ≤ i) (χ) :
        (((plug 𝓑 hT 𝓢 e h.1).along n α t).acts a' o' _ _).run (l.map (Plug.call₀ a' o', ·)) χ = χ := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        obtain ⟨ψ, rfl⟩ : ∃ ψ, Acts.push T.seen ψ = χ := ⟨χ ∘ T.seen, funext fun z =>
          T.seen.apply_symm_apply z ▸ T.seen.injective.extend_apply ..⟩
        rw [List.map_cons, Acts.run_cons, act, act_slice_of_le 𝓑 (late i (.head _))]
        exact ih fun j hj => late j (.tail _ hj)
    have stages : List.range n = .range' 0 (𝓑.list T.gates).length ++
        .range' (𝓑.list T.gates).length (n - (𝓑.list T.gates).length) := by
      rw [List.range_eq_range', ← Nat.add_sub_cancel' hn, ← List.range'_append_1, zero_add, Nat.add_sub_cancel_left]
    have late := idle _ fun i (hi : i ∈ List.range' _ (n - (𝓑.list T.gates).length)) => (List.mem_range'_1.1 hi).1
    have whole := moved.after (Acts.idle (Acts.fuse_forward moved).apart late fun χ =>
      (congrArg _ (late χ).symm).trans ((Plug.run_adj (List.forall_mem_map.2 fun _ _ => wf)).1 χ))
    rw [show Plug.text _ = _ from text_plug 𝓑 hT 𝓢 e h.1,
      show Plug.micro _ (Plug.call₀ a' o') = (List.range n).map _ from rfl, stages, List.map_append]
    refine cast ?_ whole
    congr 1 <;> funext p <;>
      exact congrArg some (Prod.ext rfl (T.seen.apply_symm_apply (Sum.elim (inp p.1) p.2.1, fun _ => e p.2.2)))
  induction p generalizing s ψ with
  | nil => rfl
  | cons g p ih =>
    obtain ⟨t, ht⟩ := hp
    have at_s : (𝓑.list T.gates)[s]? = some g := (List.getElem?_drop (j := 0)).symm.trans (ht ▸ rfl)
    rw [List.length_cons, List.range'_succ, List.map_cons, Acts.run_cons, Acts.run_cons, ← act_slice 𝓑 at_s,
      ← ih (s + 1) ⟨t, by simp [← List.drop_drop, ← ht]⟩]
    exact congrArg _ (act s ψ)

/-- The stages of the unit carry out the text, for calls of either kind. -/
theorem good_plug [Among] (h : T.Carries 𝓑 a o 𝓢 e) (env : Among.ok 𝓑.env := by trivial) :
    (plug 𝓑 hT 𝓢 e h.1).Good a' o' :=
  ⟨stages_plug 𝓑 hT 𝓢 e h le_rfl, stages_plug 𝓑 hT 𝓢 e h le_rfl, env⟩

/-! ## Copies of the unit in the place of the calls -/

section
/-- The operations that stand for the operation `g` of a template with calls of the plug. -/
@[expose] def pieces (T : HUnit a' o') (g : HGate ι ρ × ℕ) : List (HGate (ι ⊕ ρ × T.Hid) (ρ × Fin T.r) × ℕ) :=
  g.1.flag.elim (𝓑.list (T.piece g.1)) fun _ => ((T.slice 𝓑 g.2).piece g.1).unroll.map (·, T.level 𝓑 g.2)

omit [HMode] [Phase] in
theorem micro_pieces {𝓒 : Plug} (le : (𝓑.list T.gates).length ≤ 𝓒.len) (g : HGate ι ρ) :
    (𝓒.micro g).flatMap (pieces 𝓑 T) = 𝓑.list (T.piece g) := by
  obtain ⟨k, len⟩ := Nat.exists_eq_add_of_le le
  have each {f : HGate _ _ × ℕ → List (HGate (ι ⊕ ρ × T.Hid) (ρ × Fin T.r) × ℕ)} (call : g.flag.isSome)
      (h : ∀ i p, (𝓑.list T.gates)[i]? = some p → pieces 𝓑 T (g, i) = f p) :
      (List.range 𝓒.len).map (fun i => pieces 𝓑 T (g, i)) = (𝓑.list T.gates).map f ++ .replicate k [] := by
    refine List.ext_getElem (by simp [len]) fun i _ _ => ?_
    by_cases lt : i < (𝓑.list T.gates).length
    · simpa [lt] using h i _ (List.getElem?_eq_getElem lt)
    · rw [List.getElem_append_right (by simpa using lt), List.getElem_replicate, List.getElem_map, List.getElem_range]
      rcases g with _ | ⟨_ | _⟩ | _ | _ <;> cases call
      all_goals simp [pieces, HGate.flag, piece, slice, lt, HCirc.unroll_on, HCirc.unroll_adj]
  rcases g with _ | ⟨_ | _, ins, outs, k⟩ | _ | _
  case call.false =>
    refine .trans ?_ (Plug.list_on ..).symm
    rw [Plug.micro, HGate.flag, List.flatMap_map, List.flatMap_def, List.flatMap_def]
    refine (congrArg _ (each rfl fun i p hp => ?_)).trans
      (List.flatten_append.trans ((congrArg _ List.flatten_replicate_nil).trans (List.append_nil _)))
    simp [pieces, HGate.flag, piece, HCirc.unroll_on, slice, level, hp]
    rfl
  case call.true =>
    refine .trans ?_ ((congrArg _ (Plug.adj_list (a := 0) (o := 0))).trans (Plug.list_on (D := T.gates.adj) ..).symm)
    rw [Plug.micro, HGate.flag, List.flatMap_map, List.flatMap_def, List.map_reverse, each rfl fun i p hp => ?_,
      Acts.adj, List.flatMap_assoc, List.flatMap_def, List.map_reverse, List.reverse_append, List.flatten_append,
      List.reverse_replicate, List.flatten_replicate_nil, List.nil_append]
    simp [pieces, HGate.flag, piece, HCirc.unroll_on, HCirc.unroll_adj, slice, level, hp, Plug.acts, List.flatMap_map,
      ← List.map_eq_flatMap]
    exact fun _ _ => rfl
  all_goals exact List.append_nil _

variable [DecidableEq ι] [DecidableEq ρ] [Fintype ι] [Fintype ρ] [Lined ι]

theorem run_pieces {g : HGate ι ρ × ℕ} (hg : g.1.WF a' o') : (∀ p ∈ pieces 𝓑 T g, p.1.WF a o) ∧ ∀ ψ,
    (𝓑.acts a o _ _).run (pieces 𝓑 T g) (Acts.push T.spread ψ) =
      Acts.push T.spread (((plug 𝓑 hT 𝓢 e he).acts a' o' ι ρ).act g ψ) := by
  have one : (HCirc.of [g.1]).WF a' o' := HCirc.all_of.2 (List.forall_mem_singleton.2 hg)
  have unit {U : HUnit a' o'} (hU : U.WF a o) : (∀ g' ∈ (U.piece g.1).unroll, g'.WF a o) ∧ ∀ β ψ,
      (U.piece g.1).act β (Acts.push U.spread ψ) = Acts.push U.spread (g.1.act (U.box hU β) ψ) := by
    have same : ((HCirc.of [g.1]).fill U).unroll = (U.piece g.1).unroll := by simp [HCirc.unroll_fill]
    refine ⟨same ▸ (one.fill hU).unroll, fun β ψ => ?_⟩
    rw [← HCirc.act_congr β same]
    exact (one.pulls_fill hU β).pushes spread_injective (one.fill hU).nsq_act (one.nsq_act (β := U.box hU β)) ψ
  obtain ⟨_ | _ | _ | _, i⟩ := g
  case call =>
    refine ⟨List.forall_mem_map.2 (unit (hT.slice 𝓑 i)).1, fun ψ => ?_⟩
    rw [act_plug]
    exact (LinearMap.congr_fun ((Plug.run_map ..).trans (HCirc.act_congr _ HCirc.unroll_of)) _).trans
      ((unit (hT.slice 𝓑 i)).2 (𝓑.stage a o _) ψ)
  all_goals
    refine ⟨fun p hp => (unit hT).1 _ (Plug.fst_mem_of_mem_list hp), fun ψ => .trans ?_ ((unit hT).2 (𝓑.box a o) ψ)⟩
    have whole := (Plug.run_list (𝓑 := 𝓑) (HCirc.all_of.2 (unit hT).1)).trans (HCirc.act_congr _ HCirc.unroll_of)
    rw [Plug.list, HCirc.unroll_of] at whole
    exact LinearMap.congr_fun whole _

variable {rev : Prop} {D : HCirc ι ρ} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)}

omit [Fintype ι] [Fintype ρ] in
/-- Each operation `g` is carried out by the list `f g`, on copies of the wires and registers of the unit. -/
theorem carries_pieces {n α t} {f : HGate ι ρ × ℕ → List (HGate (ι ⊕ ρ × T.Hid) (ρ × Fin T.r) × ℕ)}
    (run : ∀ g, g.1.WF a' o' → (∀ p ∈ f g, p.1.WF a o) ∧ ∀ ψ, (𝓑.acts a o _ _).run (f g) (Acts.push T.spread ψ) =
      Acts.push T.spread ((((plug 𝓑 hT 𝓢 e he).along n α t).acts a' o' ι ρ).act g ψ)) (wf : D.WF a' o') {lay lay'}
    (h : ((plug 𝓑 hT 𝓢 e he).along n α t).Carries (Θ := Θ) a' o' rev D C lay lay') :
    Compiles ((𝓑.acts a o _ _).hardware Θ rev) ((((plug 𝓑 hT 𝓢 e he).along n α t).list D).flatMap f) C
      (fun u => (lay u).map (Prod.map id T.spread)) fun u => (lay' u).map (Prod.map id T.spread) := by
  have sees : (((plug 𝓑 hT 𝓢 e he).along n α t).acts a' o' ι ρ).Sees (𝓑.acts a o _ _)
      (fun _ : Unit => T.spread) (Sum.elim (.inl ∘ .inl) fun k => k.2.elim (fun j => .inl (.inr (k.1, .inl (j.castAdd
        _))))
        fun b => .inr ((k.1, b.1), b.2)) := by
    refine .fixed spread_injective (by rintro (_ | ⟨_, _ | _⟩) (_ | ⟨_, _ | _⟩) <;> simp +contextual [Prod.ext_iff])
      (by rintro y (_ | ⟨_, _ | _⟩) <;> simp [Plug.acts, spread]) (fun _ row => Lined.Straight.map row (.of ?_)) ?_
      fun _ _ near k => near k.1 k.2
    · rintro d _ _ (step | @⟨⟨k, _⟩, ⟨_, _⟩, ⟨⟨⟩, step | ⟨same, step⟩⟩⟩)
      exacts [.inl (.inl step), .inl (.inr ⟨rfl, .inl step⟩), .inr ⟨Prod.ext rfl same, step⟩]
    rintro ((i | ⟨k, j | j⟩) | ⟨k, b⟩) off y y' -
    · exact (off ⟨.inl i, rfl⟩).elim
    · induction j using Fin.addCases with
      | left j => exact (off ⟨.inr (k, .inl j), rfl⟩).elim
      | right j => simp [Plug.acts, spread]
    · rfl
    · exact (off ⟨.inr (k.1, .inr (k.2, b)), rfl⟩).elim
  refine Compiles.fixed h (.lax sees (fun g hg _ => (run g hg).2) fun _ g hg _ => Acts.Hom.back_of_undo (run g hg).2
    (Plug.run_adj (run g hg).1).1 fun ψ => ?_) fun g hg => wf.unroll _ (Plug.fst_mem_of_mem_list hg)
  simpa [Acts.adj] using! (Plug.run_adj (𝓑 := (plug 𝓑 hT 𝓢 e he).along n α t) (List.forall_mem_singleton.2 hg)).2 ψ

/-- The template with copies of the unit carries out what the template carries out. -/
theorem carries_fill (wf : D.WF a' o') {lay lay'} (h : (plug 𝓑 hT 𝓢 e he).Carries (Θ := Θ) a' o' rev D C lay lay') :
    𝓑.Carries a o rev (D.fill T) C (fun u => (lay u).map (Prod.map id T.spread))
      fun u => (lay' u).map (Prod.map id T.spread) := by
  have list : ((plug 𝓑 hT 𝓢 e he).list D).flatMap (pieces 𝓑 T) = 𝓑.list (D.fill T) := by
    rw [Plug.list, Plug.list, HCirc.unroll_fill, List.flatMap_assoc, List.flatMap_assoc]
    exact List.flatMap_congr fun g _ => micro_pieces 𝓑 le_rfl g
  rw [Plug.Carries, ← list]
  exact carries_pieces 𝓑 hT 𝓢 e he (fun _ => run_pieces 𝓑 hT 𝓢 e he) wf h

end

variable {𝓑 hT 𝓢 e he} {rev : Prop} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {a'' o'' : ℕ}

omit [HMode] [Phase] in
theorem keeps_wire {w r : ℕ} : Lined.Keeps (T.wire (w := w) (r := r)) := .of <| by
  rintro d _ _ (step | @⟨⟨k, _⟩, ⟨_, _⟩, ⟨⟨⟩, step | step⟩⟩) <;> simp_all [wire, Lined.next] <;> omega

omit [HMode] [Phase] in
theorem keeps_wire' {w r : ℕ} : Lined.Keeps (T.wire' (a'' := a'') (o'' := o'') (w := w) (r := r)) := .of <| by
  rintro d _ _ (⟨k, l, rfl, rfl, step⟩ | step)
  exacts [⟨_, _, rfl, rfl, by simpa using keeps_wire.2 d _ _ (.inl step)⟩,
    ⟨_, _, rfl, rfl, by simpa using keeps_wire.2 d _ _ (.inr step)⟩]

/-- `carries_fill` for jobs. -/
theorem _root_.QL.HJob.carries_fill {J : HJob} (wf : J.WF a' o') {lay lay'}
    (h : (plug 𝓑 hT 𝓢 e he).Carries (Θ := Θ) a' o' rev J.gates C lay lay') :
    𝓑.Carries a o rev (J.fill T).gates C (fun u => (lay u).map (Prod.map id (T.lay 𝓑.zero)))
      fun u => (lay' u).map (Prod.map id (T.lay 𝓑.zero)) := by
  simpa only [Option.map_map] using! (HUnit.carries_fill 𝓑 hT 𝓢 e he wf h).among wire_injective
    keeps_wire finProdFinEquiv.injective
    (fun _ _ => false) (fun _ _ => 𝓑.zero) id fun _ _ _ _ => id

/-- `carries_fill` for units. -/
theorem Carries.fill {S : HUnit a'' o''} (wf : S.WF a' o') {𝓡 : Socket a'' o''} {f}
    (h : S.Carries (plug 𝓑 hT 𝓢 e he) a' o' 𝓡 f) :
    (S.fill T).Carries 𝓑 a o 𝓡 (f.trans ⟨T.lay 𝓑.zero, lay_injective _⟩) := by
  refine ⟨(congrArg (T.lay 𝓑.zero) h.1).trans (lay_zero _), ?_⟩
  simpa only [Option.map_some, Prod.map, ← at'_lay] using! (carries_fill 𝓑 hT 𝓢 e he wf.wf h.2).among wire'_injective
    keeps_wire' finProdFinEquiv.injective (fun _ _ => false) (fun _ _ => 𝓑.zero) id fun _ _ _ _ => id

/-! ## The unitary circuit that belongs to a unit -/

/-- All basis states of the wires and registers occur. -/
abbrev everywhere (𝓑 : Plug) (T : HUnit a' o') : Layout (𝓑.Place Unit (Fin a' ⊕ Fin o' ⊕ Fin T.w) (Fin T.r))
    fun _ : Fin a' → Bool => (Fin o' → Bool) × (Fin T.w → Bool) × (Fin T.r → 𝓑.W) := fun p => some ((), T.at' p.1 p.2)

omit [HMode] [Phase] in
/-- The basis states of a unit lie at different places. -/
theorem apart_at {B : Type} {z : B → (Fin o' → Bool) × (Fin T.w → Bool) × (Fin T.r → 𝓑.W)} (inj : z.Injective) :
    Apart fun p : Σ _ : Fin a' → Bool, B => some (((), T.at' p.1 (z p.2)) : 𝓑.Place Unit _ _) := by
  rintro ⟨x, p⟩ ⟨x', p'⟩ _ ⟨⟩ same
  replace same := congrArg Prod.snd (Option.some.inj same)
  obtain rfl : x' = x := funext fun i => congrFun (congrArg Prod.fst same) (.inl i)
  exact congrArg _ (inj (at'_injective _ same)).symm

omit [HMode] [Phase] in
private theorem apart_everywhere : Apart (everywhere 𝓑 T) := apart_at injective_id

include hT

/-- A segment applies a unitary operator for each input. -/
private theorem exists_segment {p} (hp : ∀ g ∈ p, g.1 ∈ T.gates.unroll) : ∃ M : _ → Matrix _ _ ℂ,
    (∀ x, IsUnitary (M x)) ∧ (∀ x ψ, (𝓑.acts a o _ _).run p (Acts.push (T.at' x) ψ) = Acts.push (T.at' x) (M x *ᵥ ψ)) ∧
      ((𝓑.acts a o _ _).hardware Unit True).applies p M (everywhere 𝓑 T) (everywhere 𝓑 T) := by
  suffices ∃ M : _ → Matrix _ _ ℂ, (∀ x, IsUnitary (M x)) ∧ ∀ x ψ, (𝓑.acts a o _ _).run p (Acts.push (T.at' x) ψ) =
      Acts.push (T.at' x) (M x *ᵥ ψ) from this.imp fun M h =>
    ⟨h.1, h.2, Plug.applies_of_push (fun g hg => hT.wf.unroll _ (hp g hg)) apart_everywhere h.1 h.2⟩
  induction p with
  | nil => exact ⟨fun _ => 1, fun _ => .one, fun _ _ => by rw [one_mulVec]; rfl⟩
  | cons g p ih =>
    obtain ⟨M, unitary, run⟩ := ih fun g hg => hp g (.tail _ hg)
    have one : WF a o ⟨T.w, T.r, .of [g.1]⟩ :=
      ⟨HCirc.all_of.2 (List.forall_mem_singleton.2 (hT.wf.unroll _ (hp g (.head _)))),
        HCirc.all_of.2 (List.forall_mem_singleton.2 (hT.reads.unroll _ (hp g (.head _))))⟩
    refine ⟨fun x => M x * mat ⟨T.w, T.r, .of [g.1]⟩ (𝓑.stage a o g.2) x,
      fun x => (unitary x).mul (one.isUnitary ..), fun x ψ => ?_⟩
    rw [← mulVec_mulVec, ← run, Acts.run_cons]
    exact congrArg _ (Pulls.pushes (L := mulVecLin _) (one.act_at (𝓑.stage a o g.2) x) (at'_injective x)
      one.wf.nsq_act (Quantum.nsq_mulVec_of_isometry _ (one.isUnitary ..)) ψ)

/-- Any unit as one step. -/
theorem carries_step : T.Carries 𝓑 a o ⟨_, (fun _ => false, fun _ => 𝓑.zero), fun x => step (T.mat (𝓑.box a o) x)⟩
    (.refl _) := by
  obtain ⟨M, -, run, applies⟩ := exists_segment (𝓑 := 𝓑) (hT := hT) fun g => Plug.fst_mem_of_mem_list
  obtain rfl : M = T.mat (𝓑.box a o) := funext fun x => ext_iff_mulVec.2 fun ψ => by
    have := congrArg (· ∘ T.at' x) (run x ψ)
    rw [Plug.run_list hT.wf] at this
    exact (extend_comp (at'_injective x) ..).symm.trans (this.symm.trans ((hT.act_at ..).trans
      (congrArg _ (extend_comp (at'_injective x) ..))))
  exact ⟨rfl, .step applies⟩

/-- The place `y`, if its input wires hold the tag. -/
@[expose] def tagged (T : HUnit a' o') (y : 𝓑.Place (Fin a' → Bool) (Fin a' ⊕ Fin o' ⊕ Fin T.w) (Fin T.r)) :
    Option (𝓑.Place Unit (Fin a' ⊕ Fin o' ⊕ Fin T.w) (Fin T.r)) := if y.2.1 ∘ .inl = y.1 then some ((), y.2) else none

omit [HMode] [Phase] hT in
private theorem bind_tagged {u : Option (𝓑.Place (Fin a' → Bool) _ _)} {y} :
    u.bind T.tagged = some y ↔ u = some (y.2.1 ∘ .inl, y.2) := by
  obtain _ | ⟨x, z⟩ := u
  · simp
  simp only [Option.bind_some, tagged, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩

/-- The unit keeps its input: only the places whose input wires hold the tag are needed, and then the tag is not. -/
theorem carries_tagged {lay lay'} (h : 𝓑.Carries (Θ := Fin a' → Bool) a o rev T.gates C lay lay') :
    𝓑.Carries a o rev T.gates C (fun u => (lay u).bind T.tagged) fun u => (lay' u).bind T.tagged := by
  have apart {A : Type} {lay : A → Option _} (h : Apart lay) : Apart fun u => (lay u).bind (T.tagged (𝓑 := 𝓑)) :=
    fun _ _ _ e e' => h _ _ _ (bind_tagged.1 e) (bind_tagged.1 e')
  have kept {p M X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
      (keeps : (𝓑.acts a o _ _).Applies p M (everywhere 𝓑 T) (everywhere 𝓑 T))
      (h : (𝓑.acts a o _ _).Applies p U lay lay') :
      (𝓑.acts a o _ _).Applies p U (fun u => (lay u).bind T.tagged) fun u => (lay' u).bind T.tagged := by
    refine .intro (apart h.apart) fun x u y hy => ?_
    obtain ⟨F, z, supp, places, sum⟩ := h.run x u _ (bind_tagged.1 hy)
    have start : T.at' (y.2.1 ∘ .inl) (y.2.1 ∘ .inr ∘ .inl, y.2.1 ∘ .inr ∘ .inr, y.2.2) = y.2 :=
      Prod.ext (funext (by rintro (_ | _ | _) <;> rfl)) rfl
    obtain ⟨F', z', -, places', sum'⟩ := keeps.run _ _ y (congrArg (fun v => some ((), v)) start)
    refine ⟨F.filter (U x · u ≠ 0), z, fun b hb => by simp [hb, supp b hb], fun b hb => bind_tagged.2 ?_,
      sum.trans (Finset.sum_filter_of_ne fun b _ ne => left_ne_zero_of_smul ne).symm⟩
    obtain ⟨mem, ne⟩ := Finset.mem_filter.1 hb
    have occurs := (congrFun (sum'.symm.trans sum) (z b)).trans (Amp.sum_ket_apply (h.apart.injOn places) mem)
    obtain ⟨v, hv, reached⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (((Finset.sum_apply ..).symm.trans occurs).trans_ne ne)
    have same : z b = z' v := by_contra fun off => reached (by simp [Amp.ket, off])
    rw [places b mem, same, ← (Prod.mk.inj (Option.some.inj (places' v hv))).2]
    rfl
  refine Compiles.divide (H := (𝓑.acts a o _ _).hardware _ rev) (H' := (𝓑.acts a o _ _).hardware Unit rev)
    (next := fun _ _ => ()) (see := fun _ u => u.bind T.tagged)
    (R := fun _ p p' => p' = p ∧ ∀ g ∈ p, g.1 ∈ T.gates.unroll)
    (fun _ _ _ => rfl) id Acts.onward (fun _ _ _ => rfl) (fun _ _ _ _ r => ⟨_, rfl, r⟩) ?split ?applies ?shows ?leaves
    h (s := ()) ⟨rfl, fun _ => Plug.fst_mem_of_mem_list⟩
  case split =>
    rintro _ p q _ ⟨rfl, mem⟩
    exact ⟨p, q, rfl, ⟨rfl, (List.forall_mem_append.1 mem).1⟩, rfl, (List.forall_mem_append.1 mem).2⟩
  case applies =>
    rintro _ p _ _ _ _ _ _ _ ⟨rfl, mem⟩ h
    obtain ⟨_, -, -, forth, back⟩ := exists_segment (𝓑 := 𝓑) (hT := hT) mem
    exact ⟨kept forth h.1, fun r => kept (back trivial) (h.2 r)⟩
  case shows =>
    rintro _ _ _ _ _ _ ⟨rfl, -⟩ ⟨empty, sep, r, way, row, once, read⟩
    exact ⟨rfl, empty, apart sep, r, way, row, once, fun u _ hy => read u _ (bind_tagged.1 hy)⟩
  case leaves =>
    rintro _ _ _ _ _ _ _ ⟨rfl, -⟩ ⟨empty, sep, left⟩
    exact ⟨rfl, empty, apart sep, left.view (V := fun y z => y.2 = z.2) (fun _ _ hz => ⟨_, bind_tagged.1 hz, rfl⟩)
      (fun i => .inl ⟨i, fun _ _ e => e ▸ rfl⟩) fun _ _ _ _ e e' near => ⟨rfl, e ▸ e' ▸ near.2⟩⟩

/-- The segments of a unit that carries out `R`, as unitary operators on all its wires and registers. -/
theorem RunsOn.purify [Finite 𝓑.Bit] {X} {code : X → _} {R} (h : T.RunsOn 𝓑 a o code R) : ∃ V,
    T.Carries 𝓑 a o ⟨_, (fun _ => false, fun _ => 𝓑.zero), V⟩ (.refl _) ∧
      Socket.ImplementsOn ⟨_, (fun _ => false, fun _ => 𝓑.zero), V⟩ code R fun g => (fun _ => false, 𝓑.emb ∘ g) := by
  obtain ⟨lay, run, read⟩ := h
  let view (y : 𝓑.Place Unit (Fin a' ⊕ Fin o' ⊕ Fin T.w) (Fin T.r)) :=
    (y.2.1 ∘ Sum.inl, y.2.1 ∘ .inr ∘ .inl, y.2.1 ∘ .inr ∘ .inr, y.2.2)
  have back (y) : ((), T.at' (view y).1 (view y).2) = y :=
    Prod.ext rfl (Prod.ext (funext (by rintro (_ | _ | _) <;> rfl)) rfl)
  have seen {o : Option _} {k w} : o.map view = some (k, w) ↔ o = some ((), T.at' k w) :=
    ⟨fun e => by obtain ⟨y, rfl, eq⟩ := Option.map_eq_some_iff.1 e; rw [← back y, eq], by rintro rfl; rfl⟩
  have ⟨V, carries, implements⟩ := Compiles.cut (H := (𝓑.acts a o _ _).hardware Unit False) (H' := unitaries _ _)
    (next := fun _ _ => ()) (see := fun _ => .map view) (ok := fun _ p => ∀ g ∈ p, g.1 ∈ T.gates.unroll)
    (R := fun _ p V => Compiles ((𝓑.acts a o _ _).hardware Unit True) p V (everywhere 𝓑 T) (everywhere 𝓑 T))
    (fun _ _ _ => rfl) (fun _ _ _ => List.forall_mem_append.1) (fun _ _ _ _ _ => .seq) (fun _ _ _ _ => .named)
    (.inl fun _ _ => rfl) ?applies ?shows ?leaves run () (fun _ => Plug.fst_mem_of_mem_list) fun _ => trivial
  · refine ⟨V, ⟨rfl, carries⟩, inferInstance, inferInstance, _, implements, fun x t y e => ?_⟩
    exact (read x t _ (seen.1 e)).2
  case applies =>
    intro _ p _ _ _ U lay lay' hp h
    obtain ⟨M, unitary, act, applies⟩ := exists_segment (𝓑 := 𝓑) (hT := hT) hp
    refine ⟨_, .step applies, h.1.unitaries (tag := fun _ => ()) at'_injective
      unitary (fun k w => ?_) seen.1 seen⟩
    rw [← Acts.push_ket (at'_injective k), act, Amp.ket_eq, mulVec_single_one]
    rfl
  case shows =>
    rintro _ _ _ v lay - ⟨rfl, -, r, path, straight, row, h⟩
    choose t ht using fun y => row.exists_readOff path ((𝓑.acts a o _ _).bit y)
    refine ⟨rfl, fun k => .holds fun w => t (T.at' k w), .holds ⟨rfl, apart_everywhere, r, path, straight, row, ?_⟩,
      _, rfl, fun u k w e => (ht _).unique (h u _ (seen.1 e))⟩
    rintro ⟨x, w⟩ _ ⟨⟩
    exact ht _
  case leaves =>
    rintro _ _ _ v alike lay - ⟨rfl, -, h⟩
    obtain ⟨name, named⟩ := exists_names ((Fin a' ⊕ Fin o' ⊕ Fin T.w) ⊕ Fin T.r × 𝓑.Bit)
    let bits k w p := (name p).elim false ((𝓑.acts a o _ _).bit (T.at' k w))
    refine ⟨rfl, fun k => .only (bits k) fun w w' => ∀ j, 𝓑.unseen (w.2.2 j) (w'.2.2 j),
      .only ⟨rfl, apart_everywhere, fun i => .inl ((named i).imp ?_), ?_⟩, _, _, rfl,
      (h.map (rest' := ⊤) (fun p => ?_) fun _ _ _ => trivial).only,
      fun u u' k w w' near e e' => (h.rest u u' near _ (seen.1 e) _ (seen.1 e')).2⟩
    · rintro p hp ⟨x, w⟩ _ ⟨⟩
      simp only [bits, hp, Option.elim_some]
    · rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨w, w', near⟩) _ ⟨⟩ _ ⟨⟩
      exact ⟨rfl, near⟩
    · cases hp : name p with
      | none => exact .inr fun _ _ _ => by simp only [bits, hp, Option.elim_none]
      | some i => exact .inl ⟨i, fun y => by simp only [bits, hp, Option.elim_some]; rw [← back y]; rfl⟩

theorem Runs.purify [Finite 𝓑.Bit] {R} (h : T.Runs 𝓑 a o R) : ∃ V,
    T.Carries 𝓑 a o ⟨_, (fun _ => false, fun _ => 𝓑.zero), V⟩ (.refl _) ∧
      Socket.Implements ⟨_, (fun _ => false, fun _ => 𝓑.zero), V⟩ R fun g => (fun _ => false, 𝓑.emb ∘ g) :=
  RunsOn.purify (hT := hT) h

end HUnit

end QL
