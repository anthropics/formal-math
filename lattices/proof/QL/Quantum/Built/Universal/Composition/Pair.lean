/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Sockets
public import QL.Quantum.Built.Universal.Jobs
import QL.Quantum.Built.Universal.Unitary

/-! # Two units in the place of the calls of two kinds; both are carried out stage by stage -/

public section

namespace QL

open Function

section Pair

variable {a o a' o' A O : ℕ} {𝓑 : Plug}

namespace HUnit

/-! ### A unit on the first input and output wires -/

/-- The first `o` output qubits and the first part of the register, and the rest. -/
private def split (ho : o ≤ O) {W S R : Type} (part : W ≃ S × R) :
    (Fin O → Bool) × W ≃ ((Fin o → Bool) × S) × ({k : Fin O // ¬k < o} → Bool) × R where
  toFun p := ((p.1 ∘ .castLE ho, (part p.2).1), (fun k => p.1 k, (part p.2).2))
  invFun p := (fun k => if h : k < o then p.1.1 ⟨k, h⟩ else p.2.1 ⟨k, h⟩, part.symm (p.1.2, p.2.2))
  left_inv p := Prod.ext (funext fun k => by dsimp only; split <;> rfl) (part.symm_apply_apply p.2)
  right_inv p := by
    refine Prod.ext (Prod.ext (funext fun k => dite_eq_left k.2) ?_) (Prod.ext (funext fun k => dite_eq_right k.2) ?_)
    all_goals simp

private theorem inside_injective {ι κ ρ σ Θ : Type} {e : ι → κ} {f : ρ → σ} :
    (Plug.inside (𝓑 := 𝓑) (Θ := Θ) e f).Injective := by
  have glue {ι κ α : Type} {e : ι → κ} {z z' : κ → α} (inner : z ∘ e = z' ∘ e)
      (outer : z ∘ (Subtype.val : {k // k ∉ Set.range e} → κ) = z' ∘ Subtype.val) : z = z' := funext fun k => by
    by_cases hk : k ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hk
      exact congrFun inner i
    · exact congrFun outer ⟨k, hk⟩
  intro z z' same
  obtain ⟨⟨tags, wires, regs⟩, wires', regs'⟩ : (_ ∧ _ ∧ _) ∧ _ ∧ _ := by
    simpa only [Plug.inside, Prod.mk.injEq] using same
  exact Prod.ext tags (Prod.ext (glue wires' wires) (glue regs' regs))

/-- The register `W` lies on `w` wires and `r` registers: its first part on the wires `e k` and the registers `f k`, as
`e₀` says, and its second part on the others. -/
structure Parts {X : HUnit a' o'} {S W R : Type} {w r : ℕ} (e : Fin X.w → Fin w) (f : Fin X.r → Fin r)
    (e₀ : S → (Fin X.w → Bool) × (Fin X.r → 𝓑.W)) (part : W ≃ S × R) (E : W → (Fin w → Bool) × (Fin r → 𝓑.W)) :
    Prop where
  first : ∀ s ρ, ((E (part.symm (s, ρ))).1 ∘ e, (E (part.symm (s, ρ))).2 ∘ f) = e₀ s
  wires : ∀ s s' ρ, ∀ k ∉ Set.range e, (E (part.symm (s, ρ))).1 k = (E (part.symm (s', ρ))).1 k
  regs : ∀ s s' ρ, ∀ k ∉ Set.range f, (E (part.symm (s, ρ))).2 k = (E (part.symm (s', ρ))).2 k

/-- A unit that carries out `𝓢` does so on the first wires of a larger unit and on one part of its register; the other
wires and the rest of the register stay as they are. -/
theorem Carries.spreadOn {X : HUnit a' o'} {𝓢 : Socket a' o'} {e₀} (h : X.Carries 𝓑 a o 𝓢 e₀) (ha : a' ≤ A)
    (ho : o' ≤ O) {w r : ℕ} {e : Fin X.w → Fin w} {f : Fin X.r → Fin r} (he : e.Injective) (keeps : Lined.Keeps e)
    (hf : f.Injective) {W R : Type} {z : W} {part : W ≃ 𝓢.W × R} {E : W ↪ (Fin w → Bool) × (Fin r → 𝓑.W)}
    (zero : E z = (fun _ => false, fun _ => 𝓑.zero)) (parts : Parts e f e₀ part E) :
    (mk w r (X.spreadOn ha ho e f)).Carries 𝓑 a o ⟨W, z, 𝓢.spread ha ho part⟩ E := by
  let Y : HUnit A O := mk w r (X.spreadOn ha ho e f)
  let wire : Fin a' ⊕ Fin o' ⊕ Fin X.w → Fin A ⊕ Fin O ⊕ Fin w := Sum.map (.castLE ha) (Sum.map (.castLE ho) e)
  let place (x) (p : (Fin O → Bool) × W) : 𝓑.Place Unit _ _ := ((), Y.at' x (p.1, E p.2))
  have apart {B : Type} (back : B ≃ (Fin O → Bool) × W) :
      Apart fun p : Σ _ : Fin A → Bool, B => some (place p.1 (back p.2)) :=
    apart_at (T := Y) ((injective_id.prodMap E.injective).comp back.injective)
  let Rest := ({k : Fin O // ¬k < o'} → Bool) × R
  let rest (y : Σ _ : Fin A → Bool, Rest) :=
    (Plug.inside wire f (place y.1 ((split ho part).symm ((fun _ => false, 𝓢.zero), y.2)))).1
  have seen (y : Σ _ : Fin A → Bool, Rest) (u) : Plug.inside wire f (place y.1 ((split ho part).symm (u, y.2))) =
      (rest y, X.at' (y.1 ∘ .castLE ha) (u.1, e₀ u.2)) := by
    refine Prod.ext (Prod.ext rfl (Prod.ext (funext ?_) (funext fun k => parts.regs _ _ _ _ k.2)))
      (Prod.ext (funext ?_) (congrArg Prod.snd (parts.first u.2 y.2.2) :))
    · rintro ⟨k | k | k, off⟩
      · rfl
      · have ge : ¬k < o' := fun lt => off ⟨.inr (.inl ⟨k, lt⟩), rfl⟩
        exact (dite_eq_right ge).trans (dite_eq_right (t := fun _ => false) (e := fun h => y.2.1 ⟨k, h⟩) ge).symm
      · exact parts.wires _ _ _ _ fun ⟨i, hi⟩ => off ⟨.inr (.inr i), hi ▸ rfl⟩
    · rintro (k | k | k)
      exacts [rfl, dite_eq_left k.2, congrFun (congrArg Prod.fst (parts.first u.2 y.2.2)) k]
  have inj : Injective fun y : Σ _ : Fin A → Bool, Rest => (y.1 ∘ Fin.castLE ha, rest y) := by
    rintro ⟨x, ρ⟩ ⟨x', ρ'⟩ same
    obtain ⟨inputs, others⟩ := Prod.mk.inj same
    have both := (seen ⟨x, ρ⟩ (fun _ => false, 𝓢.zero)).trans
      ((congrArg₂ (fun i t => (t, X.at' i _)) inputs others).trans (seen ⟨x', ρ'⟩ _).symm)
    cases apart (split ho part).symm ⟨x, _⟩ ⟨x', _⟩ _ (congrArg some (inside_injective both)) rfl
    rfl
  refine ⟨zero, Compiles.renamed (fun _ => split ho part) (fun _ => (split ho part).symm) (apart (.refl _))
    (apart (.refl _)) (.onFst ?_ (apart (split ho part).symm) (apart (split ho part).symm))⟩
  refine Plug.Carries.on ((Fin.castLE_injective _).sumMap ((Fin.castLE_injective _).sumMap he))
    (.of ?_) hf (cast ?_ (h.2.repeated inj))
  · rintro d _ _ ⟨k, l, rfl, rfl, step⟩
    exact ⟨e k, e l, rfl, rfl, by simpa using keeps.2 d k l step⟩
  · unfold Plug.Carries
    congr 1 <;> exact funext fun p => congrArg some (seen p.1 p.2).symm

/-- The unit of one call carries out the text of the plug, on its one register. -/
theorem carries_once (good : 𝓑.Good a o) : (once false a o).Carries 𝓑 a o (𝓑.socket a o)
    ⟨fun t => (Fin.elim0, fun _ => 𝓑.emb t), fun _ _ e => 𝓑.emb.injective (congrFun (congrArg Prod.snd e) 0)⟩ := by
  have called := good.call (k := (0 : Fin 1)) (ports_once (a := a) (o := o)) (fun _ : Fin a → Bool => ())
    (fun x => Sum.elim x fun _ => false) (fun _ _ => 𝓑.zero) fun x x' wires _ _ =>
      funext fun k => wires (.inl k) (by simp)
  have read {n} (e : Fin n → Fin a ⊕ Fin o ⊕ Fin 0) (z) : Gate.read n ((List.finRange n).map e) z = z ∘ e :=
    funext fun k => by simp [Gate.read]
  have ⟨_, _, _, distinct, _⟩ := ports_once (a := a) (o := o)
  have put (x : Fin a → Bool) (u : Fin o → Bool) : Gate.put ((List.finRange o).map fun i => .inr (.inl i)) u
      (Sum.elim x fun _ => false) = Sum.elim x (Sum.elim u (Fin.elim0 : Fin 0 → Bool)) := by
    funext k
    rcases k with k | k | k
    · exact ite_eq_right (by simp)
    · exact congrFun ((read (fun i => .inr (.inl i)) _).symm.trans (Gate.read_put (by simp) distinct u)) k
    · exact k.elim0
  simp only [read, put, update_eq_const_of_subsingleton] at called
  exact ⟨Prod.ext (Subsingleton.elim ..) (funext fun _ => 𝓑.emb_blank), called⟩

section
variable {U : HUnit a' o'} {𝓤 : Socket a' o'} (e : 𝓤.W ↪ (Fin U.w → Bool) × (Fin U.r → 𝓑.W))

/-- The register of `𝓤` lies as in `U`, and that of the called circuit in a further register. -/
@[expose] def besideEmb : 𝓤.W × 𝓑.T ↪ (Fin U.w → Bool) × (Fin (U.r + 1) → 𝓑.W) :=
  ⟨fun p => ((e p.1).1, Fin.snoc (e p.1).2 (𝓑.emb p.2)), fun p q same => by
    obtain ⟨wires, regs⟩ := Prod.mk.inj same
    obtain ⟨regs, last⟩ := Fin.snoc_inj.1 regs
    exact Prod.ext (e.injective (Prod.ext wires regs)) (𝓑.emb.injective last)⟩

private theorem besideEmb_last (p : 𝓤.W × 𝓑.T) : (besideEmb e p).2 (.last _) = 𝓑.emb p.2 :=
  Fin.snoc_last (α := fun _ => 𝓑.W) ..

private theorem besideEmb_castSucc (p : 𝓤.W × 𝓑.T) (k) : (besideEmb e p).2 k.castSucc = (e p.1).2 k :=
  Fin.snoc_castSucc (α := fun _ => 𝓑.W) ..

variable {e} (h : U.Carries 𝓑 a o 𝓤 e)
include h

theorem Carries.besideEmb_zero : besideEmb e (𝓤.zero, 𝓑.blank) = (fun _ => false, fun _ => 𝓑.zero) := by
  refine Prod.ext (congrArg Prod.fst h.1 :) (funext fun k => ?_)
  induction k using Fin.lastCases <;> simp [besideEmb_last, besideEmb_castSucc, h.1, 𝓑.emb_blank]

/-- The first subroutine carries out the text of the plug on the register next to those of `U`. -/
theorem Carries.beside (good : 𝓑.Good a o) : (U.beside a o).Carries 𝓑 a o ⟨_, (𝓤.zero, 𝓑.blank),
    (𝓑.socket a o).spread (Nat.le_add_right a a') (Nat.le_add_right o o') (.prodComm ..)⟩ (besideEmb e) := by
  refine (carries_once good).spreadOn _ _ (injective_of_subsingleton _) (.of fun _ k => k.elim0)
    (injective_of_subsingleton _) h.besideEmb_zero ⟨fun s ρ => ?_, fun _ _ _ _ _ => rfl, fun s s' ρ k off => ?_⟩
  · exact Prod.ext (Subsingleton.elim ..) (funext fun _ => besideEmb_last ..)
  · induction k using Fin.lastCases
    exacts [(off ⟨0, rfl⟩).elim, (besideEmb_castSucc ..).trans (besideEmb_castSucc e (ρ, s') _).symm]

/-- The second subroutine carries out the text of `U` on the wires and registers of `U`. -/
theorem Carries.own : ((U.beside a o).twin (U.own a o)).Carries 𝓑 a o ⟨_, (𝓤.zero, 𝓑.blank),
    𝓤.spread (Nat.le_add_left a' a) (Nat.le_add_left o' o) (.refl _)⟩ (besideEmb e) := by
  refine h.spreadOn _ _ injective_id Lined.keeps_id (Fin.castSucc_injective _) h.besideEmb_zero
    ⟨fun s ρ => ?_, fun _ _ _ k off => (off ⟨k, rfl⟩).elim, fun s s' ρ k off => ?_⟩
  · exact Prod.ext rfl (funext fun _ => besideEmb_castSucc ..)
  · induction k using Fin.lastCases
    exacts [(besideEmb_last ..).trans (besideEmb_last e (s', ρ)).symm, (off ⟨_, rfl⟩).elim]

end

/-! ### Two units as a plug -/

private theorem _root_.QL.Plug.act_along {ι ρ : Type} [DecidableEq ι] [DecidableEq ρ] [Lined ι] {g : HGate ι ρ × ℕ}
    (first : g.1.second = false) {n α t} : ((𝓑.along n α t).acts a o ι ρ).act g = (𝓑.acts a o ι ρ).act g := by
  obtain ⟨_ | _ | _ | _, _⟩ := g <;> cases first <;> rfl

private theorem _root_.QL.Plug.act_alt {ι ρ : Type} [DecidableEq ι] [DecidableEq ρ] [Lined ι] {b ins outs} {k : ρ} {i} :
    (𝓑.acts a o ι ρ).act (.call b ins outs k true, i) = (𝓑.flip.acts a o ι ρ).act (.call b ins outs k, i) := rfl

private theorem _root_.QL.Plug.box_eq {V unitary alt} (first : ∀ x, 𝓑.upTo x 𝓑.len = V x)
    (second : ∀ x, 𝓑.flip.upTo x 𝓑.len = (alt x).1) : 𝓑.box a o =
      { W := 𝓑.W, zero := 𝓑.zero, V, unitary, adv := 𝓑.adv, nsq_adv := 𝓑.nsq_adv, env := 𝓑.env, alt } := by
  unfold Plug.box Plug.part
  congr 1
  exacts [funext first, funext fun x => Subtype.ext (second x)]

section
variable [HMode] [Phase] {T : HUnit a' o'} {G : HCirc (Fin a' ⊕ Fin o' ⊕ Fin T.w) (Fin T.r)} (hT : T.WF a o)
  (hG : (T.twin G).WF a o) {𝓢 : Socket a' o'}
  (C : (Fin a' → Bool) → Staged ((Fin o' → Bool) × 𝓢.W) ((Fin o' → Bool) × 𝓢.W))
  {e : 𝓢.W ↪ (Fin T.w → Bool) × (Fin T.r → 𝓑.W)} (he : e 𝓢.zero = (fun _ => false, fun _ => 𝓑.zero))

/-- The units `T` and `G` in the place of the calls of the two kinds, with the texts `𝓢` and `C`. -/
@[expose, reducible] noncomputable def plugTwo : Plug :=
  (plug 𝓑 hT 𝓢 e he).along (max (𝓑.list T.gates).length (𝓑.list G).length)
    (plug 𝓑 hG ⟨𝓢.W, 𝓢.zero, C⟩ e he).alt (plug 𝓑 hG ⟨𝓢.W, 𝓢.zero, C⟩ e he).text

theorem texts_plugTwo :
    (⟨(plugTwo hT hG C he).socket a' o', some (plugTwo hT hG C he).text₂⟩ : Universal.Given a' o') = ⟨𝓢, some C⟩ :=
  congrArg₂ (fun (D D' : (Fin a' → Bool) → Staged _ _) => Universal.Given.mk ⟨𝓢.W, 𝓢.zero, D⟩ (some D'))
    (text_plug 𝓑 hT 𝓢 e he) (text_plug 𝓑 hG ⟨𝓢.W, 𝓢.zero, C⟩ e he)

theorem box_plugTwo : (plugTwo hT hG C he).box a' o' = boxTwo hT hG (𝓑.box a o) :=
  Plug.box_eq (upTo_plug 𝓑 hT 𝓢 e he (le_max_left ..)) (upTo_plug 𝓑 hG ⟨𝓢.W, 𝓢.zero, C⟩ e he (le_max_right ..))

variable {C} in
theorem ready_plugTwo (ready : 𝓑.Ready a o) (h : T.Carries 𝓑 a o 𝓢 e)
    (h' : (T.twin G).Carries 𝓑 a o ⟨𝓢.W, 𝓢.zero, C⟩ e) : (plugTwo hT hG C h.1).Ready a' o' :=
  have := ready.finite
  ⟨⟨stages_plug 𝓑 hT 𝓢 e h (le_max_left ..), stages_plug 𝓑 hG ⟨𝓢.W, 𝓢.zero, C⟩ e h' (le_max_right ..), trivial⟩,
    box_plugTwo .. ▸ plain_box hT ready.plain, inferInstanceAs (Finite (_ ⊕ _ × 𝓑.Bit))⟩

variable {ι ρ : Type}

variable (𝓑 T G) in
/-- The operations that stand for the operation `g` of a template with calls of both kinds. -/
private def piecesTwo (g : HGate ι ρ × ℕ) : List (HGate (ι ⊕ ρ × T.Hid) (ρ × Fin T.r) × ℕ) :=
  bif g.1.second then pieces 𝓑 (T.twin G) (g.1.first, g.2) else pieces 𝓑 T g

private theorem flatMap_piecesTwo (D : HCirc ι ρ) : ((plugTwo hT hG C he).list D).flatMap (piecesTwo 𝓑 T G) =
    𝓑.list (D.unroll.flatMap (T.pieceTwo G)) := by
  rw [Plug.list, Plug.list, HCirc.unroll_flatMap, List.flatMap_assoc, List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  have first := micro_pieces 𝓑 (𝓒 := plugTwo hT hG C he) (le_max_left ..) g
  have second := micro_pieces 𝓑 (T := T.twin G) (𝓒 := plugTwo hT hG C he) (le_max_right ..) g.first
  rcases g with _ | ⟨_ | _, _, _, _, _ | _⟩ | _ | _
  case call.false.true | call.true.true => simpa only [Plug.micro, HGate.flag, HGate.first, List.flatMap_map] using!
    second
  all_goals simpa only [Plug.micro, HGate.flag, List.flatMap_map, List.flatMap_singleton] using! first

private theorem run_piecesTwo [Fintype ι] [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] [Lined ι] (g : HGate ι ρ × ℕ)
    (hg : g.1.WF a' o') : (∀ p ∈ piecesTwo 𝓑 T G g, p.1.WF a o) ∧ ∀ ψ,
      (𝓑.acts a o _ _).run (piecesTwo 𝓑 T G g) (Acts.push T.spread ψ) =
        Acts.push T.spread (((plugTwo hT hG C he).acts a' o' ι ρ).act g ψ) := by
  unfold piecesTwo
  cases second : g.1.second
  · rw [Plug.act_along second]
    exact run_pieces 𝓑 hT 𝓢 e he hg
  · obtain ⟨_ | ⟨b, ins, outs, k, _⟩ | _ | _, i⟩ := g <;> cases second
    have run := run_pieces 𝓑 hG ⟨𝓢.W, 𝓢.zero, C⟩ e he (g := (.call b ins outs k, i)) ⟨nofun, hg.2⟩
    have flipped := Plug.act_along (𝓑 := plug 𝓑 hG ⟨𝓢.W, 𝓢.zero, C⟩ e he) (a := a') (o := o')
      (g := (.call b ins outs k, i)) rfl (n := (plugTwo hT hG C he).len) (α := (plug 𝓑 hT 𝓢 e he).alt)
      (t := (plug 𝓑 hT 𝓢 e he).text)
    rw [Plug.act_alt]
    exact ⟨run.1, fun ψ => (run.2 ψ).trans (congrArg _ (LinearMap.congr_fun flipped ψ).symm)⟩

variable {hT hG C he} in
/-- The unit with copies of `T` and of `G` carries out what `S` carries out. -/
theorem Carries.fillTwo {S : HUnit A O} (wf : S.WF a' o') {𝓡 : Socket A O} {f}
    (h : S.Carries (plugTwo hT hG C he) a' o' 𝓡 f) :
    (T.fillTwo G S).Carries 𝓑 a o 𝓡 (f.trans ⟨T.lay 𝓑.zero, lay_injective _⟩) := by
  have carries : 𝓑.Carries a o True (S.gates.unroll.flatMap (T.pieceTwo G)) 𝓡.circuit _ _ :=
    flatMap_piecesTwo hT hG C he _ ▸ carries_pieces 𝓑 hT 𝓢 e he (run_piecesTwo hT hG C he) wf.wf h.2
  refine ⟨(congrArg (T.lay 𝓑.zero) h.1).trans (lay_zero _), ?_⟩
  simpa only [Option.map_some, Prod.map, ← at'_lay] using! carries.among wire'_injective
    keeps_wire' finProdFinEquiv.injective (fun _ _ => false) (fun _ _ => 𝓑.zero) id fun _ _ _ _ => id

end

/-! ### The called circuit and a unit that calls it as the two subroutines -/

variable [mode : HMode] [Phase] {U : HUnit a' o'} (hU : U.WF a o) {𝓤 : Socket a' o'} {e}
  (h : U.Carries 𝓑 a o 𝓤 e)

/-- The plug whose texts are those of `𝓑` and `𝓤`. -/
@[expose, reducible] noncomputable def pairPlug : Plug :=
  plugTwo wf_beside hU.own (𝓢 := ⟨_, (𝓤.zero, 𝓑.blank),
    (𝓑.socket a o).spread (Nat.le_add_right a a') (Nat.le_add_right o o') (.prodComm ..)⟩)
    (𝓤.spread (Nat.le_add_left a' a) (Nat.le_add_left o' o) (.refl _)) h.besideEmb_zero

theorem texts_pairPlug :
    (⟨(pairPlug hU h).socket _ _, some (pairPlug hU h).text₂⟩ : Universal.Given (a + a') (o + o')) =
      .pair (𝓑.socket a o) 𝓤 := texts_plugTwo ..

theorem ready_pairPlug (ready : 𝓑.Ready a o) : (pairPlug hU h).Ready (a + a') (o + o') :=
  ready_plugTwo wf_beside hU.own ready (h.beside ready.good) h.own

variable {hU h} in
/-- If `S` carries out `𝓡` with calls of the pair, it does so with calls of `𝓑` once both subroutines are filled in. -/
theorem Carries.fillPair {S : HUnit A O} (wf : S.WF (mode := mode.both) (a + a') (o + o')) {𝓡 : Socket A O} {f}
    (carries : S.Carries (pairPlug hU h) (a + a') (o + o') 𝓡 f) :
    ∃ f', ((U.beside a o).fillTwo (U.own a o) S).Carries 𝓑 a o 𝓡 f' :=
  have first := (wf_beside (U := U) (a := a) (o := o)).mono HMode.le_both
  have second := hU.own.mono HMode.le_both
  let _ := mode.both
  ⟨_, Carries.fillTwo (hT := first) (hG := second) wf carries⟩

end HUnit

end Pair

/-! ## The universal template for two subroutines is filled (P03 Lemma 18.8, first step) -/

open Common Universal

/-- P03 Lemma 18.8, first step, last sentence: the algorithm `t` has two subroutines, the box and `U`, and makes at most
`c` calls in all. Both subroutines, and their inverses, are applied in place of each pair of applications: `2 c` copies
for each subroutine. The number of gates is linear in that of `U`. -/
theorem HFast.implement_two [mode : HMode] [Phase] [HSlot.Listed] {Γ : Ctx} {a o a' o' b c : Γ.ι → ℕ}
    {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)] [∀ i x, Enc (O i x)]
    [∀ i x, Enc.Injective (O i x)] {P : ∀ i, I i → Prop}
    {t : ∀ p : (Γ.ext I P).ι, Alg holeSig (Option (O p.1 p.2.1))} {U : ∀ i, HUnit (a' i) (o' i)}
    (h : HFast (Γ.ext I P) (mode := mode.both) (fun p => a p.1 + a' p.1) (fun p => o p.1 + o' p.1) (fun _ => 1)
      (fun p => c p.1) t) (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) (hc : PolyU Γ c) (hb : PolyU Γ b)
    (fit : ∀ i x, P i x → (bitsOf x).length ≤ b i) (hU : Poly Γ U) (ha' : PolyU Γ a') (ho' : PolyU Γ o')
    (wf : ∀ i, (U i).WF (a i) (o i)) (allow : mode.allow := by trivial) :
    ∃ (m : Γ.ι → ℕ) (T : ∀ i, HUnit (b i) (m i)), PolyU Γ m ∧ Poly Γ T ∧
      (Γ.Bdd fun i e => (T i).cost ≤ e * (1 + (U i).cost)) ∧
        ∀ i, (T i).WF (a i) (o i) ∧ (T i).calls ≤ 2 * c i * (1 + (U i).calls) ∧
        (∀ wf' (β : HBox (a i) (o i)) x hx,
          (t ⟨i, x, hx⟩).Dist (holeLaws (HUnit.pairBox (wf i) β)) (((T i).box wf' β).orc (I i) (O i) x)) ∧
        ∀ (A : ∀ x, Universal.Given _ _ → Script (Option (O i x)) → Prop) (𝓑 : Plug), 𝓑.Ready (a i) (o i) →
          ∀ 𝓤 e, (U i).Carries 𝓑 (a i) (o i) 𝓤 e → let 𝓖 := Given.pair (𝓑.socket (a i) (o i)) 𝓤
          (∀ x hx 𝓡, Boxed 𝓡 𝓑.env true → SpellsAt 𝓡 𝓑.env (A x 𝓡) (t ⟨i, x, hx⟩)) →
            ∃ 𝓢 e', (T i).Carries 𝓑 (a i) (o i) 𝓢 e' ∧ Implements (fun x : Subtype (P i) => bitsOf x.1)
              (fun _ => reading) (A ·.1) 𝓖 𝓢 := by
  obtain ⟨m, S, hm, hS, size, unit⟩ :=
    h.exists_spelt_two hΓ (ha.un_add ha') (ho.un_add ho') hc hb fit allow
  choose wfS calls law tied using unit
  refine ⟨m, fun i => ((U i).beside (a i) (o i)).fillTwo ((U i).own (a i) (o i)) (S i), hm,
    (Poly.hunit_beside ha ho hU).hunit_fillTwo
      (Poly.hunit_own ha ho hU) hS size, ?_,
    fun i => ⟨HUnit.wf_fillTwo HUnit.wf_beside (wf i).own (wfS i), ?_, fun _ β x hx => ?_,
      fun A 𝓑 ready 𝓤 _ inner => ?_⟩⟩
  · refine ⟨_, ((PBd.const 16).mul size).mul ((PBd.const 4).mul ((ha.bd.add ho.bd).add (.const 1))), fun i =>
      HUnit.cost_fillTwo.trans ((Nat.mul_le_mul_left _ ?_).trans_eq (mul_assoc ..).symm)⟩
    have := HUnit.cost_once (a := a i) (o := o i) false
    have linear := Nat.mul_le_mul_right (U i).cost (show 2 ≤ 4 * (a i + o i + 1) by omega)
    rw [mul_add, mul_one]
    simp only [HUnit.cost, HUnit.beside, HUnit.own, HUnit.spreadOn, HCirc.cost_on] at this linear ⊢
    omega
  · have first : ((U i).beside (a i) (o i)).calls = 1 := (HCirc.calls_on ..).trans (HUnit.calls_once false)
    have second : ((U i).own (a i) (o i)).calls = (U i).calls := HCirc.calls_on ..
    refine (HUnit.calls_fillTwo.trans ?_).le
    rw [mul_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· * ·) (calls i).1.1 first)
      (congrArg₂ (· * ·) ((calls i).1.2.trans (one_mul _)) second)
  · obtain ⟨_, emb⟩ := HUnit.emb_fillTwo HUnit.wf_beside (wf i).own (wfS i) β
    exact (emb.orc (I := I i) (O := O i)).symm ▸ law i (HUnit.pairBox (wf i) β) x hx
  · rw [← HUnit.texts_pairPlug (wf i) inner]
    intro _ spells
    obtain ⟨𝓢, _, carries, implements⟩ := tied i A _ (HUnit.ready_pairPlug (wf i) inner ready) spells
    obtain ⟨e', filled⟩ := HUnit.Carries.fillPair (wfS i) carries
    exact ⟨𝓢, e', filled, implements⟩

end QL
