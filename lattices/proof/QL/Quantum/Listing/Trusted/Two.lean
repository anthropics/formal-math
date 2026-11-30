/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Ops.Calls.FillPoly
import QL.Poly.Tactic.Reuse.Keep
public import QL.Quantum.Listing.Trusted.Trim

/-! # Two subroutines (P03, proof of Lemma 18.8, last sentence of the first step)

A box has a second operator on the same registers, which the calls with the name `second` apply. Two units with the
same wires and registers make such a box, and their copies are put in the place of the calls of the two kinds. -/

public section

namespace QL

open Crypto Matrix Ket Function Alg

variable {ι ρ : Type} {a o a' o' a'' o'' A O : ℕ}

/-! ## Copies of two units -/

/-- A call of the second subroutine as a call of the first one. -/
@[expose] def HGate.first : HGate ι ρ → HGate ι ρ
  | .call b ins outs r _ => .call b ins outs r
  | g => g

theorem HGate.WF.first [mode : HMode] [Phase] {g : HGate ι ρ} (h : g.WF (mode := mode.both) a o) :
    g.first.WF a o := by
  cases g with
  | call => exact ⟨nofun, h.2⟩
  | _ => exact h

namespace HUnit

variable (T : HUnit a' o') (G : HCirc (Fin a' ⊕ Fin o' ⊕ Fin T.w) (Fin T.r))

/-- The unit with the wires and registers of `T` and the gates `G`. -/
abbrev twin : HUnit a' o' := ⟨T.w, T.r, G⟩

/-- What stands in the place of a gate: `T` for a call of the first subroutine, `G` for a call of the second one. -/
@[expose] def pieceTwo (g : HGate ι ρ) : HCirc (ι ⊕ ρ × T.Hid) (ρ × Fin T.r) :=
  (T.twin (bif g.second then G else T.gates)).piece g.first

/-- The unit `S` with a copy of `T` or of `G` for each call. -/
@[expose] def fillTwo (S : HUnit a'' o'') : HUnit a'' o'' :=
  ⟨_, _, HCirc.on (S.gates.unroll.flatMap (T.pieceTwo G)) T.wire' finProdFinEquiv⟩

variable {T G} {S : HUnit a'' o''}

theorem calls_fillTwo : (T.fillTwo G S).calls = S.gates.kinds false * T.calls + S.gates.kinds true * G.calls := by
  refine (HCirc.calls_on ..).trans ?_
  unfold HCirc.kinds
  induction S.gates.unroll with
  | nil => simp [HCirc.calls, HCirc.flags]
  | cons g l ih =>
    have piece : (T.pieceTwo G g).calls = (g.Calls false).toNat * T.calls + (g.Calls true).toNat * G.calls := by
      refine (congrArg List.length ?_).trans ((HCirc.calls_fill (C := .of [g.first])
        (T := T.twin (bif g.second then G else T.gates))).trans ?_)
      · simp [HCirc.flags, HCirc.unroll_fill, pieceTwo]
      · rcases g with _ | ⟨_, _, _, _, _ | _⟩ | _ <;> simp [HCirc.calls, HCirc.flags, HGate.first, HGate.second,
        HGate.flag, HGate.Calls, calls]
    rw [List.flatMap_cons, show HCirc.calls (_ ++ _) = _ from HCirc.calls_append, piece, ih, List.countP_cons,
      List.countP_cons]
    cases g.Calls false <;> cases g.Calls true <;> simp [add_mul] <;> omega

theorem cost_fillTwo : (T.fillTwo G S).cost ≤ 16 * S.cost * (1 + (T.cost + G.cost)) := by
  have pieces : HCirc.cost (S.gates.unroll.flatMap (T.pieceTwo G)) ≤ S.gates.cost * (8 * (1 + (T.cost + G.cost))) := by
    rw [HCirc.cost, HCirc.unroll_flatMap, sum_map_flatMap, HCirc.cost, ← List.sum_map_mul_right]
    refine List.sum_le_sum fun g _ => (cost_piece (T := T.twin (bif g.second then G else T.gates)) (g := g.first)
      g.cost_pos ?_).trans (Nat.mul_le_mul_left _ ?_)
    · cases g <;> rintro _ ⟨⟩
      rfl
    · cases g.second <;> simp [cost]
  refine le_trans ?_ (cost_filled_le (x := a'' + o'') (w := S.w) (r := S.r) (s := T.w + T.r) (by simp [cost]; omega)
    pieces (Nat.le_add_left ..))
  simp [cost, fillTwo]; omega

variable [mode : HMode] [ph : Phase] (hT : T.WF a o) (hG : (T.twin G).WF a o)

/-- The box whose subroutines are `T` and `G`. -/
@[expose] noncomputable def boxTwo (β : HBox a o) : HBox a' o' :=
  { T.box hT β with alt x := ⟨(T.twin G).mat β x, hG.isUnitary β x⟩ }

include hT hG in
private theorem wf_twin (b : Bool) : (T.twin (bif b then G else T.gates)).WF a o := by
  cases b
  exacts [hT, hG]

private theorem act_pieceTwo [DecidableEq ι] [DecidableEq ρ] {g : HGate ι ρ} (h : g.WF (mode := mode.both) a' o')
    (β : HBox a o) : Pulls ((T.pieceTwo G g).act β) T.spread (g.act (boxTwo hT hG β)) := by
  have pulls := act_piece h.first (wf_twin hT hG g.second) β
  rcases g with _ | ⟨_, _, _, _, _ | _⟩ | _ | _ <;> exact pulls

variable (hS : S.WF (mode := mode.both) a' o')

include hT hG hS in
theorem wf_fillTwo : (T.fillTwo G S).WF a o := by
  refine ⟨HCirc.WF.on (.flatMap fun g hg => ?_) wire'_injective finProdFinEquiv.injective,
    HCirc.Reads.on (S := Sum.elim (·.isLeft) fun _ => False) (.flatMap fun g hg => ?_) _ ?_⟩
  · exact wf_piece (((hS.wf (mode := mode.both)).unroll g hg).first) (wf_twin hT hG _)
  · refine reads_piece (fun i hi => (hS.reads (mode := mode.both)).unroll g hg i ?_) (wf_twin hT hG _)
    cases g <;> exact hi
  · rintro ((i | i | i) | i) h <;> first | rfl | cases h

/-- The copies act as the two subroutines. -/
theorem emb_fillTwo (β : HBox a o) : ∃ e, (S.box (mode := mode.both) hS (boxTwo hT hG β)).Emb
    ((T.fillTwo G S).box (wf_fillTwo hT hG hS) β) e := by
  have pulls : Pulls (HCirc.act β (S.gates.unroll.flatMap (T.pieceTwo G))) T.spread (S.gates.act (boxTwo hT hG β)) :=
    HCirc.pulls_of_unroll (β := boxTwo hT hG β) (G := T.spread) HCirc.unroll_flatMap fun g hg => by
      rw [HCirc.act_congr β (D := T.pieceTwo G g) HCirc.unroll_of]
      exact act_pieceTwo hT hG ((hS.wf (mode := mode.both)).unroll g hg) β
  have wf := (wf_fillTwo hT hG hS).mono HMode.le_both
  let _ := mode.both
  exact ⟨_, emb_pieces hS wf pulls rfl rfl rfl⟩

end HUnit

theorem Poly.hgate_first {Γ : Ctx} {ι ρ : Γ.ι → Type} [∀ i, Enc (ι i)] [∀ i, Enc (ρ i)]
    {g : ∀ i, HGate (ι i) (ρ i)} (h : Poly Γ g) : Poly Γ fun i => (g i).first := by poly [HGate.first]

theorem Poly.hunit_fillTwo {Γ : Ctx} {a' o' a'' o'' : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i) (o' i)}
    {G : ∀ i, HCirc (Fin (a' i) ⊕ Fin (o' i) ⊕ Fin (T i).w) (Fin (T i).r)}
    {S : ∀ i, HUnit (a'' i) (o'' i)} (hT : Poly Γ T) (hG : Poly Γ fun i => (T i).twin (G i)) (hS : Poly Γ S)
    (cost : PBd Γ fun i => (S i).cost) : Poly Γ fun i => (T i).fillTwo (G i) (S i) := by
  refine hS.once ?_
  keep hS
  refine hT.once ?_
  keep hT
  have gates := hT.hunit_gates
  refine gates.once ?_
  keep gates
  refine hG.once ?_
  keep hG
  have others := hG.hunit_gates
  refine others.once ?_
  keep others
  refine unit_pieces hS hT ((hS.hunit_gates.hcirc_unroll (cost.of_le fun _ =>
    HCirc.length_unroll_le.trans (Nat.le_add_left ..))).list_flatMap ?_)
  have second : Poly _ fun p : (Γ.ext _ fun i g => g ∈ (S i).gates.unroll).ι => p.2.1.second := by poly
  refine (((second.eq (const true)).ite' (piece hG.weaken others.weaken var.hgate_first).enc
    (piece hT.weaken gates.weaken var.hgate_first).enc).of_enc fun p => ?_)
  unfold HUnit.pieceTwo
  cases p.2.1.second <;> rfl

/-! ## Boxes that no template tells apart -/

/-- The two boxes are parts of one box. -/
@[expose] def HBox.Alike (β β' : HBox a o) : Prop := ∃ (γ : HBox a o) (e : _) (e' : _), β.Emb γ e ∧ β'.Emb γ e'

/-- The box without its second subroutine. -/
@[expose, reducible] def HBox.alone (β : HBox a o) : HBox a o := { β with alt x := ⟨β.V x, β.unitary x⟩ }

private theorem HJob.WF.law_alone [mode : HMode] [Phase] (single : ¬mode.two) {J : HJob} (h : J.WF a o)
    {β : HBox a o} : J.law β.alone = J.law β := by
  have acts : J.gates.act β.alone = J.gates.act β :=
    LinearMap.ext (HCirc.pulls_of_gates (β := β) (β' := β.alone) (G := id) fun g hg χ => by
      rcases g with _ | ⟨_, _, _, _, _ | _⟩ | _ | _
      case call.true => exact (single ((HCirc.All.unroll h _ hg).1 rfl).2).elim
      all_goals rfl)
  rw [law, state, acts]; rfl

namespace HBox.Alike

variable {β β' β'' : HBox a o}

theorem of_emb (h : β.Alike β') {e} (emb : β''.Emb β' e) : β.Alike β'' :=
  have ⟨γ, _, _, left, right⟩ := h
  ⟨γ, _, _, left, emb.trans right⟩

theorem law (h : β.Alike β') (x) : β.law x = β'.law x :=
  have ⟨_, _, _, left, right⟩ := h
  (left.law x).symm.trans (right.law x)

/-- Templates with one subroutine do not see the second subroutine of the box. -/
theorem dist [mode : HMode] [Phase] (h : β.Alike β'.alone) (single : ¬mode.two) {α : Type} {t : Alg holeSig α} {μ}
    (wf : t.Asks holeAns (HJob.WF a o)) (law : t.Dist (holeLaws β') μ) : t.Dist (holeLaws β) μ := by
  obtain ⟨_, _, _, left, right⟩ := h
  refine fun f => (wp_congr_fn (Laws.good _ 0) (fun J asked => ?_) f).trans (law f)
  have job := wf J (asked.mono holeAns_of_laws)
  have same := (left.job_law job).symm.trans ((right.job_law job).trans (job.law_alone single))
  have laws : holeLaws β J = holeLaws β' J := congrArg ({·}) same
  exact funext fun g => le_antisymm (Laws.fn_mono laws.le le_rfl) (Laws.fn_mono laws.ge le_rfl)

end HBox.Alike

/-! ## Subroutines with different numbers of wires -/

namespace HUnit

/-- One call of the first (`k = false`) or of the second subroutine. -/
@[expose, reducible] def once (k : Bool) (a o : ℕ) : HUnit a o := ⟨0, 1, .of [.call false
  ((List.finRange a).map .inl) ((List.finRange o).map fun i => .inr (.inl i)) 0 k]⟩

theorem ports_once : Gate.Ports a o ((List.finRange a).map .inl)
    ((List.finRange o).map fun i => (.inr (.inl i) : Fin a ⊕ Fin o ⊕ Fin 0)) :=
  ⟨by simp, by simp, (List.nodup_finRange _).map Sum.inl_injective,
    (List.nodup_finRange _).map (Sum.inr_injective.comp Sum.inl_injective), by simp [List.disjoint_left]⟩

private theorem reads_gate : ∀ i ∈ (List.finRange o).map fun i => (.inr (.inl i) : Fin a ⊕ Fin o ⊕ Fin 0),
    ¬i.isLeft := List.forall_mem_map.2 fun _ _ => nofun

theorem wf_once [HMode] [Phase] : (once false a o).WF a o :=
  ⟨HCirc.all_of.2 (List.forall_mem_singleton.2 ⟨nofun, ports_once⟩),
    HCirc.all_of.2 (List.forall_mem_singleton.2 reads_gate)⟩

theorem wf_once_second [mode : HMode] [Phase] (allow : mode.allow) : (once true a o).WF (mode := mode.both) a o :=
  .mk (mode := mode.both) (HCirc.all_of.2 (List.forall_mem_singleton.2 ⟨fun _ => ⟨allow, trivial⟩, ports_once⟩))
    (HCirc.all_of.2 (List.forall_mem_singleton.2 reads_gate))

@[simp] theorem calls_once (k : Bool) : (once k a o).calls = 1 := rfl

theorem cost_once (k : Bool) : (once k a o).cost = 2 * (a + o + 1) := by
  simp [once, cost, HCirc.cost, HGate.cost]; omega

theorem emb_once {β : HBox a o} :
    β.alone.Emb ((once false a o).box wf_once β) fun w => (Fin.elim0, fun _ => w) := by
  have inj : Injective fun w : β.W => ((Fin.elim0 : Fin 0 → Bool), fun _ : Fin 1 => w) :=
    fun _ _ e => congrFun (congrArg Prod.snd e) 0
  have acts (x) : Embeds (Prod.map id fun w => (Fin.elim0, fun _ => w)) ((once false a o).mat β x) (β.V x) := by
    refine .of_pull (injective_id.prodMap inj) (injective_id.prodMap inj) (wf_once.isUnitary β x) (β.unitary x)
      fun φ => funext fun ⟨y, w⟩ => ?_
    have gates := wf_once.act_at β x fun z => φ (fun i => z.1 (.inr (.inl i)), Fin.elim0, z.2)
    have same : (fun z : (Fin a ⊕ Fin o ⊕ Fin 0 → Bool) × (Fin 1 → β.W) =>
        φ (fun i => z.1 (.inr (.inl i)), Fin.elim0, z.2)) ∘ (once false a o).at' x = φ :=
      funext fun q => congrArg (fun u => φ (q.1, u, q.2.2)) (Subsingleton.elim ..)
    refine (congrFun (same ▸ gates) (y, Fin.elim0, fun _ => w)).symm.trans ((HGate.act_call ..).trans ?_)
    have read {n} (e : Fin n → Fin a ⊕ Fin o ⊕ Fin 0) (z) : Gate.read n ((List.finRange n).map e) z = z ∘ e :=
      funext fun k => by simp [Gate.read]
    rw [read, read]
    refine congrArg (β.V x *ᵥ · <| (y, w)) (funext fun u => congrArg φ (Prod.ext ?_ (Prod.ext rfl ?_)))
    · obtain ⟨-, len, -, nodup, -⟩ := ports_once (a := a) (o := o)
      exact (read (fun i => .inr (.inl i)) _).symm.trans (Gate.read_put len nodup u.1)
    · exact funext fun i => by simp [Fin.eq_zero i]
  refine ⟨inj, Prod.ext (Subsingleton.elim ..) rfl, acts, funext fun ⟨u, v⟩ => ?_, rfl, acts⟩
  obtain rfl : u = Fin.elim0 := Subsingleton.elim ..
  obtain ⟨w, rfl⟩ : ∃ w, v = fun _ => w := ⟨v 0, funext fun i => congrArg v (Subsingleton.elim ..)⟩
  exact .trans (by simp [box, tensorOfTwo_apply, tensorOfFamily_apply, Subsingleton.elim (Fin.elim0 : Fin 0 → Bool)
    fun _ => false])
    (funMatrix_mulVec_apply inj _ w).symm

/-- The gates of `X` on the first input and output wires and on the further wires and registers `e`, `f`. -/
@[expose] def spreadOn (X : HUnit a o) (ha : a ≤ A) (ho : o ≤ O) {w r : ℕ} (e : Fin X.w → Fin w) (f : Fin X.r → Fin r) :
    HCirc (Fin A ⊕ Fin O ⊕ Fin w) (Fin r) := X.gates.on (Sum.map (.castLE ha) (Sum.map (.castLE ho) e)) f

variable {X : HUnit a' o'} {ha : a' ≤ A} {ho : o' ≤ O} {w r : ℕ} {e : Fin X.w → Fin w} {f : Fin X.r → Fin r}

theorem WF.spreadOn [HMode] [Phase] (h : X.WF a o) (he : e.Injective) (hf : f.Injective) :
    (HUnit.mk w r (X.spreadOn ha ho e f)).WF a o :=
  ⟨h.wf.on ((Fin.castLE_injective _).sumMap ((Fin.castLE_injective _).sumMap he)) hf,
    h.reads.on _ (by rintro (_ | _ | _) h <;> first | rfl | cases h)⟩

/-- A unit on further wires and registers, which start and end in the state zero. -/
private theorem emb_on [HMode] [Phase] {D} (h : X.WF a o) (h' : (mk w r D : HUnit a' o').WF a o) (he : e.Injective)
    (hf : f.Injective) {β : HBox a o} (hβ : β.Plain)
    (same : D.unroll = (X.gates.on (Sum.map id (Sum.map id e)) f).unroll) :
    ∃ g, (X.box h β).Emb (box _ h' β) g := by
  let g (p : (Fin X.w → Bool) × (Fin X.r → β.W)) :=
    (Function.extend e p.1 fun _ => false, Function.extend f p.2 fun _ => β.zero)
  have g_inj : Injective g := (extend_injective he _).prodMap (extend_injective hf _)
  have zero : g (fun _ => false, fun _ => β.zero) = (fun _ => false, fun _ => β.zero) :=
    Prod.ext (extend_const ..) (extend_const ..)
  have pull := HCirc.act_congr β same ▸ HCirc.pulls_on (injective_id.sumMap (injective_id.sumMap he)) hf
    (fun _ => false) fun _ => β.zero
  refine ⟨g, h.emb h' g_inj ?_ pull zero ?_⟩
  · exact fun x q => Prod.ext (Hole.elim_extend he ..) rfl
  · rw [hβ, tensorOfFamily_single fun _ => β.zero, tensorOfFamily_single fun _ => β.zero, tensorOfTwo_single,
      tensorOfTwo_single,
      ← zero]
    exact funext fun p => by simp [Pi.single_apply, g_inj.eq_iff]

/-- One call of `X` on more wires and registers does what `X` does. -/
theorem alike_spreadOn [HMode] [Phase] (h : X.WF a o) (he : e.Injective) (hf : f.Injective) {β : HBox a o}
    (hβ : β.Plain) :
    (((once false A O).narrow a' o').box wf_once.narrow (box _ (h.spreadOn (ha := ha) (ho := ho) he hf) β)).Alike
      (X.box h β) := by
  have wf' := h.spreadOn (ha := ha) (ho := ho) he hf
  obtain ⟨_, filled⟩ := emb_fill (S := (once false A O).narrow a' o') wf_once.narrow wf' β
  let wire (k : Fin X.w) := (mk w r (X.spreadOn ha ho e f)).wire (w := A + O + 0) (r := 1)
    (.inr (0, .inl ((e k).castAdd r)))
  refine (emb_on (e := wire) (f := fun k => finProdFinEquiv ((0 : Fin 1), f k)) h
    (wf_once.narrow.fill wf') (fun k k' E => he (by simpa using wire_injective E))
    (fun k k' E => hf (by simpa using E)) hβ ?_).elim fun _ placed => ⟨_, _, _, filled, placed⟩
  refine (HCirc.unroll_on ..).trans ((congrArg _ HCirc.unroll_fill).trans ?_)
  simp only [narrow, spreadOn, HCirc.unroll_on, HCirc.unroll_of, List.map_cons, List.map_nil, List.flatMap_singleton,
    Bool.cond_false, HGate.map, piece, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  simp only [Function.comp_apply, HGate.map_map]
  congr 1
  funext i
  rcases i with i | i | i <;> simp [place, wire', Hole.narrowWire, wire, spreadOn]

/-! ## The box and a unit that calls it as the two subroutines -/

/-- A call of the first subroutine, which has `a` input and `o` output wires. -/
@[expose] def callFirst (a o a' o' : ℕ) : HUnit a o := (once false (a + a') (o + o')).narrow a o

/-- A call of the second subroutine, which has `a'` input and `o'` output wires. -/
@[expose] def callSecond (a o a' o' : ℕ) : HUnit a' o' := (once true (a + a') (o + o')).narrow a' o'

theorem wf_callFirst {mode : HMode} {_ : Phase} : (callFirst a o a' o').WF (mode := mode) (a + a') (o + o') :=
  wf_once.narrow

theorem wf_callSecond {mode : HMode} {_ : Phase} (allow : mode.allow) :
    (callSecond a o a' o').WF (mode := mode.both) (a + a') (o + o') :=
  have call := wf_once_second allow
  let _ := mode.both
  call.narrow

@[simp] theorem calls_callFirst : (callFirst a o a' o').calls = 1 := calls_narrow.trans (calls_once _)

@[simp] theorem calls_callSecond : (callSecond a o a' o').calls = 1 := calls_narrow.trans (calls_once _)

variable (U : HUnit a' o') (a o)

/-- The first subroutine: a call of the box, on a register next to those of `U`. -/
@[expose] def beside : HUnit (a + a') (o + o') := ⟨U.w, U.r + 1,
  (once false a o).spreadOn (Nat.le_add_right ..) (Nat.le_add_right ..) Fin.elim0 fun _ => Fin.last _⟩

/-- The second subroutine: the gates of `U`. -/
@[expose] def own : HCirc (Fin (a + a') ⊕ Fin (o + o') ⊕ Fin U.w) (Fin (U.r + 1)) :=
  U.spreadOn (Nat.le_add_left ..) (Nat.le_add_left ..) id Fin.castSucc

variable {U a o} [mode : HMode] [Phase]

theorem wf_beside : (U.beside a o).WF a o :=
  wf_once.spreadOn (injective_of_subsingleton _) (injective_of_subsingleton _)

theorem WF.own (h : U.WF a o) : ((U.beside a o).twin (U.own a o)).WF a o :=
  h.spreadOn injective_id (Fin.castSucc_injective _)

/-- The box whose subroutines are `β` and `U` with `β`. -/
@[expose] noncomputable def pairBox (h : U.WF a o) (β : HBox a o) : HBox (a + a') (o + o') := boxTwo wf_beside h.own β

theorem alike_callFirst (h : U.WF a o) {β : HBox a o} (hβ : β.Plain) :
    ((callFirst a o a' o').box (mode := mode.both) wf_callFirst (pairBox h β)).Alike β.alone :=
  (alike_spreadOn wf_once (injective_of_subsingleton _) (injective_of_subsingleton _) hβ).of_emb emb_once

omit mode [Phase] in
/-- A call of the first subroutine is a call of the box of `T`. -/
theorem box_callFirst {mode' : HMode} {ph' : Phase} [HMode] [Phase] {T : HUnit (a + a') (o + o')} {G} (hT : T.WF A O)
    (hG : (T.twin G).WF A O) (β : HBox A O) :
    (callFirst a o a' o').box (mode := mode') (ph := ph') wf_callFirst (boxTwo hT hG β) =
      ((once false _ _).narrow a o).box wf_once.narrow (T.box hT β) :=
  have first (γ : HBox (a + a') (o + o')) (x) : (callFirst a o a' o').box (mode := mode') (ph := ph') wf_callFirst
      { γ with alt := x } = ((once false _ _).narrow a o).box wf_once.narrow γ := rfl
  first (T.box hT β) _

omit mode [Phase] in
/-- A call of the second subroutine is a call of the box of `G`. -/
theorem box_callSecond {mode' : HMode} {ph' : Phase} (allow : mode'.allow) [HMode] [Phase]
    {T : HUnit (a + a') (o + o')} {G} (hT : T.WF A O) (hG : (T.twin G).WF A O) (β : HBox A O) :
    (callSecond a o a' o').box (mode := mode'.both) (ph := ph') (wf_callSecond allow) (boxTwo hT hG β) =
      ((once false _ _).narrow a' o').box wf_once.narrow (box _ hG β) := by
  have flip (γ : HBox (a + a') (o + o')) :
      (callSecond a o a' o').box (mode := mode'.both) (ph := ph') (wf_callSecond allow) γ =
        ((once false _ _).narrow a' o').box wf_once.narrow γ.flip := rfl
  have first (γ : HBox (a + a') (o + o')) (x) : ((once false _ _).narrow a' o').box wf_once.narrow { γ with alt := x } =
      ((once false _ _).narrow a' o').box wf_once.narrow γ := rfl
  exact (flip _).trans (first (box _ hG β) _)

theorem alike_callSecond (allow : mode.allow) (h : U.WF a o) {β : HBox a o} (hβ : β.Plain) :
    ((callSecond a o a' o').box (mode := mode.both) (wf_callSecond allow) (pairBox h β)).Alike (U.box h β) :=
  (box_callSecond allow wf_beside h.own β).symm ▸ alike_spreadOn h injective_id (Fin.castSucc_injective _) hβ

end HUnit

section
variable {Γ : Ctx} {a o a' o' : Γ.ι → ℕ} (ha : PolyU Γ a) (ho : PolyU Γ o)
include ha ho

private theorem Poly.hunit_once (k : Bool) : Poly Γ fun i => HUnit.once k (a i) (o i) := by
  have ins := (list_finRange ha).list_map (f := fun i k => (.inl k : Fin (a i) ⊕ Fin (o i) ⊕ Fin 0)) var.inl
  have outs := (list_finRange ho).list_map (f := fun i k => (.inr (.inl k) : Fin (a i) ⊕ Fin (o i) ⊕ Fin 0)) var.inl.inr
  refine hunit_mk ha ho (un_const 0) (un_const 1) (hcirc_of (cons ?_ nil))
  exact HGate.poly_call (const false) ins outs (const _) (const k)

theorem Poly.hunit_beside {U : ∀ i, HUnit (a' i) (o' i)} (hU : Poly Γ U) : Poly Γ fun i => (U i).beside (a i) (o i) :=
  hU.once fun hU => .hunit_mk (ha.weaken.un_add hU.hunit_a) (ho.weaken.un_add hU.hunit_o) (HUnit.polyU_w hU)
    (HUnit.polyU_r hU).un_succ ((hunit_once ha ho false).hunit_gates.weaken.hcirc_on
      (var.sum_map (by poly) (var.sum_map (by poly) ((const ()).of_enc fun p => p.2.1.elim0)))
      (fin_last (HUnit.polyU_r hU).toPoly).weaken)

theorem Poly.hunit_own {U : ∀ i, HUnit (a' i) (o' i)} (hU : Poly Γ U) :
    Poly Γ fun i => ((U i).beside (a i) (o i)).twin ((U i).own (a i) (o i)) :=
  hU.once fun hU => .hunit_mk (ha.weaken.un_add hU.hunit_a) (ho.weaken.un_add hU.hunit_o) (HUnit.polyU_w hU :)
    (HUnit.polyU_r hU).un_succ (hU.hunit_gates.hcirc_on (by poly) (by poly))

variable (ha' : PolyU Γ a') (ho' : PolyU Γ o')
include ha' ho'

theorem Poly.hunit_callFirst : Poly Γ fun i => HUnit.callFirst (a i) (o i) (a' i) (o' i) :=
  (hunit_once (ha.un_add ha') (ho.un_add ho') false).hunit_narrow ha ho

theorem Poly.hunit_callSecond : Poly Γ fun i => HUnit.callSecond (a i) (o i) (a' i) (o' i) :=
  (hunit_once (ha.un_add ha') (ho.un_add ho') true).hunit_narrow ha' ho'

theorem PBd.cost_callFirst : PBd Γ fun i => (HUnit.callFirst (a i) (o i) (a' i) (o' i)).cost :=
  ((PBd.const 4).mul (((ha.un_add ha').un_add (ho.un_add ho')).un_succ.bd)).of_le fun _ =>
    (HUnit.cost_narrow_le (Nat.le_add_right ..) (Nat.le_add_right ..)).trans_eq (by rw [HUnit.cost_once]; ring)

theorem PBd.cost_callSecond : PBd Γ fun i => (HUnit.callSecond (a i) (o i) (a' i) (o' i)).cost :=
  ((PBd.const 4).mul (((ha.un_add ha').un_add (ho.un_add ho')).un_succ.bd)).of_le fun _ =>
    (HUnit.cost_narrow_le (Nat.le_add_left ..) (Nat.le_add_left ..)).trans_eq (by rw [HUnit.cost_once]; ring)

end

end QL
