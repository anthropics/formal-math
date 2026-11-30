/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Sound.Expr
public import Crypto.Lang.Sound.Slots
import CryptoMeta.IndexBound
import Crypto.Util.List
public import Crypto.Lang.Sound.Passed

/-! # The slots of a call or a loop pass its arguments -/

namespace Crypto.Lang

open Asm
open Prog (Store)

variable {S : Set Cell} {C D : Store} {E : Env} {A : Bounds} {n m wd d t T K hi : ℕ} {N : ℕ × ℕ}
  {R W R' W' : Ctx} {Q Q' : List Shape} {r : R.Val} {w₀ w : W.Val} {k : Kind}
  {c : Arith} {a : Access} {f : Bool → ℕ}

/-- The location names the `m` cells `g`, which end by `hi`; its base is `t` or is not in `S`. -/
structure Loc.Names (l : Loc) (S : Set Cell) (t : ℕ) (D : Store) (m : ℕ) (g : ℕ → Spot) (hi : ℕ) : Prop where
  site : ∀ j < m, l.site D j = g j
  ends : l.EndsBy D m hi
  base : ∀ a, l = .mem (.reg a) → a = t ∨ (.addr, a) ∉ S

theorem Slot.At.names_fixed {nd na : ℕ} (h : (Slot.fixed a).At C f D d t) (ha : a.Valid S nd na T K C m hi) :
    ((Slot.fixed a).loc d t).Names S t D m (a.site C) hi ∧ (∀ k, a.loc.Suits k → ((Slot.fixed a).loc d t).Suits k) ∧
      ∀ k, a.loc.Suits k → a.loc.Writable k → ((Slot.fixed a).loc d t).Writable k := by
  have mem b' (hb : a.loc = .mem b') : (∀ k, a.loc.Suits k → ∀ x, (Loc.mem x).Suits k) ∧
      ∀ k, a.loc.Suits k → ∀ x, (Loc.mem x).Writable k :=
    ⟨fun | .data _, _, _ => .inr ⟨_, rfl⟩ | .idx _, h, _ | .nat _, ⟨h, _⟩, _ => (h _ hb).elim,
      fun _ h _ => ⟨nofun, by rintro _ rfl; exact (h _ hb).elim⟩⟩
  have ends : (a.bind t 0 0).2.EndsBy D m hi := fun b e => by
    have := h 0
    obtain ⟨l, off⟩ := a
    rw [e] at this
    cases l with
    | mem => exact (congrArg (·.2 + m) (Sum.inl.inj this)).trans_le (ha.off _ rfl).2
    | _ => cases this
  rw [loc]
  obtain ⟨-, -, e | ⟨_, _, hb, e⟩⟩ | ⟨_, hb, e⟩ := a.bind_cases t 0 0
  · exact ⟨⟨fun j _ => h j, ends, fun x e' => .inr (ha.stable x (e ▸ e'))⟩, fun _ => e ▸ id, fun _ _ => e ▸ id⟩
  · exact ⟨⟨fun j _ => h j, ends, e ▸ nofun⟩, fun k h => e ▸ (mem _ hb).1 k h _, fun k h _ => e ▸ (mem _ hb).2 k h _⟩
  · exact ⟨⟨fun j _ => h j, ends, by rw [e]; rintro _ ⟨⟩; exact .inl rfl⟩, fun k h => e ▸ (mem _ hb).1 k h _,
      fun k h _ => e ▸ (mem _ hb).2 k h _⟩

theorem Slot.during_eq (i : Fin n) (up : Bool) : during n i up = dir up i := by cases up <;> simp [during]

section

variable (h : E.Models C m A wd Q r w₀) (hA : A.Within T 0 0) {M : Demand ℕ}
  (hc : Evaluates c E.nd E.na T M.addend true C n)
include h hA

variable {k₀ : Kind} (x : Walk R W n k₀ k) {l : Loc}
  (whole : (Access.mk l (.lit 0)).Valid S E.nd E.na T 0 C k₀.size hi) (fits : l.Suits k₀) (hT : (x.demand M).peak ≤ T)
include whole fits hT

/-- In round `i` the location of the slot names the part of that round. -/
theorem Walk.names {i : Fin n} (hat : (x.erase E c l).At C (Slot.during n i) D d t) :
    let l' := (x.erase E c l).loc d t
    l'.Names S t D k.size (fun j => l.site C ((x.at i).offset r w₀ + j)) hi ∧ l'.Suits k ∧
      (l.Writable k₀ → l'.Writable k) ∧ ((∃ b, l = .mem b) → ∃ b, l' = .mem b) := by
  cases x with
  | fix p =>
    obtain ⟨valid, sites⟩ := p.reaches h hA whole fits hT
    obtain ⟨names, suits, writable⟩ := hat.names_fixed valid
    rw [p.loc_erase] at suits writable
    exact ⟨⟨fun j hj => (names.site j hj).trans (sites j hj), names.ends, names.base⟩, suits _ (p.suits fits),
      fun e => writable _ (p.suits fits) (p.writable e), fun e => (suits (.vec 0) (.inr e)).resolve_left nofun⟩
  | cur up p z =>
    obtain ⟨valid, sites⟩ := p.reaches h hA whole fits (le_of_max_le_left hT)
    obtain ⟨b, hb⟩ := (p.suits fits).resolve_left nofun
    replace hb := (p.loc_erase (E := E) l).trans hb
    have le := (z.at up i).offset_add_le (r := r) (w := w₀)
    have := (valid.off b hb).2
    simp only [erase, Slot.At, Slot.during_eq, (z.z.evaluates h hA (le_of_max_le_right hT) true).eval,
      (valid.addr hb).eval] at hat
    refine ⟨⟨fun j hj => ?_, ?_, ?_⟩, .inr ⟨_, rfl⟩, fun _ => ⟨nofun, nofun⟩, fun _ => ⟨_, rfl⟩⟩
    · refine Eq.trans ?_ ((sites _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) le)).trans
        (congrArg (Loc.site C · _) (Nat.add_assoc ..).symm))
      rw [erase]; generalize p.erase E l = a at *
      obtain ⟨_, _⟩ := a; subst hb
      simp [Slot.loc, Loc.site, Access.site, hat, Nat.add_assoc, -dir]
    · rintro _ ⟨⟩
      simp only [Step.offset, Ix.eval, Kind.size, Shape.size, Operand.eval_reg] at le this hat ⊢; index_bound
    · rintro _ ⟨⟩; exact .inl rfl

include hc in
theorem Walk.valid (hN : (x.demand M).addend ≤ N.1 ∧ x.perRound.addend ≤ N.2) :
    (x.erase E c l).Valid S E.nd E.na T N C n fun D => ∃ w : W.Val, E.Models D m A wd Q r w := by
  cases x with
  | fix p => exact (p.reaches h hA whole fits hT).1.toPeak.mono hN.1 (Nat.zero_le _)
  | cur up p z =>
    have valid := (p.reaches h hA whole fits (le_of_max_le_left hT)).1
    have hz := le_of_max_le_right hT
    obtain ⟨b, hb⟩ := (p.suits fits).resolve_left nofun
    replace hb := (p.loc_erase (E := E) l).trans hb
    rw [erase, Slot.Valid, (z.z.evaluates h hA hz true).eval]
    exact ⟨⟨b, hb⟩, ⟨_, _, hN.1, valid.toPeak,
      z.evaluates h hA hz hc le_rfl ((Nat.le_add_left ..).trans ((valid.off b hb).2.trans valid.le))⟩,
      fun D ⟨_, hD⟩ => (z.z.evaluates hD hA hz true).mono (hN := hN.2)⟩

end

theorem Slot.valid_index {up small : Bool} {V : Store → Prop} (hc : Evaluates c E.nd E.na T K true C n)
    (hS : temps E.nd E.na ⊆ S) (fits : small → n < 2 ^ 64) (hn : n ≤ T) (hN : (K, 1) ≤ N) :
    (Slot.index up small c).Valid S E.nd E.na T N C n V := by
  unfold index; split
  · exact ⟨hc.weaken.mono (hN := hN.1), fits ‹_›⟩
  · exact ⟨⟨_, rfl⟩, ⟨0, K, (Nat.zero_add K).trans_le hN.1,
      ⟨hS, nofun, by rintro _ ⟨⟩; exact ⟨.zero, by simpa [Arith.eval]⟩, le_rfl⟩, hc.cast (Nat.mul_one n).symm⟩,
      fun _ _ => .lit (.inr (by decide)) fun _ => hN.2⟩

section
variable {κ : Type} {Γ : List κ} {B : κ → Type 1} {τ : Args B Γ} {g : ∀ {k}, B k → Slot}

theorem Args.loc_mapSlots {k} (v : Var Γ k) :
    v.loc (mapSlots Slot.loc d t (τ.toList g)) = (g (τ.get v)).loc (d + v.ix) (t + v.ix) := by
  simp [Var.loc, getElem?_mapSlots, τ.getElem?_toList]

theorem Args.exists_of_mem_mapSlots {l} (hl : l ∈ mapSlots Slot.loc d t (τ.toList g)) :
    ∃ k, ∃ v : Var Γ k, l = (g (τ.get v)).loc (d + v.ix) (t + v.ix) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [length_mapSlots, τ.length_toList] at hi
  obtain ⟨_, v, rfl⟩ := Var.exists_ix hi
  exact ⟨_, v, by rw [← loc_mapSlots, Var.loc, List.getElem_eq_getD]⟩

end

namespace LoopArgs

variable (σ : LoopArgs R W Q n R' W' Q') {M : Demand ℕ} (hT : (σ.before M).peak ≤ T)
include hT

theorem peakR (v : Var R' k) : ((σ.r.get v).demand M).peak ≤ T :=
  (le_foldr_max (by simp [(σ.r.mem_toList (f := (·.demand M |>.peak))).2 ⟨_, v, rfl⟩])).trans hT

theorem peakW (v : Var W' k) : ((σ.w.get v).walk.demand M).peak ≤ T :=
  (le_foldr_max (by simp [(σ.w.mem_toList (f := (·.walk.demand M |>.peak))).2 ⟨_, v, rfl⟩])).trans hT

theorem peakQ {s : Shape} (v : Var Q' s) : ((σ.q.get v).walk.demand M).peak ≤ T :=
  (le_foldr_max (by simp [(σ.q.mem_toList (f := (·.walk.demand M |>.peak))).2 ⟨_, v, rfl⟩])).trans hT

variable (h : E.Models C m A wd Q r w₀) (hA : A.Within T 0 0)
include h hA

variable (hc : Evaluates c E.nd E.na T M.addend true C n) (hn : n ≤ M.peak)
  (hN : max M.addend (σ.before M).addend ≤ N.1 ∧ max 1 σ.during.addend ≤ N.2)

include hc hn hN in
public theorem valid_args : ∀ s ∈ (σ.slotsWith E c []).all,
    s.Valid (E.writes C m W) E.nd E.na T N C n fun D => ∃ w : W.Val, E.Models D m A wd Q r w := by
  simp only [before, during, Demand.join, max_le_iff, foldr_max_le_iff, List.forall_mem_append, Args.mem_toList,
    forall_exists_index] at hN
  obtain ⟨⟨-, -, ⟨r₁, w₁⟩, q₁⟩, -, -, ⟨r₂, w₂⟩, q₂⟩ := hN
  simp only [Slots.all, slotsWith, List.append_nil, List.mem_append, Args.mem_toList]
  rintro _ (⟨_, v, rfl⟩ | ⟨_, v, rfl⟩ | ⟨_, v, rfl⟩)
  · have hp := σ.peakR hT v
    have hN := And.intro (r₁ _ _ v rfl) (r₂ _ _ v rfl)
    generalize σ.r.get v = p at hp hN
    cases p with
    | fix p => exact (p.reaches h hA hp).1.toPeak.mono hN.1 (Nat.zero_le _)
    | inR a => exact a.walk.valid h hA hc (h.keptR.valid _ hA.mem) (h.keptR.laid _).suits hp hN
    | inW a => exact a.walk.valid h hA hc (h.keptW.valid _ hA.mem) (h.keptW.laid _).suits hp hN
    | index up small fits => exact Slot.valid_index hc Env.temps_subset_writes fits (hn.trans hp) hN
  · exact (σ.w.get v).walk.valid h hA hc (h.keptW.valid _ hA.mem) (h.keptW.laid _).suits (σ.peakW hT v)
      ⟨w₁ _ _ v rfl, w₂ _ _ v rfl⟩
  · exact (σ.q.get v).walk.valid h hA hc (h.validQ _ hA.wires) (.inr ⟨_, rfl⟩) (σ.peakQ hT v)
      ⟨q₁ _ _ v rfl, q₂ _ _ v rfl⟩

include hc hn hN in
/-- The slots of a loop can be evaluated, and one of them tells the end. -/
public theorem valid (few : n ≤ T) : ((σ.slots E c).exit E).isSome ∧
    (∃ extra, σ.slots E c = σ.slotsWith E c extra) ∧ ∀ s ∈ (σ.slots E c).all,
      s.Valid (E.writes C m W) E.nd E.na T N C n fun D => ∃ w : W.Val, E.Models D m A wd Q r w := by
  have args := σ.valid_args hT h hA hc hn hN
  unfold slots Slots.withCounter; split
  · exact ⟨‹_›, ⟨_, rfl⟩, args⟩
  · refine ⟨?_, ⟨_, rfl⟩, fun s hs => ?_⟩
    · rw [Slots.exit, List.findSome?_isSome_iff]
      refine ⟨_, List.mem_of_getElem? (i := (σ.slotsWith E c []).all.length) ((getElem?_mapSlots _ _).trans
        (congrArg _ (show _ = some (.index false c.isWord c) by simp [Slots.all, slotsWith, ← List.append_assoc]))), ?_⟩
      unfold Slot.index; split <;> rfl
    · simp only [Slots.all, ← List.append_assoc, List.mem_append, List.mem_singleton] at hs
      obtain hs | rfl := hs
      · exact args s (by simpa [Slots.all, slotsWith, or_assoc] using hs)
      · exact Slot.valid_index hc Env.temps_subset_writes (fun e => hc.eval ▸ Arith.eval_lt_of_isWord e) few
          ⟨le_of_max_le_left hN.1, le_of_max_le_left hN.2⟩

variable {extra : List Slot} {i : Fin n}
  (hat : AllSlots (Slot.At C (Slot.during n i) D) E.nd E.na (σ.slotsWith E c extra).all)
include hat

theorem argR {k} (v : Var R' k) : let l := ((σ.r.get v).erase E c).loc (E.nd + v.ix) (E.na + v.ix)
    l.Suits k ∧ (l.Names (E.writes C m W) (E.na + v.ix) D k.size
      (fun j => ((σ.r.get v).at i).site E C r w₀ j) A.mem ∨
    ∃ x : Cell, (x = (.data, E.nd + v.ix) ∨ x = (.addr, E.na + v.ix)) ∧ (∀ b, l ≠ .mem b) ∧ ∀ j < k.size,
      l.site D j = .inl x ∧ x.get D = k.flat (((σ.r.get v).at i).get r w₀ w) j) := by
  have hp := σ.peakR hT v
  have hat := hat v.ix _ ((List.getElem?_append_left (by
    simpa [slotsWith] using v.ix_lt)).trans (σ.r.getElem?_toList _ v))
  generalize σ.r.get v = p at hp hat
  cases p with
  | fix p =>
    obtain ⟨valid, fits, sites⟩ := p.reaches h hA hp
    obtain ⟨names, fits', -⟩ := hat.names_fixed valid
    exact ⟨fits' _ fits, .inl ⟨fun j hj => (names.site j hj).trans (sites j hj), names.ends, names.base⟩⟩
  | inR a =>
    have := a.walk.names h hA (h.keptR.valid _ hA.mem) (h.keptR.laid _).suits hp hat
    exact ⟨this.2.1, .inl this.1⟩
  | inW a =>
    have := a.walk.names h hA (h.keptW.valid _ hA.mem) (h.keptW.laid _).suits hp hat
    exact ⟨this.2.1, .inl this.1⟩
  | index up small =>
    -- The number of the round stands in an address register, or in a data register if it is a word.
    have round := Slot.during_eq i up
    cases small
    · refine ⟨nofun, .inr ⟨_, .inr rfl, nofun, fun j hj => ?_⟩⟩
      obtain rfl := Nat.lt_one_iff.1 hj
      exact ⟨rfl, hat.trans (.trans (by simp [Access.addr, Loc.base, Arith.eval]) round)⟩
    · refine ⟨nofun, .inr ⟨_, .inl rfl, nofun, fun j hj => ?_⟩⟩
      obtain rfl := Nat.lt_one_iff.1 hj
      exact ⟨rfl, hat.trans round⟩

theorem argW {k} (v : Var W' k) :
    let l := ((σ.w.get v).erase E c E.W).loc (E.nd + R'.length + v.ix) (E.na + R'.length + v.ix)
    l.Suits k ∧ l.Writable k ∧ l.Names (E.writes C m W) (E.na + R'.length + v.ix) D k.size
      (((σ.w.get v).at i).site E.W C r w₀) A.mem := by
  have hat := hat (R'.length + v.ix) ((σ.w.get v).erase E c E.W) (by
    have := σ.w.getElem?_toList (PlaceArg.erase E c E.W) v
    simp [Slots.all, slotsWith, List.getElem?_append_right, this,
      List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1])
  rw [← Nat.add_assoc, ← Nat.add_assoc] at hat
  have := (σ.w.get v).walk.names h hA (h.keptW.valid _ hA.mem) (h.keptW.laid _).suits (σ.peakW hT v) hat
  exact ⟨this.2.1, this.2.2.1 (h.writable _), this.1⟩

theorem argQ {s} (v : Var Q' s) : ∃ b, ((σ.q.get v).erase E c).loc (E.nd + R'.length + W'.length + v.ix)
    (E.na + R'.length + W'.length + v.ix) = .mem b ∧
    (Loc.mem b).Names (E.writes C m W) (E.na + R'.length + W'.length + v.ix) D s.size
      (fun j => .inl (.mem, window C Q E.Q (((σ.q.get v).at i).first r w₀ + j))) A.wires := by
  have hat := hat (R'.length + (W'.length + v.ix)) ((σ.q.get v).erase E c) (by
    have := σ.q.getElem?_toList (WireArg.erase E c) v
    simp [Slots.all, slotsWith, List.getElem?_append_right, this,
      List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1])
  simp only [← Nat.add_assoc] at hat
  obtain ⟨names, -, -, mem⟩ := (σ.q.get v).walk.names h hA (h.validQ _ hA.wires) (.inr ⟨_, rfl⟩) (σ.peakQ hT v) hat
  obtain ⟨b, e⟩ := mem ⟨_, rfl⟩
  exact ⟨b, e, e ▸ ⟨fun j hj => (names.site j hj).trans (h.site_wires ((σ.q.get v).at i) _ hj), names.ends,
    names.base⟩⟩

/-- The addresses of the arguments stand in the registers of the slots, or in registers that are not written. -/
theorem base_slots {l} (hl : l ∈ ((σ.slotsWith E c extra).env E).R ++ ((σ.slotsWith E c extra).env E).W ++
    ((σ.slotsWith E c extra).env E).Q) {a} (e : l = .mem (.reg a)) :
    (E.na ≤ a ∧ a < E.na + (R'.length + (W'.length + Q'.length))) ∨ (.addr, a) ∉ E.writes C m W := by
  simp only [Slots.env, slotsWith, List.mem_append, Args.length_toList] at hl
  rcases hl with (hl | hl) | hl <;> obtain ⟨_, v, rfl⟩ := Args.exists_of_mem_mapSlots hl <;> have := v.ix_lt
  · exact (σ.argR (w := w₀) hT h hA hat v).2.elim (fun names => (names.base a e).imp_left (by omega))
      fun ⟨_, _, h, _⟩ => (h _ e).elim
  · exact ((σ.argW hT h hA hat v).2.2.base a e).imp_left (by omega)
  · obtain ⟨b, e', names⟩ := σ.argQ hT h hA hat v
    exact (names.base a (e'.symm.trans e)).imp_left (by omega)

/-- At round `i`, the body's environment names the arguments of that round. -/
public theorem passed (hD : Agree (E.writes C m W) C D) :
    (σ.at i).Passed E ((σ.slotsWith E c extra).env E) A D m r w₀ w := by
  have argR {k} := σ.argR (w := w) (k := k) hT h hA hat
  have argW {k} := σ.argW (k := k) hT h hA hat
  have argQ {s} := σ.argQ (s := s) hT h hA hat
  have site L {κ} {Γ : List κ} {k} (v : Var Γ k) j : Lang.site L D v.ix j = (v.loc L).site D j := rfl
  refine ⟨Nat.le_add_right .., Nat.le_succ_of_le (Nat.le_add_right ..), rfl, fun _ v => ?laidR, fun _ v => ?laidW,
    fun v => ?writable, fun v j hj => ?siteR, fun v j hj => ?siteW, fun v j hj => ?siteQ, fun v => ?boundQ, ?lengthQ,
    fun l hl a e => ?stable⟩ <;>
    simp only [Slots.env, slotsWith, Args.loc_mapSlots, site, Args.length_toList, at_r, at_w, at_q, Args.get_map]
  case laidR => exact ⟨(argR v).1, (argR v).2.elim (·.ends) fun ⟨_, _, h, _⟩ b e => (h b e).elim⟩
  case laidW => exact ⟨(argW v).1, (argW v).2.2.ends⟩
  case writable => exact (argW v).2.1
  case siteR =>
    obtain names | ⟨x, hx, -, hx'⟩ := (argR v).2
    · refine .inl ((names.site j hj).trans ?_)
      generalize (σ.r.get v).at i = p
      cases p <;> simp only [Src.site, Place.site, h.keptR.site_eq hD, h.keptW.site_eq hD]
    · have := v.ix_lt
      exact .inr ⟨x, by rcases hx with rfl | rfl <;> simp [Slots.all] <;> index_bound, hx' j hj⟩
  case siteW => exact ((argW v).2.2.site j hj).trans (congrFun₂ (h.keptW.site_eq hD) _ _).symm
  case siteQ =>
    obtain ⟨b, e, names⟩ := argQ v
    rw [e, h.window_eq hD]; exact congrArg (·.2) (Sum.inl.inj (names.site j hj))
  case boundQ =>
    obtain ⟨b, e, names⟩ := argQ v
    rw [e]; exact names.ends b rfl
  case lengthQ => simp [length_mapSlots]
  case stable =>
    rw [h.writes_eq hD]
    exact (σ.base_slots hT h hA hat hl e).imp_left fun _ => by simp [Slots.all]; omega

end LoopArgs

end Crypto.Lang
