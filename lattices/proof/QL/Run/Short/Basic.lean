/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Stacks
import QL.Text.Alg.Semantics.Notes
public import QL.Text.Alg.Cost.Events

/-! # From an algorithm to a program of the tree machine

`Feas Γ ans t`: one program carries out `t i` on `Γ.inp i`, for all `i`, with polynomially many steps between two events
(calls and rounds of loops), and outputs, queries and recorded values have polynomial size, as long as the answers lie
in `ans`. The program is given the program `κ` that answers its calls. `Brisk Γ ans t` adds that the number of events is
polynomial. Both are one judgment with a parameter `Pace`; the rules hold for every pace and for every `Space`. -/

public section

namespace QL

open QL.BinaryTree Alg

/-- Whether a polynomial bound for the number of events is claimed. -/
@[poly_role pace]
class Pace where
  timed : Prop

/-- Nothing is claimed of the number of events. -/
@[reducible] instance Pace.free : Pace := ⟨False⟩

/-- The number of events is polynomial. -/
@[expose, reducible] def Pace.brisk : Pace := ⟨True⟩

/-- The values that `t i` records have polynomial size. -/
abbrev SmallRecords (Γ : Ctx) {S : Γ.ι → Interface} {β : Γ.ι → Type} (ans : ∀ i, AllowedAnswers (S i))
    (t : ∀ i, Alg (S i) (β i)) : Prop := Small Γ (fun _ => BinaryTree) fun i v => (t i).Noted (ans i) v

/-- Nothing is recorded. -/
theorem SmallRecords.none {Γ : Ctx} {S : Γ.ι → Interface} {β : Γ.ι → Type} {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (β i)} (h : ∀ i v, ¬(t i).Noted (ans i) v := by nofun) : SmallRecords Γ ans t :=
  ⟨_, .const 0, fun i v o => (h i v o).elim⟩

/-- One program carries out `t i` for all `i`, in polynomial time between events and, unless `Space` is free, in
polynomial space. -/
@[poly_judgment, poly_atom, extract_call]
structure Feas (Γ : Ctx) [pace : Pace] [Space] {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type}
    [∀ i, Enc (β i)] (ans : ∀ i, AllowedAnswers (S i)) (t : ∀ i, Alg (S i) (β i)) : Prop where
  program : @Stk Γ _ (fun _ => .nil) (fun _ => 0) (fun _ => ⊤) S _ (fun i => .none (S i)) β _ ans (fun _ _ => .nil) t
  queries : Γ.Bdd fun i K => (t i).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ K
  records : SmallRecords Γ ans t
  timely : Γ.Bdd fun i E => pace.timed → (t i).events (.on (ans i)) ≤ E

/-- One program carries out `t i` for all `i`, in polynomially many steps in every execution with answers in `ans`. -/
abbrev Brisk (Γ : Ctx) [Space] {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
    (ans : ∀ i, AllowedAnswers (S i)) (t : ∀ i, Alg (S i) (β i)) : Prop := Feas Γ (pace := .brisk) ans t

namespace Feas

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β σ : Γ.ι → Type}
  [∀ i, Enc (β i)] [∀ i, Enc (σ i)] {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)}
  {space : Space}

theorem intro {c K L Z m} (hK : PBd Γ K) (hL : PBd Γ L) (hZ : PBd Γ Z)
    (h : ∀ i, SimY (ans i) c (Γ.inp i) (t i) (K i) (L i) (Z i)) (hs : Small Γ β fun i => (t i).Out (ans i))
    (hm : PBd Γ m) (hq : ∀ i, (t i).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ m i)
    (hr : SmallRecords Γ ans t) : Feas Γ ans t :=
  ⟨.intro hK hL hZ h hs, ⟨m, hm, hq⟩, hr, _, .const 0, nofun⟩

theorem events (h : Brisk Γ ans t) : Γ.Bdd fun i E => (t i).events (.on (ans i)) ≤ E :=
  (h.timely (pace := .brisk)).imp fun _ _ le => le trivial

/-- A text that runs in polynomial time ends. -/
theorem events_ne_top (h : Brisk Γ ans t) (i : Γ.ι) : (t i).events (.on (ans i)) ≠ ⊤ :=
  have ⟨_, _, le⟩ := h.events
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (le i)

/-- The bound for the number of events is added, if the pace asks for one. -/
theorem paced {pace : Pace} (h : Feas Γ (pace := .free) ans t)
    (events : Γ.Bdd fun i E => pace.timed → (t i).events (.on (ans i)) ≤ E) : Feas Γ ans t :=
  ⟨h.program (pace := .free), h.queries (pace := .free), h.records (pace := .free), events⟩

theorem brisk {pace : Pace} (h : Feas Γ (pace := .free) ans t)
    (events : Γ.Bdd fun i E => (t i).events (.on (ans i)) ≤ E) : Feas Γ ans t :=
  h.paced (events.imp fun _ _ le _ => le)

/-- The states that a loop passes on are small. -/
theorem loop {b : ∀ i, σ i → Alg (S i) (σ i ⊕ β i)} {s : ∀ i, σ i} (hs : Poly Γ s)
    (hb : Feas (Γ.ext σ fun i => Reach (ans i) (b i) (s i)) (fun p => ans p.1) fun p => b p.1 p.2.1)
    (small : Small Γ σ fun i => Reach (ans i) (b i) (s i)) : Feas Γ ans fun i => .loop (b i) (s i) := by
  refine ⟨.loop (sa := fun _ _ => .nil) hs (fun _ => rfl) (hb.program.congr (fun _ => rfl) (fun _ => rfl) ?_) small,
    (hb.queries.of_ext small).imp fun _ _ short q ⟨s, r, o⟩ => short s r q o,
    (small.bind hb.records).mono fun _ _ ⟨s, r, o⟩ => ⟨s, r, o⟩, _, .const 0, nofun⟩
  rintro _ (_ | _) _ <;> rfl

variable {pace : Pace}

theorem feas (h : Feas Γ ans t) : Feas Γ (pace := .free) ans t :=
  .mk (pace := .free) h.program h.queries h.records ⟨_, .const 0, nofun⟩

/-- A bound for the number of events serves at every pace. -/
theorem anyPace (h : Brisk Γ ans t) : Feas Γ ans t := (h.feas (pace := .brisk)).brisk h.events

theorem simY (h : Feas Γ ans t) : ∃ᵈ c, ∃ K L Z, PBd Γ K ∧ PBd Γ L ∧ PBd Γ Z ∧
    ∀ i, SimY (ans i) c (Γ.inp i) (t i) (K i) (L i) (Z i) := h.program.1

theorem simZ (h : Feas Γ ans t) :
    ∃ᵈ c, ∃ K Z, PBd Γ K ∧ PBd Γ Z ∧ ∀ i, SimZ (ans i) c (Γ.inp i) (t i) (K i) (Z i) := h.program.sim

theorem sim (h : Feas Γ ans t) : ∃ᵈ c, ∃ K, PBd Γ K ∧ ∀ i, Sim (ans i) c (Γ.inp i) (t i) (K i) :=
  have ⟨c, _, _, hK, hZ, h⟩ := h.simZ
  ⟨c, _, hK.add ((PBd.const 16).mul hZ), fun i => (h i).sim⟩

theorem small (h : Feas Γ ans t) : Small Γ β fun i => (t i).Out (ans i) := h.program.2

/-- The field `queries`, at the pace that `h` has. -/
theorem asks (h : Feas Γ ans t) : Γ.Bdd fun i K => (t i).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ K :=
  h.queries

/-- One bound for the steps between events, the outputs and the queries. -/
theorem exists_bound (h : Feas Γ ans t) : ∃ᵈ c, ∃ K, PBd Γ K ∧ ∀ i, Sim (ans i) c (Γ.inp i) (t i) (K i) ∧
    (t i).Sure (ans i) (leafCount · ≤ K i) ∧ (t i).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ K i :=
  have ⟨c, _, hK, sim⟩ := h.sim
  have ⟨_, hz, small⟩ := h.small
  have ⟨_, hm, short⟩ := h.asks
  ⟨c, _, (hK.max hz).max hm, fun i => ⟨(sim i).mono (by omega), fun a o => (small i a o).trans (by omega),
    (short i).mono fun _ e => e.trans (by omega)⟩⟩

/-- A better bound for the size of the outputs: the statement stays, the bound that is read off the proof changes. -/
theorem resize (h : Feas Γ ans t) (hs : Small Γ β fun i => (t i).Out (ans i)) : Feas Γ ans t :=
  ⟨h.program.resize hs, h.asks, h.records, h.timely⟩

/-- The size of the outputs is also bounded through their type. -/
theorem byType (hs : Small Γ β fun _ _ => True) (h : Feas Γ ans t) : Feas Γ ans t := h.resize (h.small.min hs)

theorem resize_sure {Q : ∀ i, β i → Prop} (h : Feas Γ ans t) (hs : Small Γ β Q) (e : ∀ i, (t i).Sure (ans i) (Q i)) :
    Feas Γ ans t := h.resize (hs.mono e)

theorem mono {ans' : ∀ i, AllowedAnswers (S i)} (h : Feas Γ ans t) (e : ∀ i q a, ans' i q a → ans i q a) :
    Feas Γ ans' t :=
  ⟨h.program.anti e, h.asks.imp fun i _ short q o => short q (o.mono (e i)),
    h.records.mono fun i _ o => o.mono (e i),
    h.timely.imp fun i _ few timed => (events_mono fun q a ⟨_, m, z⟩ => e i q a (m a z)).trans (few timed)⟩

end Feas

instance {S : Interface} {β : Type} : Local.Lines (Alg S β) := ⟨fun line a k => (Alg.step line a).bind k⟩

local_rules [le, cond] Feas

local_rules Feas

namespace Feas

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α β γ σ : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] [∀ i, Enc (σ i)] {ans : ∀ i, AllowedAnswers (S i)}
  {P : ∀ i, α i → Prop} {t : ∀ i, Alg (S i) (β i)} {pace : Pace} {space : Space}

/-- It suffices to treat the situations `φ j` if every situation is one of them. -/
theorem of_surjective {κ : Type} (φ : κ → Γ.ι) (hφ : φ.Surjective)
    (h : Feas ⟨κ, fun j => Γ.inp (φ j), fun j => Γ.sz (φ j)⟩ (fun j => ans (φ j)) fun j => t (φ j)) : Feas Γ ans t :=
  of_cover (Δ := ⟨κ, fun j => Γ.inp (φ j), fun j => Γ.sz (φ j)⟩) hφ .inp (fun _ => rfl)
    (fun _ => List.forall₂_refl _) h

theorem pure {a : ∀ i, α i} (h : Poly Γ a) : Feas Γ ans fun i => .pure (a i) :=
  ⟨.pure h fun _ => rfl, ⟨_, .const 0, fun _ => .pure⟩, .none, _, .const 0, fun _ _ => zero_le⟩

theorem note {v : Γ.ι → BinaryTree} (h : Poly Γ v) : Feas Γ ans fun i => .note (v i) :=
  ⟨.note h, ⟨_, .const 0, fun _ _ => False.elim⟩, h.small, _, .const 0, fun _ _ => zero_le⟩

/-- A call is one event. -/
theorem of_ask {q : ∀ i, (S i).Query} (h : Feas Γ (pace := .free) ans fun i => .ask (q i)) :
    Feas Γ ans fun i => .ask (q i) := h.brisk ⟨_, .const 1, fun _ => (events_ask ..).trans_eq Nat.cast_one.symm⟩

theorem ask {q : ∀ i, (S i).Query} (h : PolyT Γ fun i => InterfaceCode.q (q i))
    (hs : Small Γ (fun i => (S i).Answer (q i)) fun i => ans i (q i)) : Feas Γ ans fun i => .ask (q i) :=
  have ⟨_, _, g, e⟩ := h.1
  of_ask (intro (g.add (.const 8)) (.const 0) (g.add (.const 8))
    (fun i => .ask (e i)) hs h.2 (fun _ => .ask le_rfl) .none)

theorem bind {k : ∀ i, β i → Alg (S i) (γ i)} (h : Feas Γ ans t)
    (hk : Feas (Γ.ext β fun i => (t i).Out (ans i)) (fun p => ans p.1) fun p => k p.1 p.2.1) :
    Feas Γ ans fun i => (t i).bind (k i) :=
  ⟨h.program.bind hk.program, (h.asks.and (hk.asks.of_ext h.small)).imp fun _ _ short => short.1.bind short.2,
    (h.records.or (h.small.bind hk.records)).mono fun _ _ => .imp_right fun ⟨a, o, o'⟩ => ⟨a, o, o'⟩,
    h.timely.map₂ (hk.timely.of_ext h.small) (fun _ E F few few' timed =>
      (wp_bind_le (good_on ..) (few timed) fun a o => few' a o timed).trans_eq (Nat.cast_add E F).symm) .add⟩

/-- What is known of the output of the first text is known to the second. -/
theorem bind_sure (P : ∀ i, β i → Prop) {k : ∀ i, β i → Alg (S i) (γ i)} (h : Feas Γ ans t)
    (sure : ∀ i, (t i).Sure (ans i) (P i)) (hk : Feas (Γ.ext β P) (fun p => ans p.1) fun p => k p.1 p.2.1) :
    Feas Γ ans fun i => (t i).bind (k i) := h.bind (hk.extMono sure)

/-- The output `a` of the first text is kept and known to the second: the rule behind the tactic `keep`. -/
theorem bind_share {t : ∀ i, Alg (S i) (α i)} {a : ∀ i, α i} {k : ∀ i, α i → Alg (S i) (β i)} (h : Feas Γ ans t)
    (sure : ∀ i, (t i).Sure (ans i) (· = a i)) (hk : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) →
      Feas (Γ.ext α fun i x => x = a i) (fun p => ans p.1) fun p => k p.1 (a p.1)) :
    Feas Γ ans fun i => (t i).bind (k i) := h.bind_sure _ sure (at_value hk)

/-- The value is computed once, recorded and returned. -/
theorem step {a : ∀ i, α i} (line : List ℕ) (h : Poly Γ a) : Feas Γ ans fun i => .step line (a i) :=
  have given : Feas (Γ.ext α fun _ _ => True) (fun p => ans p.1) fun p => .step line p.2.1 :=
    (note (((Poly.const line).mk .var).of_enc fun _ => rfl)).bind (pure Poly.var.weaken)
  given.le (Ctx.Le.refl.cut h fun _ => trivial)

theorem step_let {line} {a : ∀ i, α i} {k : ∀ i, α i → Alg (S i) (β i)} (ha : Poly Γ a)
    (hk : Feas (Γ.ext α fun i x => x = a i) (fun p => ans p.1) fun p => k p.1 p.2.1) :
    Feas Γ ans fun i => (Alg.step line (a i)).bind (k i) := (step line ha).bind (hk.extMono fun _ _ => out_step.1)

local_rules Feas

/-- A loop with an invariant `I` and a decreasing measure `m`. -/
theorem loop_measure {b : ∀ i, σ i → Alg (S i) (σ i ⊕ β i)} {s : ∀ i, σ i} (I : ∀ i, σ i → Prop) (m : ∀ i, σ i → ℕ)
    (hs : Poly Γ s) (hb : Feas (Γ.ext σ I) (fun p => ans p.1) fun p => b p.1 p.2.1) (small : Small Γ σ I)
    (hm : PBd Γ fun i => m i (s i)) (h₀ : ∀ i, I i (s i))
    (hI : ∀ i s s', I i s → (b i s).Out (ans i) (.inl s') → I i s' ∧ m i s' < m i s) :
    Feas Γ ans fun i => .loop (b i) (s i) := by
  have inv i x (r : Reach (ans i) (b i) (s i) x) : I i x := r.inv (h₀ i) fun s s' h o => (hI i s s' h o).1
  obtain ⟨_, hE, few⟩ := hb.timely.of_ext small
  refine (loop hs (hb.feas.extMono inv) (small.mono inv)).paced
    ⟨_, (hm.add (.const 1)).mul ((PBd.const 1).add hE), fun i timed => ?_⟩
  push_cast
  exact wp_loop_measure (good_on ..) (I i) (m i) (h₀ i) (hI i) fun x h => few i x h timed

theorem tick : Feas Γ ans fun _ => tick :=
  loop_measure (fun _ _ => True) (fun _ _ => 0) .unit (pure (.const _)) ⟨_, .const 1, fun _ _ _ => le_rfl⟩ (.const 0)
    (fun _ => trivial) nofun

theorem retry {t : ∀ i, Alg (S i) (Option (β i))} (h : Feas Γ (pace := .free) ans t) :
    Feas Γ (pace := .free) ans fun i => retry (t i) :=
  have again : Poly ((Γ.ext (fun _ => Unit) fun i => Reach (ans i) _ ()).ext _ fun p => (t p.1).Out (ans p.1))
      fun p => (p.2.1.elim (.inl ()) .inr : Unit ⊕ β p.1.1) :=
    (Poly.optionCases (b := fun _ => .inl ()) (f := fun _ => .inr) .var (.inl .unit) (.inr .var)).congr
      fun ⟨_, o, _⟩ => by cases o <;> rfl
  loop .unit (h.weaken.bind (pure again)) ⟨_, .const 1, fun _ _ _ => le_rfl⟩

/-- The rest of a list with a small state is small. -/
theorem small_rest {l : ∀ i, List (α i)} {I : ∀ i, List (α i) → σ i → Prop} (hl : Poly Γ l)
    (small : Small Γ σ fun i s => ∃ u v, l i = u ++ v ∧ I i u s) :
    Small Γ (fun i => List (α i) × σ i) fun i p => ∃ u, l i = u ++ p.1 ∧ I i u p.2 := by
  obtain ⟨_, hm, small⟩ := small
  refine ⟨_, hl.leafCount.add hm, fun i p ⟨u, e, inv⟩ => Nat.add_le_add ?_ (small i _ ⟨u, _, e, inv⟩)⟩
  have append := leafCount_append u p.1
  have pos := (enc u).size_pos
  rw [e]
  unfold QL.leafCount at *
  omega

theorem forEachUntil {l : ∀ i, List (α i)} {s : ∀ i, σ i} {f : ∀ i, α i → σ i → Alg (S i) (σ i ⊕ β i)}
    (I : ∀ i, List (α i) → σ i → Prop) (h₀ : ∀ i, I i [] (s i))
    (hI : ∀ i u x v s s', l i = u ++ x :: v → I i u s → (f i x s).Out (ans i) (.inl s') → I i (u ++ [x]) s')
    (small : Small Γ σ fun i s => ∃ u v, l i = u ++ v ∧ I i u s) (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Feas (Γ.ext (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2) (fun p => ans p.1)
      fun p => f p.1 p.2.1.1 p.2.1.2) : Feas Γ ans fun i => forEachUntil (l i) (s i) (f i) := by
  have member : Small Γ α fun i x => x ∈ l i := .of_le hl.leafCount fun _ _ => leafCount_le_of_mem
  have rounds : Small Γ (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2 :=
    (member.prod small).mono fun i p ⟨u, v, e, h⟩ => ⟨by simp [e], u, _, e, h⟩
  have found := rounds.bind (β := fun i => σ i ⊕ β i) hf.small
  have passed := small.bind (β := fun i => σ i ⊕ β i) (Poly.inl .var).small
  refine resize_sure ?_ (passed.or found) fun i => ?_
  rotate_left
  · refine (Sure.forEachUntil (P := fun b => ∃ p : α i × σ i, ∃ _ : ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2,
      (f i p.1 p.2).Out (ans i) (.inr b)) (I i) (h₀ i) fun u x v s e h => ?_).mono ?_ <;> rintro (_ | _) o
    exacts [hI i u x v s _ e h o, ⟨(x, s), ⟨u, v, e, h⟩, o⟩, .inl ⟨_, ⟨_, [], by simp, o⟩, rfl⟩, .inr o]
  refine loop_measure (fun i p => ∃ u, l i = u ++ p.1 ∧ I i u p.2) (fun _ p => p.1.length) (hl.mk hs)
    (listCases (.fst .var) (pure (.inr (.inl (.snd (.weakenSub .var))))) (bind ?_ (pure ?_))) (small_rest hl small)
    (hl.leafCount.of_le fun _ => (length_lt_leafCount _).le) (fun i => ⟨[], rfl, h₀ i⟩) fun i => ?_
  · refine feed₂ (f := f) hf Ctx.Le.refl.ext.ext (.resize_small (.fst .var) member.weaken.weaken fun p => ?_)
      (.resize_small (.snd (.weaken .var)) small.weaken.weaken fun p => ?_) fun p => ?_ <;>
    obtain ⟨u, e, e'⟩ := p.1.2.2
    exacts [by simp [e, p.2.2], ⟨u, _, e, e'⟩, ⟨u, _, p.2.2 ▸ e, e'⟩]
  · exact (Poly.sumCases (f := fun p s => .inl (p.1.2.1.2, s)) (g := fun _ a => .inr (.inr a)) .var
      (.inl (.mk (.snd (.weaken (.weaken .var))) .var)) (.inr (.inr .var))).congr fun ⟨_, o, _⟩ => by cases o <;> rfl
  · rintro ⟨_ | ⟨x, v⟩, s⟩ _ ⟨u, e, hu⟩ o
    · cases o
    · obtain ⟨r | r, o, ⟨⟩⟩ := o
      exact ⟨⟨_, by simp [e], hI i u x v s r e hu o⟩, Nat.lt_succ_self _⟩

/-- A loop over a list, whose length may have a bound of its own. -/
theorem forEach {l : ∀ i, List (α i)} {s : ∀ i, σ i} {f : ∀ i, α i → σ i → Alg (S i) (σ i)}
    (I : ∀ i, List (α i) → σ i → Prop) (h₀ : ∀ i, I i [] (s i))
    (hI : ∀ i u x v s, l i = u ++ x :: v → I i u s → (f i x s).Sure (ans i) (I i (u ++ [x])))
    (small : Small Γ σ fun i s => ∃ u v, l i = u ++ v ∧ I i u s) (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Feas (Γ.ext (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2) (fun p => ans p.1)
      fun p => f p.1 p.2.1.1 p.2.1.2)
    (length : PBd Γ fun i => (l i).length := hl.leafCount.of_le fun _ => (length_lt_leafCount _).le) :
    Feas Γ ans fun i => forEach (l i) (s i) (f i) := by
  have member : Small Γ α fun i x => x ∈ l i := .of_le hl.leafCount fun _ _ => leafCount_le_of_mem
  refine resize ?_ (small.mono fun i s o => ⟨_, [], by simp, Sure.forEach (I i) (h₀ i) (hI i) s o⟩)
  refine loop_measure (fun i p => ∃ u, l i = u ++ p.1 ∧ I i u p.2) (fun _ p => p.1.length) (hl.mk hs)
    (listCases (.fst .var) (pure (.inr (.snd (.weakenSub .var))))
      (bind ?_ (pure (.inl (.mk (.snd (.weaken .var)) .var)))))
    (small_rest hl small) length (fun i => ⟨[], rfl, h₀ i⟩) fun i => ?_
  · refine feed₂ (f := f) hf Ctx.Le.refl.ext.ext (.resize_small (.fst .var) member.weaken.weaken fun p => ?_)
      (.resize_small (.snd (.weaken .var)) small.weaken.weaken fun p => ?_) fun p => ?_ <;>
    obtain ⟨u, e, e'⟩ := p.1.2.2
    exacts [by simp [e, p.2.2], ⟨u, _, e, e'⟩, ⟨u, _, p.2.2 ▸ e, e'⟩]
  · rintro ⟨_ | ⟨x, v⟩, s⟩ _ ⟨u, e, hu⟩ o
    · cases o
    · obtain ⟨r, o, ⟨⟩⟩ := o
      exact ⟨⟨_, by simp [e], hI i u x v s e hu r o⟩, Nat.lt_succ_self _⟩

end Feas

end QL
