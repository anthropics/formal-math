/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Rules.Texts
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Cases
public import QL.Run.Long.Rules.Basic
public import QL.Text.Alg.Cost.Unpaid

/-! # Long data: the rules for loops in texts

A round pays for the state and the members that it returns; `N` pays for the list and the first state. The rules
`…Small` are for short states and members. All rules are instances of one loop, `sweep`. -/

public section

open scoped ENNReal

namespace QL

open Alg

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {N n : Γ.ι → ℕ}
  {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
  {α β γ σ ρ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] [∀ i, Enc (σ i)] [∀ i, Enc (ρ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)} {l : ∀ i, List (α i)} {s : ∀ i, σ i}

/-! ## The rounds of a loop over one list -/

section Rounds
variable {S : Interface} {α γ σ ρ : Type}

/-- The members that are still to be read, the state, and the output so far. -/
private structure Sweep (α σ γ : Type) where
  rest : List α
  state : σ
  out : List γ

/-- One round: `step` gets the next member and the state. -/
private def sweepStep (step : Option α → σ → Alg S ((σ × List γ) ⊕ ρ)) (p : Sweep α σ γ) :
    Alg S (Sweep α σ γ ⊕ (List γ × ρ)) :=
  (step p.rest.head? p.state).bind fun r =>
    .pure (r.elim (fun x => .inl ⟨p.rest.tail, x.1, p.out ++ x.2⟩) fun y => .inr (p.out, y))

/-- A round that appends nothing. -/
private def silently (t : Alg S (σ ⊕ ρ)) : Alg S ((σ × List Unit) ⊕ ρ) := t.bind fun r => .pure (r.map (·, []) id)

/-- A round without a state that appends the output of `t`. -/
private def single (t : Alg S γ) : Alg S ((Unit × List γ) ⊕ Unit) := t.bind fun y => .pure (.inl ((), [y]))

/-- A round that does not end the loop. -/
private def onward (t : Alg S σ) : Alg S (σ ⊕ σ) := t.bind fun r => .pure (.inl r)

/-- The round for the next member; without a member the state is returned. -/
private def memberStep (f : α → Alg S ((σ × List γ) ⊕ ρ)) (o : Option α) (x : σ) : Alg S ((σ × List γ) ⊕ σ ⊕ ρ) :=
  o.elim (.pure (.inr (.inl x))) fun a => (f a).bind fun r => .pure (r.map id .inr)

/-- The round with the number `j`; from `n` on the state is returned. -/
private def countStep (n : ℕ) (f : ℕ → Alg S ((σ × List γ) ⊕ ρ)) (j : ℕ) (x : σ) :
    Alg S (((ℕ × σ) × List γ) ⊕ σ ⊕ ρ) :=
  if j < n then (f j).bind fun r => .pure (r.map (fun y => ((j + 1, y.1), y.2)) .inr) else .pure (.inr (.inl x))

variable [SigBig S] [Enc α] [Enc γ] [Enc σ] [Enc ρ] {ans : AllowedAnswers S} {K : ℕ}

omit [Enc α] in
private theorem Alg.Credit.raise {t : Alg S α} {c : ℕ} {size : α → ℕ} (h : t.Credit ans c K size) (d : ℕ) :
    t.Credit ans (d + c) K fun a => d + size a := h.of_le fun _ _ => le_rfl

/-- A round with the credit `c` pays for what it returns, but for a result that is no longer than the state `x`. -/
private def Settles (ans : AllowedAnswers S) (c K : ℕ) (t : Alg S ((σ × List γ) ⊕ ρ)) (x : σ) : Prop :=
  t.Credit ans c K (Sum.elim leafCount fun y => leafCount y - leafCount x)

private theorem Settles.of_pays {t : Alg S ((σ × List γ) ⊕ ρ)} {x} (h : t.Pays ans K leafCount) :
    Settles ans K K t x := by
  refine (h.of_le ?_).credit
  rintro (_ | _) _
  exacts [Nat.le_add_left .., (Nat.sub_le ..).trans (Nat.le_add_left ..)]

variable {step : Option α → σ → Alg S ((σ × List γ) ⊕ ρ)}

/-- The list and the state pay for reading the member and the state in every round. -/
private theorem Settles.reading {p : Sweep α σ γ}
    (h : Settles ans (K * (leafCount p.rest.head? + 1)) K (step p.rest.head? p.state) p.state) :
    ∃ c, (sweepStep step p).Credit ans c (3 * (K + 1))
    (Sum.elim (fun p : Sweep α σ γ => (K + 1) * leafCount p.rest + leafCount p.state) 0) ∧
      leafCount p.rest.head? + leafCount p.state + 1 + c ≤ (K + 1) * leafCount p.rest + leafCount p.state +
        3 * (K + 1) := by
  have round := Credit.raise h ((K + 1) * leafCount p.rest.tail)
  refine ⟨_, (round.bind ?_).mono le_rfl (by omega), ?_⟩
  · rintro (x | y) _
    exacts [.pure (Nat.add_le_add_left (Nat.le_add_right ..) _), .pure (Nat.zero_le _)]
  · have := leafCount_head?_add_tail_le p.rest
    nlinarith

/-- The list, the state and the output so far pay for the result. -/
private theorem Settles.result {p : Sweep α σ γ}
    (h : Settles ans (K * (leafCount p.rest.head? + 1)) K (step p.rest.head? p.state) p.state) :
    (sweepStep step p).Credit ans (K * leafCount p.rest + leafCount p.state + leafCount p.out + 3 * K)
    (3 * K) (Sum.elim (fun p : Sweep α σ γ => K * leafCount p.rest + leafCount p.state + leafCount p.out)
      leafCount) := by
  have round := Credit.raise h (K * leafCount p.rest.tail + leafCount p.state + leafCount p.out)
  refine (round.bind ?_).mono ?_ (by omega)
  · rintro (⟨x, o⟩ | y) _ <;> refine .pure ?_
    · have := leafCount_append p.out o
      simp only [Sum.elim_inl, leafCount, enc_mk, BinaryTree.size_cons] at *
      omega
    · simp only [Sum.elim_inr, leafCount, enc_mk, BinaryTree.size_cons]
      omega
  · have := leafCount_head?_add_tail_le p.rest
    nlinarith

end Rounds

private theorem wp_congr {S : Interface} {α ω : Type} {_ : Marking (ω → ℝ≥0∞)} {E : FnT S ω} {x} {t : Alg S α} {f g m}
    (h : ∀ a, f a = g a) :
    t.wp E x f m = t.wp E x g m := by rw [funext h]

/-- Two rounds run the same text and treat both kinds of its results alike. -/
local macro "same_round" : tactic => `(tactic|
  (intro _ _ _ _ _ _ _
   simp only [sweepStep, silently, memberStep, appUntil, wp_bind, List.head?_cons, Option.elim]
   exact wp_congr (by rintro (_ | _) <;> rfl)))

private theorem rehid {α β : Γ.ι → Type} (P : ∀ i, α i → Prop) {Q : ∀ i, β i → Prop} (χ : ∀ i, α i → β i)
    (h : ∀ i a, P i a → Q i (χ i a)) : (Γ.hid α P).Le (Γ.hid β Q) fun p => ⟨p.1, ⟨χ p.1 p.2.1.val⟩, h _ _ p.2.2⟩ :=
  Ctx.Le.refl.ext.cut .hid _

private theorem no_output {Q : ∀ _, List Unit → Prop} (h : ∀ i o, Q i o → o = []) : FitAll Γ M (fun _ => List Unit) Q :=
  .of_fit (.const 1) fun i o ho => h i o ho ▸ le_rfl

/-- A state is the first one or has been returned by a round. -/
private theorem states_fit {Q : ∀ i, (σ i × List (γ i)) ⊕ ρ i → Prop} (hs : Lng Γ V N M s) (h : FitAll Γ M _ Q) :
    FitAll Γ M σ fun i x => x = s i ∨ ∃ o, Q i (.inl (x, o)) :=
  (FitAll.of_fit hs.sizeM fun _ _ e => e ▸ le_rfl).or
    (h.of_size fun _ _ ⟨_, h⟩ => ⟨_, h, (Nat.le_add_right ..).trans (Nat.le_add_left ..)⟩)

private theorem Lng.sumMap {T : Γ.ι → ℕ} {x : ∀ i, α i ⊕ β i} {f : ∀ i, α i → γ i} {g : ∀ i, β i → ρ i}
    (h : Lng Γ V T M x)
    (hf : Lng (Γ.hid α fun i a => x i = .inl a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      (fun p => p.2.1.val) → Lng (Γ.hid α fun i a => x i = .inl a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1)
        (fun p => M p.1) fun p => f p.1 p.2.1.val)
    (hg : Lng (Γ.hid β fun i a => x i = .inr a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      (fun p => p.2.1.val) → Lng (Γ.hid β fun i a => x i = .inr a) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1)
        (fun p => M p.1) fun p => g p.1 p.2.1.val) : Lng Γ V T M fun i => (x i).map (f i) (g i) :=
  (h.sumElim (fun a => (hf a).inl) fun b => (hg b).inr).congr fun i => by cases x i <;> rfl

/-- The output so far is attached to the result. -/
private theorem Lng.spread {T : Γ.ι → ℕ} {r : ∀ i, β i × (α i ⊕ ρ i)} (h : Lng Γ V T M r) :
    Lng Γ V T M fun i => (r i).2.map (·, (r i).1) (·, (r i).1) :=
  h.snd.sumMap (·.mk h.fst.weakenHid) (·.mk h.fst.weakenHid)

namespace Big

/-- A function of the output, given by the way in which it is computed from the output. -/
private theorem mapOut {f : ∀ i, β i → γ i} (h : Big Γ V M ans t)
    (hf : Lng (Γ.hid β fun i => (t i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => leafCount p.2.1.val)
        (fun p => M p.1) (fun p => p.2.1.val) →
      Lng (Γ.hid β fun i => (t i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => leafCount p.2.1.val)
        (fun p => M p.1) fun p => f p.1 p.2.1.val) :
    Big Γ V M ans fun i => (t i).bind fun b => .pure (f i b) := h.map (hf (.var .refl h.fitAll.var))

omit [∀ i, Enc (β i)] in
private theorem inside {k : ∀ i, β i → Alg (S i) (γ i)}
    (h : Big Γ V M ans fun i => (Alg.after (N i) (t i)).bind (k i)) :
    Big Γ V M ans fun i => .after (N i) ((t i).bind (k i)) := h.same fun _ => .after_bind

/-- The round that returns the state. -/
private theorem stop (hs : Lng Γ V N M s) :
    Big Γ V M ans fun i => .after (N i) (.pure (.inr (.inl (s i)) : α i ⊕ σ i ⊕ ρ i)) := long hs.inl.inr

private theorem silent {t : ∀ i, Alg (S i) (σ i ⊕ ρ i)} (h : Big Γ V M ans t) : Big Γ V M ans fun i => silently (t i) :=
  h.mapOut (·.sumMap (·.mk .nil) id)

private theorem listed (h : Big Γ V M ans t) :
    Big Γ V M ans fun i => (t i).bind fun y => .pure (.inl ((), [y]) : _ ⊕ Unit) :=
  h.mapOut fun y => ((Lng.const ()).mk (y.cons .nil)).inl

/-- The loop `b'` does round by round what `b` does; its result is `φ` of the result of `b`. -/
private theorem simulate {σ τ : Γ.ι → Type} {s : ∀ i, σ i} {b : ∀ i, σ i → Alg (S i) (σ i ⊕ β i)}
    {b' : ∀ i, τ i → Alg (S i) (τ i ⊕ γ i)} (h : Big Γ V M ans fun i => .after (N i) (.loop (b i) (s i)))
    (χ : ∀ i, σ i → τ i) (φ : ∀ i, β i → γ i)
    (hφ : ∀ {Δ : Ctx} {ψ : Δ.ι → Γ.ι} {W T M} {y : ∀ j, β (ψ j)}, Lng Δ W T M y → Lng Δ W T M fun j => φ _ (y j))
    (round : ∀ i x, Same (ans i) (b' i (χ i x)) ((b i x).bind fun r => .pure (r.map (χ i) (φ i)))) :
    Big Γ V M ans fun i => .after (N i) (.loop (b' i) (χ i (s i))) :=
  (h.mapOut hφ).inside.same fun i => .after (Same.loop (χ i) (φ i) fun x _ => round i x).symm

/-- The loop over one list, in which a round reads the member and the state without paying. -/
private theorem sweep {step : ∀ i, Option (α i) → σ i → Alg (S i) ((σ i × List (γ i)) ⊕ ρ i)}
    (I : ∀ i, Sweep (α i) (σ i) (γ i) → Prop) (hl : Lng Γ V N M l) (hs : Lng Γ V N M s) (h₀ : ∀ i, I i ⟨l i, s i, []⟩)
    (hI : ∀ i p x, I i p → (step i p.rest.head? p.state).Out (ans i) (.inl x) → I i ⟨p.rest.tail, x.1, p.out ++ x.2⟩)
    (hb : Big (Γ.hid _ I) (fun p => enc p.2.1.val.rest.head? :: enc p.2.1.val.state :: V p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => .after (leafCount p.2.1.val.rest.head? + leafCount p.2.1.val.state)
        (step p.1 p.2.1.val.rest.head? p.2.1.val.state))
    {K : Γ.ι → ℕ} (hK : PBd Γ K) (settles : ∀ i p, I i p →
      Settles (ans i) (K i * (leafCount p.rest.head? + 1)) (K i) (step i p.rest.head? p.state) p.state)
    (room : FitAll Γ M (fun i => List (γ i)) fun i o => ∃ p, I i p ∧ o = p.out) :
    Big Γ V M ans fun i => .after (N i) (.loop (sweepStep (step i)) ⟨l i, s i, []⟩) := by
  obtain ⟨A, hA, le⟩ := ((hl.size.mul (hK.add (.const 1))).add hs.size).succ.exists_nat
  have inv {i p} (r : Reach (ans i) (sweepStep (step i)) ⟨l i, s i, []⟩ p) : I i p := by
    refine r.inv (h₀ i) ?_
    rintro p _ h ⟨x | y, o, ⟨⟩⟩
    exact hI i p x h o
  let place {i} (p : List (α i) × List Unit × σ i × List (γ i)) : Sweep (α i) (σ i) (γ i) := ⟨p.1, p.2.2.1, p.2.2.2⟩
  let orders {i} (r : (σ i × List (γ i)) ⊕ ρ i) := r.map (fun x => (x.1, x.2, false, true, false)) id
  have round := (hb.le (rehid (fun i p => I i (place p)) (fun _ => place) fun _ _ h => h)).mapOut (f := fun _ => orders)
    (·.sumMap (fun x => x.fst.mk (x.snd.mk (.const (false, true, false)))) id)
  let ordered i o (_ : Option Unit) x :=
    (Alg.after (leafCount o + leafCount x) (step i o x)).bind fun r => .pure (orders r)
  have kept i p p' (h : I i (place p)) : (passStep (ordered i) p).Out (ans i) (.inl p') → I i (place p') := by
    rintro ⟨_, ⟨x | y, o, rfl⟩, ⟨⟩⟩
    exact hI i (place p) x h (out_after.1 o)
  have scanned := pass (l' := fun _ => []) (step := ordered) _ hl .nil hs h₀ kept (round.vars [0, 2] 3)
    (room.mono fun i o ⟨p, h, e⟩ => ⟨_, h, e⟩)
  have paid : Big Γ V M ans fun i => .after (N i) (.loop (fun p =>
      .after (leafCount p.rest.head? + leafCount p.state) (sweepStep (step i) p)) ⟨l i, s i, []⟩) :=
    scanned.simulate (fun _ => place) (fun _ => id) id fun i p _ _ _ _ _ _ _ => by
      simp only [ordered, passStep, sweepStep, wp_bind, wp_after_apply]
      exact congrArg _ (wp_congr (by rintro (_ | _) <;> rfl))
  have reading i p (r : Reach (ans i) _ _ p) := (settles i p (inv r)).reading
  have result i := Credit.loop _ fun p r => (settles i p (inv r)).result
  refine paid.refine (fun _ b => b) (((((PBd.const 3).mul (hK.add (.const 1))).add (.const 1)).add hA).add (.const 1))
    (fun i => Credit.refines_loop _ _ ?_ (reading i)) (fun i b o => ?_) (fun i q o => ?_)
    ⟨_, ((PBd.const 3).mul hK).add hA, fun i => ((result i).mono le_rfl (Nat.le_add_right ..)).after ?_⟩
  · exact (Nat.le_succ _).trans (le i)
  · obtain ⟨p, r, o⟩ := out_after.1 o
    exact ⟨out_after.2 ⟨p, Reach.after r, out_after.2 o⟩, rfl⟩
  · obtain ⟨p, r, o⟩ := asked_after.1 o
    exact asked_after.2 ⟨p, Reach.after r, asked_after.2 o⟩
  · have start := le i
    simp only [leafCount, enc_nil, BinaryTree.size_nil] at *
    nlinarith

/-! ## Loops without a list -/

section
variable {b : ∀ i, σ i → Alg (S i) ((σ i × List (γ i)) ⊕ ρ i)} (I : ∀ i, σ i → List (γ i) → Prop)
  (h₀ : ∀ i, I i (s i) []) (hI : ∀ i x o y, I i x o → (b i x).Out (ans i) (.inl y) → I i y.1 (o ++ y.2))
include h₀ hI

/-- A round reads its state without paying. -/
private theorem emitFree (hs : Lng Γ V N M s)
    (hb : Big (Γ.hid σ fun i x => ∃ o, I i x o) (fun p => enc p.2.1.val :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => .after (leafCount p.2.1.val) (b p.1 p.2.1.val))
    {K : Γ.ι → ℕ} (hK : PBd Γ K) (settles : ∀ i x o, I i x o → Settles (ans i) (K i) (K i) (b i x) x)
    (room : FitAll Γ M (fun i => List (γ i)) fun i o => ∃ x, I i x o) :
    Big Γ V M ans fun i => .after (N i) (emit (b i) (s i)) := by
  let J i (p : Sweep Unit (σ i) (γ i)) := I i p.state p.out
  have round := (hb.le (rehid J (fun _ p => p.state) fun _ _ h => ⟨_, h⟩)).after_mono
    (N' := fun p : (Γ.hid _ J).ι => leafCount p.2.1.val.rest.head? + leafCount p.2.1.val.state)
      (.of_nat_le fun _ => by dsimp only; omega)
  have swept := sweep (l := fun _ => []) (step := fun i _ => b i) J .nil hs h₀ (fun i _ _ => hI i _ _ _) round.tail hK
    (fun i p h => (settles i _ _ h).mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) le_rfl)
    (room.mono fun i o ⟨p, h, e⟩ => ⟨p.state, e ▸ (h : I i p.state p.out)⟩)
  exact swept.simulate (fun _ p => (p.state, p.out)) (fun _ => id) id fun _ _ => by same_round

theorem emit (hs : Lng Γ V N M s)
    (hb : Big (Γ.hid σ fun i x => ∃ o, I i x o) (fun p => enc p.2.1.val :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => b p.1 p.2.1.val)
    (room : FitAll Γ M (fun i => List (γ i)) fun i o => ∃ x, I i x o) :
    Big Γ V M ans fun i => .after (N i) (emit (b i) (s i)) := by
  obtain ⟨_, hK, pays⟩ := hb.pays
  obtain ⟨K, hK, le⟩ := hK.of_hid
  exact emitFree I h₀ hI hs hb.after hK (fun i x o h => .of_pays ((pays ⟨i, ⟨x⟩, o, h⟩).mono (le ..))) room

end

theorem loop {b : ∀ i, σ i → Alg (S i) (σ i ⊕ β i)} (hs : Lng Γ V N M s)
    (hb : Big (Γ.hid σ fun i => Reach (ans i) (b i) (s i)) (fun p => enc p.2.1.val :: V p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => b p.1 p.2.1.val) :
    Big Γ V M ans fun i => .after (N i) (.loop (b i) (s i)) := by
  let I i x (o : List Unit) := Reach (ans i) (b i) (s i) x ∧ o = []
  have emitted := emit (b := fun i x => silently (b i x)) I (fun _ => ⟨.refl, rfl⟩) ?next hs
    (hb.silent.le (rehid _ (fun _ x => x) fun _ _ ⟨_, h, _⟩ => h)) (no_output fun _ _ ⟨_, h⟩ => h.2)
  · exact emitted.simulate (fun _ => Prod.fst) (fun _ => Prod.snd) .snd fun _ _ => by same_round
  · rintro i x _ _ ⟨r, rfl⟩ ⟨y | y, o, ⟨⟩⟩
    exact ⟨r.tail o, rfl⟩

/-! ## Loops over a long list. A round may read its member once without paying. -/

private theorem memberRound {f : ∀ i, α i → Alg (S i) ((σ i × List (γ i)) ⊕ ρ i)} {o : ∀ i, Option (α i)}
    (ho : Fit Γ M fun i => leafCount (o i)) (hs : Fit Γ M fun i => leafCount (s i))
    (hf : Big (Γ.hid α fun i a => o i = some a) (fun p => enc p.2.1.val :: enc (s p.1) :: V p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => .after (leafCount p.2.1.val) (f p.1 p.2.1.val)) :
    Big Γ (fun i => enc (o i) :: enc (s i) :: V i) M ans
      fun i => .after (leafCount (o i) + leafCount (s i)) (memberStep (f i) (o i) (s i)) := by
  have member : Lng Γ (fun i => enc (o i) :: enc (s i) :: V i) (fun i => leafCount (o i) + leafCount (s i)) M o :=
    .var (.of_nat_le fun _ => by omega) ho
  have state : Lng Γ (fun i => enc (o i) :: enc (s i) :: V i) (fun i => leafCount (o i) + leafCount (s i)) M s :=
    .tail (.var (.of_nat_le fun _ => by omega) hs)
  have round :=
    (hf.mapOut (f := fun (p : (Γ.hid α _).ι) r => (r.map id .inr : _ ⊕ σ p.1 ⊕ _)) (·.sumMap id .inr)).inside
  have size (p : (Γ.hid α fun i a => o i = some a).ι) :
      leafCount p.2.1.val ≤ leafCount (o p.1) + leafCount (s p.1) + 1 := by
    rw [p.2.2]
    exact (Nat.le_add_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  exact twice (optionSplitLong member
    (F := fun i o' => .after (leafCount (o i) + leafCount (s i)) (memberStep (f i) o' (s i)))
    (stop (ans := ans) (α := fun i => σ i × List (γ i)) (ρ := ρ) state).weakenSub
      ((round.after_mono (.of_nat_le size)).vars [0, 2] 3))

theorem gatherUntil {f : ∀ i, α i → σ i → Alg (S i) ((σ i × List (γ i)) ⊕ ρ i)}
    (I : ∀ i, List (α i) → σ i × List (γ i) → Prop) (h₀ : ∀ i, I i [] (s i, []))
    (hI : ∀ i u x v p y, l i = u ++ x :: v → I i u p → (f i x p.1).Out (ans i) (.inl y) →
      I i (u ++ [x]) (y.1, p.2 ++ y.2))
    (hl : Lng Γ V N M l) (hs : Lng Γ V N M s)
    (hf : Big (Γ.hid (fun i => α i × σ i) fun i p => ∃ u v o, l i = u ++ p.1 :: v ∧ I i u (p.2, o))
      (fun p => enc p.2.1.val.1 :: enc p.2.1.val.2 :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => .after (leafCount p.2.1.val.1) (f p.1 p.2.1.val.1 p.2.1.val.2))
    (room : FitAll Γ M (fun i => List (γ i)) fun i o => ∃ u x, u <+: l i ∧ I i u (x, o)) :
    Big Γ V M ans fun i => .after (N i) (forEachUntil (l i) (s i, []) fun x p => appUntil (f i x p.1) p.2) := by
  obtain ⟨_, hK, pays⟩ := hf.pays
  obtain ⟨K, hK, le⟩ := hK.of_hid
  obtain ⟨A, hA, fits⟩ := states_fit hs (hf.fitAll.of_ext .hid)
  let J i (p : Sweep (α i) (σ i) (γ i)) :=
    (∃ u, l i = u ++ p.rest ∧ I i u (p.state, p.out)) ∧ (leafCount p.state : ℕ∞) ≤ A i * (M i + 1)
  have mem {i p x} (h : J i p) (e : p.rest.head? = some x) : ∃ u v o, l i = u ++ x :: v ∧ I i u (p.state, o) := by
    obtain ⟨⟨u, split, h⟩, -⟩ := h
    obtain ⟨v, e⟩ := List.head?_eq_some_iff.1 e
    exact ⟨u, v, _, e ▸ split, h⟩
  have member : Fit (Γ.hid _ J) (fun p => M p.1) fun p => leafCount p.2.1.val.rest.head? := by
    refine (hl.sizeM.weaken.add (.const 2)).of_le fun p => ?_
    obtain ⟨⟨u, e, -⟩, -⟩ := p.2.2
    have head := leafCount_head?_add_tail_le p.2.1.val.rest
    have rest := leafCount_le_of_sublist (e ▸ List.sublist_append_right u p.2.1.val.rest)
    omega
  have body := hf.le (Δ := (Γ.hid _ J).hid (fun p => α p.1) fun p a => p.2.1.val.rest.head? = some a)
    (Ctx.Le.refl.ext.ext.hide (fun p => (p.2.1.val, p.1.2.1.val.state)) fun p => mem p.1.2.2 p.2.2)
  have round := memberRound (Γ := Γ.hid _ J) (V := fun p => V p.1) (ans := fun p => ans p.1)
    (f := fun p a => f p.1 a p.2.1.val.state) member ⟨_, hA.weaken, fun p => p.2.2.2⟩ body
  have swept := sweep (step := fun i o x => memberStep (f i · x) o x) J hl hs
    (fun i => ⟨⟨[], rfl, h₀ i⟩, fits i _ (.inl rfl)⟩) ?next round (hK.add (.const 1)) ?settles (room.mono ?outputs)
  · refine swept.simulate (fun _ p => (p.rest, p.state, p.out)) (fun _ r => r.2.map (·, r.1) (·, r.1)) .spread ?_
    rintro i ⟨_ | _, _, _⟩
    exacts [Same.pure_bind.symm, by same_round]
  case next =>
    rintro i ⟨_ | ⟨x, v⟩, y, o⟩ _ h out
    · cases out
    obtain ⟨r | _, out, ⟨⟩⟩ := out
    have stored := fits i r.1 (.inr ⟨r.2, ⟨(x, y)⟩, mem h rfl, out_after.2 out⟩)
    obtain ⟨⟨u, e, h⟩, -⟩ := h
    exact ⟨⟨u ++ [x], by simp [e], hI i u x v _ r e h out⟩, stored⟩
  case settles =>
    rintro i ⟨_ | ⟨x, v⟩, y, o⟩ h
    · exact .pure (by simp [leafCount]; omega)
    refine (((pays ⟨i, ⟨(x, y)⟩, mem h rfl⟩).mono (le ..)).of_after.mono ?_ (Nat.le_succ _)).bind ?_
    · exact Nat.mul_le_mul (Nat.le_succ _) (by simp [leafCount])
    · rintro (r | r) _ <;> exact .pure (by simp [leafCount])
  case outputs =>
    rintro i _ ⟨p, ⟨⟨u, e, h⟩, -⟩, rfl⟩
    exact ⟨u, _, ⟨_, e.symm⟩, h⟩

section
variable (I : ∀ i, List (α i) → σ i → Prop) (h₀ : ∀ i, I i [] (s i))
include h₀

theorem forEachUntil {f : ∀ i, α i → σ i → Alg (S i) (σ i ⊕ ρ i)}
    (hI : ∀ i u x v y y', l i = u ++ x :: v → I i u y → (f i x y).Out (ans i) (.inl y') → I i (u ++ [x]) y')
    (hl : Lng Γ V N M l) (hs : Lng Γ V N M s)
    (hf : Big (Γ.hid (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2)
      (fun p => enc p.2.1.val.1 :: enc p.2.1.val.2 :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1.val.1 p.2.1.val.2) :
    Big Γ V M ans fun i => .after (N i) (Alg.forEachUntil (l i) (s i) (f i)) := by
  let J i u (p : σ i × List Unit) := I i u p.1 ∧ p.2 = []
  have round := hf.silent.le
    (rehid (fun i p => ∃ u v o, l i = u ++ p.1 :: v ∧ J i u (p.2, o)) (fun _ p => p) fun _ _ ⟨u, v, _, e, h⟩ =>
      ⟨u, v, e, h.1⟩)
  have gathered := gatherUntil (f := fun i x y => silently (f i x y)) J (fun i => ⟨h₀ i, rfl⟩) ?next hl hs
    round.after (no_output fun _ _ ⟨_, _, h⟩ => h.2.2)
  · refine gathered.simulate (fun _ p => (p.1, p.2.1)) (fun _ => Sum.map Prod.fst Prod.fst) (·.sumMap .fst .fst) ?_
    rintro i ⟨_ | _, _⟩
    exacts [Same.pure_bind.symm, by same_round]
  · rintro i u x v p y e ⟨h, empty⟩ ⟨_ | _, out, ⟨⟩⟩
    exact ⟨hI i u x v _ _ e h out, by simp [empty]⟩

theorem forEach {f : ∀ i, α i → σ i → Alg (S i) (σ i)}
    (hI : ∀ i u x v y, l i = u ++ x :: v → I i u y → (f i x y).Sure (ans i) (I i (u ++ [x]))) (hl : Lng Γ V N M l)
    (hs : Lng Γ V N M s)
    (hf : Big (Γ.hid (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2)
      (fun p => enc p.2.1.val.1 :: enc p.2.1.val.2 :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1.val.1 p.2.1.val.2) :
    Big Γ V M ans fun i => .after (N i) (Alg.forEach (l i) (s i) (f i)) := by
  have never := forEachUntil (f := fun i x y => onward (f i x y)) I h₀ ?next hl hs (hf.mapOut .inl)
  · refine never.simulate (fun _ x => x) (fun _ => Sum.elim id id) (·.sumElim id id) ?_
    rintro i ⟨_ | _, _⟩ _ _ _ _ _ _ _ <;> rfl
  · rintro i u x v p y e h ⟨_, out, ⟨⟩⟩
    exact hI i u x v p e h _ out

theorem forEachSmall {f : ∀ i, α i → σ i → Alg (S i) (σ i)}
    (hI : ∀ i u x v y, l i = u ++ x :: v → I i u y → (f i x y).Sure (ans i) (I i (u ++ [x]))) (hl : Lng Γ V N M l)
    (hs : Poly Γ s) (small : Small Γ (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2)
    (hf : Big (Γ.ext (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2) (fun p => V p.1)
      (fun p => M p.1) (fun p => ans p.1) fun p => f p.1 p.2.1.1 p.2.1.2) :
    Big Γ V M ans fun i => .after (N i) (Alg.forEach (l i) (s i) (f i)) :=
  forEach I h₀ hI hl (.small hs) (unhide₂ (f := f) small hf)

end

/-! ## Loops with a binary counter -/

private theorem countRound {f : ∀ i, ℕ → Alg (S i) ((σ i × List (γ i)) ⊕ ρ i)} {j : Γ.ι → ℕ} (hn : Poly Γ n)
    (short : PBd Γ fun i => leafCount (j i)) (hs : Fit Γ M fun i => leafCount (s i))
    (hf : Big ((Γ.ext _ fun i c => c = j i).sub fun p => p.2.1 < n p.1) (fun p => enc (s p.1.1) :: V p.1.1)
      (fun p => M p.1.1) (fun p => ans p.1.1) fun p => f p.1.1 p.1.2.1) :
    Big Γ (fun i => enc (j i, s i) :: V i) M ans fun i =>
      .after (leafCount (j i, s i)) (countStep (n i) (f i) (j i) (s i)) := by
  have both : Lng Γ (fun i => enc (j i, s i) :: V i) (fun i => leafCount (j i, s i)) M fun i => (j i, s i) :=
    .var .refl ((Fit.of_bd short).add hs)
  have state : Lng Γ (fun i => enc (s i) :: V i) (fun i => leafCount (j i, s i)) M s :=
    .var (.of_nat_le fun _ => (Nat.le_add_left ..).trans (Nat.le_succ _)) hs
  let Δ := Γ.ext _ fun i c => c = j i
  let count (p : Δ.ι) : ℕ := p.2.1
  have next : Poly (Δ.sub fun p => count p < n p.1) fun p => count p.1 + 1 := Poly.var.weakenSub.nat_succ
  have round := hf.mapOut
    (f := fun (p : (Δ.sub _).ι) r => (r.map (fun y => ((count p.1 + 1, y.1), y.2)) .inr : _ ⊕ σ p.1.1 ⊕ _))
    (·.sumMap (fun y => ((Lng.small next.weaken⁺).mk y.fst).mk y.snd) .inr)
  have last := stop (ans := ans) (α := fun i => (ℕ × σ i) × List (γ i)) (ρ := ρ) state
  have cases := (ite (Γ := Δ) (V := fun p => enc (s p.1) :: V p.1) (M := fun p => M p.1) (ans := fun p => ans p.1)
    (Poly.var.nat_lt hn.weaken) round.after last.weaken⁺).congr
    (t' := fun p : Δ.ι => .after (leafCount (j p.1, s p.1)) (countStep (n p.1) (f p.1) p.2.1 (s p.1))) fun p => by
      unfold countStep
      split <;> rfl
  have loaded := loadVar (V := fun i => enc (s i) :: V i) (M := M) (ans := ans)
    (f := fun i c => .after (leafCount (j i, s i)) (countStep (n i) (f i) c (s i))) short cases
  exact (prodSplitLong both (loaded.vars [0, 1] 3)).twice

theorem gatherNUntil {f : ∀ i, ℕ → σ i → Alg (S i) ((σ i × List (γ i)) ⊕ ρ i)} (I : ∀ i, ℕ → σ i × List (γ i) → Prop)
    (h₀ : ∀ i, I i 0 (s i, []))
    (hI : ∀ i, ∀ j < n i, ∀ p y, I i j p → (f i j p.1).Out (ans i) (.inl y) → I i (j + 1) (y.1, p.2 ++ y.2))
    (hn : Poly Γ n) (hs : Lng Γ V N M s)
    (hf : Big ((Γ.ext (fun _ => ℕ) fun i j => j < n i).hid (fun p => σ p.1) fun p x => ∃ o, I p.1 p.2.1 (x, o))
      (fun p => enc p.2.1.val :: V p.1.1) (fun p => M p.1.1) (fun p => ans p.1.1) fun p => f p.1.1 p.1.2.1 p.2.1.val)
    (room : FitAll Γ M (fun i => List (γ i)) fun i o => ∃ j ≤ n i, ∃ x, I i j (x, o)) :
    Big Γ V M ans fun i => .after (N i) (gatherNUntil (n i) (s i) (f i)) := by
  have counter : Small Γ (fun _ => ℕ) fun i c => c < n i := (Small.nat_le hn).mono fun _ _ => le_of_lt
  obtain ⟨_, hK, pays⟩ := hf.pays
  obtain ⟨_, hK, le₁⟩ := hK.of_hid
  obtain ⟨K, hK, le₂⟩ := hK.of_ext counter
  obtain ⟨A, hA, fits⟩ := states_fit hs ((hf.fitAll.of_ext .hid).of_ext counter)
  obtain ⟨B, hB, short⟩ := Small.nat_le hn
  let J i (x : ℕ × σ i) (o : List (γ i)) := (x.1 ≤ n i ∧ I i x.1 (x.2, o)) ∧ (leafCount x.2 : ℕ∞) ≤ A i * (M i + 1)
  let Θ := Γ.hid (fun i => ℕ × σ i) fun i x => ∃ o, J i x o
  have body := hf.le (Δ := (Θ.ext _ fun p c => c = p.2.1.val.1).sub fun p => p.2.1 < n p.1.1)
    ((Ctx.Le.refl.ext.ext.sub.cut Poly.var.weakenSub fun p => p.2).hide (fun p => p.1.1.2.1.val.2)
      fun p => p.1.1.2.2.imp fun _ h => (congrArg (I _ · _) p.1.2.2).mpr h.1.2)
  have round :=
    countRound (Γ := Θ) (V := fun p => V p.1) (ans := fun p => ans p.1) (f := fun p j => f p.1 j p.2.1.val.2)
    hn.weaken (hB.weaken.of_le fun p => short _ _ (p.2.2.elim fun _ h => h.1.1))
    ⟨_, hA.weaken, fun p => p.2.2.elim fun _ h => h.2⟩ body
  have emitted := emitFree (b := fun i x => countStep (n i) (f i · x.2) x.1 x.2) J
    (fun i => ⟨⟨Nat.zero_le _, h₀ i⟩, fits i _ (.inl rfl)⟩) ?next ((Lng.const 0).mk hs) round
    ((hK.add hB).add (.const 1)) ?settles (room.mono fun _ _ ⟨_, h, _⟩ => ⟨_, h.1, _, h.2⟩)
  · refine emitted.simulate (fun _ p => (p.1.1, p.1.2, p.2)) (fun _ r => r.2.map (·, r.1) (·, r.1))
      .spread fun i p => ?_
    dsimp only [countStep]
    split_ifs
    exacts [by same_round, fun _ _ _ _ _ _ _ => rfl]
  case next =>
    rintro i ⟨j, y⟩ o r ⟨⟨-, h⟩, -⟩ out
    unfold countStep at out
    split_ifs at out with lt
    · obtain ⟨r | _, out, ⟨⟩⟩ := out
      exact ⟨⟨lt, hI i j lt _ r h out⟩, fits i r.1 (.inr ⟨r.2, j, lt, ⟨y⟩, ⟨o, h⟩, out⟩)⟩
    · cases out
  case settles =>
    rintro i ⟨j, y⟩ o ⟨⟨-, h⟩, -⟩
    unfold countStep
    split_ifs with lt
    · have credit := ((pays ⟨⟨i, j, lt⟩, ⟨y⟩, o, h⟩).mono ((le₁ ..).trans (le₂ ..))).credit.raise (B i)
      have next := short i (j + 1) lt
      refine (credit.mono (by omega) (by omega)).bind ?_
      rintro (⟨x, o⟩ | r) _ <;> refine .pure ?_ <;> simp [leafCount] at next ⊢ <;> omega
    · exact .pure (by simp [leafCount]; omega)

theorem timesUntil {f : ∀ i, ℕ → σ i → Alg (S i) (σ i ⊕ ρ i)} (I : ∀ i, ℕ → σ i → Prop) (h₀ : ∀ i, I i 0 (s i))
    (hI : ∀ i, ∀ j < n i, ∀ x y, I i j x → (f i j x).Out (ans i) (.inl y) → I i (j + 1) y) (hn : Poly Γ n)
    (hs : Lng Γ V N M s)
    (hf : Big ((Γ.ext (fun _ => ℕ) fun i j => j < n i).hid (fun p => σ p.1) fun p => I p.1 p.2.1)
      (fun p => enc p.2.1.val :: V p.1.1) (fun p => M p.1.1) (fun p => ans p.1.1) fun p => f p.1.1 p.1.2.1 p.2.1.val) :
    Big Γ V M ans fun i => .after (N i) (timesUntil (n i) (s i) (f i)) := by
  let J i j (p : σ i × List Unit) := I i j p.1 ∧ p.2 = []
  have gathered := gatherNUntil (f := fun i j y => silently (f i j y)) J (fun i => ⟨h₀ i, rfl⟩) ?next hn hs
    (hf.silent.le (rehid _ (fun _ x => x) fun _ _ ⟨_, h⟩ => h.1)) (no_output fun _ _ ⟨_, _, _, h⟩ => h.2)
  · refine gathered.simulate (fun _ p => (p.1, p.2.1)) (fun _ => Sum.map Prod.fst Prod.fst) (·.sumMap .fst .fst)
      fun i p => ?_
    split_ifs
    exacts [by same_round, Same.pure_bind.symm]
  · rintro i j lt p y ⟨h, empty⟩ ⟨_ | _, out, ⟨⟩⟩
    exact ⟨hI i j lt _ _ h out, by simp [empty]⟩

theorem collect {f : ∀ i, ℕ → Alg (S i) (β i)} (hn : Poly Γ n)
    (hf : Big (Γ.ext (fun _ => ℕ) fun i j => j < n i) (fun p => V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1)
    (room : FitAll Γ M (fun i => List (β i)) fun i o => o.length ≤ n i ∧ ∀ y ∈ o, ∃ j < n i, (f i j).Out (ans i) y) :
    Big Γ V M ans fun i => collect (n i) (f i) := by
  let I i j (p : Unit × List (β i)) := p.2.length = j ∧ ∀ y ∈ p.2, ∃ j < n i, (f i j).Out (ans i) y
  have gathered := gatherNUntil (N := fun _ => 0) (V := V) (ans := ans) (f := fun i j _ => single (f i j)) I
    (fun _ => ⟨rfl, nofun⟩) ?next hn (.const ()) (weakenHid (Γ := Γ.ext _ _) (α := fun _ => Unit) hf.listed)
    (room.mono fun _ _ ⟨_, le, _, e, h⟩ => ⟨e.trans_le le, h⟩)
  · refine (gathered.simulate (fun _ p => (p.1, p.2.2.reverse)) (fun _ => Sum.elim Prod.snd Prod.snd)
      (·.sumElim .snd .snd) fun i p _ _ _ _ _ _ _ => ?_).of_after (.const 0)
    split_ifs <;> simp [appUntil, single]
  · rintro i j lt ⟨_, o⟩ _ ⟨e, h⟩ ⟨y, out, ⟨⟩⟩
    exact ⟨by simp [← e], List.forall_mem_append.2 ⟨h, List.forall_mem_singleton.2 ⟨j, lt, out⟩⟩⟩

end Big

end QL
