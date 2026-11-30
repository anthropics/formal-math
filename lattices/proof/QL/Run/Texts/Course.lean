/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Texts.BriskCosts
public import QL.Text.Alg.Value.NoCalls
public import QL.Text.Alg.Loops.Attempts

/-! # Deterministic texts: the value and the time in one judgment -/

public section

namespace QL

open Alg

/-- One program carries out `t i` in polynomial time; `t i` returns `b i`, and its calls are made on queries in `ok i`
that have an answer and whose weights add up to at most `c i`. -/
@[expose] def Course (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
    (ans : ∀ i, AllowedAnswers (S i)) (ok : ∀ i, (S i).Query → Prop) (w : ∀ i, (S i).Query → ℕ)
    (t : ∀ i, Alg (S i) (β i)) (b : ∀ i, β i) (c : Γ.ι → ℕ) : Prop :=
  BriskCosts Γ ans (fun i q => ok i q ∧ ∃ y, ans i q y) w c (fun i y => y = b i) t

namespace Course

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α β γ : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {ans : ∀ i, AllowedAnswers (S i)} {ok : ∀ i, (S i).Query → Prop}
  {w : ∀ i, (S i).Query → ℕ} {t t' : ∀ i, Alg (S i) (β i)} {a : ∀ i, α i} {b b' : ∀ i, β i} {g : ∀ i, γ i}
  {c c' : Γ.ι → ℕ} {p : Γ.ι → Prop} {l : ∀ i, List (α i)}

/-- The text ends, as it is fast and its calls are answered. -/
theorem runs (h : Course Γ ans ok w t b c) (i) :
    Yields (ans i) (fun q => ok i q ∧ ∃ y, ans i q y) (w i) (t i) (b i) (c i) :=
  have ⟨_, out⟩ := exists_out_on one_ne_zero (fun q asked => ((h.costs i).asks q asked).2) (h.brisk.events_ne_top i)
  ⟨h.costs i, (h.costs i).sure _ out ▸ out⟩

theorem yields (h : Course Γ ans ok w t b c) (i) : Yields (ans i) (ok i) (w i) (t i) (b i) (c i) :=
  ⟨(h.costs i).weaken fun _ => And.left, (h.runs i).out⟩

theorem briskCosts {P : ∀ i, β i → Prop} (h : Course Γ ans ok w t b c) (hP : ∀ i, P i (b i)) :
    BriskCosts Γ ans ok w c P t := (BriskCosts.weaken_ok h fun _ _ => And.left).imp fun i _ e => e ▸ hP i

theorem congr (h : Course Γ ans ok w t b c) (e : ∀ i, b i = b' i) : Course Γ ans ok w t b' c := funext e ▸ h

theorem congr_text (h : Course Γ ans ok w t b c) (e : ∀ i, t i = t' i) : Course Γ ans ok w t' b c := funext e ▸ h

theorem mono (h : Course Γ ans ok w t b c) (le : ∀ i, c i ≤ c' i) : Course Γ ans ok w t b c' :=
  BriskCosts.mono h le

local_rules [le, cond, dite, sum_elim, share] Course

/-- A better bound for the size of the output. -/
theorem resize {Q : ∀ i, β i → Prop} (h : Course Γ ans ok w t b c) (hs : Small Γ β Q) (e : ∀ i, Q i (b i)) :
    Course Γ ans ok w t b c :=
  BriskCosts.resize h (hs.mono fun i _ same => same ▸ e i)

theorem pure (h : Poly Γ b) : Course Γ ans ok w (fun i => .pure (b i)) b c := BriskCosts.pure h fun _ => rfl

theorem step {line} (h : Poly Γ b) : Course Γ ans ok w (fun i => .step line (b i)) b c :=
  BriskCosts.step h fun _ => rfl

theorem ask {q : ∀ i, (S i).Query} {x : ∀ i, (S i).Answer (q i)} (hq : PolyT Γ fun i => InterfaceCode.q (q i))
    (h : ∀ i, ok i (q i)) (one : ∀ i y, ans i (q i) y ↔ y = x i) (small : PBd Γ fun i => QL.leafCount (x i)) :
    Course Γ ans ok w (fun i => .ask (q i)) x fun i => w i (q i) :=
  (BriskCosts.ask hq (fun i => ⟨h i, _, (one i _).2 rfl⟩) (.of_le small fun i y hy => (one i y).1 hy ▸ le_rfl)).imp
    fun i y => (one i y).1

/-- The output `b` of the first text is known to the second. -/
theorem bind {k : ∀ i, β i → Alg (S i) (γ i)} (h : Course Γ ans ok w t b c)
    (hk : Poly (Γ.ext β fun i x => x = b i) (fun p => b p.1) → Course (Γ.ext β fun i x => x = b i) (fun p => ans p.1)
      (fun p => ok p.1) (fun p => w p.1) (fun p => k p.1 (b p.1)) (fun p => g p.1) fun p => c' p.1) :
    Course Γ ans ok w (fun i => (t i).bind (k i)) g fun i => c i + c' i := BriskCosts.bind_eq h hk

/-- The first text makes no call that weighs. -/
theorem first {k : ∀ i, β i → Alg (S i) (γ i)} (h : Course Γ ans ok w t b fun _ => 0)
    (hk : Poly (Γ.ext β fun i x => x = b i) (fun p => b p.1) → Course (Γ.ext β fun i x => x = b i) (fun p => ans p.1)
      (fun p => ok p.1) (fun p => w p.1) (fun p => k p.1 (b p.1)) (fun p => g p.1) fun p => c p.1) :
    Course Γ ans ok w (fun i => (t i).bind (k i)) g c := (h.bind hk).mono fun _ => (Nat.zero_add _).le

/-- The second text makes no call that weighs. -/
theorem last {k : ∀ i, β i → Alg (S i) (γ i)} (h : Course Γ ans ok w t b c)
    (hk : Poly (Γ.ext β fun i x => x = b i) (fun p => b p.1) → Course (Γ.ext β fun i x => x = b i) (fun p => ans p.1)
      (fun p => ok p.1) (fun p => w p.1) (fun p => k p.1 (b p.1)) (fun p => g p.1) fun _ => 0) :
    Course Γ ans ok w (fun i => (t i).bind (k i)) g c := h.bind (c' := fun _ => 0) hk

theorem map (f : ∀ i, β i → γ i) (h : Course Γ ans ok w t b c)
    (hf : Poly (Γ.ext β fun i x => x = b i) (fun p => b p.1) →
      Poly (Γ.ext β fun i x => x = b i) fun p => f p.1 (b p.1)) :
    Course Γ ans ok w (fun i => f i <$> t i) (fun i => f i (b i)) c := h.last fun known => pure (hf known)

/-- A marked line, then the rest. -/
theorem step_let {line} {k : ∀ i, β i → Alg (S i) (γ i)} (h : Poly Γ b)
    (hk : Course (Γ.ext β fun i x => x = b i) (fun p => ans p.1) (fun p => ok p.1) (fun p => w p.1)
      (fun p => k p.1 p.2.1) (fun p => g p.1) fun p => c p.1) :
    Course Γ ans ok w (fun i => (Alg.step line (b i)).bind (k i)) g c := BriskCosts.step_let h hk

local_rules [step_share, step_bind] Course

theorem ite [∀ i, Decidable (p i)] {test : ∀ i, Decidable (p i)} (h : Poly Γ p)
    (ht : Course (Γ.sub p) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => t q.1) (fun q => b q.1)
      fun q => c q.1)
    (ht' : Course (Γ.sub fun i => ¬p i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => t' q.1)
      (fun q => b' q.1) fun q => c q.1) :
    Course Γ ans ok w (fun i => if p i then t i else t' i) (fun i => @_root_.ite _ _ (test i) (b i) (b' i)) c :=
  dite h (ht.congr fun q => (ite_eq_left q.2).symm) (ht'.congr fun q => (ite_eq_right q.2).symm)

theorem option_elim {o : ∀ i, Option (α i)} {f : ∀ i, α i → Alg (S i) (β i)} {v : ∀ i, α i → β i} (h : Poly Γ o)
    (hn : Course (Γ.sub fun i => o i = none) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => t q.1)
      (fun q => b q.1) fun q => c q.1)
    (hf : Course (Γ.ext α fun i x => o i = some x) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => f q.1 q.2.1) (fun q => v q.1 q.2.1) fun q => c q.1) :
    Course Γ ans ok w (fun i => (o i).elim (t i) (f i)) (fun i => (o i).elim (b i) (v i)) c :=
  BriskCosts.option_elim h (hn.imp fun p _ e => by simp [e, p.2]) (hf.imp fun p _ e => by simp [e, p.2.2])

theorem mapA {f : ∀ i, α i → Alg (S i) (β i)} {v : ∀ i, α i → β i} {d : ∀ i, α i → ℕ} (hl : Poly Γ l)
    (hf : Course (Γ.ext α fun i x => x ∈ l i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => f q.1 q.2.1) (fun q => v q.1 q.2.1) fun q => d q.1 q.2.1) :
    Course Γ ans ok w (fun i => mapA (l i) (f i)) (fun i => (l i).map (v i)) fun i => ((l i).map (d i)).sum :=
  .imp (.mapA_sum (P := fun i x y => y = v i x) hl hf) fun _ _ => List.Forall₂.eq_map

/-- Rounds without calls that weigh. -/
theorem mapA₀ {f : ∀ i, α i → Alg (S i) (β i)} {v : ∀ i, α i → β i} (hl : Poly Γ l)
    (hf : Course (Γ.ext α fun i x => x ∈ l i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => f q.1 q.2.1) (fun q => v q.1 q.2.1) fun _ => 0) :
    Course Γ ans ok w (fun i => Alg.mapA (l i) (f i)) (fun i => (l i).map (v i)) c :=
  (mapA (d := fun _ _ => 0) hl hf).mono fun _ => by simp

/-- The first member for which a round returns something ends the loop. -/
theorem findSome {f : ∀ i, α i → Unit → Alg (S i) (Unit ⊕ β i)} {v : ∀ i, α i → Option (β i)} (hl : Poly Γ l)
    (hf : Course (Γ.ext α fun i x => x ∈ l i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => f q.1 q.2.1 ()) (fun q => (v q.1 q.2.1).elim (.inl ()) .inr) fun _ => 0) :
    Course Γ ans ok w (fun i => forEachUntil (l i) () (f i))
      (fun i => ((l i).findSome? (v i)).elim (.inl ()) .inr) c := by
  refine ⟨.forEachUntil (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    .unit hl .unit ?_, fun i => (Yields.forEachUntil (d := fun _ => 0)
      fun x hx => hf.runs ⟨i, x, hx⟩).toCosts.le (by simp)⟩
  exact .feed (f := fun i x => f i x ()) hf.brisk Ctx.Le.refl.ext Poly.var.fst fun ⟨_, _, _, _, e, _⟩ => by simp [e]

theorem firstSome {f : ∀ i, α i → Alg (S i) (Option (β i))} {v : ∀ i, α i → Option (β i)} (hl : Poly Γ l)
    (hf : Course (Γ.ext α fun i x => x ∈ l i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => f q.1 q.2.1) (fun q => v q.1 q.2.1) fun _ => 0) :
    Course Γ ans ok w (fun i => firstSome (l i) (f i)) (fun i => (l i).findSome? (v i)) c :=
  ((findSome (v := v) hl (hf.first fun h => pure (h.option_elim (.inl .unit) (.inr .var)))).first
    (g := fun i => (((l i).findSome? (v i)).elim (.inl ()) .inr : Unit ⊕ _).getRight?)
    fun h => pure h.sum_getRight?).congr fun i => by cases (l i).findSome? (v i) <;> rfl

/-- A loop over a list with the state `u.foldl (v i) (s i)` after the members `u`; the length has a bound of its own. -/
theorem forEach' {s : ∀ i, β i} {f : ∀ i, α i → β i → Alg (S i) (β i)} {v : ∀ i, β i → α i → β i}
    {d : ∀ i, β i → α i → ℕ} (hl : Poly Γ l) (length : PBd Γ fun i => (l i).length) (hs : Poly Γ s)
    (small : Small Γ β fun i y => ∃ u, u <+: l i ∧ y = u.foldl (v i) (s i))
    (hf : Course (Γ.ext (fun i => α i × β i) fun i q => ∃ u r, l i = u ++ q.1 :: r ∧ q.2 = u.foldl (v i) (s i))
      (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => f q.1 q.2.1.1 q.2.1.2)
      (fun q => v q.1 q.2.1.2 q.2.1.1) fun q => d q.1 q.2.1.2 q.2.1.1) :
    Course Γ ans ok w (fun i => forEach (l i) (s i) (f i)) (fun i => (l i).foldl (v i) (s i))
      fun i => foldCost (v i) (d i) (s i) (l i) := by
  refine ⟨.forEach (fun i u y => y = u.foldl (v i) (s i)) (fun _ => rfl) (fun i u x r y e hy z out => ?_)
    (small.mono fun _ _ ⟨u, r, e, hy⟩ => ⟨u, ⟨r, e.symm⟩, hy⟩) hl hs hf.brisk length,
    fun i => (Yields.forEach fun u x r e => hf.runs ⟨i, (x, _), u, r, e, rfl⟩).toCosts⟩
  subst hy
  exact ((hf.yields ⟨i, (x, _), u, r, e, rfl⟩).sure z out).trans (List.foldl_concat ..).symm

/-- The same for rounds without calls that weigh. -/
theorem forEach {s : ∀ i, β i} {f : ∀ i, α i → β i → Alg (S i) (β i)} {v : ∀ i, β i → α i → β i} (hl : Poly Γ l)
    (hs : Poly Γ s) (small : Small Γ β fun i y => ∃ u, u <+: l i ∧ y = u.foldl (v i) (s i))
    (hf : Course (Γ.ext (fun i => α i × β i) fun i q => ∃ u r, l i = u ++ q.1 :: r ∧ q.2 = u.foldl (v i) (s i))
      (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => f q.1 q.2.1.1 q.2.1.2)
      (fun q => v q.1 q.2.1.2 q.2.1.1) fun _ => 0) :
    Course Γ ans ok w (fun i => Alg.forEach (l i) (s i) (f i)) (fun i => (l i).foldl (v i) (s i)) c :=
  (forEach' (d := fun _ _ _ => 0) hl (.length hl) hs small hf).mono fun _ => by simp

theorem unionOver [∀ i, DecidableEq (β i)] [∀ i, Enc.Injective (β i)] {f : ∀ i, α i → Alg (S i) (Finset (β i))}
    {v : ∀ i, α i → Finset (β i)} {d : ∀ i, α i → ℕ} {U : ∀ i, Finset (β i)} (hl : Poly Γ l)
    (hf : Course (Γ.ext α fun i x => x ∈ l i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => f q.1 q.2.1) (fun q => v q.1 q.2.1) fun q => d q.1 q.2.1)
    (mem : ∀ i y, y ∈ U i ↔ ∃ x ∈ l i, y ∈ v i x) :
    Course Γ ans ok w (fun i => unionOver (l i) (f i)) U fun i => ((l i).map (d i)).sum :=
  BriskCosts.unionOver hl hf mem

/-- The union over the members of a set, without calls that weigh. -/
theorem biUnion [∀ i, DecidableEq (β i)] [∀ i, Enc.Injective (β i)] {s : ∀ i, Finset (α i)}
    {f : ∀ i, α i → Alg (S i) (Finset (β i))} {v : ∀ i, α i → Finset (β i)} (hs : Poly Γ s)
    (hf : Course (Γ.ext α fun i x => x ∈ s i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => f q.1 q.2.1) (fun q => v q.1 q.2.1) fun _ => 0) :
    Course Γ ans ok w (fun i => Alg.unionOver (elems (s i)) (f i)) (fun i => (s i).biUnion (v i)) c :=
  (unionOver (v := v) (d := fun _ _ => 0) hs.finset_elems (hf.le (Ctx.Le.refl.ext.cut .var fun q => mem_elems.1 q.2.2))
    (by simp)).mono (by simp)

/-- A loop with calls that weigh at most `d i` in each round: a round from `s` returns `v i s`, keeps `I` and lowers
`m`; `res i s` is what the rounds from `s` on return. -/
theorem loop_weighed {body : ∀ i, α i → Alg (S i) (α i ⊕ β i)} {v : ∀ i, α i → α i ⊕ β i} {d : Γ.ι → ℕ}
    (res : ∀ i, α i → β i) (I : ∀ i, α i → Prop) (m : ∀ i, α i → ℕ) (hs : Poly Γ a) (small : Small Γ α I)
    (hm : PBd Γ fun i => m i (a i)) (start : ∀ i, I i (a i))
    (more : ∀ i s s', I i s → v i s = .inl s' → I i s' ∧ m i s' < m i s)
    (value : ∀ i s, I i s → res i s = (v i s).elim (res i) id)
    (hb : Course (Γ.ext α I) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => body q.1 q.2.1)
      (fun q => v q.1 q.2.1) fun q => d q.1) :
    Course Γ ans ok w (fun i => .loop (body i) (a i)) (fun i => res i (a i)) fun i => (m i (a i) + 1) * d i := by
  refine BriskCosts.loop (fun i s => I i s ∧ res i s = res i (a i)) m hs (small.mono fun _ _ => And.left) hm
    (fun i => ⟨start i, rfl⟩) ((hb.le (.extMono fun _ _ => And.left)).imp ?_)
  rintro ⟨i, s, inv, same⟩ _ rfl
  rw [value i s inv] at same
  dsimp only
  cases e : v i s <;> rw [e] at same
  exacts [⟨⟨(more i s _ inv e).1, same⟩, (more i s _ inv e).2⟩, same]

/-- The same without calls that weigh. -/
theorem loop {body : ∀ i, α i → Alg (S i) (α i ⊕ β i)} {v : ∀ i, α i → α i ⊕ β i} (res : ∀ i, α i → β i)
    (I : ∀ i, α i → Prop) (m : ∀ i, α i → ℕ) (hs : Poly Γ a) (small : Small Γ α I) (hm : PBd Γ fun i => m i (a i))
    (start : ∀ i, I i (a i)) (more : ∀ i s s', I i s → v i s = .inl s' → I i s' ∧ m i s' < m i s)
    (value : ∀ i s, I i s → res i s = (v i s).elim (res i) id)
    (hb : Course (Γ.ext α I) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => body q.1 q.2.1)
      (fun q => v q.1 q.2.1) fun _ => 0) :
    Course Γ ans ok w (fun i => .loop (body i) (a i)) (fun i => res i (a i)) c :=
  (loop_weighed (d := fun _ => 0) res I m hs small hm start more value hb).mono fun _ => Nat.zero_le _

/-- `n i` rounds without calls that weigh; `s i j` is the state after `j` rounds. -/
theorem times {n : Γ.ι → ℕ} {f : ∀ i, ℕ → β i → Alg (S i) (β i)} (s : ∀ i, ℕ → β i) (hn : PolyU Γ n) (hb : Poly Γ b)
    (start : ∀ i, b i = s i 0) (small : Small Γ β fun i y => ∃ j, y = s i j)
    (hf : Course (Γ.ext (fun i => ℕ × β i) fun i q => q.1 ≤ n i ∧ q.2 = s i q.1) (fun q => ans q.1) (fun q => ok q.1)
      (fun q => w q.1) (fun q => f q.1 q.2.1.1 q.2.1.2) (fun q => s q.1 (q.2.1.1 + 1)) fun _ => 0) :
    Course Γ ans ok w (fun i => times (n i) (b i) (f i)) (fun i => s i (n i)) c := by
  refine loop (v := fun i q => if q.1 < n i then .inl (q.1 + 1, s i (q.1 + 1)) else .inr q.2) (fun i _ => s i (n i))
    (fun i q => q.1 ≤ n i ∧ q.2 = s i q.1) (fun i q => n i - q.1) ((Poly.const 0).mk hb)
    (((Small.nat_le hn.toPoly).prod small).mono fun _ _ h => ⟨h.1, _, h.2⟩) hn.bd (fun i => ⟨Nat.zero_le _, start i⟩)
    (fun i q q' _ e => ?_) (fun i q hq => ?_) (.ite (Poly.var.fst.nat_lt hn.toPoly.weaken) ?_ (pure (by poly)))
  · split_ifs at e with lt
    cases e
    exact ⟨⟨lt, rfl⟩, by omega⟩
  · split_ifs with lt
    exacts [rfl, (hq.2.trans (congrArg _ (by omega))).symm]
  · exact (hf.le Ctx.Le.refl.sub).first fun next => pure (.inl (.mk (by poly) next))

/-- A marked test, then one of two texts. -/
theorem test {line} [∀ i, Decidable (p i)] {same : ∀ i, Decidable (p i)} (h : Poly Γ p)
    (ht : Course (Γ.sub p) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => t q.1) (fun q => b q.1)
      fun q => c q.1)
    (ht' : Course (Γ.sub fun i => ¬p i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => t' q.1)
      (fun q => b' q.1) fun q => c q.1) :
    Course Γ ans ok w (fun i => (Alg.step line (decide (p i))).bind fun x => if x then t i else t' i)
      (fun i => @_root_.ite _ _ (same i) (b i) (b' i)) c := by
  refine .step_share h.decide fun known => .dite known.eq_true ?_ ?_
  · exact (ht.le (Ctx.Le.refl.ext.sub.toSub fun q => of_decide_eq_true q.2)).congr
      fun q => (ite_eq_left (of_decide_eq_true q.2)).symm
  · exact (ht'.le (Ctx.Le.refl.ext.sub.toSub fun q => mt decide_eq_true q.2)).congr
      fun q => (ite_eq_right (mt decide_eq_true q.2)).symm

/-- The value of a text that calls nothing. -/
theorem toPoly {t : ∀ i, Alg noInterface (β i)}
    (h : Course Γ (S := fun _ => noInterface) (fun _ => ⊤) ⊤ 0 t b c) :
    Poly Γ b :=
  h.brisk.poly_of_brisk fun i => (h.yields i).sure

end Course

namespace BriskCosts

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β γ : Γ.ι → Type} [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ok : ∀ i, (S i).Query → Prop} {w : ∀ i, (S i).Query → ℕ} {t : ∀ i, Alg (S i) (β i)}
  {b : ∀ i, β i} {c c' : Γ.ι → ℕ} {P : ∀ i, β i → Prop} {Q : ∀ i, γ i → Prop} {k : ∀ i, β i → Alg (S i) (γ i)}

/-- A text without calls has an output. -/
theorem course {w'} (h : BriskCosts Γ ans (fun _ _ => False) w c (fun i y => y = b i) t) :
    Course Γ ans ok w' t b c' :=
  ⟨h.brisk, fun i => .of_silent (h.costs i).toAbides⟩

/-- A text without oracles has a value. -/
theorem value [∀ i, Nonempty (β i)] {ok w w' O} {t : ∀ i, Alg noInterface (β i)}
    (h : BriskCosts Γ (S := fun _ => noInterface) (fun _ => ⊤) (fun _ _ => False) w c P t) :
    Course Γ (S := fun _ => noInterface) (fun _ => ⊤) ok w' t (fun i => (t i).value O) c' ∧ ∀ i, P i ((t i).value O) :=
  have out i := (value_spec (O := O) (fun q : Empty => q.elim) (h.brisk.events_ne_top i)).2
  ⟨course ⟨h.brisk, fun i => ((h.costs i).and fun _ => (·.unique (out i))).imp fun _ => And.right⟩,
    fun i => (h.costs i).sure _ (out i)⟩

/-- The first text has a value and makes no call that weighs. -/
theorem first (h : Course Γ ans ok w t b fun _ => 0)
    (hk : Poly (Γ.ext β fun i x => x = b i) (fun p => b p.1) → BriskCosts (Γ.ext β fun i x => x = b i)
      (fun p => ans p.1) (fun p => ok p.1) (fun p => w p.1) (fun p => c p.1) (fun p => Q p.1) fun p => k p.1 (b p.1)) :
    BriskCosts Γ ans ok w c Q fun i => (t i).bind (k i) :=
  (bind_eq (h.briskCosts fun _ => rfl) hk).mono fun _ => (Nat.zero_add _).le

end BriskCosts

end QL
