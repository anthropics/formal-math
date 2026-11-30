/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Problems.Log
public import QL.Text.Alg.Course.Plain
public import QLStatement.Base.Tie.Run.NonAdaptive

/-! # Texts whose queries depend on the coins only -/

public section

namespace QL.Common

open Alg

/-! ## Queries that depend on the coins only -/

variable {I α α' β β' σ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] {bd : I → ℕ} {W : ℕ}
  {l l' : List (Sight (oracleAndCoin W))}

/-- The coins and the queries of a part of a run. -/
@[expose] def seen (l : List (Sight (oracleAndCoin W))) : List Crypto.Word × List (BitVec W) :=
  (coinWords (l.map (·.1)), queryWords (l.map (·.1)))

theorem seen_append (l l' : List (Sight (oracleAndCoin W))) :
    seen (l ++ l') = ((seen l).1 ++ (seen l').1, (seen l).2 ++ (seen l').2) := by
  simp [seen, coinWords, queryWords]

theorem _root_.QL.Idle.seen (h : Idle l) : seen l = ([], []) := by
  refine Prod.ext (List.filterMap_eq_nil_iff.2 ?_) (List.filterMap_eq_nil_iff.2 ?_) <;>
  · rw [List.forall_mem_map]
    intro e he
    obtain ⟨_, _, act | act⟩ := h e he <;> rw [act]

private theorem seen_note {v a} (run : (.note v : Alg (Ask I O) Unit).Shown (askDisplay bd W) l (some a)) :
    seen l = ([], []) := by
  obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩⟩ := run
  rw [seen_append, idle.seen, seen, words]
  simp [coinWords, queryWords]

/-- A text without calls neither reads coins nor makes queries. -/
private theorem seen_of_silent {t : Alg (Ask I O) α} {x} (run : t.Shown (askDisplay bd W) l (some x)) :
    t.Asks ⊤ ⊥ → seen l = ([], []) := by
  have out {β : Type} {t : Alg (Ask I O) β} {l a} (run : t.Shown (askDisplay bd W) l (some a)) : t.Out ⊤ a :=
    run.out fun _ _ _ _ => trivial
  induction run using Shown.induction with
  | pure => exact fun _ => rfl
  | ask => exact fun silent => (silent _ rfl).elim
  | @note v _ noted => exact fun _ => seen_note (O := O) (v := v) (a := ()) (bd := bd) noted
  | bind first _ early late =>
    intro silent
    rw [seen_append, early fun q h => silent q (.inl h), late fun q h => silent q (.inr ⟨_, out first, h⟩)]
    rfl
  | last _ round => exact fun silent => round fun q h => silent q ⟨_, .refl, h⟩
  | more one _ round rest =>
    intro silent
    rw [seen_append, round fun q h => silent q ⟨_, .refl, h⟩,
      rest fun q ⟨s, reach, h⟩ => silent q ⟨s, reach.head (out one), h⟩]
    rfl

variable (bd W) in
/-- Executions of `t` and `t'` on one sequence `z` of coins read the same coins, make the same queries, and their
outputs are related by `R`. -/
@[expose] def Blind (t : Alg (Ask I O) α) (t' : Alg (Ask I O) α') (R : α → α' → Prop) : Prop :=
  ∀ l l' a a' z, t.Shown (askDisplay bd W) l (some a) → t'.Shown (askDisplay bd W) l' (some a') →
    (seen l).1 <+: z → (seen l').1 <+: z → seen l = seen l' ∧ R a a'

namespace Blind

variable {t : Alg (Ask I O) α} {t' : Alg (Ask I O) α'} {R R' : α → α' → Prop} {Q : β → β' → Prop}

theorem mono (h : Blind bd W t t' R) (e : ∀ a a', t.Out ⊤ a → t'.Out ⊤ a' → R a a' → R' a a') : Blind bd W t t' R' :=
  fun _ _ _ _ _ run run' pre pre' => (h _ _ _ _ _ run run' pre pre').imp_right
    (e _ _ (run.out fun _ _ _ _ => trivial) (run'.out fun _ _ _ _ => trivial))

theorem of_silent (h : t.Asks ⊤ ⊥) (h' : t'.Asks ⊤ ⊥) : Blind bd W t t' ⊤ :=
  fun _ _ _ _ _ run run' _ _ => ⟨(seen_of_silent run h).trans (seen_of_silent run' h').symm, trivial⟩

theorem of_plain {a a'} (h : t.Plain a) (h' : t'.Plain a') (r : R a a') : Blind bd W t t' R :=
  (of_silent (h.asks _ _) (h'.asks _ _)).mono fun x x' o o' _ => h.sure _ x o ▸ h'.sure _ x' o' ▸ r

theorem pure {a a'} (h : R a a') : Blind bd W (.pure a : Alg (Ask I O) α) (.pure a') R := of_plain .pure .pure h

theorem toss (k : ℕ) : Blind bd W (Common.toss k : Alg (Ask I O) _) (Common.toss k) Eq := by
  have words {l a} (run : (Common.toss k : Alg (Ask I O) _).Shown (askDisplay bd W) l (some a)) :
      (seen l).2 = [] ∧ (seen l).1.map (·.getLsbD 0) = .ofFn a := by
    obtain ⟨first, l, rfl, idle, xs, words, -, bits⟩ := run
    rw [seen_append, idle.seen, seen, words]
    simpa [coinWords, queryWords, List.filterMap_map, Function.comp_def] using bits a rfl
  intro l l' a a' z run run' pre pre'
  obtain ⟨none, bits⟩ := words run
  obtain ⟨none', bits'⟩ := words run'
  have count : (seen l).1.length = k := by simpa using congrArg List.length bits
  have length : (seen l).1.length = (seen l').1.length := count.trans (by simpa using congrArg List.length bits'.symm)
  have same : (seen l).1 = (seen l').1 := (List.prefix_of_prefix_length_le pre pre' length.le).eq_of_length length
  exact ⟨Prod.ext same (none.trans none'.symm), List.ofFn_injective (bits ▸ same ▸ bits')⟩

theorem query (x : I) : Blind bd W (Common.query x : Alg (Ask I O) _) (Common.query x) ⊤ := by
  have word {l a} (run : (Common.query x : Alg (Ask I O) _).Shown (askDisplay bd W) l (some a)) :
      seen l = ([], [word W (bitsOf x)]) := by
    obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, ⟨q, _, ⟨-, rfl⟩, -, words⟩, -⟩⟩ := run
    rw [seen_append, idle.seen, seen, words]
    simp [coinWords, queryWords]
  exact fun _ _ _ _ _ run run' _ _ => ⟨(word run).trans (word run').symm, trivial⟩

/-- Two consecutive parts. -/
private theorem append {l₁ l₁' l₂ l₂' : List (Sight (oracleAndCoin W))} {z} {p q : Prop}
    (pre : (seen (l₁ ++ l₂)).1 <+: z) (pre' : (seen (l₁' ++ l₂')).1 <+: z)
    (first : (seen l₁).1 <+: z → (seen l₁').1 <+: z → seen l₁ = seen l₁' ∧ p)
    (second : p → ∀ z, (seen l₂).1 <+: z → (seen l₂').1 <+: z → seen l₂ = seen l₂' ∧ q) :
    seen (l₁ ++ l₂) = seen (l₁' ++ l₂') ∧ q := by
  rw [seen_append] at pre pre'
  obtain ⟨same, hp⟩ := first ((List.prefix_append ..).trans pre) ((List.prefix_append ..).trans pre')
  obtain ⟨z, rfl⟩ := (List.prefix_append ..).trans pre
  rw [← same, List.prefix_append_right_inj] at pre'
  obtain ⟨same', hq⟩ := second hp z ((List.prefix_append_right_inj _).1 pre) pre'
  exact ⟨by rw [seen_append, seen_append, same, same'], hq⟩

theorem bind {k : α → Alg (Ask I O) β} {k' : α' → Alg (Ask I O) β'} (h : Blind bd W t t' R)
    (hk : ∀ a a', R a a' → Blind bd W (k a) (k' a') Q) : Blind bd W (t.bind k) (t'.bind k') Q := by
  intro _ _ _ _ z run run' pre pre'
  obtain ⟨_, a, _, first, rest, rfl⟩ := shown_bind.1 run
  obtain ⟨_, a', _, first', rest', rfl⟩ := shown_bind.1 run'
  exact append pre pre' (h _ _ _ _ z first first') fun r z => hk a a' r _ _ _ _ z rest rest'

theorem loop {b b' : σ → Alg (Ask I O) (σ ⊕ α)} {R : α → α → Prop} (J : σ → σ → Prop) {s s'} (h₀ : J s s')
    (h : ∀ s s', J s s' → Blind bd W (b s) (b' s') (Sum.LiftRel J R)) : Blind bd W (.loop b s) (.loop b' s') R := by
  intro l l' a a' z run run'
  induction run using Shown.loop_induction generalizing s' l' z with
  | last round =>
    intro pre pre'
    cases run' with
    | last round' => exact (h _ _ h₀ _ _ _ _ z round round' pre pre').imp_right fun | .inr r => r
    | more round' =>
      rw [seen_append] at pre'
      exact nomatch (h _ _ h₀ _ _ _ _ z round round' pre ((List.prefix_append ..).trans pre')).2
  | more round _ ih =>
    intro pre pre'
    cases run' with
    | last round' =>
      rw [seen_append] at pre
      exact nomatch (h _ _ h₀ _ _ _ _ z round round' ((List.prefix_append ..).trans pre) pre').2
    | more round' rest' => exact append pre pre' (h _ _ h₀ _ _ _ _ z round round') fun | .inl r, z => ih r _ z rest'

theorem step [Enc α] [Enc α'] {l l' a a'} : Blind bd W (.step l a : Alg (Ask I O) α) (.step l' a' : Alg _ α') ⊤ :=
  of_plain .step .step trivial

theorem step_bind [Enc α] {k : α → Alg (Ask I O) β} {k' : α → Alg (Ask I O) β'} {l a} (h : Blind bd W (k a) (k' a) Q) :
    Blind bd W ((Alg.step l a).bind k) ((Alg.step l a).bind k') Q :=
  (of_plain (R := fun x x' => x = a ∧ x' = a) .step .step ⟨rfl, rfl⟩).bind fun _ _ ⟨e, e'⟩ => e ▸ e' ▸ h

theorem forEach {l : List β} {s : σ} {f : β → σ → Alg (Ask I O) σ} (h : ∀ x s s', Blind bd W (f x s) (f x s') ⊤) :
    Blind bd W (forEach l s f) (forEach l s f) ⊤ := by
  refine loop (fun p p' => p.1 = p'.1) rfl ?_
  rintro ⟨_ | ⟨x, v⟩, s⟩ ⟨_, s'⟩ ⟨⟩
  exacts [pure (.inr trivial), (h x s s').bind fun _ _ _ => pure (.inl rfl)]

theorem collect {k : ℕ} {f : ℕ → Alg (Ask I O) α} (h : ∀ j, Blind bd W (f j) (f j) ⊤) :
    Blind bd W (collect k f) (collect k f) ⊤ := by
  refine loop (fun p p' => p.1 = p'.1) rfl ?_
  rintro ⟨j, _⟩ ⟨_, _⟩ ⟨⟩
  dsimp only
  split
  exacts [(h j).bind fun _ _ _ => pure (.inl rfl), pure (.inr trivial)]

/-- The output of a text without queries is determined by the coins. -/
theorem inl (t : Alg coinSig α) : Blind bd W (t.inl : Alg (Ask I O) α) t.inl Eq := by
  induction t with
  | pure => exact pure rfl
  | ask k => exact toss k
  | note => exact fun _ _ _ _ _ run run' _ _ => ⟨(seen_note run).trans (seen_note run').symm, rfl⟩
  | bind _ _ first second => exact first.bind fun _ _ e => e ▸ second _
  | loop _ _ round => exact loop Eq rfl fun _ _ e => e ▸ (round _).mono fun _ _ _ _ e => e ▸ .refl _ _ _

theorem nonAdaptive [Enc α] [Enc β] {t : Alg (Ask I O) (Option β)} {R} {P : PolyOracleProgram} {u : ℕ} {x : α}
    (h : ∀ W, Blind bd W t t R) (executes : P.Executes u x bd t) : P.NonAdaptive u x := by
  intro κ input given
  obtain ⟨P', silent, shows⟩ := executes κ input given
  refine ⟨P', silent, fun O O' r r' es es' run run' pre => ?_⟩
  have events {T} {es : List (Event (oracleAndCoin (P.width κ u)))} {l last} (e : annotate T es = l ++ last)
      (idle : Idle last) : seen l = (coinWords es, queryWords es) := by
    have whole : seen (l ++ last) = (coinWords es, queryWords es) := by rw [← e, seen, Machine.map_fst_annotate]
    simpa [seen_append, idle.seen] using whole
  obtain ⟨l, _, a, e, idle, shown, -⟩ := shows O r es run
  obtain ⟨l', _, a', e', idle', shown', -⟩ := shows O' r' es' run'
  have same := (h _ l l' a a' (coinWords es') shown shown' (by rwa [events e idle]) (by rw [events e' idle'])).1
  exact congrArg Prod.snd ((events e idle).symm.trans (same.trans (events e' idle')))

end Blind

end QL.Common
