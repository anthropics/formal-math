/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Prefix
import QL.Data.Number.Nat

/-! # Lists of operations that are computed

A list is streamed if a fixed program gives its members one after the other, each in polynomial time; this is how the
operations of a uniform circuit are computed (P01 Definition A.8, `QuantumCircuit.IsUniform`). -/

public section

namespace QL

open QL.BinaryTree

/-! ## Lists that are computed member by member -/

/-- From the memory `s` the program `c` gives the members of the list, one in each run of at most `t` steps; the
memories are short. -/
inductive Emits (c : BinaryTree) (t : ℕ) : BinaryTree → List BinaryTree → Prop
  | stop {s} : Eval c s nil t → Emits c t s []
  | next {s v s' l} : Eval c s (v ⫶ s') t → (v ⫶ s').size ≤ t → Emits c t s' l → Emits c t s (v :: l)

/-- A fixed program that is given `Γ.inp i` computes the members of `l i` one after the other, in polynomially many
steps each; the members have a bound of their own. -/
structure Streams (Γ : Ctx) {α : Γ.ι → Type} [∀ i, Enc (α i)] (l : ∀ i, List (α i)) : Prop where
  emits : ∃ᵈ c, ∃ t, PBd Γ t ∧ ∀ i, Emits c (t i) (nil ⫶ Γ.inp i) ((l i).map enc)
  small : Small Γ α fun i a => a ∈ l i

namespace Emits

variable {c s : BinaryTree} {t : ℕ} {l : List BinaryTree}

/-- The memories one after the other. -/
theorem exists_memories (h : Emits c t s l) : ∃ m : ℕ → BinaryTree, m 0 = s ∧
    (∀ k (hk : k < l.length), Eval c (m k) (l[k] ⫶ m (k + 1)) t ∧ (l[k] ⫶ m (k + 1)).size ≤ t) ∧
      Eval c (m l.length) nil t := by
  induction h with
  | stop last => exact ⟨fun _ => _, rfl, nofun, last⟩
  | @next s _ _ _ first small _ ih =>
    obtain ⟨m, rfl, step, last⟩ := ih
    refine ⟨fun k => k.casesOn s m, rfl, ?_, last⟩
    rintro (_ | k) hk
    exacts [⟨first, small⟩, step k (Nat.lt_of_succ_lt_succ hk)]

/-- The memory that a run leaves is marked as not being the first one. -/
private def mark : BinaryTree :=
  .comp (.pair .id .id) (.cond (.quote nil) (.pair .fst (.pair (.quote (nil ⫶ nil)) .snd)))

private theorem eval_mark_nil : Eval mark nil nil 16 := ((Eval.id.pair .id).comp (.cond_nil .quote)).mono (by omega)

private theorem eval_mark_cons {v : BinaryTree} : Eval mark (v ⫶ s) (v ⫶ (nil ⫶ nil) ⫶ s) 16 :=
  ((Eval.id.pair .id).comp (.cond_cons (Eval.fst.pair (Eval.quote.pair .snd)))).mono (by omega)

/-- The program `.cond c₀ (.comp c mark)` runs `c` on marked memories. -/
private theorem marked {c₀ z : BinaryTree} {T : ℕ} (h : Emits c t s l) (le : t + 18 ≤ T)
    (first : ∀ r, Eval (.comp c mark) s r (t + 17) → Eval (.cond c₀ (.comp c mark)) z r T) :
    Emits (.cond c₀ (.comp c mark)) T z l := by
  induction h generalizing z with
  | stop last => exact .stop (first _ (last.comp eval_mark_nil))
  | next run small _ ih =>
    exact .next (first _ (run.comp eval_mark_cons)) (by simp only [size_cons, size_nil] at *; omega)
      (ih fun _ later => later.cond_cons.mono le)

end Emits

namespace Streams

variable {Γ Δ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {l : ∀ i, List (α i)}

/-- The first memory may be any tree that is computed in polynomial time. -/
theorem intro {c : BinaryTree} {t : Γ.ι → ℕ} {s : Γ.ι → BinaryTree} (hs : Computes Γ s) (ht : PBd Γ t)
    (h : ∀ i, Emits c (t i) (s i) ((l i).map enc)) (small : Small Γ α fun i a => a ∈ l i) : Streams Γ l := by
  obtain ⟨c₀, t₀, ht₀, start⟩ := hs
  refine ⟨⟨.cond (.comp c₀ (.comp c Emits.mark)) (.comp c Emits.mark), _, (ht₀.add ht).add (.const 19), fun i => ?_⟩,
    small⟩
  exact (h i).marked (by omega) fun _ run => ((start i).comp run).cond_nil.mono (by omega)

/-- A member that is computed in polynomial time is put in front. -/
theorem cons (h : Streams Γ l) (hΓ : PBd Γ fun i => (Γ.inp i).size) {a : ∀ i, α i} (ha : Poly Γ a) :
    Streams Γ fun i => a i :: l i := by
  obtain ⟨⟨c, t, ht, emits⟩, k, hk, members⟩ := h
  obtain ⟨⟨c₀, t₀, ht₀, first⟩, small⟩ :=
    PolyT.cons ha ((PolyT.const (nil ⫶ nil)).cons ((PolyT.const nil).cons ⟨.inp, hΓ⟩))
  refine ⟨⟨.cond c₀ (.comp c Emits.mark), _, ((ht₀.add ht).add small).add (.const 18), fun i => ?_⟩,
    .of_le (ha.leafCount.max hk) fun i =>
      List.forall_mem_cons.2 ⟨le_max_left .., fun b hb => le_max_of_le_right (members i b hb)⟩⟩
  exact .next ((first i).cond_nil.mono (by omega)) (by omega)
    ((emits i).marked (by omega) fun _ run => run.cond_cons.mono (by omega))

theorem le (h : Streams Γ l) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) : Streams Δ fun j => l (φ j) :=
  have ⟨⟨_, _, ht, emits⟩, _, hk, members⟩ := h
  intro ((Computes.const nil).cons hφ.inp) (ht.le hφ) (fun j => emits (φ j))
    (.of_le (hk.le hφ) fun j => members (φ j))

/-- Other objects with the same codes. -/
theorem of_enc (h : Streams Γ l) {l' : ∀ i, List (β i)} (same : ∀ i, (l i).map enc = (l' i).map enc) :
    Streams Γ l' := by
  obtain ⟨⟨c, t, ht, emits⟩, k, hk, members⟩ := h
  refine ⟨⟨c, t, ht, fun i => same i ▸ emits i⟩, .of_le hk fun i b hb => ?_⟩
  obtain ⟨a, ha, code⟩ := List.mem_map.1 (same i ▸ List.mem_map_of_mem (f := enc) hb)
  exact (congrArg BinaryTree.size code).ge.trans (members i a ha)

/-- One round of collecting: `c` runs on the memory, and a new member is put on the collected ones. -/
private def collect (c : BinaryTree) : BinaryTree :=
  .comp (.pair (.comp .fst c) .snd) (.comp (.pair .fst .id) (.cond (.pair (.quote (nil ⫶ nil)) .snd)
    (.pair (.quote nil) (.pair (.comp .fst .snd) (.pair (.comp .fst .fst) .snd)))))

private theorem eval_collect_nil {c s r : BinaryTree} {t : ℕ} (h : Eval c s nil t) :
    Eval (collect c) (s ⫶ r) ((nil ⫶ nil) ⫶ r) (t + 40) :=
  (((Eval.fst.comp h).pair .snd).comp ((Eval.fst.pair .id).comp (.cond_nil (Eval.quote.pair .snd)))).mono (by omega)

private theorem eval_collect_cons {c s s' v r : BinaryTree} {t : ℕ} (h : Eval c s (v ⫶ s') t) :
    Eval (collect c) (s ⫶ r) (nil ⫶ s' ⫶ v ⫶ r) (t + 40) :=
  have push : Eval _ ((v ⫶ s') ⫶ r) (nil ⫶ s' ⫶ v ⫶ r) _ :=
    Eval.quote.pair ((Eval.fst.comp .snd).pair ((Eval.fst.comp .fst).pair .snd))
  (((Eval.fst.comp h).pair .snd).comp ((Eval.fst.pair .id).comp push.cond_cons)).mono (by omega)

/-- A streamed list of polynomial length is computed in polynomial time. -/
theorem poly (h : Streams Γ l) (hn : PBd Γ fun i => (l i).length) : Poly Γ l := by
  obtain ⟨⟨c, t, ht, emits⟩, k, hk, members⟩ := h
  have reversed : Poly Γ fun i => (l i).reverse := by
    refine ⟨⟨.comp (.pair (.pair (.quote nil) .id) (.quote nil)) (.loop (collect c)), _,
      ((PBd.const 9).add ((hn.add (.const 1)).mul ((ht.add (.const 40)).add (.const 3)))).add (.const 1),
      fun i => ?_⟩, ((hn.mul hk).add (.const 1)).of_le fun i => ?_⟩
    · obtain ⟨m, start, step, last⟩ := (emits i).exists_memories
      simp only [List.length_map, List.getElem_map] at step last
      have init : Eval _ (Γ.inp i) (m 0 ⫶ enc ((l i).take 0).reverse) 9 := start ▸ (Eval.quote.pair .id).pair .quote
      refine init.comp (.loop (S := fun k => m k ⫶ enc ((l i).take k).reverse) (a := nil) (b := nil)
        (fun k hk => ?_) ?_)
      · rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
        exact eval_collect_cons (step k hk).1
      · rw [List.take_length]
        exact eval_collect_nil last
    · simpa using leafCount_le_mul (u := (l i).reverse) (k := k i) fun v hv => members i v (List.mem_reverse.1 hv)
  exact reversed.list_reverse.congr fun _ => List.reverse_reverse _

/-- The first member of the queue is given. -/
private def pop : BinaryTree := .pair (.comp .fst .fst) (.pair (.comp .fst .snd) .snd)

private theorem eval_pop {v q r : BinaryTree} : Eval pop ((v ⫶ q) ⫶ r) (v ⫶ q ⫶ r) 13 :=
  (Eval.fst.comp .fst).pair ((Eval.fst.comp .snd).pair .snd)

/-- On `s ⫶ x`: the program `c` gives the next member `a`, and `d` computes a new queue from `x ⫶ a`. -/
private def refill (c d : BinaryTree) : BinaryTree :=
  .comp (.pair (.comp .fst c) .snd) (.comp (.pair .fst .id) (.cond (.quote nil)
    (.comp (.pair (.comp (.pair .snd (.comp .fst .fst)) d) (.pair (.comp .fst .snd) .snd)) pop)))

/-- The memory is `queue ⫶ s ⫶ x`; an empty queue is refilled. -/
private def serve (c d : BinaryTree) : BinaryTree := .comp (.pair .fst .id) (.cond (.comp .snd (refill c d)) pop)

section
variable {c d s x : BinaryTree} {t u : ℕ}

private theorem eval_serve_nil (h : Eval c s nil t) : Eval (serve c d) (nil ⫶ s ⫶ x) nil (t + u + 80) :=
  have ask : Eval (refill c d) (s ⫶ x) nil _ :=
    ((Eval.fst.comp h).pair .snd).comp ((Eval.fst.pair .id).comp (.cond_nil .quote))
  ((Eval.fst.pair .id).comp (Eval.snd.comp ask).cond_nil).mono (by omega)

private theorem eval_serve_refill {a s' v q : BinaryTree} (h : Eval c s (a ⫶ s') t) (h' : Eval d (x ⫶ a) (v ⫶ q) u) :
    Eval (serve c d) (nil ⫶ s ⫶ x) (v ⫶ q ⫶ s' ⫶ x) (t + u + 80) :=
  have fill : Eval _ ((a ⫶ s') ⫶ x) ((v ⫶ q) ⫶ s' ⫶ x) _ :=
    ((Eval.snd.pair (Eval.fst.comp .fst)).comp h').pair ((Eval.fst.comp .snd).pair .snd)
  have ask : Eval (refill c d) (s ⫶ x) (v ⫶ q ⫶ s' ⫶ x) _ :=
    ((Eval.fst.comp h).pair .snd).comp ((Eval.fst.pair .id).comp (fill.comp eval_pop).cond_cons)
  ((Eval.fst.pair .id).comp (Eval.snd.comp ask).cond_nil).mono (by omega)

variable {α β : Type} [Enc α] [Enc β]

private theorem emits_queue {r : BinaryTree} {q : List β} {L : List BinaryTree} {T : ℕ} (le : 80 ≤ T)
    (small : leafCount q + r.size ≤ T) (h : Emits (serve c d) T (nil ⫶ r) L) :
    Emits (serve c d) T (enc q ⫶ r) (q.map enc ++ L) := by
  induction q with
  | nil => exact h
  | cons v q ih =>
    replace small : (enc v).size + (enc q).size + r.size ≤ T := small
    exact .next (((Eval.fst.pair .id).comp eval_pop.cond_cons).mono (by omega)) (by simp only [size_cons]; omega)
      (ih (by unfold leafCount; omega))

private theorem emits_serve {m : List α} {f : α → List β} (h : Emits c t s (m.map enc))
    (hf : ∀ a ∈ m, f a ≠ [] ∧ leafCount (f a) ≤ u ∧ Eval d (x ⫶ enc a) (enc (f a)) u) :
    Emits (serve c d) (t + u + 80 + x.size) (nil ⫶ s ⫶ x) ((m.flatMap f).map enc) := by
  induction m generalizing s with
  | nil =>
    cases h with
    | stop last => exact .stop ((eval_serve_nil last).mono (Nat.le_add_right ..))
  | cons a m ih =>
    obtain ⟨⟨ne, short, run⟩, rest⟩ := List.forall_mem_cons.1 hf
    obtain ⟨v, q, eq⟩ := List.exists_cons_of_ne_nil ne
    rw [eq] at run short
    replace short : (enc v).size + (enc q).size ≤ u := short
    rw [List.flatMap_cons, List.map_append, eq]
    cases h with
    | next ask small later =>
      simp only [size_cons] at small
      exact .next ((eval_serve_refill ask run).mono (Nat.le_add_right ..))
        (show (enc v).size + ((enc q).size + (_ + x.size)) ≤ _ by omega)
        (emits_queue (by omega) (by simp only [leafCount, size_cons]; omega) (ih later rest))

end

/-- Each member of a streamed list is replaced by a short list that is not empty. -/
theorem flatMap (h : Streams Γ l) (hΓ : PBd Γ fun i => (Γ.inp i).size) {f : ∀ i, α i → List (β i)}
    (hf : Poly (Γ.ext α fun i a => a ∈ l i) fun p => f p.1 p.2.1) (ne : ∀ i, ∀ a ∈ l i, f i a ≠ []) :
    Streams Γ fun i => (l i).flatMap (f i) := by
  obtain ⟨⟨c, t, ht, emits⟩, small⟩ := h
  obtain ⟨⟨d, _, time, run⟩, size⟩ := hf
  obtain ⟨u, hu, le⟩ := (time.max size).of_ext small
  obtain ⟨k, hk, block⟩ := size.of_ext small
  refine intro (c := serve c d) ((Computes.const nil).cons (((Computes.const nil).cons .inp).cons .inp))
    (((ht.add hu).add (.const 80)).add hΓ) (fun i => emits_serve (emits i) fun a ha => ?_) (.of_le hk fun i b hb =>
      have ⟨a, ha, mem⟩ := List.mem_flatMap.1 hb
      (leafCount_le_of_mem mem).trans (block i a ha))
  obtain ⟨fast, short⟩ := max_le_iff.1 (le i a ha)
  exact ⟨ne i a ha, short, (run ⟨i, a, ha⟩).mono fast⟩

/-- The memory is `nil ⫶ s ⫶ x` until `c` has given its last member; then `d` runs, from the memory `x`. -/
private def chain (c d : BinaryTree) : BinaryTree :=
  .cond (.comp (.pair (.comp .fst c) .snd) (.comp (.pair .fst .id) (.cond (.comp .snd (.comp d Emits.mark))
    (.pair (.comp .fst .fst) (.pair (.quote nil) (.pair (.comp .fst .snd) .snd)))))) (.comp d Emits.mark)

private theorem emits_chain {c d s x : BinaryTree} {t u : ℕ} {m m' : List BinaryTree} (h : Emits c t s m)
    (h' : Emits d u x m') :
    Emits (chain c d) (t + u + x.size + 60) (nil ⫶ s ⫶ x) (m ++ m') := by
  induction h with
  | stop last =>
    exact h'.marked (by omega) fun _ run => (((Eval.fst.comp last).pair .snd).comp
      ((Eval.fst.pair .id).comp (Eval.snd.comp run).cond_nil)).cond_nil.mono (by omega)
  | @next s v s' _ run small _ ih =>
    have pass : Eval _ ((v ⫶ s') ⫶ x) (v ⫶ nil ⫶ s' ⫶ x) _ :=
      (Eval.fst.comp .fst).pair (Eval.quote.pair ((Eval.fst.comp .snd).pair .snd))
    have give : Eval (chain c d) (nil ⫶ s ⫶ x) _ _ :=
      (((Eval.fst.comp run).pair .snd).comp ((Eval.fst.pair .id).comp pass.cond_cons)).cond_nil
    exact .next (give.mono (by omega)) (by simp only [size_cons, size_nil] at *; omega) ih

/-- A member that is computed in polynomial time is put at the end. -/
theorem concat (h : Streams Γ l) {a : ∀ i, α i} (ha : Poly Γ a) : Streams Γ fun i => l i ++ [a i] :=
  have ⟨⟨_, _, ht, emits⟩, _, hk, members⟩ := h
  have size := ha.leafCount.add (.const 1)
  have single i : Emits .id (leafCount (a i) + 1) (enc (a i) ⫶ nil) [enc (a i)] :=
    .next (Eval.id.mono (by omega)) le_rfl (.stop (Eval.id.mono (by omega)))
  intro ((Computes.const nil).cons (((Computes.const nil).cons .inp).cons (ha.computes.cons (.const nil))))
    (((ht.add size).add size).add (.const 60))
    (fun i => by rw [List.map_append]; exact emits_chain (emits i) (single i))
    (.of_le (hk.max ha.leafCount) fun i => List.forall_mem_append.2
      ⟨fun b hb => le_max_of_le_left (members i b hb), List.forall_mem_singleton.2 (le_max_right ..)⟩)

/-- One streamed list after the other. -/
theorem append {l' : ∀ i, List (α i)} (h : Streams Γ l) (h' : Streams Γ l') (hΓ : PBd Γ fun i => (Γ.inp i).size) :
    Streams Γ fun i => l i ++ l' i :=
  have ⟨⟨_, _, ht, emits⟩, _, hk, members⟩ := h
  have ⟨⟨_, _, ht', emits'⟩, _, hk', members'⟩ := h'
  have start := (Computes.const nil).cons (Computes.inp (Γ := Γ))
  intro ((Computes.const nil).cons (start.cons start)) (((ht.add ht').add ((PBd.const 1).add hΓ)).add (.const 60))
    (fun i => (List.map_append ..).symm ▸ emits_chain (emits i) (emits' i))
    (.of_le (hk.max hk') fun i => List.forall_mem_append.2
      ⟨fun b hb => le_max_of_le_left (members i b hb), fun b hb => le_max_of_le_right (members' i b hb)⟩)

/-- The numbers below `n`, which is given in binary. The memory is the input and the next number. -/
theorem range {n : Γ.ι → ℕ} (hn : Poly Γ n) (hΓ : PBd Γ fun i => (Γ.inp i).size) :
    Streams Γ fun i => List.range (n i) := by
  have small : Small Γ (fun _ => ℕ) fun i k => k ≤ n i := .nat_le hn
  have input : Poly Γ Γ.inp := ⟨.inp, hΓ⟩
  have next : Poly (Γ.ext (fun _ => ℕ) fun i k => k ≤ n i) fun p =>
      if p.2.1 < n p.1 then enc p.2.1 ⫶ Γ.inp p.1 ⫶ enc (p.2.1 + 1) else nil := by poly
  obtain ⟨⟨c, _, time, run⟩, size⟩ := next
  obtain ⟨t, ht, le⟩ := (time.max size).of_ext small
  have emits i d k (sum : k + d = n i) : Emits c (t i) (Γ.inp i ⫶ enc k) ((List.range' k d).map enc) := by
    induction d generalizing k with
    | zero =>
      have last := (run ⟨i, k, by omega⟩).mono (le_of_max_le_left (le i k _))
      simp only [show ¬k < n i by omega, ite_false] at last
      exact .stop last
    | succ d ih =>
      have lt : k < n i := by omega
      have step := (run ⟨i, k, lt.le⟩).mono (le_of_max_le_left (le i k _))
      have short := le_of_max_le_right (le i k lt.le)
      simp only [lt, ite_true] at step short
      exact .next step short (ih _ (by omega))
  exact intro (Computes.inp.cons (Poly.const 0).computes) ht
    (fun i => List.range_eq_range' ▸ emits i _ 0 (zero_add _)) (small.mono fun _ _ h => (List.mem_range.1 h).le)

end Streams

end QL
