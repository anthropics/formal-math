/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Compare.Loops
import QL.Comb.List.Basic
import QL.Comb.List.Split
import QL.Comb.Iterate

/-! # A text with costs that stands for a text without them -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α β γ σ ρ : Type} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {t t' u : Alg S α}
  {k k' : α → Alg S β} {a : α} {n m : ℕ} {s : σ} {x : ℝ≥0∞}

/-- `u` is `t` but for costs, and both have at most `n` events in every execution with answers in `ans`. -/
structure Costed (ans : AllowedAnswers S) (u t : Alg S α) (n : ℕ) : Prop where
  mimics : Mimics ans u t
  events : u.events (.on ans) ≤ n
  rounds : t.events (.on ans) ≤ n

namespace Costed

theorem mono (h : Costed ans u t n) (le : n ≤ m) : Costed ans u t m :=
  ⟨h.mimics, h.events.trans (Nat.cast_le.2 le), h.rounds.trans (Nat.cast_le.2 le)⟩

theorem refl (h : t.events (.on ans) ≤ n) : Costed ans t t n := ⟨.refl, h, h⟩

theorem mimic (h : Costed ans u t n) (e : Mimics ans t t') (rounds : t'.events (.on ans) ≤ n) : Costed ans u t' n :=
  ⟨h.mimics.trans e, h.events, rounds⟩

theorem same {u' : Alg S α} (h : Costed ans u t n) (e : Same ans u' u) (e' : Same ans t' t) : Costed ans u' t' n :=
  ⟨((e 0).trans h.mimics).trans (e' 0).symm, (e.wp (good_on ..) ..).trans_le h.events,
    (e'.wp (good_on ..) ..).trans_le h.rounds⟩

theorem out (h : Costed ans u t n) : u.Out ans a ↔ t.Out ans a := h.mimics.out

/-- The costs are paid at the start. -/
theorem refines (h : Costed ans u t n) : Refines ans n u t fun a => a := fun ω _ E x f μ hE => by
  refine (wp_price_le_add hE h.events ..).trans (add_le_add (mul_comm ..).le ?_)
  exact (h.mimics ω _ _ f μ (hE.price 0)).trans_le (wp_price_mono_apply hE zero_le μ)

theorem pure : Costed ans (.pure a) (.pure a) 0 := refl (by simp)

theorem after (m : ℕ) (h : Costed ans u t n) : Costed ans (after m u) t (m + 1 + n) :=
  ⟨h.mimics.after, by simpa using add_le_add_right h.events (m + 1 : ℝ≥0∞),
    h.rounds.trans (Nat.cast_le.2 (n.le_add_left _))⟩

theorem charge (m : ℕ) : Costed ans (charge m a) (.pure a) (m + 1) := pure.after m

theorem bind (h : Costed ans u t n) (h' : ∀ a, t.Out ans a → Costed ans (k a) (k' a) m) :
    Costed ans (u.bind k) (t.bind k') (n + m) :=
  ⟨h.mimics.bind fun a o => (h' a o).mimics,
    Nat.cast_add (R := ℝ≥0∞) n m ▸ wp_bind_le (good_on ..) h.events fun a o => (h' a (h.out.1 o)).events,
    Nat.cast_add (R := ℝ≥0∞) n m ▸ wp_bind_le (good_on ..) h.rounds fun a o => (h' a o).rounds⟩

theorem map (h : Costed ans u t n) (f : α → β) :
    Costed ans (u.bind fun a => .pure (f a)) (t.bind fun a => .pure (f a)) n :=
  h.bind fun _ _ => pure

/-- The round from `y` costs `c y`; the potential `X` pays for the rounds to come. -/
theorem loop {b b' : σ → Alg S (σ ⊕ α)} (I : σ → Prop) (c X : σ → ℕ) (h₀ : I s)
    (round : ∀ y, I y → Costed ans (b' y) (b y) (c y))
    (more : ∀ y y', I y → (b y).Out ans (.inl y') → I y' ∧ X y' + c y < X y) (last : ∀ y, I y → c y < X y) :
    Costed ans (.loop b' s) (.loop b s) (X s) where
  mimics := .loop_id id fun y r => (round y (r.inv h₀ fun y y' h o => (more y y' h o).1)).mimics.trans
    fun _ _ _ _ _ _ => by simp
  events := events_loop I c X h₀ (fun y h => (round y h).events)
    (fun y y' h o => more y y' h ((round y h).out.1 o)) last
  rounds := events_loop I c X h₀ (fun y h => (round y h).rounds) more last

/-- The round for the member `y` costs `c y`. -/
theorem forEachUntil {l : List β} {f f' : β → σ → Alg S (σ ⊕ α)} (I : List β → σ → Prop) (c : β → ℕ) (h₀ : I [] s)
    (hI : ∀ u y v z z', l = u ++ y :: v → I u z → (f y z).Out ans (.inl z') → I (u ++ [y]) z')
    (round : ∀ u y v z, l = u ++ y :: v → I u z → Costed ans (f' y z) (f y z) (c y)) :
    Costed ans (forEachUntil l s f') (forEachUntil l s f) ((l.map (c · + 1)).sum + 1) := by
  refine loop (σ := List β × σ) (fun p => ∃ u, l = u ++ p.1 ∧ I u p.2) (fun p => (p.1.head?.map c).getD 0)
    (fun p => (p.1.map (c · + 1)).sum + 1) ⟨[], rfl, h₀⟩ ?_ ?_ ?_
  · rintro ⟨_ | ⟨y, v⟩, z⟩ ⟨u, e, h⟩
    exacts [pure, (round u y v z e h).map _]
  · rintro ⟨_ | ⟨y, v⟩, z⟩ _ ⟨u, e, h⟩ o
    · cases o
    · obtain ⟨r | r, o, ⟨⟩⟩ := o
      exact ⟨⟨_, by simp [e], hI u y v z r e h o⟩, by simp; omega⟩
  · rintro ⟨_ | ⟨y, v⟩, z⟩ - <;> simp
    omega

@[inherit_doc forEachUntil]
theorem forEach {l : List β} {f f' : β → σ → Alg S σ} (I : List β → σ → Prop) (c : β → ℕ) (h₀ : I [] s)
    (hI : ∀ u y v z, l = u ++ y :: v → I u z → (f y z).Sure ans (I (u ++ [y])))
    (round : ∀ u y v z, l = u ++ y :: v → I u z → Costed ans (f' y z) (f y z) (c y)) :
    Costed ans (forEach l s f') (forEach l s f) ((l.map (c · + 1)).sum + 1) := by
  refine loop (σ := List β × σ) (fun p => ∃ u, l = u ++ p.1 ∧ I u p.2) (fun p => (p.1.head?.map c).getD 0)
    (fun p => (p.1.map (c · + 1)).sum + 1) ⟨[], rfl, h₀⟩ ?_ ?_ ?_
  · rintro ⟨_ | ⟨y, v⟩, z⟩ ⟨u, e, h⟩
    exacts [pure, (round u y v z e h).map _]
  · rintro ⟨_ | ⟨y, v⟩, z⟩ _ ⟨u, e, h⟩ o
    · cases o
    · obtain ⟨r, o, ⟨⟩⟩ := o
      exact ⟨⟨_, by simp [e], hI u y v z e h r o⟩, by simp; omega⟩
  · rintro ⟨_ | ⟨y, v⟩, z⟩ - <;> simp
    omega

/-- The round with the number `j` costs `c j`. -/
theorem timesUntil {f f' : ℕ → σ → Alg S (σ ⊕ α)} (I : ℕ → σ → Prop) (c : ℕ → ℕ) (h₀ : I 0 s)
    (hI : ∀ j < n, ∀ z z', I j z → (f j z).Out ans (.inl z') → I (j + 1) z')
    (round : ∀ j < n, ∀ z, I j z → Costed ans (f' j z) (f j z) (c j)) :
    Costed ans (timesUntil n s f') (timesUntil n s f) (((List.range n).map (c · + 1)).sum + 1) := by
  refine (forEachUntil (fun u => I u.length) c h₀ (fun u j v z z' e => ?_) fun u j v z e => ?_).same .timesUntil
    .timesUntil
  all_goals obtain ⟨rfl, lt⟩ := List.range_eq_append_cons e
  exacts [by simpa using hI _ lt z z', round _ lt z]

theorem collect {f f' : ℕ → Alg S α} (round : ∀ j < n, Costed ans (f' j) (f j) m) :
    Costed ans (collect n f') (collect n f) (n * (m + 1) + 1) := by
  refine loop (σ := ℕ × List α) (fun _ => True) (fun p => if p.1 < n then m else 0) (fun p => (n - p.1) * (m + 1) + 1)
    trivial (fun p _ => ?_) (fun p p' _ o => ⟨trivial, ?_⟩) fun p _ => ?_ <;> split_ifs at * with lt
  · exact (round _ lt).map _
  · exact pure
  · obtain ⟨_, -, ⟨⟩⟩ := o
    dsimp only
    rw [show n - p.1 = n - (p.1 + 1) + 1 by omega, add_one_mul]
    omega
  · cases o
  · rw [show n - p.1 = n - (p.1 + 1) + 1 by omega, add_one_mul]
    omega
  · omega

theorem appUntil {u t : Alg S ((σ × List γ) ⊕ ρ)} (h : Costed ans u t n) (o : List γ) :
    Costed ans (appUntil u o) (appUntil t o) n := h.map _

theorem inl {ans : AllowedAnswers (S ⊞ S')} (h : Costed (fun q => ans (.inl q)) u t n) : Costed ans u.inl t.inl n :=
  ⟨h.mimics.subst (fun _ _ _ => id) fun _ _ => .refl, (wp_inl _).trans_le h.events,
    (wp_inl _).trans_le h.rounds⟩

theorem inr {ans : AllowedAnswers (S' ⊞ S)} (h : Costed (fun q => ans (.inr q)) u t n) : Costed ans u.inr t.inr n :=
  ⟨h.mimics.subst (fun _ _ _ => id) fun _ _ => .refl, (wp_inr _).trans_le h.events,
    (wp_inr _).trans_le h.rounds⟩

/-- The call `q` is answered at the cost `d q`, and these costs add up to at most `m`. -/
theorem answer {u t : Alg (S ⊞ S') α} {g g' : ∀ q, Alg S (S'.Answer q)} {d : S'.Query → ℕ}
    (h : Costed (ans.add ans') u t n) (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (g' q).Sure ans (ans' q))
    (calls : ∀ q, t.Asked (ans.add ans') (.inr q) → Costed ans (g q) (g' q) (d q))
    (total : t.total (ans.add ans') (Sum.elim (fun _ => 0) d) ≤ m) : Costed ans (u.answer g) (t.answer g') (n + m) where
  mimics := h.mimics.subst (sure_answer sure) fun
    | .inl _, _ => .refl
    | .inr q, o => Alike.refl.bind fun _ _ => (calls q o).mimics
  events :=
    have asked q (o : u.Asked (ans.add ans') (.inr q)) := h.mimics.asked.1 o
    events_answer h.events (fun q o => (calls q (asked q o)).mimics.sure (sure q (asked q o)))
      (fun q o => (calls q (asked q o)).events) ((h.mimics.total _).trans_le total)
  rounds := events_answer h.rounds sure (fun q o => (calls q o).rounds) total

/-- The body takes `K (τ q + 1)` events, and the weights of its calls add up to less than `w q - τ q`. -/
theorem recurse {cor : AllowedAnswers S'} {body body' : ∀ q, Alg (S ⊞ S') (S'.Answer q)} {ok : S'.Query → Prop}
    {rank w τ : S'.Query → ℕ} {K : ℕ}
    (h : ∀ q, ok q → Costed (ans.add cor) (body' q) (body q) (K * (τ q + 1)))
    (calls : ∀ q, ok q → ∀ q', (body q).Asked (ans.add cor) (.inr q') → ok q' ∧ rank q' < rank q)
    (sure : ∀ q, ok q → (body q).Sure (ans.add cor) (cor q))
    (total : ∀ q, ok q → τ q + 1 + (body q).total (ans.add cor) (Sum.elim (fun _ => 0) w) ≤ w q) (k : ℕ) (q)
    (hq : ok q) (deep : rank q < k) : Costed ans (recurse S' body' k q) (recurse S' body k q) (K * w q) := by
  refine (depth_induction (P := fun k q => (Alg.recurse S' body k q).Sure ans (cor q) ∧
    Costed ans (.recurse S' body' k q) (.recurse S' body k q) (K * w q)) (fun k q hq ih => ?_) hq deep).2
  replace ih q' o := ih q' (calls q hq q' o).1 (calls q hq q' o).2
  have room : τ q + 1 ≤ w q := by exact_mod_cast le_self_add.trans (total q hq)
  have rest : (body q).total (ans.add cor) (Sum.elim (fun _ => 0) w) ≤ (w q - (τ q + 1) : ℕ) := by
    rw [ENNReal.natCast_sub, Nat.cast_succ]
    exact ENNReal.le_sub_of_add_le_left (by simp) (total q hq)
  refine ⟨(sure q hq).answer_asked fun q' o => (ih q' o).1, ?_⟩
  refine ((h q hq).answer (fun q' o => (ih q' o).1) (fun q' o => (ih q' o).2) (total_scale rest)).mono ?_
  rw [← mul_add, Nat.add_sub_cancel' room]

end Costed

end QL.Alg
