/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Runs.Basic
public import QL.Text.Party.Tape
import QL.Text.Party.Laws
public import QL.Text.Alg.Compare.Loops

/-! # Parties that give up, and programs that go on

A program repeats a round until it is done. It is compared with the party that gives up after a number of rounds that is
bounded, not computed. -/

public section

namespace QL.Cryptography

open QL.BinaryTree

open scoped ENNReal

namespace Process

variable {S : Interface} {σ α β : Type} {ans : AllowedAnswers S} {ok : AllowedAnswers markSig}
  {t u v : Process S (Option α)}

/-- The party `u` does what `t` does until `t` gives up, that is, returns `none`. -/
structure Outlasts (ans : AllowedAnswers S) (u t : Process S (Option α)) : Prop where
  le : ∀ (σ : Type) (h : ∀ q, σ → PMF (S.Answer q × σ)), Serves ans ⊤ h ⊤ → ∀ s a s',
    t.run h s (some a, s') ≤ u.run h s (some a, s')
  near : ¬t.CanReturn ans none → Near ans 0 u t

namespace Outlasts

private theorem within {h : ∀ q, σ → PMF (S.Answer q × σ)} (serves : Serves ans ⊤ h ⊤) (t : Process S β) (s) :
    t.Within ans h s := (serves.mono fun _ _ => trivial).within trivial

theorem of_near (h : Near ans 0 u t) : u.Outlasts ans t :=
  ⟨fun _ g serves s _ _ => by rw [PMF.eq_of_tv_le_zero (h.tv_le _ g s (within serves t s))], fun _ => h⟩

theorem refl : t.Outlasts ans t := of_near (.refl le_rfl)

theorem gives_up : u.Outlasts ans (ret none) := ⟨fun _ _ _ _ _ _ => by simp, fun never => (never rfl).elim⟩

/-- A party that always gives up. -/
theorem lost (total : ∀ q, ∃ a, ans q a) (never : ∀ a, ¬t.CanReturn ans (some a)) : u.Outlasts ans t := by
  refine ⟨fun _ h serves s a s' => ?_, fun ends => ?_⟩
  · exact le_of_eq_of_le (by_contra fun pos => never a ((within serves t s).out (r := (some a, s')) pos)) zero_le
  · obtain ⟨_ | a, out⟩ := exists_out total t
    exacts [(ends out).elim, (never a out).elim]

theorem trans (h : u.Outlasts ans v) (h' : v.Outlasts ans t) : u.Outlasts ans t := by
  refine ⟨fun _ g serves s a s' => (h'.le _ g serves s a s').trans (h.le _ g serves s a s'), fun ends => ?_⟩
  have second := h'.near ends
  exact ((h.near fun out => ends (second.out _ out)).trans second).mono (add_zero _).le

theorem bind (p : Process S β) {k k' : β → Process S (Option α)}
    (h : ∀ b, p.CanReturn ans b → (k b).Outlasts ans (k' b)) :
    (p.bind k).Outlasts ans (p.bind k') := by
  refine ⟨fun _ g serves s a s' => ?_, fun ends => ?_⟩
  · simp only [run_bind, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun r => ?_
    by_cases possible : r ∈ (p.run g s).support
    · exact mul_le_mul_right ((h _ ((within serves p s).out possible)).le _ g serves ..) _
    · simp [(PMF.apply_eq_zero_iff ..).2 possible]
  · exact .same_bind fun b out => (h b out).near fun last => ends (out_bind.2 ⟨b, out, last⟩)

variable (H : u.Outlasts ans t) {h : ∀ q, σ → PMF (S.Answer q × σ)} (serves : Serves ans ⊤ h ⊤) (s : σ)
include H serves

theorem mean_le (g : α → σ → ℝ≥0∞) :
    ∑' z, t.run h s z * z.1.elim 0 (g · z.2) ≤ ∑' z, u.run h s z * z.1.elim 0 (g · z.2) := by
  refine ENNReal.tsum_le_tsum ?_
  rintro ⟨_ | a, s'⟩
  exacts [by simp, mul_le_mul_left (H.le _ h serves s a s') _]

end Outlasts

/-- What follows `p` is executed on what `p` has left of the tape. -/
theorem out_tape_bind {p : Process S β} {k : β → Process S α} {r a} (out : ((p.bind k).tape r).CanReturn ans a) :
    ∃ b r', ((k b).tape r').CanReturn ans a := by
  induction p generalizing r with
  | ret b => exact ⟨b, r, out⟩
  | ask q _ ih => exact out.elim fun b rest => ih b rest.2
  | draw μ _ ih =>
    rw [draw_bind, tape] at out
    split at out <;> exact ih _ out

/-- The party `u` outlasts `t`, also if both take their random bits from the same tape. -/
structure Chases (ans : AllowedAnswers S) (u t : Process S (Option α)) : Prop extends Outlasts ans u t where
  onTape : ∀ r, (u.tape r).Outlasts ans (t.tape r)

namespace Chases

theorem refl : t.Chases ans t := ⟨.refl, fun _ => .refl⟩

theorem gives_up : u.Chases ans (ret none) := ⟨.gives_up, fun _ => .gives_up⟩

theorem lost (total : ∀ q, ∃ a, ans q a) (never : ∀ a, ¬t.CanReturn ans (some a))
    (nowhere : ∀ r a, ¬(t.tape r).CanReturn ans (some a)) : u.Chases ans t :=
  ⟨.lost total never, fun r => .lost total (nowhere r)⟩

theorem trans (h : u.Chases ans v) (h' : v.Chases ans t) : u.Chases ans t :=
  ⟨h.toOutlasts.trans h'.toOutlasts, fun r => (h.onTape r).trans (h'.onTape r)⟩

theorem bind (p : Process S β) {k k' : β → Process S (Option α)} (h : ∀ b, (k b).Chases ans (k' b)) :
    (p.bind k).Chases ans (p.bind k') := by
  refine ⟨.bind p fun b _ => (h b).toOutlasts, fun r => ?_⟩
  induction p generalizing r with
  | ret b => exact (h b).onTape r
  | ask q _ ih => exact .bind (query q) fun a _ => ih a r
  | draw μ _ ih =>
    simp only [draw_bind, tape]
    split <;> exact ih ..

end Chases

open Classical in
/-- The records are left out; at the first one that is not `ok` the party gives up. -/
@[expose] noncomputable def cut (ok : AllowedAnswers markSig) : Text S α → Process S (Option α)
  | ret a => ret (some a)
  | ask (.inl q) k => ask q fun a => cut ok (k a)
  | ask (.inr v) k => if ok v () then cut ok (k ()) else ret none
  | draw μ k => draw μ fun b => cut ok (k b)

theorem cut_given_bind (A : Process S β) (k : β → Text S α) :
    cut ok (A.given.bind k) = A.bind fun b => cut ok (k b) := by
  induction A with
  | ret => rfl
  | ask q _ ih => exact congrArg (ask q) (funext ih)
  | draw μ _ ih => exact congrArg (draw μ) (funext ih)

theorem Fair.cut {w : Text S α} {n} (h : w.Fair (ans.add ok) n) : (cut ok w).Fair ans n := by
  induction h with
  | ret => exact .ret
  | coin _ ih => exact .coin ih
  | @ask _ q _ _ ih =>
    obtain q | v := q
    · exact .ask ih
    · rw [Process.cut]
      split
      exacts [(ih () ‹_›).mono (Nat.le_succ _), .ret]

theorem party_outlasts_cut (w : Text S α) : (w.party.bind fun a => ret (some a)).Outlasts ans (cut ok w) := by
  induction w using text_induction with
  | ret => exact .refl
  | put q k ih => exact .bind (query q) fun a _ => ih a
  | record v k ih =>
    rw [cut]
    split
    exacts [ih (), .gives_up]
  | draw μ k ih => exact .bind (lift μ) fun b _ => ih b

/-- If the party never gives up, all records are `ok`. -/
theorem ok_of_asked {w : Text S α} (ends : ¬(cut ok w).CanReturn ans none) {v} (asked : w.Asked (ans.add ⊤) (.inr v)) :
    ok v () := by
  induction w using text_induction with
  | ret => exact asked.elim
  | put q k ih =>
    obtain ⟨⟨⟩⟩ | ⟨a, allowed, asked⟩ := asked
    exact ih a (fun out => ends ⟨a, allowed, out⟩) asked
  | record v' k ih =>
    rw [cut] at ends
    split at ends
    · obtain ⟨⟨⟩⟩ | ⟨_, -, asked⟩ := asked
      exacts [‹ok v ()›, ih () ends asked]
    · exact (ends rfl).elim
  | draw μ k ih =>
    obtain ⟨b, possible, asked⟩ := asked
    exact ih b (fun out => ends ⟨b, possible, out⟩) asked

/-- The rounds `j, j + 1, …` until one of them returns a result; after `n` rounds the party gives up. -/
@[expose] def attempt (b : ℕ → σ → Process S (σ ⊕ α)) : ℕ → ℕ → σ → Process S (Option α)
  | 0, _, _ => ret none
  | n + 1, j, x => (b j x).bind (Sum.elim (attempt b n (j + 1)) fun a => ret (some a))

end Process

/-- The round `b` is repeated until it returns a result; after `n` rounds without one the output is `d`. -/
private def Process.untilDone {S : Interface} {σ α : Type} (b : σ → Process S (σ ⊕ α)) (d : α) : ℕ → σ → Process S α
  | 0, _ => .ret d
  | n + 1, s => (b s).bind (Sum.elim (untilDone b d n) .ret)

open Process

section
variable {S : Interface} {σ α : Type} {ans : AllowedAnswers S} {b : σ → Process S (σ ⊕ α)} {d : α} {I : ℕ → σ → Prop}
  (stop : ∀ x, ¬I 0 x) (next : ∀ j x, I (j + 1) x → ∀ y, (b x).CanReturn ans (.inl y) → I j y)
include stop next

private theorem unfolds_untilDone {N n x} (round : ∀ x, (∃ j ≤ N, I j x) → ∃ m, (b x).Fair ans m) (hn : n ≤ N)
    (hx : I n x) : (Alg.loop (fun x => (b x).text) x).Unfolds ans.coins (untilDone b d n x).asking := by
  induction n generalizing x with
  | zero => exact (stop x hx).elim
  | succ n ih =>
    obtain ⟨_, fair⟩ := round x ⟨_, hn, hx⟩
    refine asking_bind .. ▸ .loop (fair.unfolds_text.bind ?_)
    rintro (y | a) o
    exacts [ih (by omega) (next n x hx y (fair.out_text.1 o)), .pure a]

end

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {σ α : Γ.ι → Type} [∀ i, Enc (σ i)] [∀ i, Enc (α i)]
  {ans : ∀ i, AllowedAnswers (S i)}

/-- `I i j x` says that from the state `x` on a result comes within `j` rounds. -/
private theorem Runs.untilDone {b : ∀ i, σ i → Process (S i) (σ i ⊕ α i)} {d : ∀ i, α i} {s : ∀ i, σ i} {n : Γ.ι → ℕ}
    (I : ∀ i, ℕ → σ i → Prop) (hn : PBd Γ n) (hs : Poly Γ s) (h₀ : ∀ i, I i (n i) (s i)) (stop : ∀ i x, ¬I i 0 x)
    (next : ∀ i j x, I i (j + 1) x → ∀ y, (b i x).CanReturn (ans i) (.inl y) → I i j y)
    (small : Small Γ σ fun i x => ∃ j ≤ n i, I i j x)
    (hb : Runs (Γ.ext σ fun i x => ∃ j ≤ n i, I i j x) (fun p => ans p.1) fun p => b p.1 p.2.1) :
    Runs Γ ans fun i => untilDone (b i) (d i) (n i) (s i) := by
  classical
  obtain ⟨_, -, fair⟩ := hb.exists_fair
  let left i x := if h : ∃ j, I i j x then Nat.find h else 0
  refine .of_unfolds (Feas.loop_measure (b := fun i x => (b i x).text) _ left hs hb small
    (hn.of_le fun i => ?_) (fun i => ⟨_, le_rfl, h₀ i⟩) fun i x y ⟨j, le, hx⟩ o => ?_)
    fun i => unfolds_untilDone (stop i) (next i) (fun x hx => ⟨_, fair ⟨i, x, hx⟩⟩) le_rfl (h₀ i)
  · exact (dite_eq_left ⟨_, h₀ i⟩).trans_le (Nat.find_min' _ (h₀ i))
  · have some : ∃ j, I i j x := ⟨j, hx⟩
    obtain ⟨m, e⟩ := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun e => stop i x (e ▸ Nat.find_spec some))
    have later := next i m x (e ▸ Nat.find_spec some) y ((fair ⟨i, x, j, le, hx⟩).out_text.1 o)
    have := Nat.find_min' some hx
    refine ⟨⟨m, by omega, later⟩, ?_⟩
    simp only [left, dite_eq_left some, dite_eq_left (⟨m, later⟩ : ∃ j, I i j y)]
    exact (Nat.find_min' _ later).trans_lt (by omega)

/-- The round records its number first. -/
private def announced {S : Interface} {σ α : Type} (b : ℕ → σ → Process S (σ ⊕ α)) (p : UnaryNumber × σ) :
    Text S (UnaryNumber × σ ⊕ α) :=
  (query (S := S ⊞ markSig) (.inr (enc p.1))).bind fun _ =>
    (b p.1.n p.2).given.bind fun r => .ret (r.map (⟨p.1.n + 1⟩, ·) (·))

private theorem cut_untilDone {S : Interface} {σ α : Type} {b : ℕ → σ → Process S (σ ⊕ α)} {d : α} {n j x} :
    cut (fun v _ => v.size ≤ n + j) (untilDone (announced b) d (n + 1) (⟨j⟩, x)) = attempt b n j x := by
  induction n generalizing j x with
  | zero => exact ite_eq_right (by simp [show enc (UnaryNumber.mk j) = ofUnary j from rfl])
  | succ n ih =>
    refine (ite_eq_left (by simp [show enc (UnaryNumber.mk j) = ofUnary j from rfl])).trans ?_
    simp only [ret_bind, bind_assoc', cut_given_bind]
    refine congrArg _ (funext ?_)
    rintro (y | a)
    exacts [Nat.add_right_comm n 1 j ▸ ih, rfl]

variable (Γ ans) in
/-- One program does what the parties `t i` do until they give up, with the same random bits, and it does this in
polynomial time. What it does afterward is not said. -/
@[expose] def Pursues (t : ∀ i, Process (S i) (Option (α i))) : Prop :=
  ∃ (w : ∀ i, Text (S i) (α i)) (ok : Γ.ι → AllowedAnswers markSig),
    Runs Γ (fun i => (ans i).add (ok i)) w ∧ ∀ i, (cut (ok i) (w i)).Chases (ans i) (t i)

theorem Pursues.mono {t u : ∀ i, Process (S i) (Option (α i))} (h : Pursues Γ ans u)
    (le : ∀ i, (u i).Chases (ans i) (t i)) : Pursues Γ ans t :=
  have ⟨w, ok, runs, outlasts⟩ := h
  ⟨w, ok, runs, fun i => (outlasts i).trans (le i)⟩

/-- Parties that never give up are carried out. -/
theorem Pursues.exists_runs {t : ∀ i, Process (S i) (Option (α i))} (h : Pursues Γ ans t)
    (ends : ∀ i, ¬(t i).CanReturn (ans i) none) : ∃ w : ∀ i, Text (S i) (α i), Runs Γ (fun i => (ans i).add ⊤) w ∧
      ∀ i, ((w i).party.bind fun a => .ret (some a)).Near (ans i) 0 (t i) := by
  obtain ⟨w, ok, runs, outlasts⟩ := h
  refine ⟨w, runs.anti_asked ?_, fun i => ((party_outlasts_cut _).trans (outlasts i).toOutlasts).near (ends i)⟩
  rintro i (q | v) asked a allowed
  exacts [allowed, ok_of_asked (fun out => ends i (((outlasts i).near (ends i)).out _ out)) asked]

/-- A loop without a clock: as `Runs.iter`, but `n` is not computed. -/
theorem Pursues.attempt [∀ i, Nonempty (α i)] {b : ∀ i, ℕ → σ i → Process (S i) (σ i ⊕ α i)} {s : ∀ i, σ i}
    {n : Γ.ι → ℕ} (I : ∀ i, ℕ → σ i → Prop) (hn : PBd Γ n) (hs : Poly Γ s) (h₀ : ∀ i, I i 0 (s i))
    (hI : ∀ i j x, j < n i → I i j x → ∀ y, (b i j x).CanReturn (ans i) (.inl y) → I i (j + 1) y)
    (small : Small Γ σ fun i x => ∃ j ≤ n i, I i j x)
    (hb : Runs (Γ.ext (fun i => UnaryNumber × σ i) fun i p => p.1.n < n i ∧ I i p.1.n p.2) (fun p => ans p.1)
      fun p => b p.1 p.2.1.1.n p.2.1.2) : Pursues Γ ans fun i => attempt (b i) (n i) 0 (s i) := by
  let J i left (p : UnaryNumber × σ i) := p.1.n + left = n i + 1 ∧ p.1.n ≤ n i ∧ I i p.1.n p.2
  let Δ := Γ.ext (fun i => UnaryNumber × σ i) fun i p => ∃ left ≤ n i + 1, J i left p
  let ok i : AllowedAnswers markSig := fun v _ => v.size ≤ n i + 0
  have early {i j u} (allowed : ok i (enc (UnaryNumber.mk j)) u) : j < n i := (size_ofUnary j).ge.trans allowed
  have number : Poly Δ fun p => p.2.1.1 := Poly.var.fst
  have record : Runs Δ (fun p => (ans p.1).add (ok p.1)) fun p => query (S := S p.1 ⊞ markSig) (.inr (enc p.2.1.1)) :=
    .query ((PolyT.const (nil ⫶ nil)).cons number) .unit
  let Λ := Δ.ext (fun _ => Unit) fun p _ => p.2.1.1.n < n p.1
  have allowed : Λ.Le (Γ.ext (fun i => UnaryNumber × σ i) fun i p => p.1.n < n i ∧ I i p.1.n p.2)
      fun p => ⟨p.1.1, p.1.2.1, p.2.2, p.1.2.2.elim fun _ h => h.2.2.2⟩ := Ctx.Le.refl.ext.ext.cut Poly.var.weaken _
  have round : Runs Δ (fun p => (ans p.1).add (ok p.1)) fun p => announced (b p.1) p.2.1 :=
    record.bind (fun _ _ out => early (out_query.1 out)) (Runs.map (Γ := Λ)
      (f := fun p r => r.map (UnaryNumber.mk (p.1.2.1.1.n + 1), ·) (·)) (.inl (hb.le allowed))
      (Poly.var.sum_map (number.weaken.weaken.weaken.un_succ.mk .var) .var)) fun _ _ _ => rfl
  have unary : Small Γ (fun _ => UnaryNumber) fun i j => j.n ≤ n i :=
    .of_le (hn.add (.const 1)) fun _ j hj => (size_ofUnary _).trans_le (Nat.succ_le_succ hj)
  refine ⟨_, ok, Runs.untilDone (b := fun i => announced (b i)) (d := fun _ => Classical.ofNonempty) J
    (hn.add (.const 1)) ((Poly.const _).mk hs) (fun i => ⟨zero_add _, zero_le, h₀ i⟩) (fun _ _ _ => by omega) ?_
    ((unary.prod small).mono fun i p ⟨_, _, _, le, inv⟩ => ⟨le, _, le, inv⟩) round, fun i => cut_untilDone ▸ .refl⟩
  rintro i left ⟨⟨j⟩, x⟩ ⟨count, -, inv⟩ y out
  obtain ⟨_, allowed, rest⟩ := out_bind.1 out
  obtain ⟨x' | _, moved, ⟨⟩⟩ := out_bind.1 rest
  have early := early (out_query.1 allowed)
  exact ⟨by dsimp only at count ⊢; omega, early,
    hI i j x early inv x' ((out_of_subst (ans' := (ans i).add (ok i)) moved).mono fun _ _ => out_query.1)⟩

end QL.Cryptography
