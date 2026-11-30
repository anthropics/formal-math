/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Keeper.Safe
public import QL.Text.Alg.Compare.Alike

/-! # The operations of one structure are carried out over another -/

public section

open scoped ENNReal

namespace QL.Keeper

open Alg

variable {S D D₀ : Interface} {σ σ₀ ω α : Type} {δ : Keeper D σ} {δ₀ : Keeper D₀ σ₀}
  {pre pre' : D.Query → σ → Prop} {pre₀ : D₀.Query → σ₀ → Prop} {E : FnT S ω} {ans : AllowedAnswers S} {x : ℝ≥0∞}

/-- The operations are carried out by the texts `h`; the other calls stay. -/
@[expose] def carry (h : ∀ q : D.Query, Alg (S ⊞ D₀) (D.Answer q)) :
    ∀ q : (S ⊞ D).Query, Alg (S ⊞ D₀) ((S ⊞ D).Answer q)
  | .inl q => ask (S := S ⊞ D₀) (.inl q)
  | .inr q => h q

theorem unmarked_carry {h : ∀ q : D.Query, Alg (S ⊞ D₀) (D.Answer q)} (plain : ∀ q, (h q).Unmarked) :
    ∀ q, (carry h q).Unmarked
  | .inl _ => trivial
  | .inr q => plain q

/-- On states related by `R`, the texts `h` over `δ₀` do what `δ` does, in at most `k` operations and rounds. -/
@[expose] def Carried (δ : Keeper D σ) (pre : D.Query → σ → Prop) (δ₀ : Keeper D₀ σ₀) (pre₀ : D₀.Query → σ₀ → Prop)
    (h : ∀ q : D.Query, Alg (S ⊞ D₀) (D.Answer q)) (R : σ₀ → σ → Prop) (k : ℕ) : Prop :=
  ∀ q s₀ s, R s₀ s → pre q s → ∃ s₀', δ₀.Runs pre₀ (h q) s₀ (δ q s).1 s₀' k ∧ R s₀' (δ q s).2

variable {h : ∀ q : D.Query, Alg (S ⊞ D₀) (D.Answer q)} {R : σ₀ → σ → Prop} {k : ℕ}

section
attribute [local instance] Marking.beside

theorem Carried.wp_le {m : Marking (ω → ℝ≥0∞)} (H : δ.Carried pre δ₀ pre₀ h R k) (plain : ∀ q, (h q).Unmarked)
    (hE : E.Good ⊤) (t : Alg (S ⊞ D) α) {f₀ : α → σ₀ × ω → ℝ≥0∞} {f : α → σ × ω → ℝ≥0∞}
    (hf : ∀ a s₀ s μ, R s₀ s → f₀ a (s₀, μ) ≤ f a (s, μ)) {s₀ s} (rel : R s₀ s) (μ) :
    (t.subst (carry h)).wp ((δ₀.fnOn pre₀ E).price x) x f₀ (s₀, μ) ≤
      t.wp ((δ.fnOn pre E).price ((k + 1) * x)) ((k + 1) * x) f (s, μ) := by
  have more : x ≤ (k + 1) * x := le_mul_of_one_le_left' le_add_self
  refine wp_subst_marked Marking.rel_beside ((good_top hE).price _) more ?_
    (by rintro a - ⟨s₀, μ⟩ ⟨s, _⟩ ⟨rel, rfl⟩; exact hf a _ _ _ rel) ⟨rel, rfl⟩
  rintro (q | q) - g₀ g le ⟨s₀, μ⟩ ⟨s, _⟩ ⟨rel, rfl⟩
  · exact add_le_add more (hE.mono_apply q (fun a _ ν => le a trivial (s₀, ν) (s, ν) ⟨rel, rfl⟩) _)
  · simp only [Fn.price_apply, fnOn, ENNReal.add_iInf]
    refine le_iInf fun p => ?_
    obtain ⟨s₀', run, rel'⟩ := H q _ s rel p
    exact (congrFun ((plain q).wp_eq _) _).trans_le ((run.wp_le hE g₀ _).trans
      (add_le_add (mul_le_mul_left le_self_add x) (le _ trivial _ _ ⟨rel', rfl⟩)))

end

/-- A run over `δ` becomes a run over `δ₀`. -/
theorem Carried.runs (H : δ.Carried pre δ₀ pre₀ h R k) {t : Alg (S ⊞ D) α} {s s' a n s₀} (run : δ.Runs pre t s a s' n)
    (rel : R s₀ s) : ∃ s₀', δ₀.Runs pre₀ (t.subst (carry h)) s₀ a s₀' (n * (k + 1)) ∧ R s₀' s' := by
  induction run generalizing s₀ with
  | pure => exact ⟨_, .pure, rel⟩
  | note => exact ⟨_, .note, rel⟩
  | ask p => exact (H _ _ _ rel p).imp fun _ r => ⟨r.1.le (by rw [Nat.add_mul]; omega), r.2⟩
  | bind _ _ ih ih' =>
    obtain ⟨_, first, rel'⟩ := ih rel
    exact (ih' rel').imp fun _ r => ⟨(first.bind r.1).le (Nat.add_mul ..).ge, r.2⟩
  | last _ ih => exact (ih rel).imp fun _ r => ⟨r.1.last.le (by rw [Nat.add_mul]; omega), r.2⟩
  | more _ _ ih ih' =>
    obtain ⟨_, first, rel'⟩ := ih rel
    exact (ih' rel').imp fun _ r => ⟨(first.more r.1).le (by simp only [Nat.add_mul]; omega), r.2⟩

/-- If each operation is carried out by one operation, on the image of the state, the number of steps stays. -/
theorem Runs.carry {φ : σ → σ₀} {t : Alg (S ⊞ D) α} {s s' a n} (run : δ.Runs pre t s a s' n)
    (op : ∀ q s n, pre q s → δ₀.Runs pre₀ (h q) (φ s) (δ q s).1 (φ (δ q s).2) (n + 1)) :
    δ₀.Runs pre₀ (t.subst (carry h)) (φ s) a (φ s') n := by
  induction run with
  | pure => exact .pure
  | note => exact .note
  | ask p => exact op _ _ _ p
  | bind _ _ ih ih' => exact ih.bind ih'
  | last _ ih => exact ih.last
  | more _ _ ih ih' => exact ih.more ih'

theorem Carried.mono {k' : ℕ} (H : δ.Carried pre δ₀ pre₀ h R k)
    (e : ∀ q s, pre' q s → pre q s) (le : k ≤ k') : δ.Carried pre' δ₀ pre₀ h R k' :=
  fun q s₀ s rel p => (H q s₀ s rel (e q s p)).imp fun _ r => ⟨r.1.le le, r.2⟩

theorem Carried.refl : δ.Carried pre δ pre (fun q => ask (S := S ⊞ D) (.inr q)) Eq 1 := by
  rintro q s _ rfl p
  exact ⟨_, .ask (n := 0) p, rfl⟩

theorem Carried.trans {D₁ : Interface} {σ₁ : Type} {δ₁ : Keeper D₁ σ₁} {pre₁ h' R' k'} (H : δ.Carried pre δ₀ pre₀ h R k)
    (H' : δ₀.Carried pre₀ δ₁ pre₁ h' R' k') :
    δ.Carried pre δ₁ pre₁ (fun q => (h q).subst (carry h')) (Relation.Comp R' R) (k * (k' + 1)) := by
  rintro q s₁ s ⟨s₀, rel', rel⟩ p
  obtain ⟨s₀', run, next⟩ := H q s₀ s rel p
  exact (H'.runs run rel').imp fun _ r => ⟨r.1, s₀', r.2, next⟩

/-! ## What is asked and what is kept -/

theorem sure_carry {ans₀ : AllowedAnswers D₀}
    {ansD : AllowedAnswers D} {t : Alg (S ⊞ D) α} {h : ∀ q : D.Query, Alg (S ⊞ D₀) (D.Answer q)}
    (sure : ∀ q, t.Asked (ans.add ansD) (.inr q) → (h q).Sure (ans.add ans₀) (ansD q)) :
    ∀ q, t.Asked (ans.add ansD) q → (carry h q).Sure (ans.add ans₀) (ans.add ansD q)
  | .inl _, _ => fun _ => id
  | .inr q, o => sure q o

section
variable {t : Alg (S ⊞ D) α} {s : σ} {s₀ : σ₀}

theorem Carried.safe_out (H : δ.Carried pre δ₀ pre₀ h R k) (safe : δ.Safe pre ans t s) (rel : R s₀ s) :
    δ₀.Safe pre₀ ans (t.subst (carry h)) s₀ ∧ ∀ r, ((t.subst (carry h)).withState δ₀ s₀).Out ans r →
      ∃ s', (t.withState δ s).Out ans (r.1, s') ∧ R r.2 s' := by
  refine safe.subst_out ?_ rel
  rintro (q | q) s₀ s rel safe
  · exact ⟨nofun, fun _ ⟨a, ha, o⟩ => o ▸ ⟨s, ⟨a, ha, rfl⟩, rel⟩⟩
  · obtain ⟨_, run, rel'⟩ := H q s₀ s rel (safe q rfl)
    exact ⟨run.safe, fun r o => run.always_withState.sure _ r o ▸ ⟨_, ⟨(), out_tick, rfl⟩, rel'⟩⟩

theorem Carried.safe (H : δ.Carried pre δ₀ pre₀ h R k) (safe : δ.Safe pre ans t s) (rel : R s₀ s) :
    δ₀.Safe pre₀ ans (t.subst (carry h)) s₀ := (H.safe_out safe rel).1

section
attribute [local instance] Marking.beside

variable {m : Marking (ω → ℝ≥0∞)} (H : δ.Carried pre δ₀ pre₀ h R k)

variable (plain : ∀ q, (h q).Unmarked) (safe : δ.Safe pre ans t s) (rel : R s₀ s)
include H plain safe rel

/-- The text over the other structure costs at most `k + 1` times as much and meets the conditions there. -/
theorem Carried.wp_keeping_le (hE : E.Good ans) (f : α → ω → ℝ≥0∞) (μ) :
    (t.subst (carry h)).wp ((δ₀.fnOn pre₀ E).price x) x (fun a ν => f a ν.2) (s₀, μ) ≤
      (t.keeping δ s).wp (E.price ((k + 1) * x)) ((k + 1) * x) f μ :=
  (H.wp_le plain hE.top t (f := fun a ν => f a ν.2) (fun _ _ _ _ _ => le_rfl) rel μ).trans
    ((safe.wp_fnOn hE ..).trans_eq (wp_keeping ..).symm)

theorem Carried.keeping_le (hE : E.Good ans) (f : α → ω → ℝ≥0∞) (μ) :
    ((t.subst (carry h)).keeping δ₀ s₀).wp (E.price x) x f μ ≤
      (t.keeping δ s).wp (E.price ((k + 1) * x)) ((k + 1) * x) f μ :=
  (wp_keeping ..).trans_le ((fn_le_fnOn hE.top ..).trans (H.wp_keeping_le plain safe rel hE f μ))

/-- Both texts mean the same. -/
theorem Carried.mimics : Mimics ans ((t.subst (carry h)).keeping δ₀ s₀) (t.keeping δ s) := fun ω _ E f μ hE => by
  rw [← E.price_zero]
  refine le_antisymm ((H.keeping_le plain safe rel hE f μ).trans_eq (by rw [mul_zero])) ?_
  have good := (good_top (δ := δ₀) (pre := ⊤) hE.top).price 0
  rw [wp_keeping, wp_keeping, wp_subst]
  refine safe.wp_le (ρ := fun s μ μ₀ => μ.1 = s ∧ R μ₀.1 s ∧ μ.2 = μ₀.2) ?_ (good.subst _).top le_rfl ?_ ?_ ?_
    ⟨rfl, rel, rfl⟩
  · rintro _ v x x₀ le ⟨s, ν⟩ ⟨s₀, _⟩ ⟨rfl, rel, rfl⟩
    exact Marking.mono_apply v (fun ξ => le (s, ξ) (s₀, ξ) ⟨rfl, rel, rfl⟩) ν
  · rintro q _ g g₀ le ⟨s, ν⟩ ⟨s₀, _⟩ ⟨rfl, rel, rfl⟩
    exact add_le_add_right (hE.mono_apply q (fun a ha ξ => le a ha (s, ξ) (s₀, ξ) ⟨rfl, rel, rfl⟩) _) 0
  · rintro q _ g g₀ p le ⟨s, ν⟩ ⟨s₀, _⟩ ⟨rfl, rel, rfl⟩
    obtain ⟨s₀', run, rel'⟩ := H q s₀ s rel p
    exact ((zero_add _).trans (fn_inr ..)).trans_le ((le _ (s₀', ν) ⟨rfl, rel', rfl⟩).trans
      ((run.le_wp hE.top g₀ ν).trans_eq (congrFun ((plain q).wp_eq _) _).symm))
  · rintro _ _ ⟨_, ν⟩ _ ⟨-, -, rfl⟩
    exact le_rfl

end

attribute [local instance] Marking.beside in
/-- The run with the structure is one of the executions of the text. -/
theorem Safe.events {ans' : AllowedAnswers D} {I : σ → Prop} (safe : δ.Safe pre ans t s)
    (keeps : ∀ q s, pre q s → I s → ans' q (δ q s).1 ∧ I (δ q s).2)
    (h₀ : I s) : (t.keeping δ s).events (.on ans) ≤ t.events (.on (ans.add ans')) := by
  let E := ((Laws.on ans).fn 0).toT
  have good : E.Good ans := (good_on ..).toT
  let pre' q s := pre q s ∧ I s
  have guarded : δ.Carried pre δ pre' (fun q => ask (S := S ⊞ D) (.inr q)) (fun s₀ s => s₀ = s ∧ I s) 1 := by
    rintro q _ s ⟨rfl, inv⟩ p
    exact ⟨_, .ask (n := 0) ⟨p, inv⟩, rfl, (keeps q _ p inv).2⟩
  have plain : carry (S := S) (fun q => ask (S := S ⊞ D) (.inr q)) = ask := funext (by rintro (_ | _) <;> rfl)
  have free := guarded.wp_keeping_le (x := 0) (m := .unseen) (fun _ => trivial) safe ⟨rfl, h₀⟩ good (fun _ _ => 0) ()
  rw [plain, subst_ask] at free
  have paid := @wp_price_split _ _ _ _ (.beside σ (m := .unseen)) _ 1 t (good_fnOn (δ := δ) (pre := pre') good
    fun q s p => (keeps q s p.1 p.2).1) 0 (fun _ _ => 0) (s, ())
  rw [(δ.fnOn pre' E).price_zero, mul_zero] at free
  have priced : (Laws.on ans).fn 1 = ((Laws.on ans).fn 0).price 1 := by simp [Laws.price_fn, Pi.one_def]
  calc (t.keeping δ s).events (.on ans) = (t.keeping δ s).wp (E.price 1) 1 (fun _ _ => 0) () := by
        rw [Alg.events, priced]
        exact (wp_toT _ fun _ _ => 0).symm
    _ ≤ t.wp ((δ.fnOn pre' E).price 1) 1 (fun _ _ => 0) (s, ()) := by
        refine (wp_keeping ..).trans_le
          (wp_mono_fn_apply ((good_top (δ := δ) (pre := pre') good.top).price 1) le_rfl ?_ _)
        rintro (q | q) - f μ
        · exact le_rfl
        · refine add_le_add_right ?_ _
          exact le_iInf fun _ => (fn_inr ..).le
    _ ≤ _ := by
        have zero : (t.keeping δ s).wp (E.price 0) 0 (fun _ _ => 0) () = 0 := by
          rw [E.price_zero]
          exact (wp_toT _ fun _ _ => 0).trans wp_zero
        rw [le_zero_iff.1 (free.trans_eq zero), add_zero] at paid
        simp only [Pi.zero_apply, zero_add] at paid
        exact paid

end

end QL.Keeper
