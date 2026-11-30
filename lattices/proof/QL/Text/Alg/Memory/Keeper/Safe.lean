/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Keeper.Runs

/-! # Executions in which every operation finds its condition -/

public section

open scoped ENNReal

namespace QL.Keeper

open Alg

variable {S S' D D₀ : Interface} {σ σ₀ ω ω' α : Type} {δ : Keeper D σ} {δ₀ : Keeper D₀ σ₀}
  {pre pre' : D.Query → σ → Prop} {pre₀ : D₀.Query → σ₀ → Prop} {E : FnT S ω} {ans : AllowedAnswers S} {x : ℝ≥0∞}

/-- In every execution from the state `s` with answers in `ans`, each operation finds `pre`. -/
@[expose] def Safe (δ : Keeper D σ) (pre : D.Query → σ → Prop) (ans : AllowedAnswers S) :
    {α : Type} → Alg (S ⊞ D) α → σ → Prop
  | _, .pure _, _ => True
  | _, .note _, _ => True
  | _, .ask q, s => ∀ q', q = .inr q' → pre q' s
  | _, .bind t k, s => Safe δ pre ans t s ∧ ∀ r, (t.withState δ s).Out ans r → Safe δ pre ans (k r.1) r.2
  | _, .loop b y, s => ∀ p, Reach ans (δ.round b) (y, s) p → Safe δ pre ans (b p.1) p.2

variable {t : Alg (S ⊞ D) α} {s : σ}

theorem Safe.mono (safe : δ.Safe pre ans t s) (h : ∀ q s, pre q s → pre' q s) :
    δ.Safe pre' ans t s := by
  induction t generalizing s with
  | pure | note => trivial
  | ask => exact fun q e => h q s (safe q e)
  | bind _ _ ih ih' => exact ⟨ih safe.1, fun r o => ih' _ (safe.2 r o)⟩
  | loop _ _ ih => exact fun p reach => ih _ (safe p reach)

theorem Safe.inl (t : Alg S α) : δ.Safe pre ans t.inl s := by
  induction t generalizing s with
  | pure | note => trivial
  | ask => exact nofun
  | bind _ _ ih ih' => exact ⟨ih, fun _ _ => ih' _⟩
  | loop _ _ ih => exact fun _ _ => ih _

theorem Runs.safe {a s' n} (run : δ.Runs pre t s a s' n) : δ.Safe pre ans t s := by
  induction run with
  | pure | note => trivial
  | ask p => rintro _ ⟨⟩; exact p
  | bind first _ ih ih' => exact ⟨ih, fun r o => first.always_withState.sure _ r o ▸ ih'⟩
  | last first ih =>
    intro p reach
    rcases reach.cases_head with rfl | ⟨_, ⟨_, o, e⟩, -⟩
    exacts [ih, nomatch first.always_withState.sure _ _ o ▸ e]
  | more first _ ih ih' =>
    intro p reach
    rcases reach.cases_head with rfl | ⟨_, ⟨_, o, e⟩, reach⟩
    · exact ih
    · rw [first.always_withState.sure _ _ o] at e
      exact ih' p (Sum.inl.inj e ▸ reach)

theorem Safe.out {ans' : AllowedAnswers D} (fits : ∀ q s, pre q s → ans' q (δ q s).1)
    (safe : δ.Safe pre ans t s) {r} (o : (t.withState δ s).Out ans r) :
    t.Out (ans.add ans') r.1 := by
  induction t generalizing s with
  | pure => exact o ▸ rfl
  | note => rfl
  | ask q =>
    cases q <;> obtain ⟨_, o, rfl⟩ := o
    exacts [o, fits _ _ (safe _ rfl)]
  | bind t k ih ih' => exact have ⟨p, o, o'⟩ := o; ⟨_, ih safe.1 o, ih' _ (safe.2 p o) o'⟩
  | loop b y ih =>
    obtain ⟨p, reach, ⟨_ | _, _⟩, o, ⟨⟩⟩ := o
    refine ⟨p.1, ?_, ih _ (safe p reach) o⟩
    clear o
    induction reach with
    | refl => exact .refl
    | tail before next way =>
      obtain ⟨⟨_ | _, _⟩, o, ⟨⟩⟩ := next
      exact way.tail (ih _ (safe _ before) o)

/-- The calls are carried out by safe texts `g`. The new text is safe, and it ends in a state that stands for an end of
the old one. -/
theorem Safe.subst_out {R : σ₀ → σ → Prop} {s₀ : σ₀} {ans' : AllowedAnswers S'}
    {g : ∀ q : (S ⊞ D).Query, Alg (S' ⊞ D₀) ((S ⊞ D).Answer q)}
    (calls : ∀ q s₀ s, R s₀ s → δ.Safe pre ans (ask q) s → δ₀.Safe pre₀ ans' (g q) s₀ ∧
      ∀ r, ((g q).withState δ₀ s₀).Out ans' r → ∃ s', ((ask q).withState δ s).Out ans (r.1, s') ∧ R r.2 s')
    (safe : δ.Safe pre ans t s) (rel : R s₀ s) :
    δ₀.Safe pre₀ ans' (t.subst g) s₀ ∧ ∀ r, ((t.subst g).withState δ₀ s₀).Out ans' r →
      ∃ s', (t.withState δ s).Out ans (r.1, s') ∧ R r.2 s' := by
  induction t generalizing s s₀ with
  | pure => exact ⟨trivial, fun _ o => o ▸ ⟨s, rfl, rel⟩⟩
  | note => exact ⟨trivial, fun _ ⟨_, _, o⟩ => o ▸ ⟨s, ⟨_, rfl, rfl⟩, rel⟩⟩
  | ask q => exact calls q s₀ s rel safe
  | bind t k ih ih' =>
    obtain ⟨first, out⟩ := ih safe.1 rel
    refine ⟨⟨first, fun r o => ?_⟩, fun r' ⟨r, o, o'⟩ => ?_⟩ <;> obtain ⟨s', old, rel'⟩ := out r o
    · exact (ih' _ (safe.2 _ old) rel').1
    · exact ((ih' _ (safe.2 _ old) rel').2 r' o').imp fun _ e => ⟨⟨_, old, e.1⟩, e.2⟩
  | loop b y ih =>
    have way (p) (reach : Reach ans' (δ₀.round fun y => (b y).subst g) (y, s₀) p) :
        ∃ s', Reach ans (δ.round b) (y, s) (p.1, s') ∧ R p.2 s' := by
      induction reach with
      | refl => exact ⟨s, .refl, rel⟩
      | tail _ next way =>
        obtain ⟨s', old, rel'⟩ := way
        obtain ⟨⟨_ | _, _⟩, o, ⟨⟩⟩ := next
        obtain ⟨_, next, rel''⟩ := (ih _ (safe _ old) rel').2 _ o
        exact ⟨_, old.tail ⟨_, next, rfl⟩, rel''⟩
    refine ⟨fun p reach => ?_, ?_⟩
    · obtain ⟨s', old, rel'⟩ := way p reach
      exact (ih _ (safe _ old) rel').1
    · rintro r ⟨p, reach, ⟨_ | _, _⟩, o, ⟨⟩⟩
      obtain ⟨s', old, rel'⟩ := way p reach
      obtain ⟨_, last, rel''⟩ := (ih _ (safe _ old) rel').2 _ o
      exact ⟨_, ⟨_, old, _, last, rfl⟩, rel''⟩

/-- Two valuations of the calls, compared along the executions; `ρ s` relates their states when the structure is in
`s`. -/
theorem Safe.wp_le {m : Marking (ω → ℝ≥0∞)} {m' : Marking (ω' → ℝ≥0∞)} {F : FnT (S ⊞ D) ω} {F' : FnT (S ⊞ D) ω'}
    {τ τ' : ℝ≥0∞} {ρ : σ → ω → ω' → Prop} (marks : ∀ s, m.Rel m' (ρ s)) (good : F'.Good ⊤)
    (hτ : τ ≤ τ') (call : ∀ q s f f', (∀ a, ans q a → ∀ μ μ', ρ s μ μ' → f a μ ≤ f' a μ') →
      ∀ μ μ', ρ s μ μ' → F (.inl q) f μ ≤ F' (.inl q) f' μ')
    (op : ∀ q s f f', pre q s → (∀ μ μ', ρ (δ q s).2 μ μ' → f (δ q s).1 μ ≤ f' (δ q s).1 μ') →
      ∀ μ μ', ρ s μ μ' → F (.inr q) f μ ≤ F' (.inr q) f' μ')
    (safe : δ.Safe pre ans t s) {f f'}
    (last : ∀ r, (t.withState δ s).Out ans r → ∀ μ μ', ρ r.2 μ μ' → f r.1 μ ≤ f' r.1 μ') {μ μ'} (rel : ρ s μ μ') :
    t.wp F τ f μ ≤ t.wp F' τ' f' μ' := by
  induction t generalizing s μ μ' with
  | pure => exact last _ rfl _ _ rel
  | note v => exact marks s v _ _ (last ((), s) ⟨_, rfl, rfl⟩) _ _ rel
  | ask q =>
    cases q with
    | inl q => exact call q s _ _ (fun a ha => last (a, s) ⟨a, ha, rfl⟩) _ _ rel
    | inr q => exact op q s _ _ (safe q rfl) (last _ ⟨(), out_tick, rfl⟩) _ _ rel
  | bind t k ih ih' => exact ih safe.1 (fun r o _ _ => ih' _ (safe.2 r o) fun r' o' => last r' ⟨r, o, o'⟩) rel
  | loop b y ih =>
    refine wp_loop_le_loop good hτ (fun z ν z' ν' => z = z' ∧ ∃ s', Reach ans (δ.round b) (y, s) (z, s') ∧ ρ s' ν ν')
      ?_ ⟨rfl, s, .refl, rel⟩
    rintro z _ _ _ g g' ⟨rfl, s', reach, rel'⟩ le
    refine ih z (safe _ reach) ?_ rel'
    rintro ⟨z' | a, s''⟩ o ξ ξ' rel''
    exacts [le _ _ _ _ ⟨rfl, s'', reach.tail ⟨_, o, rfl⟩, rel''⟩, last (a, s'') ⟨_, reach, _, o, rfl⟩ _ _ rel'']

attribute [local instance] Marking.beside in
/-- A safe text loses nothing by the condition on the operations. -/
theorem Safe.wp_fnOn {m : Marking (ω → ℝ≥0∞)} (safe : δ.Safe pre ans t s) (hE : E.Good ans) (f μ) :
    t.wp ((δ.fnOn pre E).price x) x f (s, μ) ≤ t.wp ((δ.fn E).price x) x f (s, μ) := by
  refine safe.wp_le (ρ := fun s μ μ' => μ = μ' ∧ μ.1 = s) ?_ ((good_top hE.top).price x) le_rfl ?_ ?_ ?_ ⟨rfl, rfl⟩
  · rintro _ v x x' le μ _ ⟨rfl, rfl⟩
    exact Marking.mono_apply v (fun ν => le (μ.1, ν) _ ⟨rfl, rfl⟩) μ.2
  · rintro q _ f f' le μ _ ⟨rfl, rfl⟩
    exact add_le_add_right (hE.mono_apply q (fun a ha ν => le a ha (μ.1, ν) _ ⟨rfl, rfl⟩) _) x
  · rintro q _ f f' p le μ _ ⟨rfl, rfl⟩
    exact add_le_add_right ((iInf_le _ p).trans ((le _ _ ⟨rfl, rfl⟩).trans_eq (fn_inr ..).symm)) x
  · rintro _ _ _ _ ⟨rfl, -⟩
    exact le_rfl

end QL.Keeper
