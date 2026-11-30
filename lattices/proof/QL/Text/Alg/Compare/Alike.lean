/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Compare.Refines
public import QL.Text.Alg.Cost.Total

/-! # Texts with the same executions -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α β γ σ τ : Type}

/-- The same costs and the same outputs if a round costs `x`, for all oracles with answers in `ans`. -/
@[expose] def Alike (x : ℝ≥0∞) (ans : AllowedAnswers S) (u t : Alg S α) : Prop :=
  ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (E : FnT S ω) f m, E.Good ans → u.wp E x f m = t.wp E x f m

/-- The same at every price of a round. -/
@[expose] def Same (ans : AllowedAnswers S) (u t : Alg S α) : Prop := ∀ x, Alike x ans u t

/-- `u` is `t` but for the number of rounds. -/
abbrev Mimics (ans : AllowedAnswers S) (u t : Alg S α) : Prop := Alike 0 ans u t

variable {ans : AllowedAnswers S} {t u v : Alg S α} {k k' : α → Alg S β} {a : α} {q : S.Query} {n m : ℕ} {s : σ}
  {L : Laws S}

namespace Alike

variable {x : ℝ≥0∞}

theorem refl : Alike x ans t t := fun _ _ _ _ _ _ => rfl

theorem anti {ans'} (h : Alike x ans u t) (le : ∀ q a, ans' q a → ans q a) : Alike x ans' u t :=
  fun ω _ E f m hE => h ω _ E f m (hE.mono le)

theorem symm (h : Alike x ans u t) : Alike x ans t u := fun ω _ E f m hE => (h ω _ E f m hE).symm

theorem trans (h : Alike x ans u t) (h' : Alike x ans t v) : Alike x ans u v := fun ω _ E f m hE =>
  (h ω _ E f m hE).trans (h' ω _ E f m hE)

theorem wp (h : Alike x ans u t) {E : Fn S} (hE : E.Good ans) (f) : u.wp E x f = t.wp E x f :=
  (wp_toT E fun a _ => f a).symm.trans ((h _ _ _ _ () hE.toT).trans (wp_toT E _))

private theorem out_of_out (h : Mimics ans u t) : u.Sure ans (t.Out ans) :=
  Sure.of_wp_le (fun _ => id) fun f => (h.wp (good_on ..) f).le

private theorem asked_of_asked (h : Mimics ans u t) : u.Asks ans (t.Asked ans) :=
  Asks.of_wp_le (fun _ => id) fun _ => (h.wp (good_on ..) _).le

theorem out (h : Mimics ans u t) : u.Out ans a ↔ t.Out ans a := ⟨h.out_of_out a, h.symm.out_of_out a⟩

theorem asked (h : Mimics ans u t) : u.Asked ans q ↔ t.Asked ans q := ⟨h.asked_of_asked q, h.symm.asked_of_asked q⟩

theorem sure {P} (h : Mimics ans u t) (ht : t.Sure ans P) : u.Sure ans P := fun a o => ht a (h.out.1 o)

theorem asks {ok} (h : Mimics ans u t) (ht : t.Asks ans ok) : u.Asks ans ok := fun a o => ht a (h.asked.1 o)

theorem bind (h : Alike x ans u t) (h' : ∀ a, t.Out ans a → Alike x ans (k a) (k' a)) :
    Alike x ans (u.bind k) (t.bind k') :=
  fun ω _ E f m hE => (h _ _ _ _ _ hE).trans (congrFun (wp_congr hE fun a o => funext fun m => h' a o ω _ E f m hE) m)

/-- Round by round. -/
theorem loop {b : σ → Alg S (σ ⊕ α)} {b' : τ → Alg S (τ ⊕ β)} (χ : σ → τ) (φ : α → β)
    (h : ∀ s', Reach ans b s s' → Alike x ans (b' (χ s')) ((b s').bind fun r => .pure (r.map χ φ))) :
    Alike x ans (.loop b' (χ s)) ((Alg.loop b s).bind fun a => .pure (φ a)) := by
  intro ω _ E f m hE
  refine le_antisymm
    (wp_loop_le_loop hE le_rfl (fun z ν y ν' => Reach ans b s y ∧ z = χ y ∧ ν = ν') ?_ ⟨.refl, rfl, rfl⟩)
    (wp_loop_le_loop hE le_rfl (fun y ν z ν' => Reach ans b s y ∧ z = χ y ∧ ν = ν') ?_ ⟨.refl, rfl, rfl⟩)
  all_goals
    rintro _ ν _ _ g g' ⟨r, rfl, rfl⟩ le
    rw [h _ r ω _ E _ ν hE, wp_bind]
    refine wp_mono_apply hE ?_ ν
    rintro (y | y) o ξ
    exacts [le _ _ _ _ ⟨r.tail o, rfl, rfl⟩, le_rfl]

theorem after (h : Mimics ans u t) : Mimics ans (after n u) t := fun ω _ E f μ hE => by
  simpa [wp_after_apply] using h ω _ E f μ hE

theorem ticks (h : Mimics ans u t) : Mimics ans ((ticks n).bind fun _ => u) t := fun ω _ E f μ hE => by
  simpa [wp_ticks] using h ω _ E f μ hE

theorem tick : Mimics ans (tick.bind fun _ => t) t := fun _ _ _ _ _ _ => by simp [wp_tick]

/-- Round by round, with the same outputs. -/
theorem loop_id {b : σ → Alg S (σ ⊕ α)} {b' : τ → Alg S (τ ⊕ α)} (χ : σ → τ)
    (h : ∀ s', Reach ans b s s' → Alike x ans (b' (χ s')) ((b s').bind fun r => .pure (r.map χ id))) :
    Alike x ans (.loop b' (χ s)) (.loop b s) := (loop χ id h).trans fun _ _ _ _ _ _ => rfl

theorem total (h : Mimics ans u t) (p) : u.total ans p = t.total ans p := h.wp (good_on ..) 0

theorem prob (h : Mimics ans u t) (supp : ∀ q a, L.ans q a → ans q a) (P) : u.prob L P = t.prob L P :=
  h.wp ((L.good 0).mono supp) _

/-- The rounds are counted apart. -/
theorem wp_le (h : Mimics ⊤ u t) (p y f) : u.wp (L.fn p) y f ≤ y * u.wp (L.fn 0) 1 0 + t.wp (L.fn p) 0 f := by
  have split := wp_add (t := u) (f := 0) (g := f) (L.good p) (add_zero y).ge
    fun q f g => by simpa using Laws.fn_add (L := L) (p := 0) (p' := p) (f := f) (g := g)
  rw [zero_add] at split
  exact split.trans (add_le_add (wp_price_le_mul (mul_one y).ge fun _ _ => zero_le) (h.wp (L.good p).top f).le)

variable {ans' : AllowedAnswers S'} {u t : Alg S' α} {g g' : ∀ q, Alg S (S'.Answer q)}

private theorem subst_le (h : Alike x ans' u t) (sure : ∀ q, t.Asked ans' q → (g' q).Sure ans (ans' q))
    (calls : ∀ q, t.Asked ans' q → Alike x ans (g q) (g' q))
    {ω} {_ : Marking (ω → ℝ≥0∞)} {E : FnT S ω} (hE : E.Good ans) (f μ) :
    (u.subst g).wp E x f μ ≤ (t.subst g').wp E x f μ := by
  let F : FnT S' ω := fun q f μ => ⨅ _ : t.Asked ans' q, (g' q).wp E x f μ
  have good : F.Good ans' := .of_ok fun q o _ _ _ e => wp_le_add_apply hE fun a out => e a (sure q o a out)
  rw [wp_subst, wp_subst]
  calc u.wp (fun q => (g q).wp E x) x f μ ≤ u.wp F x f μ :=
        wp_mono_fn good le_rfl (fun q _ f μ => le_iInf fun o => (calls q o ω _ E f μ hE).le) μ
    _ = t.wp F x f μ := h ω _ F f μ good
    _ ≤ t.wp (fun q => (g' q).wp E x) x f μ :=
        wp_mono_fn (hE.subst g') le_rfl (fun q o _ _ => iInf_le _ ((mono_of_asked sure).2 q o)) μ

/-- The calls are replaced by texts that are alike. -/
theorem subst (h : Mimics ans' u t) (sure : ∀ q, t.Asked ans' q → (g' q).Sure ans (ans' q))
    (calls : ∀ q, t.Asked ans' q → Mimics ans (g q) (g' q)) : Mimics ans (u.subst g) (t.subst g') :=
  fun _ _ _ f μ hE => (subst_le h sure calls hE f μ).antisymm
    (subst_le h.symm (fun q o => (calls q (h.asked.1 o)).sure (sure q (h.asked.1 o)))
      (fun q o => (calls q (h.asked.1 o)).symm) hE f μ)

end Alike

namespace Same

theorem refl : Same ans t t := fun _ _ _ _ _ _ _ => rfl

theorem symm (h : Same ans u t) : Same ans t u := fun x => (h x).symm

theorem trans (h : Same ans u t) (h' : Same ans t v) : Same ans u v := fun x => (h x).trans (h' x)

theorem out (h : Same ans u t) : u.Out ans a ↔ t.Out ans a := (h 0).out

theorem asked (h : Same ans u t) : u.Asked ans q ↔ t.Asked ans q := (h 0).asked

theorem wp (h : Same ans u t) {E : Fn S} (hE : E.Good ans) (x f) : u.wp E x f = t.wp E x f := (h x).wp hE f

theorem refines (h : Same ans u t) : Refines ans 1 u t fun a => a := .of_le fun ω _ E x f m hE => (h x ω _ E f m hE).le

theorem bind (h : Same ans u t) (h' : ∀ a, t.Out ans a → Same ans (k a) (k' a)) :
    Same ans (u.bind k) (t.bind k') := fun x => (h x).bind fun a o => h' a o x

theorem after (h : Same ans u t) : Same ans (after n u) (after n t) := refl.bind fun _ _ => h

theorem bind_pure : Same ans (t.bind .pure) t := fun _ _ _ _ _ _ _ => rfl

theorem pure_bind : Same ans ((Alg.pure a).bind k) (k a) := fun _ _ _ _ _ _ _ => rfl

theorem assoc {l : β → Alg S γ} : Same ans ((t.bind k).bind l) (t.bind fun a => (k a).bind l) :=
  fun _ _ _ _ _ _ _ => rfl

theorem charge_bind : Same ans ((charge n a).bind k) (.after n (k a)) := fun _ _ _ _ _ _ _ => rfl

theorem after_bind : Same ans ((Alg.after n t).bind k) (.after n (t.bind k)) := fun _ _ _ _ _ _ _ => rfl

theorem after_after : Same ans (.after n (.after m t)) (.after (n + m + 1) t) := by
  intro _ _ _ _ _ _ _
  simp only [wp_after_apply]
  push_cast
  ring

/-- Round by round. -/
theorem loop {b : σ → Alg S (σ ⊕ α)} {b' : τ → Alg S (τ ⊕ β)} (χ : σ → τ) (φ : α → β)
    (h : ∀ s', Reach ans b s s' → Same ans (b' (χ s')) ((b s').bind fun r => .pure (r.map χ φ))) :
    Same ans (.loop b' (χ s)) ((Alg.loop b s).bind fun a => .pure (φ a)) :=
  fun x => .loop χ φ fun s' r => h s' r x

/-- Round by round, with the same outputs. -/
theorem loop_id {b : σ → Alg S (σ ⊕ α)} {b' : τ → Alg S (τ ⊕ α)} (χ : σ → τ)
    (h : ∀ s', Reach ans b s s' → Same ans (b' (χ s')) ((b s').bind fun r => .pure (r.map χ id))) :
    Same ans (.loop b' (χ s)) (.loop b s) := (loop χ id h).trans bind_pure

end Same

end QL.Alg
