/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Laws
public import QL.Text.Alg.Semantics.Payoff
public import QL.Prob.Pmf.Mean

/-! # What a call is worth

A class of oracles enters by `E q f`, the supremum over the laws that the answer to `q` may have: "conditionally on the
history, for every oracle of the class" (P01 Definition 9.7). -/

public section

open scoped ENNReal

namespace QL

variable {S S' : Interface} {ω V : Type}

attribute [class] Fn.Good

/-- An oracle without a state. -/
@[expose] def Fn.toT (E : Fn S V) : Fn S (Unit → V) := fun q f _ => E q fun a => f a ()

/-- The oracles of both. -/
@[expose] def Fn.both (E : FnT S ω) (E' : FnT S' ω) : FnT (S ⊞ S') ω
  | .inl q => E q
  | .inr q => E' q

/-- The oracles whose answers have laws in `L`, a call on `q` costing `p q`. -/
@[expose] noncomputable def Laws.fn (L : Laws S) (p : S.Query → ℝ≥0∞) : Fn S :=
  fun q f => p q + ⨆ μ ∈ L q, ∑' a, μ a * f a

/-- The stateless oracle that answers `q` by an independent sample from `O q`. -/
@[expose] def Laws.one (O : ∀ q, PMF (S.Answer q)) : Laws S := fun q => {O q}

/-- The answers that such an oracle can give. -/
@[expose] def Laws.ans (L : Laws S) : AllowedAnswers S := fun q a => ∃ μ ∈ L q, μ a ≠ 0

section
variable [CompleteLattice V] [HAdd ℝ≥0∞ V V] {E : Fn S V} {ans ans' : AllowedAnswers S}

/-- No bound is claimed for calls on queries outside `ok`. -/
@[expose] noncomputable def Fn.restrict (E : Fn S V) (ok : S.Query → Prop) : Fn S V := fun q f => ⨅ _ : ok q, E q f

/-- Every call costs `c` more. -/
@[expose] noncomputable def Fn.price (E : Fn S V) (c : ℝ≥0∞) : Fn S V := fun q f => c + E q f

theorem Fn.Good.mono (h : E.Good ans) (h' : ∀ q a, ans q a → ans' q a) : E.Good ans' :=
  ⟨fun q f g c e => h.le q f g c fun a ha => e a (h' q a ha)⟩

theorem Fn.Good.toT (h : E.Good ans) : E.toT.Good ans := ⟨fun q _ _ c e _ => h.le q _ _ c fun a ha => e a ha ()⟩

theorem Fn.Good.top (h : E.Good ans) : E.Good ⊤ := h.mono fun _ _ _ => trivial

variable [Payoff V]

theorem Fn.price_zero (E : Fn S V) : E.price 0 = E := funext₂ fun _ _ => Payoff.zero_add _

theorem Fn.Good.le_of_le (h : E.Good ans) (q) {f g} (e : ∀ a, ans q a → f a ≤ g a) : E q f ≤ E q g :=
  (h.le q f g 0 fun a ha => (e a ha).trans (Payoff.zero_add _).ge).trans_eq (Payoff.zero_add _)

theorem Fn.Good.restrict (h : E.Good ans) (ok) : (E.restrict ok).Good ans :=
  ⟨fun q f g c e => by by_cases hq : ok q <;> simp [Fn.restrict, hq, h.le q f g c e, Payoff.add_top]⟩

/-- A call has a further price. -/
theorem Fn.Good.extra (h : E.Good ans) (c : S.Query → ℝ≥0∞) : Fn.Good (fun q g => c q + E q g) ans :=
  ⟨fun q f g x e => (Payoff.add_le_add_right (h.le q f g x e) _).trans_eq (Payoff.add_left_comm ..)⟩

theorem Fn.Good.price (h : E.Good ans) (x) : (E.price x).Good ans := h.extra fun _ => x

end

namespace Laws

variable {L : Laws S} {p p' : S.Query → ℝ≥0∞} {q : S.Query} {f g : S.Answer q → ℝ≥0∞} {x : ℝ≥0∞}

theorem fn_le (h : ∀ μ ∈ L q, ∑' a, μ a * f a ≤ x) : L.fn p q f ≤ p q + x := add_le_add_right (iSup₂_le h) _

theorem le_fn {μ} (h : μ ∈ L q) : p q + ∑' a, μ a * f a ≤ L.fn p q f :=
  add_le_add_right (le_iSup₂_of_le (f := fun (μ : PMF _) (_ : μ ∈ L q) => ∑' a, μ a * f a) μ h le_rfl) _

theorem good (L : Laws S) (p) : (L.fn p).Good L.ans := ⟨fun q f g c e => by
  refine (fn_le (x := c + ⨆ μ ∈ L q, ∑' a, μ a * g a) fun μ hμ => ?_).trans_eq (add_left_comm ..)
  exact (PMF.tsum_mul_le_add fun a h => e a ⟨μ, hμ, h⟩).trans (le_fn (p := fun _ => c) hμ)⟩

theorem fn_mono {L' : Laws S} (h : L q ⊆ L' q) (hp : p q ≤ p' q) : L.fn p q f ≤ L'.fn p' q f :=
  add_le_add hp (biSup_mono h)

theorem fn_le_const (h : ∀ a, L.ans q a → f a ≤ x) : L.fn p q f ≤ p q + x := by
  simpa [fn, add_comm] using (L.good p).le q f 0 x (by simpa using h)

theorem good_top (L : Laws S) (p) : (L.fn p).Good ⊤ := (L.good p).top

attribute [instance] good good_top

theorem good_of {ans : AllowedAnswers S} (h : ∀ q, ∀ μ ∈ L q, ∀ a, μ a ≠ 0 → ans q a) (p) : (L.fn p).Good ans :=
  (L.good p).mono fun q a ⟨μ, hμ, ha⟩ => h q μ hμ a ha

theorem fn_add : L.fn (p + p') q (f + g) ≤ L.fn p q f + L.fn p' q g := by
  refine (fn_le (x := (⨆ μ ∈ L q, ∑' a, μ a * f a) + ⨆ μ ∈ L q, ∑' a, μ a * g a) fun μ hμ => ?_).trans_eq
    (add_add_add_comm ..)
  simp only [Pi.add_apply, mul_add, ENNReal.tsum_add]
  exact add_le_add (by simpa [fn] using le_fn (p := 0) (f := f) hμ) (by simpa [fn] using le_fn (p := 0) (f := g) hμ)

theorem fn_mul (c : ℝ≥0∞) : L.fn (c • p) q (c • f) ≤ c * L.fn p q f := by
  refine (fn_le (x := c * ⨆ μ ∈ L q, ∑' a, μ a * f a) fun μ hμ => ?_).trans_eq (mul_add ..).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ENNReal.tsum_mul_left]
  gcongr; simpa [fn] using le_fn (p := 0) (f := f) hμ

/-- A function that is at most `x` on the event `A` and at most `y` elsewhere. -/
theorem fn_le_of_pr {A : Set (S.Answer q)} {r : ℝ} {y : ℝ≥0∞} (h : ∀ μ ∈ L q, μ.prob A ≤ r) (hx : ∀ a ∈ A, f a ≤ x + y)
    (hy : ∀ a ∉ A, f a ≤ y) : L.fn p q f ≤ p q + (.ofReal r * x + y) := fn_le fun μ hμ => by
  calc ∑' a, μ a * f a ≤ ∑' a, (A.indicator μ a * x + μ a * y) := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ A
        · rw [Set.indicator_of_mem ha, ← mul_add]
          gcongr
          exact hx a ha
        · rw [Set.indicator_of_notMem ha, zero_mul, zero_add]
          gcongr
          exact hy a ha
    _ = μ.toOuterMeasure A * x + y := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
          PMF.toOuterMeasure_apply]
    _ ≤ _ := by
      rw [← μ.ofReal_pr]
      gcongr
      exact h μ hμ

theorem le_fn_on {ans : AllowedAnswers S} {a} (h : ans q a) : p q + f a ≤ (on ans).fn p q f := by
  classical
  refine le_trans (le_of_eq ?_) (le_fn (μ := .pure a) fun b hb => by simp_all)
  rw [tsum_eq_single a fun b hb => by simp [hb]]; simp

theorem fn_eq (L : Laws S) (p q f) : L.fn p q f = p q + L.fn 0 q f := by simp [fn]

theorem ans_on {ans : AllowedAnswers S} {q a} : (on ans).ans q a ↔ ans q a :=
  ⟨fun ⟨_, h, e⟩ => h a e, fun h => ⟨.pure a, fun b hb => by simp_all, by simp⟩⟩

theorem ans_add {L₁ : Laws S} {L₂ : Laws S'} {ans₁ ans₂} (h₁ : ∀ q a, L₁.ans q a → ans₁ q a)
    (h₂ : ∀ q a, L₂.ans q a → ans₂ q a) : ∀ q a, (L₁.add L₂).ans q a → AllowedAnswers.add ans₁ ans₂ q a
  | .inl q => h₁ q
  | .inr q => h₂ q

theorem ans_add_on {ans : AllowedAnswers S} {cor : AllowedAnswers S'} (h : ∀ q a, L.ans q a → ans q a) :
    ∀ q a, (L.add (on cor)).ans q a → ans.add cor q a := ans_add h fun _ _ => ans_on.1

theorem nonempty_fair (n) : (fair n).Nonempty := ⟨_, rfl⟩

theorem fn_one {O : ∀ q, PMF (S.Answer q)} : (one O).fn p q f = p q + ∑' a, O q a * f a :=
  congrArg (p q + ·) iSup_singleton

theorem price_fn : (L.fn p).price x = L.fn fun q => x + p q := funext₂ fun _ _ => (add_assoc ..).symm

/-- The oracles with laws in `L` give answers in `ans`. -/
class Within (L : Laws S) (ans : AllowedAnswers S) : Prop where
  le : ∀ q a, L.ans q a → ans q a

namespace Within

variable {L' : Laws S'} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'}

instance : (on ans).Within ans := ⟨fun _ _ => ans_on.1⟩
instance : L.Within L.ans := ⟨fun _ _ => id⟩
instance : L.Within (no_index ⊤) := ⟨fun _ _ _ => trivial⟩
instance [L.Within ans] [L'.Within ans'] : (L.add L').Within (ans.add ans') := ⟨fun | .inl q => le q | .inr q => le q⟩

theorem good [h : L.Within ans] (p) : (L.fn p).Good ans := (L.good p).mono h.le

end Within

end Laws

@[instance] theorem Alg.good_on (ans : AllowedAnswers S) (p) : ((Laws.on ans).fn p).Good ans := Laws.Within.good p

/-! ## Oracles with a state -/

section
variable {ans : AllowedAnswers S} {E : FnT S ω} {c : ℝ≥0∞}

theorem Fn.price_apply (q f m) : E.price c q f m = c + E q f m := rfl

theorem Fn.Good.of_apply
    (h : ∀ q f g c, (∀ a, ans q a → ∀ m, f a m ≤ c + g a m) → ∀ m, E q f m ≤ c + E q g m) : E.Good ans := ⟨h⟩

theorem Fn.Good.le_apply (h : E.Good ans) (q f g c) (e : ∀ a, ans q a → ∀ m, f a m ≤ c + g a m) (m) :
    E q f m ≤ c + E q g m := h.le q f g c e m

theorem Fn.Good.mono_apply (h : E.Good ans) (q) {f g} (e : ∀ a, ans q a → ∀ m, f a m ≤ g a m) (m) :
    E q f m ≤ E q g m := h.le_of_le q e m

/-- No bound is claimed for calls outside `ok`. -/
theorem Fn.Good.of_ok {ok : S.Query → Prop}
    (h : ∀ q, ok q → ∀ f g c, (∀ a, ans q a → ∀ m, f a m ≤ c + g a m) → ∀ m, E q f m ≤ c + E q g m) :
    Fn.Good (fun q g m => ⨅ _ : ok q, E q g m) ans :=
  ⟨fun q f g c e m => by by_cases hq : ok q <;> simp [hq, h q _ f g c e]⟩

end

end QL
