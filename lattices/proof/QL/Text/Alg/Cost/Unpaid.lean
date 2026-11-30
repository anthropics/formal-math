/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Events

/-! # Costs of each execution against its own calls

If `t.unpaid ans c ≤ n`, an execution of `t` has at most `n` events more than the sum of `c q` over its calls `q`. -/

public section

open scoped ENNReal

namespace QL

variable {S S' : Interface} {α β : Type} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {c : S.Query → ℝ≥0∞}
  {c' : S'.Query → ℝ≥0∞} {x y : ℝ≥0∞} {t : Alg S α}

/-- The worst answer; the call `q` pays `c q` of what follows it. -/
@[expose] noncomputable def Fn.paying (ans : AllowedAnswers S) (c : S.Query → ℝ≥0∞) : Fn S :=
  fun q f => (Laws.on ans).fn 0 q f - c q

theorem Fn.good_paying : (paying ans c).Good ans := ⟨fun q f g d le =>
  (tsub_le_tsub_right ((Alg.good_on ans 0).le q f g d le) _).trans add_tsub_le_assoc⟩

theorem Fn.paying_le {q f} (h : ∀ a, ans q a → f a ≤ x) : paying ans c q f ≤ x - c q :=
  tsub_le_tsub_right ((Laws.fn_le_const fun a ha => h a (Laws.ans_on.1 ha)).trans_eq (zero_add _)) _

theorem Fn.le_paying {q f a} (h : ans q a) : f a - c q ≤ paying ans c q f :=
  tsub_le_tsub_right ((zero_add _).ge.trans (Laws.le_fn_on (p := 0) h)) _

namespace Alg

/-- The events that the calls do not pay for, in the worst case. -/
noncomputable abbrev unpaid (ans : AllowedAnswers S) (c : S.Query → ℝ≥0∞) (t : Alg S α) : ℝ≥0∞ :=
  t.wp ((Fn.paying ans c).price 1) 1 0

theorem good_unpaid : ((Fn.paying ans c).price y).Good ans := Fn.good_paying.price y

/-- A part with at most `x` events. -/
theorem wp_unpaid_le {f} (events : t.events (.on ans) ≤ x) (h : ∀ a, t.Out ans a → f a ≤ y) :
    t.wp ((Fn.paying ans c).price 1) 1 f ≤ y + x :=
  (wp_le (g := 0) (good_on ans 1) le_rfl (fun q _ f => (add_le_add_right tsub_le_self 1).trans (Laws.fn_eq _ 1 q f).ge)
    (by simpa using h)).trans (add_le_add_right events y)

theorem unpaid_bind {k : α → Alg S β} (events : t.events (.on ans) ≤ x)
    (h : ∀ a, t.Out ans a → (k a).unpaid ans c ≤ y) : (t.bind k).unpaid ans c ≤ y + x :=
  (wp_bind ..).trans_le (wp_unpaid_le events h)

theorem unpaid_anti {d : S.Query → ℝ≥0∞} (le : c ≤ d) : t.unpaid ans d ≤ t.unpaid ans c :=
  wp_mono_fn good_unpaid le_rfl fun q _ _ => add_le_add_right (tsub_le_tsub_left (le q) _) 1

/-- All events are paid for by the calls or counted. -/
theorem events_le_unpaid : t.events (.on ans) ≤ t.unpaid ans (y • c) + y * t.wp ((Laws.on ans).fn c) 0 0 := by
  refine le_trans ?_ (add_le_add_right (wp_price_le_mul (p' := y • c) (τ' := 0) zero_le fun _ _ => le_rfl) _)
  generalize y • c = c
  refine (congrArg _ (add_zero 0).symm).trans_le (wp_add (good_on ans 1) (add_zero 1).ge fun q f g => ?_)
  calc _ = 1 + (Laws.on ans).fn (0 + 0) q (f + g) := by rw [Laws.fn_eq, add_zero, Pi.one_apply]
    _ ≤ 1 + (((Laws.on ans).fn 0 q f - c q + c q) + (Laws.on ans).fn 0 q g) := by
        grw [Laws.fn_add, ← le_tsub_add]
    _ = _ := by rw [Laws.fn_eq _ c, Fn.price, Fn.paying, add_assoc, add_assoc]

/-- All prices multiplied by `y`. -/
theorem wp_unpaid_scaled (fin : y ≠ ⊤) : t.wp ((Fn.paying ans (y • c)).price y) y 0 ≤ y * t.unpaid ans c := by
  rw [← smul_zero (M := ℝ≥0∞) (A := α → ℝ≥0∞) y]
  refine wp_mul good_unpaid good_unpaid (mul_one y).ge fun q f => ?_
  have scaled : (Laws.on ans).fn 0 q (y • f) ≤ y * (Laws.on ans).fn 0 q f := by simpa using Laws.fn_mul (p := 0) y
  simp only [Fn.price, Fn.paying, mul_add, mul_one, ENNReal.mul_sub fun _ _ => fin]
  exact add_le_add_right (tsub_le_tsub_right scaled _) _

/-- The calls are answered by algorithms with at most `y` events that pass on what they are to pay. -/
theorem unpaid_subst {h : ∀ q : S.Query, Alg S' (S.Answer q)} (fin : y ≠ ⊤) (one : 1 ≤ y)
    (each : ∀ q, t.Asked ans q → ∀ f, (h q).wp ((Fn.paying ans' c').price 1) 1 f ≤ y + Fn.paying ans (y • c) q f) :
    (t.subst h).unpaid ans' c' ≤ y * t.unpaid ans c :=
  (wp_subst ..).trans_le ((wp_mono_fn good_unpaid one each).trans (wp_unpaid_scaled fin))

end Alg

end QL
