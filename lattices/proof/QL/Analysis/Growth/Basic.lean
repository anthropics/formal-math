/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Sqrt
public import QL.Analysis.Asymp.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import QL.Comb.Sums
import QL.Num.Round.Floor

/-! # Quantities of the form `2^((c + o(1)) E)` along a filter -/

public section

namespace QL

open Filter Real Topology

variable {ι : Type*} {l : Filter ι} {E f g e : ι → ℝ} {a b c : ℝ}

/-- `|f| ≤ 2^((c + o(1)) E)` along `l`. -/
@[expose] def ExpLe (l : Filter ι) (E f : ι → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ x in l, |f x| ≤ 2 ^ ((c + ε) * E x)

/-- `f ≥ 2^((c - o(1)) E)` along `l`. -/
@[expose] def ExpGe (l : Filter ι) (E f : ι → ℝ) (c : ℝ) : Prop := ∀ ε > 0, ∀ᶠ x in l, 2 ^ ((c - ε) * E x) ≤ f x

/-- `f = 2^((c + o(1)) E)` along `l`. -/
structure ExpEq (l : Filter ι) (E f : ι → ℝ) (c : ℝ) : Prop where
  le : ExpLe l E f c
  ge : ExpGe l E f c

namespace ExpGe

theorem lt (h : ExpGe l E f a) (lt : c < a) : ∀ᶠ x in l, 2 ^ (c * E x) ≤ f x := by
  simpa using h _ (sub_pos.2 lt)

theorem pos (h : ExpGe l E f c) : ∀ᶠ x in l, 0 < f x := (h 1 one_pos).mono fun _ => lt_of_lt_of_le (by positivity)

end ExpGe

namespace ExpLe

theorem lt (h : ExpLe l E f a) (lt : a < c) : ∀ᶠ x in l, f x ≤ 2 ^ (c * E x) := by
  simpa using (h _ (sub_pos.2 lt)).mono fun _ => (le_abs_self _).trans

/-- A negative exponent: `f` is exponentially small. -/
theorem tiny (h : ExpLe l E f a) (lt : a < 0) : ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ x in l, f x ≤ 2 ^ (-γ * E x) :=
  ⟨-a / 2, by linarith, h.lt (by linarith)⟩

theorem eventually_le (hf : ExpLe l E f a) (hg : ExpGe l E g b) (lt : a < b) : ∀ᶠ x in l, f x ≤ g x :=
  have ⟨_, h, h'⟩ := exists_between lt
  (hg.lt h').mp ((hf.lt h).mono fun _ => le_trans)

theorem of_abs_le (h : ExpLe l E g c) (le : ∀ᶠ x in l, |f x| ≤ |g x|) : ExpLe l E f c :=
  fun ε hε => (h ε hε).mp (le.mono fun _ => le_trans)

theorem mul (hf : ExpLe l E f a) (hg : ExpLe l E g b) : ExpLe l E (fun x => f x * g x) (a + b) := fun ε hε => by
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε)] with x h h'
  refine (abs_mul ..).trans_le ((mul_le_mul h h' (abs_nonneg _) (by positivity)).trans_eq ?_)
  rw [← rpow_add two_pos]
  congr 1
  ring

theorem abs (h : ExpLe l E f c) : ExpLe l E (fun x => |f x|) c := by simpa only [ExpLe, abs_abs] using h

variable [Scale l E]

theorem mono (h : ExpLe l E f a) (le : a ≤ c) : ExpLe l E f c := fun ε hε => by
  filter_upwards [h ε hε, Scale.pos l E] with x h h0 using h.trans (by gcongr; exact one_le_two)

end ExpLe

namespace ExpEq

variable [Scale l E]

theorem iff_slope : ExpEq l E f c ↔ (∀ᶠ x in l, 0 < f x) ∧ Slope l E (fun x => logb 2 (f x)) c := by
  refine ⟨fun h => ⟨h.ge.pos, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩, fun ⟨h0, h⟩ =>
    ⟨fun ε hε => ?_, fun ε hε => ?_⟩⟩
  · obtain ⟨b, h₁, h₂⟩ := exists_between ha
    filter_upwards [h.ge.lt h₂, h.ge.pos, Scale.pos l E] with x h h0 hE
    exact h₁.trans_le ((le_div_iff₀ hE).2 ((le_logb_iff_rpow_le one_lt_two h0).2 h))
  · obtain ⟨b, h₁, h₂⟩ := exists_between ha
    filter_upwards [h.le.lt h₁, h.ge.pos, Scale.pos l E] with x h h0 hE
    exact lt_of_le_of_lt ((div_le_iff₀ hE).2 ((logb_le_iff_le_rpow one_lt_two h0).2 h)) h₂
  · filter_upwards [h0, Scale.pos l E, h.eventually_le_const (lt_add_of_pos_right c hε)] with x h0 hE h
    exact (abs_of_pos h0).trans_le ((logb_le_iff_le_rpow one_lt_two h0).1 ((div_le_iff₀ hE).1 h))
  · filter_upwards [h0, Scale.pos l E, h.eventually_const_le (sub_lt_self c hε)] with x h0 hE h
    exact (le_logb_iff_rpow_le one_lt_two h0).1 ((le_div_iff₀ hE).1 h)

/-- A power `y^e` with `log y → a`. -/
theorem rpow_of_logb {y : ι → ℝ} (h0 : ∀ᶠ x in l, 0 < y x) (hy : Tendsto (fun x => logb 2 (y x)) l (𝓝 a))
    (he : Slope l E e b) : ExpEq l E (fun x => y x ^ e x) (b * a) :=
  iff_slope.2 ⟨h0.mono fun _ h => rpow_pos_of_pos h _, (Tendsto.mul he hy).congr' <| h0.mono fun _ h => by
    simp only [logb_rpow_eq_mul_logb_of_pos h]; ring⟩

theorem rpow {y : ι → ℝ} (hy : Tendsto y l (𝓝 a)) (ha : 0 < a) (he : Slope l E e b) :
    ExpEq l E (fun x => y x ^ e x) (b * logb 2 a) := rpow_of_logb (hy.eventually_const_lt ha) (hy.logb ha.ne') he

theorem npow {y : ι → ℝ} {k : ι → ℕ} (hy : Tendsto y l (𝓝 a)) (ha : 0 < a)
    (hk : Slope l E (fun x => k x) b) : ExpEq l E (fun x => y x ^ k x) (b * logb 2 a) := by
  simpa only [rpow_natCast] using rpow hy ha hk

theorem const_npow {k : ι → ℕ} (ha : 0 < a) (hk : Slope l E (fun x => k x) b) :
    ExpEq l E (fun x => a ^ k x) (b * logb 2 a) := npow tendsto_const_nhds ha hk

theorem two_npow {k : ι → ℕ} (hk : Slope l E (fun x => k x) b) : ExpEq l E (fun x => 2 ^ k x) b := by
  simpa using const_npow two_pos hk

theorem of_tendsto (h : Tendsto f l (𝓝 a)) (ha : 0 < a) : ExpEq l E f 0 := by
  simpa using rpow (e := fun _ => 1) h ha (.const 1)

theorem const (ha : 0 < a) : ExpEq l E (fun _ => a) 0 := of_tendsto tendsto_const_nhds ha

theorem self : ExpEq l E E 0 :=
  iff_slope.2 ⟨Scale.pos l E, isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp Scale.top⟩

end ExpEq

namespace ExpLe

variable [Scale l E]

theorem const (a : ℝ) : ExpLe l E (fun _ => a) 0 :=
  (ExpEq.const (a := |a| + 1) (by positivity)).le.of_abs_le
    (.of_forall fun _ => (lt_add_one _).le.trans (le_abs_self _))

theorem max (hf : ExpLe l E f a) (hg : ExpLe l E g b) : ExpLe l E (fun x => max (f x) (g x)) (max a b) := fun ε hε => by
  filter_upwards [hf.mono (le_max_left a b) ε hε, hg.mono (le_max_right a b) ε hε] with x h h'
  exact (abs_max_le_max_abs_abs ..).trans (max_le h h')

theorem add (hf : ExpLe l E f a) (hg : ExpLe l E g b) : ExpLe l E (fun x => f x + g x) (Max.max a b) := by
  refine zero_add (Max.max a b) ▸ ((const 2).mul (hf.abs.max hg.abs)).of_abs_le (.of_forall fun x => ?_)
  exact (abs_add_le ..).trans (le_trans (by linarith [le_max_left |f x| |g x|, le_max_right |f x| |g x|])
    (le_abs_self _))

theorem pow (h : ExpLe l E f c) (k : ℕ) : ExpLe l E (fun x => f x ^ k) (k * c) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa only [pow_succ, Nat.cast_succ, add_one_mul] using ih.mul h

end ExpLe

end QL
