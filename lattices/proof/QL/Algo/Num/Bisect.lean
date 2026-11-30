/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Texts.Bisection
public import QL.Text.Alg.Course.Yields
public import QL.Data.Number.Rat
public import QL.Data.Index.Choices
import QL.Run.Inside.Det

/-! # The value of a bisection -/

public section

namespace QL

/-- The middle of the interval replaces its lower end if it is `low`, and its upper end otherwise. -/
@[expose] def bisect (low : ℤ → Bool) (lo hi : ℤ) : ℤ :=
  if lo + 1 < hi then if low ((lo + hi) / 2) then bisect low ((lo + hi) / 2) hi else bisect low lo ((lo + hi) / 2)
  else lo
termination_by (hi - lo).toNat
decreasing_by all_goals omega

/-- A bisection whose tests have the outcomes `b i` returns `bisect b lo hi`. -/
theorem Alg.yields_bisection {S : Interface} {ans : AllowedAnswers S} {ok w line} {low : ℤ → Alg S Bool} {b : ℤ → Bool}
    {lo hi : ℤ} (test : ∀ i, Yields ans ok w (low i) (b i) 0) :
    Yields ans ok w (bisection line low lo hi) (bisect b lo hi) 0 := by
  fun_induction bisect b lo hi with
  | case1 lo hi wide middle ih | case2 lo hi wide middle ih =>
    refine .more (c := 0) (c' := 0) (.first .step ?_) ih
    rw [ite_eq_left wide]
    convert (test ((lo + hi) / 2)).map _ using 1
    simp [middle]
  | case3 lo hi narrow => exact .stop (.first .step (by rw [ite_eq_right narrow]; exact .pure))

/-- The result `a` and `a + 1` lie in the interval; `a` is `low` and `a + 1` is not, except at the ends. -/
theorem bisect_spec {low : ℤ → Bool} {lo hi : ℤ} (lt : lo < hi) : lo ≤ bisect low lo hi ∧ bisect low lo hi < hi ∧
    (bisect low lo hi = lo ∨ low (bisect low lo hi)) ∧ (bisect low lo hi + 1 = hi ∨ ¬low (bisect low lo hi + 1)) := by
  fun_induction bisect low lo hi <;> grind

@[poly] theorem Poly.bisect {Γ : Ctx} {low : Γ.ι → ℤ → Bool} {lo hi : Γ.ι → ℤ}
    (test : Poly (Γ.all fun _ => ℤ) fun p => low p.1 p.2.1) (hl : Poly Γ lo) (hh : Poly Γ hi) :
    Poly Γ fun i => bisect (low i) (lo i) (hi i) :=
  Feas.poly_of_brisk (ans := fun _ => ⊤) (Alg.feas_bisection (line := []) hl hh (.pure (test.le Ctx.Le.refl.all)))
    fun _ => (Alg.yields_bisection (ok := ⊤) (w := 0) fun _ => .pure).sure

/-! ## Bisection in `[0, 1]` -/

/-- The lower end after `k` steps from the interval `[0, 1]`. -/
@[expose] def bisectUnit (low : ℚ → Bool) (k : ℕ) : ℚ := bisect (fun i => low (i.toNat / 2 ^ k)) 0 (2 ^ k) / 2 ^ k

theorem bisectUnit_spec (low : ℚ → Bool) (k : ℕ) : 0 ≤ bisectUnit low k ∧ bisectUnit low k + 2⁻¹ ^ k ≤ 1 ∧
    (bisectUnit low k = 0 ∨ low (bisectUnit low k)) ∧
      (bisectUnit low k + 2⁻¹ ^ k = 1 ∨ ¬low (bisectUnit low k + 2⁻¹ ^ k)) := by
  obtain ⟨nonneg, lt, left, right⟩ :=
    bisect_spec (low := fun i => low (i.toNat / 2 ^ k)) (lo := 0) (hi := 2 ^ k) (by positivity)
  rw [bisectUnit]
  generalize bisect _ 0 _ = z at *
  lift z to ℕ using nonneg
  have next : ((z : ℤ) : ℚ) / 2 ^ k + 2⁻¹ ^ k = ((z + 1 : ℤ) : ℚ) / 2 ^ k := by simp [add_div]
  rw [next]
  refine ⟨by positivity, div_le_one_of_le₀ (mod_cast lt) (by positivity), left.imp_left fun zero => by simp [zero],
    right.imp (fun last => by simp [last]) fun high => by simpa using high⟩

theorem Poly.bisectUnit {Γ : Ctx} {low : Γ.ι → ℚ → Bool} {k : Γ.ι → ℕ}
    (test : Poly (Γ.ext (fun _ => ℚ) fun _ x => 0 ≤ x) fun p => low p.1 p.2.1) (hk : PolyU Γ k) :
    Poly Γ fun i => bisectUnit (low i) (k i) := by
  have atGrid : Poly (Γ.all fun _ => ℤ) fun p => low p.1 (p.2.1.toNat / 2 ^ k p.1) :=
    test.feed (f := low) Ctx.Le.refl.ext (by poly) fun _ => by positivity
  exact (Poly.bisect atGrid (.const 0) (by poly)).rat_intCast.rat_div (by poly)

end QL
