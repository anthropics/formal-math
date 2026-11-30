/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Expect
import QL.Prob.Pmf.Tv

/-! # Bounded functions, functions with an expectation; the tactic `bdd` -/

public section

open MeasureTheory
open scoped BigOperators

namespace PMF

variable {α β ι : Type*} {μ : PMF α} {f g : α → ℝ} {c d : ℝ}

/-- A bounded function. -/
@[expose, fun_prop] def Bdd (f : α → ℝ) : Prop := ∃ c, ∀ a, |f a| ≤ c

/-- The series of `μ.expectation f` converges. -/
@[expose, fun_prop] def HasEx (μ : PMF α) (f : α → ℝ) : Prop := Summable fun a => μ.real a * f a

namespace Bdd

@[fun_prop] theorem of_abs_le (h : ∀ a, |f a| ≤ c) : Bdd f := ⟨c, h⟩

@[fun_prop] theorem of_mem_Icc (h : ∀ a, f a ∈ Set.Icc c d) : Bdd f := ⟨_, fun a => abs_le_max_abs_abs (h a).1 (h a).2⟩

@[fun_prop] theorem of_finite [Finite α] (f : α → ℝ) : Bdd f :=
  (Set.finite_range fun x => |f x|).bddAbove.imp fun _ h x => h ⟨x, rfl⟩

@[fun_prop] theorem const (c : ℝ) : Bdd fun _ : α => c := ⟨|c|, fun _ => le_rfl⟩

@[fun_prop] theorem comp {f : β → ℝ} (hf : Bdd f) (g : α → β) : Bdd fun a => f (g a) := hf.imp fun _ h _ => h _

theorem of_le (hg : Bdd g) (h : ∀ a, |f a| ≤ g a) : Bdd f := hg.imp fun _ hc a => (h a).trans (le_of_abs_le (hc a))

@[fun_prop] theorem add (hf : Bdd f) (hg : Bdd g) : Bdd fun a => f a + g a :=
  have ⟨c, hc⟩ := hf; have ⟨d, hd⟩ := hg
  ⟨c + d, fun a => (abs_add_le ..).trans (add_le_add (hc a) (hd a))⟩

@[fun_prop] theorem mul (hf : Bdd f) (hg : Bdd g) : Bdd fun a => f a * g a :=
  have ⟨c, hc⟩ := hf; have ⟨d, hd⟩ := hg
  ⟨c * d, fun a => (abs_mul ..).trans_le (mul_le_mul (hc a) (hd a) (abs_nonneg _) ((abs_nonneg _).trans (hc a)))⟩

@[fun_prop] theorem neg (hf : Bdd f) : Bdd fun a => -f a := hf.imp fun _ h a => (abs_neg _).trans_le (h a)

@[fun_prop] theorem abs (hf : Bdd f) : Bdd fun a => |f a| := hf.imp fun _ h a => (abs_abs _).trans_le (h a)

@[fun_prop] theorem sub (hf : Bdd f) (hg : Bdd g) : Bdd fun a => f a - g a := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[fun_prop] theorem pow (hf : Bdd f) (k : ℕ) : Bdd fun a => f a ^ k :=
  hf.imp' (· ^ k) fun _ h a => (abs_pow ..).trans_le (pow_le_pow_left₀ (abs_nonneg _) (h a) k)

@[fun_prop] theorem sqrt (hf : Bdd f) : Bdd fun a => √(f a) :=
  hf.imp' (√·) fun _ h a => (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_sqrt (le_of_abs_le (h a)))

@[fun_prop] theorem exp (hf : Bdd f) : Bdd fun a => Real.exp (f a) :=
  hf.imp' Real.exp fun _ h a => (Real.abs_exp _).trans_le (Real.exp_le_exp.2 (le_of_abs_le (h a)))

@[fun_prop] theorem ite (hf : Bdd f) (hg : Bdd g) (p : α → Prop) [DecidablePred p] :
    Bdd fun a => if p a then f a else g a :=
  (hf.abs.add hg.abs).of_le fun a => by split_ifs <;> simp

@[fun_prop] theorem indicator (hf : Bdd f) (A : Set α) : Bdd (A.indicator f) := by
  classical exact hf.ite (const 0) _

@[fun_prop] theorem indicator_one (A : Set α) : Bdd (A.indicator 1) := (const 1).indicator A

@[fun_prop] theorem sum {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Bdd (f i)) : Bdd fun a => ∑ i ∈ s, f i a := by
  simpa only [← Finset.sum_apply] using s.sum_induction f Bdd (fun _ _ => add) (const 0) hf

section
variable {β : α → Type*} (κ κ' : ∀ a, PMF (β a))

@[fun_prop] theorem pr (B : ∀ a, Set (β a)) : Bdd fun a => (κ a).prob (B a) := ⟨1, fun _ => abs_pr_le_one ..⟩

@[fun_prop] theorem real (b : ∀ a, β a) : Bdd fun a => (κ a).real (b a) := by
  simpa using pr κ fun a => {b a}

@[fun_prop] theorem tv : Bdd fun a => (κ a).totalVariation (κ' a) := ⟨1, fun _ => abs_tv_le_one ..⟩

end

@[fun_prop] theorem ex {f : α → β → ℝ} (hf : Bdd fun x : α × β => f x.1 x.2) (κ : α → PMF β) :
    Bdd fun a => (κ a).expectation (f a) :=
  hf.imp fun _ h a => abs_ex_le _ fun b => h (a, b)

end Bdd

namespace HasEx

@[fun_prop] theorem const (c : ℝ) : μ.HasEx fun _ => c := μ.summable_real.mul_right c

theorem of_le (hg : μ.HasEx g) (h : ∀ a ∈ μ.support, |f a| ≤ g a) : μ.HasEx f :=
  .of_norm_bounded hg fun a => (norm_real_mul f a).trans_le (real_mul_le h a)

@[fun_prop] theorem of_bdd (hf : Bdd f) : μ.HasEx f := hf.elim fun c h => (const c).of_le fun a _ => h a

@[fun_prop] theorem comp {f : β → ℝ} (hf : Bdd f) (g : α → β) : μ.HasEx fun a => f (g a) := of_bdd (hf.comp g)

@[fun_prop] theorem abs (hf : μ.HasEx f) : μ.HasEx fun a => |f a| := by
  simpa only [HasEx, norm_real_mul] using Summable.norm hf

@[fun_prop] theorem add (hf : μ.HasEx f) (hg : μ.HasEx g) : μ.HasEx fun a => f a + g a := by
  simpa only [HasEx, mul_add] using Summable.add hf hg

@[fun_prop] theorem sub (hf : μ.HasEx f) (hg : μ.HasEx g) : μ.HasEx fun a => f a - g a := by
  simpa only [HasEx, mul_sub] using Summable.sub hf hg

@[fun_prop] theorem neg (hf : μ.HasEx f) : μ.HasEx fun a => -f a := by simpa only [HasEx, mul_neg] using Summable.neg hf

@[fun_prop] theorem bdd_mul (hf : Bdd f) (hg : μ.HasEx g) : μ.HasEx fun a => f a * g a :=
  hf.elim fun c h => of_le (g := fun a => c * |g a|) (by simpa only [HasEx, mul_left_comm] using hg.abs.mul_left c)
    fun a _ => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right (h a) (abs_nonneg _))

@[fun_prop] theorem mul_bdd (hf : μ.HasEx f) (hg : Bdd g) : μ.HasEx fun a => f a * g a := by
  simpa only [mul_comm] using bdd_mul hg hf

@[fun_prop] theorem div_const (hf : μ.HasEx f) (c : ℝ) : μ.HasEx fun a => f a / c := hf.mul_bdd (.const c⁻¹)

@[fun_prop] theorem ite (hf : μ.HasEx f) (hg : μ.HasEx g) (p : α → Prop) [DecidablePred p] :
    μ.HasEx fun a => if p a then f a else g a :=
  (hf.abs.add hg.abs).of_le fun a _ => by split_ifs <;> simp

@[fun_prop] theorem indicator (hf : μ.HasEx f) (A : Set α) : μ.HasEx (A.indicator f) := by
  classical exact hf.ite (const 0) _

theorem of_sq (hf : μ.HasEx fun a => f a ^ 2) : μ.HasEx f :=
  (hf.add (const 1)).of_le fun a _ => by nlinarith [sq_abs (f a), sq_nonneg (|f a| - 1)]

theorem map_iff {g : α → β} {f : β → ℝ} : (μ.map g).HasEx f ↔ μ.HasEx fun a => f (g a) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  rw [HasEx, HasEx, ← integrable_iff_summable, ← integrable_iff_summable, ← toMeasure_map g μ measurable_from_top]
  exact integrable_map_measure measurable_from_top.aestronglyMeasurable measurable_from_top.aemeasurable

end HasEx

theorem Bdd.hasEx (hf : Bdd f) : μ.HasEx f := .of_bdd hf

/-- Proves `Bdd f` and `μ.HasEx f`, from hypotheses `|f a| ≤ c`, `f a ∈ Icc c d`, `Bdd f`, `μ.HasEx f`. -/
macro "bdd" : tactic => `(tactic| first
  | assumption
  | ((try refine PMF.HasEx.of_bdd ?_)
     first
     | exact PMF.Bdd.of_finite _
     | exact PMF.Bdd.of_abs_le ‹_›
     | exact PMF.Bdd.of_mem_Icc ‹_›
     | fun_prop (disch := solve_by_elim))
  | fun_prop (maxTransitionDepth := 2) (disch := solve_by_elim))

end PMF
