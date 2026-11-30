/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Spaced

/-! # Calls that pay back

If every counted call pays back `y`, the value of a text bounds the number of its steps minus `y` times the number of
its counted calls, in every initial segment of an execution. -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α : Type} {ans : AllowedAnswers S} {cnt : S.Query → Prop} {R : ℕ} {t : Alg S α}
  {x y τ u : ℝ≥0∞}

variable (ans cnt y) in
/-- The worst answer in `ans`; a counted call pays back `y`. -/
noncomputable abbrev refund : Fn S := .paying ans fun q => ⨆ _ : cnt q, y

theorem refund_zero : refund ans cnt 0 = (Laws.on ans).fn 0 := funext₂ fun _ _ => by simp [Fn.paying]

/-- If calls cost `u` and counted calls pay back `x`, they release `x`. -/
theorem releases_refund (le : y ≤ x) (Φ : ℝ≥0∞) :
    Releases ans cnt ((refund ans cnt x).price u).toT (fun _ => Φ) u y := by
  have const q (z : ℝ≥0∞) : (Laws.on ans).fn 0 q (fun _ => z) ≤ z :=
    (Laws.fn_le_const fun _ _ => le_rfl).trans_eq (zero_add z)
  refine ⟨(Fn.good_paying.price u).toT, fun q _ => add_le_add_right (tsub_le_self.trans (const q Φ)) u,
    fun q counted _ => add_le_add_right (tsub_le_iff_left.2 ((const q _).trans ?_)) u⟩
  exact add_le_add_left (le.trans (le_iSup (fun _ => x) counted)) Φ

/-- A text with few events between counted calls costs little if these pay back enough. -/
theorem Spaced.wp_refund (h : Spaced ans cnt R t) (hτ : τ ≤ u) (le : R * u ≤ x) (Φ : ℝ≥0∞) :
    t.wp ((refund ans cnt x).price u) τ (fun _ => Φ) ≤ R * u + Φ := by
  unfold Spaced at h
  exact (wp_toT _ fun _ _ => Φ).ge.trans (h _ _ _ τ u hτ (releases_refund le Φ) ())

/-- The call `q` is made by a text `v` with at most `R` events, one of them a call if `q` is counted. -/
theorem wp_refund_le {ans' : AllowedAnswers S'} {cnt'} {q : S.Query} {v : Alg S' (S.Answer q)}
    (sure : v.Sure ans' (ans q)) (events : v.events (.on ans') ≤ R)
    (calls : cnt q → ∀ a, ¬v.Out (uncounted ans' cnt') a) (le : R * τ + y ≤ x) (f) :
    v.wp ((refund ans' cnt' x).price τ) τ f ≤ (refund ans cnt y).price (R * τ) q f := by
  have worst a (o : v.Out ans' a) : f a ≤ (Laws.on ans).fn 0 q f := le_add_self.trans (Laws.le_fn_on (sure a o))
  refine (wp_toT _ fun a _ => f a).ge.trans ((Spaced.of_events events).wp_le (c := ⨆ _ : cnt q, y) le_rfl
    (releases_refund ((add_le_add_right (iSup_le fun _ => le_rfl) _).trans le) _)
    (fun a o _ => (worst a o).trans le_add_tsub) (fun a o _ => ?_) ())
  have free : ¬cnt q := fun counted => calls counted a o
  simpa [Fn.paying, free] using worst a (o.mono fun _ _ => And.left)

end QL.Alg
