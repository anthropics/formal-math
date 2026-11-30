/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Basic
public import QL.Run.Short.Tactic
import QL.Data.Sizes.Rules
import QL.Text.Alg.Semantics.Walk

/-! # Bisection: one halving, and the time -/

public section

namespace QL.Alg

section
variable {S : Interface} {ans : AllowedAnswers S} {line : List ℕ} {low : ℤ → Alg S Bool}

/-- A round halves the interval. -/
private theorem sure_halve {p : ℤ × ℤ} {P : ℤ → Bool → Prop}
    (test : p.1 + 1 < p.2 → (low ((p.1 + p.2) / 2)).Sure ans (P ((p.1 + p.2) / 2))) :
    (halve line low p).Sure ans (Sum.elim (fun q => p.1 + 1 < p.2 ∧
      (P q.1 true ∧ q = ((p.1 + p.2) / 2, p.2) ∨ P q.2 false ∧ q = (p.1, (p.1 + p.2) / 2)) ∧
        Nat.clog 2 (q.2 - q.1).toNat < Nat.clog 2 (p.2 - p.1).toNat) fun i => i = p.1 ∧ p.2 ≤ p.1 + 1) := by
  refine Alg.Sure.bind (P := ⊤) (.step trivial) fun _ _ => ?_
  split
  next wide =>
    have shorter {d : ℕ} (half : d ≤ ((p.2 - p.1).toNat + 2 - 1) / 2) :
        Nat.clog 2 d < Nat.clog 2 (p.2 - p.1).toNat := by
      rw [Nat.clog_of_two_le one_lt_two (show 2 ≤ (p.2 - p.1).toNat by omega)]
      exact Nat.lt_succ_of_le (Nat.clog_mono_right 2 half)
    refine (test wide).bind ?_
    rintro (_ | _) answer
    · exact .pure ⟨wide, .inr ⟨answer, rfl⟩, shorter (by dsimp; omega)⟩
    · exact .pure ⟨wide, .inl ⟨answer, rfl⟩, shorter (by dsimp; omega)⟩
  next narrow => exact .pure ⟨rfl, not_lt.1 narrow⟩

end

/-- A bisection has at most `log₂ (hi - lo) + 1` rounds. -/
@[poly] theorem feas_bisection {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} {line : List ℕ} {low : ∀ i, ℤ → Alg (S i) Bool} {lo hi : Γ.ι → ℤ}
    (hlo : Poly Γ lo) (hhi : Poly Γ hi)
    (test : Feas (Γ.ext (fun _ => ℤ) fun i z => lo i < z ∧ z < hi i) (fun p => ans p.1) fun p => low p.1 p.2.1) :
    Feas Γ ans fun i => bisection line (low i) (lo i) (hi i) := by
  have ends := Small.int_abs_le (hlo.int_abs.int_max hhi.int_abs)
  refine .loop_measure (fun i p => lo i ≤ p.1 ∧ p.2 ≤ hi i ∧ (p.1 ≤ p.2 ∨ p = (lo i, hi i)))
    (fun _ p => Nat.clog 2 (p.2 - p.1).toNat) (hlo.mk hhi) ?_ ((ends.prod ends).mono ?_)
    (Poly.un_size (hhi.int_sub hlo).int_toNat |>.bd.of_le fun _ => Nat.clog_le_size ..)
    (fun i => ⟨le_rfl, le_rfl, .inr rfl⟩) fun i p q hp o => ?_
  · refine .bind (.step _ .var) (.ite (by poly) (.bind (.feed (f := low) test Ctx.Le.refl.ext⁺ ?_ ?_) ?_) (by poly))
    · poly
    · rintro ⟨⟨⟨i, p, lo_le, le_hi, -⟩, -⟩, wide⟩
      change p.1 + 1 < p.2 at wide
      dsimp only
      omega
    · poly
  · rintro i p ⟨lo_le, le_hi, le | rfl⟩ <;> simp only [abs_eq_max_neg] <;> omega
  · obtain ⟨wide, ⟨-, rfl⟩ | ⟨-, rfl⟩, shorter⟩ := sure_halve (P := ⊤) (fun _ _ _ => trivial) _ o <;>
      exact ⟨by dsimp only; omega, shorter⟩

end QL.Alg
