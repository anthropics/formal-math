/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Search
public import QL.Run.Texts.Course

/-! # Exhaustive search: the output and the time -/

public section

namespace QL

open Alg

theorem Alg.out_search {S : Interface} {ans : AllowedAnswers S} {line} {test : ℕ → Bool} {a b : ℕ}
    (least : IsLeast {x | a ≤ x ∧ test x} b) : (search line test a : Alg S ℕ).Out ans b := by
  have below (x) (le : x ≤ b) : a ≤ x → (search line test x : Alg S ℕ).Out ans b := by
    induction le using Nat.decreasingInduction with
    | self => exact fun _ => .stop (out_step_bind.2 (by simp [least.1.2]))
    | of_succ x lt ih =>
      intro ge
      have fails : ¬test x := fun passes => (least.2 ⟨ge, passes⟩).not_gt lt
      exact .more (out_step_bind.2 (by simp [fails])) (ih (ge.trans x.le_succ))
  exact below a least.1.1 le_rfl

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {ok : ∀ i, (S i).Query → Prop} {w : ∀ i, (S i).Query → ℕ} {a b : Γ.ι → ℕ}

/-- The search returns the least number that passes. -/
theorem course_search {line} {T : Γ.ι → ℕ → Bool} (ha : Poly Γ a) (hb : PBd Γ b)
    (least : ∀ i, IsLeast {x | a i ≤ x ∧ T i x} (b i))
    (hT : PolyU (Γ.ext (fun _ => ℕ) fun i x => a i ≤ x ∧ x ≤ b i) (fun x => x.2.1) →
      Poly (Γ.ext (fun _ => ℕ) fun i x => a i ≤ x ∧ x ≤ b i) fun x => T x.1 x.2.1) :
    Course Γ ans ok w (fun i => search line (T i) (a i)) b fun _ => 0 := by
  have test := hT (by poly)
  refine .loop (v := fun i x => if T i x then .inr x else .inl (x + 1)) (fun i _ => b i)
    (fun i x => a i ≤ x ∧ x ≤ b i) (fun i x => b i - x) ha
    ((Small.nat_size hb).mono fun _ _ h => (Nat.size_le.2 Nat.lt_two_pow_self).trans h.2)
    (hb.of_le fun _ => Nat.sub_le ..) (fun i => ⟨le_rfl, (least i).1.1⟩) (fun i x x' h next => ?_) (fun i x h => ?_)
    (.step_share (Poly.var.mk test) fun found => .pure (by poly))
  · split_ifs at next with passes
    have lt : x < b i := h.2.lt_of_ne fun e => passes (e ▸ (least i).1.2)
    obtain rfl := Sum.inl.inj next
    omega
  · split_ifs with passes
    exacts [le_antisymm ((least i).2 ⟨h.1, passes⟩) h.2, rfl]

end QL
