/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Given
import QL.Quantum.Heed.Parts
public import QL.P01.Claims.Programs.Stopped

/-! # Corollary 9.9 for any two programs as in (Sampler) -/

public section

namespace QL.ModuleLattices

open Alg Crypto Sampler

/-- The long circuits `t₀`, `t₁` execute the given programs. -/
theorem supplied_given {A₀ A₁ t₀ t₁ u} (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : Coins u) (e₀ e) :
    @Pair.Supplied (.given e₀ e A₀ A₁) (givenPair e₀ e t₀ t₁ u) (either (either t₀ t₁) u) default := by
  let _ := Supplier.given e₀ e A₀ A₁
  have once {A t} (run : Runner A t) (q) : ∃ J out, t q = Stream.run J out ∧ (∃ μ, q.IsLaw A μ) ∧ ∀ plans l a,
      (t q).Shown (Long.display (Stream.following plans)) l (some a) → (q.seen A).framed l (some a) := by
    obtain ⟨J, out, _, _, e, reacts, law, seen⟩ := run.runs q
    refine ⟨J, out, e, ⟨_, law⟩, fun _ _ _ shown => ?_⟩
    obtain ⟨first, l, split, idle, ⟨-, ⟨⟩⟩ | ⟨_, ⟨s, rfl, -, heard⟩, same⟩⟩ := reacts.shown rfl (e ▸ shown)
    exact ⟨first, l, split, idle, same _ rfl ▸ seen s l heard⟩
  have below {A t} (run : Runner A t) (q μ) (law : q.IsLaw A μ) : (t q).Below runLaws μ := fun g => by
    obtain ⟨J, out, _, _, e, reacts, law', -⟩ := run.runs q
    rw [e, law.unique law', ← reacts.law_eq]
    exact le_add_self.trans_eq (Stream.wp_run ..).symm
  refine { texts := fun _ => rfl, runs := ?runs, laws := ?laws, returns := ?returns }
  case runs =>
    rintro ((q | q) | n)
    exacts [.inr ⟨.inl (once run₀ q), ⟨none⟩⟩, .inr ⟨.inl (once run₁ q), ⟨none⟩⟩, .inl ⟨_, rfl, coins.oneRun n⟩]
  case laws =>
    rintro ((q | q) | n)
    exacts [below run₀ q, below run₁ q, nofun]
  case returns =>
    rintro ((q | q) | n)
    exacts [q.returns_seen A₀, q.returns_seen A₁, nofun]

/-- «Assume (Sampler)»: Corollary 9.9 with the oracle that executes `A₀` and `A₁`. -/
theorem exists_budgeted_given (A₀ A₁ : Prog Empty Empty) (C : ℕ) (e₀ : ℕ × ℕ) (e : ℕ)
    (h : IntLat.HypSampler A₀ A₁ C e₀ e) : ∃ stop T, @Budgeted (.given e₀ e A₀ A₁) stop T :=
  have ⟨_, _, _, run₀, run₁, coins, good⟩ := h.exists_good
  @Pair.Supplied.exists_budgeted (.given e₀ e A₀ A₁) _ _ _ (supplied_given run₀ run₁ coins e₀ e) good

end QL.ModuleLattices
