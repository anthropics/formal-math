/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Basic

/-! # The worst answer and the number of qubits, as valuations -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree
open scoped ENNReal

universe u

variable {Ω Ξ : Type} {α : Type u} {Θ : QSig Ω Ξ} {t : Comp Θ α} {c : ℝ≥0∞}

/-! ## The worst answer -/

/-- The worst answer. -/
@[expose] noncomputable def worst (Θ : QSig Ω Ξ) : FnT (effSig Θ) Unit := fun _ f _ => ⨆ a, f a ()

theorem good_worst : (worst Θ).Good ⊤ :=
  ⟨fun _ _ g _ h _ => iSup_le fun a => (h a trivial ()).trans (add_le_add le_rfl (le_iSup (fun a => g a ()) a))⟩

theorem le_val_worst {f : α → Unit → ℝ≥0∞} {es a} (p : t.Path es a) : f a () ≤ val (worst Θ) t f () := by
  induction p with
  | done => rfl
  | ask r _ ih => exact le_iSup_of_le r ih

theorem val_worst_le {f : α → Unit → ℝ≥0∞} (h : ∀ es a, t.Path es a → f a () ≤ c) : val (worst Θ) t f () ≤ c := by
  induction t with
  | done => exact h _ _ (.done _)
  | ask e q k ih => exact iSup_le fun a => ih a fun _ _ p => h _ _ (.ask a p)

/-! ## The number of qubits -/

/-- Infinite if more than `N` qubits may be in use; the state is their number. -/
@[expose] noncomputable def tall (Θ : QSig Ω Ξ) (N : ℕ∞) : FnT (effSig Θ) ℕ := fun q f top =>
  ⨅ _ : topAfter top q.1 q.2 ≤ N, ⨆ a, f a (topAfter top q.1 q.2)

theorem level_tall {N : ℕ∞} : Level (tall Θ N) id := fun e q f g c top h => by
  simp only [tall, ENNReal.add_iInf]
  exact iInf_mono fun _ => iSup_le fun a => (h a _ rfl).trans (add_le_add le_rfl (le_iSup (g · _) a))

theorem qubitsWithin_of_val_tall {N : ℕ∞} {top : ℕ} {f : α → ℕ → ℝ≥0∞} (le : top ≤ N) (h : val (tall Θ N) t f top < ⊤) :
    QubitsWithin N top t := by
  induction t generalizing top with
  | done => exact le
  | ask e q k ih =>
    obtain ⟨le', h⟩ := iInf_lt_iff.1 h
    exact ⟨le, fun a => ih a le' ((le_iSup (fun a => val (tall Θ N) (k a) f _) a).trans_lt h)⟩

theorem val_tall_eq_zero {N : ℕ∞} {top : ℕ} (ht : t.Total) (h : QubitsWithin N top t) :
    val (tall Θ N) t (fun _ _ => 0) top = 0 := by
  induction t generalizing top with
  | done => rfl
  | ask e q k ih =>
    obtain ⟨a⟩ := ht.nonempty
    exact le_zero_iff.1 (iInf_le_of_le (h.2 a).le (iSup_le fun a => (ih a (ht.next a) (h.2 a)).le))

end QL.Tape
