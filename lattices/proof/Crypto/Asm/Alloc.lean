/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Runs
import Crypto.Machine.Lender
import Crypto.Words.WriteAt

/-! # Allocating qubits

To run code on fresh qubits, host the lender and answer its call by that code. -/

namespace Crypto.Asm.Code

open ITree Prog

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ}

public theorem Runs.alloc {p} {M N : WriteSet} {w k : ℕ} {b : AOp} {c : Code Ω Ξ} {C : Store} {s : Comp Θ α}
    {Q : α → Store → ℕ → Prop} (hk : 0 < k) (hb : b.eval C.aregs = k) (h₀ : 0 ∈ N.aregs) (le : N ≤ M)
    (space : allocSpace k + N.hosted ≤ M.hosted)
    (h : Runs Θ p N (k + w) c C s fun a D n => Q a (D.setAddr 0 0) (allocCost k + n)) :
    Runs Θ p M w (alloc b c) C (s.withFresh k w) Q := by
  obtain ⟨_, a₀, -⟩ := h.all.exists_path
  have total : (Comp.simulate (borrower k w s) k (lend k) none).All fun _ x => x.2.isSome := by
    rw [simulate_lend, all_map, Comp.all_rename]; exact h.all.mono fun _ _ _ => rfl
  refine (map (f := fun x : Unit × Option α => x.2.getD a₀) (host (w := w) (C := C) (v := 0) (ℓ := 0) (n := 0)
    (lv := 0) (H := borrower k w s) (s₀ := none) (Q := fun x => Q (x.2.getD a₀))
    (S := fun x D m => match x with | none => D = C ∧ m = 0 | some a => ∃ n, m = n + 2 ∧ Q a D (allocCost k + n))
    ⟨⟨⟨rfl, rfl, rfl, hb, rfl⟩, by simp [guestSig, Arity.qsig, hb]⟩, rfl, nofun, (runs_lender hk C).partly,
      ⟨rfl, rfl⟩, le, ?space, ?post⟩ (fun _ => total.total)
    (fun _ _ _ _ _ _ => .never rfl) fun _ x D m hS => .qcode ?answer rfl hS)).congr ?meaning
  case answer =>
    cases x
    · obtain ⟨rfl, rfl⟩ := hS
      exact .map (seq_done (h.partly.mono fun a D n hQ => atom h₀ ⟨n, by simp, hQ⟩))
    · exact abort
  case space =>
    rintro _ _ _ rfl
    refine le_trans (add_le_add_left (Nat.cast_le.2 ?_) _) space
    simp [hostCost, frameWords, allocSpace, wt_eq_one]; omega
  case post =>
    rintro _ G _ (_ | a) D m _ path rfl hS
    · cases total.path path
    · obtain ⟨n, rfl, hQ⟩ := hS
      have : (hostCost (lenderSig k) 0 0 0 k 0 ⟨words k + 1, 0⟩ 0).steps + (n + 2) = allocCost k + n := by
        simp [hostCost, entryCost, frameWords, allocCost, Prog.wt_eq]; omega
      simpa [this, readWords, Store.write] using hQ
  case meaning => simp [simulate_lend, Comp.withFresh, Comp.withQubits]

end Crypto.Asm.Code
