/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Exec
public import Crypto.Asm.Runs
public import Crypto.Comp.Outside

/-! # Code without effects runs as it executes -/

namespace Crypto.Asm

open Prog Code

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M N : WriteSet} {w n : ℕ} {C D : Store}
  {Q : α → Store → ℕ → Prop} {tot : Prop}

public theorem Code.Exec.runs {c : Code Empty Empty} (h : c.Exec M C D n) {a : α} (hM : M ≤ N) (hQ : Q a D n) :
    c.lift.Runs Θ p N w C (.done a) Q tot := by
  induction h generalizing α with
  | skip => exact .skip hQ
  | atom hu => exact .atom (hu.mono hM) hQ
  | seq _ _ ih₁ ih₂ => exact .seq_pure (ih₁ (ih₂ hQ))
  | exit ht => exact .loop_exit ht hQ
  | round ht _ _ ih₁ ih₂ => exact .whileNot_pure ht (ih₁ (ih₂ hQ))

/-- A run without names is a run among any names. -/
public theorem Code.Runs.lift {c : Code Empty Empty} {p₀} {s : Comp noOracle α}
    (h : c.Runs noOracle p₀ M w C s Q tot) : c.lift.Runs Θ p M w C (Comp.nameless Θ s) Q tot :=
  Code.Runs.mapNames (p' := p) (Comp.noNames Θ) (by rwa [Subsingleton.elim (_ ∘ _) p₀])

public theorem Block.Exec.runs {b : Block} {T K : ℕ} {c : Code Ω Ξ} {s : Comp Θ α} (h : b.Exec M T C D K) (hM : M ≤ N)
    (hc : ∀ n ≤ b.cost T K, c.Runs Θ p N w D s (after n Q) tot) : (b.andThen c).Runs Θ p N w C s Q tot := by
  obtain ⟨n, hn, h⟩ := h
  replace hc := hc n hn
  clear hn
  induction b generalizing C n Q with
  | nil => cases h; exact hc.mono fun _ _ _ h => by simpa only [after, Nat.zero_add] using h
  | cons _ _ ih =>
    cases h with | seq h₁ h₂ =>
    exact .seq_pure (h₁.runs hM (ih _ h₂ (hc.mono fun _ _ _ h => by simpa only [after, Nat.add_assoc] using h)))

end Crypto.Asm
