/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.GuardSound
public import Crypto.Comp.Loop
import Crypto.Asm.Lift

/-! # Loops of structured code run as the loops of computations -/

namespace Crypto.Asm

open ITree Crypto.Comp
open Prog (Store)

/-- Repeat `body` while the guard holds. -/
@[expose] public def Guard.while {Ω Ξ : Type} (g : Guard) (body : Code Ω Ξ) : Code Ω Ξ :=
  g.pre.andThen <| if g.pos then .ite g.test (.doWhile (.seq body g.pre.code) g.test) .skip
    else .whileNot g.test (.seq body g.pre.code)

/-- The steps of one evaluation of the guard with the jump that follows. -/
@[expose] public def Guard.roundCost (g : Guard) (T N : ℕ) : ℕ := g.cost T N + (1 - g.test.size)

variable {Ω Ξ σ : Type} {Θ : QSig Ω Ξ} {p : Prices Ω Ξ} {M : WriteSet} {w N : ℕ} {c : σ → Bool} {f : σ → Comp Θ σ}
  {b : Code Ω Ξ} {I : ℕ → σ → Store → Prop} {s : σ} {D : Store}

/-- A loop whose test holds after `n` rounds, or once the body has met `c`. `I i x D m` holds before round `i`, after
`m` steps that are counted apart; a round takes at most `R` other steps, and leaving early `L` more. -/
public theorem Code.runs_forUntil {α : Type} {n : ℕ} {t : Test} {g : Fin n → α → Comp Θ α}
    {c : Fin n → α → Prop} {I : ℕ → α → Store → ℕ → Prop} {J : α → Store → ℕ → Prop} {R L : ℕ} {x : α}
    (tested : ∀ i ≤ n, ∀ x D m, I i x D m → (t.Holds D ↔ i = n)) (last : ∀ x D m, I n x D m → J x D m)
    (leave : ∀ (i : Fin n) x D m, I i x D m → c i x →
      b.Runs Θ p M w D (.done ()) fun _ D' k => t.Holds D' ∧ J x D' m ∧ t.size + k + 1 ≤ R + L)
    (round : ∀ (i : Fin n) x D m, I i x D m → ¬c i x →
      b.Runs Θ p M w D (g i x) fun x' D' k => ∃ m', I (i + 1) x' D' (m + m') ∧ t.size + k + 1 ≤ R + m')
    (start : I 0 x D 0) : (Code.whileNot t b).Runs Θ p M w D (forUntil c g x) fun x' D' k =>
      ∃ m, J x' D' m ∧ k ≤ t.size + n * R + L + m := by
  classical
  -- The last `k` rounds.
  suffices ∀ k i (h : i + k = n) x D m, I i x D m → (Code.whileNot t b).Runs Θ p M w D
      (forUntil (fun j : Fin k => c ⟨i + j, by omega⟩) (fun j => g ⟨i + j, by omega⟩) x) fun x' D' l =>
        ∃ m', J x' D' m' ∧ m + l ≤ t.size + k * R + L + m' from
    ((this n 0 (Nat.zero_add _) x D 0 start).mono fun _ _ _ ⟨m, h, le⟩ => ⟨m, h, by omega⟩).congr (by simp)
  intro k
  induction k with
  | zero => exact fun i hi x D m h => .loop_exit ((tested i hi.le x D m h).2 hi) ⟨m, last x D m (hi ▸ h), by omega⟩
  | succ k ih =>
    intro i hi x D m h
    have again : ¬t.Holds D := mt (tested i (by omega) x D m h).1 (by omega)
    rw [forUntil_succ]
    split <;> rename_i hc
    · refine .whileNot_pure again
        ((leave ⟨i, by omega⟩ x D m h hc).mono fun _ D' l ⟨holds, ended, steps⟩ => ?_)
      exact .loop_exit holds ⟨m, ended, by rw [Nat.succ_mul]; omega⟩
    · refine .whileNot_body again ((round ⟨i, by omega⟩ x D m h hc).mono fun x' D' l ⟨m', next, steps⟩ => ?_)
      refine ((ih (i + 1) (by omega) x' D' _ next).mono fun _ _ _ ⟨m₂, h, le⟩ => ⟨m₂, h, ?_⟩).congr ?_
      · simp [Nat.add_assoc, Nat.add_comm 1]
      · rw [Nat.succ_mul]; omega

/-! `I i` holds after `i` rounds; a round with its test takes at most `X` steps. -/

section Rounds

variable {t : Test} {X i : ℕ}
  (round : ∀ i s D, I i s D → c s → b.Runs Θ p M w D (f s) fun s' D' m => I (i + 1) s' D' ∧ m + t.size + 1 ≤ X)
  (ends : EndsWithin c f N s) (inv : I i s D)
include round ends inv

/-- The test follows the body and holds where `c` does. -/
theorem Code.runs_doWhile (tested : ∀ i s D, I i s D → (t.Holds D ↔ c s)) (hc : c s) :
    (Code.doWhile b t).Runs Θ p M w D (whileM c f N s) fun s' D' m => ∃ k ≤ N, I (i + k) s' D' ∧ m ≤ k * X := by
  induction N generalizing i s D with
  | zero => exact absurd (hc.symm.trans ends.result) nofun
  | succ N ih =>
    rw [whileM_succ hc]
    refine .loop_body' id (round i s D inv hc).and_path ?again ?stop
    case again =>
      rintro s' D' m ⟨⟨inv', steps⟩, _, path⟩ holds
      exact (ih (ends.step hc path) inv' ((tested _ _ _ inv').1 holds)).mono fun _ _ _ ⟨k, hk, last, rest⟩ =>
        ⟨k + 1, by omega, by rwa [Nat.add_right_comm] at last, by simp only [Test.size, Nat.succ_mul] at *; omega⟩
    case stop =>
      rintro s' D' m ⟨⟨inv', steps⟩, -⟩ fails
      rw [whileM_of_false (Bool.eq_false_iff.2 (mt (tested _ _ _ inv').2 fails))]
      exact ⟨s', rfl, 1, by omega, inv', by simp only [Test.size] at *; omega⟩

/-- The test precedes the body and holds where `c` fails. -/
theorem Code.runs_whileNot (tested : ∀ i s D, I i s D → (t.Holds D ↔ ¬c s)) :
    (Code.whileNot t b).Runs Θ p M w D (whileM c f N s) fun s' D' m =>
      ∃ k ≤ N, I (i + k) s' D' ∧ m ≤ t.size + k * X := by
  induction N generalizing i s D with
  | zero =>
    exact .loop_exit ((tested _ _ _ inv).2 (Bool.eq_false_iff.1 ends.result)) ⟨0, le_rfl, inv, Nat.le_add_right ..⟩
  | succ N ih =>
    by_cases hc : c s
    · rw [whileM_succ hc]
      refine .whileNot_body (fun holds => (tested _ _ _ inv).1 holds hc) ((round i s D inv hc).and_path.mono ?_)
      rintro s' D' m ⟨⟨inv', steps⟩, _, path⟩
      exact (ih (ends.step hc path) inv').mono fun _ _ _ ⟨k, hk, last, rest⟩ =>
        ⟨k + 1, by omega, by rwa [Nat.add_right_comm] at last, by rw [Nat.succ_mul]; omega⟩
    · rw [whileM_of_false (Bool.eq_false_iff.2 hc)]
      exact .loop_exit ((tested _ _ _ inv).2 hc) ⟨0, Nat.zero_le _, inv, Nat.le_add_right ..⟩

end Rounds

/-- The loop of a guard that decides `c`, from a state in which it ends; only the rounds made are paid for. -/
public theorem Guard.runs_while {g : Guard} {td ta T A B : ℕ} (hM : .temps td ta ≤ M)
    (kept : ∀ i s D D', I i s D → Agree (temps td ta) D D' → I i s D')
    (decides : ∀ i s D, I i s D → g.Decides td ta T A D (c s))
    (round : ∀ i s D, I i s D → c s → b.Runs Θ p M w D (f s) fun s' D' m => I (i + 1) s' D' ∧ m ≤ B)
    (ends : EndsWithin c f N s) (start : I 0 s D) : (g.while b).Runs Θ p M w D (whileM c f N s) fun s' D' m =>
      ∃ i ≤ N, I i s' D' ∧ m ≤ g.roundCost T A + i * (B + g.roundCost T A) := by
  have short : g.pre.cost T A + g.test.size + 1 ≤ g.roundCost T A := by
    have := g.le_cost T A
    rw [roundCost]; omega
  let Tested i s D := I i s D ∧ (g.test.Holds D ↔ (c s = true ↔ g.pos))
  have test {i s D} (h : I i s D) : ∃ D', g.pre.Exec (.temps td ta) T D D' A ∧ Tested i s D' :=
    (decides i s D h).imp fun D' ⟨run, holds⟩ => ⟨run, kept i s D D' h run.agree, holds⟩
  have body i s D (h : Tested i s D) (hc : c s) : (Code.seq b g.pre.code).Runs Θ p M w D (f s) fun s' D' m =>
      Tested (i + 1) s' D' ∧ m + g.test.size + 1 ≤ B + g.roundCost T A := by
    refine .seq_done ((round i s D h.1 hc).mono fun s' D₁ m ⟨inv, steps⟩ => ?_)
    obtain ⟨D', again, tested⟩ := test inv
    exact again.runs hM fun _ _ => .skip ⟨tested, by omega⟩
  obtain ⟨D', first, tested⟩ := test start
  refine first.runs hM fun m hm => ?_
  split
  · next pos =>
    by_cases hc : c s
    · refine .ite_pos (tested.2.2 (iff_of_true hc pos))
        ((Code.runs_doWhile body ends tested (fun _ _ _ h => by simpa [pos] using h.2) hc).mono ?_)
      exact fun _ _ _ ⟨k, hk, last, steps⟩ => ⟨k, hk, Nat.zero_add k ▸ last.1, by omega⟩
    · rw [whileM_of_false (Bool.eq_false_iff.2 hc)]
      exact .ite_neg (fun holds => hc ((tested.2.1 holds).2 pos)) (.skip ⟨0, N.zero_le, tested.1, by omega⟩)
  · next neg =>
    exact (Code.runs_whileNot body ends tested fun _ _ _ h => by simpa [neg] using h.2).mono
      fun _ _ _ ⟨k, hk, last, steps⟩ => ⟨k, hk, Nat.zero_add k ▸ last.1, by omega⟩

end Crypto.Asm
