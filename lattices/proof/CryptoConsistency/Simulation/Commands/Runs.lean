/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Commands.Cmd
import Mathlib.Tactic.Ring

/-! # Runs of commands

`Exec` is the run relation of every layer, with its rules; `Exec.bind` carries a run down to the layer below. A run
counts the turns of its loops only: in `m` turns a command `c` makes at most `c.len * (m + 1)` steps. -/

namespace Crypto.Complexity.Commands

variable {A A' σ σ' S S' : Type}

/-- From `s` to `s'` in at most `m` turns of loops; states acted on (not the last) are in `P`. -/
public inductive Exec (M : Layer A σ S) (P : S → Prop) : Cmd A σ → S → S → ℕ → Prop
  | skip {s m} : Exec M P .skip s s m
  | act {a s m} (h : P s) : Exec M P (.act a) s (M.step a s) m
  | seq {c d s s₁ s₂ m n} (h : Exec M P c s s₁ m) (h' : Exec M P d s₁ s₂ n) : Exec M P (.seq c d) s s₂ (m + n)
  | yes {t c d s s' m} (ht : t (M.ctl s) = true) (h : Exec M P c s s' m) : Exec M P (.ite t c d) s s' m
  | no {t c d s s' m} (ht : t (M.ctl s) = false) (h : Exec M P d s s' m) : Exec M P (.ite t c d) s s' m
  | done {t c s m} (ht : t (M.ctl s) = false) : Exec M P (.loop t c) s s m
  | again {t c s s₁ s₂ m n} (ht : t (M.ctl s) = true) (h : Exec M P c s s₁ m) (h' : Exec M P (.loop t c) s₁ s₂ n) :
      Exec M P (.loop t c) s s₂ (m + n + 1)

/-- A run of which only the turns are counted. -/
public abbrev Run (M : Layer A σ S) : Cmd A σ → S → S → ℕ → Prop := Exec M fun _ => True

namespace Exec

variable {M : Layer A σ S} {M' : Layer A' σ' S'} {P Q : S → Prop} {P' : S' → Prop} {c d : Cmd A σ}
  {s s' s₁ : S} {m n : ℕ}

/-- More turns and more states may be allowed. -/
public theorem weaken (h : Exec M P c s s' m) (hP : ∀ s, P s → Q s) (k : ℕ) : Exec M Q c s s' (m + k) := by
  induction h generalizing k with
  | skip => exact .skip
  | act h => exact .act (hP _ h)
  | seq _ _ ih ih' => exact Nat.add_assoc .. ▸ .seq (ih 0) (ih' k)
  | yes ht _ ih => exact .yes ht (ih k)
  | no ht _ ih => exact .no ht (ih k)
  | done ht => exact .done ht
  | again ht _ _ ih ih' => exact Nat.add_right_comm _ k 1 ▸ Nat.add_assoc _ _ k ▸ .again ht (ih 0) (ih' k)

/-- More turns may be allowed. -/
public theorem mono (h : Exec M P c s s' m) (le : m ≤ n) : Exec M P c s s' n :=
  Nat.add_sub_cancel' le ▸ h.weaken (fun _ => id) _

/-- The last state and the count, restated. -/
public theorem as {s'' : S} (h : Exec M P c s s' m) (e : s' = s'') (le : m ≤ n) : Exec M P c s s'' n := e ▸ h.mono le

/-- Both arms run; the test chooses. -/
public theorem ite {t : σ → Bool} {s₂ : S} (h : Exec M P c s s₁ m) (h' : Exec M P d s s₂ n) :
    Exec M P (.ite t c d) s (if t (M.ctl s) then s₁ else s₂) (m + n) := by
  cases ht : t (M.ctl s)
  exacts [.no ht (h'.mono (Nat.le_add_left ..)), .yes ht (h.mono (Nat.le_add_right ..))]

/-- The first state is acted on, or it is the last. -/
public theorem first (h : Exec M P c s s' m) (last : P s') : P s := by
  induction h with
  | skip | done => exact last
  | act h => exact h
  | seq _ _ ih ih' | again _ _ _ ih ih' => exact ih (ih' last)
  | yes _ _ ih | no _ _ ih => exact ih last

/-- A command without loops runs to its value. -/
public theorem loopFree (h : c.loopFree = true) (s : S) : Run M c s (c.eval M s) 0 := by
  induction c generalizing s with
  | skip => exact .skip
  | act => exact .act trivial
  | seq c d ih ih' => exact have h := Bool.and_eq_true_iff.1 h; (ih h.1 s).seq (ih' h.2 _)
  | ite t c d ih ih' =>
    have h := Bool.and_eq_true_iff.1 h
    rw [Cmd.eval]
    cases ht : t (M.ctl s)
    exacts [.no ht (ih' h.2 s), .yes ht (ih h.1 s)]
  | loop => cases h

/-- A line, then on. -/
public theorem line (hc : c.loopFree = true) (h : Run M d (c.eval M s) s' m) : Run M (.seq c d) s s' m :=
  Nat.zero_add m ▸ (Exec.loopFree hc s).seq h

/-- The loop rule: `I n` holds while `n` turns are to come, each a run of `k` inner turns. -/
public theorem loop {t : σ → Bool} {I : ℕ → S → Prop} {k : ℕ} (stop : ∀ s, I 0 s → t (M.ctl s) = false)
    (turn : ∀ n s, I (n + 1) s → t (M.ctl s) = true ∧ ∃ s', Exec M P c s s' k ∧ I n s') (h : I m s) :
    ∃ s', Exec M P (.loop t c) s s' (m * (k + 1)) ∧ I 0 s' := by
  induction m generalizing s with
  | zero => exact ⟨s, .done (stop s h), h⟩
  | succ m ih =>
    obtain ⟨yes, s₁, run, next⟩ := turn m s h
    obtain ⟨s', rest, last⟩ := ih next
    exact ⟨s', (again yes run rest).mono (by rw [Nat.succ_mul]; omega), last⟩

/-- The same along given states `τ 0, …, τ n`. -/
public theorem along {t : σ → Bool} {k : ℕ} (τ : ℕ → S) (stop : t (M.ctl (τ n)) = false)
    (turn : ∀ i < n, t (M.ctl (τ i)) = true ∧ Exec M P c (τ i) (τ (i + 1)) k) :
    Exec M P (.loop t c) (τ 0) (τ n) (n * (k + 1)) := by
  obtain ⟨_, run, _, last, rfl⟩ := loop (M := M) (P := P) (t := t) (c := c) (k := k)
    (I := fun j s => ∃ i, i + j = n ∧ s = τ i) (m := n)
    (by rintro _ ⟨_, rfl, rfl⟩; exact stop)
    (by rintro j _ ⟨i, e, rfl⟩; exact ⟨(turn i (by omega)).1, _, (turn i (by omega)).2, i + 1, by omega, rfl⟩)
    ⟨0, Nat.zero_add n, rfl⟩
  exact last ▸ run

/-! A run of `c` in `m` turns makes at most `c.len * (m + 1)` steps. How this bound adds up: -/

/-- Two commands in sequence. -/
public theorem steps_add (a b m n : ℕ) : a * (m + 1) + b * (n + 1) ≤ (a + b) * (m + n + 1) := by
  have : (a + b) * (m + n + 1) = a * (m + 1) + b * (n + 1) + (a * n + b * m) := by ring
  omega

/-- A test, one turn, and the rest of the loop. -/
public theorem steps_again (a m n : ℕ) : a * (m + 1) + (a + 1) * (n + 1) + 1 ≤ (a + 1) * (m + n + 1 + 1) := by
  have : (a + 1) * (m + n + 1 + 1) = a * (m + 1) + (a + 1) * (n + 1) + 1 + m := by ring
  omega

/-- A test and one of two arms. -/
public theorem steps_le (a b m : ℕ) :
    a * (m + 1) + 1 ≤ (a + b + 1) * (m + 1) ∧ b * (m + 1) + 1 ≤ (a + b + 1) * (m + 1) := by
  have : (a + b + 1) * (m + 1) = a * (m + 1) + b * (m + 1) + m + 1 := by ring
  omega

/-- Refinement: if each action is carried out below in `k` turns, so is the command. -/
public theorem bind {π : σ' → σ} {f : A → Cmd A' σ'} {R : S → S' → Prop} {k : ℕ}
    (ctl : ∀ {s t}, R s t → π (M'.ctl t) = M.ctl s) (h : Exec M P c s s' m)
    (impl : ∀ a ∈ c.acts, ∀ s t, P s → R s t → ∃ t', Exec M' P' (f a) t t' k ∧ R (M.step a s) t') {t : S'}
    (ht : R s t) : ∃ t', Exec M' P' (c.bind π f) t t' (m + c.len * (m + 1) * k) ∧ R s' t' := by
  induction h generalizing t with
  | skip => exact ⟨t, .skip, ht⟩
  | @act _ _ m h =>
    obtain ⟨t', e, r⟩ := impl _ (.head _) _ t h ht
    exact ⟨t', e.mono (le_add_left (Nat.le_mul_of_pos_left _ (by simp [Cmd.len]))), r⟩
  | @seq c d _ _ _ m n _ _ ih ih' =>
    obtain ⟨_, e, r⟩ := ih (fun a ha => impl a (List.mem_append_left _ ha)) ht
    obtain ⟨_, e', r'⟩ := ih' (fun a ha => impl a (List.mem_append_right _ ha)) r
    have := Nat.add_mul .. ▸ Nat.mul_le_mul_right k (steps_add c.len d.len m n)
    exact ⟨_, (e.seq e').mono (by rw [Cmd.len]; omega), r'⟩
  | @yes _ c d _ _ m test _ ih =>
    obtain ⟨_, e, r⟩ := ih (fun a ha => impl a (List.mem_append_left _ ha)) ht
    have := Nat.add_mul .. ▸ Nat.mul_le_mul_right k (steps_le c.len d.len m).1
    exact ⟨_, .yes ((congrArg _ (ctl ht)).trans test) (e.mono (by rw [Cmd.len]; omega)), r⟩
  | @no _ c d _ _ m test _ ih =>
    obtain ⟨_, e, r⟩ := ih (fun a ha => impl a (List.mem_append_right _ ha)) ht
    have := Nat.add_mul .. ▸ Nat.mul_le_mul_right k (steps_le c.len d.len m).2
    exact ⟨_, .no ((congrArg _ (ctl ht)).trans test) (e.mono (by rw [Cmd.len]; omega)), r⟩
  | done test => exact ⟨t, .done ((congrArg _ (ctl ht)).trans test), ht⟩
  | @again _ c _ _ _ m n test _ _ ih ih' =>
    obtain ⟨_, e, r⟩ := ih impl ht
    obtain ⟨_, e', r'⟩ := ih' impl r
    have := Nat.add_mul .. ▸ Nat.add_mul .. ▸ Nat.mul_le_mul_right k (steps_again c.len m n)
    rw [Cmd.len] at e' ⊢
    exact ⟨_, (Exec.again ((congrArg _ (ctl ht)).trans test) e e').mono (by omega), r'⟩

end Exec

end Crypto.Complexity.Commands
