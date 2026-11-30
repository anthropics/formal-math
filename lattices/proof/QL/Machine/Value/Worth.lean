/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Born

/-! # Results that are worth a function of the exchanges -/

public section

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Quantum ITree Matrix
open scoped ENNReal

variable {Ω α β : Type} {ar : Arity Ω Empty}
  {K : OracleLaw ar} {t : Comp ar.qsig α} {x : Transcript ar} {n w : ℕ} {ψ : Ket n} {f g : α → Transcript ar → ℝ≥0∞}

@[simp] theorem worth_done (a : α) : worth K (.done a) f x ψ = f a x := rfl

theorem worth_call (o q) (k : _ → Comp ar.qsig α) :
    worth K (.ask (.call o) q k) f x ψ = ∑ a, K x o q a * worth K (k a) f (⟨o, q, a⟩ :: x) ψ := rfl

@[simp] theorem worth_abort : worth K (abort : Comp ar.qsig α) f x ψ = 0 := rfl

@[simp] theorem worth_map (φ : β → α) (t : Comp ar.qsig β) :
    worth K (t.map φ) f x ψ = worth K t (fun b => f (φ b)) x ψ := by simp only [worth, val_map]

theorem worth_mono (h : ∀ es a, t.Path es a → ∀ y, f a y ≤ g a y) : worth K t f x ψ ≤ worth K t g x ψ :=
  val_mono good_drawn (fun es a p μ => h es a p μ.1) _

theorem worth_add : worth K t (fun a y => f a y + g a y) x ψ = worth K t f x ψ + worth K t g x ψ :=
    averages_drawn.val_add

theorem worth_mul (c : ℝ≥0∞) : worth K t (fun a y => c * f a y) x ψ = c * worth K t f x ψ := averages_drawn.val_mul c

theorem worth_le {c : ℝ≥0∞} (h : ∀ es a, t.Path es a → ∀ y, f a y ≤ c) : worth K t f x ψ ≤ c :=
  averages_drawn.val_le_const fun es a p μ => h es a p μ.1

theorem worth_sum {ι : Type} (s : Finset ι) (f : ι → α → Transcript ar → ℝ≥0∞) :
    worth K t (fun a y => ∑ i ∈ s, f i a y) x ψ = ∑ i ∈ s, worth K t (f i) x ψ := by
  induction s using Finset.cons_induction with
  | empty => exact le_zero_iff.1 (worth_le (by simp))
  | cons i s hi ih => simp only [Finset.sum_cons, worth_add, ih]

theorem worth_iSup {f : ℕ → α → Transcript ar → ℝ≥0∞} (hf : Monotone f) :
    worth K t (⨆ j, f j) x ψ = ⨆ j, worth K t (f j) x ψ := by
  simp only [worth, ← averages_drawn.val_iSup fun _ _ le a (μ : Seen ar) => hf le a μ.1]
  congr 1
  funext a μ
  simp

/-- A first part on `w` qubits, then a computation that is worth at most `g`. -/
theorem worth_bind_le {k : α → Comp ar.qsig β} {f : β → Transcript ar → ℝ≥0∞} {ψ : Ket w} (ht : t.Scoped w)
    (h : ∀ es a, t.Path es a → ∀ y, ∀ φ : Ket w, worth K (k a) f y φ ≤ g a y) :
    worth K (t.bind k) f x ψ ≤ worth K t g x ψ := by
  rw [worth, val_bind]
  refine (averages_drawn.level.val_le (c := 0) ht ?_).trans_eq (zero_add _)
  rintro es a p ⟨y, _, φ⟩ rfl
  exact (h es a p y φ).trans_eq (zero_add _).symm

theorem worth_const (h : t.Total) (c : ℝ≥0∞) : worth K t (fun _ _ => c) x ψ = c := by
  have := worth_mul (K := K) (t := t) (x := x) (ψ := ψ) (f := fun _ _ => 1) c
  rwa [show worth K t (fun _ _ => 1) x ψ = 1 from val_drawn_one h, mul_one] at this

theorem worth_live : worth K t f x (live ψ) = worth K t f x ψ := by
  induction t generalizing x with
  | done => rfl
  | ask e q k ih =>
    cases e
    case call => simp only [worth_call, ih]
    all_goals simp only [worth, val, drawn, live_of_ne (nsq_live ψ)]

/-- The state counts up to a factor. -/
theorem worth_smul {c : ℂ} (hc : c ≠ 0) : worth K t f x (c • ψ) = worth K t f x ψ := by
  have same {m n} (φ : Ket m) (ψ : Ket n) : share (c • φ) (c • ψ) = share φ ψ := by
    rw [share, nsq_smul, nsq_smul, mul_div_mul_left _ _ (by positivity), share]
  induction t generalizing x n with
  | done => rfl
  | ask e q k ih =>
    by_cases zero : nsq ψ = 0
    · rw [eq_zero_of_nsq zero, smul_zero]
    have ne : nsq (c • ψ) ≠ 0 := by rw [nsq_smul]; positivity
    simp only [worth] at ih
    cases e <;> simp only [worth, val, drawn, live_of_ne zero, live_of_ne ne, mulVec_smul, same, ih]

end QL.Tape
