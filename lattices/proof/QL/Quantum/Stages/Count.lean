/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Socket
public import QL.Tactic.Small
public import QLStatement.Base.Tie.Circuit.Computed
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Data.Rat.Star
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Mathlib.Data.Nat.Bitwise

/-! # The number of copies of a named circuit -/

public section

namespace QL

open Staged

namespace Staged

variable {A B C A' B' K J : Type} {a : ℕ}

@[simp] theorem count_step (U : Matrix B A ℂ) : (step U).count a = 0 := rfl
@[simp] theorem count_holds (v : A → BinaryTree) : (holds v).count a = 0 := rfl
@[simp] theorem count_measured (v : A → BinaryTree) : (measured v).count a = 0 := rfl
@[simp] theorem count_clean (v : A → BinaryTree) : (clean v).count a = 0 := rfl
@[simp] theorem count_only (v) (alike : A → A → Prop) : (only v alike).count a = 0 := rfl
@[simp] theorem count_map (f : A → B) : (map f).count a = 0 := rfl
@[simp] theorem count_seq (D : Staged A B) (E : Staged B C) : (D ⨾ E).count a = D.count a + E.count a := rfl

@[simp] theorem count_adj (D : Staged A B) : D.adj.count a = D.count a := by
  induction D <;> simp [adj, count, add_comm, *]

@[simp] theorem count_onSnd (D : K → Staged A B) : (onSnd D).count a = ⨆ k, (D k).count a := by simp [onSnd, count]

@[simp] theorem count_controlled [Enc K] (D : K → Staged A B) : (controlled D).count a = ⨆ k, (D k).count a :=
  count_onSnd D

@[simp] theorem count_onFst (D : K → Staged A B) : (onFst D).count a = ⨆ k, (D k).count a := by simp [onFst, count]

theorem count_tensor_le (D : Staged A B) (E : Staged A' B') : (tensor D E).count a ≤ D.count a + E.count a := by
  rw [tensor, count_seq, count_onFst, count_onSnd]
  exact add_le_add iSup_const_le iSup_const_le

theorem count_each_le (n : ℕ) (D : Fin n → Staged A B) : (each n D).count a ≤ ∑ k, (D k).count a := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [each, count_seq, count_map, zero_add, add_zero, Fin.sum_univ_succ]
    exact (count_tensor_le ..).trans (add_le_add_right (ih _) _)

@[simp] theorem count_given [Enc K] (v : K) (D : K → Staged A B) : (given v D).count a = ⨆ k, (D k).count a := by
  simp [given]

@[simp] theorem count_writes [Enc K] (f : A → B) (v : B → K) : (writes f v).count a = 0 := by simp [writes]

@[simp] theorem count_tidy [Enc A] [Enc B] (D : Staged A B) : (tidy D).count a = D.count a := by simp [tidy]

@[simp] theorem count_through (f : A → B) (D : Staged B B) : (through f D).count a = D.count a := by simp [through]

/-! Circuits that contain no copy. -/

theorem count_tensor_eq_zero {D : Staged A B} {E : Staged A' B'} (h : D.count a = 0) (h' : E.count a = 0) :
    (tensor D E).count a = 0 := by simpa [h, h'] using count_tensor_le (a := a) D E

theorem count_each_eq_zero {n : ℕ} {D : Fin n → Staged A B} (h : ∀ k, (D k).count a = 0) : (each n D).count a = 0 := by
  simpa [h] using count_each_le (a := a) n D

theorem count_eachOf_eq_zero [Enumeration J] {D : J → Staged A B} (h : ∀ j, (D j).count a = 0) :
    (eachOf D).count a = 0 := by
  simp [eachOf, count_each_eq_zero, h]

theorem count_each [Nonempty A] [Nonempty B] (n : ℕ) (D : Staged A B) :
    (each n fun _ => D).count a = n * D.count a := by
  induction n with
  | zero => simp [each]
  | succ n ih => simp [each, tensor, Fin.tail_def, ih, add_mul, add_comm]

theorem count_rounds_eq_zero {n : ℕ} {C : Fin n → Staged A A} (h : ∀ l, (C l).count a = 0) :
    (rounds n C).count a = 0 := by
  have part (V : ℕ → Staged A A) (hV : ∀ l, (V l).count a = 0) (k : ℕ) : (iter (S := fun _ => A) V k).count a = 0 := by
    induction k <;> simp [iter, *]
  refine part _ (fun l => ?_) n
  split
  exacts [h _, rfl]

theorem count_appending_eq_zero {D : ℕ → List K → Staged Unit K} (h : ∀ k l, (D k l).count a = 0) (n : ℕ) :
    (appending D n).count a = 0 := by induction n <;> simp [appending, *]

/-! ## The least number of copies -/

@[simp] theorem least_holds (v : A → BinaryTree) : (holds v).least a = 0 := rfl
@[simp] theorem least_only (v) (alike : A → A → Prop) : (only v alike).least a = 0 := rfl
@[simp] theorem least_map (f : A → B) : (map f).least a = 0 := rfl
@[simp] theorem least_seq (D : Staged A B) (E : Staged B C) : (D ⨾ E).least a = D.least a + E.least a := rfl

@[simp] theorem least_adj (D : Staged A B) : D.adj.least a = D.least a := by
  induction D <;> simp [adj, least, add_comm, *]

@[simp] theorem least_onSnd (D : K → Staged A B) : (onSnd D).least a = ⨅ k, (D k).least a := by simp [onSnd, least]

@[simp] theorem least_controlled [Enc K] (D : K → Staged A B) : (controlled D).least a = ⨅ k, (D k).least a :=
  least_onSnd D

@[simp] theorem least_onFst (D : K → Staged A B) : (onFst D).least a = ⨅ k, (D k).least a := by simp [onFst, least]

@[simp] theorem least_given [Enc K] (v : K) (D : K → Staged A B) : (given v D).least a = ⨅ k, (D k).least a := by
  simp [given]

private theorem le_least_each (n : ℕ) (D : Staged A B) : n * D.least a ≤ (each n fun _ => D).least a := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [each, tensor, least_seq, least_map, least_onFst, least_onSnd, zero_add, add_zero, Nat.cast_succ,
      add_mul, one_mul, add_comm (_ * _)]
    exact add_le_add (le_iInf fun _ => le_rfl) (le_iInf fun _ => ih)

/-- If the circuit reaches a basis state, some contents of the controls occur. -/
theorem least_le_count {D : Staged A B} {x y} (h : D.mat y x ≠ 0) : D.least a ≤ D.count a := by
  classical
  induction D with
  | step | holds | only | measured => rfl
  | seq _ _ ih ih' =>
    obtain ⟨_, via⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
    exact add_le_add (ih (right_ne_zero_of_mul via)) (ih' (left_ne_zero_of_mul via))
  | ctl D ih =>
    obtain ⟨k, x⟩ := x
    obtain ⟨k', y⟩ := y
    obtain rfl : k' = k := by_contra fun off => h (Matrix.blockDiagonal'_apply_ne _ _ _ off)
    have block := (Matrix.blockDiagonal'_apply_eq ..).symm.trans_ne h
    exact (iInf_le _ k').trans ((ih k' block).trans (le_iSup (fun k => (D k).count a) k'))
  | named _ _ ih => exact add_le_add_right (ih h) _
  | guarded _ _ _ ih | settled _ ih => exact ih h

/-! ## Both numbers at once -/

/-- Whatever the controls hold, `D` contains at least `lo` and at most `hi` copies of the circuit `name`. -/
structure Applies (D : Staged A B) (name : ℕ) (lo hi : ℕ∞) : Prop where
  le_least : lo ≤ D.least name
  count_le : D.count name ≤ hi

namespace Applies

variable {D : Staged A B} {E : Staged B C} {lo hi lo' hi' : ℕ∞}

theorem self (D : Staged A B) : D.Applies a (D.least a) (D.count a) := ⟨le_rfl, le_rfl⟩

theorem never (h : D.count a = 0) : D.Applies a 0 0 := ⟨zero_le, h.le⟩

theorem once (h : D.count a = 0) : (named a D).Applies a 1 1 := ⟨by simp [least], by simp [count, h]⟩

theorem mono (h : D.Applies a lo hi) (le : lo' ≤ lo) (le' : hi ≤ hi') : D.Applies a lo' hi' :=
  ⟨le.trans h.le_least, h.count_le.trans le'⟩

theorem before (h : D.Applies a lo hi) (plain : E.count a = 0) : (D ⨾ E).Applies a lo hi :=
  ⟨le_add_right h.le_least, by simpa [plain] using h.count_le⟩

theorem after {E : Staged C A} (h : D.Applies a lo hi) (plain : E.count a = 0) : (E ⨾ D).Applies a lo hi :=
  ⟨le_add_left h.le_least, by simpa [plain] using h.count_le⟩

protected theorem each (h : D.Applies a lo hi) (n : ℕ) : (each n fun _ => D).Applies a (n * lo) (n * hi) :=
  ⟨(mul_le_mul_right h.le_least _).trans (le_least_each ..),
    (count_each_le ..).trans (by simpa using mul_le_mul_right h.count_le _)⟩

end Applies

end Staged

namespace Trial

variable {Y Z : Type} {n m : ℕ} {lo hi lo' hi' : ℕ∞} {R : Trial Y}

theorem applies_born {C : Staged Unit Z} (h : C.Applies n lo hi) (out : Z → Y) : (born C out).circuit.Applies n lo hi :=
  ⟨h.le_least, h.count_le⟩

theorem applies_leaving (h : R.circuit.Applies n lo hi) {c} : (R.leaving c).circuit.Applies n lo hi := h

theorem applies_shown (h : R.circuit.Applies n lo hi) {v : Y → BinaryTree} : (R.shown v).circuit.Applies n lo hi :=
  h.before rfl

theorem applies_measured (h : R.circuit.Applies n lo hi) {v : Y → BinaryTree} :
    (R.measured v).circuit.Applies n lo hi :=
  (applies_shown h).before rfl

theorem applies_compute [Enc Z] (h : R.circuit.Applies n lo hi) {f : Y → Z} : (R.compute f).circuit.Applies n lo hi :=
  h.before rfl

theorem applies_bind {L : Y → Trial Z} (h : R.circuit.Applies n lo hi) (h' : ∀ y, (L y).circuit.Applies n lo' hi') :
    (R.bind L).circuit.Applies n (lo + lo') (hi + hi') := by
  constructor
  · simpa [bind, least] using add_le_add h.le_least (le_iInf fun t => (h' (R.out t)).le_least)
  · simpa [bind, count] using add_le_add h.count_le (iSup_le fun t => (h' (R.out t)).count_le)

theorem applies_before {L : Y → Trial Z} (h : R.circuit.Applies n lo hi) (plain : ∀ y, (L y).circuit.Applies n 0 0) :
    (R.bind L).circuit.Applies n lo hi := by
  simpa using applies_bind h plain

theorem applies_each [Enc Y] {R : Fin m → Trial Y} (h : ∀ i, (R i).circuit.Applies n lo hi) :
    (each m R).circuit.Applies n (m * lo) (m * hi) := by
  induction m with
  | zero => simpa using Applies.never rfl
  | succ m ih =>
    rw [Nat.cast_succ, add_one_mul, add_one_mul]
    exact applies_bind (ih fun i => h i.castSucc) fun _ => h (.last m)

theorem applies_iter {L : ℕ → Y → Trial Y} {c c' : ℕ → ℕ∞} (h : R.circuit.Applies n lo hi)
    (h' : ∀ l y, (L l y).circuit.Applies n (c l) (c' l)) (k : ℕ) : (iter (S := fun _ => Y) R L k).circuit.Applies n
      (lo + ∑ l ∈ Finset.range k, c l) (hi + ∑ l ∈ Finset.range k, c' l) := by
  induction k with
  | zero => simpa [iter] using h
  | succ k ih =>
    simp only [Finset.sum_range_succ, ← add_assoc]
    exact applies_bind ih (h' k)

theorem applies_knowing [Enc Y] {v : Y} {L : Y → Trial Z} (h : ∀ y, (L y).circuit.Applies n lo hi) :
    (knowing v L).circuit.Applies n lo hi := by
  constructor
  · simpa [knowing, heldBy, least] using fun y => (h y).le_least
  · simpa [knowing, heldBy, count] using fun y => (h y).count_le

/-- A circuit with a law of its output reaches a basis state. -/
theorem HasLaw.least_le_count {μ : PMF Y} (h : R.HasLaw μ) : R.circuit.least n ≤ R.circuit.count n := by
  obtain ⟨y, occurs⟩ := μ.support_nonempty
  obtain ⟨t, term⟩ := not_forall.1 (mt ENNReal.tsum_eq_zero.2 ((h y).symm.trans_ne occurs))
  exact Staged.least_le_count (x := ()) (y := t) fun zero => term (by simp [amp, zero])

end Trial

end QL
