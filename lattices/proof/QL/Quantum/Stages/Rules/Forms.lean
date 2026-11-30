/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Gates
public import QL.Quantum.Stages.Rules.Basic

/-! # Registers that are regrouped, values that are computed and uncomputed, rounds -/

public section

namespace QL

open Crypto Matrix
open scoped Kronecker

namespace Staged

variable {A B C K : Type}

/-! ## The operators; no register need be finite -/

theorem mat_map_seq (f : A → B) (D : Staged B C) : (map f ⨾ D).mat = D.mat.submatrix id f := by
  ext c a
  refine (finsum_eq_single _ (f a) fun b hb => ?_).trans ?_ <;> simp [map, *]

theorem mat_seq_adj_map (D : Staged A B) (g : C → B) : (D ⨾ (map g).adj).mat = D.mat.submatrix g id := by
  ext c a
  refine (finsum_eq_single _ (g c) fun b hb => ?_).trans ?_ <;> simp [map, adj, *]

@[simp] theorem quiet_adj {D : Staged A B} : D.adj.Quiet ↔ D.Quiet := by induction D <;> simp [adj, and_comm, *]

@[simp] theorem quiet_onSnd {D : K → Staged A B} : (onSnd D).Quiet ↔ ∀ k, (D k).Quiet := by simp [onSnd, map]

@[simp] theorem quiet_onFst {D : K → Staged A B} : (onFst D).Quiet ↔ ∀ k, (D k).Quiet := by simp [onFst, map]

theorem quiet_each {n} {D : Fin n → Staged A B} (h : ∀ i, (D i).Quiet) : (each n D).Quiet := by
  induction n with
  | zero => trivial
  | succ n ih => simp [each, tensor, map, h, ih (D := Fin.tail D) fun i => h i.succ]

@[simp] theorem quiet_iter {S : ℕ → Type} {V : ∀ l, Staged (S l) (S (l + 1))} {n} :
    (iter V n).Quiet ↔ ∀ l < n, (V l).Quiet := by
  induction n <;> simp [iter, map, Nat.forall_lt_succ_right, -Order.lt_add_one_iff, *]

@[simp] theorem quiet_rounds {n} {D : Fin n → Staged A A} : (rounds n D).Quiet ↔ ∀ i, (D i).Quiet := by
  simp +contextual [rounds, Fin.forall_iff]

theorem mat_holds_seq (v : A → BinaryTree) (D : Staged A B) : (holds v ⨾ D).mat = D.mat := by
  classical
  ext b a
  refine (finsum_eq_single _ a fun a' ne => ?_).trans ?_ <;> simp [*]

theorem mat_seq_holds (D : Staged A B) (v : B → BinaryTree) : (D ⨾ holds v).mat = D.mat := by
  classical
  ext b a
  refine (finsum_eq_single _ b fun b' ne => ?_).trans ?_
  · simp [ne.symm]
  · simp

@[simp ↓] theorem mat_seq_clean (D : Staged A B) (v : B → BinaryTree) : (D ⨾ clean v).mat = D.mat := mat_seq_holds D v

@[simp ↓] theorem mat_clean_seq (v : A → BinaryTree) (D : Staged A B) : (clean v ⨾ D).mat = D.mat := mat_holds_seq v D

@[simp] theorem mat_tidy [Enc A] [Enc B] (D : Staged A B) : (tidy D).mat = D.mat := by
  rw [tidy, mat_clean_seq, mat_seq_clean]

theorem mat_seq_equiv (D : Staged A B) (e : B ≃ C) : (D ⨾ map e).mat = D.mat.submatrix e.symm id := by
  ext c a
  refine (finsum_eq_single _ (e.symm c) fun b hb => ?_).trans ?_
  · simp [map, show c ≠ e b from fun h => hb (by simp [h])]
  · simp [map]

@[simp] theorem mat_onSnd [DecidableEq K] (D : K → Staged A B) : (onSnd D).mat = Ket.ctl fun k => (D k).mat := by
  have last := mat_seq_equiv (ctl D) (Equiv.sigmaEquivProd K B)
  rw [onSnd, mat_map_seq]
  ext ⟨k, b⟩ ⟨k', a⟩
  refine (congrFun₂ last (k, b) ⟨k', a⟩).trans ?_
  obtain rfl | ne := eq_or_ne k k' <;> simp [Ket.ctl, blockDiagonal'_apply_ne, *]

@[simp] theorem mat_onFst [DecidableEq K] (D : K → Staged A B) :
    (onFst D).mat = (Ket.ctl fun k => (D k).mat).submatrix Prod.swap Prod.swap := by
  have last := mat_seq_equiv (ctl D) ((Equiv.sigmaEquivProd K B).trans (.prodComm ..))
  rw [onFst, mat_map_seq]
  ext ⟨b, k⟩ ⟨a, k'⟩
  refine (congrFun₂ last (b, k) ⟨k', a⟩).trans ?_
  obtain rfl | ne := eq_or_ne k k' <;> simp [Ket.ctl, blockDiagonal'_apply_ne, *]

@[simp] theorem mat_tensor {A' B' : Type} (C : Staged A B) (D : Staged A' B') :
    (tensor C D).mat = C.mat ⊗ₖ D.mat := by
  classical
  ext ⟨b, b'⟩ ⟨a, a'⟩
  refine (finsum_eq_single _ (b, a') fun ⟨c, c'⟩ ne => ?_).trans ?_
  · obtain differ | differ : b ≠ c ∨ c' ≠ a' := by grind
    all_goals simp [Ket.ctl, differ]
  · simp [Ket.ctl, mul_comm]

theorem mat_onFst_const [DecidableEq B] (C : Staged A A) : (onFst fun _ : B => C).mat = C.mat ⊗ₖ 1 :=
  (mat_onFst _).trans (Ket.ctl_const_swap _)

theorem mat_onSnd_const [DecidableEq A] (C : Staged B B) : (onSnd fun _ : A => C).mat = 1 ⊗ₖ C.mat :=
  (mat_onSnd _).trans (Ket.ctl_const _)

theorem mat_seq_released (D : Staged A (K × B)) (v : K → BinaryTree) : (D ⨾ onFst fun _ => clean v).mat = D.mat := by
  classical
  have idle : (onFst fun _ : B => clean v).mat = (holds fun _ => BinaryTree.nil).mat := by
    ext ⟨k, b⟩ ⟨k', b'⟩
    simp [Ket.ctl, one_apply, ite_and, and_comm]
  exact (congrArg (fun U : Matrix _ _ ℂ => of fun c a => ∑ᶠ x, U c x * D.mat x a) idle).trans
    (mat_seq_holds D fun _ => .nil)

/-- A value that is held between two circuits does not change the operator. -/
theorem mat_seq_holds_seq (D : Staged A B) (v : B → BinaryTree) (E : Staged B C) :
    (D ⨾ holds v ⨾ E).mat = (D ⨾ E).mat := by
  rw [mat, mat_holds_seq, ← mat]

@[simp] theorem mat_through (f : A → B) (D : Staged B B) : (through f D).mat = D.mat.submatrix f f := by
  rw [through, mat_map_seq, mat_seq_adj_map, submatrix_submatrix]
  rfl

@[simp] theorem mat_heldBy [Enc K] {A B : K → Type} (D : ∀ k, Staged (A k) (B k)) : (heldBy D).mat = (ctl D).mat := rfl

@[simp] theorem mat_controlled [Enc K] (D : K → Staged A B) : (controlled D).mat = (onSnd D).mat := rfl

@[simp] theorem quiet_controlled [Enc K] {D : K → Staged A B} : (controlled D).Quiet ↔ ∀ k, (D k).Quiet :=
  quiet_onSnd (D := D)

theorem quiet_map {f : A → B} : (map f).Quiet := trivial

theorem quiet_writes [Enc K] {f : A → B} {v : B → K} : (writes f v).Quiet := ⟨trivial, trivial⟩

theorem quiet_through {f : A → B} {D : Staged B B} : (through f D).Quiet ↔ D.Quiet := by simp [through, quiet_map]

theorem quiet_tidy [Enc A] [Enc B] {D : Staged A B} : (tidy D).Quiet ↔ D.Quiet := by simp [tidy, clean]

theorem quiet_given [Enc K] {v : K} {D : K → Staged A B} : (given v D).Quiet ↔ ∀ k, (D k).Quiet := by
  simp [given, quiet_map]

theorem quiet_computing [Enc K] [Enc A] [Enc B] {v : A → K} {v' : B → K} {D : K → Staged A B} :
    (computing v v' D).Quiet ↔ ∀ k, (D k).Quiet := by
  simp [computing, quiet_tidy, quiet_writes]

@[simp] theorem mat_given [Enc K] (v : K) (D : K → Staged A B) : (given v D).mat = (D v).mat := by
  classical
  rw [given, mat_map_seq, mat_holds_seq, mat_seq_holds_seq, mat_seq_adj_map, mat_controlled, mat_onSnd]
  ext
  simp [Ket.ctl]

@[simp] theorem mat_writes [Enc K] [DecidableEq B] (f : A → B) (v : B → K) : (writes f v).mat = funMatrix f := by
  rw [writes, mat_seq_holds, mat_map]

/-- The value that is uncomputed is the one that was computed. -/
theorem mat_computing [Enc K] [Enc A] [Enc B] {v : A → K} {v' : B → K} {D : K → Staged A B} {a : A}
    (same : ∀ b, (D (v a)).mat b a ≠ 0 → v' b = v a) (b : B) : (computing v v' D).mat b a = (D (v a)).mat b a := by
  classical
  rw [computing, mat_tidy]
  refine (finsum_eq_single _ (v a, a) fun x ne => by simp [funMatrix_apply, ne]).trans ?_
  rw [mat_writes, writes, adj, adj, mat_seq_holds_seq, mat_seq_adj_map, mat_controlled, mat_onSnd]
  by_cases zero : (D (v a)).mat b a = 0
  · by_cases e : v' b = v a <;> simp [Ket.ctl, e, zero]
  · simp [Ket.ctl, funMatrix_apply, same b zero]

theorem mat_iter [Fintype A] [DecidableEq A] (V : ℕ → Staged A A) (k : ℕ) :
    (iter (S := fun _ => A) V k).mat = prodRev fun l : Fin k => (V l).mat := by
  induction k with
  | zero => ext; simp [iter, prodRev, one_apply, funMatrix_apply]
  | succ k ih => simp [iter, ih, prodRev, List.ofFn_succ_last, -List.ofFn_succ]

@[simp] theorem mat_rounds [Fintype A] [DecidableEq A] (n : ℕ) (D : Fin n → Staged A A) :
    (rounds n D).mat = prodRev fun l => (D l).mat := by simp [rounds, mat_iter]

end Staged

end QL
