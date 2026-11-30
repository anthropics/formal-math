/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Schmidt

/-! # All Gram-Schmidt numbers by one elimination -/

public section

namespace QL

open Matrix

variable {n : ℕ} {K L : Type*} [Field K] [Field L]

/-- The row operations of Gaussian elimination at the pivot `k`; column `k` is kept, since it holds the multipliers. -/
@[expose] def pivotOn (M : Matrix (Fin n) (Fin n) K) (k : Fin n) : Matrix (Fin n) (Fin n) K :=
  of fun a b => if k < a ∧ k < b then M a b - M a k * M k b / M k k else M a b

/-- The vector `z` after the row operations of the first `m` pivots. -/
@[expose] def eliminated : {n : ℕ} → Matrix (Fin n) (Fin n) K → ℕ → (Fin n → K) → Fin n → K
  | 0, _, _, z => z
  | _ + 1, _, 0, z => z
  | _ + 1, Γ, m + 1, z => Fin.cons (z 0) (eliminated (schur Γ) m fun j => z j.succ - gsMu Γ j.succ 0 * z 0)

/-- The matrix after the first `m` pivots; a column is kept from its own pivot on. -/
@[expose] def pivoted (Γ : Matrix (Fin n) (Fin n) K) (m : ℕ) : Matrix (Fin n) (Fin n) K :=
  of fun a b => eliminated Γ (min m b) (Γ.col b) a

@[simp] theorem eliminated_zero (Γ : Matrix (Fin n) (Fin n) K) (z) : eliminated Γ 0 z = z := by cases n <;> rfl

@[simp] theorem pivoted_zero (Γ : Matrix (Fin n) (Fin n) K) : pivoted Γ 0 = Γ := by
  ext
  simp [pivoted]

section
variable (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (m : ℕ)

theorem pivoted_zero_left (b) : pivoted Γ m 0 b = Γ 0 b := by
  rw [pivoted, of_apply]
  cases min m b <;> rfl

theorem pivoted_zero_right (a) : pivoted Γ m a 0 = Γ a 0 := by simp [pivoted]

theorem pivoted_succ_succ (a b) : pivoted Γ (m + 1) a.succ b.succ = pivoted (schur Γ) m a b := by
  simp only [pivoted, of_apply, Fin.val_succ, Nat.add_min_add_right, eliminated, Fin.cons_succ]
  exact congrArg (eliminated _ _ · a) (funext fun j => by simp [schur, div_mul_eq_mul_div])

end

theorem pivotOn_pivoted : ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (k : Fin n),
    pivotOn (pivoted Γ k) k = pivoted Γ (k + 1)
  | 0, _, k => k.elim0
  | n + 1, Γ, k => by
    ext a b
    induction k using Fin.cases with
    | zero =>
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp [pivotOn, pivoted_zero_left, pivoted_zero_right, pivoted_succ_succ, schur]
    | succ k =>
      have ih := pivotOn_pivoted (schur Γ) k
      cases a using Fin.cases <;> cases b using Fin.cases <;>
        simp [pivotOn, pivoted_zero_left, pivoted_zero_right, pivoted_succ_succ, ← ih]

/-- From the pivot `a` on, the diagonal entry is the squared Gram-Schmidt norm. -/
theorem pivoted_diag : ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) {m : ℕ} {a : Fin n}, a ≤ m → pivoted Γ m a a = gsSq Γ a
  | 0, _, _, a, _ => a.elim0
  | n + 1, Γ, m, a, le => by
    cases a using Fin.cases with
    | zero => exact pivoted_zero_left ..
    | succ a =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (a.1.succ_pos.trans_le le)
      exact (pivoted_succ_succ ..).trans (pivoted_diag (schur Γ) (Nat.le_of_succ_le_succ le))

/-- Below the diagonal stand the numbers `μⱼᵢ ‖β̃ᵢ‖²`. -/
theorem pivoted_div : ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) {m : ℕ} {a b : Fin n}, b ≤ m → b < a →
    pivoted Γ m a b / pivoted Γ m b b = gsMu Γ a b
  | 0, _, _, a, _, _, _ => a.elim0
  | n + 1, Γ, m, a, b, le, lt => by
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 lt.ne_bot
    cases b using Fin.cases with
    | zero => rw [pivoted_zero_right, pivoted_zero_right, gsMu_succ_zero]
    | succ b =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (b.1.succ_pos.trans_le le)
      rw [pivoted_succ_succ, pivoted_succ_succ]
      exact pivoted_div (schur Γ) (Nat.le_of_succ_le_succ le) (Fin.succ_lt_succ_iff.1 lt)

theorem gsMu_eq_pivoted (Γ : Matrix (Fin n) (Fin n) K) {m : ℕ} {a b : Fin n} (le : b ≤ m) :
    gsMu Γ a b = if b < a then pivoted Γ m a b / pivoted Γ m b b else 0 := by
  split_ifs with lt
  exacts [(pivoted_div Γ le lt).symm, gsMu_eq_zero Γ (not_lt.1 lt)]

/-! ## Maps of the entries that commute with the Schur complement -/

private theorem pivoted_map_of {g : K → L}
    (hg : ∀ {n} (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K), schur (Γ.map g) = (schur Γ).map g) :
    ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (m : ℕ), pivoted (Γ.map g) m = (pivoted Γ m).map g
  | _, _, 0 => by simp
  | 0, _, _ + 1 => Subsingleton.elim ..
  | _ + 1, Γ, m + 1 => by
    ext a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [pivoted_zero_left, pivoted_zero_right, pivoted_succ_succ, hg, pivoted_map_of hg]

theorem pivoted_map (f : K →+* L) (G : Matrix (Fin n) (Fin n) K) (m : ℕ) : pivoted (G.map f) m = (pivoted G m).map f :=
  pivoted_map_of (schur_map · f) G m

theorem pivoted_smul {c : K} (hc : c ≠ 0) (G : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    pivoted (c • G) m = c • pivoted G m :=
  pivoted_map_of (g := (c * ·)) (schur_smul · hc) G m

theorem gsSq_map (f : K →+* L) (G : Matrix (Fin n) (Fin n) K) (i : Fin n) : gsSq (G.map f) i = f (gsSq G i) := by
  simp [← pivoted_diag _ le_rfl, pivoted_map]

theorem gsMu_map (f : K →+* L) (G : Matrix (Fin n) (Fin n) K) (j i : Fin n) : gsMu (G.map f) j i = f (gsMu G j i) := by
  simp [gsMu_eq_pivoted _ le_rfl, pivoted_map, apply_ite f]

theorem gsSq_smul {c : K} (hc : c ≠ 0) (G : Matrix (Fin n) (Fin n) K) (i : Fin n) : gsSq (c • G) i = c * gsSq G i := by
  simp [← pivoted_diag _ le_rfl, pivoted_smul hc]

theorem gsMu_smul {c : K} (hc : c ≠ 0) (G : Matrix (Fin n) (Fin n) K) (j i : Fin n) :
    gsMu (c • G) j i = gsMu G j i := by
  simp [gsMu_eq_pivoted _ le_rfl, pivoted_smul hc, mul_div_mul_left _ _ hc]

end QL
