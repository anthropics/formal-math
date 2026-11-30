/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Elimination
import QL.Algo.Lattice.Rat.Chol
public import QL.Run.Short.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import QL.Run.Texts.Bisection
public import QLStatement.Base.Tasks.Gram
public import QL.Text.Alg.Value.NoCalls
import QL.Comb.List.Split
public import QL.LinAlg.Matrix.Triangular

/-! # Gaussian elimination on a positive definite matrix -/

public section

namespace QL.Alg

open Matrix

variable {n : ℕ} {S : Interface} {ans : AllowedAnswers S}

/-- The matrix after the elimination of the first `k` columns of `Uᵀ 𝖣 U`. -/
private def reduced (U : Matrix (Fin n) (Fin n) ℚ) (d : Fin n → ℚ) (k : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  of fun j l => ∑ t, if min j.1 k ≤ t.1 then U t j * d t * U t l else 0

section
variable {U : Matrix (Fin n) (Fin n) ℚ} (hU : Uᵀ.IsLowerUnitriangular)
include hU

private theorem reduced_of_le (d : Fin n → ℚ) {k : ℕ} {i : Fin n}
    (le : i.1 ≤ k) (l : Fin n) : reduced U d k i l = d i * U i l := by
  rw [reduced, of_apply, min_eq_left le, Finset.sum_eq_single i (fun t _ ne => ?_) (by simp)]
  · simp [show U i i = 1 from hU.diag i]
  · split_ifs with ge
    exacts [by simp [show U t i = 0 from hU.lower (ne.symm.lt_of_le ge)], rfl]

private theorem reduced_succ {d : Fin n → ℚ} {i : Fin n} (h0 : d i ≠ 0) :
    (of fun j l => if i < j then reduced U d i j l - reduced U d i j i / reduced U d i i i * reduced U d i i l
      else reduced U d i j l) = reduced U d (i + 1) := by
  ext j l
  rw [of_apply]
  split_ifs with lt
  · have column : reduced U d i j i = U i j * d i := by
      rw [reduced, of_apply, min_eq_right (Fin.le_def.1 lt.le), Finset.sum_eq_single i (fun t _ ne => ?_) (by simp)]
      · simp [show U i i = 1 from hU.diag i]
      · split_ifs with ge
        exacts [by simp [show U t i = 0 from hU.lower (ne.symm.lt_of_le ge)], rfl]
    have split : reduced U d i j l = reduced U d (i + 1) j l + U i j * (d i * U i l) := by
      rw [reduced, reduced, of_apply, of_apply, min_eq_right (Fin.le_def.1 lt.le), min_eq_right lt,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ite_eq_left le_rfl, ite_eq_right (by omega), zero_add, add_comm, mul_assoc]
      exact congrArg (· + _) (Finset.sum_congr rfl fun t ht =>
        if_congr (by have := Fin.val_ne_of_ne (Finset.ne_of_mem_erase ht); omega) rfl rfl)
    rw [column, reduced_of_le hU d le_rfl, reduced_of_le hU d le_rfl, show U i i = 1 from hU.diag i, mul_one,
      mul_div_cancel_right₀ _ h0, sub_eq_iff_eq_add, split]
  · have le : j.1 ≤ i := not_lt.1 lt
    rw [reduced_of_le hU d le, reduced_of_le hU d (le.trans (Nat.le_succ _))]

end

variable {G : Matrix (Fin n) (Fin n) ℚ} {line : List ℕ}

private theorem reduced_zero (hG : G.PosDef) : G = reduced (ldlU G) (gsSq G) 0 := by
  conv_lhs => rw [eq_ldlU hG.isSymm (gsSq_ne_zero hG)]
  ext j l
  simp [reduced, mul_apply (N := ldlU G)]

private theorem reduced_step (hG : G.PosDef) {i : Fin n} {p q : List (Fin n)} {M} (e : List.finRange n = p ++ i :: q)
    (hM : M = reduced (ldlU G) (gsSq G) p.length) : (Alg.step (line ++ [0])
      (of fun j l => if i < j then M j l - M j i / M i i * M i l else M j l) : Alg S _).Sure ans
        (· = reduced (ldlU G) (gsSq G) (p ++ [i]).length) := by
  rw [hM, List.length_append, List.finRange_eq_append_cons e]
  exact .step (reduced_succ (isLowerUnitriangular_ldlU G) (gsSq_pos hG i).ne')

theorem sure_ldl (hG : G.PosDef) : (ldl line G : Alg S _).Sure ans (· = (ldlU G, gsSq G)) := by
  refine (Sure.forEach (fun p M => M = reduced (ldlU G) (gsSq G) p.length) (reduced_zero hG)
    fun _ _ _ _ => reduced_step hG).bind fun M hM => .step ?_
  have row i j : M i j = gsSq G i * ldlU G i j := by
    rw [hM, List.length_finRange, reduced_of_le (isLowerUnitriangular_ldlU G) _ i.2.le]
  refine Prod.ext (Matrix.ext fun i j => ?_) (funext fun i => ?_)
  · simp [row, (gsSq_pos hG i).ne']
  · simp [row]

instance : NoCalls (ldl line G : Alg S _) := by walk !

private theorem poly_reduced {Γ : Ctx} {n k : Γ.ι → ℕ} {U : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    {d : ∀ i, Fin (n i) → ℚ} (hU : Poly Γ U) (hd : Poly Γ d) (hk : Poly Γ k) :
    Poly Γ fun i => reduced (U i) (d i) (k i) := by
  have := hU.enum_of_matrix
  poly [reduced]

/-- The entries of `U` and `𝖣` are ratios of minors of the Gram matrix; so all numbers are of polynomial bit length. -/
theorem feas_ldl {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {pace : Pace} {n : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} (hG : Poly Γ G) (h : ∀ i, (G i).PosDef) :
    Feas Γ ans fun i => ldl line (G i) := by
  have hn := hG.enum_of_matrix.un
  have hU := poly_ldlU hG h
  have hd : Poly Γ fun i => gsSq (G i) :=
    .lam hG.enum_of_matrix (.gsSq hG.weaken (fun _ => gsSq_ne_zero (h _)) .var)
  have states : Poly (Γ.ext (fun _ => ℕ) fun i k => k ≤ n i) fun p => reduced (ldlU (G p.1)) (gsSq (G p.1)) p.2.1 :=
    poly_reduced hU.weaken hd.weaken .var
  obtain ⟨b, hb, le⟩ := states.leafCount.of_ext (.nat_le hn.toPoly)
  refine .bind (.forEach (fun i p M => M = reduced (ldlU (G i)) (gsSq (G i)) p.length) (fun i => reduced_zero (h i))
    (fun i _ _ _ _ => reduced_step (h i)) ⟨b, hb, ?_⟩ (by poly) hG (by poly)) (by poly)
  rintro i _ ⟨p, q, e, rfl⟩
  exact le i _ (by simpa using (congrArg List.length e).ge.trans' (by simp))

end QL.Alg
