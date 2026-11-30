/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.SharpTexts
public import QLStatement.P01.Witnesses
public import Crypto.Spec.Solves
import QL.Minimal.Executes
import QL.Minimal.Lift
import QL.P01.SharpEnds.Close
import QL.Machine.Runs.Halting

/-! # The vectors of norm one, from the algorithm of Theorem 31.1

The algorithm of Theorem 31.1 is run with `ε = 1/3` on an integer Gram matrix, and the columns of its basis `U` are
written as rows. -/

public section

namespace QL.Minimal

open Crypto Matrix Real QL.Iso QL.Long QL.Pair QL.Sharp

variable {m : ℕ}

/-- The statement is not empty: the identity matrix is an instance. -/
theorem nonempty_gramMatrix {κ : ℕ} (hκ : 1 ≤ κ) : Nonempty (GramMatrix m κ) := by
  have cast_one : ((1 : Matrix (Fin m) (Fin m) ℤ).map (↑) : Matrix _ _ ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
  refine ⟨1, cast_one ▸ .one, fun i j => lt_of_le_of_lt ?_ (one_lt_pow₀ one_lt_two (by unfold wordBits; omega))⟩
  rw [one_apply]
  split <;> simp

/-- For `v` of norm one, `ℤ v` is an indecomposable orthogonal summand, so it is a block of `U`, and a column of this
block is `± v`. -/
private theorem exists_col_eq {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) {U : Blocks m}
    (unit : IsUnit U.1.det)
    (good : U.Good (ratM G)) {v : Fin m → ℤ} (norm : v ⬝ᵥ G *ᵥ v = 1) : ∃ i, U.1.col i = v ∨ U.1.col i = -v := by
  obtain ⟨summand, indecomposable⟩ := Sieve.span_unit hG (u := v) norm
  obtain ⟨i, block⟩ := (good (ratL (.span ℤ {v}))).1
    ⟨ratL_top ▸ isSummand_ratL.2 summand.1, isIndecomposable_ratL.2 indecomposable⟩
  have mem : U.1.col i ∈ Submodule.span ℤ {v} := ratV_mem_ratL.1 (block.ge (Submodule.subset_span ⟨i, rfl, rfl⟩))
  obtain ⟨a, multiple⟩ := Submodule.mem_span_singleton.1 mem
  have primitive : a * (U.1⁻¹ *ᵥ v) i = 1 := by
    have inverse : (U.1⁻¹ * U.1) i i = 1 := by rw [nonsing_inv_mul _ unit, one_apply_eq]
    have column : (U.1⁻¹ *ᵥ U.1.col i) i = 1 := inverse
    rwa [← multiple, mulVec_smul] at column
  refine ⟨i, ?_⟩
  rw [← multiple]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one primitive with rfl | rfl <;> simp

/-- `T_m(m, β) ≤ 2^(16 ⌊lg m⌋²) β^C` -/
private theorem T_le_two_pow {C β : ℕ} (hm : 1 ≤ m) (hβ : 1 ≤ β) :
    T C m m β ≤ (2 ^ ((C + 16) * m.log2 ^ 2) * β ^ (C + 16) : ℕ) := by
  have rank_factor : ((m * m : ℕ) : ℝ) ^ (2 * logb 2 m) ≤ 2 ^ (16 * m.log2 ^ 2) := by
    obtain rfl | two_le := hm.eq_or_lt
    · simp [one_le_pow₀]
    have pos : (0 : ℝ) < m := by positivity
    have log_nonneg : 0 ≤ logb 2 m := logb_nonneg one_lt_two (mod_cast hm)
    have floor_pos : (1 : ℝ) ≤ m.log2 := mod_cast (Nat.le_log2 (by omega)).2 two_le
    have le_floor : logb 2 m ≤ m.log2 + 1 := by
      rw [logb_le_iff_le_rpow one_lt_two pos]; exact_mod_cast Nat.lt_log2_self.le
    have square : logb 2 m ^ 2 ≤ (2 * m.log2) ^ 2 := by gcongr; linarith
    calc _ = (2 : ℝ) ^ (logb 2 m * (2 * (2 * logb 2 m))) := by
          rw [rpow_mul zero_le_two, rpow_logb two_pos (by norm_num) pos, rpow_mul pos.le, rpow_two, sq, Nat.cast_mul]
      _ ≤ 2 ^ ((16 * m.log2 ^ 2 : ℕ) : ℝ) := by
          refine rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast
          linarith
      _ = _ := rpow_natCast ..
  have one_le : (1 : ℝ) ≤ β := mod_cast hβ
  rw [T, ite_eq_right (by omega)]
  calc _ ≤ (2 : ℝ) ^ (16 * m.log2 ^ 2) * β ^ C := by gcongr
    _ ≤ 2 ^ ((C + 16) * m.log2 ^ 2) * β ^ (C + 16) := by gcongr <;> linarith
    _ = _ := by norm_cast

/-- The words of a Gram matrix. -/
private structure GramWord where
  (m κ : ℕ)
  G : MatrixInMemory κ m m
  hm : 1 ≤ m
  hκ : 1 ≤ κ
  form : Matrix.PosDef G.mat

variable [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good)
include h

/-- ONE program, told `m` and `κ`, executes the algorithm of Theorem 31.1 and writes the vectors of norm one within its
bounds. -/
private theorem exists_program : ∃ᵈ (P : Long.Source) (C : ℕ) (e : ℕ), ∃ books : Books, ∀ m κ, 1 ≤ m → 1 ≤ κ →
    ∀ G : MatrixInMemory κ m m, Matrix.PosDef G.mat → let β := bits (toWords G)
      Five.Follows P.prog [m, κ] (toWords G) (Five.calls.decompose ⟨m, ratM G.mat, 1 / 3⟩)
        (writtenAs (β ^ e) fun U => U.1ᵀ) (books [m, κ] .nil).1 ∧
      Within P.prog [m, κ] (toWords G) (T C m m β) (T C 1 m β) fun p : (MatrixInMemory (β ^ e) m m → Prop) → ℝ =>
        2 / 3 ≤ p fun Y => ∀ v, v ⬝ᵥ G.mat *ᵥ v = 1 → ∃ i, Y.mat i = v ∨ Y.mat i = -v := by
  obtain ⟨o, hm, hκ, words⟩ := opens_pair (fun i : GramWord => toWords i.G) (·.hm) (·.hκ)
  let q (i : GramWord) : GramQuery := ⟨i.m, ratM i.G.mat, 1 / 3⟩
  have hq := GramQuery.poly_of (Γ := reading _ _ _) (x := q) hm (words.ints hκ hm hm).matrix_intCast (.const _)
  obtain ⟨P, C, e, _, levels, H⟩ := o.solvesT (S := blocksSig) (fun _ => .nil) h.solves_decompose (q := q) hq
    (fun i => ⟨i.hm, i.form.map_intCast, by norm_num [q, SmallEps]⟩) hm hm (fun i => ⟨i.hm, i.hm⟩)
    (.told fun ps => (ps.getD 0 0, ps.getD 0 0)) (fun _ => le_rfl) (fun _ => le_rfl)
    (.fixed (w := fun _ U => U.1ᵀ) hm hm Poly.var.fst.transpose_sq)
  obtain ⟨books, booked⟩ := h.exists_books levels
  refine ⟨P, C, e, books, fun m κ hm hκ G hG => ?_⟩
  obtain ⟨writes, within⟩ := H ⟨m, κ, G, hm, hκ, hG⟩
  refine ⟨booked _ (Circuits.via_decompose _) writes.of_map, within.mono le_rfl le_rfl fun _ keeps => ?_⟩
  exact le_of_eq_of_le (by norm_num [blocksTask, q])
    (keeps.good fun U Y ok good _ rows v norm => rows ▸ exists_col_eq hG ok.unit good.1 norm)

/-- The vectors of norm one from the Gram matrix, of one program and two constants; the program executes the algorithm
of Theorem 31.1. -/
theorem exists_gramUnitFinder : ∃ᵈ (P : Long.Source) (c : ℕ) (e : ℕ),
    ExecutesGramText P.prog.withCoin e ∧ ∀ m ≥ 1, ∀ κ ≥ 1,
    QuantumProgram.SolvesEveryInstance P.prog.withCoin (unitVectorsFromGramMatrix m κ e) [m, κ]
      (2 ^ (c * m.log2 ^ 2) * gramMatrixBits m κ ^ c) := by
  obtain ⟨P, C, e, books, solves⟩ := exists_program h
  have readG {m κ} (hκ : 1 ≤ κ) (x : GramMatrix m κ) : (spell κ x.G).mat = x.G :=
    mat_spell hκ fun i j => (abs_lt.1 (x.fits i j)).imp_left le_of_lt
  have length {m κ} (x : GramMatrix m κ) : bits (toWords (spell κ x.G)) = gramMatrixBits m κ := by
    simp only [QL.bits, Machine.length_toWords_mat, gramMatrixBits]
    ring
  have run {m κ} (hm : 1 ≤ m) (hκ : 1 ≤ κ) (x : GramMatrix m κ) :=
    solves m κ hm hκ (spell κ x.G) (by rw [readG hκ]; exact posDef_map_intCast_iff.1 x.posDef)
  refine ⟨P, C + 16, e, ⟨_, books, sameText_silence _, fun m hm κ hκ x => ?_⟩,
    fun m hm κ hκ (x : GramMatrix m κ) => ?_⟩
  · have follows := (run hm hκ x).1
    rwa [length, readG hκ] at follows
  obtain ⟨-, t, steps, -, success⟩ := (run hm hκ x).2
  rw [length] at steps
  rw [length, readG hκ] at success
  have in_time := steps.trans (T_le_two_pow hm (Nat.pos_of_ne_zero (by unfold gramMatrixBits wordBits; positivity)))
  classical
  refine le_of_le_of_eq ?_ (successProb_winScore (Inst := GramMatrix m κ) P.prog _ _ x).symm
  exact success.trans (outputWeight_mono_time (mod_cast in_time) _)

end QL.Minimal
