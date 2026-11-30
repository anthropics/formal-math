/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algo.Lattice.Qary
import QL.LinAlg.Euclid.Norm
public import QL.Analysis.Growth.Tactic
public import QLStatement.Cited.ALS21
public import PaperDefs.Common.Circuits
public import QLStatement.Base.RealModel
import QL.Cited.ALNS20.Analysis
import QL.Algo.Lattice.Basis.Poly
import QL.Algo.Lattice.Data.Size
import QL.Cited.MV13.Basic
public import QL.Algo.Problems.Det
public import QL.Cited.ALNS20.Algorithm
import QL.Lattice.Euclid.Short.Minima
import QL.Algo.Lattice.Rat.Reduce
import QL.Text.Alg.Law.Weights
public import QL.Close.Words.Untold
public import QLStatement.Base.Model.Crypto
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.Fourier.ZMod
public import QL.Lattice.Lwe.Torus
public import QLStatement.Base.Model.Complexity
public import QL.Quantum.Listing.Reversible.Toffoli
import QL.Algo.Lattice.Basis.Solve
import QL.Given.Programs.Clock
import QL.Num.Logs.Basic
import QL.Data.Sizes.Rules

/-! # [ALS21, Theorem 2.23]: the program that executes the DBKZ algorithm -/

public section

section

open scoped ENNReal

namespace QL.HSVP

/-! ## A solver from block reduction -/

open Common Alg Matrix Euclid

variable {d : ℕ}

/-- For the text: the calls are on bases, and the output solves Hermite-SVP. -/
theorem abides_dbkzVector {m κ : ℕ} {h : ℝ} {B : Matrix (Fin d) (Fin m) ℤ} (lt : κ + 1 < m) (hκ : 1 ≤ κ) (hh : 1 ≤ h)
    (hB : HasIndependentColumns (B.map (↑) : RatMatrix d m)) :
    (dbkzVector κ B (by omega)).Abides (DBKZ.hsvpAns d _ h) HasIndependentColumns
      ((HSVPIn m (2 * h ^ ((m - 1 : ℝ) / κ)) d).IsSolution (B.map (↑))) := by
  refine ⟨.step_bind ((DBKZ.dbkz_tours_spec hh hκ lt.le hB one_pos le_rfl).bind ?_),
    .step_bind ((DBKZ.asks_dbkz hh lt.le _ hB).bind fun _ _ => .step)⟩
  rintro C ⟨basis, same, short⟩
  refine .step ⟨same ▸ col_mem_latP (C.map (↑) : RatMatrix d m) _, basis.ne_zero _, short.trans_eq ?_⟩
  rw [Rat.cast_one, one_add_one_eq_two]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]

/-! ### Time -/

variable {Γ : Ctx} {d y : Γ.ι → ℕ} {h : Γ.ι → ℝ} {q : ∀ i, Bases (d i)}

theorem polyU_rank (hq : Poly Γ q) (ok : ∀ i, HasIndependentColumns (q i).2) : PolyU Γ fun i => (q i).1 :=
  (PolyEnum.of_isBasis hq.sigma_snd ok).un

theorem brisk_dbkzVector {m κ : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (d i)) (Fin (m i)) ℤ} (lt : ∀ i, κ i + 1 < m i)
    (pos : ∀ i, 1 ≤ κ i) (hh : ∀ i, 1 ≤ h i) (hy : PolyU Γ y) (le : ∀ i, h i ≤ 2 ^ y i) (hm : PolyU Γ m) (hκ : Poly Γ κ)
    (hB : Poly Γ B) (basis : ∀ i, HasIndependentColumns ((B i).map (↑) : RatMatrix (d i) (m i))) :
    Brisk Γ (fun i => DBKZ.hsvpAns (d i) _ (h i)) fun i => dbkzVector (κ i) (B i) (Nat.zero_lt_of_lt (lt i)) := by
  have rows := hB.enum_of_matrix
  have tours : PolyU Γ fun i => DBKZ.tours (κ i) (B i) 1 := DBKZ.polyU_tours hm hκ hB (.const 1)
    (fun i => (basis i).posDef) (fun i => Nat.zero_lt_of_lt (lt i)) pos fun _ => one_pos
  exact .step_share tours.toPoly fun recorded => .bind (DBKZ.brisk_dbkz (fun _ => hh _) hy.weaken (fun _ => le _)
    hm.weaken hκ.weaken (.of_bd recorded tours.bd.weaken) hB.weaken (fun _ => (basis _).posDef)
    fun _ => Nat.lt_of_succ_lt (lt _)) (.step _ (by poly))

end QL.HSVP

end

open scoped ENNReal

namespace QL.HSVP

open Tape (shown)
open Common Alg Matrix

/-- The inputs of `DbkzFact`. -/
private structure Reducible : Type where
  (d m κ : ℕ)
  h : ℝ
  B : Matrix (Fin d) (Fin m) ℤ
  lt : κ + 1 < m
  two : 2 ≤ κ + 1
  one : 1 ≤ h
  le : h ≤ 2 ^ (κ + 1)
  basis : HasIndependentColumns (B.map (↑) : RatMatrix d m)

/-- [ALS21, Theorem 2.23] on the machine. -/
theorem exists_dbkzFact : ∃ᵈ (s : Made) (C : ℕ), DbkzFact s.oalg C := by
  let Γ := told (fun _ => 0) fun i : Reducible => (i.κ + 1, i.B)
  have both : Poly Γ fun i => (i.κ + 1, i.B) := poly_told.2
  have input : Poly Γ Reducible.B := both.snd
  have rows := input.enum_of_matrix
  have rank := (PolyEnum.of_isBasis input.matrix_intCast Reducible.basis).un
  have block : PolyU Γ fun i => i.κ + 1 := .of_le both.fst rank fun i => i.lt.le
  have time := brisk_dbkzVector (κ := Reducible.κ) Reducible.lt (Nat.le_of_succ_le_succ <| Reducible.two ·)
    Reducible.one block Reducible.le rank (block.toPoly.nat_sub (.const 1)) input Reducible.basis
  obtain ⟨E, hE, events⟩ := time.events
  have short : PBd (shown Reducible.B fun i => bitSize i.B) fun i => leafCount (UnaryNumber.mk 0, i.κ + 1, i.B) :=
    (((PBd.const 8).mul .sz).add (.const 16)).of_le fun i => by
      have block_le : i.κ + 1 ≤ leafCount i.B := i.lt.le.trans (i.basis.le.trans (dim_le_leafCount i.B.row))
      have bits : leafCount i.B ≤ bitSize i.B := leafCount_le_length_bitsOf i.B
      have number := leafCount_nat_le_of_lt (i.κ + 1).lt_two_pow_self
      simp only [leafCount_pair, leafCount_un_mk]
      omega
  obtain ⟨C, calls⟩ := (hE.via (Γ := shown Reducible.B fun i => bitSize i.B) id short).exists_le
  obtain ⟨s, closed⟩ := exists_executesWith (bd := fun i => solBd (i.κ + 1)) time.feas hE events
    (polyU_solBd block.weaken .var) (polyDec_vec rows.weaken)
  refine ⟨s, C, fun d m κ lt h two one le => ⟨total_HSVP (by omega), fun B basis total => ?_⟩⟩
  let i : Reducible := ⟨d, m, κ, h, B, lt, two, one, le, basis⟩
  have fact := abides_dbkzVector lt (by omega) one basis
  obtain ⟨executes, computes⟩ := closed i (HSVPIn (κ + 1) h d) HasIndependentColumns fun Q asked => ⟨fact.asks Q asked,
    fun inst y sol => ⟨fits_HSVP le Q y inst sol, sol⟩, fun other => absurd (fact.asks Q asked) other⟩
  refine ⟨executes total fact.asks, computes _ _ total ?_ fact.sure⟩
  have few : E i ≤ (bitSize B + 2) ^ C := calls i
  exact ((wp_mono_laws (fun _ => le_rfl) le_rfl zero_le_one).trans (events i)).trans
    ((Nat.cast_le.2 few).trans_eq (ENat.toENNReal_coe _).symm)

end QL.HSVP
