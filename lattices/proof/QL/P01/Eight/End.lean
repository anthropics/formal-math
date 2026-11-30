/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Enc.Derive
public import QL.P01.Eight.Isometry.SharpTexts
import QL.P01.SharpEnds.Close
import QL.Machine.Runs.Halting
import QL.P01.SharpEnds.Words
public import QLStatement.P01.Applications
import QL.P01.Adjoint.Decomposition.PairPolyRing
import QL.P01.LongCircuits.Bridge
import QL.Data.ZModule.Vectors
public import QL.Quantum.Long.Closings.Opens
public import QL.Close.Words.Vegas
import QL.Cited.PT18.Alg
import QL.Data.Real.LogFloor
import QL.Num.Logs.Basic

/-! # Proposition 39.3 and Theorem 39.6 on the trusted machine -/

public section

/-! ## A program for the algorithm of [PT18] (proof of Proposition 39.3) -/

namespace QL.Lagrange

open Machine

/-- A program executes the algorithm in polynomial expected time. -/
theorem exists_program : ∃ᵈ (s : Tape.Source) (e : ℕ) (C : ℕ), ∀ (n : ℕ) κ input, Gives κ input n →
    Executes (oracleAndCoin (128 * (64 * κ) ^ e)) ⊤ [κ] input s.oracle ((fourSquares n).Shown .coin)
    (m := 128 * (64 * κ) ^ e)
      Says ∧ ∀ K : AnswerLaw (128 * (64 * κ) ^ e), K.law.LasVegas s.oracle [κ] input ((64 * κ) ^ C : ℕ) := by
  have hn : Poly (.given fun n : ℕ => n) fun n => n := .given
  refine (feas_fourSquares hn).exists_tossing
    ⟨_, (PBd.const (2 ^ 26)).mul (hn.un_size.bd.pow 3), fun n => events_fourSquares.trans (Nat.cast_le.2 ?_)⟩
  have digits : n.size + 2 * ⌊Real.log n⌋₊ ≤ 3 * n.size := by linarith [Real.floor_log_le_size n]
  grw [digits, mul_pow]
  omega

end QL.Lagrange

namespace QL.Iso

open QL.Pair QL.Eight Module

open scoped Function

open QL.Sharp QL.Long in
/-- Proposition 39.3 on the trusted machine. -/
theorem exists_hullVectors [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) :
    ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, HullVectors s.prog C := by
  let ι := {x : PairData // 1 ≤ x.r ∧ hullTask.Valid x.hullQuery}
  have hx := Poly.given (x := fun x : ι => x.1)
  have hq := PairData.poly_query hx
  have call :=
    HullQuery.poly_of (Γ := .given _) (x := fun x : ι => x.1.hullQuery) (PairQuery.poly_S hq) (PairQuery.poly_L hq)
    (PairQuery.poly_N hq) (PairQuery.poly_ε hq)
  have size := (gauge_front (.un_const 1) (PairData.polyU_r hx) (fun x => ⟨le_rfl, x.2.1⟩) (Eq on (·.1.r))
    fun _ _ => congrArg (1, ·)).mono (M' := fun x : ι => T 0 1 x.1.hullQuery.r 1)
      (fun _ => (congrArg (T 0 1 · 1) (Fintype.card_fin _)).le) fun _ => le_rfl
  obtain ⟨s, C₀, books, H⟩ := h.solvesTask _ Circuits.via_hull h.solves_hull (q := fun x : ι => x.1.hullQuery) call
    (·.2.2) size size fun _ => le_rfl
  exact ⟨s, C₀, fun C hC => ⟨books, fun x v int => H C hC ⟨x, v.1, v.query.pair, int, v.2.2.2⟩⟩⟩

/-! ## Theorem 39.6: the number of steps, as a natural number -/

/-- The number `d` with `⌈lg 4m⌉` for `lg 4m`. -/
@[expose] def anyExtra (C m : ℕ) (μ : List ℕ) : ℕ := if μ = [] then 0 else C * Nat.clog 2 (4 * m) ^ 2

/-- The bound in Theorem 39.6 up to a polynomial factor. -/
@[expose] def anyLevel (C m D : ℕ) (μ : List ℕ) : ℕ :=
  (D + anyExtra C m μ) ^ (2 * Nat.log 2 m) * (μ.map fun x => min D (2 * x) + anyExtra C m μ).prod

section
variable {C m D : ℕ} {μ : List ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D)
include hD

private theorem steps_le {d d' : ℕ} {a a' : ℝ} (h : d ≤ d') (ha : 0 ≤ a) (ha' : a ≤ a') :
    ((D + d : ℕ) : ℝ) ^ a * ((μ.map fun x => min D (2 * x) + d).prod : ℕ) ≤
      ((D + d' : ℕ) : ℝ) ^ a' * ((μ.map fun x => min D (2 * x) + d').prod : ℕ) := by
  refine mul_le_mul ((Real.rpow_le_rpow (by positivity) (by gcongr) ha).trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hD.trans (Nat.le_add_right ..)) ha')) (Nat.cast_le.2 ?_) (by positivity) (by positivity)
  exact List.prod_le_prod fun x _ => by gcongr

include hm

theorem anySteps_le_level : anySteps C m D μ 1 ≤
    ((D + anyExtra (C + 1) m μ) ^ 2 : ℕ) * (anyLevel (C + 1) m D μ : ℝ) := by
  have extra : (if μ = [] then 0 else ⌈C * Real.logb 2 (4 * m) ^ 2⌉₊) ≤ anyExtra (C + 1) m μ := by
    unfold anyExtra
    split_ifs
    · rfl
    exact Nat.ceil_le.2 (by logs)
  have exponent : 2 * Real.logb 2 m ≤ (2 + 2 * Nat.log 2 m : ℕ) := by logs
  have le := steps_le (μ := μ) hD extra (by positivity) exponent
  rw [Real.rpow_natCast, pow_add] at le
  simpa [anySteps, anyLevel, mul_assoc] using le

theorem level_le_anySteps (c : ℕ) :
    1 ≤ anyLevel (C + 1) m D μ ∧ anyLevel (C + 1) m D μ ≤ anySteps (3 * (C + 1) + c) m D μ 1 := by
  have pos : 1 ≤ anyLevel (C + 1) m D μ := by
    refine Nat.mul_pos (by positivity) (List.prod_pos (List.forall_mem_map.2 fun x hx => ?_))
    have := Nat.clog_pos one_lt_two (show 1 < 4 * m by omega)
    rw [anyExtra, ite_eq_right (List.ne_nil_of_mem hx)]
    positivity
  have extra : anyExtra (C + 1) m μ ≤ if μ = [] then 0 else ⌈(3 * (C + 1) + c : ℕ) * Real.logb 2 (4 * m) ^ 2⌉₊ := by
    unfold anyExtra
    split_ifs
    · rfl
    have two : 2 ≤ Real.logb 2 (4 * m) := by logs
    have : (Nat.clog 2 (4 * m) : ℝ) ^ 2 ≤ 3 * Real.logb 2 (4 * m) ^ 2 := by logs
    exact Nat.cast_le.1 (le_trans (by logs) (Nat.le_ceil _))
  have exponent : ((2 * Nat.log 2 m : ℕ) : ℝ) ≤ 2 * Real.logb 2 m := by logs
  have le := steps_le (μ := μ) hD extra (by positivity) exponent
  rw [Real.rpow_natCast, ← Nat.cast_pow, ← Nat.cast_mul, ← anyLevel] at le
  exact ⟨pos, le.trans_eq (by simp [anySteps])⟩

end

section
variable {Γ : Ctx} {m D : Γ.ι → ℕ} {μ : Γ.ι → List ℕ} (hm : PolyU Γ m) (hμ : Poly Γ μ)
include hm hμ

theorem un_anyExtra (C : ℕ) : PolyU Γ fun i => anyExtra C (m i) (μ i) :=
  (hμ.list_eq_nil.ite' (.un_const 0) ((PolyU.of_bd (.const C) (.const C)).un_mul
    (((Poly.const 2).un_clog ((Poly.const 4).nat_mul hm.toPoly)).un_pow 2))).congr
    fun _ => (apply_ite UnaryNumber.mk ..).symm

theorem poly_anyLevel (C : ℕ) (hD : Poly Γ D) : Poly Γ fun i => anyLevel C (m i) (D i) (μ i) := by
  poly [un_anyExtra, anyLevel]

end

/-! ## The program -/

attribute [fields] encAnyData

namespace AnyData

/-- The rank `D`. -/
noncomputable abbrev D (x : AnyData) : ℕ := finrank ℤ (rr x.query.Λ x.query.Λ (endStr x.query.Ω))

theorem steps_query (x : AnyData) (C : ℕ) : x.query.steps C 1 = anySteps C x.m x.D (dims x.query.chain) 1 :=
  congrArg (anySteps C · x.D _ 1) (Fintype.card_fin _)

variable {Γ : Ctx} {x : Γ.ι → AnyData} (hx : Poly Γ x)
include hx

/-- The parts of the query. -/
private theorem poly_query : Poly Γ fun i =>
    (ratM (x i).G, integerVectors (Fin (x i).m), (x i).Ω, (x i).query.chain, (x i).Q, (x i).v, (x i).ε) :=
  have hS := (poly_G hx).matrix_map (φ := fun _ => (Int.cast : ℤ → ℚ)) Poly.var.rat_intCast
  have chain := (poly_gens hx).list_map (poly_span_matrices (polyU_m hx).weaken .var)
  hS.mk ((poly_std_like hS).mk ((poly_Ω hx).mk (chain.mk ((poly_Q hx).mk ((poly_v hx).mk (poly_ε hx))))))

private theorem zero : Poly Γ fun i => (0 : Matrix (Fin (x i).m) (Fin (x i).m) ℚ) :=
  .matrix_zero (.fin (polyU_m hx)) (.fin (polyU_m hx)) (.const 0)

private theorem un_D (lattice : Poly Γ fun i => ℤ^(x i).m) : PolyU Γ fun i => (x i).D :=
  (poly_rr (zero hx) lattice lattice (poly_Ω hx) (fun _ => inferInstance) fun _ => inferInstance).un_zrank

/-- The bound of the theorem as a natural number. -/
private noncomputable abbrev level (c : ℕ) (x : AnyData) : ℕ := anyLevel (c + 1) x.m x.D (dims x.query.chain)

/-- This number is computed from `m`, `D` and the `μ_j`, and bounds the number of steps up to a polynomial factor. -/
private theorem gauge (lattice : Poly Γ fun i => ℤ^(x i).m)
    (chain : Poly Γ fun i => (x i).query.chain) (c : ℕ)
    (hm : ∀ i, 1 ≤ (x i).m) (hD : ∀ i, 1 ≤ (x i).D) :
    Long.Gauge Γ (fun i => (x i).query.steps c 1) (fun i => (x i).level c)
      (Eq on fun i => ((x i).m, (x i).D, dims (x i).query.chain)) := by
  have hμ := poly_dims (zero hx) chain
    fun _ => List.forall_mem_map.2 fun l _ => Submodule.fg_span (List.finite_toSet l)
  have one i : (1 : ℝ) ≤ (x i).level c := mod_cast (level_le_anySteps (hm i) (hD i) 0).1
  have computed := Long.Gauge.of_le (S := fun i => (x i).level c)
    (poly_anyLevel (polyU_m hx) hμ (c + 1) (un_D hx lattice).toPoly) (.const 1) (by simpa using one)
    (fun _ => Nat.cast_one (R := ℝ) ▸ (one_mul _).ge)
    (Eq on fun i => ((x i).m, (x i).D, dims (x i).query.chain))
    fun _ _ => congrArg fun (m, D, μ) => anyLevel (c + 1) m D μ
  have factor := ((un_D hx lattice).un_add (un_anyExtra (polyU_m hx) hμ (c + 1))).bd.pow 2
  refine computed.absorb factor (fun i => ?_) fun i => ?_
  · exact ((x i).steps_query c ▸ anySteps_le_level (hm i) (hD i)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))
  · exact le_mul_of_one_le_left (by positivity) (mod_cast Nat.one_le_pow _ _ (Nat.add_pos_left (hD i) _))

end AnyData

open QL.Long QL.Sharp

/-- Theorem 39.6 on the trusted machine. -/
theorem exists_generatorsFromAnyBasis [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) :
    ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, GeneratorsFromAnyBasis s.prog C := by
  obtain ⟨c, solves⟩ := h.solves_any
  let ι := {x : AnyData // 1 ≤ x.m ∧ anyTask.Valid x.query}
  have query := AnyData.poly_query (Poly.given (x := fun x : ι => x.1))
  have held := query.held
  have rank (x : ι) : 1 ≤ x.1.D := (x.2.2.isHull.pair.finrank_rr (Ω := endStr x.1.query.Ω)).1
  obtain ⟨P, C₀, books, H⟩ := h.solvesReady _ Circuits.via_any solves (.holding query) (q := fun x : ι => x.1.query)
    held (·.2.2) (AnyData.gauge (Poly.given.le .holding) held.snd.fst held.snd.snd.snd.fst c (·.2.1) rank) (.one _)
    fun x => mod_cast (level_le_anySteps x.2.1 (rank x) 0).1
  refine ⟨P, 3 * (c + 1) + C₀, fun C hC => ⟨books, fun x j₀ hm len hj sets hG chain root frame hε => ?_⟩⟩
  have pair : IsPair (ratM x.G) (integerVectors _) (integerVectors _) :=
    ⟨hG.map_intCast, inferInstance, inferInstance, le_rfl, ⟨⟨0, hm⟩⟩⟩
  replace len : x.query.chain.length = j₀ + 1 := (List.length_map _).trans len
  have card : Fintype.card x.query.ix.T = x.m := Fintype.card_fin _
  have valid : anyTask.Valid x.query :=
    { isHull := ⟨pair, std_le_sharp, root⟩
      valid := valid_endStr sets
      ne := List.ne_nil_of_length_eq_add_one len
      chain := len ▸ chain
      len := by simpa only [len, card, Nat.add_sub_cancel] using hj
      frame := by simpa only [card, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast] using frame
      eps := hε }
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right ..).trans hC)
  have le := (level_le_anySteps (C := c) (μ := dims x.query.chain) hm (rank ⟨x, hm, valid⟩) d).2
  have empty : dims x.query.chain = [] ↔ j₀ = 0 := by simp [dims, len]
  refine (H _ (by omega) ⟨x, hm, valid⟩).mono (fun β _ => ?_) fun _ _ => (one_mul _).le
  simp only [anySteps, empty, Nat.cast_one, one_pow, mul_one] at le
  exact mul_le_mul_of_nonneg_right le (by positivity)

end QL.Iso
