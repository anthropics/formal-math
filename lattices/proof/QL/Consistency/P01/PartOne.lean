/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
import QL.Gauss.Int.Basic
import QL.P01.LongCircuits.Bridge
import QL.P01.LongCircuits.Samples
import QL.P01.LongCircuits.SieveStages
import QL.P01.Pair.Prepare.Plain
import QL.Machine.Table.Sim.Tree
import QLStatement.P01.Lemmas.Circuits.Reversible
import QL.Close.Long.Hosted
import QLStatement.P01.Lemmas.States.PartOne
import QL.P01.Witness.Inputs
import QL.Num.Logs.Basic
public import PaperDetails.Common.Enumeration
public import PaperDetails.Common.Gram
public import PaperDetails.Common.Tree

/-! # Part 1 of paper 1: the hypotheses can be met, and the notions have the expected values on small cases -/

/-! ## Numbers, forms and widths -/

namespace QL.IntLat

open Matrix Real

/-- The numbers of Section 8: `N ≈ 2^841` for `m = 1024`. -/
example : Nat.log 2 (Sieve.parN 1025 (145 * 1024 ^ 2)) = 841 := by decide +kernel

example (C β : ℕ) : TT C 1 β = β ^ C := by simp [TT]

example : TT 0 4 1 = 4 ^ 16 := by
  have h (k : ℕ) : logb 2 ((2 : ℝ) ^ k) = k := by simp [logb_pow]
  have h₄ : logb 2 (4 : ℝ) = 2 := by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h 2
  have h₁₆ : logb 2 (4 * 4 : ℝ) = 4 := by simpa [show (2 : ℝ) ^ 4 = 4 * 4 by norm_num] using h 4
  simp only [TT, Nat.cast_ofNat, h₁₆, h₄, pow_zero, mul_one]
  norm_num

variable {m : ℕ}

/-- The hypotheses on `G` and `(χ_i)` hold of `ℤ^m` and its standard basis. -/
example (hm : 1 ≤ m) :
    Matrix.PosDef (1 : Matrix (Fin m) (Fin m) ℤ) ∧ IsShortDual (1 : Matrix (Fin m) (Fin m) ℤ) 1 ((12 * m) ^ 2) :=
  ⟨Consistency.isForm_scalar one_pos, Consistency.isShortDual_scalar one_pos (Consistency.one_le_radius hm)⟩

/-- (Width) for `m = 1`, `ε = 1/2`: the least width is `(1 + (4 log 16)^(1/2)) / (2π)^(1/2) = 1.727…`; so `s² = 3` is
admitted and `s² = 2` is not. -/
private theorem wide_iff {a : ℚ} (ha : 0 < a) :
    IsWide (1 : Matrix (Fin 1) (Fin 1) ℤ) (a • 1) (1 / 2) ↔ √(a⁻¹ : ℝ) + √(4 * log 16 * a⁻¹) ≤ √(2 * π) := by
  have e : (a • (1 : Matrix (Fin 1) (Fin 1) ℚ))⁻¹ = a⁻¹ • 1 := inv_eq_left_inv (by simp [smul_smul, ha.ne'])
  have w : Sampler.WidthCond (matR (a • (1 : Matrix (Fin 1) (Fin 1) ℚ))) (1 / 2 : ℚ) ↔
      √(a⁻¹ : ℝ) + √(4 * log 16 * a⁻¹) ≤ √(2 * π) := by
    rw [Sampler.WidthCond, inv_map_ringHom, e, Consistency.sSup_spectrum_scalar le_rfl]
    norm_num [trace]
  exact ⟨fun h => w.1 h.width, fun h => ⟨by simpa using PosDef.one.smul ha, w.2 h⟩⟩

example : IsWide (1 : Matrix (Fin 1) (Fin 1) ℤ) ((3 : ℚ) • 1) (1 / 2) ∧
    ¬IsWide (1 : Matrix (Fin 1) (Fin 1) ℤ) ((2 : ℚ) • 1) (1 / 2) := by
  rw [wide_iff (by norm_num), wide_iff (by norm_num), not_le]
  push_cast
  constructor <;> interval

/-- `gaussProb` is a probability: the sums converge. -/
example {G : Matrix (Fin m) (Fin m) ℤ} {Sg ε} (hG : Matrix.PosDef G) (h : IsWide G Sg ε) (c) :
    gaussProb G Sg c Set.univ = 1 := by
  rw [gaussProb_eq hG h.posDef,
    PMF.prob, (PMF.toOuterMeasure_apply_eq_one_iff ..).2 (Set.subset_univ _), ENNReal.toReal_one]

end QL.IntLat

/-! ## The lattice `ℤ` -/

namespace QL.Consistency

private theorem form : Matrix.PosDef (1 : Matrix (Fin 1) (Fin 1) ℤ) := isForm_scalar one_pos

private theorem short {R : ℚ} (h : 1 ≤ R) : IsShortDual (1 : Matrix (Fin 1) (Fin 1) ℤ) 1 R :=
  isShortDual_scalar one_pos h

end QL.Consistency

/-! ## The hypotheses of Proposition 3.8, Corollary 4.6 and Theorem 4.11 can be satisfied -/

namespace QL.Part1

open QL.Sieve

/-- The data of Proposition 3.8 exist: `J = ℤ`, `R = 2`, `d = 9`, `κ = 6`, `ε = 1/2`. -/
example : (∃ β, PrepInput β 2 9 (1 / 2) (1 : Matrix (Fin 1) (Fin 1) ℤ) 1) ∧ 2 * (9 : ℕ) * (2 : ℚ) ≤ 2 ^ 6 :=
  ⟨⟨_, le_rfl, le_rfl, by norm_num, le_rfl, Consistency.form, Consistency.short one_le_two, Nat.le_add_right ..,
    Nat.le_add_left .., by simp⟩, by norm_num⟩

/-- The count of Theorem 4.11 applies to the circuit that Theorem 5.2 executes: no other part of it is named `Prep`. -/
example {r β d k : ℕ} {R ε : ℚ} (G W : Matrix (Fin r) (Fin r) ℤ) :
    (lifting (classAction G k _) (prepCircuit β R d (k + 1) ε G W) Elimination.basis).circuit.count 0 ≤
      copies r (k + 1) := by
  refine thm_sieve.applications (fun _ => ?_) ?_ _
  · simp [classAction, Stab.Action.beside]
  · simp [prepCircuit, toStr, Staged.computing, Pair.classStagesBy, Pair.subtracting,
    Staged.count_each_eq_zero, count_superposition]

end QL.Part1

/-! ## The hypotheses of Sections 5 to 7 can be met, and `N(r, R)` has the expected value -/

namespace QL.Consistency

open QL.Sieve QL.Sampler

/-- Table 5.1 for `r = 1`, `R = 2`: `λ = 3`, `d = 144`, `κ = 10`, `μ = 10`, `N = 2 · 10 · 2^8`. -/
example : parLam 1 2 = 3 ∧ parD 1 2 = 144 ∧ parKappa 1 2 = 10 ∧ outcomes 1 10 = 10 ∧ parN 1 2 = 5120 := by
  decide +kernel

/-- Theorem 5.2: the string of a member of an output is the Hermite normal form of a basis. -/
example {r : ℕ} (P : Submodule ℤ (Fin r → ℤ)) : ∃ T : Matrix (Fin (Module.finrank ℤ P)) (Fin r) ℤ,
    IsHNF T ∧ rowSpan T = P ∧ enc P = enc ((0 : Fin r → ℤ), List.ofFn T.row) :=
  ⟨_, (hnfBasis_spec rfl).1, (hnfBasis_spec rfl).2, rfl⟩

/-- The inputs of Propositions 6.3 and 7.3 exist; so do those of Propositions 7.4 and 7.5, which are among them. -/
example : (∃ β, Decoder.Input β (1 : Matrix (Fin 1) (Fin 1) ℤ) 1 0) ∧ ∃ q : Draw, q.Valid :=
  have s : IsShortDual (1 : Matrix (Fin 1) (Fin 1) ℤ) 1 ((12 * (1 : ℕ)) ^ 2) := short (by norm_num)
  ⟨⟨_ + 1, le_rfl, Nat.le_add_left .., Nat.le_succ _, form, s⟩, _, shape_spec.valid le_rfl form s⟩

end QL.Consistency

/-! ## Appendix A: the hypotheses can be met -/

namespace QL.Part1

open Real

/-- Lemma A.11 applies to `ℤ` with `a² = s² = 2`, `ε = 1/2`. -/
example : exp (-π * (2 : ℚ)) ≤ 1 / (24 * (1 : ℕ)) ∧ ∃ β, Nonempty (KleinInput 1 β 2 (1 / 2)) := by
  refine ⟨?_, _, ⟨⟨1, 2, .one, fun i => ?_, le_rfl⟩⟩⟩
  · logs
  · obtain rfl : i = 0 := Subsingleton.elim ..
    simp [gsSq]

/-- The inputs of Lemma A.1: `(m, G, V)`. -/
@[reducible] private def basisCtx : Ctx :=
  (Ctx.of (Σ m : UnaryNumber, Matrix (Fin m.n) (Fin m.n) ℚ × Matrix (Fin m.n) (Fin m.n) ℤ)).sub fun x =>
    x.2.1.PosDef ∧ x.2.2.det ≠ 0

/-- Lemma A.1 for the family of all inputs: one program, polynomial in the length of the input. -/
example : Poly basisCtx fun x => basisOfFullRank x.1.2.1 x.1.2.2 :=
  have h : Poly basisCtx fun x => x.1 := ⟨.inp, PBd.sz⟩
  h.sigma_snd.fst.basisOfFullRank h.sigma_snd.snd (fun x => x.2.1) fun x => x.2.2

/-! ## Fact A.10 (a), (b): small values -/

/-- The identity is computed in time one. -/
example (t : List Bool) : answer .id 1 t = t := by rw [Eval.id.answer_eq, BinaryTree.unbits_bits]

/-- A described program computes the identity, as `InPlaceCircuit` and `ReversibleCircuit` ask. -/
example : ∃ d, ∀ n, ∃ T : ℕ, n ≤ T ∧ leafCount d ≤ T ∧ Stab.Computes d T (Bits.string (n := n)) Bits.string := by
  have short {inp} : PBd ⟨Σ n, Bits n, inp, (·.1)⟩ fun x => leafCount x.2.string :=
    (((PBd.const 2).mul .sz).add (.const 1)).of_le fun x => (leafCount_bits_le _).trans_eq (by simp [Bits.string])
  obtain ⟨s, c, run⟩ := Poly.exists_dtime (f := fun x : Σ n, Bits n => x.2.string) ⟨.inp, short⟩ short
  let d := ProgramTable.table nofun s.det
  have more n : (n + 2) ^ c ≤ n + leafCount d + (n + 2) ^ c := Nat.le_add_left ..
  exact ⟨d, fun n => ⟨n + leafCount d + (n + 2) ^ c, by omega, by omega, _, (n + leafCount d + (n + 2) ^ c : ℕ),
    ProgramTable.at_table .., fun t =>
    (run ⟨n, t⟩).mono (Nat.cast_le.2 (more n)) (Nat.cast_le.2 (more n)) fun _ => id⟩⟩

/-- The register `k = 1`, `j = 2` holds a right angle; the rotation maps `|0⟩` to `|1⟩`. -/
example : let θ := 2 * π * Bits.val ![1, 0] / 2 ^ 2; Ket.rot (cos θ) (sin θ) 1 0 = 1 := by
  have right : 2 * π * Bits.val ![1, 0] / 2 ^ 2 = π / 2 := by
    simp [Bits.val, Fin.sum_univ_two, ZMod.val_one]
    ring
  simp [right, Ket.rot]

/-- The two qubits determine the basis state. -/
example : twoQubits (1, 0) = [true, false] ∧ twoQubits.Injective := by decide

end QL.Part1
