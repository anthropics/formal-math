/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Density.Adversary
public import QL.Prob.Coupling.Functional
public import Crypto.Words.BitVec
import Crypto.Words.Pack
import QL.Text.Party.Near
public import QLStatement.Base.Model.Access
public import QLStatement.Base.Tie.Party.Marks
public import QLStatement.Base.Model.Lawful

/-! # The weight of a state that is not normalized; measurements; copies of the advice -/

public section

namespace QL.Density

open Crypto Matrix QL.Cryptography
open scoped ComplexOrder ENNReal

variable {w : ℕ} {G : Type} [Gates G] {τ : Crypto.QState w}

/-! ## The weight of a run -/

/-- The probability of the results that have led to the state. -/
@[expose] noncomputable def mass (τ : Crypto.QState w) : ℝ≥0∞ := .ofReal τ.trace.re

theorem IsState.mass {σ : Crypto.QState w} (h : IsState σ) : mass σ = 1 := by simp [Density.mass, h.2]

theorem mass_act [Gates.Matrices G] [Gates.Lawful G] (C : StepList w G) (h : τ.PosSemidef) :
    mass (C.act τ) = mass τ := by rw [mass, (C.act_pos h).2, mass]

theorem mass_mul_results (h : τ.PosSemidef) (l : List (Fin w)) (x) : mass τ * results l τ x = mass (read l x τ) := by
  rw [mass, mass, ← mul_real_results h, ENNReal.ofReal_mul (trace_re_nonneg h), PMF.ofReal_real]

theorem mass_mul_lex_results (h : τ.PosSemidef) (l : List (Fin w)) (F : (Fin l.length → Bool) → ℝ≥0∞) :
    mass τ * (𝔼⁻ y ← results l τ, F y) = ∑ x, mass (read l x τ) * F x := by
  simp only [tsum_fintype, Finset.mul_sum, ← mul_assoc, mass_mul_results h]

variable {a : ℕ}

/-! ## Measurements -/

private theorem mass_read (h : τ.PosSemidef) (l : List (Fin w)) (q) :
    mass (read l q τ) = ∑ x, if l.map (bitsEquiv _ x) = .ofFn q then ENNReal.ofReal (τ x x).re else 0 := by
  have nonneg (x) : 0 ≤ (diag (read l q τ) x).re := (Complex.le_def.1 (read_pos l q h).diag_nonneg).1
  rw [mass, trace, Complex.re_sum, ENNReal.ofReal_sum_of_nonneg fun x _ => nonneg x]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.diag_apply, read_apply, and_self]
  split <;> simp

theorem mass_mul_lex (h : τ.PosSemidef) (l : List (Fin w)) (F : BitSequence → ℝ≥0∞) :
    mass τ * (𝔼⁻ y ← (results l τ).map List.ofFn, F y) = ∑ x, ENNReal.ofReal (τ x x).re * F (l.map (bitsEquiv _ x)) :=
      by
  simp only [PMF.tsum_map_mul, mass_mul_lex_results h, mass_read h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [← List.ofFn_getElem_eq_map, List.ofFn_inj, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ## The advice -/

theorem IsState.copies {σ : Crypto.QState a} (h : IsState σ) (k : ℕ) : IsState (copies σ k) := by
  obtain ⟨φ, unit, rfl⟩ := h.exists_dens
  have entries : (Density.copies (dens φ) k).trace = ∏ _j : Fin k, (dens φ).trace := by
    simp only [trace, Matrix.diag_apply, Density.copies, of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact Fintype.sum_equiv ⟨blocks, pack, pack_blocks, blocks_pack⟩ _ _ fun _ => rfl
  exact ⟨copies_dens φ k ▸ posSemidef_dens, by rw [entries, h.2, Finset.prod_const_one]⟩

theorem Routine.prob_eq_pr [Gates.Matrices G] [Gates.Lawful G] (R : Routine a G) {σ : Crypto.QState a} (h : IsState σ)
    (good : BitSequence → Prop) :
    R.prob σ good = (R.law σ).prob {l | good l} := by
  classical
  have state := R.circuit.act_pos ((h.copies R.copyCount).extend R.zeroQubits).1
  have one : (R.circuit.act ((copies σ R.copyCount).extend R.zeroQubits)).trace.re = 1 := by
    rw [state.2, ((h.copies R.copyCount).extend R.zeroQubits).2, Complex.one_re]
  simp only [Routine.prob, Routine.law, ← mul_real_results state.1, one, one_mul, PMF.pr_map]
  exact (PMF.pr_eq_sum (s := Finset.univ) (by simp) _).symm

end QL.Density
