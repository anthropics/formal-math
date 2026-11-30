/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Regev
public import QLStatement.P01.Text.One.Inputs
import QL.P01.Part1.RegevLat
import QL.P01.LongCircuits.Samples
import QL.P01.LongCircuits.Draws
import QL.Quantum.Built.Tables
import QL.Num.Bits.Basic
import Mathlib.Data.Int.Star

/-! # Consistency: the hypotheses of Propositions 7.3 and B.2 are met -/

public section

namespace QL.Regev.StepInput

open Matrix Common Sampler

variable {s : Size}

theorem word_injective : (word (s := s) (a := s.m * s.log)).Injective := by
  let bits (t : Words s.m s.log) := (List.ofFn t).map fun r => (List.range s.log).map r.val.testBit
  have lengths t : (bits t).map List.length = .replicate s.m s.log := by simp [bits, Function.comp_def]
  have whole t : List.ofFn (word (a := s.m * s.log) t) = (bits t).flatten :=
    (ofFn_padTo (l := (bits t).flatten) (by simp [lengths])).trans (by simp [lengths])
  intro t t' same
  have rows : bits t = bits t' := List.eq_iff_flatten_eq.2 ⟨by rw [← whole, ← whole, same], by rw [lengths, lengths]⟩
  exact funext fun i => ZMod.ext_of_testBit le_rfl (by simpa [bits, funext_iff] using congrArg (·[i.1]?) rows)

/-- Every function of the coset is the output of some circuit. -/
private theorem exists_circuit (f : Words s.m s.log → Option (Fin s.m → ℤ)) :
    ∃ 𝒞 : Common.QuantumCircuit, 𝒞.WellFormed ∧ 𝒞.inputQubits = s.m * s.log ∧
      ∀ k, success 𝒞 0 s k = if f (Ket.residueOf _ k) = some k then 1 else 0 := by
  obtain ⟨b, wide⟩ := Finite.exists_le fun t => 2 * leafCount (f t)
  obtain ⟨w, steps, wf, -, law⟩ := Gates.Tabular.exists_law (G := Crypto.Gate)
    fun x => writeOut b (f (Function.invFun word x))
  refine ⟨_, wf, rfl, fun k =>
    (congrArg (PMF.prob · _) ((congrFun Common.QuantumCircuit.lawFrom_blank _).trans (law _))).trans ?_⟩
  have read (t) : reading (.ofFn (writeOut b (f t))) = f t := reading_writeOut fun z same =>
    le_trans (Nat.mul_le_mul_left _ (same ▸ Nat.le_add_left ..)) (wide t)
  simp [Function.leftInverse_invFun word_injective _, PMF.pr_pure, read]

/-- The call of Proposition 7.3 in the proof of Proposition 7.4, for `Λ = ℤ`, is valid. -/
private theorem valid_one : (shapeDraw (1 : Matrix (Fin 1) (Fin 1) ℤ) 1 (widthSq 1)).Valid :=
  shape_spec.valid le_rfl .one ⟨by simp, fun i => by
    obtain rfl := Subsingleton.elim 0 i
    norm_num [dualSq, quad_apply, dotProduct, mulVec]⟩

/-- The hypotheses of Proposition 7.3 are met. -/
theorem _root_.QL.IntLat.exists_isDraw : ∃ q : Draw, 1 ≤ q.m ∧ IntLat.IsDraw q := ⟨_, le_rfl, valid_one.isDraw⟩

/-- The hypotheses of Proposition B.2 are met. -/
theorem exists_rare : ∃ (𝒞 : Common.QuantumCircuit) (m β : ℕ) (ε : ℚ), let s : Size := ⟨m, ε, β, 𝒞.outputQubits + 1⟩
    ∃ (x : StepInput s) (E : x.Lattice (EuclideanSpace ℝ (Fin m))),
      1 ≤ m ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 𝒞.WellFormed ∧ 𝒞.inputQubits = m * s.log ∧ E.mass ≤ 1 / 3 ∧ E.miss 𝒞 0 ≤ 1 / 2 := by
  classical
  obtain ⟨q, valid⟩ : ∃ q : Draw, q.Valid := ⟨_, valid_one⟩
  let step := q.step (leafCount q)
  let error t := if h : ∃ z, Decoder.IsError q.G (step.target t) z then some h.choose else none
  have rare := valid.rare le_rfl (fun t => .pure (error t)) fun t z near => by
    have found : error t = some z :=
      (dite_eq_left ⟨z, near⟩).trans (congrArg _ ((Exists.choose_spec ⟨z, near⟩).unique valid.form near))
    simp [found, PMF.real, div_nonneg, sq_nonneg]
  obtain ⟨𝒞, wf, coset, sure⟩ := exists_circuit (s := step.toSize) fun t => ((error t).map step.scale).map Words.val
  let x : StepInput ⟨q.m, q.ε, step.bits, 𝒞.outputQubits + 1⟩ :=
    ⟨q.gram, q.c, (valid.step le_rfl).posDef, Draw.len_le le_rfl⟩
  let x₀ : StepInput step.toSize := ⟨x.gram, x.c, x.posDef, x.bits⟩
  obtain ⟨E⟩ := x.nonempty_lattice
  let E₀ : x₀.Lattice _ := ⟨E.Λ, E.isLat, E.e, E.c, E.mem, E.gram, E.center⟩
  have same (k) : success 𝒞 0 step.toSize k = step.success (fun t => .pure ((error t).map step.scale)) k := by
    rw [sure]
    simp [Regev.success, PMF.pr_pure]
  refine ⟨𝒞, _, _, _, x, E, valid.pos, valid.eps_pos, valid.eps_le, wf, coset, E.mass_eq ▸ rare.mass, ?_⟩
  change E₀.miss 𝒞 0 ≤ _
  simp only [Lattice.miss, same, E₀.tsum_eq_miss]
  simpa only [PMF.pure_map] using rare.miss

end QL.Regev.StepInput
