/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P03
public import PaperDetails.P03.Tied
public import QLStatement.P03.PartTwo
public import QL.P02.QKit
public import QL.Algo.Lattice.Basis.Solve
import QL.Close.Long.Quantum
import QL.P03.PartOne.Checks
import QL.Quantum.Texts.Close.Bounds
import QL.Text.Alg.Course.Meets
import QL.Prob.Test.Solvers

/-! # Paper 3: from the forms on the quantum machine to the minimal statements -/

public section

namespace QL.P03

open QL.Common Crypto

variable {𝒢 : GateSet} {X Y I : Type} {O : I → Type} [Enc X] [Enc Y] [Enc I] [∀ x, Enc (O x)] {P : Prog Empty Empty}
  {e e' u u' n : ℕ} {p p' : ℝ}

theorem attacksLWE_iff {V : QuantumCircuit 𝒢.Gate} {solver k m q p α δ} : AttacksLWE V solver k m q p α δ ↔
    LweArgs.Valid ⟨k, m, q, p, α, δ, solver⟩ ∧ LweArgs.Broken ⟨k, m, q, p, α, δ, solver⟩ V := by
  cases solver <;> simp only [AttacksLWE, Common.AttacksLWE, RandomFunction.testAdvantage_test] <;> rfl

theorem _root_.QL.GateSet.Standard.turned (h : 𝒢.Standard) : Gates.Turned 𝒢.Gate :=
  h.exists_kit.elim fun _ => (·.turning)

theorem FindsInTime.mono {x : X} {good : Y → Prop} (h : FindsInTime P e u x good p) (he : e ≤ e') (hu : u ≤ u')
    (hp : p' ≤ p) : FindsInTime P e' u' x good p' := by
  refine QuantumTime.mono h (Nat.cast_le.2 ?_) (fun _ => id) hp
  gcongr
  omega

section
variable {D : Common.QuantumCircuit 𝒢.Gate} {a : ℕ}

theorem IsDistinguisher.isTest (h : IsDistinguisher D a) : IsTest D a := ⟨h.1, h.2.1, h.2.2⟩

/-- The law `circuitAnswer` is the one of `Tests`. -/
theorem IsTest.tests_law {Y : Type} (h : IsTest D a) (bits : Y → List Bool) :
    Tests D bits (circuitAnswer D bits) := by
  have tests := h.tests bits
  simp only [hbit, Common.QuantumCircuit.law_box] at tests
  exact tests

end

variable {A : Both} {V : Common.QuantumCircuit 𝒢.Gate} {Q Q' : ℝ} {x : X}

/-- The program with templates and the program that runs them on the machine. -/
@[expose] def Both.forms (A : Both) : TiedForms := ⟨⟨A.R.prog, A.R.timeExponent, A.e⟩, A.P'.prog, A.P'.C⟩

theorem calls_of_coherent {μ : PMF (Option Y)}
    (h : A.R.Coherent u x (A.room u x) V 𝒢.Gate ⌊Q⌋₊ (A.room u x) (· = μ)) : A.forms.R.Calls u x V Q (· = μ) :=
  have ⟨halts, total, law⟩ := h.runs
  ⟨total, fun T allows => ⟨halts T allows, h.asks T allows, law T allows⟩⟩

theorem CircuitWriter.Calls.mono {R : CircuitWriter} {Φ : PMF (Option Y) → Prop} (h : R.Calls u x V Q Φ) (le : Q ≤ Q') :
    R.Calls u x V Q' Φ :=
  ⟨h.1, fun T long => ⟨(h.2 T long).1, fun 𝒪 r mem =>
    have ⟨l, log, formed, calls, size⟩ := (h.2 T long).2.1 𝒪 r mem
    ⟨l, log, formed, calls.trans (Nat.floor_le_floor le), size⟩, (h.2 T long).2.2⟩⟩

/-- The program determines the law of its output. -/
theorem CircuitWriter.Calls.unique {R : CircuitWriter} {μ ν : PMF (Option Y)} (h : R.Calls u x V Q (· = μ))
    (h' : R.Calls u x V Q' (· = ν)) : μ = ν := by
  have total := h.1
  obtain ⟨T, long⟩ := exists_nat_ge
    ((u : ℝ) ^ R.timeDegree * (bitSize x + ((bitSize x + u + 2) ^ R.sizeDegree : ℕ) + 2) ^ R.timeDegree)
  obtain ⟨K, obeys⟩ := exists_obeys (V.spec 𝒢.Gate) _
  obtain ⟨_, rfl, law⟩ := (h.2 T long).2.2 K obeys
  obtain ⟨_, rfl, law'⟩ := (h'.2 T long).2.2 K obeys
  exact congrArg _ (PMF.ext_some fun y => (law y).symm.trans (law' y))

/-- A program whose output has a law near to `ν` imitates `ν`. -/
theorem imitates_of_near {μ ν : PMF (Option Y)}
    (finds : ∀ good, A.P'.Finds u (x, V) good (μ.prob {o | good o}))
    (near : μ.totalVariation ν ≤ 2⁻¹ ^ bitSize x) : A.forms.Imitates u x V ν := fun good =>
  FindsInTime.mono (finds good) le_rfl le_rfl (by linarith [ν.pr_le_add_tv μ {o | good o}, PMF.tv_comm ν μ])

/-- The law `μ` of the output of the templates and the law `μ'` on the machine. -/
theorem Both.Returns.forms {μ μ' : PMF (Option Y)} (h : @Both.Returns _ _ _ .templates _ _ _ _ _ A u x V Q μ)
    (h' : @Both.Returns _ _ _ .compiled _ _ _ _ _ A u x V Q μ') :
    A.forms.Returns u x V Q μ ∧ ∀ good, FindsInTime A.forms.P A.forms.e u (x, V) good (μ'.prob {o | good o}) :=
  have ⟨finds, _, calls, near⟩ := h'
  ⟨⟨calls_of_coherent h.1, imitates_of_near finds ((calls_of_coherent calls).unique (calls_of_coherent h.1) ▸ near)⟩,
    finds⟩

theorem Both.Solves.forms {a : X} {S : Search I O}
    (h : @Both.Solves _ _ _ .templates _ _ _ A _ _ _ _ u a V Q S (1 - 2⁻¹ ^ n))
    (h' : @Both.Solves _ _ _ .compiled _ _ _ A _ _ _ _ u a V Q S (1 - 2⁻¹ ^ n)) : A.forms.Solves u a V Q S n :=
  fun x hx =>
    have ⟨μ, wins, returns⟩ := h x hx
    have ⟨_, wins', returns'⟩ := h' x hx
    have ⟨both, finds⟩ := returns.forms returns'
    ⟨μ, both, wins, (finds _).mono le_rfl le_rfl wins'⟩

/-! ## The program that is told `u` -/

section
variable {R : PolyOracleProgram} {Φ Φ' : PMF (Option Y) → Prop}

theorem Calls.mono (h : Calls R e u x V Q Φ) (he : e ≤ e') (le : Q ≤ Q') (imp : ∀ μ, Φ μ → Φ' μ) :
    Calls R e' u x V Q' Φ' :=
  PolyOracleProgram.Coherent.mono h (Nat.floor_le_floor le) (Nat.pow_le_pow_right (by omega) he) imp

/-- Only the code of the input matters. -/
theorem Calls.of_enc {X' : Type} [Enc X'] {x' : X'} (h : Calls R e u x V Q Φ) (same : enc x = enc x') :
    Calls R e u x' V Q Φ :=
  have tree : Calls R e u (enc x') V Q Φ :=
    same ▸ (⟨⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, h.2, h.3⟩ : Calls R e u (enc x) V Q Φ)
  ⟨⟨tree.1.1, tree.1.2, tree.1.3, tree.1.4⟩, tree.2, tree.3⟩

end

/-- The algorithm solves `S` in all forms. -/
abbrev Both.AllSolve (A : Both) (u : ℕ) (a : X) (V : Common.QuantumCircuit 𝒢.Gate) (Q : ℝ) (S : Search I O) (n : ℕ) :
    Prop := ∀ φ : Form, @Both.Solves _ _ _ φ _ _ _ A _ _ _ _ u a V Q S (1 - 2⁻¹ ^ n)

theorem Both.AllSolve.forms {a : X} {S : Search I O} (h : A.AllSolve u a V Q S n) : A.forms.Solves u a V Q S n :=
  (h .templates).forms (h .compiled)

/-- The statements write the parameters as a tuple `a'`. -/
theorem Both.AllSolve.byCalls {X' : Type} [Enc X'] {a : X} {a' : X'} {S S' : Search I O} (h : A.AllSolve u a V Q S n)
    (easier : S'.Sub S) (le : Q ≤ Q') (he : A.e₀ ≤ e := by rfl) (same : enc a = enc a' := by rfl) :
    SolvesByCalls A.R₀ e u a' V Q' S' n := fun x hx =>
  have ⟨_, wins, _, calls⟩ := h .templates x (easier x hx).1
  (Calls.mono (x := (a, x)) calls he le fun _ law => law ▸ wins.trans (easier.wins_le hx _)).of_enc
    (congrArg (fun t : BinaryTree => enc (t, x)) same)

end QL.P03
