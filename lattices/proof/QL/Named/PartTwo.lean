/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.End
import QL.P01.Main.PartTwo
import QL.P01.Main.NP
import QL.P01.Main.Slopes
import QL.P01.Main.HermitianSlopes
import QL.P01.Claims.Programs.WithOracle
import QL.P01.KEM.InRange
import QL.P01.KEM.DSA
import QL.P01.Lemmas.Masses
import QL.P01.Text.Assumed
import QLStatement.P01.Ends
import QL.P01.Claims.Lattices.Ideals
import QL.P01.Claims.Numbers.Rates
import QL.P01.Text.Abstract
import QL.P02.Module.Quasi
import QL.Quantum.Built.OneCircuit.Runner
import QL.P01.Claims.Programs.Basic
import QL.P01.Claims.Programs.Queried
import QL.P01.Claims.Programs.QueriedInBits
import QL.P01.Zero.Trusted.Finder
import QL.Quantum.Uniform.Calls.HoleTapes
import QLStatement.Cited.Text.LWE.OHCP
import QLStatement.P01.Lemmas.Five.Rows

/-! # Paper 1, Part 2: the end theorems, of named programs -/

namespace QL.ModuleLattices

open Crypto Machine Sampler

extract exists_budgeted_given

section
variable (z : StopData)

/-- The programs over the algorithm of Corollary 9.9 with the data `z`. -/
def programsOver : Programs from exists_programs z

/-- The quantum program and the verifier for the program `A` with a filtration oracle. -/
def answerer (A : Common.PolyOracleProgram) : ReportingProg from exists_answering A z A.widthExponent A.timeExponent

/-- The same, for a program whose queries and answers travel bit by bit. -/
def bitAnswerer (A : Prog (Adjoin (Adjoin Empty)) Empty) : ReportingProg from exists_answeringInBits A z

@[inherit_doc programsOver] def familiesOver : Families where
  answering A := (answerer z A).verified
  moduleKey D m C := (MLWE.keyFinderOver z D m C).quasi
  moduleList D m C := (MLWE.keyListerOver z D m C).quasi
  keys k := (KEM.keyProgramOver z k).quasi
  messages k := (KEM.messageProgramOver z k).quasi
  signingKeys k := (DSA.signingKeyProgramOver z k).quasi

@[inherit_doc programsOver] def solversOver : End.Solvers := (programsOver z).solvers (familiesOver z)

variable {z} [Supplier] {stop T} (h : Budgeted.By stop T z)

/-- They carry out the paper's algorithms. -/
private theorem programsOver_spec (h : Budgeted.By stop T z) : letI := settings T; ∃ δ, ∀ y : Families, y.Hold →
    End.Hold δ ((programsOver z).solvers y) ∧ HoldsInRuns ((programsOver z).solvers y).filtration.P := by
  named exists_programs _ stop T _ h

/-- The statements hold for the approximations and the routines of the library. -/
private theorem hold_over (h : Budgeted.By stop T z) : letI := settings T
    ∃ δ, End.Hold δ (solversOver z) ∧ HoldsInRuns (solversOver z).filtration.P := by
  obtain ⟨δ, holds⟩ := programsOver_spec h
  obtain ⟨paper, hs⟩ := h
  refine ⟨δ, holds _ (@Families.Hold.mk _ (settings T) _ (fun A => ?_) (MLWE.moduleKey_over hs paper)
    (MLWE.moduleList_over hs paper) (KEM.keysInFamilies_over hs paper)
    (KEM.messagesInFamilies_over hs paper) (DSA.signingKeysInFamilies_over hs paper))⟩
  dsimp only [familiesOver, ReportingProg.verified]
  rw [answerer]
  exact exists_answering.xby A stop _ hs paper

/-- The program of Corollary 9.9 holds qubits only while it runs a circuit or a given program. -/
private theorem holdsInRuns_over (h : Budgeted.By stop T z) : let x := solversOver z
    ∃ _ : Settings, Filters x.filtration.P x.filtration.V x.filtration.C ∧ HoldsInRuns x.filtration.P := by
  obtain ⟨_, all, holds⟩ := hold_over h
  let _ := settings T
  exact ⟨_, all.filtration, holds⟩

/-- The queries of `A` are answered by the algorithm that the program of Corollary 9.9 executes. -/
private theorem answeringInBits_over (h : Budgeted.By stop T z) (A : Prog (Adjoin (Adjoin Empty)) Empty) :
    let x := (solversOver z).filtration
    ∃ _ : Settings, Filters x.P x.V x.C ∧
      AnsweringInBits (bitAnswerer z A).prog (bitAnswerer z A).verifier (bitAnswerer z A).C A := by
  obtain ⟨_, all, -⟩ := hold_over h
  obtain ⟨paper, hs⟩ := h
  let _ := settings T
  refine ⟨_, all.filtration, fun classical => ?_⟩
  rw [bitAnswerer]
  exact exists_answeringInBits.xby A classical stop _ hs paper classical

end

/-- The programs that run the sampler of Corollary 1.5. -/
def programs : Programs := programsOver paperData

/-- The programs of Part 2. -/
def solvers : End.Solvers := solversOver paperData

/-- They are `programs` and the programs of `moduleLWE_named`, `moduleLWEList_named` and of the families of ML-KEM and
ML-DSA; so `all_named` says that these execute the paper's algorithms. -/
theorem solvers_eq : solvers = programs.solvers
    { answering A := (answerer paperData A).verified
      moduleKey D m C := (MLWE.keyFinder D m C).quasi
      moduleList D m C := (MLWE.keyLister D m C).quasi
      keys k := (KEM.keyProgram k).quasi
      messages k := (KEM.messageProgram k).quasi
      signingKeys k := (DSA.signingKeyProgram k).quasi } := by
  rw [solvers, programs, MLWE.keyFinder, MLWE.keyLister, KEM.keyProgram, KEM.messageProgram,
    DSA.signingKeyProgram, solversOver, familiesOver]

/-- AUXILIARY, for `sameFind_named`: `all_named` with the approximations of the other end theorems. -/
theorem hold_named :
    ∃ quick T δ, @End.Hold _ { quick, stopping := T } inferInstance inferInstance δ inferInstance solvers := by
  obtain ⟨_, T, h⟩ := paperData_spec
  rw [solvers]
  exact ⟨_, T, (hold_over h).imp fun _ => And.left⟩

/-- Theorem 9.1, Theorem A (b), Theorem B, Theorem C, Theorem D, Corollary 9.9, Corollary 9.11, Corollary 13.2,
Proposition 13.5 (a), Corollary 13.8, Corollary 24.8; Section 12.5; and, beside the paper, keys of Module-LWE, ML-KEM
and ML-DSA: the fields of `End.Hold`. Nothing is assumed. -/
theorem all_named : End.All solvers := have ⟨_, _, δ, h⟩ := hold_named; ⟨_, _, _, _, δ, h⟩

/-- Remark 26.4 (d) and the text after Proposition 30.6: Theorem B (b), (d) on the ideals of `ℚ[x]/(xⁿ + 1)`. -/
theorem servesIdeals_named : NumberFields.ServesIdeals solvers.sivp.P solvers.dgs.P solvers.sivp.C solvers.dgs.C :=
  have ⟨_, _, _, _, _, all⟩ := all_named
  NumberFields.servesIdeals all.sivp.1 all.dgs.1

/-- Proof of Corollary 9.9, last sentence: the program holds qubits only while it runs a circuit. -/
theorem holdsInRuns_named : ∃ _ : Settings,
    Filters solvers.filtration.P solvers.filtration.V solvers.filtration.C ∧ HoldsInRuns solvers.filtration.P := by
  obtain ⟨_, _, h⟩ := paperData_spec
  rw [solvers]
  exact holdsInRuns_over h

/-- Corollary 9.11, for a program whose queries and answers travel bit by bit. -/
theorem answeringInBits_named (A : Prog (Adjoin (Adjoin Empty)) Empty) : let y := bitAnswerer paperData A
    ∃ _ : Settings, Filters solvers.filtration.P solvers.filtration.V solvers.filtration.C ∧
      AnsweringInBits y.prog y.verifier y.C A := by
  obtain ⟨_, _, h⟩ := paperData_spec
  rw [solvers]
  exact answeringInBits_over h A

/-- Section 12.5, «The range of parameters of Theorem C». -/
theorem rangeSolved_named : RangeSolved solvers.list.P :=
  have ⟨_, _, _, _, _, all⟩ := all_named
  all.list.1.rangeSolved

/-- Text after Proposition 13.5. -/
theorem smallRates_named : LS15.SmallRates solvers.sivp.P solvers.sivp.C :=
  have ⟨_, _, _, _, _, all⟩ := all_named
  LS15.smallRates all.sivp.2.1

/-- Text after Corollary 13.6. -/
theorem uniqueSVP_named : UniqueSVP solvers.filtration.P solvers.filtration.V solvers.filtration.C :=
  have ⟨_, _, _, _, _, all⟩ := all_named
  all.rankTwo.uniqueSVP

/-- The abstract, rank two. -/
theorem densestInRankTwo_named : DensestInRankTwo solvers.filtration.P solvers.filtration.C :=
  have ⟨_, _, _, _, _, all⟩ := all_named
  all.rankTwo.densestInRankTwo

/-- The programs whose sampling oracle executes `A₀` and `A₁`. -/
def solversGiven (A₀ A₁ : Prog Empty Empty) (C : ℕ) (e₀ : ℕ × ℕ) (e : ℕ) : End.Solvers :=
  solversOver (exists_budgeted_given.xdata A₀ A₁ C e₀ e)

/-- «ASSUME (SAMPLER)», (Sampler): the statements of `all_named` for any two programs as in (Sampler). -/
theorem assuming_named : End.Assuming solversGiven := fun A₀ A₁ C e₀ e h => by
  obtain ⟨_, _, paper⟩ := exists_budgeted_given.xby A₀ A₁ C e₀ e h
  obtain ⟨δ, all, -⟩ := @hold_over _ (.given e₀ e A₀ A₁) _ _ paper
  rw [solversGiven]
  exact ⟨_, _, _, _, δ, all⟩

/-- `holdsInRuns_named` under «Assume (Sampler)». -/
theorem holdsInRuns_assuming {A₀ A₁ C e₀ e} (h : IntLat.HypSampler A₀ A₁ C e₀ e) :
    let _ := Supplier.given e₀ e A₀ A₁
    let x := solversGiven A₀ A₁ C e₀ e
    ∃ _ : Settings, Filters x.filtration.P x.filtration.V x.filtration.C ∧ HoldsInRuns x.filtration.P := by
  obtain ⟨_, _, paper⟩ := exists_budgeted_given.xby A₀ A₁ C e₀ e h
  rw [solversGiven]
  exact @holdsInRuns_over _ (.given e₀ e A₀ A₁) _ _ paper

/-- `answeringInBits_named` under «Assume (Sampler)». -/
theorem answeringInBits_assuming {A₀ A₁ C e₀ e} (h : IntLat.HypSampler A₀ A₁ C e₀ e)
    (A : Prog (Adjoin (Adjoin Empty)) Empty) : let _ := Supplier.given e₀ e A₀ A₁
    let x := (solversGiven A₀ A₁ C e₀ e).filtration
    let y := bitAnswerer (exists_budgeted_given.xdata A₀ A₁ C e₀ e) A
    ∃ _ : Settings, Filters x.P x.V x.C ∧ AnsweringInBits y.prog y.verifier y.C A := by
  obtain ⟨_, _, paper⟩ := exists_budgeted_given.xby A₀ A₁ C e₀ e h
  rw [solversGiven]
  exact @answeringInBits_over _ (.given e₀ e A₀ A₁) _ _ paper A

/-- `rangeSolved_named` under «Assume (Sampler)». -/
theorem rangeSolved_assuming {A₀ A₁ C e₀ e} (h : IntLat.HypSampler A₀ A₁ C e₀ e) :
    RangeSolved (solversGiven A₀ A₁ C e₀ e).list.P :=
  let _ := Supplier.given e₀ e A₀ A₁
  have ⟨_, _, _, _, _, all⟩ := assuming_named A₀ A₁ C e₀ e h
  all.list.1.rangeSolved

/-- `smallRates_named` under «Assume (Sampler)». -/
theorem smallRates_assuming {A₀ A₁ C e₀ e} (h : IntLat.HypSampler A₀ A₁ C e₀ e) :
    LS15.SmallRates (solversGiven A₀ A₁ C e₀ e).sivp.P (solversGiven A₀ A₁ C e₀ e).sivp.C :=
  let _ := Supplier.given e₀ e A₀ A₁
  have ⟨_, _, _, _, _, all⟩ := assuming_named A₀ A₁ C e₀ e h
  LS15.smallRates all.sivp.2.1

/-- `uniqueSVP_named` under «Assume (Sampler)». -/
theorem uniqueSVP_assuming {A₀ A₁ C e₀ e} (h : IntLat.HypSampler A₀ A₁ C e₀ e) :
    let x := solversGiven A₀ A₁ C e₀ e
    UniqueSVP x.filtration.P x.filtration.V x.filtration.C :=
  let _ := Supplier.given e₀ e A₀ A₁
  have ⟨_, _, _, _, _, all⟩ := assuming_named A₀ A₁ C e₀ e h
  all.rankTwo.uniqueSVP

/-- The programs with a filtration oracle, and their exponents. -/
def oracleLister : Tape.Source × ℕ from exists_listDecoding
@[inherit_doc oracleLister] def oracleDecoder : Tape.Source × ℕ from exists_uniqueDecoding
@[inherit_doc oracleLister] def oracleBelow : Tape.Source × ℕ from exists_decodingBelow
@[inherit_doc oracleLister] def oracleSolver : Tape.Source × ℕ from exists_solutions

/-- Theorem 11.14 -/
theorem listDecoding_named : ListDecoding oracleLister.1.oracle oracleLister.2 := by named

/-- Corollary 11.15 -/
theorem uniqueDecoding_named : UniqueDecoding oracleDecoder.1.oracle oracleDecoder.2 := by named

/-- Corollary 11.17 -/
theorem decodingBelow_named : DecodingBelow oracleBelow.1.oracle oracleBelow.2 := by named

/-- Corollary 12.2 -/
theorem solutions_named : Solutions oracleSolver.1.oracle oracleSolver.2 := by named

/-- Two verifiers, and the constant of their time and of the lengths of the witnesses. -/
abbrev NamedBoth : Type := Source × Source × ℕ

/-- The verifier for membership. -/
def NamedBoth.yes (x : NamedBoth) : Prog Empty Empty := x.1.plain
/-- The verifier for the complement. -/
def NamedBoth.no (x : NamedBoth) : Prog Empty Empty := x.2.1.plain
/-- The constant. -/
def NamedBoth.C (x : NamedBoth) : ℕ := x.2.2

/-- The verifiers for `nd_j Λ ≤ λ`. -/
def tripleJudges (k₀ : ℕ) : NamedBoth from exists_triples k₀

/-- The verifiers for semistability. -/
def semistableJudges (k₀ : ℕ) : NamedBoth from exists_semistables k₀

/-- Corollary 24.9 -/
theorem npconp_named (k₀ : ℕ) :
    SemistablesInBoth (semistableJudges k₀).yes (semistableJudges k₀).no (semistableJudges k₀).C k₀ ∧
      TriplesInBoth (tripleJudges k₀).yes (tripleJudges k₀).no (tripleJudges k₀).C k₀ := by
  named exists_semistables k₀, exists_triples k₀ using fun h h' => ⟨h, h'⟩

/-! ## Trusted statements that speak of no program

Lemma 10.5 (Additivity), Theorem 10.7, Corollary 10.8 and Theorem 25.1 (a), over all number fields, are the marked
theorems `additivity`, `slopeFiltration`, `canonicalFiltration` and `maximalSlopes` of `QL/P01/Main/Slopes`. -/

/-- Theorem 10.1 -/
theorem canonicalFiltration_holds : CanonicalFiltration := canonicalFiltration

/-- Proposition 12.7 -/
theorem randomMatrices_holds : RandomMatrices := randomMatrices

/-- Lemma 12.13 -/
theorem uniqueBounded_holds : UniqueBounded := KEM.uniqueBounded

/-- Section 12.5, «The range of parameters of Theorem C»: the claims on numbers. -/
theorem rangeOfRates_holds : RangeOfRates := rangeOfRates

/-- Table 12.1 -/
theorem table_holds : KEM.Table := KEM.table

/-- Section 12.5, «Samples in ML-KEM and ML-DSA», third item. -/
theorem signingIsCorrect_holds : DSA.SigningIsCorrect := DSA.signingIsCorrect

/-- Definition 13.4 and the text after it: the instances of Mod-GIVP are module lattices. -/
theorem instancesAreLattices_holds : LS15.InstancesAreLattices := LS15.instancesAreLattices

/-- Proposition 13.5 (b) -/
theorem largeRates_holds : LS15.LargeRates := LS15.largeRates

/-- Corollary 13.6 -/
theorem rankTwoModules_holds : RankTwoModules := rankTwoModules

/-- Corollary 13.8 -/
theorem ntruFiltration_holds : NTRUFiltration := ntruFiltration

/-- Corollary 15.14, Theorem 25.1 (b), Corollary 25.17 -/
theorem integralForms_holds : HermitianLattice.IntegralForms := HermitianLattice.integralForms

/-- Overview, «Conventions»: the lengths of inputs in words and in bits. -/
theorem padding_holds : IntLat.Padding := IntLat.padding

end QL.ModuleLattices

/-! ## Lemma 13.1 -/

namespace QL.Deferred

open Crypto Machine

extract exists_oneCircuit exists_oneCircuitOver

/-- The program that writes the circuits for the program `A` of the machine, and its exponent. -/
def circuitWriter := fun A => exists_oneCircuit.xdata A

/-- Lemma 13.1, for a program of the machine -/
theorem oneCircuit_named (A : Prog Empty Empty) : OneCircuit A (circuitWriter A).1.plain (circuitWriter A).2 :=
  exists_oneCircuit.xby A

/-- As `circuitWriter`, for an algorithm over the gates `𝒢`, given the numbers of the NOT, Hadamard, CNOT and Toffoli
gates. -/
def circuitWriterOver := fun 𝒢 x h cnot ccx A => exists_oneCircuitOver.xdata 𝒢 x h cnot ccx A

/-- Lemma 13.1, for an algorithm over any fixed finite set of gates -/
theorem oneCircuitOver_named {𝒢 : GateSet} (h𝒢 : 𝒢.Elementary) : ∃ x h cnot ccx, ∀ A,
    OneCircuitOver 𝒢 A (circuitWriterOver 𝒢 x h cnot ccx A).1.plain (circuitWriterOver 𝒢 x h cnot ccx A).2 :=
  have ⟨x, h, cnot, ccx, gates⟩ := exists_finds h𝒢
  ⟨x, h, cnot, ccx, exists_oneCircuitOver.xby 𝒢 x h cnot ccx gates⟩

end QL.Deferred

/-! ## Paper 2, Remark 10.3, of these programs -/

namespace QL.P02

open ModuleLattices (solvers all_named)

/-- P02 Remark 10.3. Nothing is assumed. -/
theorem smallRanks_named :
    End.SmallRanks solvers.sivp.P solvers.sis.P solvers.sis.N solvers.sivp.C solvers.sis.C :=
  have ⟨_, _, _, _, _, all⟩ := all_named
  smallRanks all.sivp.1 all.sis.1

end QL.P02

#named
