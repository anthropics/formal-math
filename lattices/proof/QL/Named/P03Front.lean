/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.Named.P02Towers
import QL.P03.PartOne.Ends.Basic
import QL.P03.PartOne.Classical
import QL.P03.PartOne.Ends.Cvp
import QL.P03.PartOne.ThroughSis
import QL.P03.Composition.NearLinear
import QL.P03.Prelim
import QL.P03.Limits.Repeat
import QL.P03.Limits.Text
import QL.P03.Side.Front
import QL.Cited.MV13.Fast
import QL.Close.Format.Printed
import QL.Close.Vegas.Solves
import QL.Quantum.Texts.Close.Access
import QL.P02.PartOne.ModuleEnd
import QLStatement.P01.Circuits.Input
import QLStatement.P01.Text.Decoding.Samples
import QLStatement.P02.Lemmas.Three.Tests
import QL.Named.Library.Errors
import QL.Named.Library.Quantum

/-! # Paper 3, Sections 1 to 13 and the first step of Lemma 18.8: the end theorems, of named programs

Nothing is assumed. -/

namespace QL.P03

open QL.Common

/-! The programs that are given a circuit are functions of a kit for the set of gates (`GateSet.OverStandard`). -/

/-- The programs that are read off the kit. -/
def gear (kit : Kit) from @Kit.Fits.kitted kit kit.table

/-- AUXILIARY, for the end theorems of paper 3 over `GateSet.OverStandard`. -/
theorem geared {kit : Kit} {𝒢 : GateSet} (h : kit.Fits 𝒢) : Gates.Kitted.By 𝒢.Gate (gear kit) :=
  Kit.Fits.kitted.xby kit 𝒢 h

/-- The same with the words for the rotations and phase shifts. -/
def turns (kit : Kit) from @Kit.Fits.turning kit kit.table

@[inherit_doc geared] theorem turned {kit : Kit} {𝒢 : GateSet} (h : kit.Fits 𝒢) : Gates.Turned.By 𝒢.Gate (turns kit) :=
  Kit.Fits.turning.xby kit 𝒢 h

variable {kit : Kit} {𝒢 : GateSet}

/-! ## Theorems A and 5.1 -/

/-- The data of the host that writes out the circuits of the programs with the exponents `a` and `C`. -/
def writerMade (kit : Kit) (a C : ℕ) : ℕ × BinaryTree × ℕ × ℕ from exists_writesOut (gear kit) a C
/-- No assumption. Section 2.1: coherent calls, written out in time linear in the size of the given circuit. -/
theorem writesOut_spec : GateSet.OverStandard fun 𝒢 kit => ∀ a C,
    WritesOut 𝒢.Gate (writerMade kit a C).1 a C (Expand.writer (writerMade kit a C).1 (writerMade kit a C).2) := by
  named

/-- The data of the programs. -/
def thmAMade (kit : Kit) : Made × ℕ × (BinaryTree × ℕ × ℕ) × (Play.Herald × ℕ) × ℕ × Expand.Linear from
  exists_thmA (turns kit)
@[inherit_doc thmAMade] def classicalMade :
    MadeAfter × Made × ((Tape.Source × ℕ) × ℕ) × ((Tape.Source × ℕ) × ℕ) × ℕ from exists_classical

/-- No assumption. P03 Theorem A. -/
theorem thmA_spec : GateSet.OverStandard fun 𝒢 kit =>
    let (s, l, w, r, e, s') := thmAMade kit
    ThmA 𝒢.Gate s.oalg (Expand.unroller l w s.oalg r) (Expand.machine l w s.oalg s') cA e := by named

/-- The converse of Theorem A: the data of the program that computes the distinguisher. -/
def converseMade (kit : Kit) : Machine.Source × ℕ from exists_converse (gear kit)
/-- No assumption. P03 Section 5.1, abstract. -/
theorem converse_spec : GateSet.OverStandard fun 𝒢 kit =>
    Converse 𝒢.Gate (converseMade kit).1.plain (converseMade kit).2 ∧
      ConverseShort 𝒢.Gate (converseMade kit).1.plain (converseMade kit).2 := by
  refine .of_kits fun 𝒢 kit h => ?_
  named using fun h => ⟨h, Converse.short h⟩

/-- The text after Theorem A: the data of the programs. -/
def amplifiedMade (kit : Kit) : Made × ℕ × (BinaryTree × ℕ × ℕ) × (Play.Herald × ℕ) × Expand.Linear × ℕ from
  exists_amplified (turns kit)
/-- No assumption. P03 Section 5.1: amplification by repetition. -/
theorem amplified_spec : GateSet.OverStandard fun 𝒢 kit =>
    let (s, l, w, r, s', e) := amplifiedMade kit
    Amplified 𝒢.Gate s.oalg (Expand.unroller l w s.oalg r) (Expand.machine l w s.oalg s') cA e := by named

/-- No assumption. P03 Theorem 5.1. -/
theorem classical_spec : Classical kappa classicalMade.1.oalg classicalMade.2.1.oalg (.ofSource classicalMade.2.2.1)
    (.ofSource classicalMade.2.2.2.1) classicalMade.2.2.2.2 := by named

/-- The data of the program that computes the numbers of Section 11. -/
def numbersMade : MadeAfter from exists_numbers
/-- No assumption. P03 Section 11: `N`, `θ`, `m̄`, `H²`, `J`, `r`, `κ` and `C_J` are computed from `n` and `δ`, in time
polynomial in `n` and the size of `δ`. -/
theorem numbers_named : numbersMade.oalg.Untold ∧ ∀ n δ, 1 ≤ n → 0 < δ → δ ≤ 1 → numbersMade.oalg.Maps n (n, δ)
    (bigN n, theta n δ, mbar n δ, hSq n δ, bigJ n δ, (1 / (2 * bigJ n δ) : ℚ), kappa n δ, cJ (bigJ n δ)) := by named

/-! ## Corollaries 5.2 and 12.1, Remarks 12.2 and 12.3 -/

/-- The program of Corollary 5.2 over the gates of the machine, which the machine forms run, and its degree. -/
def guestMade : Guest × ℕ from exists_controlsFixed
private theorem guest : ControlsFixed guestMade.1 guestMade.2 := by named

open P02 (progCoprime₁ progCoprime₂ progCoprime_towers)

/-- The data of the programs on the quantum machine. -/
def machineMade (kit : Kit) : (MadeU × MadeU × MadeU × MadeU) × MadeU × MadeU × MadeU × MadeU from
  @exists_cvpOnMachine (gear kit) guestMade.1 guestMade.2 progCoprime₁ progCoprime₂

/-- The programs for part (a) and for part (b). -/
abbrev onKeys (kit : Kit) : Solvers QRunner := .of MadeU.runner (machineMade kit).1
@[inherit_doc onKeys] abbrev onViews (kit : Kit) : Solvers QRunner := .of MadeU.runner (machineMade kit).2

private theorem machine_of_fits (h : kit.Fits 𝒢) :
    CvpFromLWE 𝒢.Gate (onKeys kit).minima (onKeys kit).closest cvpC guestMade.1.s.oalg guestMade.2
      progCoprime₁.oalg progCoprime₂.oalg ∧
    CvpFromRegev 𝒢.Gate (onViews kit).minima (onViews kit).closest cvpC guestMade.1.s.oalg guestMade.2
      progCoprime₁.oalg progCoprime₂.oalg ∧
    MinimaWide 𝒢.Gate (onKeys kit).wide (onViews kit).wide cvpC guestMade.1.s.oalg guestMade.2 ∧
    SvpFromTests 𝒢.Gate (onKeys kit).shortest (onViews kit).shortest cvpC guestMade.1.s.oalg guestMade.2
      progCoprime₁.oalg progCoprime₂.oalg := by
  named exists_cvpOnMachine 𝒢.Gate _ _ inferInstance _ _ (geared h) _ _ guest _ _ progCoprime_towers.1
    progCoprime_towers.2

/-- No assumption. P03 Corollary 12.1 (a), on the quantum machine. -/
theorem lwe_spec : GateSet.OverStandard fun 𝒢 kit =>
    CvpFromLWE 𝒢.Gate (onKeys kit).minima (onKeys kit).closest cvpC guestMade.1.s.oalg guestMade.2
      progCoprime₁.oalg progCoprime₂.oalg :=
  .of_kits fun _ _ h => (machine_of_fits h).1

/-- No assumption. P03 Corollary 12.1 (b), on the quantum machine. -/
theorem regev_spec : GateSet.OverStandard fun 𝒢 kit =>
    CvpFromRegev 𝒢.Gate (onViews kit).minima (onViews kit).closest cvpC guestMade.1.s.oalg guestMade.2
      progCoprime₁.oalg progCoprime₂.oalg :=
  .of_kits fun _ _ h => (machine_of_fits h).2.1

/-- No assumption. P03 Remark 12.2, on the quantum machine. -/
theorem wide_spec : GateSet.OverStandard fun 𝒢 kit =>
    MinimaWide 𝒢.Gate (onKeys kit).wide (onViews kit).wide cvpC guestMade.1.s.oalg guestMade.2 :=
  .of_kits fun _ _ h => (machine_of_fits h).2.2.1

/-- No assumption. P03 Section 5.1, search SVP, on the quantum machine. -/
theorem short_spec : GateSet.OverStandard fun 𝒢 kit =>
    SvpFromTests 𝒢.Gate (onKeys kit).shortest (onViews kit).shortest cvpC guestMade.1.s.oalg guestMade.2
      progCoprime₁.oalg progCoprime₂.oalg :=
  .of_kits fun _ _ h => (machine_of_fits h).2.2.2

/-- No assumption. P03 Remark 12.3, third sentence, on the quantum machine. -/
theorem params_spec : GateSet.OverStandard fun 𝒢 kit => CvpFromRegevParams 𝒢.Gate (onViews kit).closest :=
  .of_kits fun _ _ h => (machine_of_fits h).2.1.params

/-- No assumption. P03 Overview, «Further results», polynomial factors, on the quantum machine. -/
theorem factors_spec : GateSet.OverStandard fun 𝒢 kit =>
    PolynomialFactors 𝒢.Gate (onKeys kit).shortest (onKeys kit).closest (onViews kit).shortest
      (onViews kit).closest cvpC :=
  .of_kits fun _ _ h =>
    have ⟨lwe, regev, _, svp⟩ := machine_of_fits h
    polynomialFactors svp lwe regev

/-- The data of the programs over the gates of the given circuit: those of Section 12, the program of Corollary 5.2 that
they run with its degree, and the programs for the other forms of Corollary 5.2. -/
def overMade (kit : Kit) : Four MadeRunners × Four MadeRunners × Guest × ℕ × ℕ ×
    (BinaryTree × ℕ × ℕ) × (Play.Herald × ℕ) × Expand.Linear from
  @exists_cvpOverGates (turns kit) progCoprime₁ progCoprime₂

/-- The programs for part (a) and for part (b). -/
abbrev forKeys (kit : Kit) : Solvers Runners := .of .ofSource (overMade kit).1
@[inherit_doc forKeys] abbrev forViews (kit : Kit) : Solvers Runners := .of .ofSource (overMade kit).2.1
/-- The program of Corollary 5.2 and its degree. -/
abbrev fixedProg (kit : Kit) : PolyOracleProgram := (overMade kit).2.2.1.s.oalg
@[inherit_doc fixedProg] abbrev fixedDeg (kit : Kit) : ℕ := (overMade kit).2.2.2.1

private theorem over_of_fits (h : kit.Fits 𝒢) :
    (let (l, w, r, s) := (overMade kit).2.2.2.2
    Fixed 𝒢.Gate (fixedProg kit) (Expand.unroller l w (fixedProg kit) r) (Expand.machine l w (fixedProg kit) s)
      fixedC (fixedDeg kit)) ∧
    LweOverGates 𝒢.Gate (forKeys kit).minima (forKeys kit).closest cvpC (fixedProg kit) (fixedDeg kit)
      progCoprime₁.oalg progCoprime₂.oalg ∧
    RegevOverGates 𝒢.Gate (forViews kit).minima (forViews kit).closest cvpC (fixedProg kit) (fixedDeg kit)
      progCoprime₁.oalg progCoprime₂.oalg ∧
    MinimaWideOver 𝒢.Gate (forKeys kit).wide (forViews kit).wide cvpC (fixedProg kit) (fixedDeg kit) ∧
    SvpOverGates 𝒢.Gate (forKeys kit).shortest (forViews kit).shortest cvpC (fixedProg kit) (fixedDeg kit)
      progCoprime₁.oalg progCoprime₂.oalg := by
  named exists_cvpOverGates 𝒢.Gate _ _ inferInstance _ _ (turned h) _ _ progCoprime_towers.1 progCoprime_towers.2

/-- No assumption. P03 Corollary 5.2. -/
theorem fixed_spec : GateSet.OverStandard fun 𝒢 kit =>
    let (l, w, r, s) := (overMade kit).2.2.2.2
    Fixed 𝒢.Gate (fixedProg kit) (Expand.unroller l w (fixedProg kit) r) (Expand.machine l w (fixedProg kit) s)
      fixedC (fixedDeg kit) :=
  .of_kits fun _ _ h => (over_of_fits h).1

/-- No assumption. P03 Corollary 12.1 (a), over the given gates. -/
theorem lweOver_spec : GateSet.OverStandard fun 𝒢 kit =>
    LweOverGates 𝒢.Gate (forKeys kit).minima (forKeys kit).closest cvpC (fixedProg kit) (fixedDeg kit)
      progCoprime₁.oalg progCoprime₂.oalg :=
  .of_kits fun _ _ h => (over_of_fits h).2.1

/-- No assumption. P03 Corollary 12.1 (b), over the given gates. -/
theorem regevOver_spec : GateSet.OverStandard fun 𝒢 kit =>
    RegevOverGates 𝒢.Gate (forViews kit).minima (forViews kit).closest cvpC (fixedProg kit) (fixedDeg kit)
      progCoprime₁.oalg progCoprime₂.oalg :=
  .of_kits fun _ _ h => (over_of_fits h).2.2.1

/-- No assumption. P03 Remark 12.2, over the given gates. -/
theorem wideOver_spec : GateSet.OverStandard fun 𝒢 kit =>
    MinimaWideOver 𝒢.Gate (forKeys kit).wide (forViews kit).wide cvpC (fixedProg kit) (fixedDeg kit) :=
  .of_kits fun _ _ h => (over_of_fits h).2.2.2.1

/-- No assumption. P03 Section 5.1, search SVP, over the given gates. -/
theorem shortOver_spec : GateSet.OverStandard fun 𝒢 kit =>
    SvpOverGates 𝒢.Gate (forKeys kit).shortest (forViews kit).shortest cvpC (fixedProg kit) (fixedDeg kit)
      progCoprime₁.oalg progCoprime₂.oalg :=
  .of_kits fun _ _ h => (over_of_fits h).2.2.2.2

/-- No assumption. P03 Remark 12.3, third sentence, over the given gates. -/
theorem paramsOver_spec : GateSet.OverStandard fun 𝒢 kit => RegevParamsOver 𝒢.Gate (forViews kit).closest :=
  .of_kits fun _ _ h => (over_of_fits h).2.2.1.params

/-- No assumption. P03 Overview, «Further results», polynomial factors, over the given gates. -/
theorem factorsOver_spec : GateSet.OverStandard fun 𝒢 kit =>
    PolynomialFactorsOver 𝒢.Gate (forKeys kit).shortest (forKeys kit).closest (forViews kit).shortest
      (forViews kit).closest cvpC :=
  .of_kits fun _ _ h =>
    have ⟨_, lwe, regev, _, svp⟩ := over_of_fits h
    polynomialFactorsOver svp lwe regev

/-- The data of the program on the quantum machine and of the two programs over the given gates. -/
def throughMade (kit : Kit) : MadeU × MadeRunners from exists_cvpThroughSis (turns kit)
/-- No assumption. P03 Remark 12.3, fifth and sixth sentence: through search LWE and SIS, without Theorem A; on the
quantum machine and over the given gates. -/
theorem through_spec : GateSet.OverStandard fun 𝒢 kit =>
    CvpThroughSis 𝒢.Gate (throughMade kit).1.runner (.ofSource (throughMade kit).2) := by named

/-! ## Fact 2.2 and its variant in Lemma 18.8

The programs are functions of the given program `P` and of the kit. -/

/-- The programs that compute the circuit and its template, and the two exponents. -/
def composers (kit : Kit) (P : PolyOracleProgram) : Tape.Source × Machine.Source × ℕ × ℕ from
  exists_composition kit P kit.table P.widthExponent P.timeExponent
/-- No assumption. P03 Fact 2.2, without the last sentence. -/
theorem composition_named : GateSet.OverStandard fun 𝒢 kit => ∀ P : PolyOracleProgram,
    Composition 𝒢 P (composers kit P).1.det (composers kit P).2.1.plain (composers kit P).2.2.1
      (composers kit P).2.2.2 := by named

/-- The same for calls that do not depend on the run. -/
def fixedComposers (kit : Kit) (P : PolyOracleProgram) (x₀ : BinaryTree) : Tape.Source × Machine.Source × ℕ × ℕ from
  exists_fixedComposition kit P x₀ kit.table P.widthExponent P.timeExponent
private theorem fixedComposition_shortest {𝒢 : GateSet} {kit : Kit} (h : kit.Fits 𝒢) (P : PolyOracleProgram)
    (dom : BinaryTree → Prop) (x₀ : BinaryTree) (shortest : ShortestIn dom x₀) :
    FixedComposition 𝒢 P dom (fixedComposers kit P x₀).1.det
      (fixedComposers kit P x₀).2.1.plain (fixedComposers kit P x₀).2.2.1 (fixedComposers kit P x₀).2.2.2 := by named

/-- No assumption. P03 Fact 2.2, last sentence, for every set of inputs; one of them is built into the programs. -/
theorem fixedComposition_named :
    GateSet.OverStandard fun 𝒢 kit => ∀ (P : PolyOracleProgram) (dom : BinaryTree → Prop), ∃ x₀,
    FixedComposition 𝒢 P dom (fixedComposers kit P x₀).1.det (fixedComposers kit P x₀).2.1.plain
      (fixedComposers kit P x₀).2.2.1 (fixedComposers kit P x₀).2.2.2 :=
  .of_kits fun _ _ h P dom => (exists_shortestIn dom).imp (fixedComposition_shortest h P dom)

/-- If all strings are inputs, the programs depend on `P` only. -/
theorem fixedComposition_all : GateSet.OverStandard fun 𝒢 kit => ∀ P : PolyOracleProgram,
    FixedComposition 𝒢 P ⊤ (fixedComposers kit P .nil).1.det (fixedComposers kit P .nil).2.1.plain
      (fixedComposers kit P .nil).2.2.1 (fixedComposers kit P .nil).2.2.2 :=
  .of_kits fun _ _ h P => fixedComposition_shortest h P ⊤ .nil shortestIn_nil

/-- The same if the directions of the calls are given. -/
def listedComposers (kit : Kit) (P : PolyOracleProgram) : Tape.Source × Machine.Source × ℕ × ℕ from
  exists_listedComposition kit P kit.table P.widthExponent P.timeExponent
/-- No assumption. P03 Fact 2.2, last sentence, with the directions given. -/
theorem listedComposition_named : GateSet.OverStandard fun 𝒢 kit => ∀ P : PolyOracleProgram,
    ListedComposition 𝒢 P (listedComposers kit P).1.det (listedComposers kit P).2.1.plain
      (listedComposers kit P).2.2.1 (listedComposers kit P).2.2.2 := by named

/-- The same for the variant. -/
def builders (kit : Kit) (P : PolyOracleProgram) : Tape.Source × Machine.Source × ℕ × ℕ from
    exists_together kit P kit.table P.widthExponent P.timeExponent
/-- No assumption. P03 Lemma 18.8, first step of the proof. -/
theorem together_named : GateSet.OverStandard fun 𝒢 kit => ∀ P : PolyOracleProgram,
    Together 𝒢 P (builders kit P).1.det
      (builders kit P).2.1.plain (builders kit P).2.2.1 (builders kit P).2.2.2 := by named

end QL.P03

#named
