/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.P03Front
import QL.P02.AverageCase.AverageEnd
import QL.P02.AverageCase.Remarks
import QL.P02.PartOne.End
import QL.P02.AverageCvp
import QL.P02.PartOne.ModuleEnd
import QL.P02.Module.Lower
import QL.P02.Tower.End
import QL.P02.PartTwo.ThmB
import QL.P02.PartTwo.Five
import QL.P02.PartTwo.Text
import QL.P02.PartThree.Gap
import QL.P02.PartThree.Replace
import QL.P02.PartThree.Short
import QL.P02.Q.Decoder

/-! # Paper 2: the end theorems, of named programs -/

namespace QL.P02

open Common End

attribute [local instance] Rounding.bits

/-! ## Part 1: Theorem A, Corollary 9.1, Theorem 10.2 -/

/-- The first algorithm of Theorem A. -/
def progA₁ : MadeAfter from exists_theoremA.1
/-- The second algorithm of Theorem A. -/
def progA₂ : MadeAfter from exists_theoremA.2

/-- P02 Theorem A and Remark 8.6; P03 Theorem 4.5. Nothing is assumed. -/
theorem progA_spec : End.TheoremA cA progA₁.oalg progA₂.oalg := by named

/-- The oracles of Theorem A exist if `q^n < 2^m` and `β² ≥ m`. -/
theorem sisOracleExists_named : SisOracleExists := sisOracleExists

/-- The first algorithm of Theorem A with the oracles of Corollary 9.1 (b). -/
def progAverage₁ : MadeAfter from exists_averageCase.1
/-- The second algorithm of Theorem A with the oracles of Corollary 9.1 (b). -/
def progAverage₂ : MadeAfter from exists_averageCase.2

/-- P02 Corollary 9.1 (a), (b) and the last claim. Nothing is assumed. -/
theorem progAverage_spec : AverageCase cClass progAverage₁.oalg progAverage₂.oalg := by named

/-- The oracle for SIS from a solver for SVP. -/
def progWorstSVP₁ : Made from exists_worstSVP.1
/-- The first algorithm of Theorem A with this oracle. -/
def progWorstSVP₂ : MadeAfter from exists_worstSVP.2.1
/-- The second algorithm of Theorem A with this oracle. -/
def progWorstSVP₃ : MadeAfter from exists_worstSVP.2.2

/-- P02 Corollary 9.1 (c) and the last claim, for SVP. Nothing is assumed. -/
theorem progWorstSVP_spec : WorstSVP cClass progWorstSVP₁.oalg progWorstSVP₂.oalg progWorstSVP₃.oalg := by named

/-- The oracle for SIS from a solver for SIVP. -/
def progWorstSIVP₁ : Made from exists_worstSIVP.1
/-- The first algorithm of Theorem A with this oracle. -/
def progWorstSIVP₂ : MadeAfter from exists_worstSIVP.2.1
/-- The second algorithm of Theorem A with this oracle. -/
def progWorstSIVP₃ : MadeAfter from exists_worstSIVP.2.2

/-- P02 Corollary 9.1 (c) and the last claim, for SIVP. Nothing is assumed. -/
theorem progWorstSIVP_spec : WorstSIVP cClass progWorstSIVP₁.oalg progWorstSIVP₂.oalg progWorstSIVP₃.oalg := by named

/-- The oracle for SIS from a solver for SMP. -/
def progWorstSMP₁ : Made from exists_worstSMP.1
/-- The first algorithm of Theorem A with this oracle. -/
def progWorstSMP₂ : MadeAfter from exists_worstSMP.2.1
/-- The second algorithm of Theorem A with this oracle. -/
def progWorstSMP₃ : MadeAfter from exists_worstSMP.2.2

/-- P02 Corollary 9.1 (c) and the last claim, for SMP. Nothing is assumed. -/
theorem progWorstSMP_spec : WorstSMP cClass progWorstSMP₁.oalg progWorstSMP₂.oalg progWorstSMP₃.oalg := by named

/-- The oracle for SIS from a solver for SAP. -/
def progWorstSAP₁ : Made from exists_worstSAP.1
/-- The first algorithm of Theorem A with this oracle. -/
def progWorstSAP₂ : MadeAfter from exists_worstSAP.2.1
/-- The second algorithm of Theorem A with this oracle. -/
def progWorstSAP₃ : MadeAfter from exists_worstSAP.2.2

/-- P02 Corollary 9.1 (c) and the last claim, for SAP. Nothing is assumed. -/
theorem progWorstSAP_spec : WorstSAP cClass progWorstSAP₁.oalg progWorstSAP₂.oalg progWorstSAP₃.oalg := by named

/-- The oracle for SIS from a solver for CVP. -/
def progWorstCVP₁ : Made from exists_worstCVP.1
/-- The first algorithm of Theorem A with this oracle. -/
def progWorstCVP₂ : MadeAfter from exists_worstCVP.2.1
/-- The second algorithm of Theorem A with this oracle. -/
def progWorstCVP₃ : MadeAfter from exists_worstCVP.2.2

/-- P02 Corollary 9.1 (c) and the last claim, for CVP. Nothing is assumed. -/
theorem progWorstCVP_spec : WorstCVP cClass progWorstCVP₁.oalg progWorstCVP₂.oalg progWorstCVP₃.oalg := by named

/-- The algorithm of Theorem 10.2. -/
def progModules : MadeAfter from exists_modules

/-- P02 Theorem 10.2. Nothing is assumed. -/
theorem progModules_spec : Modules cMod progModules.oalg := by named

/-- The algorithm of Theorem 10.2 with the oracle for fewer rows. -/
def progLowerRank : MadeAfter from exists_modulesOfLowerRank

/-- After Theorem 10.2: module lattices of lower rank. Nothing is assumed. -/
theorem progLowerRank_spec : ModulesOfLowerRank (2 * cMod) progLowerRank.oalg := by named

/-- The runs of the first algorithm of Theorem A for all powers of two, and the greedy algorithm. -/
def progUnknown₁ : MadeAfter from exists_unknownSuccess.1
/-- The runs of the second algorithm of Theorem A for all powers of two, and the choice of a closest vector. -/
def progUnknown₂ : MadeAfter from exists_unknownSuccess.2

/-- After Theorem A: unknown success probability. Nothing is assumed. -/
theorem progUnknown_spec : UnknownSuccess cA progUnknown₁.oalg progUnknown₂.oalg := by named

/-- The reductions of [DH11], [GMSS99] and [Mic08], which are stopped at their bounds. -/
def progCited : Five.MadeBounds from Five.exists_bounds

/-- The reduction of [DH11] over the first algorithm of Theorem A. -/
def progFromMinima : MadeAfter from @exists_closestFromMinima progCited

/-- After Theorem A: CVP from part (a). Nothing is assumed. -/
theorem progFromMinima_spec : ClosestFromMinima cA progFromMinima.oalg progCited.bounds := by named

/-! ## Part 1: Theorem 11.1, Corollary 11.2 (Proposition 11.6: `P02Towers.lean`) -/

/-- The two algorithms of Theorem 11.1. -/
def progSmall : MadeAfter × MadeAfter from @exists_smallStopped progCoprime₁ progCoprime₂

/-- P02 Theorem 11.1; P03 Theorem 4.6. Nothing is assumed. -/
theorem progSmall_spec :
    SmallModuli cSmall progSmall.1.oalg progSmall.2.oalg progCoprime₁.oalg progCoprime₂.oalg := by
  named @exists_smallStopped using fun h => h _ _ progCoprime_towers.1 progCoprime_towers.2

/-- The two algorithms of Corollary 11.2. -/
def progCollisions : MadeAfter × MadeAfter from @exists_collisions progCoprime₁ progCoprime₂

/-- P02 Corollary 11.2. Nothing is assumed. -/
theorem progCollisions_spec :
    Collisions cSmall progCollisions.1.oalg progCollisions.2.oalg progCoprime₁.oalg progCoprime₂.oalg := by
  named @exists_collisions using fun h => h _ _ progCoprime_towers.1 progCoprime_towers.2

/-! ## Part 2 -/

/-- The data of the exact algorithms for the dimensions below `C`. -/
def madeSmallRank (C : ℕ) (i : Fin 5) : Made from exists_small C i
/-- P02 Section 12, first paragraph of Part 2, for every `C`, in particular `C = 2^32` (Theorem B) and `C = 2^71`
(Corollary 17.5). Nothing is assumed. -/
theorem smallRank (C : ℕ) : SmallRank C fun i => (madeSmallRank C i).oalg := fun i => by named

namespace Rand

/-- The data of the programs of Remark 14.3, Corollaries 16.4, 16.6 and Theorem 17.2. -/
def madeSelf : MadeAfter from exists_selfReduction
@[inherit_doc madeSelf] def madeSample : MadeAfter from exists_samplesWn
@[inherit_doc madeSelf] def madeHaar : MadeAfter from exists_sivpFromHaar
@[inherit_doc madeSelf] def madePairs : MadeAfter from exists_filtrationFromPairs

/-- The oracles for random lattices exist. Nothing is assumed. -/
theorem oraclesExist_named : OraclesExist nZero := oraclesExist

/-- The data of the programs of Theorem B. -/
def madeB : MadeAfter × MadeAfter × MadeAfter from exists_theoremB
/-- Theorem B, for `n ≥ 2^32` and for `n ≥ 2`; part (b) is P03 Theorem 4.7. Nothing is assumed. -/
theorem theoremB : TheoremB cB madeB.1.oalg cB madeB.2.1.oalg madeB.2.2.oalg ∧
    TheoremB 2 madeB.1.oalg cAll madeB.2.1.oalg madeB.2.2.oalg := by
  named exists_theoremB using And.left

/-- Proposition 16.1, for the first program of Theorem B. Nothing is assumed. -/
theorem sivpFromHsvp : SivpFromHsvp cB madeB.1.oalg cB 2 ∧ SivpFromHsvp 2 madeB.1.oalg cAll 2 := by
  named exists_theoremB using And.right

/-- Corollary 16.4, in all dimensions `n ≥ 2`. Nothing is assumed. -/
theorem selfReduction : ∀ n₀ ≥ 2, SelfReduction n₀ madeSelf.oalg cB := by named

/-- Corollary 16.6; P03 Corollary 4.4; in all dimensions `n ≥ 2`. Nothing is assumed. -/
theorem sivpFromHaar : ∀ n₀ ≥ 2, SivpFromHaar n₀ madeHaar.oalg cB := by named

/-- Theorem 17.2, in all dimensions `n ≥ 2`. Nothing is assumed. -/
theorem filtrationFromPairs : ∀ n₀ ≥ 2, FiltrationFromPairs n₀ madePairs.oalg cPair := by named

/-- The claims of Section 12.1 on `𝒲_n`. Nothing is assumed. -/
theorem claimsWn : NearHaar nZero ∧ PartialConverse nZero 11 := ⟨nearHaar, partialConverse⟩

/-- First paragraph of Part 2: exact solutions of SMP. Nothing is assumed. -/
theorem exactMinima : ExactMinima := minima_of_smp

/-- Remark 14.3. Nothing is assumed. -/
theorem samplesWn : SamplesWn nZero madeSample.oalg 5 := by named

end Rand

namespace Five

/-- The data of the reduction from CVP to SIVP. -/
def madeCvp : Made from @exists_cvpFromSivp progCited

/-- The data of the reductions among the five problems. -/
def madeFive : Fin 5 → Fin 5 → Made from @exists_fiveProblems progCited

/-- Corollary 17.5, first claim, in all dimensions `n ≥ 2`. Nothing is assumed. -/
theorem cvpFromSivp : ∀ n₀ ≥ 2, CvpFromSivp n₀ madeCvp.oalg (2 ^ 71) progCited.bounds := by named

/-- Corollary 17.5, second claim, in all dimensions `n ≥ 1`. Nothing is assumed. -/
theorem fiveProblems : ∀ n₀ ≥ 1, FiveProblems n₀ 1000 (fun i j => (madeFive i j).oalg) progCited.bounds := by named

end Five

/-! ## Part 3 -/

/-- The data of the programs for the set of gates that `kit` describes, with the exponents of their bounds. -/
def madeC (kit : Kit) : MadeBoxAfter from exists_theoremC Rounding.fast_bits.xdata kit kit.table
@[inherit_doc madeC] def madeSides (kit : Kit) : MadeBoxAfter from exists_sides Rounding.fast_bits.xdata kit kit.table
@[inherit_doc madeC] def madeGap (kit : Kit) : MadeBoxAfter × ℕ from
  exists_searchToDecision Rounding.fast_bits.xdata kit kit.table
@[inherit_doc madeC] def madeShort (kit : Kit) : MadeBoxAfter from
  exists_shortOrOrthogonal Rounding.fast_bits.xdata kit kit.table
@[inherit_doc madeC] def madeFrom (kit : Kit) : MadeBoxAfter from exists_shortFromCircuit kit kit.table

/-- The data of the classical programs. -/
def madeClassical : MadeAfter × MadeAfter from exists_classical Rounding.fast_bits.xdata

/-- Proposition 23.1 ((a), (b)). Nothing is assumed. -/
theorem classical_spec : Rounded (End.Classical madeClassical.1.oalg madeClassical.2.oalg constC constC' 24) := by
  refine rounded_bits ?_
  named Rounding.fast_bits, @exists_classical using fun fast h => h _ _ fast

/-- The data of the program that runs the algorithm `R` for Problem 23.2 in place of the quantum step. -/
def madeClassicalC (R : PolyOracleProgram) (c : ℕ) : MadeAfter from
  exists_classicalC (c := c) Rounding.fast_bits.xdata R R.widthExponent R.timeExponent

@[inherit_doc madeClassicalC] def madeCircuits (R : PolyOracleProgram) (c : ℕ) : MadeAfter from
  exists_classicalCircuits (c := c) Rounding.fast_bits.xdata R R.widthExponent R.timeExponent

/-- After Problem 23.2, with oracles. Assumed: `R` solves the problem for `g = c √r`; `c ≥ 1` is the printed `g > 0`. -/
theorem classicalC (R : PolyOracleProgram) {c : ℕ} (hc : 1 ≤ c) :
    Rounded (ClassicalC R (madeClassicalC R c).oalg c constC) := by
  refine rounded_bits ?_
  named Rounding.fast_bits, @exists_classicalC using fun fast made => made c _ _ fast R hc

/-- The same with circuits. Assumed: `R` solves the problem for `g = c √r`; `c ≥ 1` is the printed `g > 0`. -/
theorem classicalCircuits (R : PolyOracleProgram) {c : ℕ} (hc : 1 ≤ c) :
    Rounded (ClassicalCircuits R (madeCircuits R c).oalg c constC) := by
  refine rounded_bits ?_
  named Rounding.fast_bits, @exists_classicalCircuits using fun fast made => made c _ _ fast R hc

/-! ## Fact 19.2 and Lemma 19.4 -/

open P03

/-- The programs that compute the circuit of the decoder and its template from the description, and two exponents. -/
def decoderMakers (kit : Kit) : Machine.Source × Machine.Source × ℕ × ℕ from exists_algDecoder kit kit.table

/-- The same for mixed advice. -/
def mixedMakers (kit : Kit) : Machine.Source × Machine.Source × ℕ × ℕ from exists_mixedDecoder kit kit.table

/-- Lemma 19.4, the purification, over every set of gates as in Section 19.1; P03 Lemma 2.4. -/
theorem purifies_named {𝒢 : GateSet} (h : 𝒢.Standard) : Purifies 𝒢 := h.exists_kit.elim fun _ => purifies

/-! ## Every set of gates as in Section 19.1 -/

/-- The quantum results of Part 3, Lemma 19.4 and Fact 19.2 over the set `𝒢`, for the programs
that are made from `kit`. -/
structure ForGates (𝒢 : GateSet) (kit : Kit) : Prop where
  /-- Theorem C, Theorem 18.1, Corollary 18.2, Proposition 22.2 (Theorems C and 18.1, Corollary 18.2, Proposition
  22.2). -/
  reductions : Rounded (TheoremC 𝒢.Gate (madeC kit).prog constC ∧ Sides 𝒢.Gate (madeSides kit).prog constC constC' ∧
    SearchToDecision 𝒢.Gate (madeGap kit).1.prog (madeGap kit).2 constC (10 ^ 6) ∧
    ShortOrOrthogonal 𝒢.Gate (madeShort kit).prog largeC)
  /-- The remark after Problem 23.2. -/
  shortFromCircuit : ShortFromCircuit 𝒢.Gate (madeFrom kit).prog
  /-- Lemma 19.4; P03 Lemma 2.4. -/
  algDecoder : AlgDecoder 𝒢 (decoderMakers kit).1.plain (decoderMakers kit).2.1.plain (decoderMakers kit).2.2.1
    (decoderMakers kit).2.2.2
  /-- Lemma 19.4, mixed advice; P03 Lemma 2.4. -/
  mixedDecoder : MixedDecoder 𝒢 (mixedMakers kit).1.plain (mixedMakers kit).2.1.plain (mixedMakers kit).2.2.1
    (mixedMakers kit).2.2.2
  /-- Fact 19.2. The case that the steps of the calls are given is `P03.ListedComposition`, closed in
  `QL/Named/P03Front.lean`. -/
  unitaryFact (P : PolyOracleProgram) (dom : BinaryTree → Prop) :
    ∃ x₀, Composition 𝒢 P (composers kit P).1.det (composers kit P).2.1.plain
      (composers kit P).2.2.1 (composers kit P).2.2.2 ∧
    FixedComposition 𝒢 P dom (fixedComposers kit P x₀).1.det (fixedComposers kit P x₀).2.1.plain
      (fixedComposers kit P x₀).2.2.1 (fixedComposers kit P x₀).2.2.2

private theorem forGates {𝒢 : GateSet} {kit : Kit} (fits : kit.Fits 𝒢) : ForGates 𝒢 kit where
  reductions := by
    refine rounded_bits ?_
    named Rounding.fast_bits, @exists_theoremC, @exists_sides, @exists_searchToDecision, @exists_shortOrOrthogonal
      using fun fast C sides gap short => ⟨C _ _ fast kit 𝒢 fits, sides _ _ fast kit 𝒢 fits,
        gap _ _ fast kit 𝒢 fits, short _ _ fast kit 𝒢 fits⟩
  shortFromCircuit := by named
  algDecoder := by named
  mixedDecoder := by named
  unitaryFact P dom := (exists_shortestIn dom).imp fun _ _ => ⟨by named, by named⟩

/-- Theorems C and 18.1, Corollary 18.2, Proposition 22.2, the remark after Problem 23.2, Lemma 19.4 and Fact 19.2, over
every set of gates as in Section 19.1; for the gates of the machine with their inverses the programs are closed terms.
Nothing is assumed. -/
theorem overStandard : GateSet.OverStandard ForGates := .of_kits fun _ _ => forGates

end QL.P02

#named
