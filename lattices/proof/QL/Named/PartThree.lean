/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartTwo
import QL.Named.PartThreeLemmas
import QL.Extract.Same
import QL.P01.Lemmas.Trusted.Spaced
import QL.P01.Lemmas.Trusted.Stages
import QL.P01.Zero.Trusted.Approx
import QL.P01.Counts.Theorems.ExactTheoremA
import QL.P01.Claims.Programs.Basic
import QL.P01.Counts.Sizes.Sizes
import QL.P01.Lemmas.Trusted.Faster
import QL.P01.Lemmas.Trusted.Machine.Messages
import QL.P01.Lemmas.Trusted.Machine.Computed
import QL.P01.Counts.Machine.Elementary
import QL.P01.Counts.Theorems.Bits

/-! # Paper 1, Part 3: the end theorems, of named programs -/

namespace QL

/-- The program of Proposition 24.1, and its constant. -/
def Part3.certifier : Machine.Source × ℕ from Part3.exists_verification
/-- PROPOSITION 24.1. -/
theorem Part3.verification_named : Part3.Verification Part3.certifier.1.plain Part3.certifier.2 := by named

/-! ## Proposition D.4: programs with a rank-two oracle -/

namespace Part3

open Machine

extract exists_approxRuns exists_stepRuns exists_findTwoRuns

same exists_approxRuns exists_stepRuns exists_findTwoRuns

/-- The tree programs and their exponents. -/
abbrev approxData (cs : ℕ) := exists_approxRuns.xdata cs answerConst
@[inherit_doc approxData] abbrev stepData (cs : ℕ) := exists_stepRuns.xdata cs answerConst
@[inherit_doc approxData] abbrev findTwoData (cs : ℕ) := exists_findTwoRuns.xdata cs answerConst

/-- The program Approx over a rank-two oracle, and its constants. -/
def approximatorTwo : Tape.Source × ℕ × ℕ from exists_stepsOutside (approxData 0).1
@[inherit_doc approximatorTwo] def approximatorTwoConst (cs : ℕ) : ℕ :=
  (approximatorTwo.2.2 + 6) * ModuleLattices.constFor approximatorTwo.2.1 (cs + answerConst) 0 (approxData cs).2

private theorem approxRuns_longer (cs ca : ℕ) (le : answerConst ≤ ca) :
    ApproxRuns (approxData 0).1 cs ca (exists_approxRuns.xdata cs ca).2 := by
  named exists_approxRuns cs ca (answerConst_spec.mono le),
    (exists_approxRuns.xdata.same11 0 cs (.top ..) answerConst ca (.top ..)).fst.out using fun h e => e ▸ h

private theorem approximatorTwo_spec : ∀ cs ca A, ShortAnswers ca → ApproxRuns (approxData 0).1 cs ca A →
    (∀ ca' ≥ ca, ∃ A', ApproxRuns (approxData 0).1 cs ca' A') →
    let C := (approximatorTwo.2.2 + 6) * ModuleLattices.constFor approximatorTwo.2.1 (cs + ca) 0 A
    ShortValues cs C ∧ StepsOutside approximatorTwo.1.oracle cs Const.CR C := by named

/-- PROPOSITION D.4. -/
theorem bitsAndSteps_named : BitsAndSteps approximatorTwo.1.oracle Const.CR approximatorTwoConst :=
  ⟨fun cs => approximatorTwo_spec cs _ _ answerConst_spec (approxRuns_longer cs _ le_rfl)
    fun ca le => ⟨_, approxRuns_longer cs ca le⟩, bothExist⟩

end Part3

/-! ## Lemma D.1 -/

namespace Maps

/-- The program of Lemma D.1, and its constant. -/
def program : Tape.Source × ℕ from exists_computedBy
/-- LEMMA D.1. -/
theorem computedBy_named : ComputedBy program.1.det program.2 := by named

end Maps

/-! ## The remarks after Definition D.2 -/

namespace Part3

/-- The programs for the numbers of Convention 17.6, a functional of an iteration of Lemma 22.18 and Lemma 22.1, and
their constant. -/
def approximators : (Fin 8 → Machine.Source) × ℕ from exists_approximations
/-- AFTER DEFINITION D.2. -/
theorem approximations_named : Approximations (fun i => (approximators.1 i).plain) approximators.2 := by named

end Part3

/-! ## Lemma D.3 -/

namespace Part3

/-- The constant of Lemma D.3; `#eval` gives its value. -/
def recordConst : ℕ from exists_shortRecords
/-- LEMMA D.3, with one exponent for all situations; the proof needs only the tests that have been passed. -/
theorem roundBits_named : RoundBits recordConst := fun k X α₁ _ B a ρ _ F _ _ _ _ => by
  named @exists_shortRecords Unit (fun _ => k) (fun _ => X) (fun _ => α₁) (fun _ => ρ) (fun _ => B) (fun _ => F)
    using fun h => h () a

end Part3

/-! ## Auxiliary: the steps of the proofs, for codes that do not depend on c_s (Definition 9.7, last item)

The theorems of this section are no end theorems: they speak of the tree machine of the library, on which the proofs
count steps. The programs of `theoremA_named`, `theoremR_named`, `rankTwo_named` and `theoremAOver_named` below execute
these codes on the trusted machine; Proposition D.4, Lemma 23.6 (as `towerSteps_le`) and Theorem 17.16 are steps in
their proofs. The codes and the constants of these steps are named, so that they can be evaluated; only the constants
depend on c_s. -/

section

open Named Approx

extract theoremR theoremA theoremAOver RankTwo.planes

same theoremR theoremA theoremAOver RankTwo.planes

/-- The program for Approx with the rank-two algorithms, and the exponents of Theorem 14.1. -/
def approxProg : BinaryTree from (theoremR 0).2.2
@[inherit_doc approxProg] def approxQuasi (cs : ℕ) : ℕ from (theoremR cs).1
@[inherit_doc approxProg] def approxExpo (cs : ℕ) : Expo (ℕ × ℕ) from (theoremR cs).2.1

/-- Theorem 14.1 holds for one program, whatever c_s is. -/
private theorem theoremR_fixed (cs : ℕ) : TheoremR cs Const.CR (approxQuasi cs) (approxExpo cs) approxProg := by
  named theoremR cs, (theoremR.xdata.same1 0 cs (.top ..)).snd.snd.out using fun h e => e ▸ h

/-- The program for Find, and the exponents of Theorem A. -/
def findProg : BinaryTree from (theoremA 0).2.2
@[inherit_doc findProg] def findQuasi (cs : ℕ) : ℕ from (theoremA cs).1
@[inherit_doc findProg] def findExpo (cs : ℕ) : Expo (ℕ × ℕ) from (theoremA cs).2.1

/-- Theorem A (c) holds for one program Find, whatever c_s is. -/
private theorem theoremA_fixed (cs : ℕ) : FindCosts findProg cs Const.CA (findQuasi cs) (findExpo cs) := by
  named theoremA cs, (theoremA.xdata.same1 0 cs (.top ..)).snd.snd.out using fun h e => e ▸ h

/-- The program for Find over `𝓞_N`, and the constant of Remark 24.10. -/
def findOverProg : BinaryTree from (theoremAOver 0).2
@[inherit_doc findOverProg] def findOverConst (cs : ℕ) : ℕ from (theoremAOver cs).1

/-- Remark 24.10 holds for one program Find, whatever c_s is. -/
private theorem theoremAOver_fixed (cs : ℕ) : FindOverCosts findOverProg cs (findOverConst cs) := by
  named theoremAOver cs, (theoremAOver.xdata.same1 0 cs (.top ..)).snd.out using fun h e => e ▸ h

namespace RankTwo

/-- The program for all RankTwo_N on the encodings of Definition C.2, and the exponents of Proposition 23.5. -/
def planesProg : BinaryTree from (planes 0).1
@[inherit_doc planesProg] def planesQuasi (cs : ℕ) : ℕ from (planes cs).2.1
@[inherit_doc planesProg] def planesDegree (cs : ℕ) : ℕ from (planes cs).2.2.1
@[inherit_doc planesProg] def planesRoom (cs : ℕ) : ℕ from (planes cs).2.2.2.1
@[inherit_doc planesProg] def planesExpo (cs : ℕ) : Expo ℕ from (planes cs).2.2.2.2

/-- Proposition 23.5 holds for one program, whatever c_s is. -/
private theorem planes_fixed (cs k : ℕ) :
    Planes cs (planesQuasi cs) (planesDegree cs) (planesRoom cs) (planesExpo cs) planesProg k := by
  named planes.xby.2.2 cs k, (planes.xdata.same.app (.top 0 cs)).fst.out using fun h e => e ▸ h

end RankTwo

end

/-! ## Theorems A and 14.1, Proposition 23.5, Remarks 24.7, 24.10, Corollary 24.8, Lemma D.5 (24.9: `PartTwo`)

ONE program for each, which executes the code above step by step; only the constants depend on `c_s`. -/

namespace ModuleLattices

open Machine

extract exists_sure_find exists_verifier exists_verifier_of_duality

/-- The program Verify and its constant, read off the proof of Theorem A (b) alone. -/
def verifyData : Source × ℕ from exists_verify

/-- The classical program Verify of Part 2. -/
def verifier : Crypto.Prog Empty Empty := solvers.filtration.V

/-- It is the program of Theorem A and Corollary 9.9. -/
theorem verifier_eq : verifier = verifyData.1.plain := by
  dsimp only [verifier, solvers, solversOver, Programs.solvers]
  rfl

/-- The constant of Verify in Theorem A. -/
def verifyConst : ℕ := max verifyData.2 (max exists_sure_find.xdata exists_verifier.xdata)

/-- The program Find, and the number from which its constants are formed. -/
def finder : Tape.Source × ℕ from exists_finder findProg

/-- The constant of Theorem A (c). -/
def finderConst (cs : ℕ) : ℕ :=
  constFor finder.2 cs (findQuasi (2 * cs)) ((findExpo (2 * cs)).sum.1 + (findExpo (2 * cs)).sum.2 + 1) + Const.CA

private theorem verifier_spec : Verifier verifier verifyConst ∧ ∀ Λ : ModuleLattice,
    Λ.find.Sure ⊤ fun o => Λ.HasFiltration o.1 ∧ Λ.IsCertificate verifier verifyConst o.1 o.2 := by
  rw [verifier_eq]
  named exists_sure_find, exists_verifier, exists_verify using fun h₁ h₂ h₃ =>
    ⟨h₂ _ _ (le_max_of_le_right (le_max_right ..)) (h₃ _ (le_max_left ..)),
      h₁ _ _ (le_max_of_le_right (le_max_left ..)) (h₃ _ (le_max_left ..))⟩

private theorem finder_spec : ∀ cs a e, FindCosts findProg (2 * cs) Const.CA a e → ∀ V C₀,
    (∀ Λ : ModuleLattice, Λ.find.Sure ⊤ fun o => Λ.HasFiltration o.1 ∧ Λ.IsCertificate V C₀ o.1 o.2) →
      Finder finder.1.oracle V C₀ cs (constFor finder.2 cs a (e.sum.1 + e.sum.2 + 1) + Const.CA) ∧
        FinderPaced finder.1.oracle cs (constFor finder.2 cs a (e.sum.1 + e.sum.2 + 1) + Const.CA) := by named

/-- THEOREM A, with COROLLARY 24.8 by its first proof (`exists_certificate`). -/
theorem theoremA_named : TheoremA verifier verifyConst finder.1.oracle finderConst :=
  ⟨verifier_spec.1, fun cs => (finder_spec cs _ _ (theoremA_fixed (2 * cs)) _ _ verifier_spec.2).1, gaussianExists⟩

/-- LEMMA D.5. -/
theorem spaced_named : StepsBetweenCalls verifier verifyConst finder.1.oracle :=
  stepsBetweenCalls theoremA_named fun cs => (finder_spec cs _ _ (theoremA_fixed (2 * cs)) _ _ verifier_spec.2).2

/-- Proof of Corollary 9.9: the algorithm Find of Theorem A is the one that the quantum programs of Part 2 run; the
approximations of real numbers, which the print leaves free, are the same. -/
theorem sameFind_named : ∃ (S : Settings) (_ : denseTask.Method) (_ : halfGapTask.Method) (δ : Decoder)
    (_ : MLWE.radiusTask.Method),
    End.Hold δ solvers ∧ @TheoremA S.facts S.apps verifier verifyConst finder.1.oracle finderConst :=
  have ⟨_, _, δ, hold⟩ := hold_named
  ⟨_, _, _, δ, _, hold, theoremA_named⟩

/-- The constant of Verify in the second proof of Corollary 24.8. -/
def dualityConst : ℕ := max verifyData.2 exists_verifier_of_duality.xdata

/-- COROLLARY 24.8 by its second proof (Section 25.6), which does not use Theorem 14.1. -/
theorem secondProof_named : Verifier verifyData.1.plain dualityConst := by
  named exists_verifier_of_duality, exists_verify using fun h₁ h₂ =>
    h₁ _ _ (le_max_right ..) (h₂ _ (le_max_left ..))

/-- The program Approx, and the numbers from which its constants are formed. -/
def approximator : Tape.Source × ℕ × ℕ from Part3.exists_runsApprox approxProg

/-- The constant of Theorem 14.1 (d), (e). -/
def approxConst (cs : ℕ) : ℕ := constFor approximator.2.1 cs (approxQuasi (2 * cs))
  ((approxExpo (2 * cs)).sum.1 + (approxExpo (2 * cs)).sum.2 + approximator.2.2) + Const.CR

private theorem approximator_spec : ∀ cs a e, TheoremR (2 * cs) Const.CR a e approxProg →
    Part3.Approximator approximator.1.oracle cs Const.CR
      (constFor approximator.2.1 cs a (e.sum.1 + e.sum.2 + approximator.2.2) + Const.CR) := by named

/-- THEOREM 14.1. -/
theorem _root_.QL.Part3.theoremR_named : Part3.TheoremR approximator.1.oracle Const.CR approxConst :=
  ⟨Part3.isCosineBasis, fun cs => ⟨Nat.le_add_left .., approximator_spec cs _ _ (theoremR_fixed (2 * cs))⟩,
    gaussianExists⟩

/-- REMARK 24.7, last sentence: the constants in `m_♯`, in Proposition 24.1 and for Verify are numbers; only the other
ones are functions of `c_s`. -/
theorem constants_named : Part3.TheoremR approximator.1.oracle Const.CR approxConst ∧
    Part3.Verification Part3.certifier.1.plain Part3.certifier.2 ∧
      TheoremA verifier verifyConst finder.1.oracle finderConst :=
  ⟨Part3.theoremR_named, Part3.verification_named, theoremA_named⟩

open _root_.QL.RankTwo

/-- The program RankTwo, and the numbers from which its constants are formed. -/
def planar : Tape.Source × ℕ × ℕ from Part3.exists_runsRankTwo planesProg

/-- The constant of Proposition 23.5. -/
def planarConst (cs : ℕ) : ℕ := 4 * constFor planar.2.1 cs (planesQuasi (2 * cs))
  (planesDegree (2 * cs) + planesRoom (2 * cs) + (planesExpo (2 * cs)).sum + planar.2.2) + planesDegree (2 * cs)

private theorem planar_spec : ∀ cs a b s e, (∀ k, Planes (2 * cs) a b s e planesProg k) →
    let C := 4 * constFor planar.2.1 cs a (b + s + e.sum + planar.2.2) + b
    Part3.Answerer planar.1.oracle cs C ∧ Part3.AnswersAtOnce planar.1.oracle cs C := by named

/-- PROPOSITION 23.5. -/
theorem _root_.QL.Part3.rankTwo_named : Part3.RankTwo planar.1.oracle planarConst :=
  ⟨Part3.isCosineBasis, Const.six_le_Ca, fun cs => (planar_spec cs _ _ _ _ (planes_fixed (2 * cs))).1,
    fun cs => (planar_spec cs _ _ _ _ (planes_fixed (2 * cs))).2,
    fun cs k j hj => ((planes_fixed (2 * cs) k).defect.2 j hj).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.le_add_left ..)), gaussianExists⟩

end ModuleLattices

namespace Part3

/-- The programs of Verify and of Find over `𝓞_N`, and their constants. -/
def verifierOver : Machine.Source × ℕ from exists_verifiesOver
@[inherit_doc verifierOver] def finderOver : Tape.Source × ℕ × ℕ from exists_findsOver findOverProg
@[inherit_doc verifierOver] def finderOverConst (cs : ℕ) : ℕ :=
  ModuleLattices.constFor finderOver.2.1 cs (findOverConst (2 * cs))
      (finderOver.2.2 * (10 * findOverConst (2 * cs) + 1)) +
    findOverConst (2 * cs)

private theorem finderOver_spec : ∀ cs A, FindOverCosts findOverProg (2 * cs) A →
    FindsOver finderOver.1 cs (ModuleLattices.constFor finderOver.2.1 cs A (finderOver.2.2 * (10 * A + 1)) + A) :=
        by named

/-- REMARK 24.10. -/
theorem theoremAOver_named : TheoremAOver verifierOver.1.plain verifierOver.2 finderOver.1.oracle finderOverConst :=
  .of (by named exists_verifiesOver) fun cs => finderOver_spec cs _ (theoremAOver_fixed (2 * cs))

/-! ## Lemma 23.6 and Remark 23.8 -/

/-- The program RankTwo_N over a rank-two oracle, and the constants of Step 1, in which `planar` is RankTwo_1. -/
def stepper : Tape.Source × ℕ × ℕ from exists_planeStep (stepData 0).1
@[inherit_doc stepper] def stepperConst (cs : ℕ) : ℕ :=
  3 * ModuleLattices.planarConst cs +
      (ModuleLattices.constFor stepper.2.1 (cs + answerConst) 0 (stepData cs).2 + stepper.2.2)

/-- The program Find over a rank-two oracle. -/
def finderTwo : Tape.Source from exists_fasterFind (findTwoData 0).1

/-- The programs that compute the room for the outputs of RankTwo, Approx and Find, and their exponents. -/
def planeRoom : Tape.Source × ℕ × ℕ from exists_rooms_planes
@[inherit_doc planeRoom] def approxRoom : Tape.Source × ℕ × ℕ from exists_rooms_approx
@[inherit_doc planeRoom] def findRoom : Tape.Source × ℕ × ℕ from exists_rooms_find

/-- The exponent for the lengths that the host computes. -/
def roomConst : ℕ := [answerConst, planeRoom.2.1, approxRoom.2.1, findRoom.2.1].sum

/-- The summands are compared as variables, so that the data are not evaluated. -/
private theorem le_roomConst :
    answerConst ≤ roomConst ∧ planeRoom.2.1 ≤ roomConst ∧ approxRoom.2.1 ≤ roomConst ∧ findRoom.2.1 ≤ roomConst :=
  have parts (a b c d : ℕ) : let s := [a, b, c, d].sum; a ≤ s ∧ b ≤ s ∧ c ≤ s ∧ d ≤ s := by
    simp only [List.sum_cons, List.sum_nil]
    omega
  parts ..

private theorem stepRuns_longer (cs ca : ℕ) (le : answerConst ≤ ca) :
    StepRuns (stepData 0).1 cs ca (exists_stepRuns.xdata cs ca).2 := by
  named exists_stepRuns cs ca (answerConst_spec.mono le),
    (exists_stepRuns.xdata.same11 0 cs (.top ..) answerConst ca (.top ..)).fst.out using fun h e => e ▸ h

private theorem findTwoRuns_longer (cs ca : ℕ) (le : answerConst ≤ ca) :
    FindTwoRuns (findTwoData 0).1 cs ca (exists_findTwoRuns.xdata cs ca).2 := by
  named exists_findTwoRuns cs ca (answerConst_spec.mono le),
    (exists_findTwoRuns.xdata.same11 0 cs (.top ..) answerConst ca (.top ..)).fst.out using fun h e => e ▸ h

private theorem stepper_spec : ∀ cs ca A, ShortAnswers ca → StepRuns (stepData 0).1 cs ca A →
    (∀ ca' ≥ ca, ∃ A', StepRuns (stepData 0).1 cs ca' A') →
      PlaneStep stepper.1.oracle cs (ModuleLattices.constFor stepper.2.1 (cs + ca) 0 A + stepper.2.2) := by named

private theorem finderTwo_spec : ∀ {H c ca e p} {R' : Crypto.Prog Empty Empty}, IsHost H c → ShortAnswers ca → ca ≤ e →
    (∀ (Λ : ModuleLattices.ModuleLattice) β, bitSize Λ.data ≤ β →
      Rooms R' e Λ.data (Λ.findTwo.Out ⊤) ((ModuleLattices.samplingRank 1 Λ.n Λ.k * β) ^ p)) →
    ∀ cs, (∀ ca' ≥ ca, ∃ A, FindTwoRuns (findTwoData 0).1 cs ca' A) →
      ∃ C₁, ∀ C ≥ C₁, FasterFind H e R' finderTwo.oracle cs C := by named

private theorem planeRoom_spec : ∀ k (q : RankTwo.Query (EN k)) β, bitSize q ≤ β →
    Rooms planeRoom.1.det planeRoom.2.1 q (q.Correct (RankTwo.a0 (2 ^ k))) (β ^ planeRoom.2.2) := by named

private theorem approxRoom_spec : ∀ k δ (U : LatData (EN k) (Fin δ)) (η : ℚ) β, 2 ≤ δ → 0 < η → η ≤ 1 →
    bitSize (U, η) ≤ β → Rooms approxRoom.1.det approxRoom.2.1 (U, η) ((Approx.approx U η).Out ⊤)
      ((mStarOver Const.CR k δ η * β) ^ approxRoom.2.2) := by named

private theorem findRoom_spec : ∀ (Λ : ModuleLattices.ModuleLattice) β,
    bitSize Λ.data ≤ β → Rooms findRoom.1.det findRoom.2.1
    Λ.data (Λ.findTwo.Out ⊤) ((ModuleLattices.samplingRank 1 Λ.n Λ.k * β) ^ findRoom.2.2) := by named

/-- Proof of LEMMA 23.6, Step 1. RankTwo_1 is the program of Proposition 23.5 at `N = 1`; its time is
`AnswersAtOnce`. -/
theorem planeSteps_named : PlaneSteps ModuleLattices.planar.1.oracle stepper.1.oracle stepperConst :=
  ⟨fun cs => planeSteps_add (rankTwo_named.planeBase cs) (stepper_spec cs _ _ answerConst_spec
    (stepRuns_longer cs _ le_rfl) fun ca le => ⟨_, stepRuns_longer cs ca le⟩), bothExist⟩

/-- LEMMA 23.6 and REMARK 23.8 for Theorem 14.1. -/
theorem towers_named :
    Towers ModuleLattices.planar.1.oracle stepper.1.oracle stepperConst approximatorTwo.1.oracle Const.CR
    approximatorTwoConst Common.desked roomConst planeRoom.1.det approxRoom.1.det := by
  have host := Common.desked_spec
  have answers := le_roomConst.1
  have planes k q β short := (planeRoom_spec k q β short).mono le_roomConst.2.1 (fun _ => id) le_rfl
  have outputs k δ U η β h₁ h₂ h₃ short :=
    (approxRoom_spec k δ U η β h₁ h₂ h₃ short).mono le_roomConst.2.2.1 (fun _ => id) le_rfl
  refine ⟨⟨_, host.1⟩, planeSteps_named, bitsAndSteps_named, fun cs => ?_⟩
  obtain ⟨first, next⟩ := planeSteps_named.1 cs
  exact ⟨towerTimes host answerConst_spec answers planes first next,
    towerAnswers host answerConst_spec answers planes first next,
    (bitsAndSteps_named.1 cs).2.faster host answerConst_spec answers outputs⟩

/-- REMARK 23.8 for Theorem A. -/
theorem fasterFind_named (cs : ℕ) :
    ∃ C₁, ∀ C ≥ C₁, FasterFind Common.desked roomConst findRoom.1.det finderTwo.oracle cs C :=
  finderTwo_spec Common.desked_spec answerConst_spec le_roomConst.1
    (fun Λ β short => (findRoom_spec Λ β short).mono le_roomConst.2.2.2 (fun _ => id) le_rfl) cs
    fun ca le => ⟨_, findTwoRuns_longer cs ca le⟩

end Part3

/-! ## Section 17: Proposition 17.14 and Theorem 17.16

Proposition 17.9 is stated by the theorems marked PAPER with its label; its programs are in
`QL.Named.PartThreeDescent`. -/

/-- The constant in the number of outer iterations of Approx, read off the proof; `#eval` gives its value. -/
def Approx.outerConst : ℕ from Approx.relaxation

/-- Theorem 17.16 and Proposition 17.14. -/
theorem Part3.relaxation_named [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] :
    Part3.Relaxation Const.CR (max Approx.outerConst (Const.CM + 3)) :=
  Part3.relaxation_of fun k δ U η h l o log => ((Approx.relaxation.xby k δ U η h).2.1 l o log).1

end QL

#named
