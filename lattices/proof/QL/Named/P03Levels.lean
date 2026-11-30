/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.P03Front
import QL.Named.Library.Short
import QL.P03.Sivp.FromSvp
import QL.P03.Sivp.Ends
import QL.P03.Sivp.Transfer
import QL.P03.Sivp.Count
import QL.P03.Sivp.FromSis
import QL.P03.Invert.End
import QL.P03.Ranks.Circuits
import QL.P03.Ranks.Theorem
import QL.P03.Limits.Equivalence
import QL.P03.OneConstant
import QL.P03.Side.Implemented
import QL.P03.Side.PartTwo

/-! # Paper 3, Sections 14 to 20: the end theorems, of named programs

Nothing is assumed. -/

namespace QL.P03

open QL.Common

/-- The programs and the exponent, from their data. -/
def both (x : MadeA × MadeM × ℕ) : Both := .made x.1 x.2.1 x.2.2

/-! ## Proposition 16.1 and Corollary 18.9 -/

/-- The exponents in the bounds for the size of the instances; they do not depend on the gate set. -/
def svpSize : ℕ from exists_svpSizes
@[inherit_doc svpSize] def haarSize : ℕ from SvpDom.exists_sizes

/-- Proposition 16.1: the data of the three programs and the exponent for the templates. -/
def svpTransfer (kit : Kit) : MadeA × MadeM × ℕ from exists_transferFromSVP (turns kit) svpSize
/-- P03 Proposition 16.1. -/
theorem transferFromSVP_named : GateSet.OverStandard fun 𝒢 kit =>
    TransferFromSVP 𝒢.Gate (max cSvp svpSize) (both (svpTransfer kit)) := by named

/-- Corollary 18.9: the same. -/
def svpSivp (kit : Kit) : MadeA × MadeM × ℕ from exists_sivpFromSVP (turns kit) svpSize haarSize
/-- P03 Corollary 18.9. -/
theorem sivpFromSVP_named : GateSet.OverStandard fun 𝒢 kit =>
    SIVPFromSVP 𝒢.Gate (max cSivpSvp (haarSize * svpSize)) (both (svpSivp kit)) := by named

/-! ## Theorems 16.3 and B, Proposition 16.5 and Remark 18.7 -/

/-- The data of the programs. -/
def transferMade (kit : Kit) : MadeA × MadeM × ℕ from exists_transferFromLWE (turns kit)
@[inherit_doc transferMade] def minimaMade (kit : Kit) : MadeA × MadeM × ℕ from exists_minimaFromLWE (turns kit)
@[inherit_doc transferMade] def thmBMade (kit : Kit) (i : ℕ) : MadeA × MadeM × ℕ from
  exists_sivpFromLWE_level (turns kit) i
@[inherit_doc transferMade] def moduliMade (kit : Kit) (i : ℕ) : MadeA × MadeM × ℕ × MadeA × MadeM × ℕ from
  exists_allModuli_level (turns kit) i

/-- No assumption. P03 Theorem 16.3; the second form has one constant. -/
theorem transfer_named : GateSet.OverStandard fun 𝒢 kit =>
    TransferFromLWE 𝒢.Gate nLv cLv (2 * eLv) (both (transferMade kit)) ∧
      TransferFromLWE 𝒢.Gate cLv cLv cLv (both (transferMade kit)) := by
  refine .of_kits fun 𝒢 kit h => ?_
  named using fun H => ⟨H, H.oneConstant (by decide) (by decide) (by decide)⟩

/-- No assumption. P03 Proposition 16.5, in the same two forms. -/
theorem minima_named : GateSet.OverStandard fun 𝒢 kit =>
    MinimaFromLWE 𝒢.Gate nLv cMin (2 * eMin) (both (minimaMade kit)) ∧
      MinimaFromLWE 𝒢.Gate cMin cMin cMin (both (minimaMade kit)) := by
  refine .of_kits fun 𝒢 kit h => ?_
  named using fun H => ⟨H, H.oneConstant (by decide) (by decide) (by decide)⟩

/-- Every `ξ < 2` has its level (Lemma 18.5), so the theorems below cover all `ξ ∈ [1, 2)`. -/
theorem every_level (ξ : ℝ) (h : ξ < 2) : ∃ i, IsLevel ξ i := exists_isLevel h

/-- No assumption. P03 Theorem B, for the numbers `ξ` of the level `i`; the second form has `C` before the square root,
as printed. -/
theorem thmB_named : GateSet.OverStandard fun 𝒢 kit => ∀ i : ℕ,
    ∀ ξ, 1 ≤ ξ → IsLevel ξ i → SIVPFromLWE 𝒢.Gate ξ cB (2 * eB i) (both (thmBMade kit i)) ∧
      SIVPFromLWE 𝒢.Gate ξ cB (2 * eB i) (both (thmBMade kit i)) cB := by
  refine .of_kits fun 𝒢 kit h i => ?_
  named using fun H ξ hξ level => ⟨H ξ hξ level, (H ξ hξ level).oneConstant hξ⟩

/-- No assumption. P03 Remark 18.7, in the same two forms. -/
theorem moduli_named : GateSet.OverStandard fun 𝒢 kit => ∀ i : ℕ,
    ∀ ξ, 1 ≤ ξ → IsLevel ξ i →
    let (s, s', d, A') := moduliMade kit i
    AllModuli 𝒢.Gate ξ nLv cLv cB (2 * eB i) (both (s, s', d)) (both A') ∧
      AllModuli 𝒢.Gate ξ nLv cLv cB (2 * eB i) (both (s, s', d)) (both A') cB := by
  refine .of_kits fun 𝒢 kit h i => ?_
  named using fun H ξ hξ level => ⟨H ξ hξ level, (H ξ hξ level).oneConstant hξ⟩

/-! ## Proposition 16.4 and Theorem 18.6 -/

/-- Proposition 16.4: the data of the program. -/
def minimaFinder : Made from exists_minimaByTransfer
/-- P03 Proposition 16.4; its hypothesis can be satisfied. -/
theorem minimaByTransfer_named : MinimaByTransfer minimaFinder.oalg 32 ∧ TransferExists := by
  named using fun h => ⟨h, transferExists⟩

/-- Theorem 18.6: the data of the program with `k` steps of the induction. -/
def sivpSolver (k : ℕ) : MadeAfter from exists_sivpByTransfer_level k
/-- P03 Theorem 18.6; the second form has one constant. -/
theorem sivpByTransfer_named (k : ℕ) : let C := max cSivp (cRuns k)
    (∀ ξ, 1 ≤ ξ → IsLevel ξ k → SivpByTransfer (sivpSolver k).oalg cSivp (cRuns k) ξ ∧
      SivpByTransfer (sivpSolver k).oalg C C ξ C) ∧ TransferExists := by
  named using fun H => ⟨fun ξ hξ level => ⟨H ξ hξ level, (H ξ hξ level).oneConstant hξ le_rfl⟩, transferExists⟩

/-! ## Lemma 18.8

`i` is the number of steps of the induction. -/

/-- The data of the programs of the first claim; the data of the programs that compute the circuit and the template,
and the constant. -/
def countMade (kit : Kit) (i : ℕ) : MadeA × MadeM × ℕ × Tape.Source × Machine.Source × ℕ from
  exists_callsAndGatesAt (turns kit) i
/-- P03 Lemma 18.8; the second form has one constant. -/
theorem count_spec : GateSet.OverStandard fun 𝒢 kit => ∀ i : ℕ,
    ∀ ξ, 1 ≤ ξ → IsLevel ξ i →
    let (r, r', d, s, s', C) := countMade kit i
    CallsAndGates 𝒢.Gate ξ cB (2 * eB i) (both (r, r', d)) C s.det s'.plain ∧
      CallsAndGates 𝒢.Gate ξ cB C (both (r, r', d)) C s.det s'.plain := by named

/-! ## Corollary 18.10 -/

/-- The program that computes the distinguisher, and the exponent of its time. -/
def sisTester (kit : Kit) : Machine.Source × ℕ from exists_distinguisherFromSIS (gear kit)
/-- P03 Corollary 18.10 (a). -/
theorem sisTester_spec : GateSet.OverStandard fun 𝒢 kit =>
    DistinguisherFromSIS 𝒢.Gate cSis (sisTester kit).2 (sisTester kit).1.plain := by named

/-- The programs for the level `i`. -/
def sisMade (kit : Kit) (i : ℕ) : MadeA × MadeM × ℕ from exists_sivpFromSIS (turns kit) i
/-- P03 Corollary 18.10 (b). -/
theorem sisMade_spec : GateSet.OverStandard fun 𝒢 kit => ∀ i : ℕ,
    ∀ ξ, 1 ≤ ξ → IsLevel ξ i → SIVPFromSIS 𝒢.Gate ξ cSis cB (5 * cB) (8 * eB i) (both (sisMade kit i)) := by named

/-! ## Theorem C, Lemmas 19.2 (b) and 19.3, Corollary 19.4 -/

/-- Theorem C: the data of the program. -/
def inverter : Made from exists_inverts
private theorem inverts_spec : Inverts (2 ^ 8) inverter.oalg := by named

/-- Lemma 19.3 and Corollary 19.4: the data of the program. -/
def lweSolver : Made from exists_threeRuns
private theorem threeRuns_spec : ThreeRuns (2 ^ 8) lweSolver.oalg := by named

/-- Lemma 19.2 (b): the data of the program. -/
def rankLowerer : MadeAfter from exists_smallerRank
private theorem smallerRank_spec : SmallerRank rankLowerer.oalg := by named

/-- The remark after Definition 20.2: the data of the program. -/
def rankCoverer : MadeAfter from exists_allRanks
private theorem allRanks_spec : AllRanks rankCoverer.oalg := by named

private theorem atRank_one {Φ} (h : InRange (2 ^ 8) Φ) : AtRank (2 ^ 9) (2 ^ 9) (2 ^ 9) (2 ^ 9) Φ :=
  h.atRank.oneConstant (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## The solvers for LWE of Sections 19 and 20 as circuits -/

/-- Lemma 19.3 and Corollary 19.4: the data. -/
def threeMade (kit : Kit) : Machine.Source × Machine.Source × ℕ from exists_threeCopies (gear kit)
private theorem threeCopies_spec : GateSet.OverStandard fun 𝒢 kit =>
    ThreeCopies 𝒢.Gate (2 ^ 8) (makers (threeMade kit)) := by named

private theorem threeCopiesAtRank_spec : GateSet.OverStandard fun 𝒢 kit =>
    ThreeCopiesAtRank 𝒢.Gate (2 ^ 9) (2 ^ 9) (2 ^ 9) (2 ^ 9) (makers (threeMade kit)) := by
  refine .of_kits fun 𝒢 kit h => ?_
  named using atRank_one

/-! ## Lemma 20.3, Proposition 20.4 and Theorem 20.1 -/

/-- Lemma 20.3: the data for the level `l`, and those of the program that writes the implementation. -/
def roundMade (kit : Kit) (l : ℕ) : MadeA × MadeM × ℕ × Tape.Source × ℕ from exists_roundAndCircuit (turns kit) l
private theorem round_spec : GateSet.OverStandard fun 𝒢 kit => ∀ l : ℕ, ∀ ξ, IsLevel ξ l →
    let (s, s', e, t, d) := roundMade kit l; RoundAndCircuit 𝒢.Gate l ξ (both (s, s', e)) t.det d := by named

/-- Proposition 20.4: the same for `K ≤ κ` and `ε ≥ 1/κ`. -/
def moveMade (kit : Kit) (κ : ℕ) : MadeA × MadeM × ℕ × Tape.Source × ℕ from @exists_moveAndCircuit (turns kit) κ
private theorem move_spec : GateSet.OverStandard fun 𝒢 kit => ∀ κ : ℕ, 2 ≤ κ → ∀ K ε : ℝ, 0 < K → K ≤ κ → 1 / κ ≤ ε →
    let (s, s', e, t, d) := moveMade kit κ; MoveAndCircuit 𝒢.Gate K ε (cMove κ) (both (s, s', e)) t.det d := by named

/-- Theorem 20.1: the data of the three algorithms, and those of the programs that write the solvers as circuits. -/
def ranksMade (kit : Kit) (κ : ℕ) : MadeA × MadeM × ℕ × MadeA × MadeM × ℕ × MadeA × MadeM × ℕ ×
    Machine.Source × Machine.Source × ℕ × Machine.Source × Machine.Source × ℕ from
  @exists_ranksAndCircuits κ (turns kit)
private theorem ranks_spec : GateSet.OverStandard fun 𝒢 kit => ∀ κ : ℕ, 2 ≤ κ →
    ∀ K ε : ℝ, 1 ≤ K → K ≤ κ → 1 / κ ≤ ε → ∀ C, cRanks κ ≤ C →
    let (s₁, s₁', e₁, s₂, s₂', e₂, s₃, s₃', e₃, t₂, t₂', d₂, t₃) := ranksMade kit κ
    RanksAndCircuits 𝒢.Gate 256 K ε C (both (s₁, s₁', e₁)) (both (s₂, s₂', e₂)) (both (s₃, s₃', e₃))
      (makers (t₂, t₂', d₂)) (makers t₃) := by named

/-! ## Two claims of Section 14.1 -/

/-- The form of Proposition 16.5 for search SVP: the data. -/
def svpFromLweMade (kit : Kit) : MadeA × MadeM × ℕ from exists_svpFromLWE (turns kit)
/-- P03 Section 14. -/
theorem svpFromLWE_named : GateSet.OverStandard fun 𝒢 kit =>
    SVPFromLWE 𝒢.Gate nLv cMin (2 * eMin) (both (svpFromLweMade kit)) ∧
      SVPFromLWE 𝒢.Gate cMin cMin cMin (both (svpFromLweMade kit)) := by
  refine .of_kits fun 𝒢 kit h => ?_
  named using fun H => ⟨H, H.oneConstant (by decide) (by decide) (by decide)⟩

/-- The equivalence of LWE and SIVP: the data for `K + 1 ≤ κ` and `ε ≥ 1/κ`. -/
def equivalenceMade (kit : Kit) (κ : ℕ) : MadeA × MadeM × ℕ × MadeA × MadeM × ℕ from @exists_equivalence (turns kit) κ
private theorem equivalence_spec : GateSet.OverStandard fun 𝒢 kit => ∀ κ : ℕ, 2 ≤ κ →
    ∀ K ε : ℝ, 1 ≤ K → K + 1 ≤ κ → 1 / κ ≤ ε →
    let (s₁, s₁', e₁, d₂) := equivalenceMade kit κ
    RanksEquivalent 𝒢.Gate 256 K ε (cRed κ) (both (s₁, s₁', e₁)) (both d₂) := by named

/-! ## Sections 19 and 20, for the same methods -/

/-- All `K` and `ε > 0` have their number `κ`, so the theorem below covers them. -/
theorem every_bound (K : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ κ : ℕ, 2 ≤ κ ∧ K ≤ κ ∧ 1 / κ ≤ ε := exists_level K hε

/-- No assumption. P03 Theorem C, also in the form; Lemma 19.2 (b); Lemma 19.3; Corollary 19.4, also with one constant;
these solvers as circuits; Lemma 20.3 and Proposition 20.4 with their implementations; Theorem 20.1. The constants `C`
of 20.4 and 20.1 can be chosen above the exponents of the time. -/
theorem converse_named : ForMethods cB cRound <|
    (Inverts (2 ^ 8) inverter.oalg ∧ InvertsAtRank (2 ^ 8) 18 (2 ^ 9) (2 ^ 8) inverter.oalg ∧
      SmallerRank rankLowerer.oalg ∧ AllRanks rankCoverer.oalg ∧
      ThreeRuns (2 ^ 8) lweSolver.oalg ∧ ThreeRunsAtRank (2 ^ 8) 18 (2 ^ 9) (2 ^ 8) lweSolver.oalg ∧
      ThreeRunsAtRank (2 ^ 9) (2 ^ 9) (2 ^ 9) (2 ^ 9) lweSolver.oalg) ∧
    (GateSet.OverStandard fun 𝒢 kit => ThreeCopies 𝒢.Gate (2 ^ 8) (makers (threeMade kit))) ∧
    (GateSet.OverStandard fun 𝒢 kit =>
      ThreeCopiesAtRank 𝒢.Gate (2 ^ 9) (2 ^ 9) (2 ^ 9) (2 ^ 9) (makers (threeMade kit))) ∧
    (GateSet.OverStandard fun 𝒢 kit => ∀ l ξ, IsLevel ξ l →
      let (s, s', e, t, d) := roundMade kit l; RoundAndCircuit 𝒢.Gate l ξ (both (s, s', e)) t.det d) ∧
    (GateSet.OverStandard fun 𝒢 kit => ∀ κ : ℕ, 2 ≤ κ → ∀ K ε : ℝ, 0 < K → K ≤ κ → 1 / κ ≤ ε →
      let (s, s', e, t, d) := moveMade kit κ; MoveAndCircuit 𝒢.Gate K ε (cMove κ) (both (s, s', e)) t.det d) ∧
    (GateSet.OverStandard fun 𝒢 kit => ∀ κ : ℕ, 2 ≤ κ → ∀ K ε : ℝ, 1 ≤ K → K ≤ κ → 1 / κ ≤ ε → ∀ C, cRanks κ ≤ C →
      let (s₁, s₁', e₁, s₂, s₂', e₂, s₃, s₃', e₃, t₂, t₂', d₂, t₃) := ranksMade kit κ
      RanksAndCircuits 𝒢.Gate 256 K ε C (both (s₁, s₁', e₁)) (both (s₂, s₂', e₂)) (both (s₃, s₃', e₃))
        (makers (t₂, t₂', d₂)) (makers t₃)) ∧
    GateSet.OverStandard fun 𝒢 kit => ∀ κ : ℕ, 2 ≤ κ → ∀ K ε : ℝ, 1 ≤ K → K + 1 ≤ κ → 1 / κ ≤ ε →
      let (s₁, s₁', e₁, d₂) := equivalenceMade kit κ
      RanksEquivalent 𝒢.Gate 256 K ε (cRed κ) (both (s₁, s₁', e₁)) (both d₂) :=
  .of_common ⟨⟨inverts_spec, inverts_spec.atRank, smallerRank_spec, allRanks_spec, threeRuns_spec,
    InRange.atRank threeRuns_spec, atRank_one threeRuns_spec⟩, threeCopies_spec,
    threeCopiesAtRank_spec, round_spec, move_spec, ranks_spec, equivalence_spec⟩

end QL.P03

#named
