/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartFiveSamples
import QL.Named.PartFiveIsometries
import QL.P01.Claims.Isometries
import QL.P01.Claims.Lattices.Ideals
import QL.P01.Conjectures.Main

/-! # Paper 1, Part 5: the end theorems, of named programs -/

namespace QL.Iso

open Sharp Long NumberFields

/-! ## The statements -/

/-- Theorem 38.5 for the fields `𝒦`, the constant `C₂` of Lemma 29.11 and the constant `C` in the time. -/
abbrev SolvesIdeals (x : Programs × ℕ) (𝒦 : Fields) (C₂ C : ℕ) : Prop :=
  IdealCost C 𝒦 x.1.forms.prog x.1.vectors.prog x.1.subfields.prog x.1.aux.prog x.1.sample.prog (idealC C₂) C₂

/-- The statements of Sections 31 and 38 to 42 on algorithms (38.3 (c), the circuit: `superposer_spec`); the program
that comes with the constant `c` meets its bounds with every constant `C` such that `Admits c C`. -/
structure Bounds (Admits : ℕ → ℕ → Prop) : Prop where
  /-- Theorem 31.1 -/
  zm : ∀ C, Admits decomposer.2 C → Decomposes decomposer.1.prog C
  /-- Theorem 31.2 (a) -/
  frames : ∀ C, Admits frameSplitter.2 C → SummandsFromFrames frameSplitter.1.prog C
  /-- Theorem 31.2 (b) -/
  hull : ∀ C, Admits splitter.2 C → Summands splitter.1.prog C
  /-- Theorem 31.4 -/
  groups : ∀ C, Admits groupFinder.2 C → Generators groupFinder.1.prog C
  /-- Theorem 31.5 -/
  orders : ∀ C, Admits moduleMatcher.2 C → ModuleIsometries moduleMatcher.1.prog C
  /-- Theorem 31.7 (a), the algorithm -/
  osh : ∀ C, Admits oshFinder.2 C → OshGenerators oshFinder.1.prog C
  /-- Theorem 31.7 (b) -/
  isometries : ∀ C, Admits matcher.2 C → AllIsometries matcher.1.prog C
  /-- Proposition 38.2 (a) -/
  sharpSamples : ∀ C, Admits sharpDrawer.2 C → SharpSamples sharpDrawer.1.prog C
  /-- Proposition 38.2 (b) -/
  sharpDual : ∀ C, Admits sharpDualFinder.2 C → SharpDual sharpDualFinder.1.prog C
  /-- Proposition 38.2 (c) -/
  sharpShape : ∀ C, Admits sharpShapeFinder.2 C → SharpShape sharpShapeFinder.1.prog C
  /-- Theorem 38.3 (a) -/
  dual : ∀ C, Admits dualFinder.2 C → DualVectors dualFinder.1.prog C
  /-- Theorem 38.3 (b) -/
  decoder : ∀ C, Admits ballLister.2 C → ListDecodes ballLister.1.prog C
  /-- Theorem 38.3 (c), the algorithm -/
  samples : ∀ C, Admits ballSampler.2 C → WideSamples ballSampler.1.prog C
  /-- Theorem 38.3 (d) -/
  units : ∀ C, Admits unitFinder.2 C → UnimodularSummands unitFinder.1.prog C
  /-- Corollary 38.4 -/
  sampler : ∀ C, Admits samplers.2.C C → SharpSampler C samplers.2.e samplers.1.prog samplers.2.1.prog
  /-- Theorem 38.5 -/
  ideals : ∀ C, Admits idealPrograms.2 C → SolvesIdeals idealPrograms (fun _ _ _ => True) devC C
  /-- Theorem 38.5, for totally real and CM fields ((b)) -/
  idealsUnique : ∀ C, Admits uniquePrograms.2 C → SolvesIdeals uniquePrograms (fun K _ _ => conjugationCount K = 1) 2 C
  /-- Proposition 39.3 -/
  hullVectors : ∀ C, Admits hullFinder.2 C → HullVectors hullFinder.1.prog C
  /-- Theorem 39.6 -/
  any : ∀ C, Admits anyFinder.2 C → GeneratorsFromAnyBasis anyFinder.1.prog C
  /-- Corollary 39.8 -/
  standard : ∀ C, Admits standardFinder.2 C → StandardIsometries standardFinder.1.prog C
  /-- Remark 39.9 -/
  modules : ∀ C, Admits moduleFinder.2 C → ModuleLatticeIsometries moduleFinder.1.prog C
  /-- Theorem 40.3 (a) -/
  flags : ∀ C, Admits flagFinder.2 C → FlagIsometries flagFinder.1.prog C
  /-- Theorem 40.3 (b) -/
  allPi : ∀ C, Admits piLister.2 C → AllPiIsometries piLister.1.prog C
  /-- Theorem 40.3 (c) -/
  residue : ∀ C, Admits residueFinder.2 C → ResidueIsometries residueFinder.1.prog C
  /-- Theorem 41.3 (a) -/
  twGenerators : ∀ C, Admits twGenerator.2 C → TwGenerators twGenerator.1.prog C
  /-- Theorem 41.3 (b) -/
  twIsometries : ∀ C, Admits twMatcher.2 C → TwIsometries twMatcher.1.prog C
  /-- Remark 41.7 -/
  complex : ∀ C, Admits complexMatcher.2 C → ComplexIsometries complexMatcher.1.prog C
  /-- Remark 42.2 -/
  fromResidue : ∀ C, Admits residueLifter.2 C → FromResidue residueLifter.1.prog C
  /-- Remark 42.3 -/
  summandsInImage : ∀ C, Admits imageSplitter.2 C → SummandsInImage imageSplitter.1.prog C
  /-- Corollary 42.4 -/
  decomposesShort : ∀ C, Admits shortSplitter.2 C → DecomposesShort shortSplitter.1.prog C
  /-- Corollary 42.6 (a) -/
  codeIsometry : ∀ C, Admits codeMatcher.2 C → CodeIsometry codeMatcher.1.prog C

/-- Each program meets its bounds with every constant from its own on. -/
theorem named : Bounds (· ≤ ·) := by
  obtain ⟨_, good⟩ := circuits_spec
  have ideals := good.2.1
  constructor <;> named

private theorem superposes {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    ∀ C ≥ (superposer table).2, WideSuperposes (superposer table).1.prog C 𝒢 (superposerLister table).det := by named

/-- Theorem 38.3 (c), the unitary circuit. -/
theorem superposer_spec : GateSet.OverElementary fun 𝒢 table =>
    WideSuperposes (superposer table).1.prog (superposer table).2 𝒢 (superposerLister table).det :=
  .of_tables fun _ _ words => superposes words _ le_rfl

/-- Theorem 31.7, whole. -/
theorem bw_named : (OshIsNormal ∧ OshGenerators oshFinder.1.prog oshFinder.2) ∧
    AllIsometries matcher.1.prog matcher.2 ∧ BarnesWallSpans :=
  ⟨⟨oshIsNormal, named.osh _ le_rfl⟩, named.isometries _ le_rfl, barnesWallSpans⟩

/-- P01 abstract, with the bounds of Part 5: widths at least `6 max(m, log(1/ε))^(1/2)`, modules of rank at most
`log₂ m`, ideals. -/
theorem abstract_named :
    IntLat.SamplesFromWidth samplers.1.prog samplers.2.1.prog (T samplers.2.C 1) samplers.2.e samplers.2.C ∧
    SmallModules moduleMatcher.1.prog moduleMatcher.2 ∧
    ApproximatesInIdeals idealPrograms.1.vectors.prog (idealC devC) (T idealPrograms.2 1) :=
  have ideals := (named.ideals _ le_rfl).2
  ⟨(named.sampler _ le_rfl).samplesFromWidth, (named.orders _ le_rfl).smallModules,
    ideals.vectors.approximates ideals.pos.le fun _ _ => by unfold T; positivity⟩

open IntLat in
/-- Corollary 38.4 (b), last sentence. -/
theorem sampler_conditionally {m : ℕ} (hm : 1 ≤ m) {G : Matrix (Fin m) (Fin m) ℤ} {ε Sg c}
    (wide : IsWideFor G Sg ε √(4 * Real.pi)) {H : Type} (past : PMF H) {χ : H → Matrix (Fin m) (Fin m) ℤ}
    (valid : ∀ x, IsInput G (χ x) ε) : Program.NearAfter samplers.2.1.prog past (G, ε, Sg, c)
      (fun x => (G, χ x, ε, Sg, c)) (T samplers.2.C 1 m) id (gaussProb G Sg c) ε :=
  (named.sampler _ le_rfl).conditionally hm wide past valid

/-- Theorem 40.3, whole. -/
theorem section40 : TwoGroups ∧ FlagIsometries flagFinder.1.prog flagFinder.2 ∧
    AllPiIsometries piLister.1.prog piLister.2 ∧
    ResidueIsometries residueFinder.1.prog residueFinder.2 :=
  ⟨twoGroups, named.flags _ le_rfl, named.allPi _ le_rfl,
    named.residue _ le_rfl⟩

/-! ## One constant `C₃` for these programs -/

/-- The largest member of a list. -/
def largest (l : List ℕ) : ℕ := l.foldr max 0

theorem le_largest {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ largest l := List.le_max_of_le h le_rfl

/-- The constants `C` in the bounds of the named programs, for the set of gates with the words `table`. -/
def constants (table : BinaryTree) : List ℕ :=
  [decomposer.2, frameSplitter.2, splitter.2, groupFinder.2, moduleMatcher.2,
  oshFinder.2, matcher.2, dualFinder.2, ballLister.2, ballSampler.2, (superposer table).2, unitFinder.2,
  samplers.2.C, idealPrograms.2, uniquePrograms.2, hullFinder.2, anyFinder.2, standardFinder.2, flagFinder.2,
  piLister.2, residueFinder.2, twGenerator.2, twMatcher.2, residueLifter.2, imageSplitter.2, shortSplitter.2,
  codeMatcher.2, moduleFinder.2, sharpDualFinder.2, sharpShapeFinder.2, sharpDrawer.2, complexMatcher.2]

/-- The constant `C₃` of (31.1) is the largest of them (end of Section 37.7). -/
def C₃ (table : BinaryTree) : ℕ := largest (constants table)

/-- An upper bound of the constants serves all programs. -/
private theorem bounds_of_le {table C} (le : ∀ c ∈ constants table, c ≤ C) : Bounds fun _ C' => C' = C := by
  have raise {c} {holds : ℕ → Prop} (own : ∀ C, c ≤ C → holds C) (mem : c ∈ constants table) :
      ∀ C', C' = C → holds C' := fun _ same => own _ ((le c mem).trans_eq same.symm)
  cases named
  constructor
  all_goals
    apply raise
    · with_reducible assumption
    · simp [constants]

/-- (31.1), and the end of Section 37.7: the one constant `C₃` serves all these bounds. -/
theorem one_constant : GateSet.OverElementary fun 𝒢 table => (Bounds fun _ C => C = C₃ table) ∧
    WideSuperposes (superposer table).1.prog (C₃ table) 𝒢 (superposerLister table).det :=
  .of_tables fun _ _ words =>
    ⟨bounds_of_le fun _ => le_largest, superposes words _ (le_largest (by simp [constants]))⟩

/-! ## After Theorem 31.7 -/

/-- Part (b) for the Barnes-Wall lattices of rank `4^j` in any scaling. -/
def scaledMatcher : Source₂ × ℕ from exists_scaledIsometries circuits
/-- P01 Section 31.1 -/
theorem scaledMatcher_spec : ScaledIsometries scaledMatcher.1.prog scaledMatcher.2 := by
  obtain ⟨𝒞, h⟩ := circuits_spec
  named

/-! ## Section 31.4 -/

/-- Search LIP for `ℤ^n`. -/
def rotationSearcher : Source × ℕ from exists_rotationSearch circuits
private theorem rotationSearcher_spec :
    SearchesRotations rotationSearcher.1.prog rotationSearcher.2 := by
  obtain ⟨𝒞, h⟩ := circuits_spec
  named

/-- Search LIP for the Barnes-Wall lattices of rank `4^j`. -/
def barnesWallSearcher : Source₂ × ℕ from exists_barnesWallSearch circuits
private theorem barnesWallSearcher_spec :
    SearchesBarnesWall barnesWallSearcher.1.prog barnesWallSearcher.2 := by
  obtain ⟨𝒞, h⟩ := circuits_spec
  named

/-- Search LIP for the lattices of Corollary 42.6 (b). -/
def codeSearcher : Source₂ × ℕ from exists_codeSearch circuits
private theorem codeSearcher_spec : SearchesRandomCodes codeSearcher.1.prog codeSearcher.2 := by
  obtain ⟨𝒞, h⟩ := circuits_spec
  exact searchesRandomCodes (by named exists_codeSearch _ _ _ h)

/-- ΔLIP for `g Λ ⊥ (g + 1) Λ` and `Λ ⊥ g (g + 1) Λ`. -/
def scaleTeller : Source × ℕ from exists_tellsScalePairs circuits
private theorem scaleTeller_spec : TellsScalePairs scaleTeller.1.prog scaleTeller.2 := by
  obtain ⟨𝒞, h⟩ := circuits_spec
  named

/-- P01 Section 31: the programs meet the bounds in the forms of the running text. -/
theorem bounds_named : QuickOnBarnesWall barnesWallSearcher.1.prog barnesWallSearcher.2 ∧
    DecomposesQuickly decomposer.1.prog decomposer.2 ∧ FramesInPowers frameSplitter.1.prog frameSplitter.2 ∧
    GroupsInPowers groupFinder.1.prog groupFinder.2 ∧ CyclotomicIsometries standardFinder.1.prog standardFinder.2 :=
  ⟨barnesWallSearcher_spec.quasi, (named.zm _ le_rfl).quasi, (named.frames _ le_rfl).quasi,
    (named.groups _ le_rfl).quasi, (named.standard _ le_rfl).cyclotomic⟩

/-- Section 31.4. Nothing is assumed; the bounds are refuted by the four programs
above. -/
theorem conjectures_named : HardnessClaims rotationSearcher.1.prog barnesWallSearcher.1.prog codeSearcher.1.prog
    scaleTeller.1.prog rotationSearcher.2 barnesWallSearcher.2 codeSearcher.2 scaleTeller.2 :=
  have rotations := rotationSearcher_spec.fails
  have scalePairs := scaleTeller_spec.distinguishBoundFails
  { genus := invariantsAreGenus
    rotationSearch := rotationSearcher_spec
    rotations := rotations
    barnesWallSearch := barnesWallSearcher_spec
    barnesWall := barnesWallSearcher_spec.fails
    codes := codeSearcher_spec
    scaleTest := scaleTeller_spec
    scalePairs := scalePairs
    abstract := conjecturesFail rotations scalePairs }

end QL.Iso

#named
