/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P03.Quick
import QL.Named.P03Levels
import QL.P03.Side.Better

/-! # Paper 3, Section 21: the end theorems, of named programs

Nothing is assumed, except the reductions in the hypotheses. The programs are closed
functions of a kit for the set of gates, of the programs in the hypotheses and of natural and rational numbers that
bound the parameters. -/

namespace QL.P03

open QL.Common Real

extract NearLinearReduction.exists_comp improved

variable (kit : Kit) {𝒢 : GateSet} (fits : kit.Fits 𝒢)

/-- The composition of two reductions of length `l` in all: the host, its switch between them, and a number for the
exponent. -/
def composite (l d d' : ℕ) : (Crypto.Prog Empty Empty → Crypto.Prog Empty Empty) ×
    ((Bool → Crypto.Prog Empty Empty) → Crypto.Prog Empty Empty) × ℕ :=
  let (s, t, c) : Tape.Source × Tape.Source × ℕ := @NearLinearReduction.exists_comp.xdata d (gear kit) d' l
  (s.detWith, t.either, c)

/-- ASSUMES the two reductions. P03, the second remark after Definition 21.1. -/
theorem composite_named : GateSet.OverStandard fun 𝒢 kit => ComposedBy 𝒢.Gate (composite kit) := by
  refine .of_kits fun 𝒢 kit fits => ?_
  intro ι _ I I' I'' O O' O'' _ _ _ _ _ _ dom P P' P'' M d M' d' h h'
  named NearLinearReduction.exists_comp 𝒢.Gate _ _ ι _ I I' I'' O O' O'' _ _ _ _ _ _ dom P P' P'' M d _ _ (geared fits)
    M' d' _ h h' rfl

section
variable {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I i)]
  [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] {dom : ι → Prop} {P : ∀ i, Search (I i) (O i)}
  {P' : ∀ i, Search (I' i) (O' i)} [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)]
  [∀ i x, Enc.Injective (O' i x)] {R : PolyOracleProgram} {d e : ℕ}

/-- The reduction that is made from a program `R` with coherent calls: the data of the program and the exponent. -/
def fromCoherent (R : PolyOracleProgram) (d e : ℕ) : Tape.Source × ℕ from
    @CoherentBy.exists_prog (gear kit) R d e R.widthExponent R.timeExponent
omit [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)] [∀ i x, Enc.Injective (O' i x)] in
/-- ASSUMES the black-box reduction. The first remark after Definition 21.1. -/
private theorem fromCoherent_named (fits : kit.Fits 𝒢) [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)]
    [∀ i x, Enc.Injective (O' i x)] (h : CoherentBy 𝒢.Gate dom P P' R d) (short : ShortBy dom P P' e) :
    let (s, c) := fromCoherent kit R d e
    NearLinearReduction 𝒢.Gate dom P P' s.det c ∧
      WritesMade 𝒢.Gate c (fun i b => dom i ∧ bitSize i ≤ b) P' s.det (ByCalls (fun i => (P i).IsInstance) R d e) := by
  named

/-- The same for a classical program `R` with an oracle. -/
def fromOracle (R : PolyOracleProgram) (e : ℕ) : Tape.Source × ℕ from
    @exists_prog_of_reduces (gear kit) R e R.widthExponent R.timeExponent
omit [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)] [∀ i x, Enc.Injective (O' i x)] in
@[inherit_doc fromCoherent_named]
private theorem fromOracle_named (fits : kit.Fits 𝒢) [∀ i, Enc.Injective (I i)] [∀ i x, Enc.Injective (O i x)]
    [∀ i x, Enc.Injective (O' i x)] [∀ i, Enc.Injective (I' i)] (h : ∀ i, dom i → R.Reduces 0 i (P i) (P' i) (2 / 3))
    (solvable : ∀ i q, dom i → (P' i).IsInstance q → ∃ y, (P' i).IsSolution q y) (short : ShortBy dom P P' e) :
    let (s, c) := fromOracle kit R e
    NearLinearReduction 𝒢.Gate dom P P' s.det c ∧
      WritesMade 𝒢.Gate c (fun i b => dom i ∧ bitSize i ≤ b) P' s.det (ByOracle (fun i => (P i).IsInstance) R e) := by
  named

end

/-- No assumption. P03, the first remark after Definition 21.1. -/
theorem blackBox_named : GateSet.OverStandard fun 𝒢 kit =>
    FromBlackBox 𝒢.Gate (fun R d e => (fromCoherent kit R d e).map (·.det) id)
      fun R e => (fromOracle kit R e).map (·.det) id := by
  refine .of_kits fun 𝒢 kit fits => ?_
  refine fun _ _ _ R e short => ⟨fun d h => ?_, fun solvable h => ?_⟩ <;> beta_reduce
  · have made := fromCoherent_named kit fits h short
    generalize fromCoherent kit R d e = x at made ⊢
    obtain ⟨s, c⟩ := x
    rw [Prod.map_apply]
    exact made
  · have made := fromOracle_named kit fits h solvable short
    generalize fromOracle kit R e = x at made ⊢
    obtain ⟨s, c⟩ := x
    rw [Prod.map_apply]
    exact made

/-- The last paragraph of Section 21: the data for `θ₁ = 2` and for `θ₂ = 1/2`. -/
def boundaryMade : Tape.Source × ℕ × Tape.Source × ℕ from exists_boundary (turns kit)
/-- No assumption. P03 Section 21, the first two reductions on the boundary. -/
theorem boundary_named : GateSet.OverStandard fun 𝒢 kit =>
    let (s, d, s', d') := boundaryMade kit
    BoundaryBy 𝒢.Gate 7 cSivpSvp cSvp s.det d s'.det d' := by named

/-- The same for Proposition 20.4, with `K ≤ κ` and `ε ≥ 1/κ`. -/
def boundaryMoveMade (κ : ℕ) : Tape.Source × ℕ from @exists_boundary_move (turns kit) κ
/-- No assumption. P03 Section 21, the third reduction on the boundary. -/
theorem boundaryMove_named : GateSet.OverStandard fun 𝒢 kit =>
    ∀ (κ : ℕ) (K ε : ℝ), 2 ≤ κ → 1 ≤ K → K ≤ κ → 1 / κ ≤ ε →
    let (s, d) := boundaryMoveMade kit κ; BoundaryMoveBy 𝒢.Gate K ε κ (cMove κ) cB cRound s.det d := by named

/-- Theorem 21.2: three exponents; the data of the program for one step; twice the data of a program that tells a length
and of the program for the iteration; the data of the two quantum algorithms that are run on its result. -/
def betterMade (κ n₀ : ℕ) (M : Crypto.Prog Empty Empty) (C d : ℕ) :
    ℕ × ℕ × ℕ × Tape.Source × (Tape.Source × Tape.Source) × (Tape.Source × Tape.Source) × MadeQ × MadeQ from
  @ImprovesWith.exists_qalg κ n₀ (turns kit) M C d
/-- ASSUMES the reduction `M'` in the hypothesis. P03 Theorem 21.2; the hosts are the same for all `M'`. -/
theorem better_named : GateSet.OverStandard fun 𝒢 kit => ∀ (κ n₀ C d : ℕ) ε c M M' n f,
    2 ≤ κ → ImprovesWith 𝒢.Gate ε c n₀ n f M C M' d → 1 ≤ c → c ≤ κ → 2 / κ ≤ ε →
    let (d₁, e, E, w, r₁, r₂, q) := betterMade kit κ n₀ M C d
    IteratedBy 𝒢.Gate κ (cMove κ) n₀ d₁ (fun i => (n i, f i)) (e * (M'.length.size + 1)) M' cB cRound
      (2 * expF κ + 7) (E * (M'.length.size + 1)) w.detWith (fun A => r₁.1.onQ (r₁.2.detWith A) q.1.qalg)
      (fun A => r₂.1.onQ (r₂.2.detWith A) q.2.qalg) q.1.qalg q.2.qalg := by named

/-- Corollary 21.3: the programs; the reductions are hosts for the given one. -/
def improvers (K₁ θ₁ : ℚ) (c₁ n₀ d : ℕ) : Improvers :=
  let ((sivp, gap, svp), sivpAll, gapAll, svpAll) := improved.xdata (turns kit) K₁ θ₁ c₁ n₀ d
  let made := improver K₁ c₁ n₀
  ⟨made sivp, made gap, made svp, made sivpAll, made gapAll, made svpAll⟩

/-- ASSUMES the reduction in the hypothesis. P03 Corollary 21.3, the reductions; the conclusion of Theorem 21.2 follows
by `IteratedBy`. -/
theorem improvers_named : GateSet.OverStandard fun 𝒢 kit => ImprovedBy 𝒢.Gate cSvp (improvers kit) := by
  refine .of_kits fun 𝒢 kit fits => ?_
  named improved 𝒢.Gate _ _ inferInstance _ _ (turned fits) using fun ⟨_, turns, cases⟩ =>
    ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      ⟨Invert.Methods.quick, quickPassage turns, quickExact_svp⟩,
      fun K c θ K₁ θ₁ c₁ n₀ M d => cases K c θ K₁ θ₁ c₁ n₀ d M⟩

/-- No assumption. The statements on reductions that name no program, for every standard set of gates. -/
theorem overStandard (𝒢 : GateSet) (standard : 𝒢.Standard) : let R : Notion := QuasiLinearReduction 𝒢.Gate
    Composable R ∧ Better R ∧ BetterFrom R R ∧ BetterFromAll R R ∧ Boundary R ∧ Better (BlackBox 𝒢.Gate) ∧
      BetterFrom (BlackBox 𝒢.Gate) R ∧ BetterFromAll (BlackBox 𝒢.Gate) R ∧ ExponentsStay R ∧
      ExponentsStay (BlackBox 𝒢.Gate) ∧ CoinsIdle 𝒢.Gate :=
  have ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  ⟨composable, better, betterFrom, betterFromAll, boundary, better_blackBox, betterFrom_blackBox,
    betterFromAll_blackBox, exponentsStay, exponentsStay_blackBox, coinsIdle⟩

end QL.P03

#named
