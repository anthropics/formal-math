/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Forms.Hull
public import QLStatement.P01.Lemmas.AppendixC.Encodings
public import QLStatement.P01.Lemmas.SignGroup
public import QLStatement.P01.Side.RankTwo.Objects
public import QLStatement.P01.Side.Slopes
public import QLStatement.P01.Lemmas.Descent.Basic
public import QLStatement.P01.Lemmas.Three.Majorized
public import QLStatement.P01.Lemmas.Three.Tower
public import QL.P01.ApproxAlgorithm
public import QLStatement.P01.Lemmas.Three.Exact
import QL.P01.Eight.Isometry.Basic
import QL.P01.MaxSlope.Main
import QL.P01.MaxSlope.Optimal
import QL.P01.LongCircuits.Bridge
import QL.P01.Maps.Proj
import QL.P01.Rank2.Step
import QL.P01.Exact.Modification
import QL.P01.RankTwoOracle.Basic
import QL.P01.Exact.Vertices
import QL.P01.DescentSetup.Forms
import QL.P01.Square.Theorem
import QL.P01.Tower.Restriction
import QL.P01.Eight.Isometry.Hull
public import QL.LinAlg.Matrix.Select
import QL.P01.Pair.Integral

/-! # Paper 1: the hypotheses of the inner results, most of them in Part 3, can be met -/

public section

namespace QL.Consistency

open Matrix NumberField
open scoped MatrixOrder

/-! ## Lattices over `ℤ` -/

/-- Lemma 3.3: the dual basis spans. -/
theorem exists_spanningTuple {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) :
    ∃ x : Sieve.SpanningTuple, x.r = r ∧ x.G ≍ G := by
  have indep : LinearIndependent ℚ (Pair.dualRows G (1 : Matrix (Fin r) (Fin r) ℤ)) :=
    hG.linearIndependent_ofDual.2 (by simp)
  exact ⟨⟨r, r, G, fun i => ⟨_, Pair.dualRows_mem hG 1 i⟩, hG, indep.span_eq_top_of_card_eq_finrank' (by simp)⟩,
    rfl, .rfl⟩

/-- Definition 39.1: every pair with `L ⊆ N♯` has a hull. -/
theorem exists_isHull {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {N L : Submodule ℤ (ι → ℚ)}
    (pair : Pair.IsPair S N L) (integral : L ≤ Pair.sharp S N) : ∃ Q, Eight.IsHull S N L Q :=
  have := pair.latN
  (Eight.exists_isRoot (Nat.cast_ne_zero.2 (Eight.discr_pos pair.posDef).ne')).imp fun _ root => ⟨pair, integral, root⟩

/-! ## Lattices over number fields -/

private theorem totPos_one {E ι : Type} [Field E] [DecidableEq ι] : TotPos (1 : Matrix ι ι E) := fun v => by
  simpa [Matrix.map_one] using PosDef.one

/-- Remark 25.18: `𝓞^r` is integral and unimodular. -/
theorem exists_unimodular {E ι : Type} [Field E] [DecidableEq ι] [Fintype ι] [NumberField E] :
    ∃ M : HermitianLattice E ι, M.Integral ∧ M.Unimodular := by
  let U : LatData E ι := .free 1 totPos_one
  have mem {x} : x ∈ U.lat.carrierModule ↔ ∀ i, IsIntegral ℤ (x i) :=
    mem_directSumOfIdeals.trans (forall_congr' fun _ => isIntegral_iff_mem_one.symm)
  have valued : U.lat.HasIntegralValues 1 := fun x hx y hy => by
    rw [one_mulVec]
    exact .sum _ fun i _ => (mem.1 hx i).mul (mem.1 hy i)
  refine ⟨U.lat, ⟨1, U.over, valued⟩, inferInstance, 1, U.over, valued, fun u hu => ⟨u, mem.2 fun i => ?_, by simp⟩⟩
  have unit : Pi.single i 1 ∈ U.lat.carrierModule := mem.2 fun j => by
    rw [Pi.single_apply]
    split
    exacts [isIntegral_one, isIntegral_zero]
  simpa using mem_dualModule.1 hu _ unit

variable {k δ : ℕ}

/-- Theorem 14.1, Proposition 23.5 and Lemmas C.3, C.4: lattices of every rank, queries, nested submodules and
inequalities. -/
theorem nonempty_data (k r : ℕ) : Nonempty (LatData (EN k) (Fin r)) ∧ Nonempty (RankTwo.Query (EN k)) ∧
    (∃ x : AppC.Nested, x.U.1 = k ∧ x.U.2.1 = r) ∧ ∃ x : AppC.Inequality, x.U.1 = k ∧ x.U.2.1 = r ∧ x.c ≠ [] := by
  let U : AppC.Lattice := ⟨k, r, .free 1 totPos_one⟩
  have one_le : |1| ≤ (max 2 U.2.2.lat.rank ^ 2 : ℤ) := one_le_pow₀ (by omega)
  exact ⟨⟨.free 1 totPos_one⟩, ⟨⟨1, 0, 1, ⟨0, by simp⟩, ⟨0, by simp⟩, le_rfl⟩⟩, ⟨⟨U, [1], [1], le_rfl⟩, rfl, rfl⟩,
    ⟨U, 1, ⟨(0, 1), by simp⟩, [(1, [1])], one_le, List.forall_mem_singleton.2 one_le⟩, rfl, rfl, nofun⟩

/-- Lemma 23.2: every place of `E'` has two places above it. -/
theorem exists_above (v' : Place (EN k)) : ∃ v₁ v₂, Tower.Above v₁ v₂ v' := by
  obtain ⟨v₁, below⟩ := (isSqrtGen_theta k).exists_above v'
  obtain ⟨v₂, same, ne⟩ := (isSqrtGen_theta k).exists_other v₁
  exact ⟨v₁, v₂, ne, below, same.symm.trans below⟩

/-- Definition 20.1 and Fact 20.2: the whole space is a tensor representation, and the lower unitriangular matrices are
dense in themselves. -/
theorem exists_isTensorRep {F τ : Type} [Field F] [Fintype τ] [DecidableEq τ] {σ : τ → Type} [∀ t, Fintype (σ t)]
    [∀ t, DecidableEq (σ t)] (μ : ∀ t, σ t → Shape δ) :
    IsTensorRep μ ⊤ ∧ DenseInLower {γ : Matrix (Fin δ) (Fin δ) F | LowerUni γ} :=
  ⟨fun _ _ _ _ => trivial, fun _ => id, fun _ => id⟩

/-- Proposition 25.15: every nonzero vector of a lattice lies on a line and has an optimal flag. -/
theorem exists_isOptimalOn {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] (φ : E →+* ℂ) {ν : Shape δ}
    (hν : ν ≠ 0) {L : HermitianLattice E (Tab ν) 𝕜} {y : Tab ν → E} (mem : y ∈ L.carrierModule) (ne : y ≠ 0) :
    ∃ (ξ : WFlag _) (Y : L.Saturated), moduleRank Y.1 = 1 ∧ y ∈ Y.1 ∧ ξ.Optimal (φ ∘ y) := by
  have image : φ ∘ y ≠ 0 := fun e => ne (funext fun i => φ.injective ((congrFun e i).trans (map_zero φ).symm))
  obtain ⟨ξ, optimal, -⟩ := existsUnique_optimal hν image
  exact ⟨ξ, L.line y, L.rk_line (Submodule.subset_span mem) ne, ⟨mem, Submodule.mem_span_singleton_self y⟩, optimal⟩

/-- Definition 25.12: for `δ = 1` the special linear group is trivial, so every nonzero vector is SL-semistable. -/
theorem slSemistable_of_ne_zero {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : RatRep 1 ι) {x : ι → ℂ} (ne : x ≠ 0) :
    ρ.SLSemistable x := by
  have orbit : {y | ∃ g : GL (Fin 1) ℂ, g.1.det = 1 ∧ y = ρ.act g *ᵥ x} ⊆ {x} := by
    rintro _ ⟨g, det, rfl⟩
    have trivial : g = 1 := Units.ext (by ext i j; simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using det)
    simp [trivial]
  exact fun mem => ne (closure_minimal orbit isClosed_singleton mem).symm

open Filter Topology in
/-- For `δ = 2` and `ν₁ > ν₂` the highest weight vector is not SL-semistable (`WFlag.Optimal.kempf`): `diag(t, 1/t)`
contracts it. -/
theorem not_slSemistable_hw {ν : Shape 2} (lt : ν 1 < ν 0) : ¬(tabRep ν).toRat.SLSemistable (hw ν ℂ) := by
  let t (k : ℕ) : ℂ := 1 / (k + 1)
  have ne (k) : t k ≠ 0 := one_div_ne_zero (Nat.cast_add_one_ne_zero k)
  have det (k) : (diagonal ![t k, (t k)⁻¹]).det = 1 := by simp [ne]
  have scales (k) : (tabRep ν).mat (diagonal ![t k, (t k)⁻¹]) *ᵥ hw ν ℂ = t k ^ (ν 0 - ν 1) • hw ν ℂ := by
    have weight : (tabRep ν).wt (top ν) = ν := wt_top ν
    rw [Rep.mat_diagonal, hw, diagonal_mulVec_single, weight, ← Pi.single_smul, pow_sub₀ _ (ne k) lt.le]
    simp
  have small : Tendsto (fun k => t k ^ (ν 0 - ν 1) • hw ν ℂ) atTop (𝓝 0) := by
    simpa [t, zero_pow (Nat.sub_ne_zero_of_lt lt)] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).pow (ν 0 - ν 1)).smul_const (hw ν ℂ)
  exact not_not.2 (mem_closure_of_tendsto small (.of_forall fun k =>
    ⟨.mkOfDetNeZero _ ((det k).trans_ne one_ne_zero), det k, (scales k).symm⟩))

/-! ## Majorized forms -/

private theorem exists_isPow2_ge (x : ℝ) : ∃ y : ℚ, IsPow2 y ∧ x ≤ y :=
  let ⟨n, hn⟩ := pow_unbounded_of_one_lt x one_lt_two
  ⟨2 ^ n, ⟨n, by simp⟩, by simpa using hn.le⟩

/-- Definition 17.1: every nonzero lattice with norming sets has majorized forms, with a large power of two as bound. -/
theorem exists_isMajorized {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : NLat (EN k) ι) (b : ℝ) :
    ∃ c, S.IsMajorized c ∧ IsPow2 c.s ∧ b ≤ c.s := by
  have := S.full
  obtain ⟨-, φ, -, integral, -⟩ :=
    S.toHermitianLattice.transference (S.toHermitianLattice.rk_eq_card ▸ Fintype.card_pos)
  obtain ⟨s, pow, large⟩ := exists_isPow2_ge (max b (S.formOperatorNorm φ * Fintype.card ι))
  refine ⟨_, .ofForm integral (fun v => ?_) ((le_max_right ..).trans large) (mod_cast pow.pos), pow,
    (le_max_left ..).trans large⟩
  exact (S.toHermitianLattice.leAt_iff_le (integral.1.map v) ((S.totPos.isSymm.map v).smul _)).1
    (S.over v ▸ S.leAt_opNorm φ v)

/-- Section 22: for every lattice of rank `δ ≥ 2` and every `0 < g < δ` there are numbers as in Convention 22.3, an
input of the improvement procedure and an input of an improvement step. -/
theorem exists_scene (U : LatData (EN k) (Fin δ)) {g : ℕ} (hg : g ∈ Set.Ioo 0 δ) :
    ∃ x : Descent.Scene, x.k = k ∧ x.δ = δ ∧ x.g = g ∧ (∃ c cs y, Descent.Input x.U x.D x.g x.j c cs y) ∧
      ∃ c cs, x.C.StepIn x.P.Θ c cs := by
  have ok : Approx.ParOk (2 ^ k, δ, 1) := ⟨Nat.one_le_two_pow, (Nat.succ_le_succ hg.1).trans hg.2, one_pos, le_rfl⟩
  let x : Descent.Scene := ⟨k, δ, g, 2, _, U, _, hg, le_rfl, Approx.four_le_DOf ok, Approx.par_for ok⟩
  choose piece majorized _ using fun ν : Shape δ => exists_isMajorized (U.weylN ν) 0
  obtain ⟨y, pow, large⟩ := exists_isPow2_ge (∑ α : Pset δ g 2,
    wOf δ g 2 (fun α => Square.epsNear δ g (2 * 2) α) α * Real.exp ((piece (nuOf g (2 * 2) α.1)).logBound / 2))
  obtain ⟨c, hc, bound, high⟩ := exists_isMajorized x.C.L (y * x.P.Θ ^ 22 : ℚ)
  have input : Descent.Input U x.D g 2 c (fun _ => piece _) y :=
    ⟨hg, le_rfl, x.le, hc, fun _ => majorized _, pow, large⟩
  have below : y ≤ Descent.expOmega x.P.Θ c :=
    (le_div_iff₀ (pow_pos (one_pos.trans_le x.P.one_le) 22)).2 (mod_cast high)
  exact ⟨x, rfl, rfl, rfl, ⟨c, _, y, input⟩, c, _, ⟨input.onEven.maj, input.onEven.sum_le.trans (mod_cast below)⟩, hc,
    bound⟩

/-- Section 18: the lattice `ℤ²` has degree `0`. -/
theorem exists_deg_eq_zero : ∃ U : LatData (EN 0) (Fin 2), U.lat.deg = 0 :=
  have one_pos : TotPos (1 : Matrix (Fin 2) (Fin 2) (EN 0)) := fun v => by
    rw [Matrix.map_one _ (map_zero v) (map_one v)]
    exact .one
  ⟨.free 1 one_pos, (HermitianLattice.deg_free _).trans (by simp [LatData.h, Metric.ofE, Metric.ofReal, LatData.free])⟩

/-- Section 18: every lattice of rank two and degree `0` is part of an input of a step. -/
theorem exists_stepInput {U : LatData (EN 0) (Fin 2)} (deg : U.lat.deg = 0) {η : ℚ} (pos : 0 < η) (le : η ≤ 1) :
    ∃ (P : Descent.Par) (j : ℕ) (c : _) (cs : _) (M : ℕ), Rank2.StepInput U P (j := j) c cs η M := by
  have M_pos : 0 < Approx.MOf 1 2 η := mod_cast (Approx.near_MOf (N := 1) ⟨le_rfl, le_rfl, pos, le⟩).pos
  obtain ⟨c, cs, input⟩ := Rank2.exists_stepInput_of_deg deg pos le (j := Approx.MOf 1 2 η) (by omega) (by omega)
  exact ⟨_, _, c, cs, _, input⟩

/-- Proposition 22.19: `F = 0` and `Ψ = K₀ = λ T` with a large `λ`. -/
theorem exists_lowIn (x : Descent.Scene) : ∃ lam F Ψ K₀ cs ρ, x.C.LowIn x.P.Θ lam F Ψ K₀ cs ρ := by
  choose cs majorized _ using fun α => exists_isMajorized (x.C.fil.L α) 0
  choose ρ large using fun α => exists_nat_ge (√x.P.Θ * x.C.eps α * √(cs α).s)
  let lam : ℚ := (2 * ∑ α ∈ x.C.highSet, ρ α + 1) * (2 ^ 4 * Fintype.card x.I)
  have pos : 0 < lam := by positivity
  have symm : ((lam : EN x.k) • x.C.L.T).IsSymm := x.C.L.totPos.isSymm.smul _
  have mono {a b : ℚ} (h : a ≤ b) : TotLe ((a : EN x.k) • x.C.L.T) ((b : EN x.k) • x.C.L.T) := fun v => by
    simpa only [Matrix.map_smul_ringHom, map_ratCast] using
      smul_le_smul_of_nonneg_right ((Rat.cast_le (K := ℝ)).2 h) (x.C.L.totPos v).posSemidef.nonneg
  refine ⟨lam, 0, _, _, cs, fun α => ρ α,
    { lam_pos := pos
      F_symm := isSymm_zero
      F_val _ _ _ _ := by simpa using isIntegral_zero
      Ψ_symm := symm
      K₀_symm := symm
      mem := by simp
      lo := mono (by linarith)
      hi := mono (by linarith)
      maj α _ := majorized α
      le_ρ α _ := mod_cast large α
      sum_le := ?_ }⟩
  rw [Descent.Calculus.lam₀, mul_div_cancel_right₀ _ (by positivity)]
  simp

section Numbered
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem submatrix_mulVec_comp (A : Matrix ι ι ℂ) (x : ι → ℂ) : A.submatrix e e *ᵥ (x ∘ e) = (A *ᵥ x) ∘ e := by
  rw [submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]

private theorem isOrbit_comp {T : Matrix ι ι ℝ} {P : Set (ι → ℂ)} (h : IsOrbit T P) :
    IsOrbit (T.submatrix e e) ((· ∘ e) '' P) := by
  obtain ⟨G, _, _, _, _, ρ, irred, keeps, p, rfl⟩ := h
  let ρ' : G →* Matrix κ κ ℂ := (reindexAlgEquiv ℂ ℂ e.symm).toMonoidHom.comp ρ
  have acts γ x : ρ' γ *ᵥ (x ∘ e) = (ρ γ *ᵥ x) ∘ e := submatrix_mulVec_comp e (ρ γ) x
  let order := Submodule.orderIsoMapComap (LinearEquiv.funCongrLeft ℂ ℂ e)
  refine ⟨G, ‹_›, ‹_›, ‹_›, ‹_›, ρ', ⟨irred.continuous.matrix_submatrix _ _, fun _ _ _ => trivial,
    order.map_top ▸ (map_eq_bot_iff order).not.2 irred.ne_bot, fun W _ stable => ?_⟩, fun γ => ?_, p ∘ e, ?_⟩
  · refine (irred.irred (order.symm W) le_top fun γ x hx => ?_).imp (map_eq_bot_iff order.symm).1
      (map_eq_top_iff order.symm).1
    exact (acts γ x ▸ stable γ _ hx : (ρ γ *ᵥ x) ∘ e ∈ W)
  · have moved := congrArg (submatrix · e e) (keeps γ)
    simp only [← submatrix_mul_equiv (e₂ := e)] at moved
    exact moved
  · exact (Set.range_comp ..).symm.trans (congrArg _ (funext fun γ => (acts γ p).symm))

include e in
/-- The coordinates of a lattice whose norming sets are orbits are renumbered. -/
private theorem exists_orbits (N : NLat (EN k) ι) (orbits : N.Orbits) : ∃ S : NLat (EN k) κ, S.Orbits := by
  let along : (ι → ℂ) ≃ₗ[ℂ] κ → ℂ := .funCongrLeft ℂ ℂ e
  obtain ⟨L, gram⟩ : ∃ L : LatData (EN k) κ, ∀ v : Place (EN k), L.T.map v = (N.T.map v).submatrix e e :=
    ⟨⟨N.ideal ∘ e, fun _ => N.ne _, N.T.submatrix e e, fun v => (N.totPos v).submatrix e.injective⟩, fun _ => rfl⟩
  have unit (v : Place (EN k)) : ∀ p ∈ along '' N.P v, hermitianProduct (L.T.map v) p = 1 := by
    rintro _ ⟨p, hp, rfl⟩
    exact gram v ▸ (hermitianProduct_submatrix _ p e).trans (N.unit v p hp)
  have span (v : Place (EN k)) : Submodule.span ℂ (along '' N.P v) = ⊤ := by
    rw [← LinearEquiv.coe_coe, Submodule.span_image, N.span, Submodule.map_top, along.range]
  refine ⟨⟨L.lat, inferInstance, L.ideal, L.ne, rfl, L.T, L.over, fun v => along '' N.P v,
    fun v => (N.compact v).image along.toLinearMap.continuous_of_finiteDimensional, span, ?_, unit⟩, fun v => ?_⟩
  · rintro v _ ⟨p, hp, rfl⟩
    exact ⟨_, N.conj v p hp, rfl⟩
  · exact (gram v).symm ▸ isOrbit_comp e (orbits v)

end Numbered

/-- Lemma 17.4: the Weyl modules `L_ν(U)` with their unit flag vectors, the tableaux being numbered. -/
theorem exists_toNormalize (U : LatData (EN k) (Fin δ)) (ν : Shape δ) :
    ∃ x : ToNormalize, x.k = k ∧ x.r = Fintype.card (SST ν) := by
  obtain ⟨S, orbits⟩ := exists_orbits (Fintype.equivFin (SST ν)).symm _ (U.orbits_weylN ν)
  have := orbits.nonempty
  obtain ⟨c, majorized, -⟩ := exists_isMajorized S 0
  obtain ⟨s, pow, large⟩ := exists_isPow2_ge (4 * c.s : ℚ)
  exact ⟨⟨k, _, S, c, s, majorized, orbits, pow, mod_cast large⟩, rfl, rfl⟩

/-! ## Filtrations, slopes, the objects of Definition 22.7 and projections -/

open HermitianLattice RankTwo Real

/-- Theorem 24.5: the canonical filtrations of the `U_S` meet the hypothesis, for `η = 0`. -/
theorem exists_sets {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι]
    (p : Ideal (𝓞 E)) [p.IsMaximal] (U : HermitianLattice E ι 𝕜) :
      0 < varpi p / 2 ∧ ∃ 𝒲 : ∀ S, Finset (U.modif p S).Saturated,
        ∀ S, ⊥ ∈ 𝒲 S ∧ ⊤ ∈ 𝒲 S ∧ ∀ g ≤ U.rank, (U.modif p S).polygon g ≤ (U.modif p S).polygonOf (𝒲 S) g + 0 := by
  classical
  refine ⟨half_pos varpi_pos,
    fun S => (Finset.Iic (U.modif p S).degree.len).image (U.modif p S).degree.term, fun S => ?_⟩
  have terms (W) (h : (U.modif p S).IsTerm W) :
      W ∈ (Finset.Iic (U.modif p S).degree.len).image (U.modif p S).degree.term := by
    simpa [eq_comm] using ((U.modif p S).isFlag_term.2 W).1 h
  exact ⟨terms _ (Degree.isTerm_bot _), terms _ (Degree.isTerm_top _), fun g hg =>
    ((add_zero _).trans (Degree.majorant_eq_polygon _ terms (hg.trans (rk_modif S).ge))).ge⟩

/-- A vector of norm `1/2` at all places spans a line of positive slope. -/
private theorem mu_line_pos {E ι : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype ι]
    {M : HermitianLattice E ι} {x : ι → E} (hx : x ∈ M.carrierModule) (h0 : x ≠ 0)
    (short : ∀ v, M.metric.squaredNormAt v x = 1 / 4) :
    moduleRank (M.line x).1 = 1 ∧ 0 < M.metric.submoduleSlope (M.line x).1 := by
  have rank := M.rk_line (Submodule.subset_span hx) h0
  have norm (v) : M.metric.normAt v x = 1 / 2 :=
    (pow_left_inj₀ (M.metric.normAt_pos v h0).le (by norm_num) two_ne_zero).1
      (by rw [M.metric.normAt_sq, short]; norm_num)
  have le := M.neg_mean_log_le_deg_line hx h0
  simp only [norm, mean_const] at le
  refine ⟨rank, ?_⟩
  rw [Metric.submoduleSlope, rank, Nat.cast_one, div_one]
  linarith [log_neg one_half_pos one_half_lt_one]

variable {E : Type} [Field E] [NumberField E]

/-- The lattice `(𝓞², 𝔤_(1/4, 0))`. -/
private noncomputable abbrev skew (E : Type) [Field E] [NumberField E] : HermitianLattice E (Fin 2) :=
  plane (r := 1 / 4) (by norm_num) 0

private theorem mem_skew : ![1, 0] ∈ (skew E).carrierModule :=
  (mem_plane _ _).2 (Fin.forall_fin_two.2 ⟨isIntegral_one, isIntegral_zero⟩)

private theorem sqAt_skew (v) : (skew E).metric.squaredNormAt v ![1, 0] = 1 / 4 := by
  rw [(plane_over _ _).squaredNormAt_eq, dot_gram]
  simp [map_ofNat]

/-- Proposition 24.4: a canonical filtration with a nonzero proper term. -/
theorem exists_proper_term [IsTotallyReal E] :
    ∃ (U : HermitianLattice E (Fin 2)) (M : ℕ → U.Saturated) (s : ℕ), U.IsSlopeChain M s ∧ 1 < s := by
  obtain ⟨flag, semistable, falls⟩ := (skew E).eq_term_iff.1 ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨rank, pos⟩ := mu_line_pos mem_skew (by simp) (sqAt_skew (E := E))
  have ne : ⊥ < (skew E).line ![1, 0] :=
    bot_lt_iff_ne_bot.2 fun e => rank.trans_ne one_ne_zero (moduleRank_eq_zero_iff.2 (congrArg Subtype.val e))
  refine ⟨_, _, _, ⟨flag, semistable, falls⟩, ?_⟩
  by_contra! short
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 short with e | e
  · exact (ne.trans_le le_top).ne (flag.zero.symm.trans (e ▸ flag.last))
  · have le := ((skew E).degree.len_eq_one_iff.1 e).2 _ ne le_top
    rw [degree_slope_bot, degree_slope_bot,
      show (skew E).metric.submoduleSlope (⊤ : (skew E).Saturated).1 = (skew E).deg / _ from rfl,
      deg_plane, zero_div] at le
    exact pos.not_ge le

/-- Lemma 23.2: a lattice of rank two and degree zero whose restriction has a proper submodule of positive slope. -/
theorem exists_positive_slope (k : ℕ) :
    ∃ (M : HermitianLattice (EN (k + 1)) (Fin 2)) (M' : HermitianLattice (EN k) (Fin 4)) (Y : M'.Saturated),
    Tower.IsRes (planeBasis (towerBasis k)) M M' ∧ M.rank = 2 ∧ M.deg = 0 ∧ Y ≠ ⊥ ∧ Y ≠ ⊤ ∧
      0 < M'.metric.submoduleSlope Y.1 := by
  set β := planeBasis (towerBasis k)
  obtain ⟨rank, pos⟩ := mu_line_pos (M := (skew _).res β) ((equivFun_mem_resMod β).2 mem_skew) (by simp) fun v => by
    simp only [Metric.squaredNormAt_eq_bilinearAt, HermitianLattice.res_h, Metric.bil_res]
    simp only [← Metric.squaredNormAt_eq_bilinearAt, sqAt_skew, Finset.sum_const, Place.card_above, finrank_tower]
    norm_num
  refine ⟨skew _, _, _, ⟨fun _ => equivFun_mem_resMod β, _, plane_over _ _, (plane_over _ _).res β⟩, rk_plane _ _,
    deg_plane _ _, fun e => ?_, fun e => ?_, pos⟩
  · exact rank.trans_ne one_ne_zero (moduleRank_eq_zero_iff.2 (congrArg Subtype.val e))
  · have full : ((skew _).res β).rank = 2 * 2 := ((skew _).rk_res β (finrank_tower k)).trans (by rw [rk_plane])
    rw [e] at rank
    exact absurd (rank.symm.trans full) (by norm_num)

open Descent in
/-- Proposition 22.8 and Lemma 22.9: objects as in Definition 22.7 of rank one, without a line of positive degree. -/
theorem exists_pair (k : ℕ) : ∃ (d : Descent.Pair k (Fin 1)) (M : HermitianLattice (EN k) (Fin 1))
    (H : Metric (EN k) (Fin 1)), d.Valid M ∧ M.Full ∧ d.NoLine M 1 H := by
  have two (v : Place (EN k)) : (diagonal fun _ : Fin 1 => (2 : ℝ)).PosDef := .diagonal fun _ => two_pos
  have scalar {c : EN k} (pos : ∀ v : Place (EN k), 0 < v c) : TotPos (c • (1 : Matrix (Fin 1) (Fin 1) (EN k))) :=
    fun v => by
      rw [smul_one_eq_diagonal, diagonal_map (map_zero v)]
      exact PosDef.diagonal fun _ => pos v
  let d : Descent.Pair k (Fin 1) := ⟨0, 1, 1, 2, (2 ^ 7 * 2 ^ k : EN k) • 1⟩
  have K_eq : d.K = (1 : EN k) • 1 := by ext i j; simp [d, Descent.Pair.K, Subsingleton.elim i j]
  have uu_eq : d.uu = 2 ^ 7 * 2 ^ k := by
    simp [d, Descent.Pair.uu, axisVal, axis, dotProduct, mulVec, inv_subsingleton, -_root_.mul_inv_rev]
  refine ⟨d, .free (.ofReal _ two), .ofReal _ two,
    { q_symm := isSymm_zero
      q_val _ _ _ _ := by simpa [d] using isIntegral_zero
      χ_mem x hx := by simpa [d, dotProduct] using mem_free.1 hx 0
      χ_ne := one_ne_zero
      one_le_kk := le_rfl
      K_pos := K_eq ▸ scalar (by simp)
      r_pow := ⟨1, by simp [d]⟩
      two_le_r := le_rfl
      Φ'_pos := scalar fun v => by simp [map_ofNat]
      trace_le := ?_
      uu_le v := ?_ }, inferInstance, one_pos, by simp [d], fun v => ?_, fun Y rank => ?_⟩
  · simp [K_eq, d, trace, inv_subsingleton, card_place, finrank_EN, map_ofNat]
  · simp [uu_eq, map_ofNat]
  · ext i j
    simp [d, Metric.ofReal, vecMulVec_apply, Subsingleton.elim i j]
  · rw [HermitianLattice.Saturated.eq_of_le_of_rk_le (a := Y) le_top
      ((HermitianLattice.free (.ofReal _ two)).rk_fin.trans rank.symm).le]
    refine (HermitianLattice.deg_free _).trans_le ?_
    simp [div_nonpos_iff, log_nonneg]

section Square

open Square Shape

variable {δ g m : ℕ}

omit [NumberField E] in
/-- Theorem 21.2 (c): the highest weight vector meets the hypothesis. -/
theorem exists_pure_vector (ν : Shape δ) : ∃ y ∈ V ν E, y ≠ 0 ∧ tensorOfTwo y y ∈ Vsq ν E :=
  have flag : IsFlagTensor ν.len (hw ν E) := ⟨1, 1, isUnit_one, by simp [wordVal_eq_mulVec_hw, wordMat_one]⟩
  ⟨hw ν E, hw_mem_V, fun e => by simpa [hw] using congrFun e (top ν),
    Vsq_eq_span.ge (Submodule.subset_span ⟨_, flag, rfl⟩)⟩

/-- Lemma 21.9 and Proposition 21.13: the maps `R_α` of Theorem 21.2 meet all hypotheses, with the numbers `ε_α` of
Definition 21.10. -/
theorem exists_projections (hg : g ∈ Set.Ioo 0 δ) (hm : 0 < m) (U : LatData E (Fin δ)) :
    ∃ (ϖ : Alpha hg m → _) (ε : Shape δ → ℝ), Square.IsProj U Alpha.R ϖ ∧
    (∀ α ∈ Aset δ g m, Near (ε α) (epsBound δ g m α)) ∧
    (∀ α : Alpha hg m, nucNorm (sigmaOf ℂ α.R) * dimV α.nu / dimV (m • ω δ g) ≤ ε α.sh) ∧
    ∀ α : Alpha hg m, α.R.submatrix id Prod.swap = α.R ∨ α.R.submatrix id Prod.swap = -α.R := by
  obtain ⟨ϖ, hϖ⟩ := exists_isProj U (Alpha.R (hg := hg) (m := m))
  obtain ⟨ε, hε⟩ := exists_isEps (g := g) (Nat.le_trans (Nat.succ_le_succ hg.1) hg.2) hm
  exact ⟨ϖ, ε, hϖ, hε, nucNorm_le_eps hg hm hε, fun α => (em _).imp α.R_swap_even α.R_swap_odd⟩

end Square

open Shape Square in
/-- Lemma D.1 (d): a nonzero vector of the span of a line `(∧^g W)^(⊗ m)`, for every lattice. -/
theorem exists_line_vector {k δ g m : ℕ} (hg : g ∈ Set.Ioo 0 δ) (hm : 1 ≤ m) (U : LatData (EN k) (Fin δ)) :
    ∃ (S : Submodule (EN k) (Fin δ → EN k)) (y : SST (m • ω δ g) → EN k),
      moduleRank (U.lat.intersection S) = g ∧ y ≠ 0 ∧
      yM _ _ *ᵥ y ∈
        Submodule.span (EN k) (wordMod (m • ω δ g).len fun _ => U.lat.intersection S : Set (Tab _ → EN k)) := by
  obtain ⟨y, ne, flag⟩ := exists_isFlagSS (F := EN k) (m • ω δ g)
  obtain ⟨W, -, -, rank, -, -, -, line⟩ := exists_line_eq hg hm U.lat
    (fun e => ne (yMat_injective (e.trans (mulVec_zero _).symm)))
    (Vsq_eq_span.ge (Submodule.subset_span ⟨_, isFlagSS_iff.1 flag, rfl⟩))
  have cut : U.lat.intersection W.span = W.1 := congrArg Subtype.val W.saturatedCut_span
  refine ⟨W.span, y, cut ▸ rank, ne, ?_⟩
  rw [cut, show (wordMod (m • ω δ g).len fun _ => W.1) = _ from line.symm]
  exact (HermitianLattice.span_intersection _ _).ge
    ⟨(span_weylLattice (U := U.lat)).ge (yMat_mulVec_mem y), Submodule.mem_span_singleton_self _⟩

attribute [local instance] Part3.Space.f𝒜 Part3.Space.fκ Part3.Space.dκ in
/-- Lemmas 19.5 and D.3: the first square-root step for a lattice of rank one is such a situation. -/
theorem exists_space {k : ℕ} (L : LatData (EN (k + 1)) (Fin 1)) :
    ∃ (X : Part3.Space (k + 1)) (a : _) (ρ : _) (m : ℝ), Nonempty X.𝒜 ∧ X.C.Given a ρ .univ m :=
  have start := L.rankOneInv_zero
  ⟨{ ι := Fin 1, 𝒜 := Unit, κ _ := Fin 1, M := _, T := _, over := LatData.over _, C := _,
      valid := start.valid k.succ_pos },
    _, _, _, ⟨()⟩, start.given _⟩

/-- After Definition D.2, `e^(Ω_sum)`: the list `0, U` describes a set with both ends. -/
theorem ends_mem_chainOf {k δ : ℕ} (U : LatData (EN k) (Fin δ)) :
    ⊥ ∈ Approx.chainOf U.lat.saturatedCut [⊥, ⊤] ∧ ⊤ ∈ Approx.chainOf U.lat.saturatedCut [⊥, ⊤] := by
  simp [Approx.chainOf, HermitianLattice.saturatedCut_bot, HermitianLattice.saturatedCut_top]

end QL.Consistency
