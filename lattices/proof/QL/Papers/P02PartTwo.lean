/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P02
public import QLStatement.Base.Model.Access
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Math.Ring
public import QLStatement.Base.Registers.Residues
import QL.P02.PartTwo.ThmB
import QL.P02.Side.Shortest
import QL.P02.PartTwo.Text
import QL.P02.Haar.Compare
import QL.P02.Probe.Law
import QL.Papers.NonAdaptive
import QL.Lattice.Haar.Siegel
public import PaperDetails.Common.Mixtures
public import QLStatement.Base.Lattice.Basic

/-! # Paper 2, Part 2: the statements of `PaperDefs/P02` and `PaperDetails/P02` -/

public section

namespace QL.P02

open Haar (columnLattice)
open Common End Rand Matrix Real Crypto

/-! ## The reductions -/

private theorem sivpFromRandomLattices {n₀ C n : ℕ} {P : PolyOracleProgram} {c g δ : ℚ} (h : SivpFromHsvp n₀ P C c)
    (hc : 0 ≤ c) (hn : n₀ ≤ n) (hg : 0 < g) (le : c * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) :
    SivpFromRandomLattices C P n g δ := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨finds, blind, untold, follows⟩ := h n hn g δ hg le le'
  have pos : (0 : ℚ) ≤ C * n ^ 2 / δ := div_nonneg (by positivity) (le_trans (by positivity) le)
  refine ⟨fun 𝒪 success => ⟨untold, fun B hB => ((finds B hB).1 𝒪 success).mono (fun _ => le_rfl)
    (fun _ => id) le_top fun _ => id⟩, fun B hB => (follows B hB).1,
    fun B hB => ⟨(blind B hB).ignoresAnswers, (finds B hB).2.2.mono (fun _ => le_rfl) fun l h => ?_⟩⟩
  exact (Nat.le_floor_iff pos).1 (mod_cast h.1)

/-- The output of `P'` has the law of a shortest vector of the output of `P`. -/
private def PicksShortest (P P' : PolyOracleProgram) : Prop := ∀ n ≥ 2, ∀ γ : ℚ, 1 ≤ γ →
  ∀ (𝒪 : RandomFunction (RatMatrix n n) fun _ => Fin n → RatVector n) (B : RatMatrix n n), HasIndependentColumns B →
    ∃ μ : PMF (Option (Fin n → RatVector n)), P.Runs 0 (γ, B) 𝒪.spec ⊤ ⊤ (· = μ) ∧
      P'.Runs 0 (γ, B) 𝒪.spec ⊤ ⊤ (· = μ.map (·.bind fun v => shortest (.ofFn v)))

private theorem picksShortest {P P' : PolyOracleProgram} (same : CarriesSame P) (svp : CarriesSvp P') :
    PicksShortest P P' := by
  intro n hn γ hγ 𝒪 B hB
  have vectors := same n γ B hγ hB
  have vector := svp n γ B hγ hB
  unfold orElse at vectors vector
  split_ifs at vectors vector with small
  · refine ⟨_, vectors.law fun _ hν => hν.eq_of_dist (.pure _), vector.law fun _ hν => ?_⟩
    rw [hν.eq_of_dist (.pure _), PMF.pure_map, Option.bind_some, shortest_exactSMP (one_le_two.trans hn)]
  · obtain ⟨μ, dist⟩ := exists_dist_sameText (not_lt.1 small) hγ hB 𝒪
    exact ⟨μ, vectors.law fun _ hν => hν.eq_of_dist dist, vector.law fun _ hν => hν.eq_of_dist (dist.map_step _)⟩

/-- The programs of Theorem B, with the one that returns a shortest vector. -/
private theorem exists_programsB : ∃ P₁ P₂ P₂' P₃ : PolyOracleProgram,
    TheoremB 2 P₁ cAll P₂ P₃ ∧ SvpFromSivp 2 P₂' cB ∧ PicksShortest P₂ P₂' :=
  have ⟨s, ⟨_, partA, _, partC⟩, _⟩ := exists_theoremB
  have ⟨t, same⟩ := exists_carriesSame
  have ⟨t', svp⟩ := exists_carriesSvp
  ⟨s.1.oalg, t.oalg, t'.oalg, s.2.2.oalg,
    ⟨partA, same.minimaFromSivp rfl 2 le_rfl _ (le_trans (by decide) fit_cAll.le), partC⟩,
    svp.svpFromSivp rfl 2 le_rfl, picksShortest same svp⟩

private theorem preservesDimension {P₁ P₂ P₂' P₃ : PolyOracleProgram} (h : TheoremB 2 P₁ cAll P₂ P₃)
    (shortest : SvpFromSivp 2 P₂' cB) (picks : PicksShortest P₂ P₂') : PreservesDimension cAll P₁ P₂ P₂' P₃ := by
  obtain ⟨sivp, ⟨_, _, _, same⟩, _, _, _, hermite⟩ := h
  obtain ⟨_, _, _, shortest⟩ := shortest
  refine fun n hn g γ δ hg hγ le le' =>
    ⟨sivpFromRandomLattices sivp zero_le_four hn hg le le', fun 𝒪 solves => ⟨?_, ?_⟩, picks n hn γ hγ, ?_⟩
  · obtain ⟨⟨-, finds⟩, untold, -⟩ := same n hn γ hγ
    exact ⟨untold, fun B hB => ((finds B hB).1 𝒪 solves).mono (fun _ => le_rfl) (fun _ => id) le_rfl
      fun μ h => h.trans (μ.pr_mono fun _ ⟨v, e, sol⟩ => ⟨v, e, sol.1⟩)⟩
  · obtain ⟨⟨-, finds⟩, untold, -⟩ := shortest n hn γ hγ
    refine ⟨untold, fun B hB => ((finds B hB).1 𝒪 solves).mono (fun _ => le_rfl) (fun _ => id) le_rfl
      fun μ h => h.trans ((sub_SVP ?_).wins_le hB μ)⟩
    gcongr
    exact Nat.le_add_right ..
  · obtain ⟨finds, untold, follows⟩ := hermite n hn g δ hg le le'
    exact ⟨fun 𝒪 success => ⟨untold, fun B hB => (finds B hB).1 𝒪 success⟩,
      fun B hB => (follows B hB).1⟩

theorem theorem_B_detailed : Theorem_B_detailed :=
  have ⟨P₁, P₂, P₂', P₃, thmB, shortest, picks⟩ := exists_programsB
  ⟨cAll, P₁, P₂, P₂', P₃, preservesDimension thmB shortest picks⟩

theorem theorem_B : Theorem_B :=
  have ⟨C, P₁, P₂, P₂', P₃, h⟩ := theorem_B_detailed
  ⟨C, P₁, P₂, P₂', P₃, fun n hn g γ δ hg hγ le le' =>
    have ⟨⟨sivp, _, queries⟩, partB, _, partC, _⟩ := h n hn g γ δ hg hγ le le'
    have solver := (total_SIVP (n := n) (d := n) (γ := γ) (mod_cast hγ)).exists_orc (p := 2 / 3)
    ⟨⟨fun 𝒪 success B hB => { (sivp 𝒪 success).2 B hB with
        calls := (queries B hB).2.mono (fun _ => Set.subset_univ _) fun _ few =>
          ⟨Nat.cast_le.2 (Nat.le_floor few), fun _ _ => trivial⟩ }, fun B hB => (queries B hB).1⟩,
      ⟨⟨solver, fun 𝒪 solves => (partB 𝒪 solves).1.2⟩, solver, fun 𝒪 solves => (partB 𝒪 solves).2.2⟩,
      fun 𝒪 success => (partC 𝒪 success).2⟩⟩

theorem abstract_random_lattices_detailed : Abstract_random_lattices_detailed := by
  obtain ⟨s₁, -, _, _, sivp⟩ := exists_sivpFromPrimal
  obtain ⟨s₂, -, _, _, _, svp⟩ := exists_svpFromHsvp
  refine ⟨cAll, s₁.oalg, s₂.oalg, fun n hn g δ hg le le' 𝒪 success => ⟨?_, ?_⟩⟩
  · obtain ⟨finds, untold, -⟩ := sivp n hn g δ hg (le_trans (by gcongr; norm_num) le) le'
    exact ⟨untold, fun B hB => (finds B hB).1 𝒪 success⟩
  · obtain ⟨finds, untold, -⟩ := svp n hn g δ hg le le'
    exact ⟨untold, fun B hB => (finds B hB).1 𝒪 success⟩

theorem abstract_random_lattices : Abstract_random_lattices :=
  have ⟨C, P₁, P₂, h⟩ := abstract_random_lattices_detailed
  ⟨C, P₁, P₂, fun n hn g δ hg le le' 𝒪 success => (h n hn g δ hg le le' 𝒪 success).imp And.right And.right⟩

theorem remark_B_converse : Remark_B_converse :=
  ⟨nZero, 11, fun n hn => (partialConverse n hn).trans
    (PMF.pr_mono _ fun _ short γ hγ => short γ (zero_le_one.trans hγ))⟩

private theorem reducesToRandomSIVP {P : PolyOracleProgram} {C : ℕ} (h : SelfReduction 2 P cB) (le : cB ≤ C) :
    ReducesToRandomSIVP C P := by
  obtain ⟨_, _, h⟩ := h
  intro n hn γ δ hγ δ₀ δ₁ 𝒪 success
  obtain ⟨finds, untold, -⟩ := h n hn γ δ hγ δ₀ δ₁
  refine ⟨untold, fun B hB => ((finds B hB).1 𝒪 success).imp
    fun μ h => h.trans ((sub_SIVP ?_).wins_le hB μ)⟩
  gcongr

theorem theorem_B_stateful : Theorem_B_stateful := by
  obtain ⟨P₁, P₂, P₂', P₃, thmB, shortest, picks⟩ := exists_programsB
  obtain ⟨s, self⟩ := exists_selfReduction
  refine ⟨cAll, P₁, P₂, P₂', P₃, s.oalg, preservesDimension thmB shortest picks,
    reducesToRandomSIVP (self 2 le_rfl) (Nat.le_add_right ..), fun n hn g γ δ hg hγ le le' => ?_⟩
  obtain ⟨⟨_, _, sivp⟩, ⟨_, _, _, same⟩, _, _, _, hermite⟩ := thmB
  obtain ⟨_, _, self⟩ := self 2 le_rfl
  obtain ⟨_, _, _, shortest⟩ := shortest
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨finds, -, untold, follows⟩ := sivp n hn g δ hg le le'
    exact ⟨untold, fun B hB => ⟨(follows B hB).1, (finds B hB).2.1⟩⟩
  · obtain ⟨⟨-, finds⟩, untold, follows⟩ := same n hn γ hγ
    exact ⟨untold, fun B hB => ⟨(follows B hB).1, fun κ input gives K hK => ((finds B hB).2.1 κ input gives K hK).imp
      fun μ h => ⟨h.1.trans (μ.pr_mono fun _ ⟨v, e, sol⟩ => ⟨v, e, sol.1⟩), h.2⟩⟩⟩
  · obtain ⟨⟨-, finds⟩, untold, follows⟩ := shortest n hn γ hγ
    refine ⟨untold, fun B hB => ⟨(follows B hB).1, fun κ input gives K hK => ((finds B hB).2.1 κ input gives K hK).imp
      fun μ h => ⟨h.1.trans ((sub_SVP ?_).wins_le hB μ), h.2⟩⟩⟩
    gcongr
    exact Nat.le_add_right ..
  · obtain ⟨finds, untold, follows⟩ := hermite n hn g δ hg le le'
    exact ⟨untold, fun B hB => ⟨(follows B hB).1, (finds B hB).2.1⟩⟩
  · obtain ⟨finds, untold, follows⟩ := self n hn γ δ hγ le le'
    refine ⟨untold, fun B hB => ⟨(follows B hB).1, fun κ input gives K hK => ((finds B hB).2.1 κ input gives K hK).imp
      fun μ h => ⟨h.1.trans ((sub_SIVP ?_).wins_le hB μ), h.2⟩⟩⟩
    gcongr
    exact Nat.le_add_right ..

/-- The class of oracles in `SolvesInEveryState` is met by each member of `𝒮`. -/
example {J : Type} {O : J → Type} [Enc J] [∀ x, Enc (O x)] [Enc.Injective J] [∀ x, Enc.Injective (O x)]
    {𝒮 : Set (RandomFunction J O)} {𝒪} (mem : 𝒪 ∈ 𝒮) (W : ℕ) : ∃ K : AnswerLaw W,
      ObeysIn K 𝒮 ∧ ∀ t t', t.base.log = t'.base.log → K t = K t' := by
  obtain ⟨K, obeys⟩ := RandomFunction.exists_obeys 𝒪 W
  refine ⟨fun _ => K [], fun _ => ⟨𝒪, mem, fun _ _ q x query y fits => ?_⟩, fun _ _ _ => rfl⟩
  obtain ⟨_, rfl, law⟩ := obeys [] q x query
  exact law y fits

theorem proposition_16_1 : Proposition_16_1 :=
  have ⟨s, _, _, h⟩ := exists_theoremB
  ⟨cAll, s.1.oalg, fun _ hn _ _ => sivpFromRandomLattices h zero_le_two hn⟩

theorem corollary_16_4_detailed : Corollary_16_4_detailed :=
  have ⟨s, h⟩ := exists_selfReduction
  ⟨cB, s.oalg, reducesToRandomSIVP (h 2 le_rfl) le_rfl⟩

theorem corollary_16_4 : Corollary_16_4 :=
  have ⟨C, P, h⟩ := corollary_16_4_detailed
  ⟨C, P, fun n hn γ δ hγ le le' 𝒪 success => (h n hn γ δ hγ le le' 𝒪 success).2⟩

theorem theorem_17_2_detailed : Theorem_17_2_detailed := by
  obtain ⟨s, h⟩ := exists_filtrationFromPairs
  obtain ⟨_, _, _, h⟩ := h 2 le_rfl
  refine ⟨cPair, s.oalg, fun n hn g g' δ hg hg' le le' => ?_⟩
  obtain ⟨finds, untold, follows⟩ := h n hn g g' δ hg hg' le le'
  exact ⟨fun B hB => (follows B hB).1, fun 𝒪 success => ⟨untold, fun B hB =>
    ((finds B hB).1 𝒪 success).mono (fun _ => le_rfl) (fun _ => id) le_rfl
      fun μ h => h.trans (μ.pr_mono fun _ ⟨v, e, smooth, minima⟩ => ⟨v, e, minima, smooth⟩)⟩⟩

theorem theorem_17_2 : Theorem_17_2 :=
  have ⟨C, P, h⟩ := theorem_17_2_detailed
  ⟨C, P, fun n hn g g' δ hg hg' le le' 𝒪 success => ((h n hn g g' δ hg hg' le le').2 𝒪 success).2⟩

theorem corollary_17_5_stateful : Corollary_17_5_stateful := by
  obtain ⟨κ, good⟩ := Five.exists_bounds
  obtain ⟨s, closest⟩ := Five.exists_cvpFromSivp good
  obtain ⟨R, five⟩ := Five.exists_fiveProblems good
  obtain ⟨_, _, _, _, closest⟩ := closest 2 le_rfl
  obtain ⟨_, _, _, _, five⟩ := five 2 one_le_two
  refine ⟨⟨2 ^ 71, s.oalg, fun n hn γ hγ => ?_⟩, 1000, fun i j =>
    ⟨(Five.raises i j).toNat, Bool.toNat_le _, (R i j).oalg, fun n hn γ hγ => ?_⟩⟩
  · obtain ⟨⟨⟨𝒪, solves⟩, finds⟩, -⟩ := closest n hn γ hγ
    exact ⟨⟨⟨𝒪, solves⟩, fun 𝒪 solves x hx => (finds x hx).1 𝒪 solves⟩,
      fun x hx => ⟨((finds x hx).1 𝒪 solves).halts, (finds x hx).2.1⟩⟩
  · obtain ⟨⟨⟨𝒪, solves⟩, finds⟩, -⟩ := five i j n hn γ hγ
    exact ⟨⟨⟨𝒪, solves⟩, fun 𝒪 solves x hx => (finds x hx).1 𝒪 solves⟩,
      fun x hx => ⟨((finds x hx).1 𝒪 solves).halts, (finds x hx).2.1⟩⟩

theorem corollary_17_5 : Corollary_17_5 :=
  have ⟨⟨C, P, closest⟩, e, five⟩ := corollary_17_5_stateful
  ⟨⟨C, P, fun n hn γ hγ => (closest n hn γ hγ).1⟩, e, fun i j =>
    have ⟨d, le, R, reduces⟩ := five i j
    ⟨d, le, R, fun n hn γ hγ => (reduces n hn γ hγ).1⟩⟩

/-! ## Haar-random lattices -/

private theorem mapsOnto_iff {n : ℕ} {T : RMat n} {Y : Lats n} {Λ} :
    MapsOnto T Y Λ ↔ 0 < Y.1 ∧ Λ = linearImage (Matrix.lin T) Y.lat := by
  have image (Z : Haar.SL n) : columnLattice (T * Y.1 ^ (n : ℝ)⁻¹ • Z.1) =
      linearImage (Matrix.lin T) (Lats.lat ((Y.1, QuotientGroup.mk Z) : Lats n)) := by
    rw [lat_mk, ← Euclid.latM_mul]
    rfl
  refine and_congr_right fun _ => ⟨fun ⟨Z, point, e⟩ => ?_, fun e => ⟨Y.2.out, (Quotient.out_eq _).symm, ?_⟩⟩
  · rw [e, image, ← point]
  · rw [e, image, QuotientGroup.out_eq']

private theorem isPerturbedHaar {n : ℕ} {ν : PMF (RatMatrix n n)} : Perturbed ν → IsPerturbedHaar ν :=
  fun ⟨joint, _, ⟨τ, μ, _, _, hμ, first⟩, good, last⟩ => ⟨τ, μ, joint, hμ, first, last,
    good.mono fun _ ⟨det, near, basis, e⟩ => ⟨det, near, basis, mapsOnto_iff.2 ⟨one_half_pos.trans det.1, e⟩⟩⟩

open MeasureTheory in
/-- The measures in `IsPerturbedHaar` are probability measures. -/
example {n : ℕ} {ν : PMF (RatMatrix n n)} {τ : Measure ℝ} {μ} (haar : Haar.IsHaarRandom μ)
    {joint : Measure ((ℝ × Haar.LatticeSpace n) × Matrix (Fin n) (Fin n) ℝ × RatMatrix n n)}
    (first : joint.fst = τ.prod μ) (last : joint.snd.snd = ν.toMeasure) :
    IsProbabilityMeasure joint ∧ IsProbabilityMeasure τ := by
  have := haar.isProbability
  have whole : joint .univ = 1 := by rw [← Measure.snd_univ, ← Measure.snd_univ, last, measure_univ]
  refine ⟨⟨whole⟩, ⟨?_⟩⟩
  rwa [← Measure.fst_univ, first, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := μ), mul_one] at whole

theorem corollary_16_6_detailed : Corollary_16_6_detailed := by
  obtain ⟨s, h⟩ := exists_sivpFromHaar
  obtain ⟨_, _, h⟩ := h 2 le_rfl
  refine ⟨cB, s.oalg, fun n hn g δ hg le le' => ?_⟩
  obtain ⟨finds, untold, follows⟩ := h n hn g δ hg le le'
  exact ⟨fun B hB => (follows B hB).1, fun 𝒪 success =>
    ⟨untold, fun B hB => (finds B hB).1 𝒪 fun ν h => success ν (isPerturbedHaar h)⟩⟩

theorem corollary_16_6 : Corollary_16_6 :=
  have ⟨C, P, h⟩ := corollary_16_6_detailed
  ⟨C, P, fun n hn g δ hg le le' 𝒪 success => ((h n hn g δ hg le le').2 𝒪 success).2⟩

private theorem gaussianDensity_eq {n : ℕ} (r : ℝ) (U : RMat n) :
    gaussianDensity r U = r⁻¹ ^ n ^ 2 * gaussianWeight r (ofMat (U - 1)) := by
  rw [gaussianDensity, gaussianWeight, norm_ofMat, frob_sq, mul_div_assoc]

theorem proposition_13_5 : Proposition_13_5 := by
  refine ⟨nZero, fun n hn => ⟨existsUnique_of_exists_of_unique (Haar.exists_isHaarRandom n) fun _ _ h h' => h.unique h',
    fun shape haar => ?_⟩⟩
  obtain ⟨-, -, far, close⟩ := haarComparison n hn shape haar
  have prob := haar.isProbability
  have noise : ((Haar.lebesgue n).withDensity fun T => .ofReal (gaussianDensity (2⁻¹ ^ (6 * n)) T)) =
      noiseMeasure n := by
    simp only [gaussianDensity_eq]
    rfl
  have omega : ((MeasureTheory.volume.restrict (Set.Ioi 0)).withDensity
      fun τ => .ofReal (tent τ / (τ * log 2))).prod shape = omegaMeasure shape := by
    have first := (omegaMeasure_spec haar).2
    rw [omegaMeasure_eq_prod, MeasureTheory.Measure.fst_prod] at first
    rw [omegaMeasure_eq_prod, first]
  dsimp only
  rw [noise, omega, randomLattice_eq]
  obtain ⟨point, h⟩ := exists_pt (one_le_of_large hn)
  refine ⟨far, point, fun Λ full => mapsOnto_iff.2 ((h Λ full).imp_right fun e => ?_), ?_⟩
  · simpa [linearImage] using e.symm
  rw [← PMF.mix, PMF.mix_map]
  have close := close point h
  simp only [lat_eq_latM, ← Euclid.latM_smul, ← Euclid.latM_mul] at close
  exact close

/-! ## The query procedure -/

section
variable {n : ℕ} {B : RatMatrix n n} {s : ℚ}

private theorem gramSchmidtNorm_eq (B : QMat n) : gramSchmidtNorm B = gsOf B := by
  rw [gsOf, fam_cols, Euclid.maxGramSchmidtNorm_comp_cast]
  rfl

open Classical in
private theorem gaussianColumns_eq (hB : B.det ≠ 0) {t : ℝ} (ht : 0 < t) (C : RMat n) :
    gaussianColumns B t C = colsLaw B t C := by
  have mass := rhoCoset_pos (colLat_full (full_ratLat hB)).1 ht (-ofMat C)
  have law (U : QMat n) : (if ∀ j, toSpace (U.col j) ∈ Common.latticeOf B then
      ENNReal.ofReal (exp (-π * (∑ i, ∑ j, (U i j - C i j) ^ 2) / t ^ 2)) else 0) =
        .ofReal (rhoCoset t (colLat (Common.latticeOf B)) (-ofMat C)) * colsLaw B t C U := by
    rw [← ENNReal.ofReal_toReal ((colsLaw B t C).apply_ne_top U), ← ENNReal.ofReal_mul mass.le, ← PMF.real,
      colsLaw_real hB ht, mul_div_cancel₀ _ mass.ne', Set.indicator_apply, SetLike.mem_coe, toMS_mem_colLat,
      lat_eq_latM U, Euclid.latM_le, toMS, ← ofMat_sub, gaussianWeight, norm_ofMat, frob_sq, mul_div_assoc,
      apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
    congr
  have pos : ENNReal.ofReal (rhoCoset t (colLat (Common.latticeOf B)) (-ofMat C)) ≠ 0 := by simpa using mass
  ext U
  rw [gaussianColumns, funext law, PMF.weighted_apply (by simpa [ENNReal.tsum_mul_left] using mass)
    (by simp [ENNReal.tsum_mul_left]), ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one, mul_right_comm,
    ENNReal.mul_inv_cancel pos ENNReal.ofReal_ne_top, one_mul]

/-- The law of the columns depends on the lattice only. -/
private theorem colsLaw_congr {B' : QMat n} (hB : B.det ≠ 0) (hB' : B'.det ≠ 0) {t : ℝ} (ht : 0 < t)
    (same : Common.latticeOf B = Common.latticeOf B') {C : RMat n} : colsLaw B t C = colsLaw B' t C := by
  rw [← gaussianColumns_eq hB ht, ← gaussianColumns_eq hB' ht, gaussianColumns, gaussianColumns, same]

private theorem sparsification_eq (m₀ : ℚ) : sparsification m₀ = sparsify (exact n) m₀ := by
  simp only [sparsification, sparsify, firstEntry, exact_step, exact_draw, exact_failIf, pure_bind]
  refine bind_congr fun z => ?_
  split_ifs
  · rw [pure_bind]
    rfl
  · rw [bind_assoc]
    refine bind_congr fun j => ?_
    rw [bind_assoc]
    refine bind_congr fun kept => ?_
    rw [pure_bind]
    cases kept
    · rfl
    · exact (PMF.bind_map _ _ fun H => pure (some H)).symm

theorem remark_14_3 : Remark_14_3 := by
  refine ⟨nZero, fun n hn => ?_⟩
  obtain ⟨success, often, law⟩ := sampleWn_real hn
  have constant : weightConstant n = cW n := rfl
  have sample : rejectionSampling n = sampleWn (exact n) := by
    simp only [rejectionSampling, sparsification_eq, sampleWn, exact_draw]
    exact bind_congr fun | none | some _ => rfl
  rw [constant, sample]
  refine ⟨success, often, fun H => ?_⟩
  rw [← success, law, randomLattice_eq]
  exact (PMF.real_map_of_injective _ (Matrix.map_injective Int.cast_injective) H).symm

private theorem inRange_iff {H : IMat n} :
    (H.det : ℝ) ∈ Set.Ioo (dilation n ^ n / 2 : ℝ) (2 * dilation n ^ n) ↔ InRange H := by
  rw [Set.mem_Ioo, div_lt_iff₀' two_pos]
  exact ⟨fun h => ⟨mod_cast h.1, mod_cast h.2⟩, fun h => ⟨mod_cast h.1, mod_cast h.2⟩⟩

private theorem isEligible_iff {H : IMat n} : IsEligible redOf H ↔ Eligible H := by
  simp only [IsEligible, inRange_iff, gramSchmidtNorm_eq]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.hnf, h.range, h.primal, h.dual⟩⟩

open Classical in
/-- Steps 3 and 4, given `U₁` and the reduced basis `B'`. -/
private noncomputable def fromBasis (s : ℚ) (U₁ B' : QMat n) : PMF (Option (QMat n × IMat n)) :=
  if (sZero n s : ℝ) * dilation n < 4 * n * gsOf B' then pure none else do
    let V ← gaussianColumns ((dilation n : ℚ)⁻¹ • B') (sZero n s) (matR U₁)
    if V.det = 0 then pure none else do
      let kept ← PMF.bernoulliReal (tent (|(Rand.coords ((dilation n : ℚ)⁻¹ • B') V).det| / dilation n ^ n : ℚ))
      pure (if kept then some (V, Rand.coords ((dilation n : ℚ)⁻¹ • B') V) else none)

private theorem queryLaw_eq (reduce : RatMatrix n n → RatMatrix n n) (hn : 1 ≤ n) (hs : 0 < s) {σ : ℝ} (hσ : 0 < σ) :
    queryLaw reduce B s σ = (noiseLaw n s σ).bind fun U₁ => if U₁.det = 0 then pure none else
      sparsify (exact n) (|U₁.det| / |B.det|) >>= orFail fun H => fromBasis s U₁ (reduce (B * ratM H)) := by
  have width : σ / (10 * √n) = rW n * σ := by rw [rW, one_div_mul_eq_div]
  have narrow : (2⁻¹ ^ (9 * n) * s : ℝ) = sZero n s := by simp [sZero]
  simp only [queryLaw, width, narrow, sparsification_eq, gramSchmidtNorm_eq]
  rw [gaussianColumns_eq (det_grid_ne (by positivity)) (mul_pos (rW_pos hn) hσ)]
  exact bind_congr fun U₁ => if_congr .rfl rfl (bind_congr fun | none | some _ => rfl)

variable {U₁ B' V : RatMatrix n n} {N : Matrix (Fin n) (Fin n) ℤ}

private theorem of_mem_fromBasis (hs : 0 < s) (hB' : B'.det ≠ 0) (h : some (V, N) ∈ (fromBasis s U₁ B').support) :
    V.det ≠ 0 ∧ Common.latticeOf V ≤ Common.latticeOf ((dilation n : ℚ)⁻¹ • B') ∧
      N = Rand.coords ((dilation n : ℚ)⁻¹ • B') V := by
  rw [fromBasis, gaussianColumns_eq (det_smul_ne hB') (by positivity)] at h
  split_ifs at h
  · cases (PMF.mem_support_pure_iff ..).1 h
  obtain ⟨V', drawn, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  split_ifs at h with singular
  · cases (PMF.mem_support_pure_iff ..).1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_mem_keep h)
  exact ⟨singular, lat_le_of_mem_support drawn, rfl⟩

private theorem real_fromBasis (hs : 0 < s) (hB' : B'.det ≠ 0) (hV : V.det ≠ 0)
    (test : 4 * n * gsOf B' ≤ sZero n s * dilation n) :
    (fromBasis s U₁ B').real (some (V, Rand.coords ((dilation n : ℚ)⁻¹ • B') V)) =
      (colsLaw ((dilation n : ℚ)⁻¹ • B') (sZero n s) (matR U₁)).real V *
        tent (|(Rand.coords ((dilation n : ℚ)⁻¹ • B') V).det| / dilation n ^ n : ℚ) := by
  rw [fromBasis, gaussianColumns_eq (det_smul_ne hB') (by positivity), ite_eq_right test.not_gt,
    real_bind_single V fun V' _ h => ?_, ite_eq_right hV, real_keep (tent_mem _)]
  split_ifs at h
  · cases (PMF.mem_support_pure_iff ..).1 h
  · exact (Prod.mk.inj (eq_of_mem_keep h)).1

/-- Given `U₁`, the probability of the event does not depend on the reduced bases. -/
private theorem prob_given {reduce : RatMatrix n n → RatMatrix n n} (reduces : ∀ B, B.det ≠ 0 → Reduces (reduce B) B)
    {σ : ℝ} {H H' : IMat n} {U : RMat n} (h : Target B s σ H H' U) (hV : matR V = σ • U) :
    (if U₁.det = 0 then pure none else sparsify (exact n) (|U₁.det| / |B.det|) >>= orFail fun H'' =>
      fromBasis s U₁ (reduce (B * ratM H'')) : PMF _).prob {o | ∃ V' N, o = some (V', N) ∧ matR V' = σ • U ∧
        Common.latticeOf (ratM Nᵀ) = Common.latticeOf (ratM H)} = givenNoise B s H H' V U₁ := by
  have hB := h.det_ne
  have hs := h.pos
  have ne := h.det_ne_of_eq hV
  have basis {H''} (hH'' : IsHermiteForm H'') := det_mul_ratM_ne hB hH''.det_ne_zero
  have reduced := reduces _ (basis h.hermite)
  have hC := det_smul_ne (reduced.det_ne (basis h.hermite))
  obtain ⟨le, query⟩ := dualHnf_eq hC ne h.eligible.hnf (img_yLat_eq_iff.1 (hV ▸ h.image.trans reduced.lat.symm))
  rw [givenNoise]
  by_cases zero : U₁.det = 0
  · rw [ite_eq_left zero, ite_eq_right fun passes => passes.1 zero]
    exact PMF.pr_eq_zero fun o ho ⟨_, _, e, _⟩ => nomatch e.symm.trans ((PMF.mem_support_pure_iff ..).1 ho)
  have hm : 0 < |U₁.det| / |B.det| := by positivity
  have forced {H'' V' N} (drawn : some H'' ∈ (sparsify (exact n) (|U₁.det| / |B.det|)).support)
      (out : some (V', N) ∈ (fromBasis s U₁ (reduce (B * ratM H''))).support) (same : matR V' = σ • U)
      (asked : Common.latticeOf (ratM Nᵀ) = Common.latticeOf (ratM H)) : H'' = H' := by
    have hermite := isHermite_of_mem_support hm drawn
    have reduced' := reduces _ (basis hermite)
    have hC' := det_smul_ne (reduced'.det_ne (basis hermite))
    obtain ⟨hV', le', rfl⟩ := of_mem_fromBasis h.pos (reduced'.det_ne (basis hermite)) out
    have image := (dualHnf_spec hC' hV' le').2.2.1
    rw [dualHnf, (hnfCols_spec ((det_transpose _).trans_ne (det_coords_ne hC' hV' le'))).2.1, ← lat_ratM, asked,
      lat_ratM, ← img_yLat_eq_iff, same, h.image, reduced'.lat] at image
    exact hermite.eq_of_latM h.hermite (det_matR_ne hB)
      (by simpa only [lat_eq_latM, Matrix.map_mul, map_intCast_map] using image.symm)
  have asked : Common.latticeOf (ratM (Rand.coords ((dilation n : ℚ)⁻¹ • reduce (B * ratM H')) V)ᵀ) =
      Common.latticeOf (ratM H) := by
    rw [lat_ratM, lat_ratM, ← query, dualHnf, (hnfCols_spec ((det_transpose _).trans_ne (det_coords_ne hC ne le))).2.1]
  rw [ite_eq_right zero, PMF.pr_congr_support
    (B := {some (V, Rand.coords ((dilation n : ℚ)⁻¹ • reduce (B * ratM H')) V)})
      fun o ho => ?_,
    PMF.pr_singleton, real_orFail H' fun H'' drawn out => forced drawn out hV asked,
    real_fromBasis h.pos (reduced.det_ne (basis h.hermite)) ne (h.gs_le reduced),
    sparsify_real h.one_le (by positivity) h.hermite, ← (dualHnf_spec hC ne le).2.2.2, query,
    colsLaw_congr hC (det_smul_ne (det_redOf_ne (basis h.hermite))) (by positivity)
      (by rw [lat_smul, lat_smul, reduced.lat, lat_redOf (basis h.hermite)])]
  · simp [zero, mul_assoc]
  · refine ⟨?_, fun e => ⟨_, _, e, hV, asked⟩⟩
    rintro ⟨V', N, rfl, same, asked'⟩
    obtain ⟨_ | H'', drawn, out⟩ := (PMF.mem_support_bind_iff ..).1 ho
    · cases (PMF.mem_support_pure_iff ..).1 out
    obtain rfl := forced drawn out same asked'
    obtain rfl := Matrix.map_injective Rat.cast_injective (same.trans hV.symm)
    exact congrArg (fun N => some (V', N)) (of_mem_fromBasis h.pos (reduced.det_ne (basis h.hermite)) out).2.2

end

theorem theorem_14_4 : Theorem_14_4 := by
  refine ⟨nZero, fun n hn reduce reduces B s σ H U => ?_⟩
  intro ℒ Y Γ hB hs hσ ⟨hermite, range, _, short⟩ maps near
  replace reduces (B) (hB : B.det ≠ 0) : Reduces (reduce B) B :=
    ⟨(reduces B (isBasis_iff_det.2 hB)).1, (reduces B (isBasis_iff_det.2 hB)).2⟩
  have input : ProbeInput B s σ := ⟨hn, isBasis_iff_det.1 hB, hs, hσ.1, hσ.2⟩
  have eligible : Queryable H := .of_reduces input.one_le hermite (inRange_iff.1 range)
    (reduces _ (by simpa using det_ratM_ne hermite.det_ne_zero)) (gramSchmidtNorm_eq _ ▸ short)
  have same : Y = yLat H := by
    rw [yLat, ← lat_ratM]
    rfl
  obtain ⟨V, H', hV, hH', image⟩ := exists_image input eligible near (ofMat_mem_homLat.2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact maps y (same ▸ hy)))
  have target : Target B s σ H H' U := ⟨input, eligible, near, hH', image⟩
  obtain ⟨θ, small, law⟩ := target.mean_eq hV
  refine ⟨θ, small, ?_⟩
  rw [(homLat_eq (full_yLat hermite.det_ne_zero)
    ((full_ratLat input.det_ne).smul (inv_ne_zero input.sigma_pos.ne'))).2.2.2.2] at law
  have weight : (randomLattice n).real (H.map Int.cast) = (WnZ n).real H :=
    PMF.real_map_of_injective _ (map_injective Int.cast_injective) H
  rw [same, gaussianDensity_eq, weightConstant, weight,
    queryLaw_eq reduce input.one_le hs input.sigma_pos, PMF.pr_bind]
  exact (PMF.ex_congr fun _ _ => prob_given reduces target hV).trans law

/-! ## The hypotheses can be met -/

section
variable {n : ℕ} (hn : 1000 ≤ n)

/-- Oracles for random lattices exist. -/
example {g : ℚ} (hg : 11 * √n ≤ g) : (∃ 𝒪, 1 ≤ RandomFunction.success 𝒪 (HSVP n g) (randomLattice n)) ∧
    (∃ 𝒪, 1 ≤ RandomFunction.success 𝒪 (HermiteSVPOrDual n g) (randomLattice n)) ∧
    ∃ 𝒪, 1 - 2 ^ (-1.2 * n : ℝ) ≤ RandomFunction.success 𝒪 (PrimalDualPair n g g) (randomLattice n) := by
  have root : √n ≤ g := by linarith [sqrt_nonneg (n : ℝ)]
  obtain ⟨-, primal, either, pair⟩ := oraclesExist n hn g
  exact ⟨primal root, (either root).imp fun _ h => h.1, pair hg⟩

/-- Perturbed Haar-random lattices exist. -/
example : ∃ ν : PMF (RatMatrix n n), IsPerturbedHaar ν :=
  (exists_perturbed hn).imp fun _ ⟨_, h, _⟩ => isPerturbedHaar h

/-- The LLL algorithm is a map as in Theorem 14.4. -/
example : ∀ B : RatMatrix n n, HasIndependentColumns B → Common.latticeOf (redOf B) = Common.latticeOf B ∧
    Euclid.IsSiegelReduced fun j => toSpace ((redOf B).col j) :=
  fun _ hB => ⟨lat_redOf (isBasis_iff_det.1 hB), isRed_redOf (isBasis_iff_det.1 hB)⟩

/-- Eligible lattices exist. -/
example : ∃ H : Matrix (Fin n) (Fin n) ℤ, IsEligible redOf H := by
  by_contra! none
  have zero : (WnZ n).prob {H | Typical H} = 0 :=
    PMF.pr_eq_zero fun H _ typical => none H (isEligible_iff.2 (Typical.eligible hn typical).1)
  exact (zero ▸ le_pr_typical hn).not_gt
    (sub_pos.2 (rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [large_real hn])))

end

end QL.P02
