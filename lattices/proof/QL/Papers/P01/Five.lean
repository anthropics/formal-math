/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.P01.Conjectures
public import QLStatement.P01.Abstract
public import QL.P01.SharpEnds.Close
import QL.P01.Claims.SharpFirst
import QL.P01.Exchange.First
import QL.Papers.P01.Pairs
import QL.Papers.P01.Runs
import QL.Papers.P01.Setting
import QL.P01.Twostep.Correct
import QL.Papers.P01.Hermite

/-! # Paper 1, Part 5: from the statements on texts and programs to those of `PaperDefs.P01` -/

public section

namespace QL.P01

open Crypto Matrix Real Pair Program

variable {r : ℕ}

/-! ## Lattices -/

theorem generated_eq (s : Set (Fin r → ℤ)) : generated s = ratL (.span ℤ s) := by
  rw [ratL, Submodule.map_span]
  rfl

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G G' : Matrix ι ι ℚ} {L L' P : Submodule ℤ (ι → ℚ)}

omit [DecidableEq ι] in
theorem isIsometry_iff {g} : IsIsometry G L G' L' g ↔ Pair.IsIsometry G L G' L' g :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem twoStepGroup_eq (le : P ≤ L) : twoStepGroup G L P = Tw G L P := by
  ext h
  rw [SetLike.mem_coe, mem_Tw le, act_le_iff, act_le_iff]
  exact and_congr_left' isIsometry_iff

end

variable {G : Square r ℚ} {L : Sublattice r}

/-- A Gram-Schmidt vector is the shortest vector in its class modulo the span of the earlier vectors. -/
theorem quad_gs_le_sub {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℚ} (hG : G.PosDef) (V : Fin r → ι → ℚ)
    (i : Fin r) {u} (mem : u ∈ Submodule.span ℚ (V '' Set.Iio i)) :
    quad G (G.bilin.gramSchmidt V i) ≤ quad G (V i - u) :=
  (LinearMap.BilinForm.isGramSchmidt_gramSchmidt hG.isInner.isAnisotropic V i).le hG.isInner mem

theorem IsFullRankSet.isFrame (hG : G.PosDef) {V : Square r ℚ} {bound : ℚ} (h : IsFullRankSet G L V bound) :
    Pair.IsFrame G L V bound := (isFullRankSet_iff hG).1 h

theorem dualTwoStepGroup_eq (integral : integerVectors _ ≤ Pair.sharp G (integerVectors _)) :
    dualTwoStepGroup G = Osh G (integerVectors _) := by
  rw [dualTwoStepGroup, toBilin'_eq_bilin]
  exact twoStepGroup_eq integral

theorem isLinearIsometry_iff {G Z G' Z' : Square r} {g} : IsLinearIsometry G Z G' Z' g ↔
    g ∈ Exchange.IsomPi (ratM G) (integerVectors _) (ratM Z) (ratM G') (integerVectors _) (ratM Z') := by
  rw [IsLinearIsometry, isIsometry_iff]
  rfl

/-! ## Programs -/

section
variable {P : Prog Empty Empty} {K α α' β β' γ : Type} [Enc K] [Enc α] [Enc α'] [Enc β] [Enc β'] {x : α} {x' : α'}
  {N s : ℕ → ℝ} {ε : ℚ}

private theorem within_of_oneSided {κ w N q} {ok good : β → Prop} {ok' good' : β' → Prop}
    (h : ReturnsWithin (written κ w β) P N q (Program.OneSided ok good ε))
    (hok : ∀ y, ok y → ∃ z, ok' z ∧ enc z = enc y) (hgood : ∀ y, good y → ∃ z, good' z ∧ enc z = enc y) :
    ∃ m, Within P [κ] w N q fun probability : (BitVec m → Prop) → ℝ =>
      OneSided ok' good' ε fun S => probability fun r => ∃ z ∈ S, Says r z := by
  obtain ⟨unique, m, qubits, T, hT, halts, μ, ⟨sure, likely⟩, law⟩ := h
  have more {p} {A : β → Prop} {A' : β' → Prop} (succeeds : Succeeds A p μ)
      (imp : ∀ y, A y → ∃ z, A' z ∧ enc z = enc y) :
      p ≤ outputWeight P [κ] T w fun r : BitVec m => ∃ z ∈ {z | A' z}, Says r z :=
    (succeeds.le_outputProb unique halts law).trans (outputWeight_mono fun _ ⟨y, holds, reads⟩ =>
      have ⟨z, holds', same⟩ := imp y holds; ⟨z, holds', by rwa [Says, bitsOf, same]⟩)
  exact ⟨m, qubits, T, hT, halts, le_antisymm (outputWeight_le_one _) (more sure hok), more likely hgood⟩

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] {books : Books} {key : K}

/-- The input and the output may be renamed if the strings stay. -/
theorem returns_of_solves {t} {ok good : β → Prop} {ok' good' : β' → Prop}
    (h : Five.Solves P books key x t N s ε ok good) (input : enc x' = enc x)
    (hok : ∀ y, ok y → ∃ z, ok' z ∧ enc z = enc y)
    (hgood : ∀ y, good y → ∃ z, good' z ∧ enc z = enc y) (κ : ℕ) :
    Returns P κ x' (N (64 * κ)) (s (64 * κ)) (OneSided ok' good' ε) := fun w given =>
  within_of_oneSided (h κ w (by simpa only [Gives, bitsOf, input] using given)).2 hok hgood

theorem returns_of_solvesAs {t} {output : β → γ} {ok good : γ → Prop} {ok' good' : β → Prop}
    (h : Five.SolvesAs P books key x t output N s ε ok good) (hok : ∀ y, ok (output y) → ok' y)
    (hgood : ∀ y, good (output y) → good' y) (κ : ℕ) : Returns P κ x (N (64 * κ)) (s (64 * κ)) (OneSided ok' good' ε) :=
  fun w given => within_of_oneSided (h κ w given).2 (fun y hy => ⟨y, hok y hy, rfl⟩) fun y hy => ⟨y, hgood y hy, rfl⟩

end

theorem T_eq {C k m κ : ℕ} (hk : 1 ≤ k) : Iso.T C k m (64 * κ) = sharperTime C k m κ := by
  rw [Iso.T, ite_eq_right (by omega), sharperTime]

theorem abstract_moduleIsometries : Abstract_moduleIsometries := by
  obtain ⟨_, _, good⟩ := Sharp.exists_good
  obtain ⟨P, C, h⟩ := Iso.exists_firstIsometry good
  refine ⟨P.prog, C, 12, fun u hu a m G G' Z Z' ε rank small hG hG' hZ hZ' pos le κ input given => ?_⟩
  have two_le : 2 ≤ m := by
    by_contra! lt
    have zero : logb 2 (m : ℕ) = 0 := by interval_cases m <;> simp
    linarith [Nat.one_le_cast (α := ℝ).2 hu]
  have steps := Sharp.ordersSteps_le 1 C (64 * κ) two_le (by simpa using small)
  rw [← T_eq le_rfl]
  exact within_of_oneSided ((h ⟨m, G, G', Z, Z', ε⟩ u a
      ⟨hu, rank, hG.posDef, hG'.posDef, hZ, hZ', pos, le⟩ κ input given).mono
      (by norm_num at steps; simpa [Exchange.flagBound, Exchange.ordersW, mul_assoc] using steps) le_rfl fun _ => id)
    (fun o ok => ⟨o, fun g hg => isLinearIsometry_iff.2 (ok g hg), rfl⟩)
    fun o good => ⟨o, fun none g hg => good none g (isLinearIsometry_iff.1 hg), rfl⟩

/-! ## Outputs -/

theorem areBlocks_iff {U : Blocks r} : AreBlocks G U ↔ U.Ok G :=
  ⟨fun h => ⟨(isUnit_iff_isUnit_det _).1 h.1, h.2.1, h.2.2⟩, fun h => ⟨(isUnit_iff_isUnit_det _).2 h.1, h.2, h.3⟩⟩

theorem areIndecomposableBlocks_iff {U : Blocks r} : AreIndecomposableBlocks G U ↔ U.Good G ∧ U.Signed G := by
  rw [AreIndecomposableBlocks, toBilin'_eq_bilin]
  refine and_congr (forall_congr' fun Q => ?_) (forall_congr' fun B => imp_congr_left (isUnit_iff_isUnit_det B))
  refine iff_congr .rfl (exists_congr fun i => Eq.congr_right (congrArg (Submodule.span ℤ) (Set.ext fun y => ?_)))
  simp only [Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and, eq_comm (a := y)]
  rfl

section
variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] {P : Prog Empty Empty} {books : Books} {K α α' : Type}
  [Enc K] [Enc α] [Enc α'] {key : K} {x : α} {x' : α'} {N s : ℕ → ℝ} {ε : ℚ}

theorem returns_blocks {t} (h : Five.Solves P books key x t N s ε (·.Ok G) fun U : Blocks r => U.Good G ∧ U.Signed G)
    (input : enc x' = enc x) (κ : ℕ) : Returns P κ x' (N (64 * κ)) (s (64 * κ)) (BlocksOf G ε) :=
  returns_of_solves h input (fun U ok => ⟨U, areBlocks_iff.2 ok, rfl⟩)
    (fun U good => ⟨U, areIndecomposableBlocks_iff.2 good, rfl⟩) κ

theorem returns_summands {t} {M : Sublattice r} (h : Iso.FindsSummands G P books key x t N s ε M)
    (input : enc x' = enc x) (κ : ℕ) : Returns P κ x' (N (64 * κ)) (s (64 * κ)) (SummandsIn G M ε) := by
  have found (l : List (Submodule ℤ (Fin r → ℤ))) :
      ((l.map generators).map fun vectors => generated {v | v ∈ vectors}) = l.map ratL :=
    List.map_map.trans (List.map_congr_left fun X _ => (generated_eq _).trans (congrArg _ (span_generators X)))
  refine returns_of_solves h input (fun l ok => ⟨_, ?_, enc_generators l⟩) (fun l all => ⟨_, ?_, enc_generators l⟩) κ
  · simp only [found, funext₂ (Orthogonal.eq_1 G), toBilin'_eq_bilin]
    exact ⟨fun Q mem => ⟨ok.summand Q mem, ok.le Q mem⟩, ok.orth⟩
  · simp only [found, toBilin'_eq_bilin]
    exact all

theorem returns_generators {t} {H : Set (GL (Fin r) ℚ)} (h : Iso.FindsGenerators P books key x t N s ε H)
    (input : enc x' = enc x) (κ : ℕ) : Returns P κ x' (N (64 * κ)) (s (64 * κ)) (GeneratorsOf H ε) :=
  returns_of_solves h input (fun l ok => ⟨l, ok, rfl⟩) (fun l good => ⟨l, good, rfl⟩) κ

theorem returns_all {t} {Φ : Square r ℚ → Prop} (h : Iso.ListsAll P books key x t N s ε {g | Φ g})
    (input : enc x' = enc x) (κ : ℕ) : Returns P κ x' (N (64 * κ)) (s (64 * κ)) (AllOf Φ ε) :=
  returns_of_solves h input (fun l ok => ⟨l, fun _ mem => ok mem, rfl⟩) (fun l all => ⟨l, Set.ext_iff.1 all, rfl⟩) κ

end

/-- A finite `2`-group with its cosets, in the words of the two statements. -/
theorem areCosets_of {Φ : Square r ℚ → Prop} {φ α : List (Square r ℚ)} {H} (generates : Generates α H)
    (two : Iso.IsTwoGroup H) (cosets : Iso.Cosets {g | Φ g} H φ) : AreCosets Φ φ α := by
  subst generates
  exact ⟨two, cosets⟩

/-! ## The theorems -/

section
variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] {P : Prog Empty Empty} {C : ℕ}

theorem theorem_31_1_of [Lagrange.Program] (h : Iso.Decomposes P C) : Theorem_31_1 := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun m hm G ε hG pos le κ => ?_⟩
  rw [← T_eq hm, ← T_eq le_rfl]
  exact returns_blocks (h ⟨m, G, ε⟩ hm hG ⟨pos, le⟩) rfl κ

theorem theorem_31_2a_of (h : Iso.SummandsFromFrames P C) : Theorem_31_2a := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun r hr G V' B V ε R₁sq R₂sq => ?_⟩
  intro N k R hG hB pos le frame frame' κ
  simp only [N, generated_eq, toBilin'_eq_bilin] at frame frame' ⊢
  exact returns_summands
    (h ⟨⟨r, G, B, ε⟩, V, V'⟩ R₁sq R₂sq ⟨⟨hr, hG, hB, pos, le⟩, frame.isFrame hG, frame'.isFrame hG⟩) rfl κ

theorem theorem_31_2b_of [Lagrange.Program] (h : Iso.Summands P C) : Theorem_31_2b := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun r hr G B ε hG hB pos le κ => ?_⟩
  rw [rankModTwo, ← T_eq (le_max_left ..), ← T_eq le_rfl, generated_eq]
  exact returns_summands (h ⟨r, G, B, ε⟩ ⟨hr, hG, hB, pos, le⟩) rfl κ

theorem theorem_31_5_of [Lagrange.Program] [Exchange.Numbering] (h : Iso.ModuleIsometries P C) : Theorem_31_5 := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun u hu a m G G' Z Z' ε rank hG hG' hZ hZ' pos le κ => ?_⟩
  have solves := returns_of_solvesAs (h u a ⟨m, G, G', Z, Z', ε⟩ hu rank hG.posDef hG'.posDef hZ hZ' ⟨pos, le⟩)
    (fun _ ok => And.intro (fun g mem => isLinearIsometry_iff.2 (ok.1 g mem))
      fun g mem => isLinearIsometry_iff.2 (ok.2 g mem))
    (fun _ ⟨_, generates, two, cosets⟩ => areCosets_of (Φ := IsLinearIsometry G Z G' Z') generates two
      fun g hg => cosets g (isLinearIsometry_iff.1 hg)) κ
  rw [← T_eq le_rfl, ← one_mul (((64 * κ : ℕ) : ℝ) ^ C)]
  exact solves

theorem abstract_moduleIsometries_detailed_of [Lagrange.Program] [Exchange.Numbering] (h : Iso.SmallModules P C) :
    Abstract_moduleIsometries_detailed := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, 12, fun u hu a m G G' Z Z' ε rank small hG hG' hZ hZ' pos le κ => ?_⟩
  rw [← T_eq le_rfl]
  exact returns_of_solvesAs (h u a ⟨m, G, G', Z, Z', ε⟩ hu rank small hG.posDef hG'.posDef hZ hZ' ⟨pos, le⟩)
    (fun _ ok g mem => isLinearIsometry_iff.2 (ok g mem))
    (fun _ good ⟨g, hg⟩ => good ⟨g, isLinearIsometry_iff.1 hg⟩) κ

theorem theorem_31_7a_of (h : Iso.OshGenerators P C) : Theorem_31_7a := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun n hn G hG => ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have integral : integerVectors _ ≤ Pair.sharp (rational G) (integerVectors _) := std_le_sharp
  obtain ⟨le, -, finite, two⟩ := normal_Osh hG integral
  simp only [dualTwoStepGroup_eq integral, isIsometry_iff]
  refine ⟨⟨_, rfl, finite, two⟩, fun _ mem => le mem, fun G' φ iso => ?_, fun ε pos le κ => ?_⟩
  · rw [dualTwoStepGroup_eq (iso.onto.ge.trans ((Submodule.map_mono integral).trans (iso.sharp hG).onto.le)),
      ← map_conj_Osh hG iso φ.inv_mul φ.mul_inv, Subgroup.coe_map]
    exact Set.image_congr fun _ _ => Units.ext rfl
  · rw [← T_eq (one_le_two.trans hn), ← T_eq le_rfl]
    exact returns_generators (h ⟨n, G, ε⟩ hn hG.posDef ⟨pos, le⟩) rfl κ

theorem theorem_31_7b_of [∀ n, (elementsTask n).Method] [∀ n, (elementsUpToTask n).Method]
    [∀ n, (classBasisTask n).Method] [∀ n, (spanningTask n).Method] (h : Iso.AllIsometries P C) : Theorem_31_7b := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun n hn n' G G' ε hG hG' pos le spans κ => ?_⟩
  rw [SpansMatrices, dualTwoStepGroup_eq (G := rational G) std_le_sharp] at spans
  have lists := h ⟨⟨n, G, ε⟩, n', G'⟩ hn hG.posDef hG' ⟨pos, le⟩ ⟨⟨⟨0, one_le_two.trans hn⟩⟩, spans⟩
  simp only [← T_eq (one_le_two.trans hn), ← T_eq le_rfl, isIsometry_iff]
  exact returns_all lists rfl κ

end

theorem barnesWallLatticesExist : BarnesWallLatticesExist := fun _ hj =>
  have ⟨G, ⟨s, b, scale, which, indep, span, rest⟩, binary, _⟩ := Iso.exists_barnesWall hj
  ⟨G, ⟨_, hj, rfl, s, b, scale, which, indep, Set.ext span, rest⟩, binary⟩

theorem theorem_31_7c : Theorem_31_7c := by
  rintro _ G ⟨j, hj, rfl, s, b, scale, which, indep, span, rest⟩ scaled
  rw [SpansMatrices, dualTwoStepGroup_eq (G := rational G) std_le_sharp]
  exact (Iso.barnesWallSpans j hj G ⟨s, b, scale, which, indep, Set.ext_iff.1 span, rest⟩ scaled).span

/-- The hypotheses on full-rank sets are met by `ℤ^r` with its standard basis. -/
example : IsFullRankSet (1 : Square r ℚ) ℤ^r 1 1 :=
  ⟨fun i j => ⟨(1 : Square r) i j, by simp [one_apply]⟩, by simp,
    fun i => ⟨0, zero_mem _, by simp [dotProduct, one_apply]⟩⟩

end QL.P01
