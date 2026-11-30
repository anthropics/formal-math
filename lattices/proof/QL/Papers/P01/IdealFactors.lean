/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import QLStatement.Base.Model.Lawful
public import PaperDetails.Common.Letters
public import QLStatement.Base.Number.Saturated
public import PaperDetails.P01.PartFour
import QL.Papers.P01.PartFour
import QL.Papers.P01.Modules
import QL.Papers.P01.Runs
import QL.P01.Claims.Lattices.Ideals
import QL.P01.Claims.Numbers.Radii
import QL.Machine.Runs.Halting
public import Mathlib.Analysis.InnerProductSpace.Positive
public import QLStatement.Base.Number.RealAlgebra

/-! # Paper 1: Remark 26.4, and the abstract and the Overview on ideals -/

public section

namespace QL.P01

open Crypto Module NumberField NumberFields

variable {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {γ γ' : ℝ} {y : Fin (finrank ℚ K) → K}

/-- A bound by all successive minima is a bound by the first and the last. -/
private theorem solves_of (h : IsApproxSivp γ I y) (ne : I ≠ 0) : SolvesSvpAndSivp γ I y :=
  ⟨rfl, h.indep, fun i => ⟨h.mem i, lam_lat_one ne ▸ h.le i 1 le_rfl finrank_pos,
    lam_lat_last I ▸ h.le i _ finrank_pos le_rfl⟩⟩

/-- The constant in a bound that is met is not negative. -/
private theorem nonneg_of_short {C : ℝ} (h : NumberFields.IsShortSet C I y) (ne : I ≠ 0) : 0 ≤ C := by
  have bound := (Real.sqrt_nonneg _).trans (h.short ⟨0, finrank_pos⟩)
  have degree : (0 : ℝ) < finrank ℚ K := degree_pos
  have norm : (0 : ℝ) < FractionalIdeal.absNorm I := absNorm_pos ne
  have discriminant := rootDiscr_pos K
  have term : 0 < conjugationTerm K := by
    have one : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (Real.log_pos (by linarith))
  simp only [mul_assoc] at bound
  exact nonneg_of_mul_nonneg_left bound (by positivity)

theorem remark_26_4 : Remark_26_4 := by
  intro C T P finds K _ _ n k F B I basis κ
  have := F.galoisOverReal
  obtain ⟨rfl, rfl⟩ := F.degree
  refine ⟨(finds K _ _ F B I basis κ).1, fun input given => ?_⟩
  obtain ⟨m, run⟩ := (finds K _ _ F B I basis κ).2 input given
  refine ⟨m, { run with correct T r hr possible := ?_ }⟩
  obtain ⟨Y, ⟨indep, short, le⟩, written⟩ := run.correct T r hr possible
  have set : NumberFields.IsShortSet C I fun i => F.combination B (Y i) :=
    ⟨indep, fun i => (basis.span _).2 ⟨Y i, rfl⟩, short, le⟩
  have hC := nonneg_of_short set basis.ne
  exact ⟨Y, ⟨solves_of (set.approximates hC basis.ne) basis.ne, solves_of (set.approximates_pow hC basis.ne) basis.ne,
    fun one => solves_of (set.approximates_of_unique hC basis.ne one) basis.ne,
    fun _ ne => solves_of (set.approximates_of_isGalois hC basis.ne ne) basis.ne,
    fun _ ⟨_, rank, root⟩ => solves_of (set.approximates_of_two hC basis.ne root rank) basis.ne⟩, written⟩

/-- As `k ≤ n`, the factor `k^(lg n)` in the number of steps is at most `n^(lg n)`. -/
private theorem steps_in_degree {C P} {T : ℕ → ℕ → ℝ} (nonneg : ∀ n κ, 0 ≤ T n κ)
    (h : ApproximatesOnIdeals C (fun n k κ => k ^ Real.logb 2 n * T n κ) T P) :
    ApproximatesOnIdeals C (fun n _ κ => n ^ Real.logb 2 n * T n κ) T P := by
  intro K _ _ n k F B I basis κ
  have := F.galoisOverReal
  obtain ⟨rfl, rfl⟩ := F.degree
  refine ⟨(h K _ _ F B I basis κ).1, fun input given => ?_⟩
  obtain ⟨m, run⟩ := (h K _ _ F B I basis κ).2 input given
  refine ⟨m, run.mono (mul_le_mul_of_nonneg_right ?_ (nonneg ..)) le_rfl fun _ => id⟩
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 conjCount_le)
    (Real.logb_nonneg one_lt_two (Nat.one_le_cast.2 finrank_pos))

theorem abstract_ideals_detailed : Abstract_ideals_detailed :=
  have ⟨C₁, C₁', _, P₁, first⟩ := theorem_26_3
  have ⟨C₂, C₂', _, ⟨P₂, second⟩, _⟩ := theorem_38_5
  have factors₁ := remark_26_4 _ _ _ first
  have factors₂ := remark_26_4 _ _ _ second
  ⟨⟨C₁', C₁, P₁, first, factors₁, steps_in_degree (fun _ _ => by unfold runningTime; positivity) factors₁⟩,
    C₂', C₂, P₂, second, factors₂, steps_in_degree (fun _ _ => by unfold sharperTime; positivity) factors₂⟩

theorem abstract_ideals : Abstract_ideals := by
  obtain ⟨⟨C', C, P, -, -, factors⟩, -⟩ := abstract_ideals_detailed
  refine ⟨P, 2 * C, C', fun K _ _ n k F B I basis κ input given => ?_⟩
  obtain ⟨m, run⟩ := (factors K n k F B I basis κ).2 input given
  refine ⟨m, { run with correct T r hr possible := ?_ }⟩
  obtain ⟨Y, ⟨-, ⟨-, indep, short⟩, -⟩, written⟩ := run.correct T r hr possible
  exact ⟨Y, ⟨indep, fun i => (short i).2.1⟩, written⟩

theorem remark_26_4_fields : Remark_26_4_fields := fun _ _ _ =>
  ⟨galoisOverReal_iff.trans (forall_congr' fun _ =>
      ⟨fun ⟨c, conjugates⟩ => ⟨c, conjugates, fun _ other => conj_unique other conjugates⟩, ExistsUnique.exists⟩),
    exists_conj_iff, galoisOverReal_of, fun _ => ⟨conjCount_le, conjCount_eq_one_iff⟩,
    fun _ ne => ⟨(conj_of_isGalois ne).2.1, (conj_of_isGalois ne).1⟩, fun _ ⟨_, rank, root⟩ =>
      have ⟨galois, one, _, norm⟩ := power_of_two root rank
      ⟨galois, one, rootDiscr_eq_finrank root rank, by rw [rank]; simpa using norm⟩⟩

theorem remark_26_4b : Remark_26_4b := fun _ _ _ _ one c _ _ fixed => bounds_of_unique one c fixed

/-- A module lattice of rank one is semistable, so that its canonical filtration is `0 ⊊ M` and `nd_max = nd`. -/
private theorem semistable_of_rank_one (Λ : ModuleLattices.ModuleLattice) (one : Λ.k = 1) :
    let M := spannedLattice Λ.b
    Euclid.Semistable M ∧ Euclid.IsCanonicalList M [⊥, M] ∧ Euclid.determinantSmoothing M = Euclid.normalizedDet M := by
  obtain ⟨_, -, module⟩ := Λ.exists_realizes
  have semistable := (one ▸ module).semistable
  have terms (M : Submodule ℤ (EuclideanSpace ℝ (Fin Λ.r))) : ([⊥, M].getD · M) = fun i => if i = 0 then ⊥ else M :=
    funext fun | 0 | 1 | _ + 2 => rfl
  exact ⟨semistable, ⟨List.cons_ne_nil _ _, terms _ ▸ Text.filtration_of_rank_one (one ▸ module)⟩,
    semistable.ndMax_eq module.isLat⟩

theorem remark_26_4d : Remark_26_4d :=
  ⟨Text.tendsto_Phi, semistable_of_rank_one, fun _ _ _ _ _ _ ⟨_, rank, root⟩ basis =>
    have ⟨valid, dmax_eq⟩ := exists_moduleLattice root rank basis
    have ⟨_, _, same⟩ := semistable_of_rank_one (.ofValid valid le_rfl) rfl
    ⟨⟨.ofValid valid le_rfl, rfl, rfl, same.symm.trans dmax_eq⟩, fun _ _ sivp κ _ =>
      (sivp (.ofValid valid le_rfl) κ).mono fun _ ⟨full, short⟩ =>
        (approximates_of_short root rank basis valid full fun j => (short j).1).imp fun _ =>
          .imp_right (solves_of · basis.ne)⟩⟩

/-- Distances depend on the Gram matrix only. -/
private theorem distance_eq {r : ℕ} {G : Square r ℚ} {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] {b : Fin r → F} {b' : Fin r → F'} (h : IsGram G b)
    (h' : IsGram G b') (z : Fin r → ℤ) (u : Fin r → ℚ) :
    ‖latticePoint b z - rationalPoint b u‖ ^ 2 = ‖latticePoint b' z - rationalPoint b' u‖ ^ 2 := by
  rw [← pt_intCast, ← pt_intCast, ← map_sub, ← map_sub, h.norm_pt_sq, h'.norm_pt_sq]

theorem remark_26_4_samples : Remark_26_4_samples := by
  refine fun P C draws K _ _ ζ I e ⟨_, rank, root⟩ basis u ε widthSquared s pos small square wide κ hκ => ?_
  obtain ⟨valid, dmax_eq⟩ := exists_moduleLattice root rank basis
  obtain ⟨_, presents⟩ := presents_idealGiven root rank basis
  let Λ := ModuleLattices.ModuleLattice.ofValid valid le_rfl
  have degree : (0 : ℝ) < finrank ℚ K := degree_pos
  have narrow : widthFactor ε (finrank ℚ K) * Euclid.determinantSmoothing (spannedLattice Λ.b) ≤
      (√(finrank ℚ K))⁻¹ * s :=
    (le_inv_mul_iff₀ (by positivity)).2 (le_of_eq_of_le (by rw [dmax_eq, leastWidth]; ring) wide)
  have width : ((√(finrank ℚ K))⁻¹ * s) ^ 2 = (widthSquared / finrank ℚ K : ℚ) := by
    rw [mul_pow, square, inv_pow, Real.sq_sqrt degree.le, inv_mul_eq_div]
    simp
  have norm : (0 : ℝ) < FractionalIdeal.absNorm I := absNorm_pos basis.ne
  have positive : 0 < (√(finrank ℚ K))⁻¹ * s :=
    mul_pos (by positivity) (lt_of_lt_of_le (by unfold leastWidth widthFactor; positivity) wide)
  have scaled := draws Λ u ε (widthSquared / finrank ℚ K) κ pos small (by exact_mod_cast width ▸ pow_pos positive 2)
    (width ▸ narrow.trans (Real.sqrt_sq positive.le).ge)
  rw [← width] at scaled
  refine (congrArg (fun q => Returns P κ _ _ _ (Samples (gaussianShare q) ε)) (funext fun z => ?_)).mp scaled
  have same := distance_eq (r := finrank ℚ K) Λ.isGram presents.realizes.toIsGram z u
  rw [pt_embE, latPoint_embE, ← map_sub, norm_embE (by positivity)] at same
  refine (congrArg (· / _) same).trans ?_
  field_simp

private theorem order_mono {a b c₁ c₂ x y : ℝ} (h : a * y ≤ x ∧ x ≤ b * y) (hy : 0 ≤ y) (le : c₁ ≤ a) (ge : b ≤ c₂) :
    c₁ * y ≤ x ∧ x ≤ c₂ * y :=
  ⟨(mul_le_mul_of_nonneg_right le hy).trans h.1, h.2.trans (mul_le_mul_of_nonneg_right ge hy)⟩

theorem remark_26_4_widths : Remark_26_4_widths := by
  refine fun C pos => ⟨min (√C / 5) (1 / 3), by positivity, max (6 * √C) 5, ?_⟩
  intro K _ _ ζ I ε ⟨_, rank, root⟩ ne pos' small
  have nonneg := Real.sqrt_nonneg C
  have norm : (0 : ℝ) < FractionalIdeal.absNorm I := absNorm_pos ne
  obtain ⟨lower, upper⟩ := minWidth_order pos' small (finrank ℚ K)
  exact ⟨order_mono (idealWidth_order root rank pos.le I ε) (by positivity) ((min_le_left ..).trans (by linarith))
      (le_max_of_le_left (by linarith)),
    order_mono ⟨(one_div_mul_eq_div ..).trans_le lower, upper⟩ (by positivity) (min_le_right ..) (le_max_right ..),
    order_mono (idealWidth_div_moduleWidth root rank pos.le ne pos' small) (by positivity) (min_le_left ..)
      (le_max_left ..)⟩

end QL.P01
