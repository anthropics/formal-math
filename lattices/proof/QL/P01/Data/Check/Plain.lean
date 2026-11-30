/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Tests
public import QLStatement.P01.Three.Apps
public import QL.P01.Data.Input.Checks
import QL.P01.Data.Input.Degree
import QL.P01.RankTwoOracle.Basic
import QL.P01.Exact.Vertices
public import QL.Text.Alg.Course.Plain
import QL.P01.Data.PseudoText
public import QL.Lattice.Slope.PolygonOf
import QL.LinAlg.Gram.Sylvester
import QL.P01.Data.Poly.Relative
public import QLStatement.Base.Math.ListSpan

/-! # The exact tests decide what they are said to decide (Lemma C.4 (a), (c); Lemma C.6 (a)) -/

public section

namespace QL

open Matrix Module NumberField Alg RankTwo

open Classical in
/-- The members of `l` whose points are vertices of the upper boundary of the convex hull of all points. -/
@[expose] noncomputable def HermitianLattice.vertices {E ι : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Fintype ι] (U : HermitianLattice E ι) (l : List (Submodule E (ι → E))) : List (Submodule E (ι → E)) :=
  l.filter fun S => U.degree.OnVertex (U.satSet l) (U.saturatedCut S)

open Classical in
/-- The same for submodules that are given by bases of their spans. -/
@[expose] noncomputable def HermitianLattice.vertexBases {E ι : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Fintype ι] (U : HermitianLattice E ι) (l : List (List (ι → E))) : List (List (ι → E)) :=
  l.filter fun b => U.degree.OnVertex (U.satSet (l.map (listSpan E))) (U.saturatedCut (listSpan E b))

theorem HermitianLattice.map_vertexBases {E ι : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype ι]
    (U : HermitianLattice E ι) (l : List (List (ι → E))) :
    (U.vertexBases l).map (listSpan E) = U.vertices (l.map (listSpan E)) := by
  rw [HermitianLattice.vertices, List.filter_map]
  rfl

/-- The point `(rk W, exp(-2N deg W))` of `W = U ∩ X`. -/
@[expose] noncomputable def LatData.point {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]
    (U : LatData (EN k) ι) (X : Submodule (EN k) (ι → EN k)) : ℕ × ℚ :=
  (finrank (EN k) X, expDeg U.T (U.lat.intersection X))

namespace Test

open Classical

variable {S : Interface} {k : ℕ}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] {F G : Matrix ι ι (EN k)}

/-- The criterion in the proof of C.4 (a): the restriction of `tr ∘ F` to a complement of its kernel has positive
leading principal minors. -/
@[expose] def MinorsPos (F : Matrix ι ι (EN k)) : Prop :=
  ∀ x ∈ List.ofFn (minors ((trMat F).submatrix (fun i : indepRows ℚ (trMat F).row => i.1)
    fun i : indepRows ℚ (trMat F).row => i.1)), 0 < x

/-- Lemma C.4 (a): the criterion decides whether a symmetric matrix is semidefinite, or definite. -/
theorem minorsPos_spec (symm : F.IsSymm) : ((trMat F).PosSemidef ↔ MinorsPos F) ∧
    ((trMat F).PosDef ↔ MinorsPos F ∧ LinearMap.ker (trMat F).mulVecLin = ⊥) := by
  have rational : (trMat F).IsSymm := isSymm_trMat_iff.2 fun v => symm.map v
  let row := Enumeration.equiv (indepRows ℚ (trMat F).row)
  let b j : ι × Fin (2 ^ k) → ℚ := Pi.single (row j).1 1
  have independent : LinearIndependent ℚ b :=
    (Pi.linearIndependent_single_one _ ℚ).comp _ (Subtype.val_injective.comp row.injective)
  have complement : IsCompl (LinearMap.ker (trMat F).mulVecLin) (Submodule.span ℚ (Set.range b)) := by
    convert isCompl_ker_indepRows rational using 2
    exact row.surjective.range_comp fun i => Pi.single i.1 1
  have gram : gramOn (trMat F).bilin b = (trMat F).submatrix (fun j => row j) fun j => row j := by
    ext
    simp [bilin_apply, b]
  rw [posSemidef_iff_det_lead rational independent complement,
    posDef_iff_det_lead_and_ker rational independent complement, gram, MinorsPos, List.forall_mem_ofFn_iff]
  exact ⟨.rfl, .rfl⟩

theorem minorsPos_iff (symm : F.IsSymm) : MinorsPos F ↔ (trMat F).PosSemidef := (minorsPos_spec symm).1.symm

theorem minorsPos_sub_iff (hF : F.IsSymm) (hG : G.IsSymm) : MinorsPos (G - F) ↔ TotLe F G :=
  (minorsPos_iff (hG.sub hF)).trans totLe_iff_trMat.symm

/-- What the test of `±F ≤ G` finds. -/
@[expose] def AbsPasses (F G : Matrix ι ι (EN k)) : Prop := MinorsPos (G - F) ∧ MinorsPos (G - -F)

/-- Lemma C.4 (a): `±F ≤ G`, for symmetric matrices. -/
theorem absPasses_iff (hF : F.IsSymm) (hG : G.IsSymm) : AbsPasses F G ↔ AbsLe F G :=
  and_congr (minorsPos_sub_iff hF hG) (minorsPos_sub_iff hF.neg hG)

end

section
variable {κ : Type} [Enumeration κ] [Enc κ] {ι : κ → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
  [∀ a, Enumeration (ι a)] [∀ a, Enc (ι a)] (F G : ∀ a, Matrix (ι a) (ι a) (EN k))

/-- Lemma C.4 (a), on the rational matrices. -/
theorem plain_positive (strict : Bool) : (positive strict F : Alg S Bool).Plain
    (decide (∀ a, MinorsPos (F a) ∧ (strict → LinearMap.ker (trMat (F a)).mulVecLin = ⊥))) :=
  .bind .step <| .bind .step <| .bind .step .step

/-- `±F ≤ G`; see `absPasses_iff`. -/
theorem plain_absLe : (absLe F G : Alg S Bool).Plain (decide (∀ a, AbsPasses (F a) (G a))) :=
  (plain_positive _ false).bind <| (plain_positive _ false).bind <| Plain.pure.congr (by simp [AbsPasses, forall_and])

omit [Enumeration κ] [Enc κ] [∀ a, Enumeration (ι a)] [∀ a, Enc (ι a)] in
/-- Lemma C.6 (a). -/
theorem plain_valued (U : ∀ a, LatData (EN k) (ι a)) :
    (valued U F : Alg S Bool).Plain (decide (∀ a, (U a).lat.HasIntegralValues (F a))) :=
  Plain.step.congr (by simp only [LatData.oValued_iff])

variable {F G} (hF : ∀ a, (F a).IsSymm)
include hF

/-- Lemma C.4 (a): positive definite at every place. -/
theorem plain_definite : (positive true F : Alg S Bool).Plain (decide (∀ a, TotPos (F a))) :=
  (plain_positive F true).congr (by
    simp only [totPos_iff_trMat, (minorsPos_spec (hF _)).2, true_imp_iff])

/-- Lemma C.4 (a): `F ≤ G`. -/
theorem plain_le (hG : ∀ a, (G a).IsSymm) : (le F G : Alg S Bool).Plain (decide (∀ a, TotLe (F a) (G a))) :=
  (plain_positive _ false).congr (by simp [minorsPos_sub_iff (hF _) (hG _)])

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]

theorem plain_readerText [Enc ι] {D : ℕ} (e : Fin D → ι → EN k) : (readerText e : Alg S _).Plain (reader e) :=
  .step_bind (.step_bind .pure)

/-- Lemma C.6 (a): `χ` from `y`, for the basis of `𝓞^♯ M`. -/
theorem plain_functionalOn [Enc ι] [QCoord (EN k)] (M : HermitianLattice (EN k) ι) (y) :
    (functionalOn (reader M.sharpBasis) y : Alg S _).Plain (M.ofCoords y) := .step_bind (.step_bind .step)

theorem plain_functional [Enc ι] [QCoord (EN k)] (M : HermitianLattice (EN k) ι) (y) :
    (functional M y : Alg S _).Plain (M.ofCoords y) := .step_bind ((plain_readerText _).bind (plain_functionalOn M y))

/-- Lemma 19.2 (a): the sampling instance and its basis. -/
theorem plain_instText [Enc ι] [QCoord (EN k)] (M : HermitianLattice (EN k) ι) (φ G c eighth) :
    (instText M φ G c eighth : Alg S _).Plain ⟨M.inst φ G c eighth, reader M.sharpBasis⟩ :=
  .step_bind ((plain_readerText _).bind .step)

/-- Proof of Theorem 17.16, Step 2: the number `b`. -/
theorem plain_scale [Enc ι] [QCoord (EN k)] (U : LatData (EN k) ι) (G) :
    (scale U G : Alg S _).Plain (U.lat.denScale G) :=
  .step_bind (.congr .step (by rw [U.isZBasis_zBasis.denScale_eq_lcm, gramOn]; rfl))

/-- `±F ≤ G`, for one pair. -/
theorem plain_absLe₁ [Enc ι] (F G : Matrix ι ι (EN k)) : (absLe₁ F G : Alg S Bool).Plain (decide (AbsPasses F G)) :=
  (plain_absLe ..).congr (by simp)

/-- Lemma C.4 (c), first assertion. -/
theorem plain_degrees [Enc ι] {κ : Type} [Enumeration κ] [Enc κ] (T : Matrix ι ι (EN k))
    (X : κ → Submodule (ON k) (ι → EN k)) : (degrees T X : Alg S _).Plain fun a => expDeg T (X a) :=
  (plain_pseudoText ⊥ X).bind (Plain.step.congr (funext fun _ => normDet_pb))

section
variable {h : Metric (EN k) ι} {T : Matrix ι ι (EN k)} (hT : h.Over T) {X : Submodule (ON k) (ι → EN k)} (hX : X.FG)
  {x : ℚ} (hx : 0 < x)
include hT hX hx

/-- C.4 (c) for one submodule. -/
private theorem single_test (n : ℕ) : (n * Real.log x < 2 * h.degree X ↔ expDeg T X * x ^ (n * 2 ^ k) < 1) ∧
    (n * Real.log x ≤ 2 * h.degree X ↔ expDeg T X * x ^ (n * 2 ^ k) ≤ 1) := by
  have pos : (0 : ℝ) < x := mod_cast hx
  have given : Real.exp (2 * (Real.log x / 2)) = x := by rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log pos]
  have test := hT.compare_degrees (fun _ : Unit => hX) 1 n given
  simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton, Pi.one_apply, Int.cast_one, one_mul,
    zpow_one, Int.cast_natCast] at test
  rwa [← Nat.cast_mul, _root_.zpow_neg, zpow_natCast, mul_comm (2 ^ k), ← one_div, lt_div_iff₀ (by positivity),
    le_div_iff₀ (by positivity), ← mul_div_assoc, gt_iff_lt, ge_iff_le, div_lt_iff₀' two_pos,
    div_le_iff₀' two_pos] at test

/-- Lemma C.4 (c). -/
theorem plain_degGt [Enc ι] (n : ℕ) : (degGt T X n x : Alg S Bool).Plain (decide (n * Real.log x < 2 * h.degree X)) :=
  (plain_degrees ..).bind (Plain.step.congr (decide_eq_decide.2 (single_test hT hX hx n).1.symm))

/-- Lemma C.4 (c), with `≥`. -/
theorem degGe_iff : expDeg T X * x ^ 2 ^ k ≤ 1 ↔ Real.log x ≤ 2 * h.degree X := by
  simpa using (single_test hT hX hx 1).2.symm

end

/-- The test with `≥` returns the comparison of `degGe_iff`. -/
theorem plain_degGe [Enc ι] (T : Matrix ι ι (EN k)) (X) (x : ℚ) :
    (degGe T X x : Alg S Bool).Plain (decide (expDeg T X * x ^ 2 ^ k ≤ 1)) := (plain_degrees ..).bind .step

/-- Convention 17.8. -/
theorem plain_correct (q : Query (EN k)) (a₀ : ℚ) (a : Answer (EN k)) :
    (correct q a₀ a : Alg S Bool).Plain (decide (q.Correct a₀ a)) := by
  obtain H | Y := a
  · refine .step_bind ?_
    by_cases symm : H.IsSymm
    swap
    · have wrong : ¬q.Correct a₀ (.inl H) := fun h => symm h.1.totPos.isSymm
      simpa [symm, wrong] using .pure
    have gram (c : EN k) : (c • q.gram).IsSymm := (totPos_gram q.r_pos q.t).isSymm.smul c
    rw [ite_eq_left (decide_eq_true symm)]
    refine (plain_definite fun _ => symm).bind <| (plain_valued _ _).bind <|
      (plain_le (Fin.forall_fin_two.2 ⟨gram _, symm⟩) (Fin.forall_fin_two.2 ⟨symm, gram _⟩)).bind <|
        Plain.pure.congr ?_
    rw [← Bool.decide_and, ← Bool.decide_and, decide_eq_decide]
    simp only [forall_const, Fin.forall_fin_two, cons_val_zero, cons_val_one, ← HermitianLattice.isIntegralForm_iff]
    exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩
  · refine (plain_degGt (plane_over q.r_pos q.t) (q.lat.fg_of_le (q.lat.intersection_le _))
      (mod_cast q.x_pow.pos) 1).bind
      (Plain.pure.congr ?_)
    rw [← Bool.decide_and, decide_eq_decide, Nat.cast_one, one_mul, ← div_lt_iff₀' two_pos]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

section
variable {h : Metric (EN k) ι} {T : Matrix ι ι (EN k)} (hT : h.Over T) {X Y W : Submodule (ON k) (ι → EN k)}
  (hX : X.FG) (hY : Y.FG) (hW : W.FG)
include hT hX hY hW

/-- C.4 (c) for the sums of three summands in the proof of 24.1 (a). -/
private theorem triple_test (a b c : ℕ) :
    (b * h.degree X + c * h.degree Y < a * h.degree W ↔ expDeg T W ^ a < expDeg T X ^ b * expDeg T Y ^ c) ∧
    (b * h.degree X + c * h.degree Y ≤ a * h.degree W ↔ expDeg T W ^ a ≤ expDeg T X ^ b * expDeg T Y ^ c) := by
  have test := hT.compare_degrees (X := ![W, X, Y]) (by simp [Fin.forall_fin_succ, *]) ![a, -b, -c] 0 (x := 0) (q := 1)
    (by simp)
  have pos := mul_pos (pow_pos (hT.expDeg_pos hX) b) (pow_pos (hT.expDeg_pos hY) c)
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, cons_val, Int.cast_neg, Int.cast_natCast, _root_.zpow_neg,
    zpow_natCast, mul_assoc, ← mul_inv, mul_inv_lt_iff₀ pos, mul_inv_le_iff₀ pos, mul_zero, zpow_zero, inv_one,
    one_mul] at test
  rw [← test.1, ← test.2]
  constructor <;> constructor <;> intro <;> linarith

end

/-- Proof of 24.1 (a): slopes are compared by the signs of sums `∑ a_i deg W_i` of three summands, where the `a_i` are
differences of ranks (Lemma C.4 (c)). -/
private theorem isCorner_iff (U : LatData (EN k) ι) {l : List (Submodule (EN k) (ι → EN k))} (h₀ : ⊥ ∈ l)
    (h₁ : ⊤ ∈ l) {W} (hW : W ∈ l) :
    IsCorner (l.map fun W : Submodule _ _ => (finrank (EN k) W, expDeg U.T (U.lat.intersection W)))
      (finrank (EN k) W, expDeg U.T (U.lat.intersection W)) ↔
        U.lat.degree.OnVertex (U.lat.satSet l) (U.lat.saturatedCut W) := by
  have fg X := U.lat.fg_of_le (U.lat.intersection_le X)
  have test X Y := triple_test U.over (fg X) (fg Y) (fg W)
  rw [U.lat.degree.onVertex_iff (HermitianLattice.mem_satSet.2 ⟨_, h₀, HermitianLattice.saturatedCut_bot⟩)
    (HermitianLattice.mem_satSet.2 ⟨_, h₁, HermitianLattice.saturatedCut_top⟩)
    (HermitianLattice.saturatedCut_mem_satSet.2 hW)]
  simp only [IsCorner, List.forall_mem_map, HermitianLattice.mem_satSet, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, HermitianLattice.degree_rk, HermitianLattice.rk_saturatedCut]
  refine and_congr (forall₃_congr fun X _ _ => by simpa using! (test X X 1 1 0).2.symm)
    (forall₂_congr fun X _ => forall₂_congr fun Y _ => forall₂_congr fun below above => ?_)
  rw [← Nat.cast_sub (below.trans above).le, ← Nat.cast_sub above.le, ← Nat.cast_sub below.le]
  exact (test ..).1.symm

variable [Enc ι]

/-- The text returns the members of the list that are vertices, with their points. -/
theorem plain_vertices (U : LatData (EN k) ι) {l : List (List (ι → EN k))}
    (h₀ : ⊥ ∈ l.map (listSpan (EN k))) (h₁ : ⊤ ∈ l.map (listSpan (EN k))) :
    (vertices U l : Alg S _).Plain ((U.lat.vertexBases l).map fun b => (b, U.point (listSpan (EN k) b))) := by
  have points : (List.ofFn fun a => U.point (listSpan (EN k) (l.get a))) =
      l.map fun b => U.point (listSpan (EN k) b) := by
    rw [← Function.comp_def fun b => U.point (listSpan (EN k) b), ← List.map_ofFn, List.ofFn_get]
  refine (plain_degrees ..).bind (Plain.step.congr ?_)
  simp only [LatData.point] at points
  rw [points, ← List.map_id l, List.map_map, List.zip_map', List.filter_map, List.map_id]
  refine congrArg _ (List.filter_congr fun b hb => decide_eq_decide.2 ?_)
  simpa only [List.map_map, Function.comp_def, id] using isCorner_iff U h₀ h₁ (List.mem_map_of_mem hb)

/-- The vertices are members of the list. -/
theorem vertices_mem (U : LatData (EN k) ι) (l : List (List (ι → EN k))) {ans : AllowedAnswers S} :
    (vertices U l).Sure ans fun V => ∀ p ∈ V, p.1 ∈ l :=
  .bind (P := ⊤) (fun _ _ => trivial) fun _ _ => .step fun _ hp => (List.of_mem_zip (List.mem_of_mem_filter hp)).1

/-- There are at most as many vertices as members. -/
theorem vertices_length (U : LatData (EN k) ι) (l : List (List (ι → EN k))) {ans : AllowedAnswers S} :
    (vertices U l).Sure ans fun V => V.length ≤ l.length :=
  .bind (P := ⊤) (fun _ _ => trivial) fun _ _ =>
    .step ((List.length_filter_le ..).trans (List.length_zip.trans_le (min_le_left ..)))

end Test

/-- The points of the members of `l` that are vertices. -/
@[expose]
noncomputable def LatData.corners {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (l : List (Submodule (EN k) (Fin δ → EN k))) :
    List (ℕ × ℚ) := (U.lat.vertices l).map U.point

/-- The value of `p_𝒲` between the two consecutive vertices around `g`. -/
theorem LatData.exists_polygonOf_eq {k δ : ℕ} (U : LatData (EN k) (Fin δ)) {l : List (Submodule (EN k) (Fin δ → EN k))}
    (h₀ : ⊥ ∈ l) (h₁ : ⊤ ∈ l) {g : ℕ} (hg : g < δ) : ∃ A B, lastLe (U.corners l) g = U.point A ∧
      firstGt (U.corners l) g = U.point B ∧ finrank (EN k) A ≤ g ∧ g < finrank (EN k) B ∧
        ((finrank (EN k) B : ℝ) - finrank (EN k) A) * U.lat.polygonOf (U.lat.satSet l) g =
          ((finrank (EN k) B : ℝ) - g) * U.lat.metric.degree (U.lat.intersection A) +
            ((g : ℝ) - finrank (EN k) A) * U.lat.metric.degree (U.lat.intersection B) := by
  have bot := HermitianLattice.mem_satSet.2 ⟨_, h₀, U.lat.saturatedCut_bot⟩
  have top := HermitianLattice.mem_satSet.2 ⟨_, h₁, U.lat.saturatedCut_top⟩
  have mem {S} : S ∈ U.lat.vertices l ↔ S ∈ l ∧ U.lat.degree.OnVertex (U.lat.satSet l) (U.lat.saturatedCut S) := by
    simp [HermitianLattice.vertices]
  have first : ⊥ ∈ U.lat.vertices l := mem.2 ⟨h₀, U.lat.saturatedCut_bot ▸ ⟨.inl U.lat.degree.rk_bot, by
    rw [U.lat.degree.rk_bot, U.lat.degree.deg_bot, U.lat.degree.polygonOf_zero bot top]⟩⟩
  have last : ⊤ ∈ U.lat.vertices l :=
    mem.2 ⟨h₁, U.lat.saturatedCut_top ▸ ⟨.inr (.inl rfl), (U.lat.degree.polygonOf_top bot top).symm⟩⟩
  obtain ⟨p, p_mem, hp, greatest⟩ := List.exists_argmax Prod.fst (l := (U.corners l).filter (·.1 ≤ g))
    (List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem first, by simp [LatData.point]⟩))
  obtain ⟨q, q_mem, hq, least⟩ := List.exists_argmin Prod.fst (l := (U.corners l).filter (g < ·.1))
    (List.ne_nil_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem last, by simpa [LatData.point]⟩))
  obtain ⟨left, below⟩ := List.mem_filter.1 p_mem
  obtain ⟨right, above⟩ := List.mem_filter.1 q_mem
  obtain ⟨A, hA, rfl⟩ := List.mem_map.1 left
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 right
  replace below : finrank (EN k) A ≤ g := of_decide_eq_true below
  replace above : g < finrank (EN k) B := of_decide_eq_true above
  refine ⟨A, B, by rw [lastLe, hp]; rfl, by rw [firstGt, hq]; rfl, below, above, ?_⟩
  have value := U.lat.degree.polygonOf_eq_of_onVertex bot top (mem.1 hA).2 (mem.1 hB).2 (g := g) (fun x hx vertex => ?_)
    ((HermitianLattice.rk_saturatedCut A).trans_le below) (above.le.trans_eq (HermitianLattice.rk_saturatedCut B).symm)
  · simp only [HermitianLattice.degree_rk, HermitianLattice.rk_saturatedCut] at value
    exact value
  obtain ⟨S, hS, rfl⟩ := HermitianLattice.mem_satSet.1 hx
  have corner : U.point S ∈ U.corners l := List.mem_map_of_mem (mem.2 ⟨hS, vertex⟩)
  simp only [HermitianLattice.degree_rk, HermitianLattice.rk_saturatedCut]
  exact (le_or_gt (finrank (EN k) S) g).imp (fun h => greatest _ (List.mem_filter.2 ⟨corner, decide_eq_true h⟩))
    fun h => least _ (List.mem_filter.2 ⟨corner, decide_eq_true h⟩)

/-- The polygon `p_𝒲` is read off the points of its vertices. -/
theorem LatData.heightAt_corners {k δ : ℕ} (U : LatData (EN k) (Fin δ)) {l : List (Submodule (EN k) (Fin δ → EN k))}
    (h₀ : ⊥ ∈ l) (h₁ : ⊤ ∈ l) {g : ℕ} (hg : g < δ) :
    Approx.heightAt (2 ^ k) (U.corners l) g = U.lat.polygonOf (U.lat.satSet l) g := by
  obtain ⟨A, B, left, right, below, above, value⟩ := U.exists_polygonOf_eq h₀ h₁ hg
  have gap : (0 : ℝ) < (finrank (EN k) B : ℝ) - finrank (EN k) A := sub_pos.2 (mod_cast below.trans_lt above)
  have fg X := U.lat.fg_of_le (U.lat.intersection_le X)
  refine mul_left_cancel₀ gap.ne' (Eq.trans ?_ value.symm)
  simp only [Approx.heightAt, left, right, LatData.point, ← U.over.exp_deg (fg _), Real.log_exp]
  push_cast
  field

end QL
