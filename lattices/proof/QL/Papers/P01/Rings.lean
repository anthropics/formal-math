/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.TwoOracles
import QL.Papers.P01.FollowMachine
import QL.Papers.P01.FollowPlane
import QL.P01.Claims.Lattices.Modules
import QL.P01.Exact.FindPoly
public import QL.P01.Lemmas.Trusted.Machine.Towers

/-! # Proposition 23.5 and Remark 24.10 in the words of `PaperDefs` and `PaperDetails` -/

public section

namespace QL.P01

open Real Module ModuleLattices Part3 _root_.QL.RankTwo

/-- A bound in terms of `2 β` bits is a bound in terms of `β` bits. -/
private theorem double_pow_le {M M' β C : ℕ} (le : M ≤ M') (long : 2 ≤ M' * β) :
    (M * (2 * β)) ^ C ≤ (M' * β) ^ (2 * C) :=
  (Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_right β le]) _).trans_eq (pow_mul ..).symm

theorem proposition_23_5_of {F C} (h : Part3.RankTwo F C) : Proposition_23_5 := by
  obtain ⟨ca, brief⟩ := exists_shortAnswers
  obtain ⟨C₀, keeps⟩ := rankTwo_keeps
  refine ⟨F, tower, C₀, (numbersOf · 4 1), isAllowed_plane,
    fun k => (weights_plane k).trans (weights_plane 0).symm, fun c => ⟨2 * C c, fun k p U β posed short =>
    ⟨fun n allowed l o run => have ⟨events, outputs⟩ := keeps n allowed k p l o run
      ⟨fun y mem a₀ => outputs y mem U a₀ posed, fun D mem => events _ mem D rfl⟩, ?_⟩⟩⟩
  obtain ⟨q, rfl, rfl⟩ := eq_writeQuery posed
  have input := (writeQuery_spec q).1.symm
  replace short : bitSize q ≤ β := (congrArg (fun v : BinaryTree => v.prefixCode.length) input).trans_le short
  have long : 2 ≤ β := (two_le_bitSize_query q).trans short
  have printed : q.bits ≤ 2 * β := (BitsLe.le (q.data, q.x)).trans
    (Nat.mul_le_mul_left 2 ((leafCount_le_length_bitsOf q).trans short))
  have scale : roundingFactor (2 ^ k) = Theta0 (2 ^ k) (2 ^ k) := by simp [roundingFactor, Theta0, sq, mul_assoc]
  have power : (2 * β) ^ C c ≤ β ^ (2 * C c) := by simpa using double_pow_le (M := 1) (C := C c) le_rfl (by simpa)
  have run := (h.answerer c k q _ printed).mono (fun _ => id)
    (Nat.pow_le_pow_right (by positivity) (by omega : C c ≤ 2 * C c))
    (double_pow_le le_rfl (long.trans (Nat.le_mul_of_pos_left _ (by positivity))))
    (T' := 2 ^ ((2 * C c : ℕ) * log (2 * 2 ^ k) ^ 2) * β ^ (2 * C c)) (mul_le_mul
      (rpow_le_rpow_of_exponent_le one_le_two (by gcongr; omega)) (mod_cast power) (by positivity) (by positivity))
  have near := isA0_a0 k
  have few := run.outputs.of_top.mono (ans := (IsBrief c).add ⊤) fun a good =>
    (length_bitsOf a).trans_le (brief k _ near q a (.inl (good _ (by simpa using near.le))))
  refine ⟨run.carriesOut input few fun V sees => (rankTwo_refines sees k q).imp fun a _ e => e ▸ enc_writeAnswer q a,
    (run.withSamplingOracle few).recode input fun a good =>
      ⟨_, enc_writeAnswer q a, fun a₀ le => correct_iff.2 (good a₀ ?_)⟩⟩
  rwa [Const.cast_Ca, ← scale]

variable {k δ : ℕ} {x : WrittenLattice (2 ^ k) δ} {D : LatData (EN k) (Fin δ)}

/-- The group that the rows generate, in the coordinates of the `ℤ`-basis of the lattice. -/
private noncomputable def rowGroup (D : LatData (EN k) (Fin δ)) (H : List (List ℤ)) :
    Submodule ℤ (Fin (Enumeration.card D.ZIdx) → ℤ) :=
  .span ℤ {r | r ∈ H.map fun row j => row.getD j.1 0}

/-- The HNF basis of this group. -/
private noncomputable def hermiteBasis (D : LatData (EN k) (Fin δ)) (H : List (List ℤ)) : List (List ℤ) :=
  .ofFn fun i => .ofFn (hnfOf (rowGroup D H) i)

/-- The HNF bases of the members of a chain. -/
private noncomputable abbrev hermiteBases (D : LatData (EN k) (Fin δ)) (Y : List (List (List ℤ))) :
    List (List (List ℤ)) :=
  Y.map (hermiteBasis D)

private theorem map_rowGroup (H : List (List ℤ)) :
    (rowGroup D H).map (latticePoint D.zBasis) = .span ℤ {y | y ∈ D.rows H} := by
  rw [rowGroup, Submodule.map_span]
  exact congrArg _ (Set.ext fun _ => by simp [LatData.rows])

private theorem rowGroup_hermiteBasis (H : List (List ℤ)) : rowGroup D (hermiteBasis D H) = rowGroup D H := by
  refine .trans ?_ (hnfBasis_spec (P := rowGroup D H) rfl).2
  rw [hermiteBasis, rowGroup, hnfOf]
  generalize hnfBasis _ _ = M
  refine congrArg _ (Set.ext fun _ => .trans ?_ (Set.mem_range (f := fun i j => M i j)).symm)
  simp [List.getD_eq_getElem?_getD]

/-- The HNF basis of the rows is that of `U ∩ S` exactly if the rows generate `U ∩ S`. -/
private theorem hermiteBasis_eq_iff {H S} : hermiteBasis D H = D.written S ↔
    D.read H = S ∧ (D.lat.saturatedCut (D.read H)).1.restrictScalars ℤ = .span ℤ {y | y ∈ D.rows H} := by
  constructor
  · intro same
    have generated : (D.lat.saturatedCut S).1.restrictScalars ℤ = .span ℤ {y | y ∈ D.rows H} := by
      rw [← map_rowGroup, ← rowGroup_hermiteBasis, map_rowGroup, same, LatData.mem_rows_written]
      exact (LatData.relHNF_spec _).2.spannedLattice_eq.symm
    have spanned : D.read H = S := by
      rw [LatData.read, ← Submodule.span_span_of_tower ℤ, ← generated]
      exact HermitianLattice.span_saturatedCut S
    exact ⟨spanned, spanned ▸ generated⟩
  · rintro ⟨rfl, generated⟩
    have injective : Function.Injective (latticePoint D.zBasis) :=
      (D.isZBasis_zBasis.indep.restrict_scalars' ℤ).fintypeLinearCombination_injective
    have group : rowGroup D H = LatData.relSub (D.lat.saturatedCut (D.read H)) := by
      rw [LatData.relSub, generated, ← map_rowGroup, Submodule.comap_map_eq_of_injective injective]
    rw [hermiteBasis, group]
    rfl

private theorem hermiteBases_eq_iff {Y Z} : hermiteBases D Y = Z.map D.written ↔ Y.map D.read = Z ∧
    ∀ H ∈ Y, (D.lat.saturatedCut (D.read H)).1.restrictScalars ℤ = .span ℤ {y | y ∈ D.rows H} := by
  induction Y generalizing Z with
  | nil => simp [@eq_comm _ [] Z]
  | cons H Y ih => cases Z <;> simp [hermiteBasis_eq_iff, ih, and_and_and_comm]

/-- Rows that generate a saturated submodule span it over `E`. -/
private theorem forall₂_generate_iff {E : Type} [Field E] [NumberField E] {N : ℕ} {θ : Basis (Fin N) ℚ E}
    {x : WrittenLattice N δ} {U : HermitianLattice E (Fin δ)} {Y} {𝒲 : List U.Saturated} :
    List.Forall₂ (Generate θ x) Y 𝒲 ↔
      𝒲 = Y.map (submoduleOfRows θ x U) ∧ ∀ H ∈ Y, Generate θ x H (submoduleOfRows θ x U H) := by
  have one {H} {W : U.Saturated} (h : Generate θ x H W) : W = submoduleOfRows θ x U H := by
    rw [← W.saturatedCut_span, submoduleOfRows, ← Submodule.span_span_of_tower ℤ, ← show _ = _ from h]
    rfl
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | nil => simp
    | cons h _ ih => exact ⟨congrArg₂ _ (one h) ih.1, List.forall_mem_cons.2 ⟨one h ▸ h, ih.2⟩⟩
  · rintro ⟨rfl, h⟩
    exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 h)

private theorem isFiltrationOver_iff (rows : ∀ H, D.rows H = H.map (rowVector (thetaBasis k) x)) {Y} :
    IsFiltrationOver (thetaBasis k) x D.lat Y ↔ hermiteBases D Y = D.lat.termSpans.map D.written := by
  have step (S) : IsTerm D.lat (D.lat.saturatedCut S) ↔ IsStep D S := by
    rw [isTerm_iff, D.lat.rk_eq_card, Fintype.card_fin]
    rfl
  have read H : submoduleOfRows (thetaBasis k) x D.lat H = D.lat.saturatedCut (D.read H) := by
    rw [submoduleOfRows, ← rows]
    rfl
  have cut : Y.map (submoduleOfRows (thetaBasis k) x D.lat) = (Y.map D.read).map D.lat.saturatedCut :=
    (List.map_map.trans (List.map_congr_left fun H _ => by exact (read H).symm)).symm
  simp only [IsFiltrationOver, forall₂_generate_iff, and_assoc, exists_eq_left, Generate, cut, read, ← rows]
  rw [hermiteBases_eq_iff, and_comm]
  refine and_congr_left' ?_
  generalize Y.map D.read = Z
  constructor
  · rintro ⟨increasing, terms⟩
    refine LatData.eq_termSpans (fun S => .trans ?_ ((terms _).trans (step S)))
      ((List.pairwise_map.1 increasing).imp fun {S S'} lt => ?_)
    · exact (List.mem_map_of_injective HermitianLattice.saturatedCut_injective).symm
    · rw [← D.lat.rk_saturatedCut S, ← D.lat.rk_saturatedCut S']
      exact D.lat.degree.rk_strictMono lt
  · rintro rfl
    refine ⟨?_, fun W : D.lat.Saturated => ?_⟩
    · rw [HermitianLattice.termSpans, List.map_map, List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem fun _ hb lt => ?_
      simp only [Function.comp, HermitianLattice.Saturated.saturatedCut_span]
      exact D.lat.degree.term_lt_term lt (Nat.le_of_lt_succ (List.mem_range.1 hb))
    · rw [← W.saturatedCut_span, step, isStep_iff, ← LatData.mem_termSpans]
      exact List.mem_map_of_injective HermitianLattice.saturatedCut_injective

private theorem poly_hermiteBasis {Γ : Ctx} {k δ : Γ.ι → ℕ} {D : ∀ i, LatData (EN (k i)) (Fin (δ i))}
    {H : Γ.ι → List (List ℤ)} (positions : PolyEnum Γ fun i => Fin (Enumeration.card (D i).ZIdx)) (rows : Poly Γ H) :
    Poly Γ fun i => hermiteBasis (D i) (H i) := by
  have group : Poly Γ fun i => rowGroup (D i) (H i) :=
    .intSpan_list positions (rows.list_map (.lam positions.weaken (by poly)))
  exact (group.hnfOf.rows.fun_map (φ := fun _ => List.ofFn) Poly.var.ofFn_fun).ofFn_fun

open Classical in
/-- One program computes the HNF bases of the members of the chain and executes Verify on them. -/
private theorem exists_verifier : ∃ V C₀, ∀ C ≥ C₀, FPBy V C
    (fun p : LatO × List (List (List ℤ)) × List Bool => (p.1.U, p.2))
    fun p => decide (p.1.U.Verify p.1.U.written (hermiteBases p.1.U p.2.1) p.2.2) := by
  have h := Poly.given (x := fun p : LatO × List (List (List ℤ)) × List Bool => (p.1.U, p.2))
  have degree := h.fst.lat_degree fun p => p.1.pos
  have rank := (LatData.poly_T h.fst).enum_of_matrix
  have positions := Poly.enum_zBasis degree rank h.fst
  have bases := h.snd.fst.list_map (f := fun (p : LatO × List (List (List ℤ)) × List Bool) H => hermiteBasis p.1.U H)
    (poly_hermiteBasis positions.weaken .var)
  obtain ⟨V, C₀, program⟩ := Feas.exists_fp (x := fun p : LatO × List (List (List ℤ)) × List Bool => (p.1.U, p.2))
    (f := fun p => decide (p.1.U.Verify p.1.U.written (hermiteBases p.1.U p.2.1) p.2.2))
    (t := fun p => p.1.U.verify p.1.U.written (hermiteBases p.1.U p.2.1) p.2.2)
    (.verify degree rank h.fst (by poly) (fun p => p.1.pos) bases h.snd.snd) fun p _ out =>
      Bool.eq_iff_iff.2 (((LatData.verify_abides _ _).sure _ out).trans decide_eq_true_iff.symm)
  exact ⟨_, C₀, fun C le => (program C le).1⟩

theorem remark_24_10a_of {V C₀ F C} (h : TheoremAOver V C₀ F C) : Remark_24_10a := by
  classical
  obtain ⟨V', C₁, program⟩ := exists_verifier
  obtain ⟨C₂, certificates⟩ := certificate_over
  obtain ⟨C₃, found⟩ := exists_find_over
  obtain ⟨A, h₁, h₂, h₃⟩ : ∃ A, C₁ ≤ A ∧ C₂ ≤ A ∧ C₃ ≤ A := ⟨C₁ + C₂ + C₃, by omega⟩
  obtain ⟨time, computes⟩ := program A h₁
  refine ⟨V', A, F, time, fun c => ⟨2 * C c, forCosineFields_of fun k δ x U pos given => ?_⟩⟩
  obtain ⟨D, rfl, string, rows⟩ := given.exists_data
  have size : bitSize D = bitSize x := congrArg (fun v : BinaryTree => v.prefixCode.length) string
  have maps (Y : List (List (List ℤ))) (w : List Bool) :
      Maps V' A (x, Y, w) (decide (D.Verify D.written (hermiteBases D Y) w)) :=
    fun κ input gives => computes (⟨k, δ, D, pos⟩, Y, w) κ input ⟨gives.1, by
      have same : enc (D, Y, w) = enc (x, Y, w) := congrArg (BinaryTree.cons · _) string
      simpa only [bitsOf, same] using gives.2⟩
  have witness {Y w e} (le : e ≤ A) (accepted : D.Verify D.written (hermiteBases D Y) w)
      (short : leafCount w ≤ (2 * δ * 2 ^ k) ^ (e * δ ^ 2) * leafCount D ^ e) :
      IsShortCertificate V' A δ (2 ^ k) x Y w := by
    have long : leafCount D ≤ bitSize x := (leafCount_le_length_bitsOf D).trans size.le
    have positive : 0 < leafCount D := BinaryTree.size_pos _
    refine ⟨(length_lt_leafCount w).le.trans (short.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_right _ le))
      ((Nat.pow_le_pow_right positive le).trans (Nat.pow_le_pow_left long _)))), ?_⟩
    simpa only [accepted, decide_true] using maps Y w
  refine ⟨fun Y w wrong => ?_, fun Y right => ?_, ?_⟩
  · have rejected : ¬D.Verify D.written (hermiteBases D Y) w :=
      fun accepted => wrong ((isFiltrationOver_iff rows).2 (accepted.eq pos))
    simpa only [rejected, decide_false] using maps Y w
  · obtain ⟨w, brief, accepted⟩ := certificates ⟨k, δ, D, pos⟩ _ le_rfl
    exact ⟨w, witness h₂ (by rwa [(isFiltrationOver_iff rows).1 right]) brief⟩
  have bound : rankBound (2 * C c) (2 ^ k) δ 1 = samplingRank (2 * C c) (2 ^ k) δ :=
    (congrArg Nat.ceil (by simp [samplingRank])).trans (Nat.ceil_natCast (R := ℝ) _)
  rw [bound]
  intro β m
  have long : 2 ≤ β := two_le_bitSize (x := x)
  have printed : bits D ≤ 2 * β :=
    (BitsLe.le D).trans (Nat.mul_le_mul_left 2 ((leafCount_le_length_bitsOf D).trans size.le))
  have larger : samplingRank (C c) (2 ^ k) δ ≤ m := mStar_mono Nat.one_le_two_pow (by omega)
  have power := double_pow_le (C := C c) larger
    (long.trans (Nat.le_mul_of_pos_left _ (mStar_pos Nat.one_le_two_pow)))
  have run := (h.finds c k δ D _ pos printed).mono (fun _ => id) larger power
    (T' := 2 ^ ((2 * C c : ℕ) * log (2 * 2 ^ k) ^ 2) * (m * β) ^ (2 * C c)) (mul_le_mul
      (rpow_le_rpow_of_exponent_le one_le_two (by gcongr; omega)) (mod_cast power) (by positivity) (by positivity))
  set length := (2 * δ * 2 ^ k) ^ (C₃ * δ ^ 2) * leafCount D ^ C₃
  have outputs : (D.find D.written (Approx.approxN k δ)).Sure ⊤ fun o =>
      leafCount o.2 ≤ length ∧ D.Verify D.written o.1 o.2 := found ⟨k, δ, D, pos⟩ _ le_rfl
  have again : hermiteBases D (D.lat.termSpans.map D.written) = D.lat.termSpans.map D.written :=
    List.map_map.trans (List.map_congr_left fun S _ => hermiteBasis_eq_iff.2 ⟨D.read_written S, by
      rw [D.read_written, LatData.mem_rows_written]
      exact (LatData.relHNF_spec _).2.spannedLattice_eq.symm⟩)
  have brief : (D.find D.written (Approx.approxN k δ)).Sure ⊤
      (bitSize · < 2 * (leafCount (D.lat.termSpans.map D.written) + length)) := outputs.mono fun o good =>
    (length_bitsOf o).trans_le (Nat.mul_le_mul_left 2 (add_le_add (congrArg leafCount (good.2.eq pos)).le good.1))
  refine (Samples.withSamplingOracle { run with outputs := outputs } brief.of_top).recode string fun (Y, w) good => ?_
  obtain rfl : Y = _ := good.2.eq pos
  exact ⟨_, rfl, (isFiltrationOver_iff rows).2 again, List.forall_mem_map.2 fun S _ => (isHNFBasis_written rows S).1,
    witness h₃ (by simpa only [again] using good.2) good.1⟩

theorem remark_24_10b : Remark_24_10b := by
  obtain ⟨square, members, rank, semistable, gram, φ, isometry, unstable⟩ := Text.ringTwo_not_semistable
  have basis (j : Fin 2) : thetaBasis 1 j = theta 1 j := thetaBasis_apply 1 j
  refine ⟨EN 1, _, _, thetaBasis 1, .free .std, φ.toIntLinearMap, isCosineBasis 1, ?_, ?_, fun _ => rfl, rank,
    isSemistable_iff.2 semistable, fun y => ?_, fun i j => ?_, unstable⟩
  · rwa [basis]
  · rwa [basis]
  · exact (congrArg (· ^ 2) (isometry y)).trans (sq_sqrt (div_nonneg
      (Finset.sum_nonneg fun v _ => Metric.squaredNormAt_nonneg _ v y) (Nat.cast_nonneg _)))
  · rw [basis, basis]
    exact congrFun₂ gram i j

end QL.P01
