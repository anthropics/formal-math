/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Value.Compute
public import QL.Text.Alg.Course.Plain
public import QL.Run.Texts.Finitary
public import QL.P02.Cut.Filtration
import QL.Run.Inside.Det
public import QLStatement.P02.Lemmas.Notions
import QL.Algo.Lattice.Basis.Lists
import QL.Algo.Lattice.Rat.Plane
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Reduce.Reduced
public import QL.LinAlg.Canonical.Solve

/-! # Paper 2: DilateReduce (Algorithms 4.4 and 10.6, Theorem 4.5, Corollary 4.6, Proposition 10.7)

`D a'` is the dilation along the rounded vector; `fix B⁻ B` forms the basis after step 1, where `B⁻` is the reduced
basis and `B` what remains of it after the removals. -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule Matrix Alg

variable {n : ℕ}

/-! ## The values of step 1 -/

theorem sure_lllList {B : List (QVec n)} : (lllList B).Sure ⊤ (· = lll B) := by
  rintro _ ⟨U, ⟨_, num, run⟩, out⟩
  rw [out_step.1 out, lll_eq, lllRat, lllBasis, ← out_step.1 num,
    Out.val_eq (t := lllTextInt _) (LLL.out_text_congr (ans' := ⊤) run)]

theorem Indep.out_lllList {B : List (QVec n)} (h : Indep B) : (lllList B).Out ⊤ (P02.lll B) :=
  ⟨_, (out_lllText h.posDef).2 rfl, out_step.2 rfl⟩

theorem out_nearestText {B : List (QVec n)} {t v} : (nearestText B t).Out ⊤ v ↔ v = nearest B t := by
  simp only [nearestText, bind_eq, out_bind, out_planeText, out_step, exists_eq_left, nearest_eq]

theorem exists_out_quotientText [∀ r ν, (smithTask r ν).Method] {B B₁ : List (QVec n)} :
    ∃ p, (quotientText B B₁).Out ⊤ p := by
  simp only [quotientText, bind_eq, out_bind, out_step, exists_eq_left, exists_eq]

/-- P02 Lemma 2.2; P03 Lemma 1.2, last claim: the basis and the lifts. The Gram-Schmidt vector of a projected `b_i` is
the component of `b_i` orthogonal to `X₁` and to the earlier vectors. -/
theorem sure_quotientText [∀ r ν, (smithTask r ν).Method] {B B₁ : List (QVec n)} (h : Indep B) (h₁ : Indep B₁)
    (hs : IsSaturated (latL B₁) (latL B)) :
    (quotientText B B₁).Sure ⊤ fun p => IsBasis (fam p.1) (quotientLattice (latL B₁) (latL B)) ∧
      maxGramSchmidtNorm (fam p.1) ≤ maxGramSchmidtNorm (fam B) ∧
      List.Forall₂ (fun q u => toSpace u ∈ latL B ∧ (spanL B₁)ᗮ.starProjection (toSpace u) = toSpace q) p.1
        p.2 := by
  obtain ⟨hC, e, hU, len, mem⟩ := quot_bases h h₁ hs
  obtain ⟨indep, spans, -, -, gs_le, -⟩ := hC.basisFrom hU len mem
  refine .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step
    ⟨⟨indep, spans.trans e⟩, gs_le.trans ?_, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun y hy =>
      ⟨mem_spanZ.1 (zSolve_mem (fg_listSpan B) _ y), ?_⟩)⟩
  · rw [gsMax_pickBasis, fam_map_mulVec, maxGramSchmidtNorm_comp_cast, act_one_sub_projL]
    refine maxGramSchmidtNorm_le (maxGramSchmidtNorm_nonneg _) fun i => ?_
    calc _ = ‖projAlong (Set.range (fam B₁) ∪ fam B '' Set.Iio i) (fam B i)‖ :=
      congrArg _ (gramSchmidtVector_projAlong_comp ..)
      _ ≤ ‖projAlong (fam B '' Set.Iio i) (fam B i)‖ := norm_projAlong_anti (span_mono Set.subset_union_right) _
      _ ≤ _ := gramSchmidtVector_eq_projAlong (fam B) i ▸ norm_gramSchmidtVector_le_maxGramSchmidtNorm ..
  · have projected : y ∈ listSpan ℤ (B.map ((1 - projL B₁) *ᵥ ·)) := by
      rw [mem_spanZ, latL_map_proj, ← e, ← spans]
      exact fam_mem_latL hy
    have solves : (1 - projL B₁) *ᵥ zSolve (listSpan ℤ B) ((1 - projL B₁).mulVecLin.restrictScalars ℤ) y = y :=
      map_zSolve (fg_listSpan B) (f := (1 - projL B₁).mulVecLin.restrictScalars ℤ)
        (by simpa [map_span, listSpan, Set.image, sub_mulVec] using projected)
    conv_rhs => rw [← solves, vecR_mulVec, act_one_sub_projL]
    rfl

theorem out_greedyText {S T : List (QVec n)} : (greedyText S).Out ⊤ T ↔ T = greedy S := by
  simp only [greedyText, bind_eq, out_bind, out_step, exists_eq_left]
  refine out_forEach_step.trans ?_
  rw [greedy, pickBasis, keepIndep]
  congr! 5
  rw [Set.image_id, id]

@[simp] theorem app_unchanged (B' B : List (QVec n)) : unchanged.app B' B = B := value_pure

/-- The state or the output after step 2, given the answer. -/
@[expose] noncomputable def cutNext [Ties] (D : QVec n → QMat n) (A : QMat n) (B : List (QVec n)) (J : ℕ) :
    Answer n → CutState n ⊕ CutOut n
  | none => .inr none
  | some (.inl S) => .inr (some (A, B.map (A⁻¹ *ᵥ ·), S.map (A⁻¹ *ᵥ ·)))
  | some (.inr a) =>
    if a ≠ 0 ∧ J < 3 * n ^ 2 then .inl (D (rounded a) * A, B.map (D (rounded a) *ᵥ ·), J + 1) else .inr none

theorem cutAct_roundedDir [Ties] (D : QVec n → QMat n) (A B J) (o : Answer n) :
    cutAct D A B J o (roundedDir J o) = cutNext D A B J o := by
  obtain _ | S | a := o
  · rfl
  · rfl
  · simp only [roundedDir, cutNext]
    split_ifs <;> rfl

theorem reduce_unchanged (d : ℚ) (B : List (QVec n)) : reduce unchanged d B = strip (2 * d) (lll B) := app_unchanged ..

theorem sure_stepOne {fix : Change n} {d B} : (stepOne fix d B).Sure ⊤ (· = reduce fix d B) := by
  rintro C ⟨_, reduced, _, removed, fixed⟩
  obtain rfl := sure_lllList _ reduced
  obtain rfl : _ = strip .. := removed.val_eq.symm
  exact fixed.val_eq.symm

section
variable {B : List (QVec n)} {d : ℚ}

theorem Indep.indep_lll (h : Indep B) : Indep (P02.lll B) := h.lll.1

theorem Indep.latL_lll (h : Indep B) : latL (P02.lll B) = latL B := h.lll.2.1

theorem Indep.isRed_lll (h : Indep B) : IsSiegelReduced (fam (P02.lll B)) := have ⟨_, _, _, red, _⟩ := h.lll; red

theorem Indep.gsMax_lll_le (h : Indep B) : maxGramSchmidtNorm (fam (P02.lll B)) ≤ maxGramSchmidtNorm (fam B) :=
  have ⟨_, _, _, _, le⟩ := h.lll; le

theorem Admissible.bounded (h : Admissible B d) : Bounded B d := by
  have pos : 0 < B.length := List.length_pos_iff.2 h.ne
  exact ⟨h.ne, h.indep, h.red, h.red.maxGramSchmidtNorm_le_of_last (by simp; omega) h.last h.indep.length_le⟩

@[sign] theorem Bounded.pos (h : Bounded B d) : 0 < d := by
  let first : Fin B.length := ⟨0, List.length_pos_iff.2 h.ne⟩
  have pos : 0 < √2 ^ (n - 1) * (d : ℝ) :=
    calc 0 < ‖gramSchmidt ℝ (fam B) first‖ := norm_pos_iff.2 (gramSchmidt_ne_zero first h.indep)
      _ ≤ maxGramSchmidtNorm (fam B) := norm_gramSchmidtVector_le_maxGramSchmidtNorm ..
      _ ≤ _ := h.le
  exact_mod_cast (mul_pos_iff_of_pos_left (by positivity)).1 pos

/-- The exponents that the algorithm lists for the square `g` of a Gram-Schmidt norm. -/
private theorem mem_window {g : ℚ} (pos : 0 < g) {k : ℕ} {j : ℤ} :
    (∃ i < 2 * k + 1, Int.clog 4 (g / 4 ^ k) + (i : ℕ) = j) ∧ (2 ^ j) ^ 2 ≤ 4 ^ k * g ↔
      g / 4 ^ k ≤ 4 ^ j ∧ (2 ^ j) ^ 2 ≤ 4 ^ k * g := by
  have lower : g / 4 ^ k ≤ 4 ^ j ↔ Int.clog 4 (g / 4 ^ k) ≤ j := by
    simpa using Int.le_zpow_iff_clog_le (x := j) (by norm_num : 1 < 4) (show 0 < g / 4 ^ k by positivity)
  rw [lower]
  refine and_congr_left fun upper => ⟨fun ⟨i, _, e⟩ => by omega, fun le => ?_⟩
  have clog : g / 4 ^ k ≤ 4 ^ Int.clog 4 (g / 4 ^ k) := by
    simpa using Int.self_le_zpow_clog (R := ℚ) (by norm_num : 1 < 4) (g / 4 ^ k)
  generalize Int.clog 4 (g / 4 ^ k) = c at *
  have bound : (4 : ℚ) ^ j ≤ 4 ^ (c + 2 * k) :=
    calc (4 : ℚ) ^ j = (2 ^ j) ^ 2 := by rw [sq, ← mul_zpow]; norm_num
      _ ≤ 4 ^ k * (g / 4 ^ k * 4 ^ k) := by rwa [div_mul_cancel₀ _ (by positivity)]
      _ ≤ 4 ^ k * (4 ^ c * 4 ^ k) := by gcongr
      _ = _ := by rw [zpow_add₀ four_ne_zero, two_mul, zpow_add₀ four_ne_zero, zpow_natCast]; ring
  rw [zpow_le_zpow_iff_right₀ (by norm_num)] at bound
  exact ⟨(j - c).toNat, by omega, by omega⟩

/-- PAPER. P02 Lemma 3.10: `scaleList B` lists the set `𝒟`. -/
theorem mem_scaleList (h : Indep B) : d ∈ scaleList B ↔ ∃ j : ℤ, d = 2 ^ j ∧
    ∃ l, 2⁻¹ ^ B.length * ‖gramSchmidt ℝ (fam B) l‖ ≤ 2 ^ j ∧
      2 ^ j ≤ 2 ^ B.length * ‖gramSchmidt ℝ (fam B) l‖ := by
  have four (k : ℕ) : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have four' (j : ℤ) : (4 : ℝ) ^ j = (2 ^ j) ^ 2 := by rw [sq, ← mul_zpow]; norm_num
  have lower (l) (j : ℤ) : gsSq (gramL B) l / 4 ^ B.length ≤ 4 ^ j ↔ 2⁻¹ ^ B.length * ‖gramSchmidt ℝ (fam B) l‖ ≤
      2 ^ j := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rw [h.isGram.gsSq_eq, four, four', ← div_pow, sq_le_sq₀ (by positivity) (by positivity), inv_pow, div_eq_inv_mul]
  have upper (l) (j : ℤ) :
      ((2 : ℚ) ^ j) ^ 2 ≤ 4 ^ B.length * gsSq (gramL B) l ↔ 2 ^ j ≤ 2 ^ B.length * ‖gramSchmidt ℝ (fam B) l‖ := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rw [h.isGram.gsSq_eq, four, ← mul_pow, sq_le_sq₀ (by positivity) (by positivity)]
  simp only [scaleList, List.mem_dedup, List.mem_flatMap, List.mem_ofFn, List.mem_filter, List.mem_map, List.mem_range,
    decide_eq_true_eq, ← lower, ← upper, ← mem_window (gsSq_pos h.posDef _)]
  constructor
  · rintro ⟨_, ⟨l, rfl⟩, ⟨i, hi, rfl⟩, le⟩
    exact ⟨_, rfl, l, ⟨i, hi, rfl⟩, le⟩
  · rintro ⟨_, rfl, l, ⟨i, hi, rfl⟩, le⟩
    exact ⟨_, ⟨l, rfl⟩, ⟨i, hi, rfl⟩, le⟩

theorem pos_of_mem_scaleList (h : Indep B) (hd : d ∈ scaleList B) : 0 < d := by
  obtain ⟨j, rfl, -⟩ := (mem_scaleList h).1 hd
  positivity

end

theorem length_scaleList_le (B : List (QVec n)) : (scaleList B).length ≤ B.length * (2 * B.length + 1) := by
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * B.length + 1) ?_).trans_eq (by simp)
  simp only [List.mem_map]
  rintro _ ⟨g, -, rfl⟩
  exact (List.length_filter_le ..).trans_eq (by simp)

/-- The conclusions of Theorem 4.5, except sizes and time, for a variant with calls on pairs in `ok`. -/
structure CutSpec [Ties] (ε : ℝ) (D : QVec n → QMat n) (fix : Change n)
    (ok : List (QVec n) → ℚ → Prop) (B : List (QVec n)) (d : ℚ) : Prop where
  /-- (a) -/
  calls : (cutWith D fix B d).wp ((Laws.on ⊤).fn 1) 0 0 ≤ (3 * n ^ 2 + 1 : ℕ)
  ends : (cutWith D fix B d).Finitary
  asks : (cutWith D fix B d).Asks ⊤ fun q => ok q.1 q.2 ∧ q.2 = 2 * d
  any : ∀ A B', CutPoint D fix ⊤ B d A B' → Indep B' ∧ IsUnit A.det ∧ IsSaturated (latL (B'.map (A⁻¹ *ᵥ ·))) (latL B) ∧
    ∀ y, ‖lin (matR A⁻¹) y‖ ≤ ‖y‖
  /-- (b) -/
  keep : ∀ A B', CutPoint D fix (fun q a => ∃ γ, correctAns ε γ q a) B d A B' →
    smoothTerm ε (latL B) (integerSmoothing ε * d) ≤ latL (B'.map (A⁻¹ *ᵥ ·)) ∧
      ∀ y ∈ linearSpan (smoothTerm ε (latL B) (integerSmoothing ε * d)), ‖lin (matR A) y‖ ≤ 1.2 * ‖y‖
  /-- (c) -/
  out : ∀ γ₀, (cutWith D fix B d).Sure (correctAns ε γ₀) fun o => ∃ A B' S, o = some (A, B', S) ∧
    Indep B' ∧ IsSaturated (latL B') (latL B) ∧ smoothTerm ε (latL B) (integerSmoothing ε * d) ≤ latL B' ∧
      (∀ u ∈ S, toSpace u ∈ latL B' ∧ ‖toSpace u‖ ≤ 2 * γ₀ * (integerSmoothing ε * d)) ∧ spanL S = spanL B'

/-- An algorithm over Sub that makes at most `Q` calls, on pairs in `ok`, and ends, whatever the answers. -/
structure SubCalls {α : Type} (ok : List (QVec n) → ℚ → Prop) (Q : ℕ) (t : Alg (subSig n) α) : Prop where
  calls : t.wp ((Laws.on ⊤).fn 1) 0 0 ≤ Q
  ends : t.Finitary
  asks : t.Asks ⊤ fun q => ok q.1 q.2 ∧ 0 < q.2

section
variable {α β : Type} {ok : List (QVec n) → ℚ → Prop} {Q : ℕ} {k : α → Alg (subSig n) β} {a : α}

theorem finitary_compute_bind {t : Alg noInterface α} (o : t.Out ⊤ a) (h : (k a).Finitary) :
    ((Alg.compute t).bind k).Finitary :=
  .bind ((Finitary.of_out o).subst nofun) fun _ o' => o.unique (out_compute.1 o') ▸ h

theorem SubCalls.step_bind [Enc α] {l} (h : SubCalls ok Q (k a)) : SubCalls ok Q ((Alg.step l a).bind k) :=
  ⟨h.calls, .step_bind h.ends, .step_bind h.asks⟩

theorem SubCalls.compute {t : Alg noInterface α} (o : t.Out ⊤ a) : SubCalls ok 0 (Alg.compute t) :=
  ⟨wp_compute_zero.trans_le zero_le, (Finitary.of_out o).subst nofun, .none⟩

/-- What follows makes no call. -/
theorem SubCalls.bind {t : Alg (subSig n) α} (h : SubCalls ok Q t) (hk : ∀ a, SubCalls ok 0 (k a)) :
    SubCalls ok Q (t.bind k) :=
  ⟨(wp_bind_le (good_on _ 1) h.calls fun a _ => (hk a).calls).trans_eq (by simp),
    h.ends.bind fun a _ => (hk a).ends, h.asks.bind fun a _ => (hk a).asks⟩

theorem SubCalls.compute_bind {t : Alg noInterface α} (o : t.Out ⊤ a) (h : SubCalls ok Q (k a)) :
    SubCalls ok Q ((Alg.compute t).bind k) :=
  ⟨o.computed.wp_laws.trans_le h.calls, finitary_compute_bind o h.ends, o.computed.asks_bind h.asks⟩

end

/-- The conclusions of Corollary 4.6, except those on sizes and time. -/
structure ScalesSpec (ε : ℝ) (ok : List (QVec n) → ℚ → Prop) (B : List (QVec n)) (t : Alg (subSig n) (List (QVec n))) :
    Prop extends SubCalls ok (9 * n ^ 4) t where
  full : t.Sure ⊤ fun v => IsFull (latL B) (fam v)
  /-- (a) -/
  right : ∀ γ₀, t.Sure (correctAns ε γ₀) fun v => ApproxSmooth ε (latL B) (4 * γ₀) (fam v)
  /-- (b) -/
  prob : ∀ γ₀ (e : ℝ) (L : Laws (subSig n)),
    (∀ q, ok q.1 q.2 → 0 < q.2 → ∀ μ ∈ L q, μ.prob {a | ¬Correct ε γ₀ q.1 q.2 a} ≤ e) →
    t.prob L (fun v => ¬ApproxSmooth ε (latL B) (4 * γ₀) (fam v)) ≤ .ofReal (9 * n ^ 4 * e)

variable {ε : ℝ} {B : List (QVec n)}

/-! ## Step 1 -/

/-- The removals end with the longest prefix whose last number in `g` is at most `t²`. -/
private theorem exists_out_removal (t : ℚ) (g : List ℚ) (B : List (QVec n)) : ∃ j ≤ B.length,
    (Alg.loop (removal t g) B).Out ⊤ (B.take j) ∧ (∀ i, i + 1 = j → g.getD i 0 ≤ t ^ 2) ∧
      ∀ i, j ≤ i → i < B.length → t ^ 2 < g.getD i 0 := by
  induction B using List.reverseRecOn with
  | nil => exact ⟨0, le_rfl, .stop (by simp [removal]), nofun, nofun⟩
  | append_singleton B b ih =>
    by_cases long : t ^ 2 < g.getD B.length 0
    · obtain ⟨j, le, out, short, removed⟩ := ih
      rw [← List.take_append_of_le_length (l₂ := [b]) le] at out
      refine ⟨j, by simp [le.trans], .more (by simp [removal, -List.getD_eq_getElem?_getD, long]) out, short,
        fun i le lt => ?_⟩
      obtain lt | rfl : i < B.length ∨ i = B.length := by simp at lt; omega
      exacts [removed i le lt, long]
    · refine ⟨_, le_rfl, ?_, fun i e => ?_, fun i le lt => absurd lt le.not_gt⟩
      · exact List.take_length ▸ .stop (by simp [removal, -List.getD_eq_getElem?_getD, long])
      · obtain rfl : i = B.length := by simpa using e
        exact not_lt.1 long

/-- The removals end. -/
theorem out_removals (t : ℚ) (B : List (QVec n)) : (removals t B).Out ⊤ (strip t B) := by
  obtain ⟨j, -, out, -⟩ := exists_out_removal t (.ofFn (gsSq (gramL B))) B
  have out : (removals t B).Out ⊤ (B.take j) := ⟨_, out_step.2 rfl, out⟩
  exact (show _ = strip t B from out.val_eq.symm) ▸ out

/-- What remains is the longest prefix whose last Gram-Schmidt norm is at most `t`. -/
theorem exists_strip_eq (t : ℚ) (B : List (QVec n)) : ∃ j ≤ B.length, strip t B = B.take j ∧
    (∀ i : Fin B.length, i + 1 = j → gsSq (gramL B) i ≤ t ^ 2) ∧
      ∀ i : Fin B.length, j ≤ i → t ^ 2 < gsSq (gramL B) i := by
  obtain ⟨j, le, out, short, removed⟩ := exists_out_removal t (.ofFn (gsSq (gramL B))) B
  have out : (removals t B).Out ⊤ (B.take j) := ⟨_, out_step.2 rfl, out⟩
  exact ⟨j, le, out.val_eq, fun i e => by simpa using short i e, fun i le => by simpa using removed i le i.2⟩

theorem strip_prefix (t : ℚ) (B : List (QVec n)) : strip t B <+: B :=
  have ⟨_, _, e, _⟩ := exists_strip_eq t B; e ▸ List.take_prefix ..

theorem Indep.prefix (h : Indep B) {C : List (QVec n)} (hC : C <+: B) : Indep C ∧ IsSaturated (latL C) (latL B) ∧
    maxGramSchmidtNorm (fam C) ≤ maxGramSchmidtNorm (fam B) ∧ (IsSiegelReduced (fam B) → IsSiegelReduced (fam C)) :=
  List.prefix_iff_eq_take.1 hC ▸ h.take _

theorem strip_last {t : ℚ} (ht : 0 ≤ t) (h : Indep B) (r : Fin (strip t B).length) (e : r + 1 = (strip t B).length) :
    ‖gramSchmidt ℝ (fam (strip t B)) r‖ ≤ t := by
  obtain ⟨j, hj, e', short, -⟩ := exists_strip_eq t B
  generalize strip t B = C at *
  subst e'
  refine le_of_sq_le_sq (h := ?_) (by exact_mod_cast ht)
  rw [fam_take, gramSchmidtVector_castLE, ← h.isGram.gsSq_eq]
  exact_mod_cast short _ (by simpa [hj] using e)

theorem gsMax_strip_le {t : ℚ} (ht : 0 ≤ t) (h : Indep B) (red : IsSiegelReduced (fam B)) :
    maxGramSchmidtNorm (fam (strip t B)) ≤ √2 ^ (n - 1) * t := by
  obtain ⟨h', -, -, red'⟩ := h.prefix (strip_prefix t B)
  by_cases e : (strip t B).length = 0
  · exact maxGramSchmidtNorm_le (by positivity) fun i => (i.cast e).elim0
  · have last : (strip t B).length - 1 + 1 = (strip t B).length := by omega
    exact (red' red).maxGramSchmidtNorm_le_of_last (r := ⟨_, Nat.sub_one_lt e⟩) last
      (strip_last ht h _ last) h'.length_le

/-- Proof of Theorem 4.5 (b): the removals keep the term of the smoothing filtration, by Proposition 3.3 (c). -/
theorem smoothTerm_le_strip {t : ℚ} (hε : 0 < ε) (hε' : ε < 1) (ht : 0 < t) (h : Indep B) :
    smoothTerm ε (latL B) (integerSmoothing ε * t) ≤ latL (strip t B) := by
  obtain ⟨j, hj, e, -, removed⟩ := exists_strip_eq t B
  have η : 0 < integerSmoothing ε := etaZ_pos hε
  rw [e, show latL (B.take j) = _ from congrArg spannedLattice (fam_take B j)]
  refine smoothTerm_le_take hε hε' (by positivity) h.isBasis _ fun i hi => mul_lt_mul_of_pos_left ?_ η
  have long : (t ^ 2 : ℝ) < gsSq (gramL B) i := mod_cast removed i (by simpa [hj] using hi)
  rw [h.isGram.gsSq_eq] at long
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) long

end QL.P02
