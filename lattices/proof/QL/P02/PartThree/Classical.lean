/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.PartThree.Main
import QL.P02.Cut.Text
import QL.Text.Alg.Runs.History
import QL.P02.Hidden
import QL.P02.Iterate.Coins
public import QLStatement.P02.EndsThree
public import QL.P02.PartThree.Input
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Proposition 23.1: DilateReduce with the classical subroutine -/

public section

namespace QL.P02

open Alg Real Euclid Common End Matrix Submodule

attribute [local instance] Ties.upward

variable {n : ℕ}

/-- The answers of the changed subroutine: `[]` if the lattice is smooth at `c d`, or a nearly orthogonal vector. -/
@[expose] def emptyAns (ε ε' c : ℝ) : AllowedAnswers (subSig n) := fun x a => PairOk x ∧
  (a = some (.inl []) ∧ IsSmooth ε' (c * x.2) (latL x.1) ∨ ∃ v, a = some (.inr v) ∧ Correct ε 0 x.1 x.2 a)

/-- Answers that are correct, except that a list may be replaced by another one. -/
@[expose] def listAns (ε γ₀ : ℝ) : AllowedAnswers (subSig n) := fun x a => Correct ε γ₀ x.1 x.2 a ∨
  (∃ S, a = some (.inl S)) ∧ ∃ U, Correct ε γ₀ x.1 x.2 (some (.inl U))

/-- Corollary 5.4 (b) in dimension `n`: a smooth lattice is spanned by its vectors of norm less than `√(2n) s`. -/
private theorem span_short_eq {ε' s : ℝ} {B : List (QVec n)} (h : Indep B) (ne : B ≠ []) (hε' : 0 < ε') (hs : 0 < s)
    (small : (1 + ε') ^ n - 1 ≤ 0.009) (smooth : IsSmooth ε' s (latL B)) :
    span ℝ {x | x ∈ latL B ∧ ‖x‖ < √(2 * n) * s} = linearSpan (latL B) := by
  have rank_le : latticeRank (latL B) ≤ n := h.rk_latL ▸ h.length_le
  have short := smooth.span_short hε' hs h.isLat (h.rk_latL ▸ List.length_pos_iff.2 ne)
    (le_trans (by gcongr; linarith) small)
  exact le_antisymm (span_mono fun _ hx => hx.1)
    (short.ge.trans (span_mono fun _ hx => ⟨hx.1, hx.2.trans_le (by gcongr)⟩))

/-- If the lattice is smooth, the pair has a correct answer with the label (Spanning vectors). -/
theorem exists_correct_of_isSmooth {ε ε' s γ₀ : ℝ} {B : List (QVec n)} {d : ℚ} (h : Indep B) (ne : B ≠ [])
    (hε' : 0 < ε') (hs : 0 < s) (small : (1 + ε') ^ n - 1 ≤ 0.009) (smooth : IsSmooth ε' s (latL B))
    (le : √(2 * n) * s ≤ γ₀ * (integerSmoothing ε * d)) : ∃ U, Correct ε γ₀ B d (some (.inl U)) := by
  obtain ⟨t, short, span_t, indep⟩ := exists_linearIndependent ℝ {x | x ∈ latL B ∧ ‖x‖ < √(2 * n) * s}
  choose! coord _ vecR_coord using fun x (hx : x ∈ latL B) => exists_of_mem_latL hx
  let U := indep.setFinite.toFinset.toList.map coord
  have mem_U {u} : u ∈ U ↔ ∃ x ∈ t, coord x = u := by simp [U]
  have range_U : Set.range (fam U) = t := by
    rw [range_fam]
    refine Set.ext fun x => ⟨?_, fun hx => ⟨coord x, mem_U.2 ⟨x, hx, rfl⟩, vecR_coord x (short hx).1⟩⟩
    rintro ⟨u, hu, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_U.1 hu
    rwa [vecR_coord y (short hy).1]
  refine ⟨U, fun u hu => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_U.1 hu
    rw [vecR_coord x (short hx).1]
    exact ⟨(short hx).1, (short hx).2.le.trans le⟩
  · exact (congrArg (span ℝ) range_U).trans
      (span_t.trans ((span_short_eq h ne hε' hs small smooth).trans (sp_latL B)))

/-- The calls that DilateReduce makes and the basis that it returns do not depend on the lists. -/
theorem out_cut_lists {ε γ₀ : ℝ} {D fix} {B : List (QVec n)} {d : ℚ}
    {o} (h : (cutWith D fix B d).Out (listAns ε γ₀) o) :
    ∃ o', (cutWith D fix B d).Out (correctAns ε γ₀) o' ∧ o.map (·.2.1) = o'.map (·.2.1) := by
  obtain ⟨⟨A, B', J⟩, reach, out⟩ := h
  have reach' : Reach (correctAns ε γ₀) (cutRound D fix d) (1, B, 0) (A, B', J) := by
    refine Relation.ReflTransGen.mono ?_ _ _ reach
    rintro ⟨A, B, J⟩ s o
    obtain ⟨ne, lt, a, a0, ok | ⟨⟨_, ⟨⟩⟩, -⟩, rfl⟩ := out_cutRound_inl o
    exact out_cutRound.2 ⟨(out_cutRound.1 o).1, .inr ⟨ne, _, ok, by simp [cutNext, a0, lt]⟩⟩
  obtain ⟨first, e | ⟨ne, a, ok | ⟨⟨S, rfl⟩, U, ok⟩, e⟩⟩ := out_cutRound.1 out
  · exact ⟨o, ⟨_, reach', out_cutRound.2 ⟨first, .inl e⟩⟩, rfl⟩
  · exact ⟨o, ⟨_, reach', out_cutRound.2 ⟨first, .inr ⟨ne, a, ok, e⟩⟩⟩, rfl⟩
  · obtain rfl := Sum.inr.inj e
    exact ⟨_, ⟨_, reach', out_cutRound.2 ⟨first, .inr ⟨ne, _, ok, rfl⟩⟩⟩, rfl⟩

/-- Hence Theorem 4.5 (c) applies to the basis. -/
theorem sure_cut_lists {ε γ₀ : ℝ} {D fix ok} {B : List (QVec n)} {d : ℚ} (spec : CutSpec ε D fix ok B d) :
    (cutWith D fix B d).Sure (listAns ε γ₀) fun o => ∃ y ∈ o, Indep y.2.1 ∧ IsSaturated (latL y.2.1) (latL B) ∧
      smoothTerm ε (latL B) (integerSmoothing ε * d) ≤ latL y.2.1 := fun o h => by
  obtain ⟨o', h', e⟩ := out_cut_lists h
  obtain ⟨A, B', S, rfl, h₁, h₂, h₃, -⟩ := spec.out γ₀ o' h'
  obtain ⟨y, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨y, rfl, h₁, h₂, h₃⟩

theorem emptyAns.listAns {ε ε' c : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (hc : 0 < c) (small : (1 + ε') ^ n - 1 ≤ 0.009) {x a}
    (h : emptyAns (n := n) ε ε' c x a) : listAns ε (√(2 * n) * c / integerSmoothing ε) x a := by
  obtain ⟨ok, ⟨rfl, sm⟩ | ⟨v, rfl, h⟩⟩ := h
  · have d0 : (0 : ℝ) < x.2 := mod_cast ok.2
    refine .inr ⟨⟨_, rfl⟩, exists_correct_of_isSmooth ok.1.indep ok.1.ne hε' (by positivity) small sm (le_of_eq ?_)⟩
    field_simp [(etaZ_pos hε).ne']
  · exact .inl h

theorem sure_cut_emptyAns {ε ε' c : ℝ} {B : List (QVec n)} {d : ℚ} (hn : 2 ≤ n) (hε : 0 < ε) (hε₁ : ε < 1)
    (hε' : 0 < ε') (hc : 0 < c) (small : (1 + ε') ^ n - 1 ≤ 0.009) (h : Indep B) (hd : 0 < d) :
    (cut B d).Sure (emptyAns ε ε' c) fun o => ∃ y ∈ o, Indep y.2.1 ∧
      IsSaturated (latL y.2.1) (latL B) ∧ smoothTerm ε (latL B) (integerSmoothing ε * d) ≤ latL y.2.1 ∧
        IsSmooth ε' (c * (2 * d)) (latL y.2.1) := fun o out => by
  have spec := cut_spec hn hε hε₁ h hd
  obtain ⟨y, rfl, h₁, h₂, h₃⟩ := sure_cut_lists spec o (out.mono fun _ _ => emptyAns.listAns hε hε' hc small)
  refine ⟨y, rfl, h₁, h₂, h₃, sure_cut_smooth spec hε' (by positivity) (fun C U g => ?_) _ out _ _ _ rfl⟩
  obtain ⟨-, ⟨-, sm⟩ | ⟨_, ⟨⟩, -⟩⟩ := g
  exact_mod_cast sm

/-- PAPER. P02 Proposition 23.1 (b): the family of subspaces that a list gives is nondecreasing and takes finitely many
values. -/
theorem family_monotone_finite {n : ℕ} (y : List (ℚ × List (RatVector n))) :
    Monotone (family y) ∧ (Set.range (family y)).Finite := by
  refine ⟨fun r r' le => span_mono fun _ ⟨z, hz, radius, v⟩ => ⟨z, hz, radius.trans le, v⟩, ?_⟩
  refine ((List.finite_toSet y.sublists).image fun l => span ℝ {x | ∃ z ∈ l, ∃ v ∈ z.2, x = toSpace v}).subset
    ?_
  rintro _ ⟨r, rfl⟩
  refine ⟨y.filter fun z => (z.1 : ℝ) ≤ r, List.mem_sublists.2 List.filter_sublist, ?_⟩
  simp [family, and_assoc]

/-- The entry of the output of `allCuts` for the number `d`. -/
structure CutEntry (ε ε' c : ℝ) (B : List (QVec n)) (d : ℚ) (z : ℚ × List (QVec n)) : Prop where
  radius : z.1 = d / 2
  indep : Indep z.2
  le : latL z.2 ≤ latL B
  term_le : smoothTerm ε (latL B) (integerSmoothing ε * d) ≤ latL z.2
  smooth : IsSmooth ε' (c * (2 * d)) (latL z.2)

section
variable {ε ε' c r : ℝ} {B : List (QVec n)} {y : List (ℚ × List (QVec n))} (h : Indep B)
  (entries : List.Forall₂ (CutEntry ε ε' c B) (scaleList (lll B)) y) (hr : 0 < r)
include h entries hr

/-- The vectors of norm at most `r` lie in the lattice that DilateReduce returns for some `d ≤ 2r`. -/
private theorem mem_family (hε : 0 < ε) (hε₁ : ε < 1) {x} (hx : x ∈ latL B) (short : ‖x‖ ≤ r) : x ∈ family y r := by
  obtain ⟨indep, same, len, reduced, -⟩ := h.lll
  have lat := h.isLat
  have η_pos := etaZ_pos hε
  have hs : 0 < integerSmoothing ε * r := by positivity
  have mem_term : x ∈ smoothTerm ε (latL B) (integerSmoothing ε * r) := mem_smoothTerm hε hε₁ lat hs hx (by gcongr)
  set i := latticeRank (smoothTerm ε (latL B) (integerSmoothing ε * r))
  obtain zero | pos := i.eq_zero_or_pos
  · rw [(lat.mono (smoothTerm_le ..)).rk_eq_zero_iff.1 zero] at mem_term
    exact mem_term ▸ zero_mem _
  have le_rank : i ≤ latticeRank (latL B) := lat.rk_mono (smoothTerm_le ..)
  have min_le : smMin ε (latL B) i ≤ integerSmoothing ε * r := (smMin_le_iff hε hε₁ lat pos le_rank hs).2 le_rfl
  obtain ⟨min_pos, rank_le⟩ := (isLeast_smMin hε hε₁ lat pos le_rank).1
  rw [smoothTerm_eq_of_rk_le hε lat min_pos min_le rank_le] at mem_term
  obtain ⟨j, hj, lower, upper⟩ :=
    (exists_scale hε hε₁ lat (same ▸ indep.isBasis) reduced).1 _ pos (by rwa [len, ← h.isBasis.latticeRank_eq])
  obtain ⟨z, hz, entry⟩ := Crypto.forall₂_mem_left entries ((mem_scaleList indep).2 ⟨j, rfl, hj⟩)
  have mem_cut : x ∈ latL z.2 := entry.term_le (smoothTerm_mono hε lat min_pos (by push_cast; exact lower) mem_term)
  have radius_le : z.1 ≤ r := by
    rw [entry.radius]
    push_cast
    linarith [le_of_mul_le_mul_left (upper.trans (by linarith : _ ≤ integerSmoothing ε * (2 * r))) η_pos]
  exact (spanL_le (W := family y r)).2 (fun u hu => subset_span ⟨z, hz, radius_le, u, hu, rfl⟩)
    ((sp_latL _).le (subset_span mem_cut))

omit hr in
/-- The lattices that DilateReduce returns for `d ≤ 2r` are spanned by vectors of norm at most `√(2n) 4c r`. -/
private theorem family_le (hε' : 0 < ε') (small : (1 + ε') ^ n - 1 ≤ 0.009) (hc : 0 < c) :
    family y r ≤ span ℝ {x | x ∈ latL B ∧ ‖x‖ ≤ √(2 * n) * (4 * c) * r} := by
  refine span_le.2 ?_
  rintro _ ⟨z, hz, radius_le, v, hv, rfl⟩
  obtain ⟨d, hd, entry⟩ := Crypto.forall₂_mem_right entries hz
  have d_pos : (0 : ℝ) < d := mod_cast pos_of_mem_scaleList h.lll.1 hd
  have d_le : (d : ℝ) ≤ 2 * r := by
    rw [entry.radius] at radius_le
    push_cast at radius_le
    linarith
  have spans := span_short_eq entry.indep (List.ne_nil_of_mem hv) hε' (by positivity) small entry.smooth
  refine span_mono ?_ (spans.ge (subset_span (fam_mem_latL hv)))
  refine fun x hx => ⟨entry.le hx.1, ?_⟩
  calc ‖x‖ ≤ √(2 * n) * (c * (2 * d)) := hx.2.le
    _ ≤ √(2 * n) * (c * (2 * (2 * r))) := by gcongr
    _ = _ := by ring

end

theorem sure_allCuts {ε ε' c : ℝ} {B : List (QVec n)} (hn : 2 ≤ n) (hε : 0 < ε) (hε₁ : ε < 1) (hε' : 0 < ε')
    (small : (1 + ε') ^ n - 1 ≤ 0.009) (hc : 0 < c) (h : Indep B) : (allCuts B).Sure (emptyAns ε ε' c) fun y => ∀ r > 0,
      span ℝ {x | x ∈ latL B ∧ ‖x‖ ≤ r} ≤ family y r ∧
        family y r ≤ span ℝ {x | x ∈ latL B ∧ ‖x‖ ≤ √(2 * n) * (4 * c) * r} := by
  obtain ⟨indep, same, -⟩ := h.lll
  have entries : (allCuts B).Sure (emptyAns ε ε' c) (List.Forall₂ (CutEntry ε ε' c B) (scaleList (lll B))) := by
    refine .compute_bind sure_lllList (.mapA fun d hd => ?_)
    refine (sure_cut_emptyAns hn hε hε₁ hε' hc small indep (pos_of_mem_scaleList indep hd)).bind ?_
    rintro _ ⟨y, rfl, indep', sat, term_le, smooth⟩
    exact .step ⟨rfl, indep', same ▸ sat.le, same ▸ term_le, smooth⟩
  exact entries.mono fun y hy r hr =>
    ⟨span_le.2 fun x hx => mem_family h hy hr hε hε₁ hx.1 hx.2, family_le h hy hε' small hc⟩

theorem calls_allCuts {B : List (QVec n)} (hn : 2 ≤ n) (h : Indep B) :
    (allCuts B).wp ((Laws.on ⊤).fn 1) 0 0 ≤ (9 * n ^ 4 : ℕ) := by
  have calls d (hd : d ∈ scaleList (lll B)) :=
    (cut_spec hn one_half_pos one_half_lt_one h.lll.1 (pos_of_mem_scaleList h.lll.1 hd)).calls
  have rank_le : (lll B).length ≤ n := h.lll.1.length_le
  have count_le : (scaleList (lll B)).length ≤ n * (2 * n + 1) := (length_scaleList_le _).trans (by gcongr)
  refine h.out_lllList.computed.wp_laws.trans_le ?_
  refine (wp_mapA (T := (3 * n ^ 2 + 1 : ℕ)) fun d hd => ?_).trans ?_
  · exact calls d hd
  simp only [add_zero]
  norm_cast
  calc _ ≤ n * (2 * n + 1) * (3 * n ^ 2 + 1) := by gcongr
    _ ≤ _ := by logs [2 * n + 1 ≤ 2.5 * (n : ℝ), 3 * (n : ℝ) ^ 2 + 1 ≤ 3.25 * n ^ 2]

theorem asks_allCuts {B : List (QVec n)} (hn : 2 ≤ n) (h : Indep B) : (allCuts B).Asks ⊤ PairOk :=
  .compute_bind sure_lllList
    (.mapA fun _ hd => .bind (asks_cut hn h.lll.1 (pos_of_mem_scaleList h.lll.1 hd)) fun _ _ => .step)

theorem caller_allCuts {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B) (two : ∀ i, 2 ≤ n i)
    (basis : ∀ i, Common.HasIndependentColumns (B i)) : Caller Γ fun i => allCuts (cols (B i)) := by
  have hn : PolyU Γ n := hB.un_dim
  have indep (i) : Indep (cols (B i)) := indep_cols.2 (basis i)
  have reduced := poly_lll hn (poly_cols_sq hB) indep
  have run := small_cut_pairs (Γ := Γ.ext _ fun i d => d ∈ scaleList (lll (cols (B i)))) hn.weaken reduced.weaken
    (fun p => (indep p.1).lll.1) (fun p => two p.1) .var fun p => pos_of_mem_scaleList (indep p.1).lll.1 p.2.2
  have pairs := (Small.mem (poly_scaleList hn reduced fun i => (indep i).lll.1)).bind
    (β := fun i => List (QVec (n i)) × ℚ) run
  have asked i : (allCuts (cols (B i))).Asks ⊤ fun x =>
      ∃ d, ∃ _ : d ∈ scaleList (lll (cols (B i))), (cut (lll (cols (B i))) d).Asked ⊤ x :=
    .compute_bind sure_lllList (.mapA fun d hd => .bind (fun _ asked => ⟨d, hd, asked⟩) fun _ _ => .step)
  refine ⟨fun ans hs => ?_, fun i => asks_allCuts (two i) (indep i), pairs.mono asked⟩
  refine .bind_share (brisk_lllList hn (poly_cols_sq hB) indep).compute
    (fun _ _ out => sure_lllList _ (out_compute.1 out)) fun hL => ?_
  refine .mapA (poly_scaleList hn.weaken hL fun p => (indep p.1).lll.1) (.bind ?_ (.step _ (by poly)))
  exact swift_cut hn.weaken.weaken hL.weaken (fun p => (indep p.1.1).lll.1) (fun p => two p.1.1) .var
    (fun p => pos_of_mem_scaleList (indep p.1.1).lll.1 p.2.2) (hs.le Ctx.Le.refl.ext.ext)

theorem SubLaw.mono {α ε ε₁ : ℚ} {good good' : AllowedAnswers (subSig n)} {O} (h : SubLaw α ε ε₁ good O)
    (le : ∀ x y, good x y → good' x y) : SubLaw α ε ε₁ good' O :=
  ⟨fun x hx => (PMF.pr_mono _ fun y => mt (le x y)).trans (h.right x hx), h.sound⟩

/-- The answers of the classical subroutine. -/
abbrev classAns (I : Lwe) : AllowedAnswers (subSig n) :=
  emptyAns (I.epsQ n) (2 / 3 * I.epsQ n) (√(2 * n) * (2 * etaUp (I.epsQ n)) / I.α)

section
variable {I : Lwe} (h : I.Numbers n)
include h

private theorem subLaw_classical [Rounding] [Rounding.Allowed] {ε₁ : ℚ} (hε : 0 < ε₁ ∧ ε₁ < 1)
    (big : I.Large constC' n) (hq : √2 ^ n ≤ I.q) {T}
    (hT : I.Distinguishes T) {O} (runs : (I.par n ε₁).RunsAsk (·.classical) T O) :
    SubLaw (n := n) I.α (I.epsQ n) ε₁ (classAns I) O := by
  have ok := h.ok hε
  have holds x (hx : PairOk x) :=
    (ok.step hx).holds (write := fun _ _ _ => .nil) T fun _ => .pure (0 : Coefficients _)
  refine ⟨fun x hx => ?_, fun x hx large ε' hε rough =>
    runs x hx _ (by positivity) ((holds x hx).sound large ε' hε rough).2⟩
  have wrong := (holds x hx).classical (h.pairLarge big hx) (ok.one_round hq hx) hT
  refine (PMF.pr_mono _ fun y => mt fun c => And.intro hx ?_).trans
    (runs x hx _ (by positivity [ok.ε₁_pos]) wrong)
  obtain ⟨e, sm⟩ | ⟨v, rfl, c⟩ := c
  · have scale : √(2 * n) * (2 * etaUp (I.epsQ n)) / I.α * x.2 = √(2 * n) * stepRho (I.epsQ n) x.2 / I.α := by
      rw [stepRho]
      push_cast
      ring
    exact .inl ⟨e, scale ▸ sm⟩
  · exact .inr ⟨v, rfl, ok.correct hx c⟩

private theorem small_eps : (1 + 2 / 3 * I.epsQ n : ℝ) ^ n - 1 ≤ 0.009 := by
  have small : (n * I.epsQ n : ℝ) ≤ 1 / 10 ^ 5 := h.okHalf.mul_ε_le
  linarith [one_add_pow_sub_one_le (x := 2 / 3 * I.epsQ n) (n := n) (by positivity) (by linarith)]

private theorem factor_pos : (0 : ℝ) < √(2 * n) * (2 * etaUp (I.epsQ n)) / I.α := by
  have eta_pos : (0 : ℝ) < etaUp (I.epsQ n) := (etaZ_pos h.okHalf.ε_pos).trans_le h.okHalf.etaUp_mem.1
  exact div_pos (by positivity) h.α_pos

variable {B : RatMatrix n n} (hB : Common.HasIndependentColumns B)
include hB

/-- The proof of Theorem 18.1 applies. -/
private theorem prob_one (big : I.Large constC' n) {s : ℚ} (hs : 0 < s) {O}
    (law : SubLaw (n := n) I.α (I.epsQ n) (failure 8 2 n) (classAns I) O) :
    (((cut (cols B) (sideScale (I.epsQ n) s)).bind fun o => .pure (o.map (·.2.1))).prob (.one O)
      fun o => ¬∃ y ∈ o, Between I constC constC' B s y) ≤ .ofReal (3 / 4 * 2⁻¹ ^ n) := by
  have ε_pos : (0 : ℝ) < I.epsQ n := h.okHalf.ε_pos
  have d_pos : 0 < sideScale (I.epsQ n) s := (h.okHalf.sideScale_mem hs).1
  have spec := cut_spec h.two_le ε_pos h.okHalf.ε_lt (indep_cols.2 hB) d_pos
  have lists := law.mono fun _ _ => emptyAns.listAns ε_pos (by positivity) (factor_pos h) (small_eps h)
  rw [prob_bind_pure]
  refine prob_cut_le h big hB d_pos lists fun o out => ?_
  obtain ⟨y, rfl, indep, sat, term_le⟩ := sure_cut_lists spec o (out.mono fun _ _ h => h.1)
  have smooth := sure_cut_smooth spec h.eps_mem.1 (scale_le h hs).1 (fun C V g => g.2 ⟨V, rfl⟩) _ out _ _ _ rfl
  exact ⟨_, rfl, between_of h hs indep sat term_le hB smooth⟩

private theorem sure_all : ((allCuts (cols B)).bind fun y => .pure (some y)).Sure (classAns I) fun o =>
    ∃ y ∈ o, ∀ r > 0, span ℝ {x | x ∈ Common.latticeOf B ∧ ‖x‖ ≤ r} ≤ family y r ∧ family y r ≤
      span ℝ {x | x ∈ Common.latticeOf B ∧ ‖x‖ ≤ (24 : ℕ) * n * integerSmoothing (I.eps constC n) / I.α * r} := by
  have ε_pos : (0 : ℝ) < I.epsQ n := h.okHalf.ε_pos
  have eta_le : etaUp (I.epsQ n) ≤ 3 / 2 * integerSmoothing (I.eps constC n) :=
    h.okHalf.etaUp_mem.2.trans (by gcongr; exact etaZ_anti h.eps_mem.1 h.eps_mem.2.1)
  refine (sure_allCuts h.two_le ε_pos h.okHalf.ε_lt (by positivity) (small_eps h) (factor_pos h)
    (indep_cols.2 hB)).bind fun y hy => .pure ⟨y, rfl, fun r hr => ?_⟩
  rw [lat_eq_latL]
  refine ⟨(hy r hr).1, (hy r hr).2.trans (span_mono fun x hx => And.intro hx.1 (hx.2.trans ?_))⟩
  calc _ = √(2 * n) * √(2 * n) * 8 * etaUp (I.epsQ n) / I.α * r := by ring
    _ ≤ √(2 * n) * √(2 * n) * 8 * (3 / 2 * integerSmoothing (I.eps constC n)) / I.α * r := by gcongr
    _ = 24 * n * integerSmoothing (I.eps constC n) / I.α * r := by rw [mul_self_sqrt (by positivity)]; ring

private theorem prob_all {O} (law : SubLaw (n := n) I.α (I.epsQ n) (failure 9 4 n) (classAns I) O) {P}
    (sure : ((allCuts (cols B)).bind fun y => .pure (some y)).Sure (classAns I) P) :
    ((allCuts (cols B)).bind fun y => .pure (some y)).prob (.one O) (¬P ·) ≤ .ofReal (3 / 4 * 2⁻¹ ^ n) := by
  have ind := indep_cols.2 hB
  have asks : ((allCuts (cols B)).bind fun y => .pure (some y)).Asks ⊤ PairOk :=
    .bind (asks_allCuts h.two_le ind) fun _ _ => .pure
  refine (prob_le_of_sure sure (fun x o μ e => (show μ = O x from e) ▸ law.right x (asks x o))
    (calls_allCuts h.two_le ind)).trans_eq ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← total_failure h.two_le]
  norm_cast

end

/-- An instance of the classical results; `q ≥ 2^(n/2)`. -/
structure InstAsk : Type where
  n : ℕ
  I : Lwe
  B : RatMatrix n n
  num : I.Numbers n
  wide : √2 ^ n ≤ I.q
  basis : Common.HasIndependentColumns B

theorem InstAsk.given : let Γ := told (fun z : InstAsk => z.I.ratio + z.I.k + z.I.p) fun z => (z.I.numbers, z.B)
    Poly Γ InstAsk.B ∧ LweCtx Γ InstAsk.n InstAsk.I := by
  intro Γ
  have hx : Poly Γ fun z : InstAsk => (z.I.numbers, z.B) := Poly.given.snd (Γ := Γ)
  exact ⟨hx.snd, lweCtx_told (·.num) hx.snd.un_dim hx.fst⟩

/-- P02 Proposition 23.1: (a), (b); for all choices of Appendix B.2 that are allowed and are computed in polynomial
time. -/
theorem exists_classical [Rounding] [Rounding.Fast] :
    ∃ᵈ (s : MadeAfter) (s' : MadeAfter), End.Classical s.oalg s'.oalg constC constC' 24 := by
  have classical {c k} (hc : 2 ≤ c) (z : InstAsk) (x) (hx : PairOk x) :
      ((z.I.par z.n (failure c k z.n)).step x).classical.Asks ⊤ (·.isLeft) :=
    have ok := z.num.ok (failure_mem (k := k) z.num.two_le hc)
    (ok.step hx).asks_classical (ok.one_round z.wide hx)
  let Γ := told (fun z : InstAsk × {s : ℚ // 0 < s} => z.1.I.ratio + z.1.I.k + z.1.I.p) fun z =>
    (z.1.I.numbers, z.1.B, z.2.1)
  have hx : Poly Γ fun z : InstAsk × {s : ℚ // 0 < s} => (z.1.I.numbers, z.1.B, z.2.1) := Poly.given.snd (Γ := Γ)
  have hB := hx.snd.fst
  have hs := hx.snd.snd
  have hI := lweCtx_told (·.1.num) hB.un_dim hx.fst
  obtain ⟨P, H⟩ := hI.exists_oalg 8 2 (by norm_num) ((hI.caller_cut hB (·.1.basis) hs
    (·.2.2)).map (g := fun _ o => o.map (·.2.1)) (by poly)) (s := (·.classical))
    Job.Given.classical (fun z => classical (by norm_num) z.1) fun h => Lwe.poly_bound h.fst
  obtain ⟨hB, hI⟩ := InstAsk.given
  obtain ⟨P', H'⟩ := hI.exists_oalg 9 4 (by norm_num)
    ((caller_allCuts hB (·.num.two_le) (·.basis)).map (g := fun _ => some) (.some .var)) (s := (·.classical))
    Job.Given.classical (classical (by norm_num)) fun h => Lwe.poly_bound h.fst
  refine ⟨P, P', ⟨rfl, rfl⟩, _, inferInstance, Picks.allowed_bits, fun n I B h big hq hB => ?_⟩
  have law {c k} (hc : 2 ≤ c) {T} (hT : I.Distinguishes T) {O} :=
    subLaw_classical h (failure_mem (k := k) h.two_le hc) big hq hT (O := O)
  obtain ⟨executes, runs⟩ := H' ⟨n, I, B, h, hq, hB⟩
  refine ⟨fun s hs => (H (⟨n, I, B, h, hq, hB⟩, ⟨s, hs⟩)).imp_right fun runs T hT => ?_, executes, fun T hT => ?_⟩
  · exact runs T _ _ (by positivity) fun _ answers => prob_one h hB big hs (law (by norm_num) hT answers)
  · exact runs T _ _ (by positivity) fun _ answers => prob_all h hB (law (by norm_num) hT answers) (sure_all h hB)

end QL.P02
