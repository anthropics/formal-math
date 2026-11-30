/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartThree.Input
public import QLStatement.P02.EndsThree
import QL.Text.Alg.Runs.History
import QL.Lattice.Smoothing.Closure
import QL.P02.QKit
import QL.Num.Logs.Basic

/-! # Paper 2, Theorems C and 18.1: Corollary 4.6 and DilateReduce with the subroutine Sub

The hypothesis `kit.Fits 𝒢` says that the kit describes the set of gates `𝒢`.
`Rounding.Fast` says that the choices of Appendix B.2 are allowed and are computed in polynomial time. -/

public section

namespace QL.P02

open Alg Common Real Euclid End Matrix

attribute [local instance] Ties.upward

variable {n : ℕ} {G : Type} [Gates G] [Gates.Matrices G]

/-! ## Theorem C -/

theorem prob_scalesOn (hn : 2 ≤ n) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {ε ε₁ γ : ℝ} (hε : 0 < ε)
    (hε' : ε < 1) {O : ∀ x, PMF ((subSig n).Answer x)}
    (right : ∀ x, PairOk x → (O x).prob {y | ¬Correct ε γ x.1 x.2 y} ≤ ε₁)
    {P : (Fin n → RatVector n) → Prop}
    (hP : ∀ v, ApproxSmooth ε (Common.latticeOf B) (4 * γ) (fam v) → P (toFn v)) :
    ((scalesOn B).prob (.one O) fun o => ¬∃ v ∈ o, P v) ≤ .ofReal (9 * n ^ 4 * ε₁) := by
  have spec := scales_spec hn hε hε' (indep_cols.2 hB)
  rw [scalesOn, prob_bind_pure]
  refine (prob_mono fun v _ wrong approx => wrong ⟨_, rfl, hP v (lat_eq_latL B ▸ approx)⟩).trans ?_
  refine spec.prob γ ε₁ (.one O) fun x admissible pos μ e => ?_
  obtain rfl : μ = O x := e
  exact right x ⟨admissible, pos⟩

theorem caller_scalesOn {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B) (two : ∀ i, 2 ≤ n i)
    (basis : ∀ i, Common.HasIndependentColumns (B i)) : Caller Γ fun i => scalesOn (B i) := by
  have hn : PolyU Γ n := hB.un_dim
  have indep (i) : Indep (cols (B i)) := indep_cols.2 (basis i)
  have caller : Caller Γ fun i => scales (cols (B i)) := ⟨fun _ => swift_scales hn (poly_cols_sq hB) indep two,
    fun i => (scales_spec (two i) one_half_pos one_half_lt_one (indep i)).asks,
    small_scales_pairs hn (poly_cols_sq hB) indep two⟩
  poly [Caller.map, scalesOn]

/-- The proof of Theorem C, for answers of Sub that are correct with the factor `6 c n / α`; it works with `ε̃`, which
suffices as `η_ε̃ ≤ η_ε`. -/
theorem prob_spans {I : Lwe} (h : I.Numbers n) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {c : ℕ}
    {ε₁ : ℝ} {O : ∀ x, PMF ((subSig n).Answer x)}
    (right : ∀ x, PairOk x → (O x).prob {y | ¬Correct (I.epsQ n) (6 * c * n / I.α) x.1 x.2 y} ≤ ε₁) :
    ((scalesOn B).prob (.one O) fun o => ¬∃ v ∈ o, Common.AreIndependentLatticeVectors B v ∧
      Covers B ((constC * c : ℕ) * n / I.α) (I.eps constC n) v ∧
      (SmoothingFiltration n (I.eps constC n) ((constC * c : ℕ) * n / I.α)).IsSolution B v ∧
      (MinimaFiltration n ((constC * c : ℕ) * n * √(logb 2 (I.base n)) / I.α)).IsSolution B v) ≤
        .ofReal (9 * n ^ 4 * ε₁) := by
  obtain ⟨eps_pos, eps_le, -⟩ := h.eps_mem
  have ok := h.okHalf
  refine prob_scalesOn h.two_le hB ok.ε_pos ok.ε_lt right fun v hv => ?_
  have factor_le : 4 * (6 * c * n / I.α : ℝ) ≤ (constC * c : ℕ) * n / I.α :=
    calc 4 * (6 * c * n / I.α : ℝ) = 24 * c * n / I.α := by ring
      _ ≤ _ := by
        rw [Nat.cast_mul]
        gcongr
        norm_num [constC]
  have smooth : ApproxSmooth (I.eps constC n) (Common.latticeOf B) ((constC * c : ℕ) * n / I.α) (fam v) :=
    .mono ⟨hv.toIsFull, fun s hs x hx => hv.span_le s hs x (smoothTerm_mono_eps eps_pos.le eps_le _ _ hx)⟩ factor_le
  have covers : Covers B ((constC * c : ℕ) * n / I.α) (I.eps constC n) (toFn v) := fun L' sub ne x hx =>
    have eta_le : smoothingParameter (I.epsQ n) L' ≤ smoothingParameter (I.eps constC n) L' :=
      eta_anti ((isLat_latP B).mono sub) eps_pos eps_le
    spanLe_mono' _ (mul_le_mul factor_le eta_le (eta_nonneg ..) (by positivity))
      (hv.covers ok.ε_pos ok.ε_lt hB L' sub ne x hx)
  refine ⟨smooth.toIsFull.toFn hB, covers, smooth.sol hB,
    ((hv.approxMinima ok.ε_pos ok.ε_lt (isLat_latP B)).mono ?_).sol hB⟩
  calc _ ≤ 4 * (6 * c * n / I.α) * (40 * √(logb 2 (I.base n))) := by gcongr; exact h.etaZ_le
    _ = 960 * c * n * √(logb 2 (I.base n)) / I.α := by ring
    _ ≤ _ := by
      rw [Nat.cast_mul]
      gcongr
      norm_num [constC]

theorem total_failure (hn : 2 ≤ n) : (9 * n ^ 4 * (3 / 4 * failure 9 4 n) : ℝ) = 3 / 4 * 2⁻¹ ^ n := by
  have total : (9 * n ^ 4 * failure 9 4 n : ℝ) = 2⁻¹ ^ n := by logs [failure]
  rw [mul_left_comm, total]

/-- P02 Theorem C, for the text and for every error bound `ε₁` in its proof. -/
theorem LweCtx.realized_spans [Rounding] [Rounding.Fast] [HMode] [Phase] [Among] [Turns] [Turns.Built] {Γ : Ctx}
    {n a o : Γ.ι → ℕ} {I : Γ.ι → Lwe} {ε₁ : Γ.ι → ℚ} {B : ∀ i, RatMatrix (n i) (n i)} (h : LweCtx Γ n I)
    (hε : Poly Γ ε₁) (mem : ∀ i, 0 < ε₁ i ∧ ε₁ i < 1) (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o)
    (solver : Poly Γ fun i => (I i).solver) (hB : Poly Γ B) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    Realized Γ a o (fun i => (I i).subP (ε₁ i) (scalesOn (B i))) fun i β μ =>
      (bif (I i).solver then (I i).Solves (β.orc _ _) else (I i).Distinguishes (β.test _)) →
      ∀ good : _ → Prop, (∀ v, SpansAll (I i) constC (B i) v → good v) →
        μ.prob {o | ¬∃ v ∈ o, good v} ≤ 9 * n i ^ 4 * (3 / 4 * ε₁ i) := by
  refine (h.realized hε mem hΓ ha ho solver (caller_scalesOn hB (fun i => (h.num i).two_le) basis)).imp
    fun _ does => does.imp fun i β μ answered given good le => ?_
  obtain ⟨O, law, dist⟩ := answered given
  have spans := prob_spans (c := 1) (h.num i) (basis i) (by rw [Nat.cast_one, mul_one]; exact law.right)
  refine dist.below.pr_le (by positivity [(mem i).1])
    ((prob_mono fun _ _ wrong ⟨v, hv, all⟩ => wrong ⟨v, hv, le v ?_⟩).trans spans)
  simpa only [mul_one, SpansAll, Lwe.base] using all

/-- An instance of Theorem C, with the circuit. -/
structure InstC (G : Type) [Gates G] : Type where
  n : ℕ
  I : Lwe
  B : RatMatrix n n
  C : Common.QuantumCircuit G
  num : I.Numbers n
  basis : Common.HasIndependentColumns B
  reads : I.Reads C

/-- P02 Theorem C, on the machine. -/
theorem exists_theoremC [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ s : MadeBoxAfter, TheoremC 𝒢.Gate s.prog constC := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let G := 𝒢.Gate
  let Γ := boxCtx (fun z : InstC G => z.I.ratio) (fun z => (z.I, z.B)) (·.C)
  have hx : Poly Γ fun z : InstC G => (z.I, z.B) := boxCtx_given.input
  have hB : Poly Γ InstC.B := hx.snd
  have hI : LweCtx Γ InstC.n InstC.I := lweCtx_box (·.num) (·.reads) hB.un_dim hx.fst
  obtain ⟨ok, -, -, ha, ho⟩ : BoxGiven Γ _ _ _ := boxCtx_given
  obtain ⟨s, H⟩ := Realized.exists_prog worded (A := fun _ z => z.I.subP (failure 9 4 z.n) (scalesOn z.B))
    (hI.realized_spans (poly_failure hI.hn 9 4) (fun z => failure_mem z.num.two_le (by norm_num)) ok ha ho
      (Lwe.poly_solver hx.fst) hB (·.basis))
    (·.reads.wf) (hI.hn.un_add (.const (UnaryNumber.mk 2))) fun h => Lwe.poly_ratio h.fst
  refine ⟨s, _, inferInstance, inferInstance, ⟨τ, .machine⟩, inferInstance, inferInstance, Picks.allowed_bits,
    fun n I B C f h g hB => ?_⟩
  obtain ⟨obeys, closed⟩ := H ⟨n, I, B, C, h, hB, g.reads h⟩
  refine ⟨obeys, closed f _ fun _ μ near => near.likely (half_pow_add_two n) fun _ spans => ?_⟩
  rw [f.orc_box, f.test_box] at spans
  exact (spans g.2 _ fun _ => id).trans_eq (total_failure h.two_le)

/-! ## Theorem 18.1 -/

theorem asks_cut (hn : 2 ≤ n) {B : List (QVec n)} (h : Indep B) {d : ℚ} (hd : 0 < d) : (cut B d).Asks ⊤ PairOk := by
  intro x asked
  obtain ⟨admissible, scale⟩ := (cut_spec hn one_half_pos one_half_lt_one h hd).asks x asked
  exact ⟨admissible, scale ▸ mul_pos two_pos hd⟩

/-- The lattice that DilateReduce returns is `{0}`, or the image under `A⁻¹` of a lattice whose pair was answered by a
list. -/
theorem sure_cut_last {D fix} {ans : AllowedAnswers (subSig n)} {B : List (QVec n)} {d : ℚ} :
    (cutWith D fix B d).Sure ans fun o =>
    ∀ A B' S, o = some (A, B', S) → ∃ C, CutPoint D fix ans B d A C ∧ B' = C.map (A⁻¹ *ᵥ ·) ∧
      (C = [] ∨ ∃ U, ans (C, 2 * d) (some (.inl U))) := by
  rintro o ⟨⟨A, C, J⟩, r, h⟩ A' B' S rfl
  obtain ⟨e, h⟩ | ⟨-, y, hy, h⟩ := (out_cutRound.1 h).2
  · obtain ⟨rfl, rfl, rfl⟩ : A' = A ∧ B' = [] ∧ S = [] := by simpa using h
    exact ⟨[], ⟨C, J, r, .inr (.inr e.symm)⟩, rfl, .inl rfl⟩
  · match y, hy, h with
    | some (.inl U), hy, h =>
      obtain ⟨rfl, rfl, -⟩ : A' = A ∧ B' = (reduce fix d C).map (A⁻¹ *ᵥ ·) ∧ _ := by simpa [cutNext] using h
      exact ⟨_, ⟨C, J, r, .inr (.inr rfl)⟩, rfl, .inr ⟨U, hy⟩⟩
    | none, _, h => simp [cutNext] at h
    | some (.inr a), _, h =>
      simp only [cutNext] at h
      split_ifs at h
      simp at h

/-- If `M` is smooth whenever its pair is answered by a list, then so is the lattice that DilateReduce returns. -/
theorem sure_cut_smooth {ε ε' s : ℝ} {D fix ok} {B : List (QVec n)} {d : ℚ} (spec : CutSpec ε D fix ok B d)
    (hε : 0 < ε') (hs : 0 < s) {ans : AllowedAnswers (subSig n)}
    (h : ∀ C U, ans (C, 2 * d) (some (.inl U)) → IsSmooth ε' s (latL C)) :
    (cutWith D fix B d).Sure ans fun o => ∀ A B' S, o = some (A, B', S) → IsSmooth ε' s (latL B') := by
  refine sure_cut_last.mono fun o ho A B' S e => ?_
  obtain ⟨C, ⟨C', J, r, pt⟩, rfl, rfl | ⟨U, hU⟩⟩ := ho A B' S e
  · exact (show latL ([] : List (QVec n)) = ⊥ by simp [latL, spannedLattice]) ▸ isSmooth_bot ε' s
  obtain ⟨indep, hA, -, shrinks⟩ := spec.any A C ⟨C', J, .mono (fun _ _ => Out.mono fun _ _ _ => trivial) _ _ r, pt⟩
  obtain ⟨indep', image⟩ := indep.map (A := A⁻¹) (isUnit_nonsing_inv_det _ hA)
  rw [← one_mul s]
  exact (h C U hU).of_img hε hs one_pos indep.isLat (A := lin (matR A⁻¹)) (fun y _ => by simpa using shrinks y)
    indep'.isLat image.ge fun y hy => Submodule.subset_span (image.le hy)

theorem latOf_eq (U : List (QVec n)) : End.latOf U = latL U := by rw [latL, spannedLattice, range_fam]; rfl

theorem free_iff {U : List (QVec n)} : End.Free U ↔ Indep U := indep_iff_rat.symm

/-- The scale is computed once, before the rounds of DilateReduce. -/
theorem LweCtx.caller_cut {Γ : Ctx} {n I} (h : LweCtx Γ n I) {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B)
    (basis : ∀ i, Common.HasIndependentColumns (B i)) {s : Γ.ι → ℚ} (hs : Poly Γ s) (pos : ∀ i, 0 < s i) :
    Caller Γ fun i => cut (cols (B i)) (sideScale ((I i).epsQ (n i)) (s i)) := by
  have indep (i) : Indep (cols (B i)) := indep_cols.2 (basis i)
  have scale_pos (i) : 0 < sideScale ((I i).epsQ (n i)) (s i) := ((h.num i).okHalf.sideScale_mem (pos i)).1
  have hd : Poly Γ fun i => sideScale ((I i).epsQ (n i)) (s i) := by poly [sideScale, h.eps]
  refine ⟨fun ans small => ?_, by poly [asks_cut], by poly [small_cut_pairs]⟩
  poly [swift_cut]

/-- The failure probabilities of the calls that DilateReduce makes add up to at most `2^(-n)`. -/
private theorem calls_mul_le (hn : 3 ≤ n) : (3 * n ^ 2 + 1 : ℕ) * (failure 8 2 n + 8⁻¹ ^ n : ℝ) ≤ 2⁻¹ ^ n := by
  have first : (3 * n ^ 2 + 1 : ℕ) * (failure 8 2 n : ℝ) ≤ 2⁻¹ ^ n / 2 := by logs [failure]
  have second : (3 * n ^ 2 + 1 : ℕ) * (8⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ n / 2 := by
    logs [3 * (n : ℝ) ^ 2 + 1 ≤ 3.12 * n ^ 2]
  linarith

section
variable {I : Lwe} (h : I.Numbers n) {B : RatMatrix n n} {s : ℚ}
include h

/-- The scale at which the lattices of the pairs `(B, 2d)` are smooth is at most `s'`, by way of `12 √(2n) s / α`. -/
theorem scale_le (hs : 0 < s) : 0 < √(2 * n) * stepRho (I.epsQ n) (2 * sideScale (I.epsQ n) s) / I.α ∧
    √(2 * n) * stepRho (I.epsQ n) (2 * sideScale (I.epsQ n) s) / I.α ≤ constC' * √n * s / I.α := by
  obtain ⟨d_pos, lower, upper⟩ := h.okHalf.sideScale_mem hs
  obtain ⟨le_rho, rho_le⟩ := h.okHalf.rho_mem (mul_pos two_pos d_pos)
  have s_pos : (0 : ℝ) < s := mod_cast hs
  push_cast at le_rho rho_le
  have rho_pos : (0 : ℝ) < stepRho (I.epsQ n) (2 * sideScale (I.epsQ n) s) := by linarith
  have rho_le' : (stepRho (I.epsQ n) (2 * sideScale (I.epsQ n) s) : ℝ) ≤ 12 * s := by linarith
  refine ⟨by positivity, ?_⟩
  calc _ ≤ √(2 * n) * (12 * s) / I.α := by gcongr
    _ = 12 * √2 * √n * s / I.α := by rw [sqrt_mul zero_le_two]; ring
    _ ≤ _ := by
      gcongr
      exact le_trans (by interval) le_constC'

theorem between_of (hs : 0 < s) {U : List (QVec n)} (ind : Indep U) (sat : IsSaturated (latL U) (latL (cols B)))
    (le : smoothTerm (I.epsQ n) (latL (cols B)) (integerSmoothing (I.epsQ n) * sideScale (I.epsQ n) s) ≤ latL U)
    (hB : Common.HasIndependentColumns B) (sm : IsSmooth (I.eps constC n)
      (√(2 * n) * stepRho (I.epsQ n) (2 * sideScale (I.epsQ n) s) / I.α) (latL U)) :
    Between I constC constC' B s U := by
  obtain ⟨eps_pos, eps_le, -⟩ := h.eps_mem
  obtain ⟨scale_pos, scale_le⟩ := scale_le h hs
  rw [Between, latOf_eq, lat_eq_latL]
  refine ⟨free_iff.2 ind, sat.le, sat.mem, ?_,
    le_smoothTerm_of_isSmooth sat.le (sm.mono eps_pos scale_pos ind.isLat scale_le)⟩
  calc smoothTerm (I.eps constC n) (latL (cols B)) s ≤ smoothTerm (I.epsQ n) (latL (cols B)) s :=
        smoothTerm_mono_eps eps_pos.le eps_le _ _
    _ ≤ _ := smoothTerm_mono h.okHalf.ε_pos (indep_cols.2 hB).isLat (mod_cast hs)
        (h.okHalf.sideScale_mem hs).2.1
    _ ≤ latL U := le

/-- The two events of the proof: all answers are `good`, and lists are answers for smooth lattices only. -/
theorem prob_cut_le (big : I.Large constC' n) (hB : Common.HasIndependentColumns B) {d : ℚ} (d₀ : 0 < d)
    {good : AllowedAnswers (subSig n)} {O} (law : SubLaw I.α (I.epsQ n) (failure 8 2 n) good O) {P}
    (sure : (cut (cols B) d).Sure (fun x y => good x y ∧ ((∃ U, y = some (.inl U)) →
      IsSmooth (I.eps constC n) (√(2 * n) * stepRho (I.epsQ n) x.2 / I.α) (latL x.1))) P) :
    (cut (cols B) d).prob (.one O) (¬P ·) ≤ .ofReal (3 / 4 * 2⁻¹ ^ n) := by
  have indep := indep_cols.2 hB
  have calls := (cut_spec h.two_le one_half_pos one_half_lt_one indep d₀).calls
  refine (prob_le_of_sure (e := 3 / 4 * failure 8 2 n + 3 / 4 * 8⁻¹ ^ n) sure (fun x asked μ e => ?_) calls).trans ?_
  · obtain rfl : μ = O x := e
    have hx : PairOk x := asks_cut h.two_le indep d₀ x asked
    by_cases smooth : IsSmooth (I.eps constC n) (√(2 * n) * stepRho (I.epsQ n) x.2 / I.α) (latL x.1)
    · calc _ ≤ (O x).prob {y | ¬good x y} := PMF.pr_mono _ fun y => mt fun right => ⟨right, fun _ => smooth⟩
        _ ≤ _ := (law.right x hx).trans (le_add_of_nonneg_right (by positivity))
    · calc _ ≤ (O x).prob ({y | ¬good x y} ∪ {y | ∃ U, y = some (.inl U)}) := PMF.pr_mono _ fun y hy => by
            by_contra neither
            exact hy ⟨not_not.1 fun c => neither (.inl c), fun c => (neither (.inr c)).elim⟩
        _ ≤ _ := (PMF.pr_union_le ..).trans
            (add_le_add (law.right x hx) (law.sound x hx (h.pairLarge big hx) _ h.eps_mem.2.2 smooth))
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← mul_add, mul_left_comm]
    gcongr
    exact calls_mul_le (h.three_le big)

theorem prob_sides (big : I.Large constC' n) (hB : Common.HasIndependentColumns B) (hs : 0 < s) {O}
    (law : SubLaw (n := n) I.α (I.epsQ n) (failure 8 2 n) (correctAns (I.epsQ n) (6 * n / I.α)) O) :
    ((sides B (sideScale (I.epsQ n) s)).prob (.one O) fun o => ¬∃ y ∈ o, BetweenShort I constC constC' B s y) ≤
      .ofReal (3 / 4 * 2⁻¹ ^ n) := by
  obtain ⟨d_pos, -, scale_le'⟩ := h.okHalf.sideScale_mem hs
  have spec := cut_spec h.two_le h.okHalf.ε_pos h.okHalf.ε_lt (indep_cols.2 hB) d_pos
  rw [sides, prob_bind_step]
  refine prob_cut_le h big hB d_pos law fun o out => ?_
  obtain ⟨A, U, S, rfl, indep, sat, term_le, short, spans⟩ := spec.out _ o (out.mono fun _ _ h => h.1)
  obtain ⟨indep', sub, spans'⟩ := pickBasis_spec S
  have smooth := sure_cut_smooth spec h.eps_mem.1 (scale_le h hs).1 (fun C V g => g.2 ⟨V, rfl⟩) _ out _ _ _ rfl
  refine ⟨_, rfl, between_of h hs indep sat term_le hB smooth, free_iff.2 indep',
    indep'.length_eq indep (spans'.trans spans),
    fun v hv => ⟨latOf_eq U ▸ (short v (sub.subset hv)).1, (short v (sub.subset hv)).2.trans ?_⟩⟩
  calc _ ≤ 2 * (6 * n / I.α : ℝ) * (2 * s) := by gcongr
    _ = 24 * n / I.α * s := by ring
    _ ≤ _ := by gcongr; exact le_constC'

end

/-- An instance of Theorem 18.1, with the circuit. -/
private structure InstSides (G : Type) [Gates G] : Type extends InstC G where
  s : ℚ
  pos : 0 < s

/-- P02 Theorem 18.1. -/
theorem exists_sides [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ s : MadeBoxAfter, Sides 𝒢.Gate s.prog constC constC' := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let G := 𝒢.Gate
  let Γ := boxCtx (fun z : InstSides G => z.I.ratio) (fun z => (z.I, z.B, z.s)) (·.C)
  have hx : Poly Γ fun z : InstSides G => (z.I, z.B, z.s) := boxCtx_given.input
  have hB : Poly Γ fun z : InstSides G => z.B := hx.snd.fst
  have hs : Poly Γ InstSides.s := hx.snd.snd
  have hI : LweCtx Γ (fun z : InstSides G => z.n) fun z : InstSides G => z.I :=
    lweCtx_box (·.num) (·.reads) hB.un_dim hx.fst
  have caller : Caller Γ fun z : InstSides G => sides z.B (sideScale (z.I.epsQ z.n) z.s) :=
    (hI.caller_cut hB (·.basis) hs (·.pos)).bind (fun _ => .step _ (by poly)) fun _ _ => .step
  obtain ⟨ok, -, -, ha, ho⟩ : BoxGiven Γ _ _ _ := boxCtx_given
  obtain ⟨Q, H⟩ := Realized.exists_prog worded
    (A := fun _ z => z.I.subP (failure 8 2 z.n) (sides z.B (sideScale (z.I.epsQ z.n) z.s)))
    (hI.realized (poly_failure hI.hn 8 2) (fun z => failure_mem z.num.two_le (by norm_num)) ok ha ho
      (Lwe.poly_solver hx.fst) caller)
    (·.reads.wf) (hI.hn.un_add (.const (UnaryNumber.mk 2))) fun h => Lwe.poly_ratio h.fst
  refine ⟨Q, _, inferInstance, inferInstance, ⟨τ, .machine⟩, inferInstance, inferInstance, Picks.allowed_bits,
    fun n I B s C f h g hB hs => ?_⟩
  obtain ⟨obeys, closed⟩ := H ⟨⟨n, I, B, C, h, hB, g.reads h⟩, s, hs⟩
  refine ⟨obeys, fun big => closed f _ fun _ μ near => near.likely (half_pow_add_two n) fun _ answered => ?_⟩
  rw [f.orc_box, f.test_box] at answered
  obtain ⟨O, law, dist⟩ := answered g.2
  exact dist.below.pr_le (by positivity) (prob_sides h big hB hs law)

end QL.P02
