/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Height.Matrix
import QL.P03.Descent.Basic
import QL.P02.Cut.Poly
import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
public import QLStatement.P03.PartTwo
import QL.P02.Solutions
import QL.P03.Peel.Peeling
public import QLStatement.P02.Lemmas.Notions
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Rat.Sizes
import QL.Lattice.Smoothing.Bounds

/-! # Paper 3, Proposition 16.4: the filtration by minima from algorithms as in Definition 15.2 -/

public section

namespace QL.P03

open P02 Euclid Real Matrix
open QL.Common (Ask askAns MinimaFiltration)
open scoped ENNReal

attribute [local instance] P02.Ties.upward

variable {n : ℕ}

/-! ## The subroutine -/

/-- The number of rounds. -/
noncomputable abbrev spanRounds (g g' : ℚ) (B : List (QVec n)) (d : ℚ) : ℕ := roundsAbove (spanFloor g g' d) B

/-- The factors are at least `1`, and `(C, d)` is an admissible pair. -/
@[sign] structure SubOk (g g' : ℚ) (C : List (QVec n)) (d : ℚ) : Prop extends Admissible C d where
  one_le : 1 ≤ g
  one_le' : 1 ≤ g'
  pos : 0 < d

variable {g g' d : ℚ} {A H : EReal} {B : RatMatrix n n} {C : List (QVec n)} {𝒪 : Common.RandomFunction TransQ TransA}
  {bd : TransQ → ℕ}

namespace SubOk

variable (h : SubOk g g' C d)
include h

private theorem reals : (1 : ℝ) ≤ g ∧ (1 : ℝ) ≤ g' ∧ (0 : ℝ) < d :=
  mod_cast And.intro h.one_le (And.intro h.one_le' h.pos)

private theorem floor_pos : (0 : ℝ) < spanFloor g g' d := by logs [spanFloor, h.one_le, h.one_le', h.pos]

/-- `1 ≤ a₀ - lg (g g' d) ≤ 2` -/
private theorem floor_mem : logb 2 (spanFloor g g' d) - logb 2 (g * g' * d) ∈ Set.Icc 1 2 := by
  have gap : logb 2 (spanFloor g g' d) - logb 2 (g * g' * d) = 1 := by logs [spanFloor, h.one_le, h.one_le', h.pos]
  exact ⟨gap.ge, gap.trans_le one_le_two⟩

private theorem level_pos (i : ℕ) : 0 < spanLevel g' d i := by logs [spanLevel, h.one_le', h.pos]

private theorem lg_factor : logb 2 (2 ^ (0.01 : ℝ) * g) = logb 2 g + 0.01 := by logs [h.one_le]

/-- The number `t` of round `i` lies in the window of Descent, with `h + 0.01` in place of `h`. -/
private theorem level_mem (i : ℕ) :
    logb 2 (spanFloor g g' d) + i - logb 2 (2 ^ (0.01 : ℝ) * g) - 1.01 ≤ logb 2 (spanLevel g' d i) ∧
      logb 2 (spanLevel g' d i) ≤ logb 2 (spanFloor g g' d) + i - logb 2 (2 ^ (0.01 : ℝ) * g) - 1 := by
  have lower : 1 ≤ 100 * logb 2 1.007 := by interval
  have upper : 50 * logb 2 1.007 ≤ 1 := by interval
  logs [spanLevel, spanFloor, h.one_le, h.one_le', h.pos]

private theorem mul_level_le (i : ℕ) :
    (2 : ℝ) ^ (0.01 : ℝ) * g * spanLevel g' d i ≤ 2 ^ (logb 2 (spanFloor g g' d) + i - 1) := by
  logs [(h.level_mem i).2, h.level_pos i, h.one_le]

private theorem fits : Fits C C (logb 2 (spanFloor g g' d) + spanRounds g g' C d) := by
  have pos : 0 < maxGramSchmidtNorm (fam C) := h.indep.maxGramSchmidtNorm_pos h.ne
  refine ⟨h.indep.isBasis, ?_⟩
  rw [← logb_le_iff_le_rpow one_lt_two pos, ← sub_le_iff_le_add', ← logb_div pos.ne' h.floor_pos.ne']
  exact (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))

/-- There are at most `n` rounds. -/
private theorem rounds_le : spanRounds g g' C d ≤ n := by
  have bounded : maxGramSchmidtNorm (fam C) ≤ √2 ^ (n - 1) * d := h.bounded.le
  have one_le : 1 ≤ n := (List.length_pos_iff.2 h.ne).trans_le h.indep.length_le
  have pos : 0 < maxGramSchmidtNorm (fam C) := h.indep.maxGramSchmidtNorm_pos h.ne
  have lg_le : logb 2 (maxGramSchmidtNorm (fam C)) ≤ logb 2 d + (n - 1) / 2 := by logs [h.pos]
  have lg_d : logb 2 d ≤ logb 2 (g * g' * d) := by logs [h.one_le, h.one_le', h.pos]
  refine max_le one_le (Nat.ceil_le.2 ?_)
  rw [logb_div pos.ne' h.floor_pos.ne']
  linarith [h.floor_mem.1, n.cast_nonneg (α := ℝ)]

/-- At most `n` rounds with at most `7 n + 4` runs of the algorithm `ℛ`. -/
private theorem wp_le {L : Laws (Ask TransQ TransA)} {p : (Ask TransQ TransA).Query → ℝ≥0∞} {τ : ℝ≥0∞}
    (hp : ∀ x, p (.inr x) ≤ 1) :
    (subByTrans g g' (C, d)).wp (L.fn p) τ 0 ≤
      τ + (τ + n * (τ + ((7 * n + 4 : ℕ) * (n * τ + τ + 1 + τ) + τ))) := by
  have rounds := descent_wp (R := transVia 7) (g' := g') (j := 7 * n + 4) (P := trivialP) (L := L) (p := p) (τ := τ)
    (x := 0) (y := n * τ + τ + 1)
    h.indep h.fits (fun i _ _ => h.mul_level_le i) (fun _ _ _ _ _ => le_rfl) fun _ B _ fits out => by
      obtain rfl := Option.some.inj out
      grw [wp_transVia_le hp, Indep.length_le fits.basis.indep]
  grw [add_zero, h.rounds_le] at rounds
  exact Alg.wp_tick_le.trans (add_le_add_right rounds _)

/-- The answers other than `⊥` are correct with factor `4 g g'`. -/
private theorem correct {a : DescOut n} (ha : Descended C (logb 2 (spanFloor g g' d)) (spanRounds g g' C d)
    (fun i => 2 ^ (-(logb 2 (spanFloor g g' d) + i) + logb 2 (2 ^ (0.01 : ℝ) * g) + logb 2 g' + 1.01 : ℝ)) a) :
    Correct (1 / 12) (4 * g * g') C d (some (a.map id fun (_, _, y) => y)) := by
  obtain ⟨g1, g1', d0⟩ := h.reals
  have η : 1 ≤ integerSmoothing (1 / 12) := one_le_etaZ (by norm_num) le_rfl
  obtain v | ⟨i, _, y⟩ := a
  · obtain ⟨full, short⟩ := ha
    refine ⟨fun u hu => ⟨latL_le.1 (Submodule.span_le.2 (Set.range_subset_iff.2 full.mem)) u hu,
      (short u hu).trans ?_⟩, (full.span_eq h.indep.isLat).trans (sp_latL C)⟩
    calc (2 : ℝ) ^ logb 2 (spanFloor g g' d) ≤ 4 * g * g' * d := by logs [h.floor_mem.2]
      _ ≤ 4 * g * g' * (integerSmoothing (1 / 12) * d) := by gcongr; exact le_mul_of_one_le_left d0.le η
  · obtain ⟨one_le, -, -, mem, ne, short⟩ := ha
    have lt : ‖toSpace y‖ < integerSmoothing (1 / 12) / (integerSmoothing (1 / 12) * d) :=
      calc ‖toSpace y‖ ≤ 2 ^ (1.02 : ℝ) * g * g' * 2 ^ (-(logb 2 (spanFloor g g' d) + i)) := short.trans_eq (by logs)
        _ < 1 / d := by logs [h.floor_mem.1]
        _ = _ := by field_simp
    have orth : Submodule.span ℝ _ ≤ LinearMap.ker (innerₗ _ (toSpace y)) := Submodule.span_le.2
      (inner_eq_zero_of_mem_smoothTerm (ε := 1 / 12) (by norm_num) (by norm_num) h.indep.isLat (by positivity) mem lt)
    refine ⟨ne, sp_latL C ▸ mem.1, fun w hw => ?_⟩
    rw [show inner ℝ (toSpace y) w = 0 from orth hw, abs_zero]
    positivity

/-- In each round the input of the algorithm `ℛ` satisfies the bounds, by (15.1). -/
private theorem bounds (hA : (n * (logb 2 g + 2) : ℝ) ≤ A) (hH : (logb 2 g + 2 : ℝ) ≤ H) {i : ℕ} {B : List (QVec n)}
    (hB : Fits C B (logb 2 (spanFloor g g' d) + i)) :
    area (fam B) (logb 2 (spanLevel g' d i)) ≤ A ∧ height (fam B) (logb 2 (spanLevel g' d i)) ≤ H := by
  have lg0 : 0 ≤ logb 2 g := logb_nonneg one_lt_two h.reals.1
  have len : B.length = C.length := hB.basis.latticeRank_eq.symm.trans h.indep.rk_latL
  obtain ⟨height, area⟩ := trivial_bounds (h := logb 2 g + 0.01) hB.basis.indep
    (List.length_pos_iff.1 (len ▸ List.length_pos_iff.2 h.ne)) hB.gs (by positivity) (h.lg_factor ▸ (h.level_mem i).1)
  have rank : (B.length : ℝ) ≤ n := mod_cast Indep.length_le hB.basis.indep
  exact ⟨(EReal.coe_le_coe (by nlinarith)).trans hA, (EReal.coe_le_coe (by linarith)).trans hH⟩

end SubOk

private theorem mul_half_pow_le (hn : 2 ≤ n) : (n : ℝ) * 2⁻¹ ^ (7 * n + 4) ≤ 2⁻¹ ^ (2 * n) / (9 * n ^ 4) := by
  logs [n ≤ 2 ^ n]

private theorem SubOk.prob (h : SubOk g g' C d) (hn : 2 ≤ n)
    (h𝒪 : (𝒪.clip bd).Solves (TransferUpTo g g' A H n) (1 / 2)) (hA : (n * (logb 2 g + 2) : ℝ) ≤ A)
    (hH : (logb 2 g + 2 : ℝ) ≤ H) : (subByTrans g g' (C, d)).prob (Common.askLaws bd 𝒪.spec)
      (¬Correct (1 / 12) (4 * g * g') C d ·) ≤ .ofReal (2⁻¹ ^ (2 * n) / (9 * n ^ 4)) := by
  have g0 : (0 : ℝ) ≤ g := zero_le_one.trans h.reals.1
  have hR : Transfers (Common.askLaws bd 𝒪.spec) (transVia (n := n) 7) (2 ^ (0.01 : ℝ) * g) g' A H (· = C.length) :=
    (nonsquare h𝒪 g0).mono le_rfl le_rfl le_rfl le_rfl fun r e => e ▸ ⟨List.length_pos_iff.2 h.ne, h.indep.length_le⟩
  have sure := descent_kinds (R := transVia 7) (j := 7 * n + 4) (P := trivialP) (ans := (Common.askLaws bd 𝒪.spec).ans)
    h.indep h.fits (le_max_left ..) (one_le_mul_of_one_le_of_one_le (one_le_rpow one_le_two (by norm_num)) h.reals.1)
    h.reals.2.1 fun i _ _ => ⟨h.level_pos i, h.level_mem i⟩
  have fails := descent_prob (j := 7 * n + 4) (P := trivialP) (e := fun _ => 0) h.indep h.fits hR
    (fun i _ _ => ⟨h.level_pos i, h.mul_level_le i⟩) fun i _ _ B hB =>
      (Alg.prob_eq_zero (.pure fun no => no ⟨B, rfl, hB.basis, h.bounds hA hH hB⟩)).le
  refine Alg.wp_tick_le.trans ((zero_add _).trans_le (le_trans (Alg.prob_mono (t := descent ..) ?_) (fails.trans ?_)))
  · rintro (_ | a) out wrong
    exacts [rfl, (wrong (h.correct (sure _ out a rfl))).elim]
  · grw [Finset.sum_const_zero, add_zero, h.rounds_le, ← mul_half_pow_le hn, ENNReal.ofReal_mul n.cast_nonneg,
      ENNReal.ofReal_natCast, ofReal_inv_two_pow]

/-! ## The algorithm -/

section
variable (hn : 2 ≤ n) (hg : 1 ≤ g) (hg' : 1 ≤ g')
include hn

private theorem scales_cols (hB : Common.HasIndependentColumns B) :
    ScalesSpec (1 / 12) Admissible (cols B) (scales (cols B)) :=
  scales_spec hn (by norm_num) (by norm_num) (indep_cols.2 hB)

include hg hg'

private theorem subOk (hB : Common.HasIndependentColumns B) {ans q} (asked : (scales (cols B)).Asked ans q) :
    SubOk g g' q.1 q.2 :=
  have ⟨admissible, pos⟩ := (scales_cols hn hB).asks q (asked.mono fun _ _ _ => trivial)
  ⟨admissible, hg, hg', pos⟩

/-- P03 Proposition 16.4, the success probability, with `C = 32`. -/
theorem spansByTrans_prob (h : (𝒪.clip bd).Solves (TransferUpTo g g' A H n) (1 / 2))
    (hA : (n * (logb 2 g + 2) : ℝ) ≤ A) (hH : (logb 2 g + 2 : ℝ) ≤ H) (hB : Common.HasIndependentColumns B) :
    (spansByTrans g g' B).prob (Common.askLaws bd 𝒪.spec)
    (fun o => ¬∃ v ∈ o, (MinimaFiltration n (32 * g * g')).IsSolution B v) ≤
      2⁻¹ ^ n := by
  set e : ℝ := 2⁻¹ ^ (2 * n) / (9 * n ^ 4)
  let L : Laws (subSig n) := fun q => {μ | μ.prob {a | ¬Correct (1 / 12) (4 * g * g') q.1 q.2 a} ≤ e}
  have η : integerSmoothing (1 / 12) ≤ 2 := (etaZ_mem (by norm_num) le_rfl).2.trans (by interval)
  have minima (v) (smooth : ApproxSmooth (1 / 12) (latL (cols B)) (4 * (4 * g * g')) (fam v)) :
      (MinimaFiltration n (32 * g * g')).IsSolution B (toFn v) := by
    have pos : (0 : ℝ) ≤ g * g' := mod_cast (by positivity : 0 ≤ g * g')
    rw [← lat_eq_latL, show 4 * (4 * g * g' : ℝ) = 16 * g * g' by ring] at smooth
    exact ((smooth.approxMinima (by norm_num) (by norm_num) (Common.isLat_latP B)).mono (by nlinarith)).sol hB
  have among (q) (ok : SubOk g g' q.1 q.2) : Alg.Among (subByTrans g g' q) (Common.askLaws bd 𝒪.spec) (L q) := by
    refine .of_below (ans := ⊤) (E := 1 + (1 + n * (1 + (1 + (7 * n + 4) * (n + 3))))) (fun q _ => 𝒪.nonempty_spec q)
      (fun _ _ _ => trivial) ((ok.wp_le fun _ => le_rfl).trans_eq ?_)
      fun μ hμ => hμ.pr_le (by positivity) (ok.prob hn h hA hH)
    push_cast
    ring
  calc _ ≤ ((scales (cols B)).subst (subByTrans g g')).prob (Common.askLaws bd 𝒪.spec)
        fun v => ¬ApproxSmooth (1 / 12) (latL (cols B)) (4 * (4 * g * g')) (fam v) :=
        (Alg.prob_bind_pure _).trans_le (Alg.prob_mono fun v _ no smooth => no ⟨_, rfl, minima v smooth⟩)
    _ ≤ (scales (cols B)).prob L _ :=
        Alg.prob_subst_le fun q asked f => (among q (subOk hn hg hg' hB asked) f).trans le_add_self
    _ ≤ .ofReal (9 * n ^ 4 * e) := (scales_cols hn hB).prob _ e L fun _ _ _ _ => id
    _ = 2⁻¹ ^ (2 * n) := by rw [mul_div_cancel₀ _ (by positivity), ofReal_inv_two_pow]
    _ ≤ 2⁻¹ ^ n := pow_le_pow_of_le_one zero_le (by simp) (by omega)

/-- P03 Proposition 16.4, the number of runs of the algorithm `ℛ`, for every oracle. -/
theorem spansByTrans_count (hB : Common.HasIndependentColumns B) :
    (spansByTrans g g' B).wp ((Laws.on ⊤).fn Common.queryPrice) 0 0 ≤ (9 * n ^ 4 * (n * (7 * n + 4)) : ℕ) :=
  calc _ ≤ (scales (cols B)).wp ((Laws.on ⊤).fn fun _ => (n * (7 * n + 4) : ℕ)) 0 0 :=
        Alg.wp_subst_le_on (Laws.good_top ..) (fun _ _ _ _ => trivial)
          (fun q asked => ((subOk hn hg hg' hB asked).wp_le fun _ => le_rfl).trans_eq (by simp)) 0
    _ ≤ (n * (7 * n + 4) : ℕ) * (scales (cols B)).wp ((Laws.on ⊤).fn 1) 0 0 :=
        Alg.wp_price_le_mul zero_le fun _ _ => (mul_one _).ge
    _ ≤ (n * (7 * n + 4) : ℕ) * (9 * n ^ 4 : ℕ) := mul_le_mul_right (scales_cols hn hB).calls _
    _ = _ := by rw [← Nat.cast_mul, mul_comm]

/-- All inputs of the algorithm `ℛ` are bases of rank in `[1, n]` with a positive number. -/
theorem spansByTrans_asks (hB : Common.HasIndependentColumns B) :
    (spansByTrans g g' B).Asks ⊤
      (Sum.elim ⊤ fun ⟨r, M, T⟩ => 1 ≤ r ∧ r ≤ n ∧ Common.HasIndependentColumns M ∧ 0 < T) := by
  refine .bind (.subst (fun _ _ _ => trivial) (scales_cols hn hB).asks fun q ⟨hq, hd⟩ => .bind
    (fun _ asked => (Alg.not_asked_tick asked).elim) fun _ _ => .step_bind (.step_bind (.bind ?_ fun _ _ => .step)))
    fun _ _ => .pure
  have ok : SubOk g g' q.1 q.2 := ⟨hq, hg, hg', hd⟩
  refine descent_asks (Q := fun _ C => IsBasis (fam C) (latL q.1)) ok.indep ok.fits (fun i _ _ => ok.mul_level_le i)
    (fun _ _ _ C hC _ => .pure fun _ e => Option.some.inj e ▸ hC.basis) fun i _ _ C hC =>
      .bind .none fun M hM => .bind (.ask ⟨?_, Indep.length_le hC.indep, ?_, ok.level_pos i⟩) fun _ _ => .step
  swap
  · exact sure_cholText (Indep.posDef hC.indep) M hM ▸ isBasis_chol hC.indep (by norm_num)
  exact (List.length_pos_iff.2 ok.ne).trans_eq (ok.indep.rk_latL.symm.trans hC.latticeRank_eq)

end

/-! ## Sizes and running times -/

/-- The size of a dual vector of norm at most `2^k`. -/
private theorem bitlen_dual_le (hB : Common.HasIndependentColumns B) {y : QVec n}
    (mem : toSpace y ∈ dual (Common.latticeOf B)) {k s : ℕ} (short : ‖toSpace y‖ ≤ 2 ^ k)
    (hs : leafCount B + k ≤ s) :
    leafCount y ≤ s + s * (4 * (s * (2 * s + s)) + 2 * s + 8) := by
  obtain ⟨d, pos, le, den⟩ := (Ht.of_leafCount B).inv.exists_den
  have entries := leafCount_fun_le _ fun i => leafCount_rat_le_of_le (k := k)
    (((den y (Common.mem_latP_iff_qlat.1 (hB.lat_inv_transpose.ge mem)) i).den_le pos).trans le)
    (mod_cast (Common.abs_le_norm_pt _ i).trans short)
  have rank : n ≤ leafCount B := hB.rank_le_leafCount
  have index : leafCount (Enumeration.list : List (Fin n)) ≤ leafCount B := leafCount_enum_le B.row
  rw [Enumeration.card_fin, Fintype.card_fin] at entries
  refine entries.trans ?_
  gcongr <;> omega

private theorem leafCount_le_transBd {K : ℕ → Prop} {q : TransQ}
    (hq : (Common.Search.all K (Transfer g g' A H)).IsInstance q) {a : TransA q}
    (ha : (Common.Search.all K (Transfer g g' A H)).IsSolution q a) : leafCount a ≤ transBd g g' q := by
  obtain ⟨n, B, T⟩ := q
  obtain ⟨-, hB : Common.HasIndependentColumns B, hT : 0 < T, -⟩ := hq
  have parts :
      leafCount (g, g', (⟨n, B, T⟩ : TransQ)) =
        leafCount g + (leafCount g' + (leafCount n + (leafCount B + leafCount T))) := rfl
  have le (x : ℚ) : (x : ℝ) ≤ 2 ^ leafCount x := (le_abs_self _).trans (cast_abs_le_of_leafCount le_rfl)
  rw [transBd]
  generalize leafCount (g, g', (⟨n, B, T⟩ : TransQ)) = s at *
  have two_le : 2 ≤ s := by
    have := BinaryTree.size_pos (enc B)
    have := BinaryTree.size_pos (enc T)
    unfold leafCount at parts
    omega
  have cube : 2 + 32 * s ^ 3 ≤ (s + 2) ^ 6 :=
    calc _ ≤ 4 ^ 3 * (s + 2) ^ 3 := by nlinarith [Nat.zero_le (s ^ 2), Nat.zero_le (s ^ 3)]
      _ ≤ (s + 2) ^ 3 * (s + 2) ^ 3 := by gcongr; omega
      _ = _ := by ring
  refine le_trans ?_ cube
  obtain v | y := a
  · have short (i) : ‖toSpace (v i)‖ ≤ 2 ^ (leafCount g + leafCount T + 2 * leafCount B) := by
      grw [ha.2 i, le g, le T, ← pow_add, ← Nat.le_add_right]
      exact one_le_two
    calc leafCount (Sum.inl v : TransA ⟨n, B, T⟩) ≤ 2 + leafCount v := by simp [leafCount]
      _ ≤ 2 + 32 * (leafCount B + (leafCount g + leafCount T)) ^ 3 :=
        Nat.add_le_add_left (Common.le_solBd_fun hB ha.1.1 short) 2
      _ ≤ _ := by gcongr; omega
  · obtain ⟨mem, -, short⟩ := ha
    have inv : (T⁻¹ : ℝ) ≤ 2 ^ leafCount T := inv_le_two_pow_of_leafCount hT le_rfl
    replace short : ‖toSpace y‖ ≤ 2 ^ (leafCount g' + leafCount T) := by
      grw [show ‖toSpace y‖ ≤ g' / T from short, div_eq_mul_inv, le g', inv, pow_add]
    refine Nat.add_le_add_left ((bitlen_dual_le hB mem short (s := s) (by omega)).trans ?_) 2
    nlinarith [Nat.mul_le_mul_right (s ^ 2) two_le, Nat.mul_le_mul_right s two_le]

theorem solves_clip {K : ℕ → Prop} {p : ℝ} (h : 𝒪.Solves (.all K (Transfer g g' A H)) p) :
    (𝒪.clip (transBd g g')).Solves (.all K (Transfer g g' A H)) p :=
  (Common.Search.Fits.solves_clip fun _ _ hq ha => leafCount_le_transBd hq ha).2 h

section
variable {Γ : Ctx} {n : Γ.ι → ℕ} {g g' d : Γ.ι → ℚ} {B : ∀ i, RatMatrix (n i) (n i)} {C : ∀ i, List (QVec (n i))}
  {bd : Γ.ι → TransQ → ℕ}

/-- The answers of an algorithm as in Definition 15.2 are read in polynomial time. -/
theorem readable_transBd (hg : Poly Γ g) (hg' : Poly Γ g') :
    Common.Readable Γ (fun _ => TransA) (fun i => transBd (g i) (g' i)) fun _ _ => True := by
  have rank := (Poly.var (Γ := Γ) (α := fun _ => TransQ) (P := fun _ _ => True)).sigma_snd.fst.enum_of_matrix
  exact ⟨by poly [transBd], .sum (.pi rank (.pi rank .rat)) (.pi rank .rat)⟩

private theorem poly_spanRounds (hC : Poly Γ C) (floor : Poly Γ fun i => spanFloor (g i) (g' i) (d i))
    (h : ∀ i, SubOk (g i) (g' i) (C i) (d i)) : Poly Γ fun i => spanRounds (g i) (g' i) (C i) (d i) := by
  have hM : Poly Γ fun i => gsMaxSq (C i) := poly_gsMaxSq hC fun i => (h i).indep
  refine Poly.congr (a := fun i => max 1 (Int.clog 4 (gsMaxSq (C i) / spanFloor (g i) (g' i) (d i) ^ 2)).toNat)
    (by poly) fun i => congrArg _
    (ceil_logb (div_pos ((h i).indep.maxGramSchmidtNorm_pos (h i).ne) (h i).floor_pos) ?_).symm
  rw [Rat.cast_div, Rat.cast_pow, (h i).indep.gsMaxSq_eq, div_pow]

private theorem brisk_descent (hn : PolyU Γ n) (hg : Poly Γ g) (hg' : Poly Γ g') (hC : Poly Γ C) (hd : Poly Γ d)
    (hbd : PBd (Γ.all fun _ => TransQ) fun p => bd p.1 p.2.1) (h : ∀ i, SubOk (g i) (g' i) (C i) (d i))
    (number : Poly Γ fun i => spanRounds (g i) (g' i) (C i) (d i)) :
    Brisk Γ (fun i => askAns (bd i)) fun i => descent (transVia 7) (2 ^ (0.01 : ℝ) * g i) (g' i)
      (7 * n i + 4) trivialP (spanLevel (g' i) (d i)) (C i) (C i) (spanRounds (g i) (g' i) (C i) (d i)) := by
  have rounds := PolyU.of_bd number (hn.bd.of_le fun i => (h i).rounds_le)
  have round : PolyU (Γ.ext (fun _ => ℕ) fun i m => 1 ≤ m ∧ m ≤ spanRounds (g i) (g' i) (C i) (d i)) fun p => p.2.1 :=
    .of_bd .var (rounds.bd.weaken.of_le fun ⟨_, _, _, le⟩ => le)
  have root : PolyRad Γ fun _ => 2 ^ (0.01 : ℝ) := .of_pow (n := fun _ => 100) (.const 2) (.const _)
    (fun _ => by positivity) fun _ => ⟨by norm_num, by rw [← rpow_natCast, ← rpow_mul two_pos.le]; norm_num⟩
  refine Brisk.descent (Q := fun i _ B => IsBasis (fam B) (latL (C i))) hn hC hC (root.mul (.ratCast hg)) (.ratCast hg')
    (by poly) rounds (by poly [spanLevel]) (.pure (.some (.fst .var))) ?_ (fun i => (h i).indep) (fun i => (h i).fits)
    (fun i m _ _ => (h i).mul_level_le m) fun _ _ _ _ _ hB => .pure fun _ e => Option.some.inj e ▸ hB.basis
  exact Brisk.transVia hn.weaken (.un_const 7) (.fst .var) (.snd .var)
    (hbd.le Ctx.Le.refl.ext.all) fun ⟨_, _, _, _, _, basis, _⟩ => basis.indep

private theorem brisk_subByTrans (hn : PolyU Γ n) (hg : Poly Γ g) (hg' : Poly Γ g') (hC : Poly Γ C) (hd : Poly Γ d)
    (hbd : PBd (Γ.all fun _ => TransQ) fun p => bd p.1 p.2.1) (h : ∀ i, SubOk (g i) (g' i) (C i) (d i)) :
    Brisk Γ (fun i => askAns (bd i)) fun i => subByTrans (g i) (g' i) (C i, d i) :=
  .bind .tick <| Feas.step_share (by poly [spanFloor]) fun floor =>
    Feas.step_share (poly_spanRounds hC.weaken⁺ floor fun _ => h _) fun rounds =>
      (brisk_descent hn.weaken⁺ hg.weaken⁺ hg'.weaken⁺ hC.weaken⁺
        hd.weaken⁺ (by exact hbd.le Ctx.Le.refl.ext.ext.ext.all) (fun _ => h _) rounds).bind (.step _ (by poly))

/-- P03 Proposition 16.4, the number of further steps. -/
theorem brisk_spansByTrans (hn : PolyU Γ n) (hg : Poly Γ g) (hg' : Poly Γ g') (hB : Poly Γ B)
    (hbd : PBd (Γ.all fun _ => TransQ) fun p => bd p.1 p.2.1)
    (h : ∀ i, 2 ≤ n i ∧ 1 ≤ g i ∧ 1 ≤ g' i ∧ Common.HasIndependentColumns (B i)) :
    Brisk Γ (fun i => askAns (bd i)) fun i => spansByTrans (g i) (g' i) (B i) := by
  obtain ⟨two_le, g1, g1', basis⟩ : (∀ i, 2 ≤ n i) ∧ (∀ i, 1 ≤ g i) ∧ (∀ i, 1 ≤ g' i) ∧
      ∀ i, Common.HasIndependentColumns (B i) := by
    simpa only [forall_and] using h
  have indep i : Indep (cols (B i)) := indep_cols.2 (basis i)
  let Δ := Γ.ext (fun i => (subSig (n i)).Query) fun i q => (scales (cols (B i))).Asked ⊤ q
  have sub : Brisk Δ (fun p => askAns (bd p.1)) fun p => subByTrans (g p.1) (g' p.1) p.2.1 :=
    brisk_subByTrans hn.weaken hg.weaken hg'.weaken Poly.var.fst Poly.var.snd (hbd.le Ctx.Le.refl.ext.all) fun p =>
        subOk (two_le _) (g1 _) (g1' _) (basis _) p.2.2
  have answers := smallAns_of_pairs (small_scales_pairs hn (poly_cols_sq hB) indep two_le)
    (out := fun i q => (subByTrans (g i) (g' i) q).Out (askAns (bd i))) sub.feas.small
  exact .bind (.subst (S := fun i => subSig (n i)) (swift_scales hn (poly_cols_sq hB) indep two_le answers)
    (sub.le (Ctx.Le.refl.ext.cut .var fun p => p.2.2.mono fun _ _ _ => trivial))
    (fun i q asked _ out => ⟨asked.mono fun _ _ _ => trivial, out⟩) fun _ _ => trivial) (.pure (by poly))

end

/-! ## The trusted machine -/

open QL.Common in
/-- P03 Proposition 16.4. Nothing is assumed. -/
theorem exists_minimaByTransfer : ∃ᵈ s : Made, MinimaByTransfer s.oalg 32 := by
  let Γ := told
    (ι := Σ n, {x : ℚ × ℚ × RatMatrix n n // 2 ≤ n ∧ 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧ Common.HasIndependentColumns x.2.2})
      (fun _ => 0)
    fun i => i.2.1
  have input := (Poly.given : Poly Γ _).snd
  have readable := readable_transBd input.fst input.snd.fst
  obtain ⟨s, hs⟩ := (Fast.of_brisk (brisk_spansByTrans input.snd.snd.enum_of_matrix.un input.fst input.snd.fst
    input.snd.snd readable.bound.bd fun i => i.2.2) readable).exists_oalg
  refine ⟨s, fun n hn g g' hg hg' B hB => ⟨(hs ⟨n, (g, g', B), hn, hg, hg', hB⟩).executes, fun A H hA hH 𝒪 h𝒪 => ?_⟩⟩
  refine (hs ⟨n, (g, g', B), hn, hg, hg', hB⟩).runs _ _ _ _
    (fun | .inl _, _ | .inr _, _ => trivial) ?_ fun μ hμ => hμ.le_pr (sub_le_self _ (by positivity)) ?_
  · have count : 9 * n ^ 4 * (n * (7 * n + 4)) ≤ n ^ 32 :=
      calc _ ≤ 2 ^ 4 * n ^ 4 * (n * (2 ^ 4 * n)) := by gcongr <;> omega
        _ ≤ n ^ 4 * n ^ 4 * (n * (n ^ 4 * n)) := by gcongr
        _ = n ^ 14 := by ring
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact le_trans (Alg.wp_mono_laws (L' := .on ⊤) (fun _ _ _ _ _ => trivial) le_rfl le_rfl)
      ((spansByTrans_count hn hg hg' hB).trans (mod_cast count))
  · rw [sub_sub_cancel, ofReal_inv_two_pow]
    exact spansByTrans_prob hn hg hg' (solves_clip h𝒪) hA hH hB

end QL.P03
