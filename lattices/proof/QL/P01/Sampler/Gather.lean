/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sampler.Shape
import QL.Data.Real.Rounding
public import QL.Run.Short.Basic
import QL.Text.Alg.Loops.Lifts
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Data.Arith.Digits
import QL.Data.Matrix.Linear
import QL.Data.Height.Integer
import QL.Poly.Tactic.Enc.Derive
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Rat.Plane

/-! # Selection of short independent samples (Propositions 7.4 and 30.1), and its time -/

public section

namespace QL.Sampler

open Matrix Alg
open scoped ENNReal Real

/-! ## The calls and the selection

The algorithms call the sampler of Proposition 7.3 (`drawSig`). An element of `Λ♯` is given by its products with the
basis, a full-rank set by the matrix of these rows. -/

/-- The hypotheses of Proposition 7.3. -/
structure Draw.Valid (q : Draw) : Prop where
  pos : 1 ≤ q.m
  form : Matrix.PosDef q.G
  posDef : q.H.PosDef
  short : IsShortDual q.G q.X ((12 * q.m) ^ 2)
  sSq_pos : 0 < q.sSq
  eps_pos : 0 < q.ε
  eps_le : q.ε ≤ 1 / 2
  width : Width (realM q.G) (q.H.map (↑)) √q.sSq (2 * Real.log (8 / q.ε))

/-- `D_{Λ*,s,c}` on the integers `⟨y, e_i⟩` (`map_ints_widthLaw`). -/
@[expose] noncomputable def Draw.law (q : Draw) : PMF (Fin q.m → ℤ) := dualLaw ((q.sSq • q.H).map (↑)) fun i => q.c i

/-- What Proposition 7.3 says of the answers. -/
@[expose] def drawLaws : Laws drawSig := fun q => {μ | q.Valid → μ.totalVariation q.law ≤ q.ε}

/-! ### Selection of short independent samples (the text of Propositions 7.4 and 30.1) -/

section
variable {place : List ℕ} {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (n : ℕ)

open Classical in
/-- The samples that are selected after `y` has been considered. -/
@[expose] noncomputable def select (l : List (Fin m → ℤ)) (y : Fin m → ℤ) : List (Fin m → ℤ) :=
  if quad H⁻¹ (ratV y) ≤ 2 * m * sSq ∧ ratV y ∉ Submodule.span ℚ {v | v ∈ l.map ratV} then l ++ [y] else l

/-- The samples selected so far are short and linearly independent. -/
structure Selected (l : List (Fin m → ℤ)) : Prop where
  short : ∀ y ∈ l, quad H⁻¹ (ratV y) ≤ 2 * m * sSq
  rank : Module.finrank ℚ (Submodule.span ℚ {v | v ∈ l.map ratV}) = l.length

variable {G X H sSq n} {l : List (Fin m → ℤ)}

open Classical in
private theorem select_eq (y : Fin m → ℤ) : (if decide (decide (quad H⁻¹ (ratV y) ≤ 2 * m * sSq) ∧
    ratV y ∉ Submodule.span ℚ {v | v ∈ l.map ratV}) then l ++ [y] else l) = select H sSq l y :=
  if_congr (decide_eq_true_iff.trans (and_congr_left' decide_eq_true_iff)) rfl rfl

theorem out_consider {ans y l'} : (consider place H⁻¹ sSq l y).Out ans l' ↔ l' = select H sSq l y := by
  simp only [consider, bind_eq, out_step_bind, out_step, ← select_eq]

private theorem prob_bind_consider {t : Alg drawSig (Fin m → ℤ)} {L R} :
    (t.bind fun y => consider place H⁻¹ sSq l y).prob L R = t.prob L fun y => R (select H sSq l y) := by
  simp only [← select_eq]
  rfl

private theorem asks_consider {ans ok y} : Asks ans (consider place H⁻¹ sSq l y) ok := .step_bind (.step_bind .step)

theorem Selected.nil : Selected H sSq [] := ⟨by simp, by simp⟩

theorem Selected.select (h : Selected H sSq l) (y) : Selected H sSq (select H sSq l y) := by
  unfold Sampler.select
  split_ifs with hy
  · refine ⟨by simpa [or_imp, forall_and, hy.1] using h.short, ?_⟩
    rw [show {v | v ∈ (l ++ [y]).map ratV} = {v | v ∈ l.map ratV} ∪ {ratV y} by ext; simp [eq_comm, or_comm],
      Submodule.span_union, Submodule.finrank_sup_span_singleton hy.2, h.rank, List.length_append,
      List.length_singleton]
  · exact h

theorem Selected.length_le (h : Selected H sSq l) : l.length ≤ m := by
  simpa using h.rank.ge.trans (Submodule.finrank_le _)

/-- The test of independence for the samples selected so far. -/
theorem Selected.notMem_iff (h : Selected H sSq l) (y : Fin m → ℤ) :
    LinearIndependent ℚ ((y :: l).map ratV).get ↔ ratV y ∉ Submodule.span ℚ {v | v ∈ l.map ratV} := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.range_list_get, Set.finrank,
    show {v | v ∈ (y :: l).map ratV} = {v | v ∈ l.map ratV} ∪ {ratV y} by ext; simp [eq_comm], Submodule.span_union]
  refine ⟨fun e hy => ?_, fun hy => by simp [Submodule.finrank_sup_span_singleton hy, h.rank]⟩
  rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem ..).2 hy), h.rank] at e
  simp at e

theorem Selected.eq_top_iff (h : Selected H sSq l) : Submodule.span ℚ {v | v ∈ l.map ratV} = ⊤ ↔ l.length = m :=
  ⟨fun e => by rw [← h.rank, e]; simp, fun e => Submodule.eq_top_of_finrank_eq (by simp [h.rank, e])⟩

private theorem select_eq_or (l : List (Fin m → ℤ)) (y) :
    select H sSq l y = l ∨ (select H sSq l y).length = l.length + 1 := by
  unfold select
  split_ifs <;> simp

/-- Every output other than "failure" is a full-rank set of short vectors. -/
theorem sure_gather :
    Sure ⊤ (gather place G X H sSq n) fun o => ∀ Y ∈ o, Y.det ≠ 0 ∧ ∀ i, quad H⁻¹ (ratV (Y i)) ≤ 2 * m * sSq := by
  refine .step_bind ((Sure.forEach (fun _ l => Selected H sSq l) .nil fun _ _ _ l _ h => ?_).bind fun l h => .step ?_)
  · exact fun _ ⟨y, _, o⟩ => out_consider.1 o ▸ h.select y
  split_ifs with e
  · rintro _ ⟨⟩
    refine ⟨?_, fun i => h.short (l.getD i 0) (by simp [e])⟩
    rw [← Int.cast_ne_zero (α := ℚ), Int.cast_det, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
      ← linearIndependent_rows_iff_isUnit]
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ((h.eq_top_iff.2 e).ge.trans (Submodule.span_mono ?_))
      (by simp)
    rintro _ hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨⟨i, e ▸ hi⟩, by ext; simp [hi]⟩
  · simp

theorem asks_gather : Asks ⊤ (gather place G X H sSq n) (· = formDraw G X H sSq) :=
  .step_bind <| (Asks.forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ =>
    (Asks.ask (by rfl)).bind fun _ _ => asks_consider).bind fun _ _ => .step

/-- The number of samples, for every oracle. -/
theorem wp_gather (L : Laws drawSig) (p : Draw → ℝ≥0∞) (τ : ℝ≥0∞) :
    (gather place G X H sSq n).wp (L.fn p) τ 0 ≤ τ + (m * n : ℕ) * (τ + p (formDraw G X H sSq)) := by
  simpa [gather, Pi.zero_def] using wp_forEach_le (l := List.range (m * n)) (s := []) (T := p (formDraw G X H sSq))
    (τ := τ)
    (k := fun _ l => (ask (S := drawSig) (formDraw G X H sSq)).bind fun y => consider place H⁻¹ sSq l y)
    (L.good_top p)
    (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ =>
      (L.fn_le_const (q := formDraw G X H sSq) (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _)

/-- Proof of 7.4, Step 2, and of 30.1: the probability of "failure", for blocks of `3 log(m/ε)` or more samples, if a
sample is passed over with probability at most `7/10` as long as fewer than `m` samples are selected. -/
theorem prob_gather {ε : ℚ} (hm : 1 ≤ m) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hn : 3 * Real.log (m / ε) ≤ n)
    (skip : ∀ l, Selected H sSq l → l.length ≠ m → ∀ μ ∈ drawLaws (formDraw G X H sSq),
      μ.prob {y | select H sSq l y = l} ≤ 7 / 10) :
    (gather place G X H sSq n).prob drawLaws (· = none) ≤ .ofReal ε := by
  have grows (_ : ℕ) (l) (h : Selected H sSq l) : Sure drawLaws.ans
      ((ask (S := drawSig) (formDraw G X H sSq)).bind fun y => consider place H⁻¹ sSq l y)
      fun l' => Selected H sSq l' ∧ l.length ≤ l'.length := by
    rintro _ ⟨y, -, o⟩
    obtain rfl := out_consider.1 o
    exact ⟨h.select y, (select_eq_or l y).elim (fun e => by rw [e]) fun e => by omega⟩
  have passed (l) (hl : Selected H sSq l) (lt : l.length < m) :
      ((ask (S := drawSig) (formDraw G X H sSq)).bind fun y => consider place H⁻¹ sSq l y).prob drawLaws
        (¬l.length < ·.length) ≤ .ofReal (7 / 10) := by
    refine prob_bind_consider.trans_le ((prob_mono fun y _ same => ?_).trans (prob_ask_le (skip l hl lt.ne)))
    exact (select_eq_or l y).resolve_right fun more => same more.ge
  have blocks := (congrFun ((upper_laws drawLaws).wp_forEach_eq _ (List.range (m * n)) []) _).trans_le
    (Expect.pr_rounds_lt_blocks ENNReal.ofReal_ne_top
      (fun x _ l hl => (upper_laws _).grows (grows x l hl) (passed l hl))
      .nil (Nat.le_add_left ..) List.length_range.ge)
  simp only [gather, bind_eq, prob_step_bind, prob_bind_step]
  refine (prob_mono fun l o e => ?_).trans (blocks.trans ?_)
  · exact (Sure.forEach (fun _ l => Selected H sSq l) .nil (fun _ x _ l _ h a o => (grows x l h a o).1) l
      o).length_le.lt_of_ne fun e' => by simp [e'] at e
  · grw [← mul_pow_le hm (Rat.cast_pos.2 h0) (by simpa using (Rat.cast_le (K := ℝ)).2 h1) hn,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast]

end

section

/-! ### Proposition 7.4 -/

variable {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (s : ℕ)

/-- The call in Proposition 7.4: `⟨·,·⟩ = b`, the width `√s`, the center `0`, the error `1/8`. -/
abbrev shapeDraw : Draw := formDraw G X (ratM G) s

variable {G X s} (hm : 1 ≤ m) (hG : Matrix.PosDef G) (hX : IsShortDual G X ((12 * m) ^ 2))
  (hs : 2 / π * (√m + √17) ^ 2 ≤ s)
include hm hG hX hs

private theorem valid_shapeDraw : (shapeDraw G X s).Valid := by
  refine ⟨hm, hG, hG.map_intCast, hX, ?_, by norm_num [formDraw], by norm_num [formDraw], ?_⟩
  · have : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) hs
    exact Nat.cast_pos.2 (Nat.cast_pos.1 this)
  · convert width_shape (s₂ := s) hG (by simpa using hs) <;> simp [shapeDraw, formDraw, realM, Function.comp_def]

/-- Proof of 7.4, Step 2: as long as fewer than `m` samples are selected, the next one is passed over with
probability at most `7/10`. -/
private theorem pr_select_eq {l : List (Fin m → ℤ)} (h : Selected (ratM G) s l) (hl : l.length ≠ m)
    {μ : PMF (Fin m → ℤ)} (hμ : μ ∈ drawLaws (shapeDraw G X s)) : μ.prob {y | select (ratM G) s l y = l} ≤ 7 / 10 := by
  have : NeZero m := ⟨by omega⟩
  have selected := le_pr_select (s₂ := s) hG (by simpa using hs) (μ := μ) ?_ (mt h.eq_top_iff.1 hl)
  · set A := {y : Fin m → ℤ | _ ∧ _}
    refine (μ.pr_mono (B := Aᶜ) fun y hy hy' => ?_).trans ((μ.pr_compl _).trans_le (by linarith))
    rw [Set.mem_ofPred_eq, select, ite_eq_left ⟨by exact_mod_cast Fintype.card_fin m ▸ hy'.1, hy'.2⟩] at hy
    simp at hy
  · convert hμ (valid_shapeDraw hm hG hX hs) using 2
    · unfold Draw.law
      congr 2 <;> ext i
      · rename_i j
        show _ = ((s * G i j : ℚ) : ℝ)
        simp
      · simp [shapeDraw, formDraw]
    · simp [formDraw]

end

/-! ## The algorithm of Proposition 7.4 takes polynomial time between two calls -/

attribute [fields] instEncDraw

/-- The answers of at most `(β + 2)^c` bits, `β` the bit length of the query. -/
@[expose] def drawAns (c : ℕ) : AllowedAnswers drawSig := fun q y => leafCount y ≤ (leafCount q + 2) ^ c

variable {Γ : Ctx} {m : Γ.ι → ℕ} {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {ε : Γ.ι → ℚ} {s n : Γ.ι → ℕ} {c : ℕ}

theorem poly_draw {H : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} {z : ∀ i, Fin (m i) → ℚ} {s : Γ.ι → ℚ} (hm : PolyU Γ m)
    (hG : Poly Γ G) (hH : Poly Γ H) (hX : Poly Γ X) (hz : Poly Γ z) (hs : Poly Γ s) (hε : Poly Γ ε) :
    Poly Γ fun i => (⟨m i, G i, H i, X i, z i, s i, ε i⟩ : Draw) := by poly

/-! ### The quantities that the algorithms compute -/

/-- Proposition 7.5, proof: `lg ℓ₀ ≤ poly(β)`; here `ℓ₀² ≤ 2^β`. -/
theorem normSq_one_le_leafCount {ι : Type} [Enumeration ι] [Enc ι] [Enc.Injective ι] [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℤ) :
    normSq G 1 ≤ 2 ^ leafCount G := by
  refine (normSq_le_iff (by positivity)).2 fun j => ?_
  have unit_row : ratV ((1 : Matrix ι ι ℤ) j) = Pi.single j 1 := by
    ext k
    simp [ratV, one_apply, Pi.single_apply, eq_comm]
  rw [dualSq, unit_row, quad_apply, mulVec_single_one, single_one_dotProduct]
  exact (le_abs_self _).trans ((IntMatrix.abs_inv_le ..).trans_eq (by simp))

section
variable {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] {G X : ∀ i, Matrix (ι i) (ι i) ℤ} {y : ∀ i, ι i → ℤ}

@[poly] theorem poly_ratM {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] {M : ∀ i, Matrix (ι i) (κ i) ℤ}
    (hM : Poly Γ M) :
    Poly Γ fun i => ratM (M i) := hM.matrix_intCast

@[poly] theorem poly_widthSq (hm : Poly Γ m) : Poly Γ fun i => widthSq (m i) := by
  refine Poly.resize_small ?_ (.nat_le (((Poly.const 18).nat_mul hm).nat_add (.const 11))) fun i => ?_
  · simp only [widthSq_eq]
    poly
  · obtain zero | pos := (m i).eq_zero_or_pos
    · simp [zero, widthSq_eq, ceilSqrt_eq]
    · nlinarith [two_mul_widthSq_le pos]

@[poly] theorem un_blockLen (hm : Poly Γ m) (hε : Poly Γ ε) : PolyU Γ fun i => blockLen (m i) (ε i) := by
  poly [blockLen]

variable [∀ i, Enc.Injective (ι i)] [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (hG : Poly Γ G)
include hG

omit [∀ i, Enc.Injective (ι i)] in
private theorem poly_dualSq_of (hI : Poly Γ fun i => (ratM (G i))⁻¹) (hy : Poly Γ y) :
    Poly Γ fun i => dualSq (G i) (y i) :=
  (hI.quad hy.fun_intCast).resize_small (.rat hG.leafCount ((hG.leafCount.add hy.leafCount).add hy.leafCount))
    fun _ => ⟨IntMatrix.den_bilin_inv_le .., IntMatrix.abs_bilin_inv_le ..⟩

theorem poly_normSq_of (hI : Poly Γ fun i => (ratM (G i))⁻¹) (hX : Poly Γ X) :
    Poly Γ fun i => normSq (G i) (X i) := by
  refine Poly.resize_small
    (((Poly.finset_univ hX.enum_of_matrix).finset_fold_max
    (poly_dualSq_of hG.weaken hI.weaken (hX.weaken.matrix_app .var))
    (Poly.var.fst.rat_le Poly.var.snd) (.const 0)).congr fun _ => (Finset.fold_image_idem ..).symm)
    (.rat hG.leafCount ((hG.leafCount.add hX.leafCount).add hX.leafCount)) fun i => ?_
  obtain h | ⟨_, h, h'⟩ := (Finset.le_fold_max (c := normSq (G i) (X i))).1 le_rfl
  · rw [h.antisymm ((Finset.le_fold_max _).2 (.inl le_rfl))]
    exact ⟨Nat.one_le_two_pow, by simp⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    rw [h'.antisymm (dualSq_le_normSq j)]
    exact ⟨IntMatrix.den_bilin_inv_le .., (IntMatrix.abs_bilin_inv_le ..).trans (pow_le_pow_right₀ one_le_two (by
      gcongr <;> exact leafCount_apply_le ..))⟩

@[poly] theorem poly_normSq (hX : Poly Γ X) : Poly Γ fun i => normSq (G i) (X i) :=
  poly_normSq_of hG (poly_ratM hG).matrix_inv hX

@[poly] theorem un_rounds : PolyU Γ fun i => Sampler.rounds (G i) :=
  ((Poly.const 2).un_clog (poly_normSq hG (by poly)).rat_natCeil).resize
    ((hG.leafCount.add (.const 1)).of_le fun i => (BinaryTree.size_ofUnary _).trans_le (Nat.succ_le_succ
      ((Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.ceil_le.2 (mod_cast normSq_one_le_leafCount (G i))))))

end

@[poly] theorem poly_factorOf {even : Bool} {lSq : Γ.ι → ℚ} (hm : Poly Γ m) (norm : Poly Γ lSq) :
    Poly Γ fun i => factorOf even (m i) (lSq i) :=
  (norm.rat_div (((Poly.const 12).rat_mul hm.rat_natCast).rat_pow (.const (UnaryNumber.mk 2)))).share fun h =>
    .ite' (Poly.const even).eq_true ((Poly.const 2).nat_mul (h.rat_div (.const 2)).rat_natCeil) h.rat_natCeil

theorem feas_draw {q : Γ.ι → Draw} (h : Poly Γ q) : Feas Γ (fun _ => drawAns c) fun i => ask (S := drawSig) (q i) :=
  .ask h (.of_le ((h.leafCount.add (.const 2)).pow c) fun _ _ h => h)

section
variable {place : List ℕ} {H : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} {sSq : Γ.ι → ℚ}
  {ans : Γ.ι → AllowedAnswers drawSig} (hm : PolyU Γ m)
include hm

/-- The test of independence is one determinant, on a short sample. -/
private theorem feas_consider {l : ∀ i, List (Fin (m i) → ℤ)} {y : ∀ i, Fin (m i) → ℤ}
    {P : ∀ i, (Fin (m i) → ℤ) → Prop} (norm : Poly Γ fun i => quad (H i)⁻¹ (ratV (y i))) (hs : Poly Γ sSq)
    (hl : Poly Γ l) (hy : Poly Γ y) (sel : ∀ i, Selected (H i) (sSq i) (l i)) (small : Small Γ _ P)
    (mem : ∀ i, ∀ x ∈ l i, P i x) (h : ∀ i, quad (H i)⁻¹ (ratV (y i)) ≤ 2 * m i * sSq i → P i (y i)) :
    Feas Γ ans fun i => consider place (H i)⁻¹ (sSq i) (l i) (y i) := by
  classical
  keep short := (norm.rat_le (((Poly.const 2).rat_mul hm.toPoly.rat_natCast).rat_mul hs)).decide
  let Δ := Γ.sub fun i => decide (quad (H i)⁻¹ (ratV (y i)) ≤ 2 * m i * sSq i) = true
  have vectors : Poly Δ fun p => (y p.1 :: l p.1).map ratV :=
    ((hy.weakenSub.resize_small small.weakenSub fun p => h p.1 (of_decide_eq_true p.2)).cons hl.weakenSub).list_map
      Poly.var.fun_intCast
  have count : PBd Δ fun p => ((y p.1 :: l p.1).map ratV).length :=
    (hm.bd.add (.const 1)).weakenSub.of_le fun p => by simpa using (sel p.1).length_le
  have casts := small.image (f := fun _ => ratV) Poly.var.fun_intCast
  have family := vectors.list_get.resize_small (.finPi count casts.weakenSub) fun p k =>
    have ⟨x, hx, e⟩ := List.mem_map.1 (List.get_mem _ k)
    ⟨x, List.forall_mem_cons.2 ⟨h p.1 (of_decide_eq_true p.2), mem p.1⟩ x hx, e.symm⟩
  have independent : Poly Δ fun p => ratV (y p.1) ∉ Submodule.span ℚ {v | v ∈ (l p.1).map ratV} :=
    .congr ((Poly.const 1).linearIndependent family) fun p => propext ((sel p.1).notMem_iff _)
  exact (Feas.step _ (short.eq_true.and independent).decide).bind
    (.step _ (.ite' Poly.var.eq_true (hl.list_append (hy.cons .nil)).weaken hl.weaken))

section
variable (hq : Poly Γ fun i => formDraw (G i) (X i) (H i) (sSq i)) (hs : Poly Γ sSq)
  (answers : Small Γ (fun i => Fin (m i) → ℤ) fun i => ans i (formDraw (G i) (X i) (H i) (sSq i)))
  (small : Small Γ (fun i => Fin (m i) → ℤ) fun i y =>
    ans i (formDraw (G i) (X i) (H i) (sSq i)) y ∧ quad (H i)⁻¹ (ratV y) ≤ 2 * m i * sSq i)
include hq hs answers small

private theorem feas_select (norm : Poly (Γ.all fun i => Fin (m i) → ℤ) fun p => quad (H p.1)⁻¹ (ratV p.2.1))
    {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {l : ∀ j, List (Fin (m (φ j)) → ℤ)}
    (hl : Poly Δ l) (sel : ∀ j, Selected (H (φ j)) (sSq (φ j)) (l j))
    (asked : ∀ j, ∀ y ∈ l j, ans (φ j) (formDraw (G (φ j)) (X (φ j)) (H (φ j)) (sSq (φ j))) y) :
    Feas Δ (fun j => ans (φ j)) fun j =>
      (ask (S := drawSig) (formDraw (G (φ j)) (X (φ j)) (H (φ j)) (sSq (φ j)))).bind
        (consider place (H (φ j))⁻¹ (sSq (φ j)) (l j)) :=
  (Feas.ask (S := fun _ => drawSig) (hq.le hφ) (answers.le hφ)).bind (feas_consider (hm.le hφ).weaken
    (norm.feed (P := fun _ _ => True) (f := fun i y => quad (H i)⁻¹ (ratV y)) hφ.ext .var fun _ => trivial)
    (hs.le hφ).weaken hl.weaken .var (sel ·.1) (small.le hφ).weaken
    (fun _ y hy => ⟨asked _ y hy, (sel _).short y hy⟩) fun p h => ⟨p.2.2, h⟩)

/-- The steps between two calls, given the call, the norm of a sample and a bound for the short answers. -/
private theorem feas_gather_of (norm : Poly (Γ.all fun i => Fin (m i) → ℤ) fun p => quad (H p.1)⁻¹ (ratV p.2.1))
    (hn : PolyU Γ n) : Feas Γ ans fun i =>
      (forEach (List.range (m i * n i)) [] fun _ (l : List (Fin (m i) → ℤ)) =>
        (ask (S := drawSig) (formDraw (G i) (X i) (H i) (sSq i))).bind
          (consider (m := m i) place (H i)⁻¹ (sSq i) l)).bind fun l =>
        .step (place ++ [5]) (if l.length = m i then some (Matrix.of fun k : Fin (m i) => l.getD k 0) else none) := by
  have hn := hm.un_mul hn
  have state : Small Γ (fun i => List (Fin (m i) → ℤ)) fun i l =>
      Selected (H i) (sSq i) l ∧ ∀ y ∈ l, ans i (formDraw (G i) (X i) (H i) (sSq i)) y :=
    (small.list hm.bd).mono fun i l h => ⟨h.1.length_le, fun y hy => ⟨h.2 y hy, h.1.short y hy⟩⟩
  refine (Feas.forEach (fun i _ (l : List (Fin (m i) → ℤ)) =>
      Selected (H i) (sSq i) l ∧ ∀ y ∈ l, ans i (formDraw (G i) (X i) (H i) (sSq i)) y)
    (fun _ => ⟨.nil, by simp⟩) ?_ (state.mono fun _ _ ⟨_, _, _, h⟩ => h)
    ((hn.un_range.list_map (f := fun _ => UnaryNumber.n) Poly.var.un_n.toPoly).congr
      fun _ => by simp [Function.comp_def]) .nil
    (feas_select hm hq hs answers small norm Ctx.Le.refl.ext
      (Poly.var.snd.resize_small state.weaken fun p => have ⟨_, _, _, h⟩ := p.2.2; h)
      (fun p => have ⟨_, _, _, h⟩ := p.2.2; h.1) fun p => have ⟨_, _, _, h⟩ := p.2.2; h.2)).bind
    (.step _ (.ite' (by poly) (Poly.lam (.fin hm.weaken) ?_).matrix_of.some .none))
  · rintro i u x v l - ⟨h, h'⟩ _ ⟨y, hy, o⟩
    obtain rfl := out_consider.1 o
    refine ⟨h.select y, ?_⟩
    unfold select
    split_ifs
    exacts [List.forall_mem_append.2 ⟨h', List.forall_mem_singleton.2 hy⟩, h']
  · poly

end

/-- Proposition 30.1, the further steps, given a bound for the answers; the call is formed once and `H` is inverted
once. -/
theorem feas_gather (hG : Poly Γ G) (hX : Poly Γ X) (hH : Poly Γ H) (hs : Poly Γ sSq) (hn : PolyU Γ n)
    (answers : Small Γ (fun i => Fin (m i) → ℤ) fun i => ans i (formDraw (G i) (X i) (H i) (sSq i))) :
    Feas Γ ans fun i => gather place (G i) (X i) (H i) (sSq i) (n i) := by
  keep inverse : Poly Γ fun i => (H i)⁻¹ := hH.matrix_inv
  have hq := poly_draw hm hG hH hX (.pi_zero (.fin hm) (.const 0)) hs (.const (1 / 8))
  exact .share hq fun query => feas_gather_of hm.weaken query hs.weaken answers.weaken
    (answers.weaken.mono fun _ _ h => h.1)
    (inverse.weaken.weaken.quad Poly.var.fun_intCast) hn.weaken

end

section
variable (hm : PolyU Γ m) (hG : Poly Γ G)
include hm hG

@[poly] theorem poly_shapeDraw (hX : Poly Γ X) (hs : Poly Γ s) : Poly Γ fun i => shapeDraw (G i) (X i) (s i) :=
  poly_draw hm hG (poly_ratM hG) hX ((Poly.pi_zero (.fin hm) (.const 0)).resize
    ((hG.leafCount.add (hm.bd.mul (.const 5))).of_le fun i =>
      (leafCount_fun_le (b := 5) _ fun _ => (rfl : leafCount (0 : ℚ) = 5).le).trans
      (Nat.add_le_add (leafCount_enum_le (δ := fun _ => Fin (m i) → ℤ) (G i)) (by rw [Enumeration.card_fin]))))
    hs.rat_natCast (.const _)

/-- The steps for `⟨·,·⟩ = b`, given a bound for the short answers; the call is formed once and `G` is inverted
once. -/
private theorem feas_gather_form (hX : Poly Γ X) (hs : Poly Γ s) (hn : PolyU Γ n)
    (small : Small Γ _ fun i y => drawAns c (shapeDraw (G i) (X i) (s i)) y ∧ dualSq (G i) y ≤ 2 * m i * s i) :
    Feas Γ (fun _ => drawAns c) fun i => gather [7, 4] (G i) (X i) (ratM (G i)) (s i) (n i) := by
  keep inverse : Poly Γ fun i => (ratM (G i))⁻¹ := (poly_ratM hG).matrix_inv
  exact .share (poly_shapeDraw hm hG hX hs) fun query => feas_gather_of hm.weaken query hs.rat_natCast.weaken
    (feas_draw query).small small.weaken (poly_dualSq_of hG.weaken⁺ inverse.weaken⁺ .var) hn.weaken

/-- The steps for a form whose diagonal has `b` bits: the selected samples are short. -/
private theorem feas_shape_of_form (hX : Poly Γ X) (hε : Poly Γ ε) (form : ∀ i, Matrix.PosDef (G i)) {b : Γ.ι → ℕ}
    (hb : PBd Γ b) (diag : ∀ i k, G i k k ≤ 2 ^ b i) :
    Feas Γ (fun _ => drawAns c) fun i => shape (G i) (X i) (ε i) := by
  have hs := poly_widthSq hm.toPoly
  refine (Feas.step _ hs).bind ((Feas.step _ (un_blockLen hm.toPoly hε).weaken).bind (feas_gather_form
    hm.weaken⁺ hG.weaken⁺ hX.weaken⁺ Poly.var.weaken .var ((Small.finPi hm.bd (.int_abs_le_two_pow
    ((((PBd.const 1).add hm.bd.lg).add hs.leafCount).add hb))).weaken.weaken.mono ?_)))
  rintro ⟨⟨i, _, width⟩, _⟩ y h k
  obtain rfl := out_step.1 width
  have square := (sq_le_dualSq_mul (form i) y k).trans (mul_le_mul h.2 (Int.cast_le.2 (diag i k))
    (Int.cast_nonneg (form i).diag_pos.le) (by positivity))
  refine (sq_abs (y k) ▸ Int.le_self_sq _).trans
    (le_trans (by exact_mod_cast square : _ ≤ (2 * m i * widthSq (m i) * 2 ^ b i : ℤ)) ?_)
  rw [pow_add, pow_add, pow_add, pow_one]
  gcongr
  exacts [mod_cast (m i).lt_size_self.le, mod_cast (lt_two_pow_leafCount _).le]

end

/-- The assertions of Proposition 7.4 on the algorithm that calls the circuit of Proposition 7.3. -/
structure Halving : Prop where
  /-- every output other than "failure" -/
  sure : ∀ {m} {G X : Matrix (Fin m) (Fin m) ℤ} {ε}, 1 ≤ m →
    Sure ⊤ (shape G X ε) fun o => ∀ X' ∈ o, IsShortDual G X' ((6 * m) ^ 2)
  /-- the probability of "failure" -/
  prob : ∀ {m} {G X : Matrix (Fin m) (Fin m) ℤ} {ε : ℚ}, 1 ≤ m → Matrix.PosDef G → IsShortDual G X ((12 * m) ^ 2) →
    0 < ε →
    ε ≤ 1 / 2 → (shape G X ε).prob drawLaws (· = none) ≤ .ofReal ε
  /-- the call -/
  asks : ∀ {m} {G X : Matrix (Fin m) (Fin m) ℤ} {ε}, Asks ⊤ (shape G X ε) (· = shapeDraw G X (widthSq m))
  valid : ∀ {m} {G X : Matrix (Fin m) (Fin m) ℤ}, 1 ≤ m → Matrix.PosDef G → IsShortDual G X ((12 * m) ^ 2) →
    (shapeDraw G X (widthSq m)).Valid
  /-- the number of calls, for every oracle -/
  calls : ∀ {m} {G X : Matrix (Fin m) (Fin m) ℤ} {ε} (L : Laws drawSig) (p : Draw → ℝ≥0∞) (τ : ℝ≥0∞),
    (shape G X ε).wp (L.fn p) τ 0 ≤ τ + (m * blockLen m ε : ℕ) * (τ + p (shapeDraw G X (widthSq m)))
  /-- the further steps, for a form whose diagonal has `b` bits -/
  steps : ∀ {Γ : Ctx} {m b : Γ.ι → ℕ} {G X : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {ε : Γ.ι → ℚ} {c}, PolyU Γ m →
    Poly Γ G → Poly Γ X → Poly Γ ε → (∀ i, Matrix.PosDef (G i)) → PBd Γ b → (∀ i k, G i k k ≤ 2 ^ b i) →
    Feas Γ (fun _ => drawAns c) fun i => shape (G i) (X i) (ε i)

/-- Proposition 7.4. -/
theorem shape_spec : Halving where
  sure hm := .step_bind (.step_bind (sure_gather.mono fun _ h X' hX' =>
    ⟨(h X' hX').1, fun i => ((h X' hX').2 i).trans (mod_cast two_mul_widthSq_le hm)⟩))
  prob hm hG hX h0 h1 :=
    prob_gather hm h0 h1 (le_blockLen hm h0 h1) fun _ hl ne _ => pr_select_eq hm hG hX (le_widthSq _) hl ne
  asks := .step_bind (.step_bind asks_gather)
  valid hm hG hX := valid_shapeDraw hm hG hX (le_widthSq _)
  calls := wp_gather
  steps hm hG hX hε form hb diag := feas_shape_of_form hm hG hX hε form hb diag

end QL.Sampler
