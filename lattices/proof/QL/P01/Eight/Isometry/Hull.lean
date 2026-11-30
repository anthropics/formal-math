/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Poly
import QL.Algo.Lattice.Rat.Sizes
import QL.P01.Pair.PolyReduced
import QL.Text.Alg.Semantics.Walk
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Poly.Tactic.Enc.Derive
import QL.P01.Eight.Isometry.Basic
public import QLStatement.P01.Forms.Hull
public import QL.Cited.PT18.Steps
import Mathlib.NumberTheory.SumFourSquares
import QL.Lattice.Euclid.Sub.Primitive

/-! # Short vectors in the dual of `J(L, N)` (Proposition 39.3)

The algorithm calls the algorithm of Proposition 38.2 (b) and that of [PT18], Section 4. -/

public section

namespace QL.Eight

open Matrix
open Lagrange (squaresSig squaresTask)

/-! ## The matrix of left multiplication by a quaternion -/

section Squares

open Quaternion

section Quat

variable {R : Type*} [CommRing R]

/-- A property that holds of `0`, `1`, `2` and `3` holds of every element of `Fin 4`. -/
private theorem cases_four {p : Fin 4 → Prop} (h₀ : p 0) (h₁ : p 1) (h₂ : p 2) (h₃ : p 3) (i : Fin 4) : p i := by
  fin_cases i
  exacts [h₀, h₁, h₂, h₃]

/-- PAPER. Proposition 39.3, proof: `quat` is the matrix of left multiplication in the basis `1, i, j, k`. -/
theorem quat_equivTuple (x : ℍ[R]) :
    quat (equivTuple R x) = Algebra.leftMulMatrix (QuaternionAlgebra.basisOneIJK ..) x := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  induction i using cases_four <;> induction j using cases_four <;> dsimp only [quat, of_apply, cons_val] <;>
    simp [QuaternionAlgebra.basisOneIJK]

/-- Proof of Proposition 39.3: `Q Qᵀ = (α₁² + ⋯ + α₄²) · 1`. -/
theorem quat_mul_transpose (α : Fin 4 → R) : quat α * (quat α)ᵀ = (∑ i, α i ^ 2) • 1 := by
  ext i j
  simp only [mul_apply, transpose_apply, Fin.sum_univ_four, Matrix.smul_apply, one_apply, smul_eq_mul]
  induction i using cases_four <;> induction j using cases_four <;>
    simp only [quat, of_apply, cons_val, Fin.reduceEq, ↓reduceIte] <;> ring

/-- Lagrange's theorem. -/
theorem exists_sum_sq (m : ℕ) : ∃ α : Fin 4 → R, ∑ i, α i ^ 2 = m := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares m
  exact ⟨![a, b, c, d], by simp [Fin.sum_univ_four, ← h]⟩

end Quat

/-! ## The matrix `Q` with `Q Qᵀ = (n - 1) · 1` -/

theorem isRoot_quat {n : ℤ} {α : Fin 4 → ℤ} (h : n ∣ ∑ i, α i ^ 2 + 1) : IsRoot n (quat α) := fun i j => by
  rw [quat_mul_transpose, Matrix.add_apply, Matrix.smul_apply]
  by_cases e : i = j <;> simp [one_apply, e, h]

/-- PAPER. Section 39.1, after Definition 39.1: such a `Q` exists, by the four-square theorem. -/
theorem exists_isRoot {n : ℤ} (hn : n ≠ 0) : ∃ Q, IsRoot n Q := by
  obtain ⟨α, h⟩ := exists_sum_sq (R := ℤ) (n.natAbs - 1)
  refine ⟨_, isRoot_quat (α := α) ?_⟩
  rw [h, Nat.cast_sub (Int.natAbs_pos.2 hn)]
  simp

variable {n : ℕ} {ε : ℚ}

/-- Proof of Proposition 39.3: `Q` is the matrix of left multiplication by a quaternion of norm `n - 1`. -/
private theorem sure_squares_eq (hn : 1 ≤ n) :
    Alg.Sure squaresTask.ans (squares n ε) fun o => ∀ Q ∈ o, ∃ α, ∑ i, α i ^ 2 = (n : ℤ) - 1 ∧ Q = quat α := by
  unfold squares
  split_ifs with h
  · exact .step fun Q hQ => ⟨0, by simp [h], (Option.some.inj hQ).symm⟩
  rintro _ ⟨o, ho, -, -, rfl⟩ Q hQ
  obtain ⟨x, rfl, rfl⟩ := Option.mem_map.1 hQ
  have norm : normSq x = ((n - 1 : ℕ) : ℤ) := Alg.out_tries ho trivial x rfl
  rw [normSq_def', Nat.cast_sub hn] at norm
  exact ⟨_, by simpa [Fin.sum_univ_four] using norm, rfl⟩

theorem sure_squares (hn : 1 ≤ n) :
    Alg.Sure squaresTask.ans (squares n ε) fun o => ∀ Q ∈ o, Q * Qᵀ = ((n : ℤ) - 1) • 1 ∧ IsRoot n Q :=
  (sure_squares_eq hn).mono fun _ h Q hQ => by
    obtain ⟨α, e, rfl⟩ := h Q hQ
    exact ⟨by rw [quat_mul_transpose, e], isRoot_quat (by simp [e])⟩

theorem events_squares (L : Laws squaresSig) : (squares n ε).wp (L.fn 1) 1 0 ≤ (2 * squaresRuns ε + 1 : ℕ) := by
  unfold squares
  split_ifs
  · exact zero_le
  refine (Alg.wp_tries (Alg.wp_ask_le ..)).trans_eq ?_
  simp only [Pi.one_apply]
  push_cast
  ring

/-- With probability at most `ε` no execution terminates. -/
theorem prob_squares (hε : 0 < ε) : (squares n ε).prob squaresTask.laws (· = none) ≤ .ofReal ε := by
  unfold squares
  split_ifs
  · simp [Alg.prob_def]
  have once : (Alg.ask (S := squaresSig) (n - 1)).prob squaresTask.laws (· = none) ≤ .ofReal (1 / 2) := by
    simpa [squaresTask] using Task.prob_ask (T := squaresTask) (q := n - 1) trivial
  refine (Alg.prob_mono (t := Alg.tries ..) (Q := (· = none)) (by simp)).trans ((Alg.prob_tries once).trans ?_)
  have h : (1 / ε : ℚ) ≤ 2 ^ squaresRuns ε := (Nat.le_ceil _).trans (mod_cast Nat.le_pow_clog one_lt_two _)
  rw [← ENNReal.ofReal_pow (by norm_num), _root_.one_div_pow]
  exact ENNReal.ofReal_le_ofReal (by simpa using (Rat.cast_le (K := ℝ)).2 ((one_div_le (by positivity) hε).2 h))

variable {Γ : Ctx} {n : Γ.ι → ℕ} {ε : Γ.ι → ℚ}

derive_poly quat given (R := ℤ)
derive_poly unary squaresRuns

/-- The steps between the calls. The entries of `Q` are at most `n`, as `Q Qᵀ = n - 1`. -/
theorem feas_squares (hn : Poly Γ n) (hε : Poly Γ ε) (pos : ∀ i, 1 ≤ n i) (c) :
    Feas Γ (fun _ => squaresTask.small c) fun i => squares (n i) (ε i) := by
  have call : Feas Γ (fun _ => squaresTask.small c) fun i => Alg.ask (S := squaresSig) (n i - 1) :=
    Task.feas_ask (T := squaresTask) (by poly) fun _ => trivial
  refine .resize_sure (by poly [squares]) (Small.matrix .const .const (.natAbs_le hn)).option
    fun i Q' out Q hQ j k => ?_
  have square := (sure_squares (pos i) Q' (out.mono fun _ _ => Task.ans_of_small) Q hQ).1
  have row : ∑ l, Q j l * Q j l = n i - 1 := by simpa [Matrix.mul_apply] using congrFun₂ square j j
  have entry := (Finset.single_le_sum (fun l _ => mul_self_nonneg (Q j l)) (Finset.mem_univ k)).trans_eq row
  have := Int.natAbs_le_self_sq (Q j k)
  zify at *
  nlinarith

end Squares

/-! ## The algorithm -/

open QL.Pair Alg

@[instance_reducible] instance : InterfaceCode Pre := @instInterfaceCodeAdd dualSig squaresSig _ _

/-- The answers of the two oracles, … -/
@[expose] def preAns : AllowedAnswers Pre := dualTask.ans.add squaresTask.ans

/-- … those of few bits, … -/
@[expose] def preSmall (c : ℕ) : AllowedAnswers Pre := (dualTask.small c.unpair.1).add (squaresTask.small c.unpair.2)

/-- … and their laws. -/
@[expose] noncomputable def preLaws : Laws Pre := dualTask.laws.add squaresTask.laws

/-- The calls to the first oracle are valid and have rank `m`. -/
@[expose] def PreOk (m : ℕ) : Pre.Query → Prop := Sum.elim (fun q => q.Valid ∧ q.m = m) ⊤

theorem preAns_of_small (c) : ∀ q a, preSmall c q a → preAns q a
  | .inl _, _ | .inr _, _ => Task.ans_of_small

theorem preAns_of_laws : ∀ q a, preLaws.ans q a → preAns q a :=
  Laws.ans_add (fun _ _ => Task.ans_of_laws) fun _ _ => Task.ans_of_laws

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) (ε : ℚ)

/-- The hypotheses on the input of Proposition 39.3. -/
structure HullIn : Prop where
  pair : IsPair S N L
  integral : L ≤ Pair.sharp S N
  eps : SmallEps ε

/-- The rank `r`. -/
abbrev HullQuery.r (q : HullQuery) : ℕ := Fintype.card q.ix.T

@[fields] noncomputable instance : Enc HullQuery := ⟨fun q => enc (q.S, q.L, q.N, q.ε)⟩

@[instance_reducible] noncomputable instance : InterfaceCode hullSig := ⟨enc, fun _ => inferInstance⟩

/-- The algorithm of Proposition 39.3. Steps and space: `T₁(r, β)`. -/
@[expose] def hullTask : Task hullSig where
  Valid q := HullIn q.S q.L q.N q.ε
  Ok q o := ∀ x ∈ o, HullOk q.S q.L q.N x
  Good _ o := o ≠ none
  eps q := q.ε

/-- The probability that it returns "failure". -/
theorem prob_ask_hull {q : HullQuery} (h : hullTask.Valid q) :
    (ask (S := hullSig) q).prob hullTask.laws (· = none) ≤ .ofReal q.ε :=
  (prob_mono fun _ _ => not_not.2).trans (hullTask.prob_ask h)

/-- A bound for the number of calls and rounds. -/
@[expose] def hullEvents : ℕ := 2 * squaresRuns (ε / 2) + 1 + 1

variable {S L N ε}

omit [DecidableEq ι] in
theorem card_oct [Enumeration ι] : Enumeration.card (Oct × ι) = 8 * Fintype.card ι := by
  simp [Enumeration.card_eq]

/-- The Gram-Schmidt norm is at most the norm. -/
theorem HullOk.isFrame [Enumeration ι] {h : HullOut ι} (ok : HullOk S L N h) :
    IsFrame (eight S) (Pair.sharp (eight S) (hull S L N h.1)) h.2.2 ((96 * Fintype.card ι) ^ 2 : ℚ) :=
  ⟨(Enumeration.card_eq _).symm, ok.mem, ok.indep, fun i =>
    Rat.cast_le.2 ((quad_gs_le (posDef_eight ok.isHull.pair.posDef) _ i).trans (ok.short i))⟩

/-- PAPER. Section 39.3, after Theorem 39.6: for `N = L = Λ` the algorithm of Proposition 39.3 computes a matrix `Q` and
a full-rank set in `Λ^♮` of Gram-Schmidt norm at most `96 m`. -/
theorem HullOk.isFrame_self [Enumeration ι] {h : HullOut ι} (ok : HullOk S L L h) : IsRoot (discr S L) h.1 ∧
    IsFrame (eight S) (hull S L L h.1) h.2.2 ((96 * Fintype.card ι) ^ 2 : ℚ) :=
  ⟨ok.isHull.root, ok.isHull.self ▸ ok.isFrame⟩

theorem events_hullAlg [Enumeration ι] [Enc ι] (𝓛 : Laws Pre) : (hullAlg S L N ε).wp (𝓛.fn 1) 1 0 ≤ hullEvents ε := by
  rw [hullAlg, bind_eq, wp_bind, wp_step, andThen, wp_bind, hullEvents, Nat.cast_add, add_comm, Nat.cast_one]
  refine (wp_le_add (g := 0) (𝓛.good 1) ?_).trans
    (add_le_add_right ((wp_inr _).trans_le (events_squares fun q => 𝓛 (.inr q))) 1)
  rintro (_ | Q) -
  exacts [zero_le, Laws.fn_le_const (L := 𝓛) (p := 1) fun _ _ => le_rfl]

section
variable {S : Matrix ι ι ℚ} {J : Submodule ℤ (ι → ℚ)} {r : ℕ} {e : Fin r → ι → ℚ}

omit [DecidableEq ι] in
private theorem ratM_gram (he : IsBasis e J ℚ) (hJ : J ≤ Pair.sharp S J) :
    ratM ((gramOn S.bilin e).map Rat.num) = gramOn S.bilin e := by
  ext i j
  obtain ⟨n, hn⟩ := Pair.mem_sharp.1 (hJ (he.mem i)) _ (he.mem j)
  simp [gramOn, hn]

omit [DecidableEq ι] in
/-- From the coordinates in the dual basis to the vectors. -/
private theorem dual_rows (hS : S.PosDef) (he : IsBasis e J ℚ) {G X : Matrix (Fin r) (Fin r) ℤ}
    (hG : ratM G = gramOn S.bilin e) {R : ℚ} (hX : IsShortDual G X R) {W : Matrix (Fin r) ι ℚ}
    (hW : W = ratM X * (ratM G)⁻¹ * of e) :
    (∀ i, W i ∈ Pair.sharp S J) ∧ LinearIndependent ℚ W ∧ ∀ i, quad S (W i) ≤ R := by
  have coords : W * (S * (of e)ᵀ) = ratM X := by
    rw [hW, Matrix.mul_assoc, show of e * (S * (of e)ᵀ) = gramOn S.bilin e from
      (Matrix.mul_assoc ..).symm.trans (gramQ_eq ..).symm, hG,
      nonsing_inv_mul_cancel_right _ _ (hS.isInner.posDef he.indep).isUnit_det]
  refine ⟨fun i => Pair.mem_sharp.2 fun x hx => ?_, .of_comp (S * (of e)ᵀ).vecMulLinear ?_,
    fun i => (hX.short i).trans_eq' ?_⟩
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (he.spannedLattice_eq.ge hx)
    have this (j) : W i ⬝ᵥ S *ᵥ e j = X i j := congrFun₂ coords i j
    exact ⟨∑ j, c j * X i j, by simp [bilin_apply, this, -zsmul_eq_mul,
      zsmul_eq_mul (_ : ℚ)]⟩
  · change LinearIndependent ℚ (W * (S * (of e)ᵀ)).row
    rw [coords, linearIndependent_rows_iff_isUnit, isUnit_iff_isUnit_det]
    exact ((det_map_ne_zero Int.cast_injective).2 hX.det_ne).isUnit
  · change (ratM X * ((ratM G)⁻¹ * (ratM X)ᵀ)) i i = (W * (S * Wᵀ)) i i
    have : W * (S * Wᵀ) = (W * (S * (of e)ᵀ)) * ((ratM G)⁻¹ * (ratM X)ᵀ) := by
      conv_lhs => rhs; rw [hW, transpose_mul, transpose_mul, transpose_nonsing_inv, hG,
        (hS.isInner.posDef he.indep).isSymm.eq, ← hG]
      simp only [Matrix.mul_assoc]
    rw [this, coords]

end

private theorem IsHull.basis [Enumeration ι] {Q} (hQ : IsHull S N L Q) :
    IsBasis (rankBasis (Enumeration.card (Oct × ι)) (hull S L N Q)) (hull S L N Q) ℚ :=
  have := hQ.isLattice; isBasis_rankBasis (Enumeration.card_eq _).symm

variable (h : HullIn S L N ε)
include h

omit [DecidableEq ι] in
private theorem HullIn.discr_pos : 1 ≤ discr S N := have := h.pair.latN; Eight.discr_pos h.pair.posDef

private theorem HullIn.valid [Enumeration ι] {Q} (hQ : IsHull S N L Q) : FormQuery.Valid
    ⟨_, (gramOn (eight S).bilin (rankBasis (Enumeration.card (Oct × ι)) (hull S L N Q))).map Rat.num, ε / 2⟩ := by
  have := h.pair.pos
  refine ⟨card_oct.ge.trans' (by have := Fintype.card_pos (α := ι); omega), ?_, h.eps.half⟩
  exact posDef_map_intCast_iff.1
    ((ratM_gram hQ.basis hQ.unimodular.1).symm.subst (hQ.isPair.posDef.isInner.posDef hQ.basis.indep))

omit [DecidableEq ι] in
private theorem HullIn.sure_squares :
    (squares (discr S N) (ε / 2)).inr.Sure preAns fun o => ∀ Q ∈ o, IsHull S N L Q := fun o ho Q hQ =>
  ⟨h.pair, h.integral, (Eight.sure_squares h.discr_pos o (out_inr.1 ho) Q hQ).2⟩

variable [Enumeration ι] [Enc ι]

/-- Proposition 39.3: the calls and the output. -/
theorem abides_hullAlg :
    (hullAlg S L N ε).Abides preAns (PreOk (8 * Fintype.card ι)) fun o => ∀ x ∈ o, HullOk S L N x := by
  refine .step_bind (.bind ⟨h.sure_squares, (Abides.of_sure fun _ => id).inr.asks⟩ ?_)
  rintro (_ | Q) hQ
  · exact .pure (by simp)
  replace hQ := hQ Q rfl
  refine .step_bind (.step_bind (.ask ⟨h.valid hQ, card_oct⟩ fun o ho => .step ?_))
  intro x hx
  obtain ⟨X, hX, rfl⟩ := Option.mem_map.1 hx
  obtain ⟨mem, indep, short⟩ := dual_rows hQ.isPair.posDef hQ.basis (ratM_gram hQ.basis hQ.unimodular.1)
    (ho (h.valid hQ) X hX) rfl
  exact ⟨hQ, hQ.basis, mem, indep, fun i => (short i).trans_eq (by simp only [card_oct]; push_cast; ring)⟩

/-- Proposition 39.3: the probability of "failure". -/
theorem prob_hullAlg : (hullAlg S L N ε).prob preLaws (· = none) ≤ .ofReal ε := by
  refine (prob_bind_le (prob_inr.trans_le (prob_squares h.eps.half.1)) ?_).trans_eq h.eps.ofReal_half
  rintro (_ | Q) o hQ
  · exact (hQ rfl).elim
  refine le_trans ?_ (Task.prob_ask (T := dualTask) (h.valid (h.sure_squares _ (o.mono preAns_of_laws) Q rfl)))
  exact (prob_mono (t := inl _) fun a _ => by simp [dualTask]).trans_eq prob_inl

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {S X : ∀ i, Matrix (ι i) (ι i) ℚ} {L N : ∀ i, Submodule ℤ (ι i → ℚ)}
  {ε : Γ.ι → ℚ} {Q : Γ.ι → Matrix (Fin 4) (Fin 4) ℤ}

omit h

private theorem leafCount_prod_fun_le {ι : Type} [Fintype ι] [Enumeration ι] [Enc ι]
    {κ δ ε : Type} [Fintype κ] [Enumeration κ] [Enc κ] [Enc δ] [Enc ε] {f : κ × ι → δ} {g : ι → ε}
    {k : ℕ} (h : ∀ a i, leafCount (f (a, i)) ≤ k * leafCount (g i)) :
    leafCount f ≤ (leafCount (Enumeration.list : List κ) + Fintype.card κ * (k + 1) + 1) * leafCount g := by
  have count : Fintype.card ι ≤ leafCount g := Enumeration.card_eq ι ▸ (card_lt_leafCount g).le
  have values : ∑ a, ∑ i, leafCount (f (a, i)) ≤ Fintype.card κ * (k * ∑ i, leafCount (g i)) := by
    grw [h]
    simp [Finset.mul_sum]
  have indices : ∑ a : κ, ∑ i : ι, leafCount (a, i) =
      (∑ a : κ, leafCount a) * Fintype.card ι + Fintype.card κ * ∑ i : ι, leafCount i := by
    simp [show ∀ (a : κ) (i : ι), leafCount (a, i) = leafCount a + leafCount i from fun _ _ => rfl,
      Finset.sum_add_distrib, Finset.mul_sum, mul_comm]
  simp only [leafCount_fun, leafCount_list, Enumeration.sum_map_list, Fintype.sum_prod_type] at *
  grw [values, indices, count]
  nlinarith [Nat.zero_le (Fintype.card κ * k), Nat.zero_le (∑ i : ι, leafCount i), Nat.zero_le (∑ i, leafCount (g i))]

omit [∀ i, DecidableEq (ι i)] in
@[poly] theorem poly_eight (hX : Poly Γ X) : Poly Γ fun i => eight (X i) := by
  refine .resize (by poly [eight]) (((PBd.const (2 ^ 11)).mul hX.leafCount).of_le fun i => ?_)
  have entry (a b : Oct) (x : ℚ) : leafCount ((1 : Matrix Oct Oct ℚ) a b * x) ≤ 8 * leafCount x := by
    have : 0 < leafCount x := BinaryTree.size_pos _
    have : leafCount (0 : ℚ) ≤ 8 := by decide
    rw [one_apply]
    split <;> simp <;> omega
  have row (a j) := leafCount_prod_fun_le (f := eight (X i) (a, j)) (g := X i j) fun b k => entry a b _
  exact (leafCount_prod_fun_le (f := eight (X i)) (g := X i) row).trans (Nat.mul_le_mul_right _ (by decide))

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
@[poly] theorem poly_corner {Y : ∀ i, Matrix (Oct × ι i) (Oct × ι i) ℚ} (hι : PolyEnum Γ ι) (hY : Poly Γ Y) :
    Poly Γ fun i => corner (Y i) :=
  .submatrix_inj hι hι hY (by poly) (by poly) (fun _ => Prod.mk_right_injective _) fun _ => Prod.mk_right_injective _

/-- The determinant of the Gram matrix of the HNF basis; it is the order of `N^♯ / N`, which bounds its length. -/
private theorem poly_discr (hS : Poly Γ S) (hN : Poly Γ N) (h : ∀ i, (S i).PosDef) (h' : ∀ i, (N i).IsLattice ℚ)
    (integral : ∀ i, N i ≤ Pair.sharp (S i) (N i)) : Poly Γ fun i => discr (S i) (N i) := by
  have hι := hS.enum_of_matrix
  have basis i : IsBasis (zBasis (N i)) (N i) ℚ := isBasis_zBasis (h' i).fg
  have he := hN.zBasis
  have hr := he.enum_of_fun
  have low : Low Γ fun i => of (zBasis (N i)) := ⟨_, by poly, fun i => (near_std (N i)).ht_zBasis⟩
  have det := Poly.det (.const 1) ((low_gram hι.card_bd (.of_poly hS) low).resize (.const 1) hr hr (gram.poly hS he))
  have lat i := isLattice_sharp_of (h i) (h' i)
  have near i : ZNear _ (Pair.sharp (S i) (N i)) (N i) := ((near_std (N i)).sharp.trans
    (near_sharp_std (h i) (.inv_of_leafCount _) (.of_leafCount _))).trans (near_std (N i)).symm
  refine (det.rat_num.int_natAbs.congr fun i => ?_).resize_small (.nat_le_two_pow (by poly [hι.card_bd])) fun i =>
    (relIndex_eq_discr (h i) (integral i)).ge.trans (near i).relIndex_le
  rw [det_gram (h i) (integral i) (basis i), Rat.num_natCast, Int.natAbs_natCast]

private theorem near_power {ι κ : Type} {N : Submodule ℤ (ι → ℚ)} {a : ℕ} (h : ZNear a N (integerVectors ι)) :
    ZNear a (power κ N) (integerVectors (κ × ι)) :=
  h.imp fun _ ⟨pos, le, left, right⟩ =>
    ⟨pos, le, fun _ hy p => left _ (hy p.1) p.2, fun _ hy a => right _ fun i => hy (a, i)⟩

/-- `J` is near the integer vectors, as `N^8 ⊆ J ⊆ N^8 + (L^♯)^8`. -/
theorem near_hull_of_ht {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] {S : Matrix ι ι ℚ} {L N Q}
    {a b : ℕ} (h : IsPair S N L) (inv : Ht a S⁻¹) (form : Ht b S) :
    ZNear (5 * leafCount N + (5 * leafCount L + (a + b))) (hull S L N Q) (integerVectors (Oct × ι)) :=
  have := h.latL
  have := h.latN
  (near_power (near_std N)).sup (near_power ((near_std L).sharp.trans (near_sharp_std h.posDef inv form))) act_graph_le

theorem near_hull {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] {S : Matrix ι ι ℚ} {L N Q}
    (h : IsPair S N L) : ZNear (5 * (leafCount N + leafCount L + leafCount S)) (hull S L N Q)
    (integerVectors (Oct × ι)) :=
  (near_hull_of_ht h (.inv_of_leafCount S) (.of_leafCount S)).mono (by omega)

private theorem poly_power {κ : Type} [Fintype κ] [DecidableEq κ] [Enumeration κ] [Enc κ] [Enc.Injective κ]
    (hκ : PolyEnum Γ fun _ => κ) (hι : PolyEnum Γ ι) (hN : Poly Γ N) (h : ∀ i, (N i).IsLattice ℚ) :
    Poly Γ fun i => power κ (N i) := by
  refine .resize_small ?_ (small_near_std (.matrix_zero (hκ.prod hι) (hκ.prod hι) (.const (0 : ℚ))) (by poly)) fun i =>
    near_power (near_std (N i))
  have h1 := (Poly.const (1 : ℚ)).matrix_one (hκ.prod hι)
  exact (Poly.ziSup (.pi_zero (hκ.prod hι) (.const 0)) (.lam hκ (poly_act (.submatrix_cols hι.weaken h1.weaken
    (Poly.var.weaken.mk .var)) hN.weaken fun _ => (h _).fg)) fun i _ => (h i).fg.map _).congr fun _ =>
      power_eq_iSup.symm

@[poly] theorem poly_hull (hS : Poly Γ S) (hL : Poly Γ L) (hN : Poly Γ N) (hQ : Poly Γ Q)
    (h : ∀ i, IsPair (S i) (N i) (L i)) : Poly Γ fun i => hull (S i) (L i) (N i) (Q i) := by
  have hι := hS.enum_of_matrix
  have lat i := have := (h i).latL; isLattice_sharp (L := L i) (h i).posDef
  have fg i := (isLattice_power (κ := Fin 4) (N := Pair.sharp (S i) (L i))).fg
  have hg : Poly Γ fun i => graph (ι i) (Q i) :=
    .kroneckerMap .const hι (.fromRows (.const _) (hQ.matrix_map Poly.var.rat_intCast).transpose_sq)
      ((Poly.const 1).matrix_one hι) (Poly.var.fst.rat_mul Poly.var.snd)
  have hι' := PolyEnum.prod (J := fun _ => Oct) .const hι
  refine .resize_small ?_ (small_near_std (.matrix_zero hι' hι' (.const (0 : ℚ))) (by poly)) fun i => near_hull (h i)
  exact Poly.zsup (poly_power .const hι hN fun i => (h i).latN)
    (poly_act hg (poly_power .const hι
    (poly_sharp hS hL (fun i => (h i).posDef) fun i => (h i).latL) lat) fg)
    (fun i => have := (h i).latN; isLattice_power.fg) fun i => (fg i).map _

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
private theorem poly_rows {m : Γ.ι → ℕ} {X G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} {e : ∀ i, Fin (m i) → ι i → ℚ}
    (hι : PolyEnum Γ ι) (hX : Poly Γ X) (hG : Poly Γ G) (he : Poly Γ e) :
    Poly Γ fun i => ratM (X i) * (ratM (G i))⁻¹ * of (e i) := by poly

variable (hS : Poly Γ S) (hL : Poly Γ L) (hN : Poly Γ N) (hε : Poly Γ ε) (ok : ∀ i, HullIn (S i) (L i) (N i) (ε i))
include hε

derive_poly bd hullEvents

include hS hL hN ok in
/-- Proposition 39.3: the steps between the calls. -/
@[poly]
theorem feas_hullAlg (c : ℕ) : Feas Γ (fun _ => preSmall c) fun i => hullAlg (S i) (L i) (N i) (ε i) := by
  have hι := PolyEnum.prod (J := fun _ => Oct) .const hS.enum_of_matrix
  have hm := hι.enumCard
  have hε' := hε.rat_div (.const 2)
  have h8 := poly_eight hS
  let Δ := Γ.all fun _ => Matrix (Fin 4) (Fin 4) ℤ
  let e (p : Δ.ι) := rankBasis (Enumeration.card (Oct × ι p.1)) (hull (S p.1) (L p.1) (N p.1) p.2.1)
  have bits : PBd Γ fun i => 5 * (leafCount (N i) + leafCount (L i) + leafCount (S i)) := by poly
  have cells : PBd Γ fun i => Enumeration.card (Oct × ι i) * Enumeration.card (Oct × ι i) :=
    h8.leafCount.of_le fun i => card_mul_card_le (eight (S i))
  have low : Low Δ fun p => of (e p) := ⟨_, (bits.add bits).weaken, fun p => (near_hull (ok _).pair).ht_rankBasis _⟩
  have he : Poly Δ e := low.resize (.const 1) (.fin hm.weaken) hι.weaken
    ((poly_hull hS.weaken hL.weaken hN.weaken .var fun p => (ok _).pair).rankBasis (.fin hm.weaken))
    (cells.weaken.of_le fun _ => by simp)
  have lowG := low_gram hι.card_bd.weaken (.of_poly h8.weaken) low
  have short : Small Γ (fun i => Matrix (Fin (Enumeration.card (Oct × ι i))) (Oct × ι i) ℚ) fun i W =>
      ∃ Q, (∀ k, W k ∈ Pair.sharp (eight (S i)) (hull (S i) (L i) (N i) Q)) ∧
        ∀ k, quad (eight (S i)) (W k) ≤ (12 * (Enumeration.card (Oct × ι i) : ℕ)) ^ 2 := by
    have height : PBd Γ fun i => 5 * (leafCount (N i) + leafCount (L i) + leafCount (S i)) +
        (4 * leafCount (eight (S i)) + leafCount (eight (S i))) +
        (4 * leafCount (eight (S i)) + (Enumeration.card (Oct × ι i) + 4) * 2) := by poly
    refine (Small.matrix (.fin hm) hι (.rat height height) (cells.of_le fun _ => by simp)).mono
      fun i W ⟨Q, mem, norm⟩ j k => ?_
    have pos := posDef_eight (ok i).pair.posDef
    have near := (near_hull (Q := Q) (ok i).pair).sharp.trans
      (near_sharp_std pos (.inv_of_leafCount _) (.of_leafCount _))
    have rank : (12 * (Enumeration.card (Oct × ι i) : ℕ) : ℚ) ≤ 2 ^ (Enumeration.card (Oct × ι i) + 4) := by
      exact_mod_cast (Nat.mul_le_mul (by decide : 12 ≤ 2 ^ 4) Nat.lt_two_pow_self.le).trans_eq (by ring)
    have ht := near.ht mem fun l =>
      (Ht.inv_of_leafCount _).abs_le_of_quad_le pos ((norm l).trans (by grw [rank, pow_mul]))
    exact ⟨ht.den_le j k, ht.abs_le j k⟩
  have last {Θ : Ctx} {φ : Θ.ι → Γ.ι} (le : Θ.Le Γ φ) {Q : Θ.ι → Matrix (Fin 4) (Fin 4) ℤ} {e : ∀ p, Frame (ι (φ p))}
      {G : ∀ p, Matrix (Fin (Enumeration.card (Oct × ι (φ p)))) (Fin (Enumeration.card (Oct × ι (φ p)))) ℤ}
        (hQ : Poly Θ Q)
      (he : Poly Θ e) (hG : Poly Θ G) (valid : ∀ p, FormQuery.Valid ⟨_, G p, ε (φ p) / 2⟩)
      (rows : ∀ p X, (ask (S := dualSig) ⟨_, G p, ε (φ p) / 2⟩).inl.Out (preSmall c) (some X) →
        ∃ Q, (∀ k, (ratM X * (ratM (G p))⁻¹ * of (e p)) k ∈
            Pair.sharp (eight (S (φ p))) (hull (S (φ p)) (L (φ p)) (N (φ p)) Q)) ∧
          ∀ k, quad (eight (S (φ p))) ((ratM X * (ratM (G p))⁻¹ * of (e p)) k) ≤
            (12 * (Enumeration.card (Oct × ι (φ p)) : ℕ)) ^ 2) :
      Feas Θ (fun _ => preSmall c) fun p => (ask (S := dualSig) ⟨_, G p, ε (φ p) / 2⟩).inl.bind fun o =>
        Alg.step [39, 3, 5] (o.map fun X => ((Q p, e p, ratM X * (ratM (G p))⁻¹ * of (e p)) : HullOut (ι (φ p)))) := by
    refine .bind (.inl (Task.feas_ask (T := dualTask) (FormQuery.poly_of (hm.le le) hG (hε'.le le)) valid))
      (.step _ (Poly.var.option_map (.mk hQ.weaken⁺ (.mk he.weaken⁺ ?_))))
    exact (poly_rows (hι.le le).weaken⁺ .var hG.weaken⁺ he.weaken⁺).resize_small
      (short.le le).weaken⁺ fun p => rows _ _ (p.2.2 ▸ p.1.2.2)
  have hd := poly_discr hS hN (fun i => (ok i).pair.posDef) (fun i => (ok i).pair.latN)
    fun i => (ok i).pair.le.trans (ok i).integral
  refine .step_share hd fun {known} hd =>
    .andThen (.inr (feas_squares hd hε'.weaken (fun p => (ok p.1).discr_pos) _)) ?_
  let found := (Γ.ext _ known).ext _ fun p Q =>
    (squares (discr (S p.1) (N p.1)) (ε p.1 / 2)).inr.Out (preSmall c) (some Q)
  have hQ (p : found.ι) := (ok p.1.1).sure_squares _ (p.2.2.mono (preAns_of_small c)) _ rfl
  have place : found.Le Δ fun p => ⟨p.1.1, p.2.1, trivial⟩ := Ctx.Le.refl.ext.ext.cut .var fun _ => trivial
  refine .step_share (he.le place) fun he => ?_
  refine .step_share (((lowG.le place.ext).resize (.const 1) (.fin hm.weaken⁺) (.fin hm.weaken⁺)
    (gram.poly h8.weaken⁺ he) (PBd.of_le cells.weaken⁺ fun _ => by simp)).matrix_map (φ := fun _ => Rat.num)
    Poly.var.rat_num) fun hG => ?_
  refine last Ctx.Le.refl.ext⁺ Poly.var.weaken.weaken he.weaken hG (fun p => (ok _).valid (hQ p.1.1)) fun p X out => ?_
  have hull := hQ p.1.1
  have rows := dual_rows hull.isPair.posDef hull.basis (ratM_gram hull.basis hull.unimodular.1)
    ((out_inl.1 out ((ok _).valid hull)).1 _ rfl) rfl
  exact ⟨_, rows.1, rows.2.2⟩

end QL.Eight
