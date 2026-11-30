/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Weyl.Tab
import QL.P01.Square.Alpha
import QL.P01.Weyl.Standard
import QL.P01.Weyl.Places
import QL.P01.Weyl.LR
import QL.P01.Shape.Basic
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Word
public import QLStatement.P01.Lemmas.Descent.Chart

/-! # The dual Cauchy identity, the hook-content formula (Fact 21.5) and dimensions in Section 21.2 -/

public section

/-! ## The dual Cauchy identity for Schur polynomials (Fact 21.5, at a diagonal matrix)

Pieri's rule, applied `m` times, expands `∏ (1 + x_a) ^ m` over chains of vertical strips. -/

namespace QL.Square

open Finset Shape

variable {n m : ℕ} {R : Type*} [CommRing R]

/-- The Schur polynomial of `μ` if `μ` is a shape, and zero otherwise. -/
private def sch (x : Fin n → R) (μ : Fin n → ℕ) : R := if h : Antitone μ then schurPoly (Shape.mk μ h).len x else 0

private theorem sch_coe (x : Fin n → R) (ν : Shape n) : sch x ν = schurPoly ν.len x := dite_eq_left ν.antitone

private theorem sum_column (f : Finset (Fin n) → R) :
    ∑ k ∈ range (n + 1), ∑ P : Word n fun _ : Fin 1 => k, f (P 0).1 = ∑ S, f S := by
  rw [← powerset_univ, sum_powerset, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_subtype (p := (· ∈ Set.powersetCard (Fin n) k)) (powersetCard k univ) (by simp)]
  exact Fintype.sum_equiv (Word.uniqueEquiv _) _ _ fun _ => rfl

/-- Pieri's rule. -/
private theorem sch_mul_prod (x : Fin n → R) {μ : Fin n → ℕ} (h : Antitone μ) :
    sch x μ * ∏ a, (1 + x a) = ∑ S, sch x (μ + indicatorVector S) := by
  have hs {k} (P : Word n fun _ : Fin 1 => k) : P.Semistandard := fun i j h => by omega
  have hw {k} (P : Word n fun _ : Fin 1 => k) : P.wt = indicatorVector (P 0).1 := Fin.sum_univ_one _
  rw [prod_one_add, powerset_univ, ← sum_column, ← sum_column, mul_sum, sch, dite_eq_left h]
  refine sum_congr rfl fun k _ =>
    Eq.trans ?_ ((schur_mul_schur (c := fun _ : Fin 1 => k) monotone_const ⟨μ, h⟩ x).trans ?_)
  · simp [schurPoly, hs, hw, indicatorVector]
  · rw [sum_filter]
    refine sum_congr rfl fun P _ => ?_
    rw [← hw]
    split_ifs with hP
    · rw [← sch_coe, coe_addVec hP.antitone_wt, coe_mk]
    · rw [sch, dite_eq_right fun h' => hP ((LR.dominant_iff_of_le_one le_rfl).2 (by exact h'))]

private theorem psum_succ_tail {M : Type*} [AddCommMonoid M] (y : Fin (m + 1) → M) (k : ℕ) :
    psum y (k + 1) = y 0 + psum (fun i => y i.succ) k := by
  simp [psum, sum_filter, Fin.sum_univ_succ]

open Classical in
/-- Pieri's rule, `m` times. -/
private theorem sch_mul_prod_pow (x : Fin n → R) (μ : Fin n → ℕ) : sch x μ * (∏ a, (1 + x a)) ^ m =
    ∑ S : Fin m → Finset (Fin n) with ∀ k, Antitone (μ + psum (fun i => indicatorVector (S i)) k),
      sch x (μ + ∑ i, indicatorVector (S i)) := by
  induction m generalizing μ with
  | zero =>
    by_cases h : Antitone μ
    · simp [psum, h]
    · simp [psum, h, sch]
  | succ m ih =>
    by_cases h : Antitone μ; swap
    · rw [sch, dite_eq_right h, zero_mul, filter_false_of_mem fun S _ hS => h (by simpa using hS 0), sum_empty]
    simp only [pow_succ', ← mul_assoc, sch_mul_prod x h, sum_mul, ih, sum_filter]
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun T _ => sum_congr rfl fun S _ => if_congr ?_ ?_ rfl
    · rw [iff_comm, ← Nat.and_forall_add_one]
      simp [psum_succ_tail, h, add_assoc]
    · simp [Fin.sum_univ_succ, add_assoc]

/-- A tableau is semistandard if and only if its columns increase from left to right. -/
private theorem semistandard_iff {ν : Shape m} (hn : ν.cols ≤ n) (Q : Tab ν) :
    Word.Semistandard Q ↔ ∀ a b : Fin n, a ≤ b → ColLE (Q.col a) (Q.col b) := by
  refine ⟨fun h a b hab => ?_, fun h => (Word.semistandard_iff_colLE ν.monotone_len).2 fun i j hij => ?_⟩
  · by_cases hb : b.1 < ν.cols
    · rw [Tab.col, Tab.col, dite_eq_left hb, dite_eq_left ((Fin.le_def.1 hab).trans_lt hb)]
      exact h.colLE ν.monotone_len (Fin.rev_le_rev.2 hab)
    · rw [Tab.col.eq_1 _ b, dite_eq_right hb]
      exact ⟨Nat.zero_le _, fun k => k.elim0⟩
  · have e (i : Fin ν.cols) : Q.col (i.rev.castLE hn) = (Q i).1 := by
      rw [Tab.col, dite_eq_left (show (i.rev.castLE hn).1 < _ from i.rev.2)]
      exact congrArg (fun i => (Q i).1) i.rev_rev
    rw [← e, ← e]
    exact h _ _ (by simp [Fin.le_def]; omega)

open Classical in
/-- The chains of vertical strips are the transposes of the semistandard tableaux of the conjugate shape. -/
private theorem card_chains {ν : Shape m} (hn : ν.cols ≤ n) :
    #{S ∈ ({S | ∀ k, Antitone (psum (fun i => indicatorVector (S i)) k)} : Finset (Fin m → Finset (Fin n))) |
      ∑ i, indicatorVector (S i) = fun a : Fin n => ν.colLen a} = Fintype.card (SST ν) := by
  let T (Q : Tab ν) (i : Fin m) : Finset (Fin n) := {a | i ∈ Q.col a}
  have hT (Q : Tab ν) : Word.Semistandard Q ↔ ∀ k, Antitone (psum (fun i => indicatorVector (T Q i)) k) := by
    simp only [semistandard_iff hn, colLE_iff_psum, Antitone, psum, Finset.sum_apply, indicatorVector, T,
      mem_filter_univ]
    exact ⟨fun h k a b hab => h a b hab k, fun h a b hab k => h k hab⟩
  refine (card_bij (fun Q _ => T Q.1) (fun Q _ => ?_) (fun Q _ Q' _ h => ?_) fun S hS => ?_).symm
  · simp only [mem_filter, mem_univ, ← hT, Q.2, true_and]
    ext a
    simp [indicatorVector, T, Tab.card_col]
  · refine Subtype.ext (Tab.ext_col fun k => ?_)
    by_cases hk : k < n
    · ext i
      simpa [T] using Finset.ext_iff.1 (congrFun h i) ⟨k, hk⟩
    · rw [Tab.col, Tab.col, dite_eq_right (by omega), dite_eq_right (by omega)]
  · simp only [mem_filter, mem_univ, true_and] at hS
    obtain ⟨Q, hQ⟩ := ((ν.padMatching hn).word m).surjective fun a =>
      ⟨({i | a ∈ S i} : Finset _), by simpa [indicatorVector] using congrFun hS.2 a⟩
    obtain rfl : T Q = S := by
      ext i a
      simp [T, ← ν.padMatching_word hn, hQ]
    exact ⟨⟨Q, (hT Q).2 hS.1⟩, mem_univ _, rfl⟩

/-- The dual Cauchy identity for Schur polynomials; `conj lam` is the conjugate partition. -/
private theorem prod_one_add_pow (x : Fin n → R) (conj : Shape n → Shape m)
    (h : ∀ lam ∈ upTo n m, ∀ k, (conj lam).colLen k = lam.row k) :
    (∏ a, (1 + x a)) ^ m = ∑ lam ∈ upTo n m, (Fintype.card (SST (conj lam)) : R) * schurPoly lam.len x := by
  classical
  have h0 : sch x 0 = 1 := by
    have : IsEmpty (Fin (0 : Shape n).cols) := ⟨fun i => by simpa using i.2⟩
    rw [← Shape.coe_zero, sch_coe]
    simp [schurPoly, Word.Semistandard, Word.wt]
  have := sch_mul_prod_pow (m := m) x 0
  simp only [h0, one_mul, zero_add] at this
  rw [this, ← sum_fiberwise_of_maps_to' (t := (upTo n m).map ⟨(⇑), DFunLike.coe_injective⟩) fun S hS => ?_, sum_map]
  · refine sum_congr rfl fun lam hl => ?_
    rw [sum_const, nsmul_eq_mul, ← card_chains (n := n) (colLen_eq_zero.1 ((h lam hl n).trans (lam.row_of_le le_rfl)))]
    simp only [h lam hl, row_coe]
    exact congrArg _ (sch_coe x lam)
  · have hm := (mem_filter.1 hS).2 m
    rw [psum_of_le _ le_rfl] at hm
    refine mem_map.2 ⟨⟨_, hm⟩, mem_upTo.2 ?_, rfl⟩
    unfold cols row extendByZero
    split
    · simpa [indicatorVector] using card_le_univ (α := Fin m) _
    · exact Nat.zero_le _

end QL.Square

/-! ## The dual Cauchy identity (Fact 21.5) -/

namespace QL

variable {δ : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ι → ℕ} {d' : κ → ℕ}

/-- The projection onto the span of the flag vectors does not depend on the order of the factors. -/
theorem Matching.projOf_VW (σ : Matching d d') :
    projOf (VW δ d ℚ) = (projOf (VW δ d' ℚ)).submatrix (σ.word δ) (σ.word δ) := by
  refine projOf_eq_submatrix fun x => ?_
  rw [← σ.comp_mem_VW, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem Matching.finrank_VW (σ : Matching d d') : Module.finrank ℚ (VW δ d ℚ) = Module.finrank ℚ (VW δ d' ℚ) := by
  rw [← Nat.cast_inj (R := ℚ), ← trace_projOf, ← trace_projOf, σ.projOf_VW]
  exact (σ.word δ).sum_comp fun B => projOf (VW δ d' ℚ) B B

namespace Shape

variable {D n m : ℕ}

/-- The conjugate partition, as a shape with `m` rows (cut off if `λ_1 > m`). -/
@[expose] def conjTo (lam : Shape D) (m : ℕ) : Shape m := ⟨fun j => lam.colLen j, fun _ _ h => lam.colLen_antitone h⟩

/-- The same partition, as a shape with `n` rows (cut off if `λ` has more than `n` parts). -/
@[expose] def resize (lam : Shape D) (n : ℕ) : Shape n := ⟨fun a => lam.row a, fun _ _ h => lam.row_antitone h⟩

@[simp] theorem conjTo_apply (lam : Shape D) (j : Fin m) : lam.conjTo m j = lam.colLen j := rfl

@[simp] theorem resize_apply (lam : Shape D) (a : Fin n) : lam.resize n a = lam.row a := rfl

theorem row_conjTo {lam : Shape D} (h : lam.cols ≤ m) (j : ℕ) : (lam.conjTo m).row j = lam.colLen j := by
  rcases lt_or_ge j m with hj | hj
  · rw [row_of_lt _ hj, conjTo_apply]
  · rw [row_of_le _ hj, colLen_eq_zero.2 (h.trans hj)]

theorem colLen_conjTo {lam : Shape D} (h : lam.cols ≤ m) (k : ℕ) : (lam.conjTo m).colLen k = lam.row k :=
  eq_of_forall_lt_iff fun a => by rw [lt_colLen_iff, row_conjTo h, lt_colLen_iff]

theorem row_resize {lam : Shape D} (h : lam.row n = 0) (a : ℕ) : (lam.resize n).row a = lam.row a := by
  rcases lt_or_ge a n with ha | ha
  · rw [row_of_lt _ ha, resize_apply]
  · rw [row_of_le _ ha, row_eq_zero_of_le h ha]

/-- The rows of `λ` are the columns of `λ'`. -/
@[expose] noncomputable def conjMatching {lam : Shape D} (h : lam.cols ≤ m) : Matching lam (lam.conjTo m).len :=
  (lam.conjTo m).matching _ fun g hg => by
    rw [mult, row_conjTo h, row_conjTo h, colLen, colLen, ← Finset.card_sdiff_of_subset fun a => by simp; omega]
    congr 1
    ext a
    simp
    omega

/-- `λ` and `λ.resize n` have the same columns. -/
@[expose] noncomputable def resizeMatching {lam : Shape D} (h : lam.row n = 0) : Matching lam.len (lam.resize n).len :=
  (lam.resize n).matching _ fun g hg => by rw [lam.card_len_eq hg, mult, mult, row_resize h, row_resize h]

theorem finrank_VW_len {lam : Shape D} (h : lam.row n = 0) :
    Module.finrank ℚ (VW n lam.len ℚ) = dimV (lam.resize n) := (resizeMatching h).finrank_VW

/-- If `λ` has more than `n` parts, there is no tableau of shape `λ` with entries in `[n]`. -/
theorem isEmpty_word {lam : Shape D} (h : lam.row n ≠ 0) : IsEmpty (Word n lam.len) :=
  have h1 := lam.lt_colLen_iff.2 (Nat.pos_of_ne_zero h)
  ⟨fun A => (A (Fin.rev ⟨0, colLen_pos.1 (by omega)⟩)).le.not_gt (by rwa [Shape.len, Fin.rev_rev])⟩

end Shape

end QL

namespace QL.Square

open Matrix Shape

variable {D n m : ℕ}

theorem prAt_mul_wordMat (lam : Shape D) (γ : Matrix (Fin n) (Fin n) ℂ) :
    prAt n lam * wordMat lam.len γ = wordMat lam.len γ * prAt n lam := by
  simpa only [mat_wordRep, prAt] using! invariant_VW.isEquivariant_projOf.map_mul_mat (Rat.castHom ℂ) γ

theorem Ndim_eq_dimV {lam : Shape D} (h : lam.cols ≤ m) : Ndim lam m = dimV (lam.conjTo m) :=
  (conjMatching h).finrank_VW

/-- PAPER. After Fact 21.5: `N_λ(m) = 0` if and only if `λ_1 > m`. -/
theorem Ndim_eq_zero_iff (lam : Shape D) : Ndim lam m = 0 ↔ m < lam.cols := by
  refine ⟨fun h => not_le.1 fun h' => (dimV_pos _).ne' ((Ndim_eq_dimV h').symm.trans h), fun h => ?_⟩
  have hD : 0 < D := Nat.pos_of_ne_zero fun e => by simp [cols, lam.row_of_le e.le] at h
  have : IsEmpty (Word m lam) := ⟨fun A => h.not_ge ((lam.row_of_lt hD).trans_le (A ⟨0, hD⟩).le)⟩
  exact Module.finrank_zero_of_subsingleton

private theorem trace_prAt_resize {lam : Shape n} (h : lam.row D = 0) (A : Matrix (Fin n) (Fin n) ℂ) :
    (wordMat (lam.resize D).len A * prAt n (lam.resize D)).trace = (wordMat lam.len A * prAt n lam).trace := by
  let σ := resizeMatching h
  simp only [prAt, σ.projOf_VW, trace, diag, mul_apply, ← (σ.word n).sum_comp, σ.wordMat_word, map_apply,
    submatrix_apply]

/-- The identity at a diagonal matrix. -/
private theorem det_one_add_diagonal_pow (hD : n ≤ D) (x : Fin n → ℂ) : (1 + diagonal x).det ^ m =
    ∑ lam ∈ upTo D m, (Ndim lam m : ℂ) * (wordMat lam.len (diagonal x) * prAt n lam).trace := by
  have h (ν : Shape n) := row_resize (ν.row_of_le hD)
  rw [← diagonal_one, diagonal_add, det_diagonal,
    prod_one_add_pow x (conjTo · m) fun lam hl => colLen_conjTo (mem_upTo.1 hl)]
  refine Finset.sum_of_injOn (resize · D) (fun ν _ ν' _ e => ext_row fun a _ => ?_) (fun ν hν => ?_)
    (fun lam hl hn => ?_) fun ν hν => ?_
  · rw [← h, ← h ν', show ν.resize D = _ from e]
  · simpa [cols, h] using hν
  · have h0 : lam.row n ≠ 0 := fun h0 => hn ⟨lam.resize n, by simpa [cols, row_resize h0] using hl,
      ext_row fun a _ => by rw [h, row_resize h0]⟩
    have := isEmpty_word h0
    simp
  · have e : (ν.resize D).conjTo m = ν.conjTo m :=
      Shape.ext fun j => eq_of_forall_lt_iff fun a => by simp only [conjTo_apply, lt_colLen_iff, h]
    rw [trace_prAt_resize (ν.row_of_le hD), Ndim_eq_dimV (by simpa [cols, h] using hν), e, dimV_eq_card, trace_mul_comm]
    rw [prAt, ← mat_wordRep, ← LR.aeval_character invariant_VW, LR.character_V]
    simp [schurPoly]

/-- The identity at a Hermitian matrix, which is conjugate to a diagonal matrix. -/
private theorem det_one_add_pow_of_isHermitian (hD : n ≤ D) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (1 + A).det ^ m = ∑ lam ∈ upTo D m, (Ndim lam m : ℂ) * (wordMat lam.len A * prAt n lam).trace := by
  obtain ⟨U, x, rfl⟩ : ∃ (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (x : Fin n → ℂ), A = U.1 * diagonal x * (U⁻¹).1 :=
    ⟨Unitary.toUnits hA.eigenvectorUnitary, _, hA.spectral_theorem⟩
  rw [← U.mul_inv, ← Matrix.mul_one U.1, ← Matrix.add_mul, Matrix.mul_one, ← mul_one_add, det_units_conj,
    det_one_add_diagonal_pow hD]
  refine Finset.sum_congr rfl fun lam _ => congrArg _ ?_
  rw [Matrix.mul_assoc, wordMat_mul, Matrix.mul_assoc, trace_mul_comm (wordMat _ U.1), Matrix.mul_assoc,
    prAt_mul_wordMat, ← Matrix.mul_assoc, ← wordMat_mul, U.inv_mul_cancel_right]

open MvPolynomial in
/-- The identity as a sum over the partitions with at most `m` columns. -/
private theorem det_one_add_pow (hD : n ≤ D) (A : Matrix (Fin n) (Fin n) ℂ) :
    (1 + A).det ^ m = ∑ lam ∈ upTo D m, (Ndim lam m : ℂ) * (wordMat lam.len A * prAt n lam).trace := by
  have e (A : Matrix (Fin n) (Fin n) ℂ) : ev A ((1 + mvPolynomialX _ _ ℂ).det ^ m - ∑ lam ∈ upTo D m,
      (Ndim lam m : MvPolynomial _ ℂ) * (wordMat lam.len (mvPolynomialX _ _ ℂ) * (prAt n lam).map C).trace) =
      (1 + A).det ^ m - ∑ lam ∈ upTo D m, (Ndim lam m : ℂ) * (wordMat lam.len A * prAt n lam).trace := by
    conv_rhs => rw [← map_ev A]
    simp [RingHom.map_det, wordMat_map, trace, mul_apply, Matrix.map_add]
  exact sub_eq_zero.1 ((e A).symm.trans (ev_eq_zero_of_isHermitian
    (fun H hH => (e H).trans (sub_eq_zero.2 (det_one_add_pow_of_isHermitian hD hH))) A))

/-- PAPER. Fact 21.5, the dual Cauchy identity. The sum runs over the partitions with at most `D` parts, for any `D`
from the order of `A` on; `V_λ(ℂ^n)` is zero if `λ` has more than `n` parts. -/
theorem dual_cauchy (hD : n ≤ D) (A : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    (1 + A).det ^ m = ∑ᶠ lam : Shape D, (Ndim lam m : ℂ) * (Matrix.ofPairs (Vmap lam A)).trace ∧
      ∀ lam : Shape D, lam.row n ≠ 0 → VW n lam.len ℂ = ⊥ := by
  refine ⟨?_, fun lam more => ?_⟩
  · rw [det_one_add_pow hD A, finsum_eq_sum_of_support_subset (s := upTo D m) _ fun lam ne => ?_]
    · rfl
    exact mem_upTo.2 (not_lt.1 fun wide => ne (mul_eq_zero_of_left (mod_cast (Ndim_eq_zero_iff lam).2 wide) _))
  · have := isEmpty_word more
    exact Subsingleton.elim ..

/-! ## The hook-content formula (second part of Fact 21.5) -/

open Finset Nat

/-- The numbers `𝖽_ab(μ)`, `b > a`, and the hook lengths in row `a` are the numbers `1, …, μ_a + m - 1 - a`. -/
private theorem prod_row (μ : Shape m) (a : Fin m) :
    (∏ b ∈ Ioi a, (μ a - μ b + (b - a))) * ∏ c ∈ range (μ a), hook μ a c = (μ a + (m - 1 - a))! := by
  let f : Fin m ⊕ ℕ → ℕ := Sum.elim (fun b => μ a - μ b + (b - a)) (hook μ a)
  have hc (c : ℕ) (b : Fin m) : b < μ.colLen c ↔ c < μ b := by rw [lt_colLen_iff, row_coe]
  have hinj : Set.InjOn f ((Ioi a).disjSum (range (μ a))) := by
    have h₁ {b b' : Fin m} (hb : a < b) (h : b < b') : f (.inl b) < f (.inl b') := by
      have := μ.antitone h.le
      have := μ.antitone hb.le
      simp only [f, Sum.elim_inl, Fin.lt_def] at *; omega
    have h₂ {c c' : ℕ} (hc' : c' < μ a) (h : c < c') : f (.inr c') < f (.inr c) := by
      have := μ.colLen_antitone h.le
      simp only [f, Sum.elim_inr, hook, row_coe]; omega
    have h₃ {b : Fin m} {c : ℕ} (hb : a < b) (h : c < μ a) : f (.inl b) ≠ f (.inr c) := by
      have := μ.antitone hb.le
      have := hc c b
      have := (hc c a).2 h
      simp only [f, Sum.elim_inl, Sum.elim_inr, hook, row_coe, Fin.lt_def] at *; omega
    rintro (b | c) hx (b' | c') hy e <;> simp only [mem_coe, inl_mem_disjSum, inr_mem_disjSum, mem_Ioi,
      mem_range] at hx hy
    · exact congrArg _ (le_antisymm (not_lt.1 fun h => (h₁ hy h).ne' e) (not_lt.1 fun h => (h₁ hx h).ne e))
    · exact (h₃ hx hy e).elim
    · exact (h₃ hy hx e.symm).elim
    · exact congrArg _ (le_antisymm (not_lt.1 fun h => (h₂ hx h).ne e) (not_lt.1 fun h => (h₂ hy h).ne' e))
  have himg : ((Ioi a).disjSum (range (μ a))).image f = Icc 1 (μ a + (m - 1 - a)) := by
    refine eq_of_subset_of_card_le (image_subset_iff.2 ?_) (by simp [Finset.card_image_of_injOn hinj, add_comm])
    rintro (b | c) hx <;> simp only [inl_mem_disjSum, inr_mem_disjSum, mem_Ioi, mem_range, Fin.lt_def] at hx
    · simp only [f, Sum.elim_inl, mem_Icc]; omega
    · have := μ.colLen_le c
      simp only [f, Sum.elim_inr, mem_Icc, hook, row_coe]; omega
  rw [← prod_Ico_id_eq_factorial, Finset.Ico_add_one_right_eq_Icc, ← himg, prod_image hinj, prod_disjSum]
  rfl

private theorem hook_pos (μ : Shape D) (r j : ℕ) : (0 : ℚ) < hook μ r j := by unfold hook; positivity

/-- The hook-content formula for `V_μ(ℂ^m)`, from Weyl's dimension formula. -/
private theorem dimV_eq (μ : Shape m) :
    (dimV μ : ℚ) = ∏ a : Fin m, ∏ c ∈ range (μ a), ((m : ℚ) + c - a) / hook μ a c := by
  have h := congrArg (Int.cast : ℤ → ℚ) (dimV_mul_factorial μ)
  rw [← prod_range_reflect, ← Fin.prod_univ_eq_prod_range fun k => (m - 1 - k)!, ddProd] at h
  push_cast at h
  rw [← eq_div_iff (by positivity), ← prod_div_distrib] at h
  refine h.trans (prod_congr rfl fun a _ => ?_)
  have h₁ := congrArg (Nat.cast : ℕ → ℚ) (prod_row μ a)
  have h₂ := congrArg (Nat.cast : ℕ → ℚ) (factorial_mul_ascFactorial (m - 1 - a) (μ a))
  rw [ascFactorial_eq_prod_range, add_comm _ (μ a), ← h₁] at h₂
  simp only [Nat.cast_mul, Nat.cast_prod] at h₂
  rw [prod_div_distrib, div_eq_div_iff (by positivity) (prod_pos fun _ _ => hook_pos ..).ne', mul_comm _ (_ ! : ℚ)]
  convert h₂.symm using 3 with b hb c _
  · have := μ.antitone (mem_Ioi.1 hb).le
    have := Fin.le_def.1 (mem_Ioi.1 hb).le
    rw [dd]
    push_cast [*]
    ring
  · have := a.2
    rw [show m - 1 - a + 1 + c = m + c - a by omega, Nat.cast_sub (by omega), Nat.cast_add]

/-- PAPER. Fact 21.5, the hook-content formula: `dim V_λ'(ℂ^m)` is the product of the `(m + r - j) / hook(r, j)` over
the boxes `(r, j)` of `λ`. -/
theorem hook_content (lam : Shape D) (m : ℕ) :
    (Ndim lam m : ℚ) = ∏ r : Fin D, ∏ j ∈ range (lam r), ((m : ℚ) + r - j) / hook lam r j := by
  rcases lt_or_ge m lam.cols with h | h
  · have hD : 0 < D := Nat.pos_of_ne_zero fun e => by simp [cols, lam.row_of_le e.le] at h
    rw [(Ndim_eq_zero_iff lam).2 h, Nat.cast_zero, eq_comm]
    exact prod_eq_zero (mem_univ ⟨0, hD⟩) (prod_eq_zero (i := m) (mem_range.2 (lam.row_of_lt hD ▸ h)) (by simp))
  · rw [Ndim_eq_dimV h, dimV_eq]
    simp only [← row_coe, hook, colLen_conjTo h, row_conjTo h]
    rw [Fin.prod_univ_eq_prod_range fun a => ∏ c ∈ range (lam.colLen a), ((m : ℚ) + c - a) /
        (1 + (lam.colLen a - (c + 1)) + (lam.row c - (a + 1)) : ℕ),
      Fin.prod_univ_eq_prod_range fun r => ∏ j ∈ range (lam.row r), ((m : ℚ) + r - j) /
        (1 + (lam.row r - (j + 1)) + (lam.colLen j - (r + 1)) : ℕ),
      prod_comm' (t' := range D) (s' := fun r => range (lam.row r)) fun a c => ?_]
    · simp only [add_right_comm 1]
    · have := lam.lt_colLen_iff (a := c) (k := a)
      have := lam.colLen_le a
      have := lam.row_le_cols c
      simp only [mem_range]; omega

/-! ## Consequences of Weyl's dimension formula in Section 21.2 -/

open Module

variable {δ g : ℕ}

/-- The factor of Weyl's formula for the rows `a < b` of lengths `f a`, `f b`. -/
private def fac (f : ℕ → ℕ) (a b : ℕ) : ℚ := (f a - f b + b - a) / (b - a)

/-- Weyl's product for the first `n` rows. -/
private def weyl (f : ℕ → ℕ) (n : ℕ) : ℚ := ∏ b ∈ range n, ∏ a ∈ range b, fac f a b

private theorem dimV_eq_weyl (ν : Shape δ) : (dimV ν : ℚ) = weyl ν.row δ := by
  rw [dimV_eq_prod, weyl, prod_comm' (t' := univ) (s' := Iio) (by simp), ← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun b _ => prod_bij (fun a _ => a.1) (by simp) (by simp [Fin.ext_iff])
    (fun a ha => ⟨⟨a, (mem_range.1 ha).trans b.2⟩, by simpa [Fin.lt_def] using ha, rfl⟩) fun a _ => ?_
  simp [fac, dd]

private theorem finrank_eq_weyl {lam : Shape δ} {n : ℕ} (h : lam.row n = 0) :
    (finrank ℚ (VW n lam.len ℚ) : ℚ) = weyl lam.row n := by
  rw [finrank_VW_len h, dimV_eq_weyl, funext (row_resize h)]

/-- The pairs of rows within `[g]`, within its complement, and the mixed pairs. -/
private theorem weyl_add (f : ℕ → ℕ) (g l : ℕ) : weyl f (g + l) =
    weyl f g * weyl (fun a => f (g + a)) l * ∏ b ∈ range l, ∏ a ∈ range g, fac f a (g + b) := by
  have e (a b : ℕ) : fac f (g + a) (g + b) = fac (fun a => f (g + a)) a b := by
    simp only [fac, Nat.cast_add]
    congr 1 <;> ring
  simp only [weyl, prod_range_add, prod_mul_distrib, e]
  ring

private theorem weyl_congr {f f' : ℕ → ℕ} {n : ℕ} (h : ∀ a < n, f a = f' a) : weyl f n = weyl f' n :=
  prod_congr rfl fun b hb => prod_congr rfl fun a ha => by
    rw [fac, fac, h b (mem_range.1 hb), h a ((mem_range.1 ha).trans (mem_range.1 hb))]

private theorem weyl_const (c n : ℕ) : weyl (fun _ => c) n = 1 :=
  prod_eq_one fun b _ => prod_eq_one fun a ha => by
    rw [fac, sub_self, zero_add, div_self (sub_pos.2 (Nat.cast_lt.2 (mem_range.1 ha))).ne']

/-- The dual representation has the same dimension. -/
private theorem weyl_reflect {f : ℕ → ℕ} {c : ℕ} (h : ∀ a, f a ≤ c) (n : ℕ) :
    weyl (fun a => c - f (n - 1 - a)) n = weyl f n := by
  rw [weyl, weyl, prod_sigma', prod_sigma']
  refine prod_nbij' (fun p => ⟨n - 1 - p.2, n - 1 - p.1⟩) (fun p => ⟨n - 1 - p.2, n - 1 - p.1⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_sigma, mem_range, Sigma.forall, Sigma.mk.injEq, heq_eq_eq] <;> intro b a hab
  iterate 4 omega
  rw [fac, fac, Nat.cast_sub (h _), Nat.cast_sub (h _), Nat.cast_sub (m := a) (by omega),
    Nat.cast_sub (m := b) (by omega)]
  congr 1 <;> ring

/-- Proof of Lemma 21.6 (c), first part: `dim V_ν(α) ≤ 2^t dim V_α(ℂ^(δ-g)) dim V_α(ℂ^g) dim V_m`. In Weyl's
formula the pairs within `[g]` and within its complement give the two middle factors, and the factor of a mixed pair is
at most twice the factor for `V_m`. -/
theorem Alpha.dimV_nu_le {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) : dimV α.nu ≤
    2 ^ tg δ g * (finrank ℚ (VW (δ - g) α.sh.len ℚ) * finrank ℚ (VW g α.sh.len ℚ)) * dimV (m • ω δ g) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.2.le
  have h0 {k : ℕ} (hk : min g (g + l - g) ≤ k) : α.sh.row k = 0 := row_eq_zero_of_le α.row_min hk
  have hm (a : ℕ) : α.sh.row a ≤ m := (α.sh.row_le_cols a).trans α.cols_le
  have hν := row_nuOf hg.2 α.mem
  have hω (a : ℕ) : (m • ω (g + l) g).row a = if a < g then m else 0 := by simp [row_ω hg.2.le]
  have upper_pairs : weyl α.nu.row g = finrank ℚ (VW g α.sh.len ℚ) := by
    rw [finrank_eq_weyl (h0 (min_le_left ..)), ← weyl_reflect (f := α.sh.row) (c := 2 * m) fun a => by
      have := hm a; omega]
    exact weyl_congr fun a ha => (hν a).trans (ite_eq_left ha)
  have lower_pairs : weyl (fun a => α.nu.row (g + a)) l = finrank ℚ (VW (g + l - g) α.sh.len ℚ) := by
    rw [finrank_eq_weyl (h0 (min_le_right ..)), Nat.add_sub_cancel_left]
    exact weyl_congr fun a _ => (hν _).trans (by simp)
  rw [← Nat.cast_le (α := ℚ)]
  push_cast
  rw [dimV_eq_weyl, dimV_eq_weyl, weyl_add, weyl_add, upper_pairs, lower_pairs,
    weyl_congr (f' := fun _ => m) fun a ha => by simp [hω, ha],
    weyl_congr (f' := fun _ => 0) (n := l) fun a _ => by simp [hω], weyl_const, weyl_const, one_mul, one_mul,
    mul_comm (2 ^ _ : ℚ), mul_assoc (_ * _ : ℚ), mul_comm (finrank ℚ (VW g _ ℚ) : ℚ)]
  have two_pow : (2 : ℚ) ^ tg (g + l) g = ∏ b ∈ range l, ∏ a ∈ range g, 2 := by simp [tg, pow_mul]
  simp only [two_pow, ← prod_mul_distrib]
  have mixed_pair (b a : ℕ) (ha : a < g) : 0 ≤ fac α.nu.row a (g + b) ∧
      fac α.nu.row a (g + b) ≤ 2 * fac (m • ω (g + l) g).row a (g + b) := by
    have h1 : (a : ℚ) < (g + b : ℕ) := Nat.cast_lt.2 (by omega)
    have h2 : (α.nu.row (g + b) : ℚ) ≤ α.nu.row a := Nat.cast_le.2 (α.nu.row_antitone (by omega))
    have h3 : (α.nu.row a : ℚ) ≤ (2 * m : ℕ) := Nat.cast_le.2 ((hν a).trans_le (by simp [ha]))
    rw [fac, fac, hω, hω, ite_eq_left ha, ite_eq_right (by omega), ← mul_div_assoc]
    push_cast at *
    exact ⟨div_nonneg (by linarith) (by linarith), div_le_div_of_nonneg_right (by linarith) (by linarith)⟩
  gcongr _ * ?_
  exact prod_le_prod₀ (fun b _ => prod_nonneg fun a ha => (mixed_pair b a (mem_range.1 ha)).1) fun b _ =>
    prod_le_prod₀ (fun a ha => (mixed_pair b a (mem_range.1 ha)).1) fun a ha => (mixed_pair b a (mem_range.1 ha)).2

end QL.Square
