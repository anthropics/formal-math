/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Reuse.Keep
import QL.Cited.GN08.Reduce
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Data.Sizes.Rules
public import QL.Cited.GN08.Local
import QL.Algo.Lattice.Rat.Reduce
import QL.Num.Logs.Basic
public import Mathlib.Algebra.Order.Floor.Div
import QL.LinAlg.Matrix.Inverse
import QL.Comb.List.Split
public import QL.Data.Matrix.Format

/-! # Slide reduction runs in polynomial time [GN08, Theorem 2] -/

public section

namespace QL.Slide

open Matrix Poly Alg RatLat

variable {Γ : Ctx} {n m a k c e : Γ.ι → ℕ}

/-- The form of a query to the oracle. -/
theorem poly_queryForm {P} : Poly (Γ.query (fun _ => formSig) P) fun p => p.2.1.2 :=
  .sigma_snd (τ := fun _ m => Matrix (Fin m) (Fin m) ℚ) .var

section
variable {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}

private theorem block_eq {n a m : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) : block G a m =
    if h : m + a ≤ n then of fun i j => (bordered (lead G h) (k := a) (by have := i.2; omega) (i.addNat a)
      ((lead G h).col (j.addNat a))).det / (lead (lead G h) (Nat.le_add_left a m)).det else 1 := by
  unfold block
  split_ifs with h
  · ext i j
    rw [of_apply, ← sch_addNat_mul_det (posDef_lead hG h),
      mul_div_cancel_right₀ _ (posDef_lead (posDef_lead hG h) _).det_pos.ne']
  · rfl

/-- The entries of a block are quotients of minors. -/
private theorem ht_block {n : ℕ} {G : Matrix (Fin n) (Fin n) ℚ} (hG : G.PosDef) (a m : ℕ) :
    Ht (2 * leafCount G + 2 * leafCount G) (block G a m) := by
  rw [block_eq hG]
  split_ifs with h; swap
  · exact Ht.one.mono zero_le
  obtain ⟨D, pos, small, minors⟩ := HtOn.minors G
  have leading : IsMinor G (lead (lead G h) (Nat.le_add_left a m)).det :=
    ⟨_, _, _, _, _, (Fin.castLE_injective h).comp (Fin.castLE_injective _), fun _ _ => ⟨_, .inl rfl⟩, rfl⟩
  refine (HtOn.div pos small (minors _ leading)).ht fun i j => ⟨_, minors _ ?_, rfl⟩
  refine ⟨_, _, _, _, _, (Fin.castLE_injective h).comp (f := rowSel _ (i.addNat a)) fun l l' e => ?_,
    fun _ _ => ⟨_, .inl rfl⟩, congrArg Matrix.det (bordered_col ..)⟩
  simp only [rowSel, Fin.ext_iff, apply_ite Fin.val, Fin.val_castLE, Fin.val_addNat] at e ⊢
  split_ifs at e <;> omega

theorem poly_block (format : Square Γ n) (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef) (ha : Poly Γ a) (hm : PolyU Γ m)
    (fits : ∀ i, m i ≤ n i) : Poly Γ fun i => block (G i) (a i) (m i) := by
  have minors := (PBd.const 2).mul hG.leafCount
  refine Low.sized ⟨_, minors.add minors, fun i => ht_block (hp i) ..⟩ (.const 1) (format.inside fits fits) ?_
  refine Poly.congr (Poly.dite (by poly) ?_ (by poly)) fun i => (block_eq (hp i)).symm
  have offset : PolyU (Γ.sub fun i => m i + a i ≤ n i) fun p => a p.1 :=
    .of_le ha.weakenSub (format.places hG).un.weakenSub fun p => by have := p.2; omega
  have rows := PolyEnum.fin (un_succ offset)
  poly [bordered, rowSel, lead]

private theorem poly_dualForm (format : Square Γ n) (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef) (ha : Poly Γ a)
    (hk : PolyU Γ k) (fits : ∀ i, k i ≤ n i) : Poly Γ fun i => dualForm (G i) (k i) (a i) :=
  have block := poly_block format hG hp ha hk fits
  have reversed : Poly Γ fun i => dualForm (G i) (k i) (a i) := by poly
  ((Low.inv_of_poly block).sub fun _ _ _ => ⟨_, _, rfl⟩).sized (.const 1) (format.inside fits fits) reversed

derive_poly emb [shift]

private theorem poly_coeffBound {P : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} (hP : Poly Γ P) :
    Poly Γ fun i => coeffBound (P i) := by
  obtain ⟨y, hy, inverse⟩ := Low.inv_of_poly hP
  have rank := hP.enum_of_matrix.un.bd.lg
  have trace {i y} {M : Matrix (Fin (m i)) (Fin (m i)) ℚ} (h : Ht y M) : |M.trace| ≤ 2 ^ ((m i).size + y) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h.abs_le j j).trans ?_)
    rw [Finset.card_fin, nsmul_eq_mul, pow_add]
    gcongr
    exact_mod_cast (m i).lt_size_self.le
  refine Poly.resize_small (by poly [coeffBound]) (.nat_le_two_pow ((rank.add hy).add (rank.add hP.leafCount)))
    fun i => Nat.ceil_le.2 ((le_abs_self _).trans ?_)
  rw [abs_mul, Nat.cast_pow, pow_add]
  exact mul_le_mul (trace (inverse i)) (trace (.of_leafCount _)) (abs_nonneg _) (by positivity)

private theorem poly_dualMu {μ : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} (hμ : Poly Γ μ) :
    Poly Γ fun i => dualMu (μ i) := by
  have places := hμ.enum_of_matrix
  have hm := places.un
  refine .matrix_sum (.const 1) places places hm.finset_range (.matrix_pow (.const 1) ?_ ?_) <;> poly

private theorem place_injective {n m a : ℕ} (h : m + a ≤ n) :
    Function.Injective fun j : Fin m => (j.addNat a).castLE h := fun _ _ e => by simpa [Fin.ext_iff] using e

section
variable {s : ∀ i, LLL.Data (n i) ℚ} (hs : Poly Γ s) (ha : Poly Γ a) (hm : PolyU Γ m) (fits : ∀ i, m i + a i ≤ n i)
include hs ha hm fits

private theorem poly_innerMu : Poly Γ fun i => innerMu (s i) (a i) (m i) := by
  have part : Poly Γ fun i => (s i).μ.submatrix (fun j : Fin (m i) => (j.addNat (a i)).castLE (fits i))
      fun j : Fin (m i) => (j.addNat (a i)).castLE (fits i) :=
    have whole : Poly Γ fun i => (s i).μ := by poly
    .resize (by poly) (whole.leafCount.of_le fun i =>
      leafCount_submatrix_fin_le _ (place_injective (fits i)) (place_injective (fits i)))
  exact part.congr fun i => by rw [innerMu, dite_eq_left (fits i)]; rfl

private theorem poly_innerSq : Poly Γ fun i => innerSq (s i) (a i) (m i) := by
  have part : Poly Γ fun i (j : Fin (m i)) => (s i).B ((j.addNat (a i)).castLE (fits i)) :=
    have whole : Poly Γ fun i => (s i).B := by poly
    .resize (by poly) (whole.leafCount.of_le fun i => leafCount_comp_fin_le _ (place_injective (fits i)))
  exact part.congr fun i => by rw [innerSq, dite_eq_left (fits i)]

end

theorem feas_ask [pace : Pace] {P : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} (hP : Poly Γ P) (hp : ∀ i, (P i).PosDef)
    (format : Square Γ m) : Feas Γ (fun _ => Shortest) fun i => ask (S := formSig) ⟨m i, P i⟩ :=
  .ask (by poly)
    ((Small.pi (format.places hP) (.natAbs_le (poly_coeffBound hP))).mono fun i _ h => h.natAbs_le (hp i))

/-! ## The local algorithms -/

/-- For each power of two, the first place of a pair determines the second. -/
private theorem length_mergeOrder_le (k : ℕ) : (mergeOrder k).length ≤ k.size * k := by
  have level (t : ℕ) : ((List.finRange k ×ˢ List.finRange k).filter fun p =>
      2 ^ (t + 1) ∣ p.1.val ∧ p.2.val = p.1.val + 2 ^ t).length ≤ k := by
    rw [← List.length_map Prod.fst]
    refine (List.Nodup.length_le_card (.map_on (fun p hp q hq e => ?_)
      (((List.nodup_finRange k).product (List.nodup_finRange k)).filter _))).trans_eq (Fintype.card_fin k)
    simp only [List.mem_filter, decide_eq_true_eq] at hp hq
    exact Prod.ext e (Fin.ext (by rw [hp.2.2, hq.2.2, e]))
  rw [mergeOrder, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ k (List.forall_mem_map.2 fun t _ => level t)).trans ?_
  simpa using Nat.mul_le_mul_right k (Nat.clog_le_of_le_pow k.lt_size_self.le)

private theorem growth_le (k A : ℕ) : (2 * A + 2) ^ (mergeOrder k).length ≤ 2 ^ ((leafCount A + 1) * (k.size * k)) := by
  have base : 2 * A + 2 ≤ 2 ^ (leafCount A + 1) := by
    have := lt_two_pow_leafCount A
    omega
  rw [pow_mul]
  gcongr
  · exact Nat.one_le_two_pow
  · exact length_mergeOrder_le k

/-- Lines 7 to 16 of Algorithm 3, the time. The bound `A` is not computed. -/
theorem feas_merges [pace : Pace] {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {α : ∀ i, Fin (k i) → ℤ} {A : Γ.ι → ℕ} (hα : Poly Γ α) (hA : PBd Γ fun i => leafCount (A i))
    (le : ∀ i j, (α i j).natAbs ≤ A i) :
    Feas Γ ans fun i => forEach (mergeOrder (k i)) (α i, 1) merge := by
  have hE := hα.enum_of_fun
  have order : Poly Γ fun i => mergeOrder (k i) := by poly [mergeOrder]
  have coefficients : Small Γ (fun _ => ℤ) fun i z => z.natAbs ≤ A i := (Small.int_abs_le_two_pow hA).mono fun i z le =>
    Int.abs_eq_natAbs z ▸ mod_cast le.trans (lt_two_pow_leafCount _).le
  have entries := (hA.add (.const 1)).mul (hE.un.bd.lg.mul hE.un.bd)
  refine .forEach (fun i => Merged (α i) (A i)) (fun i => merged_start (le i)) (fun _ _ _ _ _ split h => h.step split)
    (((Small.pi hE coefficients).prod (Small.matrix hE hE (.int_abs_le_two_pow entries))).mono ?_)
    order (by poly) (by poly [merge])
  rintro i s ⟨u, v, split, h⟩
  refine ⟨h.coeff_le, fun j l => ?_⟩
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (h.entry_le j l).trans ((Nat.pow_le_pow_right (by omega) (by simp [split])).trans (growth_le ..))

variable {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} {C : Γ.ι → ℚ} (hG : Poly Γ G) (hp : ∀ i, (G i).PosDef)
include hG hp

omit hG hp in
private theorem leafCount_of_brief (hC : Brief Γ C) : PBd Γ fun i => leafCount (C i) :=
  have ⟨_, hm, digits⟩ := hC
  (((PBd.const 4).mul hm).add (.const 8)).of_le fun i => (digits i).leafCount_le

theorem small_tame (format : Square Γ n) (hC : Brief Γ C) : Small Γ _ fun i B => Tame (G i) B (C i) :=
  have ⟨_, hm, le⟩ := (Low.inv_of_poly hG).exists_abs_int_le hp (r := fun i => (n i + 1) * C i) (by poly)
  (format.small (.int_abs_le_two_pow hm)).mono fun i _ h j => le i _ (List.forall_mem_ofFn_iff.1 h.short j)

private theorem poly_gram (format : Square Γ n) (hC : Brief Γ C) (hB : Poly Γ B)
    (tame : ∀ i, Tame (G i) (B i) (C i)) : Poly Γ fun i => rowsGram (G i) (B i) :=
  have hE := format.places hG
  have rows : Low Γ B :=
    (Low.inv_of_poly hG).of_short_int hp (by poly) fun i => List.forall_mem_ofFn_iff.1 (tame i).short
  ((Low.of_poly hG).gramQ rows.intCast hE.card_bd).sized (.const 1) format (hG.rowsGram hB hE hE)

/-- The GSO is updated. -/
private theorem poly_gso (format : Square Γ n) (hC : Brief Γ C) (hB : Poly Γ B) (tame : ∀ i, Tame (G i) (B i) (C i)) :
    Poly Γ fun i => gso (G i) (B i) :=
  have ne i := gsSq_ne_zero (posDef_rowsGram (hp i) (tame i).unit.ne_zero)
  have hn := format.places hG
  have gram := poly_gram hG hp format hC hB tame
  LLL.Data.poly_of hB (.matrix_add (.matrix_one (.const 1) hn) (gram.gsMu_fun ne hn format.cells))
    (gram.gsSq_fun ne hn format.cells)

theorem small_keeps (format : Square Γ n) (hC : Brief Γ C) : Small Γ _ fun i => Keeps (G i) (Tame (G i) · (C i)) :=
  ((small_tame hG hp format hC).image (poly_gso hG.weaken (fun _ => hp _) format.weaken hC.weaken var (·.2.2))).mono
    fun _ _ ⟨B, e, tame⟩ => ⟨B, tame, e⟩

variable {s : ∀ i, LLL.Data (n i) ℚ} (int : ∀ i (N : Submodule ℤ (Fin (n i) → ℤ)), 1 ≤ detSq (G i) N)
  (one : ∀ i, 1 ≤ C i) (hC : Brief Γ C) (hs : Poly Γ s) (kept : ∀ i, Keeps (G i) (Tame (G i) · (C i)) (s i))
include hs

omit hG hp in
/-- Line 2 of Algorithm 2: the form that the inner matrices define is the Gram matrix of the block. -/
private theorem poly_form (ha : Poly Γ a) (hm : PolyU Γ m) (fits : ∀ i, m i + a i ≤ n i) : Poly Γ fun i =>
    innerMu (s i) (a i) (m i) * diagonal (innerSq (s i) (a i) (m i)) * (innerMu (s i) (a i) (m i))ᵀ := by
  have coefficients := poly_innerMu hs ha hm fits
  have lengths := poly_innerSq hs ha hm fits
  poly

include hC kept

variable [pace : Pace] (format : Square Γ n)
include int one format

private theorem feas_svpReduce (ha : Poly Γ a) (he : Poly Γ e) (lt : ∀ i, a i < e i)
    (le : ∀ i, e i ≤ n i) : Feas Γ (fun _ => Shortest) fun i => svpReduce (G i) (e i) (a i) (s i) := by
  have hE := format.places hG
  have tame (i) := (kept i).holds
  have pos (i) := posDef_rowsGram (hp i) (tame i).unit.ne_zero
  have hB := (LLL.Data.poly_b hs).resize_small (small_tame hG hp format hC) tame
  have ⟨_, length, digits⟩ := id hC
  have inside (i) : e i - a i ≤ n i := (Nat.sub_le ..).trans (le i)
  have size : PolyU Γ fun i => e i - a i := .of_le (by poly) hE.un inside
  have input i α (ne : α ≠ 0) (test : decide (_ < _) = true) := (tame i).insertable (hp i) (lt i) (le i) ne
    ((kept i).form (pos i) ▸ (kept i).getD ▸ of_decide_eq_true test)
  refine .step_bind hs ?_
  have minors := (PBd.const 2).mul (poly_gram hG hp format hC hB tame).leafCount
  have square := format.inside inside inside
  keep form := Low.sized
    ⟨_, minors.add minors, fun i => by simpa only [(kept i).form (pos i)] using ht_block (pos i) ..⟩
    (.const 1) square (poly_form hs ha size fun i => (Nat.sub_add_cancel (lt i).le).trans_le (le i))
  refine .bind (feas_ask form (fun i => (kept i).form (pos i) ▸ posDef_block (pos i) ..) square)
    (.step_share (by poly) fun shorter => .ite shorter.eq_true (.bind ?_ (.step _ ?_)) (by poly))
  · exact feas_projectedLLL (by poly) (by poly) (fun _ => hp _) (fun _ => int _) (fun _ => one _)
      (fun _ => le_add_of_nonneg_right (Matrix.PosSemidef.quad_nonneg (hp _).posSemidef _))
      (fun _ _ _ => (tame _).mem_take (hp _) ((lt _).le.trans (le _)))
      (fun p => let answer := p.1.1.2; input _ answer.1 answer.2.1 p.2) (by poly [shift]) (by poly [shift])
      (leafCount_of_brief hC).weaken⁺
      (leafCount_of_brief (.add (.mul (by poly) ⟨_, length.weaken⁺, fun _ => digits _⟩) (by poly [shift])))
      ((hE.un.bd.add (.const 1)).weaken.weaken.weakenSub.of_le fun _ => by simp)
  · refine poly_gso (by poly) (fun _ => hp _) (format.le Ctx.Le.refl.ext⁺) ⟨_, length.weaken⁺, fun _ => digits _⟩
      (.resize_small (by poly) (small_tame hG hp format hC).weaken⁺ ?_) ?_ <;>
      rintro ⟨⟨⟨⟨i, α, short⟩, -⟩, test⟩, front, out⟩ <;>
      exact ((tame i).stored (hp i) (int i) (lt i) (le i) (input i α short.1 test) front out _ rfl).1

/-- [GN08, Theorem 4], the time. -/
theorem feas_hkzReduce (hc : Poly Γ c) (he : Poly Γ e) (le : ∀ i, e i ≤ n i) :
    Feas Γ (fun _ => Shortest) fun i => hkzReduce (G i) (c i) (e i) (s i) := by
  have size : PolyU Γ fun i => e i - 1 - c i := .of_le (by poly) (format.places hG).un fun i => by have := le i; omega
  have tame {i j s'} (h : Keeps (G i) (Hkz (c i) (e i) (G i) (s i).b (C i) j) s') := h.imp fun _ => Hkz.tame
  refine .forEach (fun i u => Keeps (G i) (Hkz (c i) (e i) (G i) (s i).b (C i) (c i + u.length)))
    (fun i => ⟨_, (kept i).eq, (kept i).holds.hkz⟩) (fun i u a v _ split h => ?_)
    ((small_keeps hG hp format hC).mono fun _ _ ⟨_, _, _, h⟩ => tame h) (by poly) hs ?_
  · obtain ⟨rfl, lt⟩ := List.range'_eq_append_cons split
    simpa [add_assoc] using (h.next (hp i) (int i) (by omega) (by omega) (le i) le_add_self).sure
  · refine feas_svpReduce hG.weaken (fun _ => hp _) (fun _ => int _) (fun _ => one _) hC.weaken var.snd
      (fun p => have ⟨_, _, _, h⟩ := p.2.2; tame h) format.weaken var.fst he.weaken (fun p => ?_) fun _ => le _
    obtain ⟨_, _, split, _⟩ := p.2.2
    have := List.range'_eq_append_cons split
    omega

omit int one in
/-- [GN08, Theorem 5], the time. -/
theorem feas_dsvpReduce (hB : Poly Γ B) (hk : PolyU Γ k) (ha : Poly Γ a)
    (fits : ∀ i, k i + a i ≤ n i) : Feas Γ (fun _ => Shortest) fun i => dsvpReduce (s i) (k i) (a i) (B i) := by
  have inside (i) : k i ≤ n i := (Nat.le_add_right ..).trans (fits i)
  have square := format.inside inside inside
  have places := PolyEnum.fin hk
  have pos (i) := posDef_rowsGram (hp i) (kept i).holds.unit.ne_zero
  have form_eq (i) := (kept i).dual_form (a := a i) (k := k i) (pos i)
  have dual (i) := form_eq i ▸ posDef_dualForm (k := k i) (a := a i) (pos i)
  refine .step_bind hB ?_
  keep coefficients : Poly Γ fun i => dualMu (innerMu (s i) (a i) (k i)) :=
    poly_dualMu (poly_innerMu hs ha hk fits)
  keep lengths : Poly Γ fun i => dualSq (innerSq (s i) (a i) (k i)) :=
    (poly_innerSq hs ha hk fits).share fun primal => .lam places.weaken (primal.weaken.app (by poly)).rat_inv
  have gram := poly_gram hG hp format hC (LLL.Data.poly_b hs) fun i => (kept i).holds
  have low : Low Γ fun i => dualForm (rowsGram (G i) (s i).b) (k i) (a i) :=
    (Low.inv_of_poly (poly_block format gram pos ha hk inside)).sub fun _ _ _ => ⟨_, _, rfl⟩
  simp only [← form_eq] at low
  keep form := low.sized (.const 1) square (.mul_transpose₂ (.const 1)
    (.matrix_mul (.const 1) places coefficients (lengths.diagonal (.const 0))) coefficients)
  refine .bind (feas_ask form dual square) (.step_share (by poly) fun minimum => .step_share (by poly) fun sharp => ?_)
  exact .ite sharp.eq_true (by poly) (.bind (feas_merges (by poly) (poly_coeffBound form).leafCount.weaken⁺
    fun ⟨⟨⟨⟨_, _, short⟩, _⟩, _⟩, _⟩ => Shortest.natAbs_le short (dual _)) (by poly))

end

/-! ## Algorithm 1 -/

private theorem passes_le {n k A u b : ℕ} (few : u ≤ n) : (n * (2 * A + 2) ^ (mergeOrder k).length + 1) ^ u * 2 ^ b ≤
    2 ^ ((n.size + (leafCount A + 1) * (k.size * k) + 1) * n + b) := by
  have factor : n * (2 * A + 2) ^ (mergeOrder k).length + 1 ≤ 2 ^ (n.size + (leafCount A + 1) * (k.size * k) + 1) := by
    have := Nat.mul_le_mul n.lt_size_self.le (growth_le k A)
    have := Nat.two_pow_pos (n.size + (leafCount A + 1) * (k.size * k))
    rw [pow_succ, pow_add] at *
    omega
  rw [pow_add, pow_mul]
  gcongr
  exact Nat.one_le_two_pow

section
variable {G B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hG : Poly Γ G)
  (hp : ∀ i, (ratM (G i)).PosDef) (hk : PolyU Γ k) (pos : ∀ i, 0 < k i) (hB : Poly Γ B)
  (unit : ∀ i, IsUnit (B i).det)
include hp

private theorem one_le_gsBound (i) : 1 ≤ gsBound (G i) := by
  have det : (0 : ℚ) < (G i).det := (hp i).det_pos.trans_eq (det_map_ringHom ..)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (mod_cast det)

include hB unit hG

/-- The potential of a basis is at most exponential in its length. -/
private theorem bd_roundsLeft : PBd Γ fun i => roundsLeft (k i) (G i) (B i) := by
  have gram : Poly Γ fun i => rowsGram (ratM (G i)) (B i) := by poly
  have rank := hG.enum_of_matrix.un.bd
  have bound :
      PBd Γ fun i => 3 * (3 * (leafCount (rowsGram (ratM (G i)) (B i)) * n i * n i)) + 2 := by
    poly
  refine bound.of_le fun i => Nat.add_le_add (Nat.mul_le_mul_left 3 ?_) (by split_ifs <;> omega)
  have pos := posDef_rowsGram (hp i) (unit i).ne_zero
  generalize rowsGram (ratM (G i)) (B i) = P at pos
  have volume (j) (hj : j < n i) : vol P j ≤ 2 ^ (leafCount P * n i) :=
    calc vol P j ≤ ∏ _l ∈ Finset.range j, (2 : ℚ) ^ leafCount P := Finset.prod_le_prod₀ (fun l _ => (gs_pos pos l).le)
          fun l hl => gs_le_of_diag_le pos (diag_le_two_pow P) ((Finset.mem_range.1 hl).trans hj)
      _ = 2 ^ (leafCount P * j) := by simp [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hj.le)
  refine falls_le (potential_pos pos) ((Finset.prod_le_prod₀ (fun j _ => (vol_pos pos j).le)
    fun j hj => volume j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)).trans ?_)
  rw [Finset.prod_const, ← pow_mul]
  exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ ((Finset.card_filter_le ..).trans_eq (Finset.card_range _)))

variable [Pace] (format : Square Γ n)
include hk pos format

omit hB unit in
private theorem feas_primalPass (bound : Brief Γ fun i => gsBound (G i)) {s : ∀ i, LLL.Data (n i) ℚ} (hs : Poly Γ s)
    (kept : ∀ i, Keeps (ratM (G i)) (Tame (ratM (G i)) · (gsBound (G i))) (s i)) :
    Feas Γ (fun _ => Shortest) fun i =>
      forEach (starts (k i) (n i)) (s i) fun c => hkzReduce (ratM (G i)) c (min (c + k i) (n i)) := by
  have hE := format.places hG
  have form : Poly Γ fun i => (ratM (G i)) := by poly
  have tame {i u s'} (h : Keeps (ratM (G i)) (Primed (k i) (G i) (s i).b u) s') := h.imp fun _ => Primed.tame
  exact .forEach (fun i u => Keeps (ratM (G i)) (Primed (k i) (G i) (s i).b u))
    (fun i => ⟨_, (kept i).eq, (kept i).holds.primed⟩)
    (fun i _ _ _ _ split h => (h.primed (hp i) (pos i) (by simp [split])).sure)
    ((small_keeps form hp format bound).mono fun _ _ ⟨_, _, _, h⟩ => tame h) (by poly [starts]) hs
    (feas_hkzReduce form.weaken (fun _ => hp _) (fun _ => one_le_detSq (hp _)) (fun _ => one_le_gsBound hp _)
      bound.weaken var.snd (fun p => have ⟨_, _, _, h⟩ := p.2.2; tame h) format.weaken var.fst (by poly)
      fun _ => min_le_right ..)

private theorem feas_primalRound (bound : Brief Γ fun i => gsBound (G i)) :
    Feas Γ (fun _ => Shortest) fun i => primalRound (k i) (G i) (B i) := by
  have hE := format.places hG
  have cells := format.cells
  have gram (i) : (ratM (B i * G i * (B i)ᵀ)).PosDef :=
    (rowsGram_intCast (G i) (B i)).subst (posDef_rowsGram (hp i) (unit i).ne_zero)
  have kept i (r : LLL.Data (n i) ℚ) o :
      Keeps (ratM (G i)) (Tame (ratM (G i)) · (gsBound (G i))) { r with b := r.b * B i } :=
    have ⟨unit', lll, _⟩ := lll_line (hp i) (pos i) (unit i) rfl
    ⟨_, sure_lll_line (ans := Shortest) (hp i) (unit i) r o, tame_of_isLLL (hp i) unit' lll⟩
  have states := small_keeps (by poly) hp format bound
  refine .step_bind hB ?_
  keep form : Poly Γ fun i => B i * G i * (B i)ᵀ := by poly
  refine .bind (LLL.feas_run form gram)
    (.step_let (.resize_small (by poly) states.weaken fun p => kept _ _ p.2.2)
      (.bind (feas_primalPass (by poly) (fun _ => hp _) (by poly) (fun _ => pos _) (format.le Ctx.Le.refl.ext⁺)
        (by poly) var fun p => p.2.2 ▸ kept _ _ p.1.2.2) (by poly)))

private theorem feas_primalLoop (bound : Brief Γ fun i => gsBound (G i)) :
    Feas Γ (fun _ => Shortest) fun i => .loop (primalRound (k i) (G i)) (B i) := by
  let I i B' := IsUnit B'.det ∧ (B' = B i ∨ Tame (ratM (G i)) B' (gsBound (G i)))
  refine .loop_measure I (fun i => roundsLeft (k i) (G i)) hB (by poly [feas_primalRound])
    ((hB.small.or (small_tame (by poly) hp format bound)).mono fun _ _ h => h.2) (bd_roundsLeft hG hp hB unit)
    (fun i => ⟨unit i, .inl rfl⟩) fun i _ _ h o => ?_
  obtain ⟨tame, later, ne⟩ := (abides_primalRound (hp i) (pos i) h.1).sure _ o
  exact ⟨⟨tame.unit, .inr tame⟩, later.progress.resolve_left ne⟩

omit hB unit in
private theorem feas_dualPass (bound : Brief Γ fun i => gsBound (G i)) {s : ∀ i, LLL.Data (n i) ℚ} (hs : Poly Γ s)
    (kept : ∀ i, Keeps (ratM (G i)) (Tame (ratM (G i)) · (gsBound (G i))) (s i)) :
    Feas Γ (fun _ => Shortest) fun i => forEach (starts (k i) (n i)).tail (s i).b fun c =>
      dsvpReduce (s i) (k i) (c + 1 - k i) := by
  have hE := format.places hG
  have form : Poly Γ fun i => (ratM (G i)) := by poly
  have unit (i) := (kept i).holds.unit
  have hB := (LLL.Data.poly_b hs).resize_small (small_tame form hp format bound) fun i => (kept i).holds
  have gram := poly_gram form hp format bound hB fun i => (kept i).holds
  have places : Poly Γ fun i => (starts (k i) (n i)).tail := by poly [starts]
  have fits {i c} (hc : c ∈ (starts (k i) (n i)).tail) : k i + (c + 1 - k i) ≤ n i := by
    obtain ⟨lt, dvd, pos⟩ := mem_starts_tail.1 hc
    have := Nat.le_of_dvd pos dvd
    omega
  have forms := poly_dualForm (Γ := Γ.ext _ fun i c => c ∈ (starts (k i) (n i)).tail) format.weaken
    gram.weaken (fun _ => posDef_rowsGram (hp _) (unit _).ne_zero) (a := fun p => p.2.1 + 1 - k p.1) (by poly) hk.weaken
    fun p => (Nat.le_add_right ..).trans (fits p.2.2)
  have answers : Poly Γ fun i => dualBound (k i) (G i) (s i).b :=
    (places.list_map (poly_coeffBound forms)).nat_list_sum
  have rank := hE.un.bd
  have factor := (rank.lg.add ((answers.leafCount.add (.const 1)).mul (hk.bd.lg.mul hk.bd))).add (.const 1)
  refine .forEach (fun i => Dualized (k i) (G i) (s i).b) (fun i => dualized_start (unit i))
    (fun i _ _ _ _ split h => (kept i).eq ▸ (h.next (hp i) (pos i) (unit i) split).sure)
    ((format.small (.int_abs_le_two_pow ((factor.mul rank).add hB.leafCount))).mono
      fun i B' ⟨u, v, split, h⟩ j l => ?_) places hB
    (feas_dsvpReduce form.weaken (fun _ => hp _) bound.weaken hs.weaken (fun _ => kept _) format.weaken
      var.snd hk.weaken (by poly)
      fun p => have ⟨_, _, split, _⟩ := p.2.2; fits (by simp [split]))
  have few : u.length ≤ n i := calc
    u.length ≤ (starts (k i) (n i)).tail.length := by simp [split]
    _ ≤ n i := by simpa [starts] using le_add_right ((List.length_filter_le ..).trans_eq List.length_range)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (h.entry_le _ (fun j l => natAbs_le_of_leafCount (leafCount_entry_le (s i).b j l)) j l).trans
    (passes_le few)

omit hG hk hB [Pace] format in
private theorem sure_primalKept (i) : Sure Shortest (.loop (primalRound (k i) (G i)) (B i))
    (Keeps (ratM (G i)) (Tame (ratM (G i)) · (gsBound (G i)))) :=
  (abides_primalLoop (hp i) (pos i) (unit i)).sure.mono fun _ kept => kept.imp fun _ h =>
    tame_of_isLLL (hp i) h.1.unit h.1.lll

private theorem feas_slideRound (bound : Brief Γ fun i => gsBound (G i)) :
    Feas Γ (fun _ => Shortest) fun i => slideRound (k i) (G i) (B i) :=
  have kept i := sure_primalKept hp pos unit i
  have primal := (feas_primalLoop hG hp hk pos hB unit format bound).resize_sure
    (small_keeps (by poly) hp format bound) kept
  .step_bind hB (.bind primal (.bind (feas_dualPass hG.weaken (fun _ => hp _) hk.weaken (fun _ => pos _)
    format.weaken bound.weaken var fun p => kept _ _ p.2.2) (by poly)))

omit hB unit in
/-- [GN08, Theorem 2], the time; for the ranks of the queries see `abides_slideReduce`. -/
theorem feas_slideReduce : Feas Γ (fun _ => Shortest) fun i => slideReduce (k i) (G i) := by
  have bound : Brief Γ fun i => gsBound (G i) := .of_poly (by poly [gsBound])
  refine .resize_sure ?_ (small_tame (by poly) hp format (C := fun i => gsBound (G i)) bound) fun i =>
    (abides_slideReduce (hp i) (pos i)).sure.mono fun _ h => tame_of_isLLL (hp i) h.1 h.2.1
  unfold slideReduce
  keep hG
  have hE := format.places hG
  have one : Poly Γ fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ) := by poly
  let Δ := Γ.ext _ fun i => Keeps (ratM (G i)) (Tame (ratM (G i)) · (gsBound (G i)))
  obtain ⟨_, after, le⟩ := (feas_dualPass (Γ := Δ) hG.weaken (fun _ => hp _) hk.weaken (fun _ => pos _)
    format.weaken bound.weaken var fun p => p.2.2).small
  obtain ⟨size, hsize, le'⟩ := after.of_ext (small_keeps (by poly) hp format bound)
  refine .loop_measure (fun i B => IsUnit B.det ∧ (B = 1 ∨ leafCount B ≤ size i)) (fun i => roundsLeft (k i) (G i)) one
    (by poly [feas_slideRound])
    ((one.small.or (.of_le hsize fun _ _ => id)).mono fun _ _ h => h.2) (bd_roundsLeft hG hp one fun _ => by simp)
    (fun i => ⟨by simp, .inl rfl⟩) fun i B B' h o => ?_
  obtain ⟨unit, lt⟩ := (abides_slideRound (hp i) (pos i) h.1).sure _ o
  refine ⟨⟨unit, .inr ?_⟩, lt⟩
  obtain ⟨_, -, s, inner, B₂, dual, e⟩ := o
  have kept := ((abides_primalLoop (hp i) (pos i) h.1).sure _ inner).imp fun _ h =>
    tame_of_isLLL (hp i) h.1.unit h.1.lll
  obtain rfl : B' = B₂ := by
    by_cases same : B₂ = B <;> simp_all
  exact (le ⟨i, s, kept⟩ _ dual).trans (le' ..)

end

end QL.Slide
