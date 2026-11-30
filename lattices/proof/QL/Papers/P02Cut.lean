/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Letters.Clerk.Returns
public import QL.P02.Cut.Poly
public import QLStatement.P02.Lemmas.Cut
import QL.Algo.Lattice.Basis.ListsPoly
import QL.P02.Inner.Trials
import QL.Lattice.Smoothing.Bounds
import QL.LinAlg.Saturated.Image

/-! # Paper 2, Theorem 4.5: the runs of Algorithm 4.4 for every reduced basis and every rounding

The proof is that of `QL/P02/Cut/Proof`, by induction on the operations of a run. -/

public section

namespace QL.P02.DilateReduce

open InnerProductSpace (gramSchmidt)
open Common Euclid Matrix Real Alg

variable {n : ℕ} {B₀ M : List (QVec n)} {d t : ℚ} {A : QMat n} {calls : List (Call n)} {r : Bool} {ε : ℝ}

/-- A rounded vector is the rounded vector for some rule for ties. -/
private theorem exists_ties {a a' : QVec n} (h : IsRounded (toSpace a) a') : ∃ _ : Ties, a' = rounded a := by
  choose z entry nearest using h
  let x (k : ℕ) : ℚ := if h : k < n then a ⟨k, h⟩ / supNorm a * 2 ^ roundBits n else 0
  let w (k : ℕ) : ℤ := if h : k < n then z ⟨k, h⟩ else 0
  refine ⟨⟨fun _ i y => if y = x i then w i else round y, fun _ i y z' => ?_⟩, funext fun i => ?_⟩
  · split_ifs with e
    swap
    · exact round_le y z'
    by_cases lt : i.1 < n
    · have le := nearest ⟨i, lt⟩ z'
      rw [show supNorm (toSpace a).ofLp = _ from supNorm_cast a] at le
      simp only [e, x, w, lt, dite_true]
      rw [← Rat.cast_le (K := ℝ)]
      push_cast
      exact le
    · simp [e, x, w, lt]
  · simp [rounded, entry, x, w]

private theorem exists_long (long : ¬LastNormAtMost M t) :
    ∃ i : Fin M.length, i + 1 = M.length ∧ t < ‖gramSchmidt ℝ (fam M) i‖ := by
  simp only [LastNormAtMost, not_forall, not_le, exists_prop] at long
  exact long

/-- The removal of `b_r` keeps the term of the smoothing filtration, by Proposition 3.3 (c). -/
private theorem smoothTerm_le_dropLast (hε : 0 < ε) (hε' : ε < 1) (ht : 0 < t) (h : Indep M)
    (long : ¬LastNormAtMost M t) :
    smoothTerm ε (latL M) (integerSmoothing ε * t) ≤ latL M.dropLast := by
  obtain ⟨j, last, long⟩ := exists_long long
  have η : 0 < integerSmoothing ε := etaZ_pos hε
  rw [List.dropLast_eq_take, show latL (M.take _) = _ from congrArg spannedLattice (fam_take M _)]
  refine smoothTerm_le_take hε hε' (by positivity) h.isBasis _ fun i hi => mul_lt_mul_of_pos_left ?_ η
  obtain rfl : i = j := Fin.ext (by simp at hi; omega)
  exact long

/-- What holds at every point of a run, whatever the answers are. -/
structure Inv (B₀ : List (QVec n)) (d : ℚ) (calls : List (Call n)) (r : Bool) (A : QMat n) (M : List (QVec n)) : Prop
    extends CutInv B₀ A M where
  count : calls.length ≤ 3 * n ^ 2
  red : r → IsSiegelReduced (fam M)
  first : calls = [] → A = 1 ∧ maxGramSchmidtNorm (fam M) ≤ maxGramSchmidtNorm (fam B₀)
  later : calls ≠ [] → maxGramSchmidtNorm (fam M) ≤ 2 * stepBd n d

theorem Inv.admissible (h : Inv B₀ d calls true A M) (ne : M ≠ []) (last : LastNormAtMost M (2 * d)) :
    Admissible M (2 * d) :=
  ⟨ne, h.indep, h.red rfl, last _ (Nat.sub_add_cancel (List.length_pos_iff.2 ne))⟩

/-- `‖B̃‖ ≤ h d` at a call. -/
private theorem Inv.short (h : Inv B₀ d calls true A M) (ne : M ≠ []) (last : LastNormAtMost M (2 * d)) :
    maxGramSchmidtNorm (fam M) ≤ stepBd n d :=
  (h.admissible ne last).bounded.le.trans_eq (by push_cast; rfl)

variable (hn : 2 ≤ n) (h₀ : Indep B₀) (hd : 0 < d)
include hn h₀ hd

/-- Theorem 4.5 (a), apart from sizes. -/
theorem Reaches.inv (p : Reaches B₀ d calls r A M) : Inv B₀ d calls r A M := by
  induction p with
  | start =>
    refine ⟨⟨h₀, fun y => by simp, ?_⟩, Nat.zero_le _, nofun,
      fun _ => ⟨rfl, le_rfl⟩, (absurd rfl ·)⟩
    rw [img_act_one]
    exact ⟨le_rfl, fun _ h _ => h⟩
  | reduce _ reduced h =>
    obtain ⟨⟨indep, same⟩, red, le⟩ := reduced
    exact ⟨⟨indep, h.le, (show latL _ = latL _ from same) ▸ h.sat⟩, h.count, fun _ => red,
      fun e => (h.first e).imp_right le.trans, fun ne => le.trans (h.later ne)⟩
  | remove _ _ h =>
    obtain ⟨indep, sat, le, red⟩ := h.indep.prefix (List.dropLast_prefix _)
    exact ⟨⟨indep, h.le, sat.trans h.sat⟩, h.count, fun _ => red (h.red rfl),
      fun e => (h.first e).imp_right le.trans, fun ne => le.trans (h.later ne)⟩
  | @dilate _ _ _ a _ _ ne last ha lt near h =>
    obtain ⟨_, rfl⟩ := exists_ties near
    have norm := (steps_dil hn).norm _ (rounded_ne_zero ha)
    obtain ⟨indep, image⟩ := (steps_dil hn).map_dil h.indep ha
    refine ⟨⟨indep, fun y => ?_, ?_⟩, lt, nofun, nofun, fun _ => maxGramSchmidtNorm_le (by positivity) fun j => ?_⟩
    · rw [matR, Matrix.map_mul, lin_mul]
      exact (h.le y).trans (norm _).1
    · rw [image, img_act_mul]
      exact h.sat.linearImage (injective_of_le fun y => (norm y).1)
    · rw [fam_map_mulVec, gramSchmidtVector_comp_cast]
      grw [norm_gramSchmidtVector_map_le fun y _ => (norm y).2, norm_gramSchmidtVector_le_maxGramSchmidtNorm,
        h.short ne last]

section
variable (hε : 0 < ε) (hε' : ε < 1)
include hε hε'

/-- The claim of the induction for part (b). -/
private theorem Reaches.kept (p : Reaches B₀ d calls r A M) (right : ∀ c ∈ calls, ∃ γ, correctAns ε γ c.1 c.2) :
    linearImage (lin (matR A)) (keptTerm ε B₀ d) ≤ latL M ∧
      ∀ y ∈ linearSpan (keptTerm ε B₀ d), ‖lin (matR A) y‖ ^ 2 ≤ (1 + 0.07 / n ^ 2) ^ calls.length * ‖y‖ ^ 2 := by
  induction p with
  | start => exact ⟨by rw [img_act_one]; exact smoothTerm_le .., fun y _ => by simp⟩
  | reduce _ reduced ih => exact (ih right).imp_left (·.trans reduced.1.spannedLattice_eq.ge)
  | remove p long ih =>
    have h := p.inv hn h₀ hd
    obtain ⟨kept, squares⟩ := ih right
    have norm y hy := norm_le_of_sq hn h.count (norm_nonneg _) (squares y hy)
    exact ⟨(Steps.img_le_smoothTerm hd h₀ hε norm h.le kept).trans
      (smoothTerm_le_dropLast hε hε' (by positivity) h.indep long), squares⟩
  | @dilate calls _ _ a _ p _ _ ha _ near ih =>
    have h := p.inv hn h₀ hd
    obtain ⟨⟨_, -, mem, orth⟩, earlier⟩ := List.forall_mem_cons.1 right
    obtain ⟨kept, squares⟩ := ih earlier
    have norm y hy := norm_le_of_sq hn h.count (norm_nonneg _) (squares y hy)
    obtain ⟨-, grow⟩ := dil_rounded hn (vecR_ne_zero ha) near h.indep.isLat (sp_latL _ ▸ mem) orth
    refine ⟨?_, fun y hy => ?_⟩
    · rw [latL_map, img_act_mul]
      exact Submodule.map_mono kept
    · rw [matR, Matrix.map_mul, lin_mul, List.length_cons, pow_succ' _ calls.length, mul_assoc]
      refine (grow _ (Submodule.span_mono (Steps.img_le_smoothTerm hd h₀ hε norm h.le kept)
        ((linearSpan_linearImage ..).ge ⟨y, hy, rfl⟩))).trans ?_
      gcongr
      exact squares y hy

/-- Theorem 4.5 (b). -/
theorem Reaches.keep (p : Reaches B₀ d calls r A M) (right : ∀ c ∈ calls, ∃ γ, correctAns ε γ c.1 c.2) :
    linearImage (lin (matR A)) (keptTerm ε B₀ d) ≤ latL M ∧
      ∀ y ∈ linearSpan (keptTerm ε B₀ d), ‖lin (matR A) y‖ ≤ 1.2 * ‖y‖ :=
  (p.kept hn h₀ hd hε hε' right).imp_right fun squares y hy =>
    norm_le_of_sq hn (p.inv hn h₀ hd).count (norm_nonneg _) (squares y hy)

/-- (4.1) with (ii) and (iii); `n₁` is the rank at the first call. -/
private theorem Reaches.count (p : Reaches B₀ d calls r A M) (right : ∀ c ∈ calls, ∃ γ, correctAns ε γ c.1 c.2) :
    ∃ n₁ ≤ n, M.length ≤ n₁ ∧
      1.98 ^ calls.length * (covolume (keptTerm ε B₀ d) * (d / √n) ^ (n₁ - latticeRank (keptTerm ε B₀ d))) ≤
        covolume (latL M) * (2 * stepBd n d) ^ (n₁ - M.length) := by
  have before {r A M} (p : Reaches B₀ d [] r A M) : ∃ n₁ ≤ n, M.length ≤ n₁ ∧
      1.98 ^ 0 * (covolume (keptTerm ε B₀ d) * (d / √n) ^ (n₁ - latticeRank (keptTerm ε B₀ d))) ≤
        covolume (latL M) * (2 * stepBd n d) ^ (n₁ - M.length) := by
    have h := p.inv hn h₀ hd
    obtain ⟨kept, -⟩ := p.keep hn h₀ hd hε hε' nofun
    have le := h.sat.le
    rw [(h.first rfl).1, img_act_one] at kept le
    exact ⟨_, h.indep.length_le, le_rfl, by simpa using le_covol_of_kept hε hε' h₀ hd h.indep le kept⟩
  induction p with
  | start => exact before .start
  | reduce p reduced ih =>
    have same : latL _ = latL _ := reduced.1.spannedLattice_eq
    rw [← Indep.rk_latL reduced.1.indep, same, (p.inv hn h₀ hd).indep.rk_latL]
    exact ih right
  | @remove calls _ M p long ih =>
    obtain rfl | ne := eq_or_ne calls []
    · exact before (p.remove long)
    have h := p.inv hn h₀ hd
    obtain ⟨n₁, dim, len, count⟩ := ih right
    obtain ⟨j, last, -⟩ := exists_long long
    obtain ⟨indep, sat, -⟩ := h.indep.prefix (List.dropLast_prefix M)
    obtain ⟨passage, -⟩ := h.indep.isBasis.quotient sat
    rw [h.indep.rk_latL, indep.rk_latL] at passage
    have covol_pos := indep.isLat.covol_pos
    have shorter : M.dropLast.length ≤ M.length := by simp
    refine ⟨n₁, dim, shorter.trans len, ?_⟩
    grw [count, sat.covol_eq_mul h.indep.isLat, passage, h.later ne, mul_assoc, ← pow_add]
    congr! 2
    omega
  | @dilate calls _ _ a _ p _ _ ha _ near ih =>
    have h := p.inv hn h₀ hd
    obtain ⟨⟨_, -, mem, orth⟩, earlier⟩ := List.forall_mem_cons.1 right
    obtain ⟨n₁, dim, len, count⟩ := ih earlier
    obtain ⟨dilation, -⟩ := dil_rounded hn (vecR_ne_zero ha) near h.indep.isLat (sp_latL _ ▸ mem) orth
    refine ⟨n₁, dim, by simpa using len, ?_⟩
    grw [List.length_cons, pow_succ', mul_assoc, count, ← mul_assoc, dilation, latL_map, List.length_map]

/-- Theorem 4.5 (c). -/
theorem Returns.good {o γ} (ends : Returns B₀ d calls o) (right : ∀ c ∈ calls, correctAns ε γ c.1 c.2) :
    ∃ y ∈ o, End.CutGood B₀ ε γ d y := by
  have point {calls A M} (p : Reaches B₀ d calls true A M) (right : ∀ c ∈ calls, correctAns ε γ c.1 c.2) :=
    And.intro (p.inv hn h₀ hd) (p.keep hn h₀ hd hε hε' fun c hc => ⟨γ, right c hc⟩)
  obtain p | ⟨p, -⟩ | ⟨⟨p, ne, last⟩, noList, noVector⟩ := ends
  · obtain ⟨h, kept, -⟩ := point p right
    exact ⟨_, rfl, indep_nil, h.isSat_map_inv, h.le_map_inv kept, nofun, rfl⟩
  · obtain ⟨⟨short, spans⟩, earlier⟩ := List.forall_mem_cons.1 right
    obtain ⟨h, kept, -⟩ := point p earlier
    refine ⟨_, rfl, h.map_inv.1, h.isSat_map_inv, h.le_map_inv kept, List.forall_mem_map.2 fun v hv => ?_,
      by rw [spanL_map, spanL_map, spans]⟩
    rw [vecR_mulVec, h.map_inv.2]
    exact ⟨⟨_, (short v hv).1, rfl⟩, (h.norm_inv_le _).trans ((short v hv).2.trans_eq (by push_cast; ring))⟩
  · obtain ⟨now, earlier⟩ := List.forall_mem_cons.1 right
    obtain ⟨h, kept, norm⟩ := point p earlier
    obtain ⟨_, dim, len, count⟩ := p.count hn h₀ hd hε hε' fun c hc => ⟨γ, earlier c hc⟩
    have few := h.few hn hε hε' h₀ hd kept norm (h.short ne last) (by norm_num) (by norm_num) len dim count
    have pos : 0 < n ^ 2 := by positivity
    rename Answer n => o
    obtain _ | S | a := o
    exacts [now.elim, (noList S rfl).elim, (noVector a rfl).elim (now.1 · |>.elim) (by omega)]

end

omit hn h₀ hd in
/-- `A` and `A⁻¹` are products of as many matrices as there were calls. -/
private theorem Reaches.ht {m : ℕ} (p : Reaches B₀ d calls r A M)
    (h : ∀ [Ties] (a : QVec n), a ≠ 0 → Ht m (dil (rounded a)) ∧ Ht m (dil (rounded a))⁻¹) :
    Ht (calls.length * (m + n)) A ∧ Ht (calls.length * (m + n)) A⁻¹ := by
  induction p with
  | start => exact ⟨Ht.one.mono (Nat.zero_le _), by simpa using Ht.one⟩
  | reduce _ _ ih | remove _ _ ih => exact ih
  | @dilate _ _ _ a _ _ _ _ ha _ near ih =>
    obtain ⟨_, rfl⟩ := exists_ties near
    rw [Matrix.mul_inv_rev, List.length_cons, add_one_mul]
    exact ⟨((h a ha).1.mul' ih.1).mono (by omega), (ih.2.mul' (h a ha).2).mono (by omega)⟩

/-- The vectors of a reduced basis are short. -/
private theorem Reaches.normSq_le (p : Reaches B₀ d calls true A M) :
    ∀ u ∈ M, u ∈ listSpan ℤ (B₀.map (A *ᵥ ·)) ∧ normSq u ≤ 4 * n * gsBd B₀ d := fun u hu => by
  have h := p.inv hn h₀ hd
  have nonneg : 0 ≤ gsBd B₀ d := gsBd_nonneg
  refine ⟨by rw [mem_spanZ, latL_map]; exact h.sat.le (fam_mem_latL hu),
    (normSq_le_of_gsMax_le (B₀ := B₀) (d := d) h.indep (h.red rfl) ?_ u hu).trans (by gcongr; linarith)⟩
  obtain e | ne := eq_or_ne calls []
  · exact le_max_of_le_left (h.first e).2
  · refine le_max_of_le_right ((h.later ne).trans_eq ?_)
    rw [show n + 3 = n - 1 + 2 * 2 by omega, pow_add, pow_mul, sq_sqrt zero_le_two]
    ring

omit hn h₀ hd

/-- The inputs of Theorem 4.5. -/
private structure Input : Type where
  n : ℕ
  B : List (QVec n)
  d : ℚ
  two_le : 2 ≤ n
  indep : Indep B
  pos : 0 < d

/-- Theorem 4.5 (a): the sizes of `A`, `A⁻¹` and the pairs. -/
theorem exists_sizes : ∃ c₀ : ℕ, ∀ c ≥ c₀, ∀ (n : ℕ) (B : List (QVec n)) (d : ℚ), 2 ≤ n → Indep B → 0 < d →
    ∀ calls r A M, Reaches B d calls r A M → leafCount (A, A⁻¹) ≤ Cryptography.polyIn c (UnaryNumber.mk n, B, d) ∧
      (r → leafCount (M, 2 * d) ≤ Cryptography.polyIn c (UnaryNumber.mk n, B, d)) := by
  have input := Poly.given (x := fun i : Input => (UnaryNumber.mk i.n, i.B, i.d))
  obtain ⟨m, hm, ht⟩ := (variants_dil input.fst Input.two_le).exists_ht
  have small := small_dilated input.fst input.snd.fst input.snd.snd hm
  obtain ⟨c₁, matrices⟩ := (small.image (f := fun _ p => (p.1, p.2.1)) (by poly)).exists_polyIn
  obtain ⟨c₂, pairs⟩ := ((small.image (f := fun _ p => p.2.2) Poly.var.snd.snd).prod
    (Poly.rat_mul (.const 2) input.snd.snd).small).exists_polyIn
  refine ⟨c₁ + c₂, fun c le n B d hn hB hd calls r A M p => ?_⟩
  let i : Input := ⟨n, B, d, hn, hB, hd⟩
  have rounds := Nat.mul_le_mul_right (m i + n) (p.inv hn hB hd).count
  obtain ⟨htA, htInv⟩ := (p.ht (ht i)).imp (·.mono rounds) (·.mono rounds)
  refine ⟨matrices _ (by omega) i _ ⟨(A, A⁻¹, []), ⟨htA, htInv, Nat.zero_le _, nofun⟩, rfl⟩, ?_⟩
  rintro rfl
  exact pairs _ (by omega) i _
    ⟨⟨(A, A⁻¹, M), ⟨htA, htInv, (p.inv hn hB hd).indep.length_le, p.normSq_le hn hB hd⟩, rfl⟩, rfl⟩

/-! ## The executions of the text are runs -/

private theorem out_logged_compute {S : Interface} {α : Type} {t : Alg noInterface α} {h : History S} {y}
    (out : ((compute t : Alg S α).logged h).Out ⊤ y) : t.Out ⊤ y.1 ∧ y.2 = h := by
  induction t generalizing h with
  | pure => cases out; exact ⟨rfl, rfl⟩
  | ask q => exact q.elim
  | note =>
    obtain ⟨_, -, rfl⟩ := out
    exact ⟨rfl, rfl⟩
  | bind t k ih ih' =>
    obtain ⟨z, first, rest⟩ := out
    exact ⟨⟨_, (ih first).1, (ih' _ rest).1⟩, (ih' _ rest).2.trans (ih first).2⟩
  | loop b s ih =>
    obtain ⟨z, reach, ⟨last, h'⟩, round, e⟩ := out
    have rounds : Reach ⊤ b s z.1 ∧ z.2 = h := by
      clear round
      induction reach with
      | refl => exact ⟨.refl, rfl⟩
      | tail _ step before =>
        obtain ⟨⟨_ | _, _⟩, round, ⟨⟩⟩ := step
        exact ⟨before.1.tail (ih _ round).1, (ih _ round).2.trans before.2⟩
    obtain _ | _ := last <;> cases e
    exact ⟨⟨_, rounds.1, (ih _ round).1⟩, (ih _ round).2.trans rounds.2⟩

/-- Step 1 of the text. -/
private theorem Reaches.stepOne (hd : 0 < d) (p : Reaches B₀ d calls false A M) (h : Indep M) :
    Reaches B₀ d calls true A (P02.reduce unchanged d M) ∧ LastNormAtMost (P02.reduce unchanged d M) (2 * d) := by
  rw [reduce_unchanged]
  refine ⟨?_, strip_last (by positivity) h.indep_lll⟩
  obtain ⟨j, le, e, -, removed⟩ := exists_strip_eq (2 * d) (lll M)
  rw [e]
  refine Nat.decreasingInduction (motive := fun k _ => j ≤ k → Reaches B₀ d calls true A ((lll M).take k))
    (fun k lt ih low => ?_) (fun _ => ?_) le le_rfl
  · have length : ((lll M).take (k + 1)).length = k + 1 := List.length_take_of_le lt
    have next := (ih (Nat.le_succ_of_le low)).remove fun last => by
      have short : ‖gramSchmidt ℝ (fam _) _‖ ≤ _ := last ⟨k, by omega⟩ length.symm
      have long : ((2 * d : ℚ) ^ 2 : ℝ) < gsSq (gramL (lll M)) ⟨k, lt⟩ := mod_cast removed ⟨k, lt⟩ low
      rw [fam_take, gramSchmidtVector_castLE] at short
      rw [h.indep_lll.isGram.gsSq_eq] at long
      exact long.not_ge (pow_le_pow_left₀ (norm_nonneg _) short 2)
    rwa [List.dropLast_eq_take, length, List.take_take, Nat.add_sub_cancel, min_eq_left k.le_succ] at next
  · rw [List.take_length]
    exact p.reduce ⟨⟨h.indep_lll, h.latL_lll⟩, h.isRed_lll, h.gsMax_lll_le⟩

variable [Ties]

/-- A round of the text. -/
private theorem round (hn : 2 ≤ n) (h₀ : Indep B₀) (hd : 0 < d) {h h' : History (subSig n)} {y}
    (p : Reaches B₀ d (Letter.pairs h) false A M)
    (out : ((cutRound dil unchanged d (A, M, (Letter.pairs h).length)).logged h).Out ⊤ (y, h')) :
    y.elim (fun s => Reaches B₀ d (Letter.pairs h') false s.1 s.2.1 ∧ s.2.2 = (Letter.pairs h').length)
      (Returns B₀ d (Letter.pairs h')) := by
  obtain ⟨reached, last⟩ := p.stepOne hd (p.inv hn h₀ hd).indep
  obtain ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, ⟨C, _⟩, first, rest⟩ := out
  obtain ⟨reduced, same⟩ := out_logged_compute first
  clear first
  dsimp only at reduced same rest
  obtain rfl := same
  obtain rfl := sure_stepOne C reduced
  split_ifs at rest with empty
  · obtain ⟨_, ⟨_, -, rfl⟩, ⟨⟩⟩ := rest
    exact .zero (empty ▸ reached)
  obtain ⟨_, ⟨o, -, rfl⟩, _, ⟨_, ⟨_, -, rfl⟩, rfl⟩, _, ⟨_, -, rfl⟩, ⟨⟩⟩ := rest
  rw [cutAct_roundedDir]
  obtain _ | S | a := o
  · exact .fail ⟨reached, empty, last⟩ nofun nofun
  · exact .spanning ⟨reached, empty, last⟩
  rw [cutNext]
  split_ifs with c
  · exact ⟨reached.dilate empty last c.1 c.2 (isRounded_rounded a), rfl⟩
  · refine .fail ⟨reached, empty, last⟩ nofun ?_
    rintro _ ⟨⟩
    exact (not_and_or.1 c).imp not_not.1 not_lt.1

/-- An execution of the text is a run, with the same calls and the same output. -/
theorem returns_of_logged (hn : 2 ≤ n) (h₀ : Indep B₀) (hd : 0 < d) {o h}
    (out : ((cut B₀ d).logged []).Out ⊤ (o, h)) : Returns B₀ d (Letter.pairs h) o := by
  obtain ⟨z, reach, ⟨last, h'⟩, final, e⟩ := out
  have rounds : Reaches B₀ d (Letter.pairs z.2) false z.1.1 z.1.2.1 ∧ z.1.2.2 = (Letter.pairs z.2).length := by
    clear final
    induction reach with
    | refl => exact ⟨.start, rfl⟩
    | @tail z _ _ step before =>
      obtain ⟨⟨_ | _, _⟩, step, ⟨⟩⟩ := step
      obtain ⟨⟨A, M, _⟩, _⟩ := z
      dsimp only at before
      obtain ⟨p, rfl⟩ := before
      exact round hn h₀ hd p step
  obtain ⟨⟨A, M, _⟩, _⟩ := z
  dsimp only at rounds
  obtain ⟨p, rfl⟩ := rounds
  obtain _ | _ := last <;> cases e
  exact round hn h₀ hd p final

end QL.P02.DilateReduce
