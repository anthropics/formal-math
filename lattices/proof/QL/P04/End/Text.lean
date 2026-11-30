/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.End.Sizes
public import QL.P04.Machine.Implementation
import QL.Given.Programs.Clock
import QL.P04.Prelim.Lattice
import QL.P04.Coarse.Coarse
import QL.P04.Machine.Sample
import QL.P04.Machine.Rational

/-! # Paper 4: Lemma 2.5, Theorems 1.2 and 1.3 and Remark 7.16, for the texts of their algorithms -/

public section

namespace QL.P04.End

open Matrix Real Common End.Numbers
open Euclid (successiveMinimum minNormalizedDet)
open scoped ENNReal

/-! ## Lemma 2.5 and the case of small rank -/

section

variable {n : ℕ} {B : RatMatrix n n}

theorem isUnit_det_transpose (hB : HasIndependentColumns B) : IsUnit Bᵀ.det := (det_transpose B ▸ hB.det_ne_zero).isUnit

/-- Lemma 2.4 (a) for a lattice of rank `n` in `ℚⁿ`. -/
theorem lam_le_dmin (hB : HasIndependentColumns B) (hn : 1 ≤ n) :
    successiveMinimum (latticeOf B) 1 ≤ √n * minNormalizedDet (latticeOf B) ∧
      minNormalizedDet (latticeOf B) ≤ successiveMinimum (latticeOf B) 1 := by
  have mink := nd_mink (isLat_latP B) (hB.latP_ne_bot hn)
  rwa [hB.rk_latP, div_le_iff₀' (by positivity)] at mink

/-- `λ₁(L) > √n r` implies `nd_min(L) > r`. -/
theorem lt_dmin_of_lt_lam (hB : HasIndependentColumns B) (hn : 1 ≤ n) {r : ℝ}
    (far : √n * r < successiveMinimum (latticeOf B) 1) :
    r < minNormalizedDet (latticeOf B) :=
  lt_of_mul_lt_mul_left (far.trans_le (lam_le_dmin hB hn).1) (sqrt_nonneg _)

end

/-- P04 Lemma 2.5: the output, no calls (the algorithm is deterministic), and the time. -/
theorem lem_short_text :
    (∀ {S : Interface} {ans : AllowedAnswers S} {n : ℕ} {B : RatMatrix n n}, 1 ≤ n → HasIndependentColumns B →
      (shortText B).Sure ans ((SVP n 1.01).IsSolution B) ∧ (shortText B).Asks ans ⊥) ∧
    ∀ {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode.Inj (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {n : Γ.ι → ℕ}
      {B : ∀ i, RatMatrix (n i) (n i)}, Poly Γ B → (∀ i, HasIndependentColumns (B i)) → PBd Γ (fun i => 2 ^ n i) →
        Brisk Γ ans fun i => shortText (B i) := by
  refine ⟨fun hn hB => ⟨?_, Alg.Asks.none.bind fun _ _ => .step⟩, fun hB basis hn => ?_⟩
  · refine (shortVector_sure hn (isUnit_det_transpose hB)).bind fun z ⟨ne_zero, short⟩ => .step ?_
    refine ⟨mulVec_mem_latP _ _, fun e => ne_zero (hB.mulVec_ratV_eq_zero.1 e), le_of_eq_of_le ?_ short⟩
    simp [norm_pt_two, norm₂_eq_sqrt_dot, dotProduct, mulVec, vecMul, re, ratV, mul_comm]
  · exact .bind (by poly [feas_shortVector, isUnit_det_transpose]) (by poly)

section

variable {S : QL.Interface} {L : Laws S} {line : List ℕ} {n : ℕ} {B : RatMatrix n n} {r : ℚ}

private theorem test_iff (u : RatVector n) : u ⬝ᵥ u ≤ 11 / 10 * r ↔ ‖toSpace u‖ ^ 2 ≤ 1.1 * r := by
  rw [norm_pt_two_sq, ← Rat.cast_le (K := ℝ), Rat.cast_mul]
  norm_num

private theorem small_yes (hB : HasIndependentColumns B) (hn : 1 ≤ n) (near : successiveMinimum (latticeOf B) 1 ≤ √r) :
    (smallText line B r).prob L (· ≠ true) = 0 := by
  have r_pos : (0 : ℝ) < r := sqrt_pos.1 ((hB.lam_pos le_rfl hn).trans_le near)
  refine Alg.prob_eq_zero ((lem_short_text.1 hn hB).1.bind fun u ⟨_, _, short⟩ => .step ?_)
  refine not_not.2 (decide_eq_true ((test_iff u).2 ?_))
  calc ‖toSpace u‖ ^ 2 ≤ (1.01 * √r : ℝ) ^ 2 := by gcongr; grw [short, near]
    _ ≤ 1.1 * (r : ℝ) := by rw [mul_pow, sq_sqrt r_pos.le]; linarith

private theorem small_no (hB : HasIndependentColumns B) (hn : 1 ≤ n) (hr : 0 ≤ r)
    (far : 1.1 * √r < successiveMinimum (latticeOf B) 1) :
    (smallText line B r).prob L (· ≠ false) = 0 := by
  have r_nonneg : (0 : ℝ) ≤ r := mod_cast hr
  refine Alg.prob_eq_zero ((lem_short_text.1 hn hB).1.bind fun u ⟨mem, ne_zero, _⟩ => .step ?_)
  refine not_not.2 (decide_eq_false ((test_iff u).not.2 (not_le.2 ?_)))
  calc (1.1 * r : ℝ) ≤ (1.1 * √r) ^ 2 := by rw [mul_pow, sq_sqrt r_nonneg]; linarith
    _ < successiveMinimum (latticeOf B) 1 ^ 2 := by gcongr
    _ ≤ ‖toSpace u‖ ^ 2 := by
      gcongr
      exact Euclid.lam_one_le mem (by simpa using ne_zero)

private theorem prob_whether {c : Prop} {t t' : Alg S Bool} {A : Bool → Prop} {ε : ℝ≥0∞}
    (large : c → t.prob L A ≤ ε) (small : ¬c → t'.prob L A = 0) : (Alg.whether line c t t').prob L A ≤ ε := by
  classical
  unfold Alg.whether
  by_cases H : c
  · rw [decide_eq_true H]
    exact large H
  · rw [decide_eq_false H]
    exact (small H).trans_le zero_le

end

/-! ## The parameters are computed in polynomial time -/

namespace Numbers

variable {x : Numbers} {h : x.Basic} {B : RatMatrix x.n x.n} {d : ℚ} {b : Bool} {lg : ℕ}

theorem ok_fine (H : (x.fine h b).LargeRank) : (x.fine h b).Ok := fine_fine.ok h.modulus H

theorem ok_coarse (H : (x.coarse h b).LargeRank) : (x.coarse h b).Ok := coarse_coarse.ok h.modulus H

theorem good {𝒪 : x.Test} (g : x.Good 𝒪) : (x.par h lg b).Good ((x.par h lg b).oracle 𝒪) :=
  le_of_le_of_eq g (adv_oracle (P := x.par h lg b)).symm

theorem posed (hB : HasIndependentColumns B) (hd : 0 < d) (ok : (x.par h lg b).Ok) :
    (x.par h lg b).Posed x.a (x.bits B d) Bᵀ d where
  ok := ok
  sq := h.sq
  unit := isUnit_det_transpose hB
  pos := hd
  le := by
    unfold bits
    exact ⟨le_add_right (le_add_right (le_add_right le_self_add)), by omega, by omega, le_add_right le_add_self⟩

/-- The numbers are read off the input. -/
theorem poly_of_data {Γ : Ctx} {x : Γ.ι → Numbers} (hx : Poly Γ fun i => (x i).data) :
    Poly Γ (fun i => (x i).n) ∧ Poly Γ (fun i => (x i).q) ∧ Poly Γ (fun i => (x i).k) ∧ Poly Γ (fun i => (x i).m) ∧
      Poly Γ (fun i => (x i).p) ∧ Poly Γ fun i => (x i).a :=
  have levels := hx.snd.snd
  have samples := levels.snd
  ⟨hx.fst, hx.snd.fst, levels.fst, samples.fst, samples.snd.fst, samples.snd.snd⟩

end Numbers

section
variable {Γ : Ctx} {x : Γ.ι → Numbers} {h : ∀ i, (x i).Basic} {B : ∀ i, RatMatrix (x i).n (x i).n} {d : Γ.ι → ℚ}
  {lg : Γ.ι → ℕ} {b : Bool}

private theorem max_le_budget {P : Par} : max P.ms (2 ^ P.lg) ≤ P.ms * 2 ^ P.lg :=
  max_le (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (Nat.le_mul_of_pos_left _ Par.ms_pos)

/-- Time is polynomial in `m_*` and `1/ε = 2^lg`, which bound `m`, `p` and `k`. The number `r_*` is computed once. -/
private theorem given_par (hx : Poly Γ fun i => (x i).data) (hB : Poly Γ B) (le : ∀ i, (x i).k ≤ lg i)
    (hb : PBd Γ fun i => max ((x i).par (h i) (lg i)).ms (2 ^ lg i)) :
    Γ.After fun w => Given (Γ.on w) (fun i => (x i).par (h i) (lg i) b) fun i => (x i).a := by
  have samples := hb.of_le fun _ => le_max_left ..
  have inverse := hb.of_le fun _ => le_max_right ..
  have le_samples i : (x i).m ≤ ((x i).par (h i) (lg i)).ms ∧ (x i).p ≤ ((x i).par (h i) (lg i)).ms := by
    have steps : 4 * (x i).m * (x i).p ≤ ((x i).par (h i) (lg i)).ms :=
      (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ Par.rs_pos).trans (Nat.le_mul_of_pos_right _ (h i).m))
    constructor <;> nlinarith [(h i).m, (h i).p]
  obtain ⟨-, hq, levels, pairs, inverse_adv, ha⟩ := poly_of_data hx
  have hk : PolyU Γ fun i => (x i).k := .of_bd levels (inverse.of_le fun i => (le i).trans Nat.lt_two_pow_self.le)
  have hm : PolyU Γ fun i => (x i).m := .of_bd pairs (samples.of_le fun i => (le_samples i).1)
  have hp : PolyU Γ fun i => (x i).p := .of_bd inverse_adv (samples.of_le fun i => (le_samples i).2)
  refine .next (hk.mk (hm.mk hp)) fun v down unary => ?_
  have hm : PolyU (Γ.on v) fun i => (x i).m := unary.snd.fst
  have hp : PolyU (Γ.on v) fun i => (x i).p := unary.snd.snd
  have lists : PolyU (Γ.on v) fun i => ((x i).par (h i) (lg i) b).rs := by poly [Par.rs, Par.cs, Numbers.par]
  refine .next lists fun w down' lists => .now ?_
  have input := down'.trans down
  exact ⟨unary.fst.le down', hm.le down', hp.le down', (hB.le input).enum_of_matrix.un, hq.le input, ha.le input,
    fun i => (h i).sq, lists⟩

/-- The other numbers, if `M`, `h`, `W` and `lg` are known. -/
private theorem told_par (given : Given Γ (fun i => (x i).par (h i) (lg i) b) fun i => (x i).a)
    (hb : PBd Γ fun i => max ((x i).par (h i) (lg i)).ms (2 ^ lg i)) (hlg : PolyU Γ lg)
    (M : PolyU Γ fun i => ((x i).par (h i) 0).M) (hh : PolyU Γ fun i => ((x i).par (h i) 0).h)
    (W : PolyU Γ fun i => ((x i).par (h i) 0).W) :
    Γ.After fun w => Told (Γ.on w) (fun i => (x i).par (h i) (lg i) b) fun i => (x i).a :=
  have ms : PolyU Γ fun i => ((x i).par (h i) (lg i) b).ms := by poly [Par.ms, given.cs, given.rs, given.m]
  .next hlg fun _ down hlg => (given.le down).prepared hlg
    (.of_bd ((Poly.const 2).nat_pow hlg) (hb.of_le fun _ => le_max_right ..)) (ms.le down) (.const b) (M.le down)
    (hh.le down) (W.le down)

private theorem input_par (hT : Told Γ (fun i => (x i).par (h i) (lg i) b) fun i => (x i).a)
    (rows : Poly Γ fun i => (B i)ᵀ) (hd : Poly Γ d) (basis : ∀ i, HasIndependentColumns (B i)) (pos : ∀ i, 0 < d i)
    (ok : ∀ i, ((x i).par (h i) (lg i) b).Ok) :
    Input Γ (fun i => (x i).par (h i) (lg i) b) (fun i => (x i).a) d (fun i => (x i).bits (B i) (d i)) fun i =>
      (B i)ᵀ :=
  have counts := ((hT.n.toPoly.un_leafCount.un_add hT.k.toPoly.un_leafCount).un_add hT.m.toPoly.un_leafCount).un_add
    hT.p.toPoly.un_leafCount
  have bits := (((rows.un_leafCount.un_add hd.un_leafCount).un_add hT.sqr.un_leafCount).un_add
    hT.q.un_leafCount).un_add counts
  ⟨hT, rows, hd, bits, hT.prec bits, fun i => posed (basis i) (pos i) (ok i)⟩

section
variable (hT : Told Γ (fun i => (x i).par (h i) (lg i) b) fun i => (x i).a) (hB : Poly Γ B) (hd : Poly Γ d)
  (basis : ∀ i, HasIndependentColumns (B i)) (pos : ∀ i, 0 < d i) (ok : ∀ i, ((x i).par (h i) (lg i) b).Ok)
include hT hB hd basis pos ok

/-- Proposition A.1 for an input of Theorem 1.3; the basis vectors become rows. -/
theorem brisk_fineHat (fine : ∀ i, ((x i).par (h i) (lg i) b).Fine) :
    Brisk Γ (fun _ => askAns fun _ => 8) fun i =>
      fineHat ((x i).par (h i) (lg i) b) (x i).a (B i)ᵀ (d i) ((x i).bits (B i) (d i)) :=
  .share (show Poly Γ fun i => (B i)ᵀ by poly) fun rows => implementation_fine.2
    (input_par (hT.le Ctx.Le.refl.ext) rows hd.weaken (fun _ => basis _) (fun _ => pos _) fun _ => ok _) fun _ => fine _

/-- Proposition A.1 for an input of Theorem 1.2. -/
theorem brisk_coarseHat (coarse : ∀ i, ((x i).par (h i) (lg i) b).Coarse) :
    Brisk Γ (fun _ => askAns fun _ => 8) fun i =>
      coarseHat ((x i).par (h i) (lg i) b) (x i).a (B i)ᵀ (d i) ((x i).bits (B i) (d i)) :=
  .share (show Poly Γ fun i => (B i)ᵀ by poly) fun rows => implementation_coarse.2
    (input_par (hT.le Ctx.Le.refl.ext) rows hd.weaken (fun _ => basis _) (fun _ => pos _) fun _ => ok _) fun _ =>
      coarse _

end

private theorem brisk_smallText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode.Inj (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {line} {r : Γ.ι → ℚ} (hB : Poly Γ B) (hr : Poly Γ r)
    (basis : ∀ i, HasIndependentColumns (B i)) (hn : PBd Γ fun i => 2 ^ (x i).n) :
    Brisk Γ ans fun i => smallText line (B i) (r i) :=
  .bind (lem_short_text.2 hB basis hn) (by poly)

variable (hx : Poly Γ fun i => (x i).data) (hB : Poly Γ B) (hd : Poly Γ d) (basis : ∀ i, HasIndependentColumns (B i))
  (pos : ∀ i, 0 < d i)
include hx hB

theorem told_fine (b : Bool) (hb : PBd Γ fun i => max ((x i).fine (h i)).ms (2 ^ ((x i).fine (h i)).lg)) :
    Γ.After fun w => Told (Γ.on w) (fun i => (x i).fine (h i) b) fun i => (x i).a := by
  refine (given_par (b := b) hx hB (fun i => by nlinarith [@Par.le_lgM ((x i).par (h i) 0)]) hb).bind
    fun v given => ?_
  refine .next (polyU_M given.k given.n given.sqr given.sq) fun w down M => ?_
  have given := given.le down
  -- `h` and `W` are not computed ahead: Algorithm 6.2 makes none of the choices that read them
  have hh := polyU_h given.k given.n given.sqr given.sq
  have lg := ((Poly.un_const 22).un_mul given.k).un_mul (PolyU.of_two_pow M)
  have told := told_par given hb lg M hh (polyU_W hh)
  exact told

theorem told_coarse (b : Bool) (hb : PBd Γ fun i => max ((x i).coarse (h i)).ms (2 ^ ((x i).coarse (h i)).lg)) :
    Γ.After fun w => Told (Γ.on w) (fun i => (x i).coarse (h i) b) fun i => (x i).a := by
  have lgW_pos i : 0 < ((x i).par (h i) 0).lgW :=
    Nat.clog_pos one_lt_two (lt_of_lt_of_le (by norm_num [C₂]) (Nat.le_mul_of_pos_right _ (pow_pos Par.h_pos 12)))
  refine (given_par (b := b) hx hB (fun i => by nlinarith [lgW_pos i]) hb).bind fun u given => ?_
  refine .next ((polyU_M given.k given.n given.sqr given.sq).mk (polyU_h given.k given.n given.sqr given.sq))
    fun v down first => .next (polyU_W first.snd) fun w down' W => ?_
  have given := given.le (down'.trans down)
  have first := first.le down'
  have lg := ((Poly.un_const 20).un_mul (PolyU.of_two_pow first.fst)).un_add
    (((Poly.un_const 2).un_mul given.k).un_mul (PolyU.of_two_pow W))
  have told := told_par given hb lg first.fst first.snd W
  exact told

include hd basis pos

private theorem brisk_easyText_at (b : Bool) (hb : PBd Γ fun i => ((x i).fine (h i)).ms * 2 ^ ((x i).fine (h i)).lg)
    {v : Γ.ι → ℕ} (hv : PBd Γ v) (small : ∀ i, ¬((x i).fine (h i) b).LargeRank → 2 ^ (x i).n ≤ v i) :
    Brisk Γ (fun _ => askAns fun _ => 8) fun i => easyText b (x i) (h i) (B i) (d i) := by
  obtain ⟨w, prepared, down, hT⟩ := told_fine hx hB b (hb.of_le fun _ => max_le_budget)
  have hn : Poly Γ fun i => (x i).n := hx.fst
  have far : Poly Γ fun i => (x i).n * d i ^ 2 := by poly
  refine .le (.whether hT.largeRank ?_ ?_) prepared
  · exact brisk_fineHat (hT.le Ctx.Le.refl.sub) (hB.le down).weakenSub (hd.le down).weakenSub
      (fun p => basis p.1) (fun p => pos p.1) (fun p => ok_fine p.2) fun _ => fine_fine
  · exact brisk_smallText (hB.le down).weakenSub (far.le down).weakenSub (fun p => basis p.1)
      (hv.weakenSub.of_le fun p => small p.1 p.2)

private theorem brisk_mainText_at (b : Bool) (hb : PBd Γ fun i => ((x i).coarse (h i)).ms * 2 ^ ((x i).coarse (h i)).lg)
    {v : Γ.ι → ℕ} (hv : PBd Γ v) (small : ∀ i, ¬((x i).coarse (h i) b).LargeRank → 2 ^ (x i).n ≤ v i) :
    Brisk Γ (fun _ => askAns fun _ => 8) fun i => mainText b (x i) (h i) (B i) (d i) := by
  obtain ⟨w, prepared, down, hT⟩ := told_coarse hx hB b (hb.of_le fun _ => max_le_budget)
  have far : Poly Γ fun i => d i ^ 2 := by poly
  refine .le (.whether hT.largeRank ?_ ?_) prepared
  · exact brisk_coarseHat (hT.le Ctx.Le.refl.sub) (hB.le down).weakenSub (hd.le down).weakenSub
      (fun p => basis p.1) (fun p => pos p.1) (fun p => ok_coarse p.2) fun _ => coarse_coarse
  · exact brisk_smallText (hB.le down).weakenSub (far.le down).weakenSub (fun p => basis p.1)
      (hv.weakenSub.of_le fun p => small p.1 p.2)

end

/-! ## The theorems -/

/-- The text `t` decides, for the numbers in `K`, between `yes` and `no` with probability at
least `2/3` (if `yes` holds, for every oracle), in time polynomial in `bound` and the length of the input. -/
structure Decider (t : Texts) (K : Numbers → Prop) (bound : Numbers → ℝ)
    (yes no : ∀ x : Numbers, Submodule ℤ (EuclideanSpace ℝ (Fin x.n)) → ℝ → Prop) : Prop where
  accepts : ∀ {x} (h : x.Basic), K x → ∀ (𝒪 : x.Test) {B} {d : ℚ}, HasIndependentColumns B → 0 < d →
    yes x (latticeOf B) d → (t x h B d).prob (askLaws (fun _ => 8) 𝒪.spec) (· ≠ true) ≤ .ofReal (1 - 2 / 3)
  rejects : ∀ {x} (h : x.Basic), K x → ∀ {𝒪 : x.Test} {B} {d : ℚ}, HasIndependentColumns B → 0 < d →
    no x (latticeOf B) d → x.Good 𝒪 → (t x h B d).prob (askLaws (fun _ => 8) 𝒪.spec) (· ≠ false) ≤ .ofReal (1 - 2 / 3)
  time : ∀ {Γ : Ctx} {x : Γ.ι → Numbers} (h : ∀ i, (x i).Basic) {u : Γ.ι → ℕ} {B : ∀ i, RatMatrix (x i).n (x i).n}
    {d : Γ.ι → ℚ}, (∀ i, K (x i)) → PBd Γ u → (∀ i, bound (x i) ≤ u i) → Poly Γ (fun i => (x i).data) → Poly Γ B →
      Poly Γ d → (∀ i, HasIndependentColumns (B i)) → (∀ i, 0 < d i) →
        Brisk Γ (fun _ => askAns fun _ => 8) fun i => t (x i) (h i) (B i) (d i)

/-- `λ₁(L) ≤ d` or `λ₁(L) > C √k n T₀ (T₀/α)^(1/k) d` -/
abbrev DeciderMin (t : Texts) (K : Numbers → Prop) (bound : Numbers → ℝ) (C : ℕ) (T₀ : Numbers → ℝ) : Prop :=
  Decider t K bound (fun _ L d => successiveMinimum L 1 ≤ d) fun x L d => C * √x.n * x.factor (T₀ x) * d <
    successiveMinimum L 1

/-- `nd_min(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` -/
abbrev DeciderDet (t : Texts) (K : Numbers → Prop) (bound : Numbers → ℝ) (C : ℕ) (T₀ : Numbers → ℝ) : Prop :=
  Decider t K bound (fun _ L d => minNormalizedDet L ≤ d) fun x L d => C * x.factor (T₀ x) * d < minNormalizedDet L

/-- `λ₁(L) ≤ d` or `nd_min(L) > C √(kn) T₀ (T₀/α)^(1/k) d` -/
abbrev DeciderSecond (t : Texts) (K : Numbers → Prop) (bound : Numbers → ℝ) (C : ℕ) (T₀ : Numbers → ℝ) : Prop :=
  Decider t K bound (fun _ L d => successiveMinimum L 1 ≤ d) fun x L d => C * x.factor (T₀ x) * d < minNormalizedDet L

variable {K : Numbers → Prop} {bound T₀ : Numbers → ℝ} {b : Bool} {A C D : ℕ}

theorem DeciderSecond.toMin {t : Texts} (H : DeciderSecond t K bound C T₀) : DeciderMin t K bound C T₀ where
  accepts := H.accepts
  rejects h hK _ _ _ hB hd far := H.rejects h hK hB hd (lt_dmin_of_lt_lam hB h.one_le_n (by linarith))
  time := H.time

/-- Section 1.1: an algorithm as in Theorem 1.3 solves the problem of Theorem 1.2. -/
theorem DeciderDet.toMin {t : Texts} (H : DeciderDet t K bound C T₀) : DeciderMin t K bound C T₀ :=
  DeciderSecond.toMin ⟨fun h hK 𝒪 _ _ hB hd near => H.accepts h hK 𝒪 hB hd ((lam_le_dmin hB h.one_le_n).2.trans near),
    H.rejects, H.time⟩

theorem tenth_eq : (0.1 : ℝ≥0∞) = .ofReal (1 - 0.9) := by
  rw [← ofReal_tenth]
  norm_num

theorem fifth_eq : (0.2 : ℝ≥0∞) = .ofReal (1 - 0.8) := by
  rw [show (0.2 : ℝ≥0∞) = (0.2 : NNReal) from rfl, ← ENNReal.ofReal_coe_nnreal]
  norm_num

private theorem fifth_le : (0.2 : ℝ≥0∞) ≤ .ofReal (1 - 2 / 3) :=
  fifth_eq.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))

private theorem tenth_le : (0.1 : ℝ≥0∞) ≤ .ofReal (1 - 2 / 3) :=
  tenth_eq.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))

private theorem le_const (hD : 1 ≤ D) : (1.1 : ℝ) ≤ (10 ^ 4 * D ^ 2 : ℕ) := by
  grw [← hD]
  norm_num

/-- The proof of Theorem 1.3, if `T ≤ D T₀`, `m_*/ε ≤ bound^A`, and `2^n ≤ bound^(C₁ A)` where (Large rank) fails. -/
private theorem decider_det (hD : 1 ≤ D) (one_le : ∀ x : Numbers, x.Basic → 1 ≤ T₀ x)
    (T_le : ∀ x h, K x → (x.fine h b).T ≤ D * T₀ x)
    (budget : ∀ x h (u : ℕ), K x → bound x ≤ u → (x.fine h).ms * 2 ^ (x.fine h).lg ≤ u ^ A)
    (small : ∀ x h (u : ℕ), K x → bound x ≤ u → ¬(x.fine h b).LargeRank → 2 ^ x.n ≤ u ^ (C₁ * A)) :
    DeciderDet (easyText b) K bound (10 ^ 4 * D ^ 2) T₀ where
  accepts {x} h _ 𝒪 B d hB hd near := by
    unfold easyText
    refine prob_whether (fun large => ?_) fun _ => small_yes hB h.one_le_n ?_
    · have run := implementation_fine.1 𝒪 (posed hB hd (ok_fine large)) fine_fine
      exact (run.1 near).trans tenth_le
    · push_cast
      grw [sqrt_mul' _ (sq_nonneg _), sqrt_sq (mod_cast hd.le), (lam_le_dmin hB h.one_le_n).1, near]
  rejects {x} h hK 𝒪 B d hB hd far g := by
    have d_pos : (0 : ℝ) < d := mod_cast hd
    unfold easyText
    refine prob_whether (fun large => ?_) fun _ => small_no hB h.one_le_n (by positivity) ?_
    · have run := implementation_fine.1 𝒪 (posed hB hd (ok_fine large)) fine_fine
      have factor := γ_le hD (zero_le_one.trans (one_le x h)) (T_le x h hK)
      exact (run.2 ((mul_le_mul_of_nonneg_right factor d_pos.le).trans_lt far) (good g)).trans tenth_le
    · calc 1.1 * √((x.n * d ^ 2 : ℚ) : ℝ) = 1.1 * √x.n * d := by
            push_cast
            rw [sqrt_mul' _ (sq_nonneg _), sqrt_sq d_pos.le, mul_assoc]
        _ ≤ (10 ^ 4 * D ^ 2 : ℕ) * x.factor (T₀ x) * d := by
            gcongr
            exacts [le_const hD, sqrt_le_factor h (one_le x h)]
        _ < minNormalizedDet (latticeOf B) := far
        _ ≤ successiveMinimum (latticeOf B) 1 := (lam_le_dmin hB h.one_le_n).2
  time h _ _ _ hK hu le hx hB hd basis pos :=
    brisk_easyText_at hx hB hd basis pos b ((hu.pow A).of_le fun i => budget _ (h i) _ (hK i) (le i))
      (hu.pow (C₁ * A)) fun i => small _ (h i) _ (hK i) (le i)

/-- The proof of Theorem 1.2, under the same conditions. -/
private theorem decider_coarse (hD : 1 ≤ D) (one_le : ∀ x : Numbers, x.Basic → 1 ≤ T₀ x)
    (T_le : ∀ x h, K x → (x.coarse h b).T ≤ D * T₀ x)
    (budget : ∀ x h (u : ℕ), K x → bound x ≤ u → (x.coarse h).ms * 2 ^ (x.coarse h).lg ≤ u ^ A)
    (small : ∀ x h (u : ℕ), K x → bound x ≤ u → ¬(x.coarse h b).LargeRank → 2 ^ x.n ≤ u ^ (C₁ * A)) :
    DeciderSecond (mainText b) K bound (10 ^ 4 * D ^ 2) T₀ where
  accepts {x} h _ 𝒪 B d hB hd near := by
    unfold mainText
    refine prob_whether (fun large => ?_) fun _ => small_yes hB h.one_le_n ?_
    · have run := implementation_coarse.1 𝒪 (posed hB hd (ok_coarse large)) coarse_coarse
      exact (run.1 near).trans tenth_le
    · rwa [Rat.cast_pow, sqrt_sq (mod_cast hd.le)]
  rejects {x} h hK 𝒪 B d hB hd far g := by
    have d_pos : (0 : ℝ) < d := mod_cast hd
    unfold mainText
    refine prob_whether (fun large => ?_) fun _ => small_no hB h.one_le_n (by positivity) ?_
    · have run := implementation_coarse.1 𝒪 (posed hB hd (ok_coarse large)) coarse_coarse
      have factor := γ_le hD (zero_le_one.trans (one_le x h)) (T_le x h hK)
      exact (run.2 ((mul_le_mul_of_nonneg_right factor d_pos.le).trans_lt far) (good g)).trans fifth_le
    · calc 1.1 * √((d ^ 2 : ℚ) : ℝ) = 1.1 * 1 * d := by rw [Rat.cast_pow, sqrt_sq d_pos.le, mul_one]
        _ ≤ (10 ^ 4 * D ^ 2 : ℕ) * x.factor (T₀ x) * d := by
            gcongr
            exacts [le_const hD, one_le_factor h (one_le x h)]
        _ < minNormalizedDet (latticeOf B) := far
        _ ≤ successiveMinimum (latticeOf B) 1 := (lam_le_dmin hB h.one_le_n).2
  time h _ _ _ hK hu le hx hB hd basis pos :=
    brisk_mainText_at hx hB hd basis pos b ((hu.pow A).of_le fun i => budget _ (h i) _ (hK i) (le i))
      (hu.pow (C₁ * A)) fun i => small _ (h i) _ (hK i) (le i)

/-- Section 1.1: the algorithm of Theorem 1.2 decides the problem of the second reduction. -/
theorem decider_second (c : ℕ) (b : Bool) : DeciderSecond (mainText b) (·.Bounded c)
    (fun x => x.n * log x.n ^ x.k) (10 ^ 4 * cMain c ^ 2) fun x => lnLead b x.n + √(x.k * log (log x.n)) :=
  decider_coarse (by unfold cMain; omega) (fun _ h => one_le_add h _ b) (fun _ _ H => T_main H b)
    (fun _ _ _ H hu => (budget_main H).trans (Nat.pow_le_pow_left (Nat.ceil_le.2 hu) _))
    fun _ _ _ H hu small => (two_pow_main H small).trans (Nat.pow_le_pow_left (Nat.ceil_le.2 hu) _)

/-- P04 Theorem 1.2, for an integer `c` (a real `c` is replaced by `⌈c⌉`). With `b = true`, P04 Remark 1.5: the same
algorithm with another number `T₁`; the bound of the order `√(log r)` is `ReverseMinkowski.gaussianMass_le`
(`fact_rm_sharp`). -/
theorem decider_main (c : ℕ) (b : Bool) : DeciderMin (mainText b) (·.Bounded c)
    (fun x => x.n * log x.n ^ x.k) (10 ^ 4 * cMain c ^ 2) fun x => lnLead b x.n + √(x.k * log (log x.n)) :=
  (decider_second c b).toMin

/-- P04 Theorem 1.3; with `b = true`, Remark 1.5. -/
theorem decider_easy (c : ℕ) (b : Bool) : DeciderDet (easyText b) (·.Bounded c)
    (fun x => x.n ^ x.k) (10 ^ 4 * cEasy c ^ 2) fun x => lnLead b x.n + √(x.k * log x.n) :=
  decider_det (by unfold cEasy; omega) (fun _ h => one_le_add h _ b) (fun _ _ H => T_easy H b)
    (fun _ _ _ H hu => (budget_easy H).trans (Nat.pow_le_pow_left (mod_cast hu) _))
    fun _ _ _ H hu small => (two_pow_easy H small).trans (Nat.pow_le_pow_left (mod_cast hu) _)

/-- In Remark 7.16 for Theorem 1.2 (`n ≥ 3`), `log₂(m_*/ε) ≤ 1000 λ`, so `T ≤ (168 + 2 · 1000) T₀`. -/
theorem T_general_main {x : Numbers} (h : x.Basic) : (x.coarse h).T ≤ (2168 : ℕ) * (log x.n + √x.lamCoarse) :=
  (Par.T_le (A := 1000) h.n (one_le_lamCoarse h) (coarse_coarse.logb_le h.n)).trans_eq (by norm_num; rfl)

/-- The same for Theorem 1.3. -/
theorem T_general_easy {x : Numbers} (h : x.Basic) : (x.fine h).T ≤ (2168 : ℕ) * (log x.n + √x.lamFine) :=
  (Par.T_le (A := 1000) h.n (one_le_lamFine h) (fine_fine.logb_le h.n)).trans_eq (by norm_num; rfl)

/-- P04 Remark 7.16, for Theorem 1.2. -/
theorem decider_general_main : DeciderMin (mainText false) ⊤
    (fun x => exp x.lamCoarse) (10 ^ 4 * 2168 ^ 2) fun x => log x.n + √x.lamCoarse :=
  DeciderSecond.toMin <| decider_coarse (A := 1000) (by norm_num)
    (fun _ h => one_le_add h _) (fun _ h _ => T_general_main h)
    (fun _ h _ _ hu => Par.budget_le (zero_le_one.trans (one_le_lamCoarse h)) (coarse_coarse.logb_le h.n) hu)
    fun _ h _ _ hu small => Par.two_pow_le_pow (Par.rank_le_of_small small (coarse_coarse.logb_le h.n)) hu

/-- P04 Remark 7.16, for Theorem 1.3. -/
theorem decider_general_easy : DeciderDet (easyText false) ⊤
    (fun x => exp x.lamFine) (10 ^ 4 * 2168 ^ 2) fun x => log x.n + √x.lamFine :=
  decider_det (A := 1000) (by norm_num) (fun _ h => one_le_add h _) (fun _ h _ => T_general_easy h)
    (fun _ h _ _ hu => Par.budget_le (zero_le_one.trans (one_le_lamFine h)) (fine_fine.logb_le h.n) hu)
    fun _ h _ _ hu small => Par.two_pow_le_pow (Par.rank_le_of_small small (fine_fine.logb_le h.n)) hu

end QL.P04.End
