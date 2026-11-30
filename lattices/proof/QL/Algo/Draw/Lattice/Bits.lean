/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Draw.Gaussian.Int
import QL.Algo.Draw.Klein.Rules
public import QL.Algo.Lattice.Basis.Lists
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Run.Texts.Repeat
import QL.Run.Texts.Ask
import QL.Lattice.Gauss.Law.Basic
import QL.Num.Logs.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import QL.Data.Real.Fun
import QL.Text.Alg.Loops.Reject
import QL.Gauss.Int.Law
public import QL.Algo.Draw.Gaussian.Cut
import QL.Algo.Lattice.Basis.Poly

/-! # Sampling with random bits (P02 Lemma A.2) -/

public section

namespace QL.Draw

open InnerProductSpace (gramSchmidt)
open Alg Klein Real Matrix

/-! ## The algorithm of P02 Lemma A.2 (a) in coordinates

`G` is the Gram matrix of the basis, `t` are the coefficients of `c`; the vector `y = c + ∑ z_i b_i` is held by `z`. -/

section Klein

variable {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) (t : Fin k → ℚ) (sq : ℚ) (p : ℕ)

/-- The distribution of the output of `kleinZ`. -/
@[expose] noncomputable def kleinZLaw [Reals] : PMF (Fin k → ℤ) :=
  PMF.firstOf (attempt (inTurn (fun i z => integerLaw (sqAt G sq i) (ctr G t z i) (hOf k p) (repsOf k p) (placesOf k p))
      (List.finRange k).reverse)
    fun z => bernApx (app _ (h := Reals.accept (sqAt G sq) (ctr G t z) (hOf k p)) (placesOf k p)) (placesOf k p))
    (5 * (p + 3)) 0

theorem dist_kleinFrom [Reals] : (kleinFrom t p (ortho G sq)).Dist .fair (kleinZLaw G t sq p) := by
  have drawn := (dist_pass (D := drawKept t p (ortho G sq)) fun i (w : WithCenters k) =>
    (dist_integer (sqAt G sq i) (ctr G t w.ints i) _ _ _).map (·, ctr G t w.ints i)).congr (inTurn_centered
      (K := fun i z => integerLaw (sqAt G sq i) (ctr G t z i) (hOf k p) (repsOf k p) (placesOf k p))
      fun _ _ _ => ctr_congr)
  have iterate : (iteration t p (ortho G sq)).Dist .fair _ :=
    (drawn.bind fun _ _ => (dist_bern _ _).map_step _).congr (PMF.bind_map ..)
  exact (iterate.samples.map _).congr (PMF.map_comp (List.findSome? id) _ (Option.getD · 0)).symm

theorem dist_kleinZ [Reals] : (kleinZ G t sq p).Dist .fair (kleinZLaw G t sq p) := .step_bind (dist_kleinFrom G t sq p)

variable {G t sq p}

private theorem sure_drawKept [Reals] {ans} (i w) : (drawKept t p (ortho G sq) i w).Sure ans
    (AtCenter G t (fun l => hOf k p * sqrtUp (sqAt G sq l)) i w) :=
  sure_drawAt ((sure_integer (one_le_hOf _ _)).bind fun _ near => .pure ⟨rfl, near⟩)

/-- On every run that accepts a vector, `|z_i - ĉ_i| ≤ h s̄_i`. -/
theorem sure_kleinFrom [Reals] {ans} : (kleinFrom t p (ortho G sq)).Sure ans fun z =>
    z = 0 ∨ ∀ i, |z i - ctr G t z i| ≤ hOf k p * sqrtUp (sqAt G sq i) := by
  have accepted : (iteration t p (ortho G sq)).Sure ans fun o =>
      ∀ z ∈ o, ∀ i, |z i - ctr G t z i| ≤ hOf k p * sqrtUp (sqAt G sq i) := by
    rintro _ ⟨w, o, _ | _, -, _, -, rfl⟩ _ ⟨⟩
    exact fun i => (sure_pass sure_drawKept later_atCenter w o i).2
  refine (Sure.collect fun _ _ => accepted).bind fun l ⟨_, all⟩ => .pure ?_
  cases first : l.findSome? id with
  | none => exact .inl rfl
  | some z =>
    obtain ⟨_, mem, rfl⟩ := List.exists_of_findSome?_eq_some first
    obtain ⟨c, hc, e⟩ := List.getElem_of_mem mem
    exact .inr (all c hc z e)

theorem cut_eq (q t : ℚ) (h : ℕ) : cut q t h = thetaCut q t h := by
  simp only [cut, thetaCut, intThetaTerm]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  exact if_congr (by norm_cast) rfl rfl

/-- The errors of the approximate choices in `5 (p + 3)` iterations. -/
private theorem errors_le {L : ℕ} (hp : 8 ≤ p) (hL : L = p + k.size) : (5 * (p + 3) : ℝ) * (k * (10 * 2⁻¹ ^ (3 * L)) +
    (2⁻¹ ^ (5 * L) + k * (8 * 2⁻¹ ^ (4 * L)) + 2⁻¹ ^ (5 * L))) ≤ 2⁻¹ ^ p / 2 := by
  have omitted : (2⁻¹ : ℝ) ^ (4 * L) ≤ 2⁻¹ ^ (3 * L) := by logs
  have rounded : (2⁻¹ : ℝ) ^ (5 * L) ≤ 2⁻¹ ^ (3 * L) := by logs
  have total : 180 * (p + 3) * (k + 1) * (2⁻¹ : ℝ) ^ (3 * L) ≤ 2⁻¹ ^ p := by
    logs [(k.lt_size_self : k + 1 ≤ 2 ^ k.size), 180 * (p + 3) ≤ 2 ^ (2 * p)]
  grw [omitted, rounded, ← total]
  logs

/-- P02 Lemma A.2 (a) in coordinates. -/
theorem tv_kleinZLaw [Reals] (hG : G.PosDef) (h0 : 0 < sq) (hs : ∀ i, log (2 * k + 4) / π ≤ sqAt G sq i) (hp : 8 ≤ p) :
    (kleinZLaw G t sq p).totalVariation (gaussianLaw fun z : Fin k → ℤ => (quad G fun j => t j + z j : ℚ) / (sq : ℝ)) ≤
      2⁻¹ ^ p := by
  have split := splits_rat (t := t) hG h0
  obtain ⟨a, ha, key⟩ := split.exists_accept hs
  have fail := (tv_firstOf (keep_mem split.pos) key (5 * (p + 3)) 0).trans
    (Klein.one_sub_pow_le ha _)
  set L := p + k.size with hL
  have near z : |app _ (h := Reals.accept (sqAt G sq) (ctr G t z) (hOf k p)) (5 * L) -
      keep (fun i => √(sqAt G sq i : ℚ)) (fun z i => (ctr G t z i : ℚ)) z| ≤
      2⁻¹ ^ (5 * L) + k * (8 * 2⁻¹ ^ (4 * L)) := by
    refine (abs_sub_le ..).trans (add_le_add (app_spec _ (h := Reals.accept ..) _) ?_)
    simp only [accept, cut_eq, Rat.cast_zero]
    exact (abs_cut_sub_keep_le (c := fun z i => (ctr G t z i : ℚ)) hs z _).trans (by grw [exp_hOf_le hp])
  have draws := tv_firstOf_attempt
    (tv_inTurn (fun i z => tv_integerLaw (c := ctr G t z i) i.pos (hs i) hp) (List.finRange k).reverse)
    (fun z => tv_bernApx (keep_mem split.pos z) (near z) (5 * L)) (5 * (p + 3)) 0
  refine (PMF.tv_triangle ..).trans ((add_le_add draws fail).trans ?_)
  simp only [List.length_reverse, List.length_finRange]
  push_cast
  rw [pow_add _ p 3]
  linarith [errors_le hp hL, pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) p]

/-! ### Running time -/

variable {Γ : Ctx} {k h p : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℚ} {t : ∀ i, Fin (k i) → ℚ}
  {sq : Γ.ι → ℚ}

theorem polyA_cut {q t : Γ.ι → ℚ} (hq : Poly Γ q) (ht : Poly Γ t) (hh : PolyU Γ h) (h0 : ∀ i, 0 ≤ q i) :
    PolyA Γ fun i => app (cut (q i) (t i) (h i)) := by
  refine PolyA.one.add ((PolyA.ofNat 2).mul (.sum (by poly) (.ite (by poly) (.mul (.exp_of_nonpos (by poly)
    fun i => ?_) (by poly)) .zero)))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 pi_pos.le) (by have := h0 i.1.1; positivity)

private theorem polyA_accept_of {q c : ∀ i, Fin (k i) → ℚ} (hq : Poly Γ q) (hc : Poly Γ c) (hh : PolyU Γ h)
    (h0 : ∀ i, 0 ≤ q i) : PolyA Γ fun i => app (accept (q i) (c i) (h i)) := by
  have width {P} : Poly (Γ.ext (fun i => Fin (k i)) P) fun p => q p.1 p.2.1 := hq.weaken.app .var
  have one {P} (p : (Γ.ext (fun i => Fin (k i)) P).ι) : 1 ≤ cut (q p.1 p.2.1) 0 (h p.1) := by
    rw [cut_eq, Rat.cast_zero]; exact (abs_thetaCut_le _ 0 _).2
  have centered {P} := polyA_cut (width (P := P)) (.const 0) hh.weaken fun _ => h0 ..
  exact .prod (.finset_univ hq.enum_of_fun) ((polyA_cut width (hc.weaken.app .var) hh.weaken
    fun _ => h0 ..).div (centered.inv (fun p => (one_pos.trans_le (one p)).ne')
      (PLog.of_one_le centered fun p => (one p).trans (le_abs_self _))))

/-- The widths and the centers are computed once, not for each factor. -/
theorem polyA_accept {q c : ∀ i, Fin (k i) → ℚ} (hq : Poly Γ q) (hc : Poly Γ c) (hh : PolyU Γ h) (h0 : ∀ i, 0 ≤ q i) :
    PolyA Γ fun i => app (accept (q i) (c i) (h i)) :=
  (hq.mk hc).weaken.share fun both =>
    (polyA_accept_of both.fst both.snd hh.weaken.weaken fun _ => h0 _).at Poly.var.weaken

variable (hk : PolyU Γ k) (hG : Poly Γ G) (ht : Poly Γ t) (hs : Poly Γ sq) (pd : ∀ i, (G i).PosDef)
include hk hG ht hs pd

omit hG ht hs pd in
/-- The radii `h s̄_i`. -/
private theorem poly_radius (hp : PolyU Γ p) (hg : Poly Γ fun i => ortho (G i) (sq i)) :
    Poly Γ fun i l => (hOf (k i) (p i) * sqrtUp (sqAt (G i) (sq i) l) : ℚ) :=
  have hq : Poly (Γ.all fun i => Fin (k i)) fun p => sqAt (G p.1) (sq p.1) p.2.1 := hg.fst.weaken.app .var
  .lam (.fin hk) (by poly)

omit hk hG ht hs pd in
private theorem half_le_radius (k p : ℕ) (q : ℚ) : (1 / 2 : ℚ) ≤ hOf k p * sqrtUp q :=
  have : 1 ≤ hOf k p * sqrtUp q := Nat.mul_pos (one_le_hOf _ _) (sqrtUp_pos _)
  one_half_lt_one.le.trans (mod_cast this)

omit hs in
theorem swift_pass (hp : PolyU Γ p) (hg : Poly Γ fun i => ortho (G i) (sq i)) :
    Brisk Γ (fun _ => ⊤) fun i => pass (drawAt
      (integer · · (hOf (k i) (p i)) (repsOf (k i) (p i)) (placesOf (k i) (p i))) (ortho (G i) (sq i)) (t i)) :=
  brisk_pass_drawAt hG (fun i => gsSq_ne_zero (pd i)) hk ht (poly_radius hk hp hg) pd (fun _ _ => half_le_radius ..)
    (fun i l c => sure_integer (one_le_hOf _ _)) (fun o _ _ hc hq =>
      have rank := hk.le o
      have places := hp.le o
      swift_integer hq hc (by poly) (by poly) (by poly)) hg

theorem swift_drawAll (hp : PolyU Γ p) : Brisk Γ (fun _ => ⊤) fun i => drawAll (G i) (t i) (sq i) (p i) :=
  .step_share (poly_ortho hG (fun i => gsSq_ne_zero (pd i)) hs)
    (swift_pass hk.weaken hG.weaken ht.weaken (fun _ => pd _) hp.weaken)

omit hs in
private theorem swift_iteration (h0 : ∀ i, 0 ≤ sq i) (hp : PolyU Γ p) (hg : Poly Γ fun i => ortho (G i) (sq i))
    (reach : PolyU Γ fun i => hOf (k i) (p i)) (reps : PolyU Γ fun i => repsOf (k i) (p i)) :
    Brisk Γ (fun _ => ⊤) fun i => iteration (t i) (p i) (ortho (G i) (sq i)) := by
  have ne i := gsSq_ne_zero (pd i)
  have drawn : Brisk Γ (fun _ => ⊤) fun i => pass (drawKept (t i) (p i) (ortho (G i) (sq i))) :=
    brisk_pass hk (fun _ => later_atCenter) (fun _ => sure_drawKept)
      (small_centered hG ne hk ht (poly_radius hk hp hg) pd fun _ _ => half_le_radius ..)
      (brisk_drawAt hG.weaken (fun _ => ne _) hg.weaken ht.weaken (poly_ints Poly.var.snd) Poly.var.fst
        fun width center => (swift_integer width center reach.toPoly.weaken⁺ reps.weaken⁺ (by poly)).bind
          (.pure (Poly.var.mk center.weaken)))
  have chance : Poly (Γ.all fun i => WithCenters (k i)) fun q => app (accept (sqAt (G q.1) (sq q.1))
      q.2.1.ctrs (hOf (k q.1) (p q.1))) (placesOf (k q.1) (p q.1)) :=
    (poly_ctrs .var).share fun centers => (polyA_accept hg.fst.weaken.weaken centers
      reach.weaken.weaken fun _ l => div_nonneg (h0 _) (gsSq_pos (pd _) l).le).at (by poly)
  exact drawn.bind ((swift_bern (chance.le Ctx.Le.refl.all) (by poly)).bind (.step _ (by poly [poly_ints])))

omit hs in
/-- The iterations read `G`, `t` and the numbers `hg`; the caller keeps them. -/
theorem swift_kleinFrom (h0 : ∀ i, 0 ≤ sq i) (hp : PolyU Γ p) (hg : Poly Γ fun i => ortho (G i) (sq i)) :
    Brisk Γ (fun _ => ⊤) fun i => kleinFrom (t i) (p i) (ortho (G i) (sq i)) := by
  have reach : Poly Γ fun i => UnaryNumber.mk (hOf (k i) (p i)) := polyU_hOf hk.toPoly hp
  have reps : Poly Γ fun i => UnaryNumber.mk (repsOf (k i) (p i)) := repsOf.polyU hk.toPoly hp
  exact (Feas.collect_unary (by poly) (swift_iteration hk hG ht pd h0 hp hg reach reps).weaken).bind (.pure (by poly))

end Klein

/-! ## Sampling with random bits (P02 Lemma A.2) -/

open P02 Euclid MeasureTheory

variable {m : ℕ}

theorem normSq_vecMul (B : List (QVec m)) (x : Fin B.length → ℚ) : P02.normSq (x ᵥ* rowsOf B) = quad (gramL B) x := by
  rw [P02.normSq, quad_apply, gramL, Common.colGram, ← mulVec_mulVec, mulVec_transpose (rowsOf B), dotProduct_mulVec,
    transpose_transpose]

theorem map_exact {B : List (QVec m)} (h : Indep B) {s : ℝ} (hs : 0 < s) (c : QVec m) :
    (exact B s c).map toSpace = QL.cosetLaw (latL B) s (toSpace c) := by
  have point (z : Fin B.length → ℤ) :
      toSpace (c + (fun i => (z i : ℚ)) ᵥ* rowsOf B) = toSpace c + ∑ i, (z i : ℝ) • fam B i := by
    simp [map_add toSpace, vecR_vecMul]
  rw [exact, PMF.map_comp]
  simpa only [Function.comp_def, point] using! map_gaussianLaw h hs (toSpace c)

theorem mem_support_exact {B : List (QVec m)} (h : Indep B) {s : ℝ} (hs : 0 < s) {c x : QVec m} :
    x ∈ (exact B s c).support ↔ x - c ∈ listSpan ℤ B := by
  rw [mem_spanZ, map_sub toSpace, ← mem_support_cosetLaw h.isBasis.isLat hs, ← map_exact h hs,
    PMF.mem_support_map_iff]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, e⟩ => toSpace_injective e ▸ hy⟩

/-- The distribution of the output of `klein`. -/
@[expose] noncomputable def kleinLaw [Reals] (B : List (QVec m)) (sq : ℚ) (c : QVec m) (p : ℕ) : PMF (QVec m) :=
  (kleinZLaw (gramL B) (coords B c) sq p).map fun z => c + (fun i => (z i : ℚ)) ᵥ* rowsOf B

/-- The hypotheses of P02 Lemma A.2 (a); `s² ≥ ‖B̃‖² ln(2k + 4) / π`. -/
structure KleinOk (B : List (QVec m)) (sq : ℚ) (c : QVec m) : Prop where
  indep : Indep B
  mem : c ∈ listSpan ℚ B
  pos : 0 < sq
  le : maxGramSchmidtNorm (fam B) * √(log (2 * B.length + 4) / π) ≤ √sq

variable {B : List (QVec m)} {sq : ℚ} {c : QVec m} {p : ℕ}

theorem log_div_pi_le_logb {n : ℕ} (hn : 2 ≤ n) : log (2 * n + 4) / π ≤ logb 2 n := by logs [2 * n + 4 ≤ n ^ 3]

theorem out_prepared {S : Interface} {ans : AllowedAnswers S} {α : Type} {rest : _ → _ → Alg S α} {y} :
    (prepared B sq c rest).Out ans y ↔ (rest (coords B c) (ortho (gramL B) sq)).Out ans y :=
  out_step_bind.trans (out_step_bind.trans out_step_bind)

theorem dist_kleinOn [Reals] (B : List (QVec m)) (sq : ℚ) (c : QVec m) (p : ℕ) :
    (kleinOn B (coords B c) p (ortho (gramL B) sq) c).Dist .fair (kleinLaw B sq c p) :=
  (dist_kleinFrom _ _ _ _).map_step _

theorem dist_klein [Reals] (B : List (QVec m)) (sq : ℚ) (c : QVec m) (p : ℕ) :
    (klein B sq c p).Dist .fair (kleinLaw B sq c p) := dist_kleinOn B sq c p

theorem vecMul_mem_spanZ (B : List (QVec m)) (z : Fin B.length → ℤ) : (fun i => (z i : ℚ)) ᵥ* rowsOf B ∈ listSpan ℤ B :=
  mem_spanZ_iff.2 ⟨z, rfl⟩

/-- Every output lies in `Λ + c`. -/
theorem sure_kleinOn [Reals] {ans t g} : (kleinOn B t p g c).Sure ans fun y => y - c ∈ listSpan ℤ B := by
  rintro _ ⟨z, -, _, -, rfl⟩
  exact add_sub_cancel_left c _ ▸ vecMul_mem_spanZ B z

theorem sure_klein [Reals] {ans} : (klein B sq c p).Sure ans fun y => y - c ∈ listSpan ℤ B :=
  fun y out => sure_kleinOn y (out_prepared.1 out)

theorem normSq_point (h : Indep B) (hc : c ∈ listSpan ℚ B) (z : Fin B.length → ℤ) :
    P02.normSq (c + (fun i => (z i : ℚ)) ᵥ* rowsOf B) = quad (gramL B) fun j => coords B c j + z j := by
  rw [← normSq_vecMul]
  nth_rw 1 [← h.coords_vecMul hc]
  rw [← add_vecMul]
  rfl

theorem sqrt_sqAt (h : Indep B) (i) : √(sqAt (gramL B) sq i : ℚ) = √sq / ‖gramSchmidt ℝ (fam B) i‖ := by
  rw [sqAt, Rat.cast_div, h.isGram.gsSq_eq, sqrt_div' _ (sq_nonneg _), sqrt_sq (norm_nonneg _)]

/-- On every run the output is `c` or has norm at most `h √k (s + ‖B̃‖)`. -/
theorem sure_klein_norm {ans} (h : Indep B) (hc : c ∈ listSpan ℚ B) : (klein B sq c p).Sure ans fun y =>
    y = c ∨ ‖toSpace y‖ ≤ hOf B.length p * √B.length * (√sq + maxGramSchmidtNorm (fam B)) := by
  intro y out
  obtain ⟨z, o, _, -, rfl⟩ := out_prepared.1 out
  refine (sure_kleinFrom z o).imp (fun e => by simp [e, ← Pi.zero_def]) fun hz => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_vecR_sq, normSq_point h hc,
    quad_eq_sum_ctr h.posDef, mul_pow, mul_pow,
    sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  refine (Finset.sum_le_card_nsmul _ _ (hOf B.length p ^ 2 * (√sq + maxGramSchmidtNorm (fam B)) ^ 2) fun i _ =>
    ?_).trans_eq
    (by simp; ring)
  have pos : 0 < ‖gramSchmidt ℝ (fam B) i‖ := norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i h)
  have near : |(z i : ℝ) - ctr (gramL B) (coords B c) z i| ≤
      hOf B.length p * (√sq / ‖gramSchmidt ℝ (fam B) i‖ + 1) :=
    le_trans (by exact_mod_cast hz i)
      (mul_le_mul_of_nonneg_left (sqrt_sqAt h i ▸ (sqrtUp_bounds _).2) (Nat.cast_nonneg _))
  have component : ‖gramSchmidt ℝ (fam B) i‖ * |(z i : ℝ) - ctr (gramL B) (coords B c) z i| ≤
      hOf B.length p * (√sq + maxGramSchmidtNorm (fam B)) :=
    calc _ ≤ ‖gramSchmidt ℝ (fam B) i‖ * (hOf B.length p * (√sq / ‖gramSchmidt ℝ (fam B) i‖ + 1)) := by gcongr
      _ = hOf B.length p * (√sq + ‖gramSchmidt ℝ (fam B) i‖) := by field_simp
      _ ≤ _ := by grw [norm_gramSchmidtVector_le_maxGramSchmidtNorm]
  rw [h.isGram.gsSq_eq, ← sq_abs (_ - _), ← mul_pow, ← mul_pow]
  gcongr

theorem KleinOk.le_sqAt (h : KleinOk B sq c) (i) : log (2 * B.length + 4) / π ≤ sqAt (gramL B) sq i := by
  have n0 : 0 < ‖gramSchmidt ℝ (fam B) i‖ := norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i h.indep)
  have q0 : (0 : ℝ) ≤ sqAt (gramL B) sq i := by exact_mod_cast (div_pos h.pos (gsSq_pos h.indep.posDef i)).le
  rw [← sqrt_le_sqrt_iff q0, sqrt_sqAt h.indep, le_div_iff₀' n0]
  exact le_trans (by gcongr; exact norm_gramSchmidtVector_le_maxGramSchmidtNorm _ i) h.le

/-- With `‖B̃‖ ≤ s / 0.7`: the output is `c` or has norm at most `3 h √k s`. -/
theorem KleinOk.sure_norm {ans} (h : KleinOk B sq c) : (klein B sq c p).Sure ans fun y =>
    y = c ∨ ‖toSpace y‖ ≤ 3 * hOf B.length p * √B.length * √sq := by
  refine (sure_klein_norm h.indep h.mem).mono fun y hy => hy.imp_right fun hy => hy.trans ?_
  have : maxGramSchmidtNorm (fam B) ≤ 2 * √sq := maxGramSchmidtNorm_le (by positivity) fun i => by
    have pos : 0 < ‖gramSchmidt ℝ (fam B) i‖ := norm_pos_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i h.indep)
    have wide : 0.7 ≤ √(sqAt (gramL B) sq i : ℚ) := le_sqrt_of_sq_le (by linarith [le_of_log_le i.pos (h.le_sqAt i)])
    rw [sqrt_sqAt h.indep, le_div_iff₀ pos] at wide
    linarith
  logs

theorem tv_kleinLaw [Reals] (h : KleinOk B sq c) (hp : 8 ≤ p) :
    (kleinLaw B sq c p).totalVariation (exact B √sq c) ≤ 2⁻¹ ^ p := by
  refine (PMF.tv_map_le ..).trans (le_of_eq_of_le ?_ (tv_kleinZLaw (t := coords B c) h.indep.posDef h.pos h.le_sqAt hp))
  simp only [norm_vecR_sq, normSq_point h.indep h.mem, sq_sqrt (Rat.cast_nonneg.2 h.pos.le)]

section
variable {Γ : Ctx} {m p : Γ.ι → ℕ} {B : ∀ i, List (QVec (m i))} {sq : Γ.ι → ℚ} {c : ∀ i, QVec (m i)}

/-- The outputs are short vectors of the lattice that `B` and `c` generate. -/
private theorem small_klein (hm : PolyU Γ m) (hB : Poly Γ B) (hs : Poly Γ sq) (hc : Poly Γ c) (hp : PolyU Γ p)
    (h : ∀ i, KleinOk (B i) (sq i) (c i)) :
    Small Γ (fun i => QVec (m i)) fun i => (klein (B i) (sq i) (c i) (p i)).Out ⊤ := by
  have bound : Poly Γ fun i => (3 * hOf (B i).length (p i) : ℚ) ^ 2 * (B i).length * sq i := by poly
  refine (hc.small.or (small_short hm (hc.cons hB) bound)).mono fun i y out => ?_
  refine ((h i).sure_norm y out).imp_right fun short => ⟨?_, ?_⟩
  · rw [← sub_add_cancel y (c i)]
    exact add_mem (Submodule.span_mono (fun _ => .tail _) (sure_klein y out)) (Submodule.subset_span (.head _))
  · rw [← Rat.cast_le (K := ℝ), ← norm_vecR_sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) short 2).trans_eq ?_
    rw [mul_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Rat.cast_nonneg.2 (h i).pos.le)]
    push_cast
    rfl

/-- The Gram matrix is formed once; the draws read the records. The coefficients of the center are computed from it. -/
theorem brisk_prepared {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {rest : ∀ i, (Fin (B i).length → ℚ) → Ortho (B i).length → Alg coinSig (β i)} (hm : PolyU Γ m) (hB : Poly Γ B)
    (hs : Poly Γ sq) (hc : Poly Γ c) (indep : ∀ i, Indep (B i)) (members : PolyEnum Γ fun i => Fin (B i).length)
    (hk : ∀ {Δ : Ctx} {φ}, Δ.Le Γ φ → Poly Δ (fun p => gramL (B (φ p))) → Poly Δ (fun p => coords (B (φ p)) (c (φ p))) →
      Poly Δ (fun p => ortho (gramL (B (φ p))) (sq (φ p))) → Brisk Δ (fun _ => ⊤)
        fun p => rest (φ p) (coords (B (φ p)) (c (φ p))) (ortho (gramL (B (φ p))) (sq (φ p)))) :
    Brisk Γ (fun _ => ⊤) fun i => prepared (B i) (sq i) (c i) (rest i) :=
  .step_share (poly_gramL hB members) fun gram => .step_share (Common.poly_coords_of_dual members.un.bd.weaken
    (poly_dualRows_of_gram hm.weaken hB.weaken gram members.weaken) hc.weaken) fun coefficients =>
    .step_share (poly_ortho gram.weaken (fun _ => gsSq_ne_zero (indep _).posDef) hs.weaken.weaken) fun numbers =>
      hk Ctx.Le.refl.ext.ext.ext gram.weaken.weaken coefficients.weaken numbers

/-- The sampler on data that the caller keeps. -/
theorem swift_kleinOn (hm : PolyU Γ m) (hB : Poly Γ B) (hs : Poly Γ sq) (hc : Poly Γ c) (hp : PolyU Γ p)
    (h : ∀ i, KleinOk (B i) (sq i) (c i)) (hG : Poly Γ fun i => gramL (B i)) (ht : Poly Γ fun i => coords (B i) (c i))
    (hg : Poly Γ fun i => ortho (gramL (B i)) (sq i)) : Brisk Γ (fun _ => ⊤) fun i =>
      kleinOn (B i) (coords (B i) (c i)) (p i) (ortho (gramL (B i)) (sq i)) (c i) :=
  .resize ((swift_kleinFrom (polyU_dim ht) hG ht (fun i => (h i).indep.posDef) (fun i => (h i).pos.le) hp hg).bind
    (.step _ (by poly))) ((small_klein hm hB hs hc hp h).mono fun i _ =>
      (out_prepared (rest := (kleinOn (B i) · (p i) · (c i)))).2)

theorem swift_klein' (hm : PolyU Γ m) (hB : Poly Γ B) (hs : Poly Γ sq) (hc : Poly Γ c) (hp : PolyU Γ p)
    (h : ∀ i, KleinOk (B i) (sq i) (c i)) : Brisk Γ (fun _ => ⊤) fun i => klein (B i) (sq i) (c i) (p i) := by
  have indep i := (h i).indep
  exact brisk_prepared hm hB hs hc indep (enum_members hm hB indep) fun o =>
    swift_kleinOn (hm.le o) (hB.le o) (hs.le o) (hc.le o) (hp.le o) fun _ => h _

end

/-! ### A signature of exact draws -/

@[instance_reducible] instance : InterfaceCode (drawSig m) :=
  @instInterfaceCodeAdd _ _ ⟨enc, fun _ => inferInstanceAs (Enc ℕ)⟩ ⟨enc, fun _ => inferInstanceAs (Enc (QVec m))⟩

/-- The distributions of the algorithms with random bits. -/
@[expose] noncomputable def samplerLaw (p : ℕ) : ∀ q : (drawSig m).Query, PMF ((drawSig m).Answer q)
  | .inl a => unifApx a p
  | .inr q => kleinLaw q.1 q.2.1 q.2.2 p

/-- The draws for which the algorithms are accurate. -/
@[expose] def DrawOk : (drawSig m).Query → Prop
  | .inl a => 1 ≤ a
  | .inr q => KleinOk q.1 q.2.1 q.2.2

/-- What holds of every exact or approximate sample. -/
@[expose] def drawAns : AllowedAnswers (drawSig m)
  | .inl a => fun x : ℕ => 1 ≤ a → x < a
  | .inr q => fun y : QVec m => Indep q.1 → y - q.2.2 ∈ listSpan ℤ q.1

theorem dist_sampler (p : ℕ) : ∀ q : (drawSig m).Query, (sampler p q).Dist .fair (samplerLaw p q)
  | .inl a => dist_unif a p
  | .inr q => dist_klein q.1 q.2.1 q.2.2 p

theorem sure_sampler {ans} (p : ℕ) : ∀ q : (drawSig m).Query, (sampler p q).Sure ans (drawAns q)
  | .inl _ => fun x o h => sure_unif h x o
  | .inr q => fun y o _ => sure_klein (sq := q.2.1) (p := p) y o

theorem tv_samplerLaw (hp : 8 ≤ p) :
    ∀ q : (drawSig m).Query, DrawOk q → (samplerLaw p q).totalVariation (exactLaw q) ≤ 2⁻¹ ^ p
  | .inl _, h => tv_unifApx h p
  | .inr _, h => tv_kleinLaw h hp

theorem event_sampler (p : ℕ) (q : (drawSig m).Query) : (sampler p q).Event := by
  cases q <;> trivial

theorem swift_sampler {Γ : Ctx} {m p : Γ.ι → ℕ} (hm : PolyU Γ m) (hp : PolyU Γ p)
    {ok : ∀ i, (drawSig (m i)).Query → Prop} (h : ∀ i q, ok i q → DrawOk q) :
    Brisk (Γ.query (fun i => drawSig (m i)) ok) (fun _ => ⊤) fun x => sampler (p x.1) x.2.1 := by
  have h₁ : Brisk (Γ.ext (fun _ => ℕ) fun i a => ok i (.inl a)) (fun _ => ⊤) fun x => unif x.2.1 (p x.1) :=
    swift_unif .var hp.weaken
  have h₂ : Brisk (Γ.ext (fun i => List (QVec (m i)) × ℚ × QVec (m i)) fun i q => ok i (.inr q)) (fun _ => ⊤)
      fun x => klein x.2.1.1 x.2.1.2.1 x.2.1.2.2 (p x.1) :=
    swift_klein' hm.weaken Poly.var.fst Poly.var.snd.fst Poly.var.snd.snd hp.weaken fun x => h _ (.inr x.2.1) x.2.2
  exact @Feas.query_add Γ (fun _ => ⟨ℕ, fun _ => ℕ⟩)
    (fun i => ⟨List (QVec (m i)) × ℚ × QVec (m i), fun _ => QVec (m i)⟩)
      (fun _ => coinSig) (fun _ => ⟨enc, fun _ => inferInstanceAs (Enc ℕ)⟩)
    (fun i => ⟨enc, fun _ => inferInstanceAs (Enc (QVec (m i)))⟩) _ (fun _ => ⊤) _ _ ok
    (fun i q => sampler (p i) q) h₁ h₂

end QL.Draw
