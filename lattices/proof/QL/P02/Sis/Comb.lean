/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Sis.Core
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Law.Image
import QL.P02.Trial.Swap
import QL.Algo.Draw.Lattice.Bits
import QL.Lattice.Smoothing.Closure
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Gauss.Law.Quotient

/-! # Paper 2, Section 11.1: inputs formed from samples, combining procedures, Algorithm 11.4, Proposition 11.5

`𝕋_q^n` is identified with `ℤ_q^n` by division by `q`. The index set is `Fin m`. The output `ζ` of a combining
procedure is held by the integers `c_l = ζ_l / r_l`. -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory Matrix
open scoped Pointwise

variable {n m : ℕ} {Z Tr : Type}

/-! ## Coefficients of samples on `q⁻¹ M` and their cosets modulo `M` -/

section
variable {B : List (QVec n)} {x y : QVec n}

theorem mem_spanZ_map_smul {c : ℚ} (hc : c ≠ 0) : x ∈ listSpan ℤ (B.map fun v => c⁻¹ • v) ↔ c • x ∈ listSpan ℤ B := by
  simp [mem_spanZ, latL_scale, mem_smul_iff, hc, toSpace_smul]

theorem coords_add (B : List (QVec n)) (x y : QVec n) : coords B (x + y) = coords B x + coords B y := by
  simp only [coords, Common.coords, mulVec_add]

theorem coords_sub (B : List (QVec n)) (x y : QVec n) : coords B (x - y) = coords B x - coords B y := by
  simp only [coords, Common.coords, mulVec_sub]

theorem coords_smul (B : List (QVec n)) (c : ℚ) (x : QVec n) : coords B (c • x) = c • coords B x := by
  simp only [coords, Common.coords, mulVec_smul]

theorem coords_sum {ι : Type} (B : List (QVec n)) (s : Finset ι) (x : ι → QVec n) :
    coords B (∑ i ∈ s, x i) = ∑ i ∈ s, coords B (x i) := by
  simp only [coords, Common.coords, mulVec_sum]

theorem vecMul_rowsOf_mem (B : List (QVec n)) (t : Fin B.length → ℚ) : t ᵥ* rowsOf B ∈ listSpan ℚ B := by
  rw [vecMul_eq_sum]
  exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span (List.getElem_mem _))

theorem Indep.trace_projL (h : Indep B) : (projL B).trace = B.length := by
  have rows : LinearIndependent ℚ (rowsOf B).row := indep_iff_rat.1 h
  rw [projL, listSpan, ← range_rowsOf, projOf_span_of_linearIndependent rows, rowProj, trace_mul_comm,
    ← Matrix.mul_assoc, mul_nonsing_inv _ (Matrix.det_mul_transpose_ne_zero.2 rows).isUnit, trace_one, Fintype.card_fin]

/-- The coefficients of a vector of `q⁻¹ M`, multiplied by `q`, are integers. -/
theorem Indep.exists_coords (h : Indep B) {q : ℕ} (hq : q ≠ 0) (hy : y ∈ listSpan ℤ (B.map fun v => (q : ℚ)⁻¹ • v)) :
    y ∈ listSpan ℚ B ∧ ∀ i, ((q * coords B y i).num : ℚ) = q * coords B y i := by
  have q_ne : (q : ℚ) ≠ 0 := mod_cast hq
  rw [mem_spanZ_map_smul q_ne] at hy
  have mem : (q : ℚ) • y ∈ listSpan ℚ B := spanZ_le_spanQ hy
  refine ⟨by simpa [smul_smul, q_ne] using smul_mem _ (q : ℚ)⁻¹ mem, fun i => ?_⟩
  obtain ⟨z, integral⟩ := (h.coords_int mem).1 hy i
  rw [coords_smul, Pi.smul_apply, smul_eq_mul] at integral
  rw [integral, Rat.num_intCast]

variable {q : ℕ} [NeZero q] {σ e : ℝ} (h : Indep B) (hσ : 0 < σ)

/-- The coset of `y ∈ q⁻¹ M` modulo `M`: `q` times its coefficients, modulo `q`. -/
private noncomputable def residue (q : ℕ) (B : List (QVec n)) (y : QVec n) (i : Fin B.length) : ZMod q :=
  (q * coords B y i).num

/-- The vector with the coefficients `t_i / q`. -/
private def cosetRep (B : List (QVec n)) (t : Fin B.length → ZMod q) : QVec n :=
  (fun i => ((t i).val : ℚ) / q) ᵥ* rowsOf B

include h

private theorem residue_eq_iff (hy : y ∈ listSpan ℤ (B.map fun v => (q : ℚ)⁻¹ • v)) (t : Fin B.length → ZMod q) :
    residue q B y = t ↔ y - cosetRep B t ∈ listSpan ℤ B := by
  have q_ne : (q : ℚ) ≠ 0 := mod_cast NeZero.ne q
  obtain ⟨mem, integral⟩ := h.exists_coords (NeZero.ne q) hy
  rw [funext_iff, cosetRep, h.coords_int (sub_mem mem (vecMul_rowsOf_mem B _)), coords_sub, h.coords_eq]
  refine forall_congr' fun i => ?_
  rw [eq_comm, ← ZMod.natCast_zmod_val (t i), ← Int.cast_natCast, residue, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine exists_congr fun z => ?_
  rw [Pi.sub_apply, ← mul_right_inj' q_ne, mul_sub, mul_div_cancel₀ _ q_ne, ← Int.cast_inj (α := ℚ), Int.cast_sub,
    integral i]
  simp

include hσ

private theorem pr_residue_eq (t : Fin B.length → ZMod q) :
    (Draw.exact (B.map fun v => (q : ℚ)⁻¹ • v) σ 0).prob {y | residue q B y = t} =
      rhoCoset σ (latL B) (toSpace (cosetRep B t)) / rhoCoset σ (latL (B.map fun v => (q : ℚ)⁻¹ • v)) 0 := by
  have q_ne : (q : ℚ) ≠ 0 := mod_cast NeZero.ne q
  have fine : Indep (B.map fun v => (q : ℚ)⁻¹ • v) := h.scale (inv_ne_zero q_ne)
  have le : latL B ≤ latL (B.map fun v => (q : ℚ)⁻¹ • v) := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := exists_of_mem_latL hv
    rw [← mem_spanZ, mem_spanZ_map_smul q_ne, Nat.cast_smul_eq_nsmul]
    exact nsmul_mem hx _
  have rep_mem : cosetRep B t ∈ listSpan ℤ (B.map fun v => (q : ℚ)⁻¹ • v) := by
    rw [mem_spanZ_map_smul q_ne, cosetRep, h.coords_int (smul_mem _ _ (vecMul_rowsOf_mem B _))]
    refine fun i => ⟨(t i).val, ?_⟩
    rw [coords_smul, h.coords_eq]
    simp [mul_div_cancel₀ _ q_ne]
  rw [← pr_cosetLaw_coset fine.isLat hσ le (by simpa using mem_spanZ.1 rep_mem), ← map_zero toSpace,
    ← Draw.map_exact fine hσ, PMF.pr_map]
  refine PMF.pr_congr_support fun y hy => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← map_sub toSpace, ← mem_spanZ]
  exact residue_eq_iff h (sub_zero y ▸ (Draw.mem_support_exact fine hσ).1 hy) t

/-- Large widths, for one sample: the cosets of `M` in `q⁻¹ M` have nearly the same Gaussian mass. -/
theorem Indep.tv_formOne_le (he : 0 ≤ e) (smooth : flatness (latL B) σ ≤ e) :
    ((Draw.exact (B.map fun v => (q : ℚ)⁻¹ • v) σ 0).bind fun y =>
      (PMF.uniformOfFintype _).map (formOne (q := q) B y)).totalVariation
      (.uniformOfFintype _) ≤ 2 * e := by
  let head (a : Fin n → ZMod q) (i : Fin B.length) := a (i.castLE h.length_le)
  let tail (a : Fin n → ZMod q) (i : Fin (n - B.length)) := a ⟨B.length + i, by omega⟩
  have form (y w a) : formOne B y w = a ↔ residue q B y = head a ∧ w = tail a := by
    constructor
    · rintro rfl
      exact ⟨funext fun i => by simp [head, formOne, residue], funext fun i => by simp [tail, formOne]⟩
    · rintro ⟨first, rfl⟩
      funext i
      by_cases lt : i.1 < B.length
      · simpa [formOne, lt, head, residue] using congrFun first ⟨i, lt⟩
      · simp [formOne, lt, tail, Nat.add_sub_cancel' (not_lt.1 lt)]
  have product (a) : ((Draw.exact (B.map fun v => (q : ℚ)⁻¹ • v) σ 0).bind fun y =>
      (PMF.uniformOfFintype _).map (formOne B y)).real a =
        (Draw.exact (B.map fun v => (q : ℚ)⁻¹ • v) σ 0).prob {y | residue q B y = head a} *
          (Fintype.card (Fin (n - B.length) → ZMod q) : ℝ)⁻¹ := by
    rw [PMF.real_bind, PMF.pr_eq_tsum, ← tsum_mul_right]
    refine tsum_congr fun y => ?_
    beta_reduce
    rw [← PMF.pr_singleton _ a, PMF.pr_map]
    by_cases hy : residue q B y = head a <;> simp [Set.preimage, form, hy, PMF.pr_singleton, PMF.real]
  have fine : Indep (B.map fun v => (q : ℚ)⁻¹ • v) := h.scale (inv_ne_zero (mod_cast NeZero.ne q))
  have masses :=
    nearConst_rhoCoset_of_mem h.isLat hσ smooth (u := fun a => toSpace (cosetRep B (head a))) 0 fun a => by
    rw [sub_zero, sp_latL]
    exact mem_spanQ.1 (vecMul_rowsOf_mem B _)
  refine (masses.proportional_uniform (mul_pos (inv_pos.2 (rhoCoset_pos fine.isLat hσ 0))
    (inv_pos.2 (Nat.cast_pos.2 (Fintype.card_pos (α := Fin (n - B.length) → ZMod q))))) fun a => ?_).tv_le_two_mul he
  rw [product, pr_residue_eq h hσ, div_eq_mul_inv, mul_assoc, mul_comm]

end

variable {q : Fin m → ℕ} [∀ l, NeZero (q l)]

/-- Step 3, with the uniform elements and the transcript. -/
@[expose] noncomputable def combKernel (B : List (QVec n)) (K : Input n q → PMF Tr) (y : Fin m → QVec n) :
    PMF (Input (n - B.length) q × Tr) :=
  (uniformLaw (Input (n - B.length) q)).bind fun w => (K (formInput B y w)).map (w, ·)

variable {r : Fin m → ℚ} {h ϱ δ₀ ε C : ℝ} {b P η rs s : ℚ} {B : List (QVec n)} {K : Input n q → PMF Tr}
  {per : Tr → Fin m → Vec (Fin m)} {T : Bool × ℝ → ℝ} {y : Fin m → QVec n}

theorem exists_of_mem_combRun {τ} (hτ : τ ∈ (combRun B K y).support) : ∃ w, τ ∈ (K (formInput B y w)).support :=
  ((PMF.mem_support_bind_iff ..).1 hτ).imp fun _ => And.right

theorem mem_of_mem_combKernel {p} (hp : p ∈ (combKernel B K y).support) : p.2 ∈ (K (formInput B y p.1)).support := by
  obtain ⟨w, -, hw⟩ := (PMF.mem_support_bind_iff ..).1 hp
  obtain ⟨τ, hτ, rfl⟩ := (PMF.mem_support_map_iff ..).1 hw
  exact hτ

/-- The entries of a uniform input are independent. -/
theorem map_uniformLaw_input {β : Type} (f : ∀ l, (Fin n → ZMod (q l)) → β) :
    ((uniformLaw (Input n q)).map fun w l => f l (w l)) = .pi fun l => (uniformLaw _).map (f l) := by
  classical
  refine PMF.ext_real fun y => ?_
  rw [PMF.real_pi]
  simp only [← PMF.pr_singleton, PMF.pr_map]
  rw [show (fun (w : Input n q) l => f l (w l)) ⁻¹' {y} = Set.univ.pi fun l => f l ⁻¹' {y l} by ext; simp [funext_iff]]
  simp only [PMF.prob, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    Finset.prod_div_distrib, ← Nat.cast_prod, ← Fintype.card_pi]
  rw [Fintype.card_congr (Equiv.Set.univPi _)]

/-! ## A step 3 that depends on the samples only through the input `𝐚` -/

section
variable {comb : Z → (Fin m → QVec n) → QVec n} {nsq : Z → ℚ} {sig : Z → QMat n}
  (hn : (⟨q, r, comb, nsq, sig⟩ : Scheme n m Z).Numbers B h ε δ₀ b P η rs s)
include hn

omit [∀ l, NeZero (q l)] in
/-- Large widths: `M` is `r_l σ`-smooth. -/
private theorem flat_le {σ : ℝ} (hσ : sPlus η rs B s ≤ σ) (l) : flatness (latL B) (r l * σ) ≤ 2 * n * ε := by
  have hB : Indep B := hn.pair.indep
  have pos : 0 < r l * σ := mul_pos (hn.r_pos l) (hn.s_pos.trans_le (Scheme.Numbers.le_sPlus.trans hσ))
  have width_ge : integerSmoothing ε * maxGramSchmidtNorm (fam B) ≤ r l * σ :=
    calc _ ≤ η * maxGramSchmidtNorm (fam B) := mul_le_mul_of_nonneg_right hn.le_eta (maxGramSchmidtNorm_nonneg _)
      _ ≤ _ := by
        logs [(le_max_right ..).trans hσ, show rs ≤ r l from hn.rs_le l, maxGramSchmidtNorm_nonneg (fam B),
          hn.one_le_eta, hn.rs_pos]
  have smooth : IsSmooth ε (r l * σ) (latL B) :=
    hB.isBasis.isSmooth hn.eps_pos (hn.eps_small.trans_lt (by norm_num)) pos width_ge
  calc _ ≤ (1 + ε) ^ latticeRank (latL B) - 1 := (flatness_eq ..).trans_le (smooth.gaussianMass_dual_le pos hB.isLat)
    _ ≤ (1 + ε) ^ n - 1 := by gcongr; exacts [by linarith [hn.eps_pos], hB.rk_latL.trans_le hB.length_le]
    _ ≤ 2 * (n * ε) := one_add_pow_sub_one_le hn.eps_pos.le
        (by logs [hn.eps_le, hn.eps_pos, hn.delta_pos, hn.delta_le, hn.one_le])
    _ = _ := (mul_assoc ..).symm

/-- Large widths: the input is within statistical distance `4 n m ε` of a uniform one. -/
theorem tv_formInput_le {σ : ℝ} (hσ : sPlus η rs B s ≤ σ) :
    (((⟨q, r, comb, nsq, sig⟩ : Scheme n m Z).draw B σ).bind fun y =>
      (uniformLaw _).map (formInput B y)).totalVariation
      (uniformLaw (Input n q)) ≤ 4 * n * m * ε := by
  have hε : 0 < ε := hn.eps_pos
  have σ_pos : 0 < σ := hn.s_pos.trans_le (Scheme.Numbers.le_sPlus.trans hσ)
  let val (l) (a : Fin n → ZMod (q l)) (i) : ℕ := (a i).val
  have val_injective (l) : (val l).Injective := fun a a' e => funext fun i => ZMod.val_injective _ (congrFun e i)
  have columns (y) : ((uniformLaw (Input (n - B.length) q)).map (formInput B y)).map (fun a l => val l (a l)) =
      .pi fun l => (uniformLaw _).map fun w => val l (formOne B (y l) w) :=
    (PMF.map_comp ..).trans (map_uniformLaw_input fun l w => val l (formOne B (y l) w))
  rw [← PMF.tv_map_of_injective _ _ (g := fun a l => val l (a l))
    fun a a' e => funext fun l => val_injective l (congrFun e l), PMF.map_bind, map_uniformLaw_input]
  simp only [columns]
  rw [Scheme.draw, ← PMF.pi_bind _ fun l y => (uniformLaw _).map fun w => val l (formOne B y w)]
  refine (PMF.tv_pi_le_card_mul (ε := 2 * (2 * n * ε)) fun l => ?_).trans_eq (by rw [Fintype.card_fin]; ring)
  refine le_of_eq_of_le ?_ (hn.pair.indep.tv_formOne_le (q := q l) (mul_pos (hn.r_pos l) σ_pos) (by positivity)
    (flat_le hn hσ l))
  same_draws [← PMF.tv_map_of_injective _ _ (val_injective l)]

/-- Large widths: `F(s⁺) ≥ 0.99 δ₀`. -/
theorem le_succ_of_complete {K : Input n q → PMF (Option Z)}
    (complete : δ₀ ≤ ((uniformLaw (Input n q)).bind K).prob {o | o ≠ none}) :
    0.99 * δ₀ ≤ (⟨q, r, comb, nsq, sig⟩ : Scheme n m Z).succ B (combRun B K) (sPlus η rs B s) := by
  set D := (⟨q, r, comb, nsq, sig⟩ : Scheme n m Z).draw B (sPlus η rs B s)
  have input : D.bind (combRun B K) = (D.bind fun y => (uniformLaw _).map (formInput B y)).bind K := by
    same_draws
  have close : ((uniformLaw (Input n q)).bind K).totalVariation (D.bind (combRun B K)) ≤ 4 * n * m * ε := by
    rw [PMF.tv_comm, input]
    exact (PMF.tv_bind_left ..).trans (tv_formInput_le hn le_rfl)
  have small : 4 * n * m * ε ≤ 0.01 * δ₀ := by logs [hn.eps_le, hn.eps_pos, hn.two_le, hn.one_le, hn.delta_pos]
  calc 0.99 * δ₀ ≤ δ₀ - 4 * n * m * ε := by linarith
    _ ≤ _ := by grw [complete, PMF.pr_le_add_tv _ (D.bind (combRun B K)), close, add_sub_cancel_right, Scheme.succ]

/-- Adding `v ⊗ x` to `σ X` translates the input. -/
private theorem translate_formInput {y y' v x} (hy : (⟨q, r, comb, nsq, sig⟩ : Scheme n m Z).Sample B y)
    (hy' : (⟨q, r, comb, nsq, sig⟩ : Scheme n m Z).Sample B y') (hv : v ∈ listSpan ℤ B)
    (hx : ∀ l, ∃ k : ℤ, (k : ℝ) = q l * r l * x l) (w : Input (n - B.length) q)
    (e : (⟨q, r, comb, nsq, sig⟩ : Scheme n m Z).tens y' - (⟨q, r, comb, nsq, sig⟩ : Scheme n m Z).tens y =
      tmul (toSpace v) x) : ∃ c, Translate r c x (formInput B y w) (formInput B y' w) := by
  have hB : Indep B := hn.pair.indep
  choose c hc using (hB.coords_int (spanZ_le_spanQ hv)).1 hv
  refine ⟨fun i => if h : i.1 < B.length then c ⟨i, h⟩ else 0, fun l => (hx l).imp fun k hk => ⟨hk, fun i => ?_⟩⟩
  have q_ne : (q l : ℚ) ≠ 0 := mod_cast NeZero.ne (q l)
  have r_ne : (r l : ℝ) ≠ 0 := (hn.r_pos l).ne'
  have difference : toSpace (y' l) - toSpace (y l) = (r l * x l) • toSpace v := by
    simpa [Scheme.tens, smul_sub, smul_smul, r_ne] using congrArg (fun X : Pts n m => (r l : ℝ) • X l) e
  have column : y' l = y l + ((k : ℚ) / q l) • v := by
    apply toSpace_injective
    rw [map_add toSpace, toSpace_smul, ← sub_eq_iff_eq_add', difference, Rat.cast_div, Rat.cast_intCast, hk,
      Rat.cast_natCast,
      mul_assoc, mul_div_cancel_left₀ _ (mod_cast q_ne)]
  by_cases lt : i.1 < B.length
  · have coefficient : (q l * coords B (y' l) ⟨i, lt⟩).num = (q l * coords B (y l) ⟨i, lt⟩).num + k * c ⟨i, lt⟩ := by
      rw [← Int.cast_inj (α := ℚ)]
      push_cast
      rw [(hB.exists_coords (NeZero.ne (q l)) (hy l)).2, (hB.exists_coords (NeZero.ne (q l)) (hy' l)).2, column,
        coords_add, coords_smul, ← hc]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    simp [formInput, formOne, lt, coefficient]
  · simp [formInput, formOne, lt]

/-- Invariance under a lattice. -/
theorem hides_of_inv {res : Tr → Option Z}
    (basis : ∀ a, ∀ τ ∈ (K a).support, res τ ≠ none → LinearIndependent ℝ (per τ) ∧ maxGramSchmidtNorm (per τ) ≤ 1 ∧
      ∀ x ∈ spannedLattice (per τ), ∀ l, ∃ k : ℤ, (k : ℝ) = q l * r l * x l)
    (inv : ∀ a₀, ∀ τ ∈ (K a₀).support, res τ ≠ none → ∀ a a' v, ∀ x ∈ spannedLattice (per τ), Translate r v x a a' →
      K a' τ = K a τ) :
    (⟨q, r, comb, nsq, sig⟩ : Scheme n m Z).Hides B (combRun B fun a => (K a).map res) (combKernel B K)
      (fun p => res p.2) fun p => per p.2 := by
  set S : Scheme n m Z := ⟨q, r, comb, nsq, sig⟩
  have le {a τ} (hτ : τ ∈ (K a).support) (ne : res τ ≠ none) :
      latTensor (latL B) (spannedLattice (per τ)) ≤ S.big B := by
    refine span_le.2 ?_
    rintro _ ⟨v, hv, x, hx, rfl⟩ l
    obtain ⟨k, e⟩ := (basis a τ hτ ne).2.2 x hx l
    have multiple : (k : ℝ) • v ∈ latL B := Int.cast_smul_eq_zsmul ℝ k v ▸ (latL B).smul_mem k hv
    rwa [e, mul_smul] at multiple
  refine ⟨fun y _ => ?_, fun hp ne => (basis _ _ (mem_of_mem_combKernel hp.mem) ne).imp_right And.left,
    fun hp => le (mem_of_mem_combKernel hp.mem), fun {y₀ p} hp ne y₁ hy₁ mem => ?_⟩
  · same_draws [combRun, combKernel]
  obtain ⟨w, τ⟩ := p
  have hτ : τ ∈ (K (formInput B y₀ w)).support := mem_of_mem_combKernel hp.mem
  suffices H : ∀ D ∈ latTensor (latL B) (spannedLattice (per τ)), ∀ y y', S.Sample B y → S.Sample B y' →
      S.tens y' - S.tens y = D → K (formInput B y' w) τ = K (formInput B y w) τ by
    simp only [combKernel, PMF.bind_map_prod_apply, H _ mem y₀ y₁ hp.sample hy₁ rfl]
  intro D hD
  rw [← Submodule.mem_toAddSubgroup, latTensor, tensorBy, span_int_eq_addSubgroupClosure] at hD
  induction hD using AddSubgroup.closure_induction with
  | mem D hD =>
    obtain ⟨_, hv, x, hx, rfl⟩ := hD
    obtain ⟨v, hv', rfl⟩ := exists_of_mem_latL hv
    intro y y' hy hy' e
    obtain ⟨c, hc⟩ := translate_formInput hn hy hy' hv' ((basis _ τ hτ ne).2.2 x hx) w e
    exact inv _ τ hτ ne _ _ c x hx hc
  | zero => exact fun y y' _ _ e => by rw [hn.tens_injective (sub_eq_zero.1 e)]
  | add D D' hD _ ih ih' =>
    intro y y' hy hy' e
    rw [← span_int_eq_addSubgroupClosure] at hD
    obtain ⟨y'', hy'', e''⟩ := hn.exists_sample (add_mem (hn.sample_iff.1 hy) (le hτ ne hD))
    have first : S.tens y'' - S.tens y = D := by rw [e'', add_sub_cancel_left]
    have second : S.tens y' - S.tens y'' = D' := by rw [e'', ← sub_sub, e, add_sub_cancel_left]
    rw [ih' _ _ hy'' hy' second, ih _ _ hy hy'' first]
  | neg D _ ih => exact fun y y' hy hy' e => (ih y' y hy' hy (by rw [← neg_inj, ← e, neg_sub])).symm

end

/-! ## Proposition 11.5 -/

variable {res : Tr → Option (Fin m → ℤ)}

omit [∀ l, NeZero (q l)] in
theorem nsq_eq (r : Fin m → ℚ) (c : Fin m → ℤ) : ((combScheme n q r).nsq c : ℝ) = ‖hat r c‖ ^ 2 := by
  simp [combScheme, hat, EuclideanSpace.real_norm_sq_eq]

/-- If `𝐚(c) = 0`, then the coefficients of `u` in the basis `B` are integers. -/
private theorem combScheme_mem (hB : Indep B) (hy : (combScheme n q r).Sample B y) {c : Fin m → ℤ}
    {w : Input (n - B.length) q}
    (zero : ∀ i, ∃ k : ℤ, (formInput B y w).eval c i = k) : (combScheme n q r).comb c y ∈ listSpan ℤ B := by
  have coefficients l := hB.exists_coords (NeZero.ne (q l)) (hy l)
  change ∑ l, (c l : ℚ) • y l ∈ _
  refine (hB.coords_int (Submodule.sum_mem _ fun l _ => smul_mem _ _ (coefficients l).1)).2 fun i => ?_
  obtain ⟨k, e⟩ := zero (i.castLE hB.length_le)
  refine ⟨k + ∑ l, c l * ((q l * coords B (y l) i).num / q l), ?_⟩
  push_cast
  rw [← e, Input.eval, ← Finset.sum_add_distrib, coords_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have remainder : ((formInput B y w l (i.castLE hB.length_le)).val : ℤ) = (q l * coords B (y l) i).num % q l := by
    rw [← ZMod.val_intCast]
    simp [formInput, formOne]
  have division : ((formInput B y w l (i.castLE hB.length_le)).val : ℚ) +
      q l * ((q l * coords B (y l) i).num / q l : ℤ) = q l * coords B (y l) i := by
    rw [← (coefficients l).2 i, ← Int.cast_natCast, remainder]
    exact_mod_cast Int.emod_add_mul_ediv ..
  rw [coords_smul, Pi.smul_apply, smul_eq_mul]
  generalize (q l * coords B (y l) i).num / q l = j at division ⊢
  field_simp
  linear_combination -(c l : ℚ) * division

section
variable (hn : (combScheme n q r).Numbers B h ε δ₀ b P η rs s)
include hn

omit [∀ l, NeZero (q l)] in
/-- `u = σ X ζ` -/
theorem vecR_comb (c : Fin m → ℤ) (y : Fin m → QVec n) :
    toSpace ((combScheme n q r).comb c y) = evalAt ((combScheme n q r).tens y) (hat r c) := by
  have r_ne (l) : (r l : ℝ) ≠ 0 := (hn.r_pos l).ne'
  ext i
  simp [combScheme, evalAt_apply, Scheme.tens, hat, mul_assoc, r_ne]

omit [∀ l, NeZero (q l)] hn in
/-- PAPER. P02 Algorithm 11.4, last change: `u = σ X ζ = ∑ (ζ_l / r_l) y_l`. -/
theorem vecR_comb_eq {n m : ℕ} {q : Fin m → ℕ} {r : Fin m → ℚ} (hr : ∀ l, 0 < r l) {σ : ℝ} (hσ : 0 < σ)
    (c : Fin m → ℤ) (y : Fin m → QVec n) : let S := combScheme n q r; let ζ := hat r c
    toSpace (S.comb c y) = σ • ∑ l, ζ l • S.pt σ y l ∧ toSpace (S.comb c y) = ∑ l,
      (ζ l / r l) • toSpace (y l) := by
  have r_ne (l) : (r l : ℝ) ≠ 0 := mod_cast (hr l).ne'
  constructor <;> ext i <;>
    simp [combScheme, Scheme.pt, Scheme.tens, hat, Finset.mul_sum, mul_assoc, mul_left_comm σ, r_ne, hσ.ne']

omit [∀ l, NeZero (q l)] in
/-- `û = X ζ / ‖ζ‖` -/
theorem uhat_comb (σ : ℝ) (c : Fin m → ℤ) (y : Fin m → QVec n) :
    (combScheme n q r).uhat σ c y = evalAt ((combScheme n q r).pt σ y) (‖hat r c‖⁻¹ • hat r c) := by
  rw [Scheme.uhat, vecR_comb hn, nsq_eq, sqrt_sq (norm_nonneg _), map_smul, Scheme.pt, LinearMap.map_smul₂, smul_smul,
    mul_inv, mul_comm]

theorem answer_comb (hy : (combScheme n q r).Sample B y) {c : Fin m → ℤ} (pos : 0 < ‖hat r c‖)
    {w : Input (n - B.length) q}
    (zero : ∀ i, ∃ k : ℤ, (formInput B y w).eval c i = k) : (combScheme n q r).Answer B 1 y c where
  mem := combScheme_mem hn.pair.indep hy zero
  nsq_pos := by exact_mod_cast nsq_eq (n := n) (q := q) r _ ▸ pow_pos pos 2
  norm := by
    rw [← norm_vecR_sq, vecR_comb hn, nsq_eq, one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_evalAt_le ..) 2
  opNorm_sig := by
    rw [show matR ((combScheme n q r).sig c) = 1 from Matrix.map_one _ (map_zero _) (map_one _)]
    exact l2_opNorm_one_le

namespace Combines

variable (hK : Combines r h δ₀ K res per)
include hK

omit hn in
private theorem of_occurs {c} (hc : (combScheme n q r).Occurs B (combRun B fun a => (K a).map res) y (some c)) :
    0 < ‖hat r c‖ ∧ ‖hat r c‖ ≤ h ∧ ∃ w : Input (n - B.length) q, ∀ i, ∃ k : ℤ, (formInput B y w).eval c i = k := by
  obtain ⟨w, hw⟩ := exists_of_mem_combRun hc.mem
  obtain ⟨τ, hτ, e⟩ := (PMF.mem_support_map_iff ..).1 hw
  obtain ⟨pos, le, zero⟩ := hK.sound _ τ hτ c e
  exact ⟨pos, le, w, zero⟩

theorem scheme_sound : (combScheme n q r).Sound B (combRun B fun a => (K a).map res) 1 h where
  one_le := le_rfl
  le := one_le_two.trans hn.two_le_cast
  answer hc := (of_occurs hK hc).2.2.elim fun _ => answer_comb hn hc.sample (of_occurs hK hc).1
  nsq_le hc := nsq_eq (n := n) (q := q) r _ ▸ pow_le_pow_left₀ (norm_nonneg _) (of_occurs hK hc).2.1 2
  trace_sig _ := (congrArg trace (mul_one _)).trans hn.pair.indep.trace_projL

theorem hides : (combScheme n q r).Hides B (combRun B fun a => (K a).map res) (combKernel B K) (fun p => res p.2)
    fun p => per p.2 := hides_of_inv hn hK.basis hK.inv

/-- Large widths. -/
theorem le_succ : 0.99 * δ₀ ≤ (combScheme n q r).succ B (combRun B fun a => (K a).map res) (sPlus η rs B s) :=
  le_succ_of_complete hn (by simpa only [PMF.map_bind] using hK.complete)

variable [Countable Tr]

/-- P02, the second display in the proof of (Orthogonality) in Proposition 7.2: Lemma 5.5 for `w ⊗ ζ / ‖ζ‖` and
`v ⊗ ζ / ‖ζ‖` gives `|wᵀ E[χ (2π û ûᵀ - Id)] v| ≤ 2π ε̄ E[1 + ‖Xᵀ v'‖] ≤ 9 m ε̄` at the width `μ s`. -/
theorem abs_integral_form_le {μ : ℝ} (hμ : 1 ≤ μ) {w v : Vec (Fin n)} (hw : w ∈ smoothSpan ε B s P) (unit_w : ‖w‖ = 1)
    (unit_v : ‖v‖ = 1) :
    let S := combScheme n q r
    let law := S.law B (combRun B fun a => (K a).map res) (μ * s)
    let v' := (smoothSpan ε B s P)ᗮ.starProjection v
    let bound := 2 * π * epsBar n m ε ^ (μ ^ 2) * ∫ x, 1 + ‖(S.pt (μ * s) x.y).transp v'‖ ∂law
    |∫ x, S.form (μ * s) w v x ∂law| ≤ bound ∧ bound ≤ 9 * m * epsBar n m ε ^ (μ ^ 2) := by
  intro S law v' bound
  have he : 0 ≤ epsBar n m ε ^ (μ ^ 2) := rpow_nonneg hn.epsBar_nonneg _
  let dir (c : Fin m → ℤ) := ‖hat r c‖⁻¹ • hat r c
  have norm_le : ‖v'‖ ≤ 1 := (norm_starProjection_apply_le ..).trans unit_v.le
  have unit {y c} (hc : S.Occurs B (combRun B fun a => (K a).map res) y (some c)) : ‖dir c‖ = 1 :=
    norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 (of_occurs hK hc).1)
  have transp_le (X : Pts n m) : ‖X.transp v'‖ ≤ ‖X‖ := by grw [norm_transp_le, norm_le, one_mul]
  have moment : ∫ x, ‖(S.pt (μ * s) x.y).transp v'‖ ^ 2 ∂law ≤ (0.4 * m) ^ 2 :=
    calc _ ≤ m * (‖v'‖ ^ 2 / (2 * π)) := hn.integral_norm_transp_sq_le (hn.mul_s_pos hμ) v'
      _ ≤ m * (1 ^ 2 / (2 * π)) := by gcongr
      _ ≤ _ := by logs [hn.one_le]
  have perp (c) (X : Pts n m) : |⟪tmul v (dir c), (subTensor (smoothSpan ε B s P) (Fin m))ᗮ.starProjection X⟫_ℝ| ≤
      ‖tmul v (dir c)‖ * ‖X.transp v'‖ := by
    rw [inner_tmul_starProjection, norm_tmul, unit_v, one_mul, mul_comm]
    exact abs_real_inner_le_norm ..
  have inner_uhat (u c y) : ⟪u, S.uhat (μ * s) c y⟫_ℝ = ⟪tmul u (dir c), S.pt (μ * s) y⟫_ℝ := by
    rw [uhat_comb hn, inner_tmul_left]
  constructor
  · refine (hn.abs_integral_form_le (hK.scheme_sound hn) (hK.hides hn) hμ (fun c => tmul w (dir c))
      (fun c => tmul v (dir c)) (fun _ => norm_nonneg _) transp_le (fun _ c hc => ⟨tmul_mem_subTensor hw _, ?_, perp c⟩)
      fun y c hc => ⟨inner_uhat w c y, inner_uhat v c y, ?_⟩).trans_eq (by rw [mul_one])
    · simp [norm_tmul, unit_w, unit_v, unit hc]
    · rw [inner_tmul, real_inner_self_eq_norm_sq, unit hc]
      simp [combScheme]
  · have mean_le : ∫ x, 1 + ‖(S.pt (μ * s) x.y).transp v'‖ ∂law ≤ 1 + 0.4 * m := hn.integral_one_add_le
      (hn.mul_s_pos hμ) (fun X => (abs_norm _).trans_le (transp_le X)) (by positivity [hn.one_le]) moment
    calc bound ≤ 2 * π * epsBar n m ε ^ (μ ^ 2) * (1.4 * m) :=
          mul_le_mul_of_nonneg_left (mean_le.trans (by linarith [hn.one_le_cast])) (by positivity)
      _ = 2 * π * 1.4 * (m * epsBar n m ε ^ (μ ^ 2)) := by ring
      _ ≤ 9 * (m * epsBar n m ε ^ (μ ^ 2)) := by gcongr; linarith [pi_lt_d2]
      _ = _ := (mul_assoc ..).symm

/-- (Orthogonality) for `𝔟 = 0`. -/
theorem blind : Blind (smoothSpan ε B s P) (7.2 * m * epsBar n m ε)
    ((combScheme n q r).mean B (combRun B fun a => (K a).map res) 0 s false) := by
  intro w hw unit_w v unit_v
  obtain ⟨stein, bound⟩ := hK.abs_integral_form_le hn le_rfl hw unit_w unit_v
  have display := stein.trans bound
  rw [one_mul, one_pow, rpow_one] at display
  rw [hn.inner_mean_false (hK.scheme_sound hn) hn.s_pos (smoothSpan_le hw), abs_mul, abs_of_nonneg (by positivity)]
  calc _ ≤ 1.6 / 2 * (9 * m * epsBar n m ε) := by gcongr; exact hn.two_le_cast
    _ = _ := by ring

/-- (Orthogonality) before step 5: the bound is `(1.8 + 7.2) m ε' / 2 ≤ 10⁻⁴ δ₀ / n²`. -/
theorem blind_integral {Υ : ℝ} (hΥ : 0 ≤ Υ) : Blind (smoothSpan ε B s P) (1e-4 * δ₀ / n ^ 2)
    (∫ c, (combScheme n q r).mean B (combRun B fun a => (K a).map res) Υ (width s Υ c) c.1 ∂coin) := by
  refine (hn.blind_integral_mean (hK.scheme_sound hn) (hK.hides hn) hΥ (hK.blind hn)).mono ?_
  calc _ = 2⁻¹ * (1.8 + 7.2) * m * epsBar n m ε := by ring
    _ ≤ 2⁻¹ * (1.8 + 7.2) * m * (2 * δ₀ / (10 ^ 5 * n ^ 2 * m)) := by grw [hn.epsBar_le]
    _ ≤ _ := by logs [hn.two_le, hn.one_le, hn.delta_pos]

/-- Avoidance of a subspace, by Lemma 5.6. -/
theorem hit_le {W : Submodule ℝ (Vec (Fin n))} (hW : ¬∀ y ∈ smoothPart ε B s P, y ∈ W) :
    (combScheme n q r).hit B (combRun B fun a => (K a).map res) s W ≤
      0.72 * (combScheme n q r).succ B (combRun B fun a => (K a).map res) s := by
  refine hn.hit_le_of_avoids (hK.hides hn) (fun _ c hc => ⟨evalAt.flip (hat r c), ?_, vecR_comb hn c⟩) hW
  intro _ _ _ lattice gauss spans margin _
  exact gauss.avoid lattice spans margin 0 (norm_pos_iff.1 (of_occurs hK hc).1)

variable (hT : NearCutoff C n m δ₀ (ups η rs B s) T)
include hT

/-- The strong trial of Propositions 7.2 and 11.5 and of Lemma 8.5. -/
theorem isStrong : IsStrong ε b P (0.4 * δ₀) (trialBound C n m δ₀ (ups η rs B s)) B s
    (ctrialWith r (fun a => (K a).map res) b η rs B s T) := by
  have trial := hn.trialWith (hK.scheme_sound hn) hT (hK.le_succ hn) (hK.blind_integral hn hn.ups_nonneg)
    fun _ => hK.hit_le hn
  rw [one_mul] at trial
  exact { trial with dich := fun S hS => hn.strong_le.trans (trial.dich S hS) }

/-- From a bound on each event «the transcript is `τ`» to (Differences): the proof of (Subspace avoidance) applies. -/
theorem spread_of
    (le : ∀ a, ∀ τ ∈ (K a).support, ∀ c, res τ = some c → ∀ v ∈ latL B, v ≠ 0 → √2 * integerSmoothing ε * ‖v‖ ≤ s →
      ∀ (ν : Measure (Pts n m)) [IsFiniteMeasure ν],
        CondGauss ((s : ℝ)⁻¹ • latTensor (latL B) (spannedLattice (per τ))) ν →
      ∀ X, MeasurableSet X → (∀ x ∈ X, x + v ∉ X) →
        ν.real {Y | (s : ℝ) • evalAt Y (hat r c) ∈ X} ≤ 0.72 * ν.real Set.univ) :
    Spread ε P (1.1 * (0.4 * δ₀)) B s (ctrialWith r (fun a => (K a).map res) b η rs B s T) := by
  intro v hv ne short X hX free
  have := countable_of_isLat hn.isLat
  have meas : MeasurableSet X := ((Set.to_countable (latL B : Set (Vec (Fin n)))).mono hX).measurableSet
  have short' : √2 * integerSmoothing ε * ‖v‖ ≤ s := by
    grw [hn.le_P, short]
    exact (etaZ_pos hn.eps_pos).le
  refine hn.strong_le.trans (hn.le_trace_add (hK.scheme_sound hn) hT (hK.le_succ hn)
    (hn.hit_le_of_part (hK.hides hn) (by norm_num) hn.s_pos fun y τ c hτ e => ?_))
  refine ⟨{Y | (s : ℝ) • evalAt Y (hat r c) ∈ X}, ?_, fun y' _ mem => ?_, ?_⟩
  · exact ((evalAt.flip (hat r c)).continuous_of_finiteDimensional.const_smul (s : ℝ)).measurable meas
  · rwa [Set.mem_ofPred_eq, Scheme.pt, LinearMap.map_smul₂, smul_inv_smul₀ hn.s_pos.ne', ← vecR_comb hn]
  · exact le _ _ (mem_of_mem_combKernel hτ.mem) c e v hv ne short' _
      (hn.condGauss (hK.hides hn) hτ (by simp [e]) hn.s_pos) X meas free

end Combines

end

/-- `η_ε(ℤ)² ≥ ln (2 / ε) / π > 3` -/
theorem Params.three_lt_etaZ_sq (hp : Params n m h ε δ₀ b P η) : 3 < integerSmoothing ε ^ 2 := by
  have lt_log : 3 < log (2 / ε) / π := by logs [hp.eps_le, hp.delta_le, hp.two_le, hp.one_le]
  calc 3 < log (2 / ε) / π := lt_log
    _ = √(log (2 / ε) / π) ^ 2 := (sq_sqrt (by linarith)).symm
    _ ≤ _ := by grw [(etaZ_mem hp.eps_pos hp.eps_small).1]

theorem IsCombining.numbers (hK : IsCombining r h ϱ rs δ₀ K res per) (hp : Params n m h ε δ₀ b P η)
    (pair : TrialPair b B s) : (combScheme n q r).Numbers B h ε δ₀ b P η rs s :=
  ⟨hp, hK.rs_pos, hK.rs_le, hK.r_le, fun l => NeZero.pos (q l), pair⟩

/-- PAPER. P02 Algorithm 11.4: `Υ ≤ ln (2 b η̂ / r_*)`. -/
theorem IsCombining.ups_le {q : Fin m → ℕ} [∀ l, NeZero (q l)] {K : Input n q → PMF Tr}
    (hK : IsCombining r h ϱ rs δ₀ K res per) (hp : Params n m h ε δ₀ b P η) (pair : TrialPair b B s) :
    ups η rs B s ≤ log (2 * b * η / rs) := (hK.numbers hp pair).ups_le

/-- Proposition 11.5, (Differences). -/
theorem IsCombining.spread [Countable Tr] (hK : IsCombining r h ϱ rs δ₀ K res per) (hp : Params n m h ε δ₀ b P η)
    (pair : TrialPair b B s) (hT : NearCutoff C n m δ₀ (ups η rs B s) T) :
    Spread ε P (1.1 * (0.4 * δ₀)) B s (ctrialWith r (fun a => (K a).map res) b η rs B s T) := by
  refine hK.toCombines.spread_of (hK.numbers hp pair) hT fun a τ ha c e v hv ne short ν _ hν X meas free => ?_
  obtain ⟨indep, gs_le, -⟩ := hK.basis a _ ha (by simp [e])
  have small : (1 + ε) ^ m - 1 ≤ 0.01 :=
    calc _ ≤ epsBar n m ε := sub_le_sub_right
          (pow_le_pow_right₀ (by linarith [hp.eps_pos]) (Nat.le_mul_of_pos_left m (two_pos.trans_le hp.two_le))) 1
      _ ≤ 0.01 := hp.epsBar_small.trans (by norm_num)
  exact hν.swap_tensor hv ne indep gs_le (norm_pos_iff.1 (hK.sound a _ ha c e).1) (hK.unit a _ ha c e) hp.eps_pos
    (hp.eps_small.trans_lt (by norm_num)) small hp.three_lt_etaZ_sq.le short meas free

/-- PAPER. P02 Proposition 11.5 for the changed bound `T` in the proof of Proposition A.4. -/
theorem IsCombining.isStrong_ctrialWith {q : Fin m → ℕ} [∀ l, NeZero (q l)] {K : Input n q → PMF Tr} [Countable Tr]
    (hK : IsCombining r h ϱ rs δ₀ K res per) (hp : Params n m h ε δ₀ b P η) (pair : TrialPair b B s)
    (hT : NearCutoff C n m δ₀ (ups η rs B s) T) :
    IsStrong ε b P (0.4 * δ₀) (trialBound C n m δ₀ (ups η rs B s)) B s
      (ctrialWith r (fun a => (K a).map res) b η rs B s T) ∧
    Spread ε P (1.1 * (0.4 * δ₀)) B s (ctrialWith r (fun a => (K a).map res) b η rs B s T) :=
  ⟨hK.toCombines.isStrong (hK.numbers hp pair) hT, hK.spread hp pair hT⟩

/-- PAPER. P02 Proposition 11.5, for every `C ≥ cT` in the definition of `T`. -/
theorem IsCombining.ctrial {q : Fin m → ℕ} [∀ l, NeZero (q l)] {K : Input n q → PMF Tr} [Countable Tr]
    (hK : IsCombining r h ϱ rs δ₀ K res per) (hp : Params n m h ε δ₀ b P η) (hϱ : Drawable n b ϱ) (hC : cT ≤ C)
    (pair : TrialPair b B s) :
    (combScheme n q r).CanDraw B s ∧ TrialParams n ε b P (0.4 * δ₀) (trialBound C n m δ₀ (ups η rs B s)) ∧
    IsStrong ε b P (0.4 * δ₀) (trialBound C n m δ₀ (ups η rs B s)) B s
      (ctrial C r (fun a => (K a).map res) δ₀ b η rs B s) ∧
    Spread ε P (1.1 * (0.4 * δ₀)) B s (ctrial C r (fun a => (K a).map res) δ₀ b η rs B s) :=
  have hn := hK.numbers hp pair
  ⟨hn.klein fun l => hϱ.trans (hK.le_mul l), hp.trialParams (hp.one_le_trialBound hn.ups_nonneg hC),
    hK.isStrong_ctrialWith hp pair (hp.nearCutoff hn.ups_nonneg hC)⟩

end QL.P02
