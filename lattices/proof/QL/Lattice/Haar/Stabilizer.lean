/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Haar.Lattice
import QL.LinAlg.Det.Entries

/-! # The stabilizer `P = ℝ^n × SL_n(ℝ)` of the first basis vector in `G = SL_(n+1)(ℝ)`

The coordinates `g = g_u g'`, `g' ∈ P`, through a measurable section `u ↦ g_u` of `G → G / P = ℝ^(n+1) ∖ 0`, and the
Haar measure of `G` in them. -/

public section

namespace QL.Haar

open MeasureTheory Matrix QuotientGroup
open scoped ENNReal

variable {n : ℕ}

/-- The matrix `[1, w; 0, D]`. -/
@[expose] def block (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  of (Fin.cons (Fin.cons 1 w) fun i => Fin.cons 0 (D i))

theorem det_block (w : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) : (block w D).det = D.det := by
  rw [det_succ_column_zero]
  simp [block, Fin.sum_univ_succ]
  rfl

/-- The element `[1, w; 0, g]` of the stabilizer `P` of `e_1`. -/
@[expose] def par (w : Fin n → ℝ) (g : SL n) : SL (n + 1) := ⟨block w g.1, (det_block ..).trans g.2⟩

private theorem par_00 (w : Fin n → ℝ) (g : SL n) : par w g 0 0 = 1 := rfl
private theorem par_0s (w : Fin n → ℝ) (g : SL n) (j : Fin n) : par w g 0 j.succ = w j := rfl
private theorem par_s0 (w : Fin n → ℝ) (g : SL n) (i : Fin n) : par w g i.succ 0 = 0 := rfl
private theorem par_ss (w : Fin n → ℝ) (g : SL n) (i j : Fin n) : par w g i.succ j.succ = g i j := rfl

theorem vecs_mul_par_zero (g : SL (n + 1)) (w : Fin n → ℝ) (h : SL n) : vecs (g * par w h) 0 = vecs g 0 := by
  ext i
  simp [vecs, mul_apply, Fin.sum_univ_succ, par_00, par_s0]

theorem vecs_mul_par_succ (g : SL (n + 1)) (w : Fin n → ℝ) (h : SL n) (j : Fin n) :
    vecs (g * par w h) j.succ = w j • vecs g 0 + ∑ i, h i j • vecs g i.succ := by
  ext i
  simp [vecs, mul_apply, Fin.sum_univ_succ, par_0s, par_ss, mul_comm]

private theorem block_mul (w w' : Fin n → ℝ) (D D' : Matrix (Fin n) (Fin n) ℝ) :
    block w D * block w' D' = block (w' + w ᵥ* D') (D * D') := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [block, mul_apply, Fin.sum_univ_succ, vecMul, dotProduct]

theorem par_mul (w w' : Fin n → ℝ) (g h : SL n) : par w g * par w' h = par (w' + w ᵥ* h.1) (g * h) :=
  Subtype.ext (block_mul ..)

private theorem par_inj {w w' : Fin n → ℝ} {g h : SL n} (e : par w g = par w' h) : w = w' ∧ g = h :=
  ⟨funext fun j => congrArg (fun A : SL (n + 1) => A 0 j.succ) e,
    SpecialLinearGroup.ext _ _ fun i j => congrArg (fun A : SL (n + 1) => A i.succ j.succ) e⟩

private theorem measurable_block : Measurable fun p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ => block p.1 p.2 := by
  refine .of_eval_matrix _ fun i j => ?_
  cases i using Fin.cases <;> cases j using Fin.cases
  exacts [measurable_const, measurable_fst.eval, measurable_const, measurable_snd.eval_matrix]

private theorem measurable_par : Measurable fun p : (Fin n → ℝ) × SL n => par p.1 p.2 :=
  (measurable_block.comp (measurable_fst.prodMk (measurable_coe.comp measurable_snd))).subtype_mk

theorem par_mem {w : Fin n → ℝ} {g : SL n} :
    par w g ∈ integerSubgroup (n + 1) ↔ (∀ j, ∃ z : ℤ, w j = z) ∧ g ∈ integerSubgroup n := by
  simp only [mem_integerSubgroup, Fin.forall_fin_succ, par_00, par_0s, par_s0, par_ss]
  exact ⟨fun h => ⟨h.1.2, fun i => (h.2 i).2⟩, fun h => ⟨⟨⟨1, by simp⟩, h.1⟩, fun i => ⟨⟨0, by simp⟩, h.2 i⟩⟩⟩

/-- `g ↦ g e_1` is injective on `G / P`. -/
theorem exists_eq_mul_par {g g' : SL (n + 1)} (e : vecs g 0 = vecs g' 0) : ∃ w h, g' = g * par w h := by
  have h (i) : (g⁻¹ * g') i 0 = (1 : SL (n + 1)) i 0 := by
    have : vecs (g⁻¹ * g') 0 = vecs 1 0 := by rw [vecs_mul, ← e, ← vecs_mul, inv_mul_cancel]
    exact congrArg (·.ofLp i) this
  generalize hp : g⁻¹ * g' = p at h
  have h0 : p 0 0 = 1 := by simpa using h 0
  have hs (i : Fin n) : p i.succ 0 = 0 := by simpa using h i.succ
  have hd := p.2
  rw [det_succ_column_zero] at hd
  refine ⟨fun j => p 0 j.succ, ⟨p.1.submatrix Fin.succ Fin.succ, by simpa [Fin.sum_univ_succ, h0, hs] using hd⟩,
    inv_mul_eq_iff_eq_mul.1 (hp.trans (SpecialLinearGroup.ext _ _ fun i j => ?_))⟩
  cases i using Fin.cases <;> cases j using Fin.cases
  exacts [h0, rfl, hs _, rfl]

/-- A measurable section `u ↦ g_u`. -/
theorem exists_sec (hn : 1 ≤ n) :
    ∃ sec : EuclideanSpace ℝ (Fin (n + 1)) → SL (n + 1), Measurable sec ∧ ∀ u ≠ 0, vecs (sec u) 0 = u := by
  classical
  let A (k : Fin (n + 1)) (u : EuclideanSpace ℝ (Fin (n + 1))) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (updateCol 1 k u).submatrix id (Equiv.swap 0 k)
  let B (k u) := A k u * rowScale (Fin.last n) (A k u).det⁻¹
  have hA (k) : Continuous (A k) :=
    (continuous_const.matrix_updateCol k (PiLp.continuous_ofLp 2 _)).matrix_submatrix _ _
  have hB (k) : Measurable (B k) := .of_eval_matrix _ fun i j => by
    simp only [B, rowScale, mul_diagonal, Pi.mulSingle_apply]
    split_ifs
    exacts [(hA k).measurable.eval_matrix.mul (hA k).matrix_det.measurable.inv,
      (hA k).measurable.eval_matrix.mul_const _]
  have hd (k) (u : EuclideanSpace ℝ (Fin (n + 1))) (h : u k ≠ 0) : (B k u).det = 1 := by
    rw [det_mul, det_rowScale, mul_inv_cancel₀]
    simp [A, det_permute', ← cramer_apply, h]
  have hp (k : Fin (n + 1)) : MeasurableSet {u : EuclideanSpace ℝ (Fin (n + 1)) | u k ≠ 0} :=
    (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have ex (u : EuclideanSpace ℝ (Fin (n + 1))) : ∃ k : ℕ, u (Fin.ofNat _ k) ≠ 0 ∨ u = 0 := by
    by_contra! h
    exact (h 0).2 (PiLp.ext fun i => by simpa using (h i).1)
  refine ⟨_, Measurable.find (p := fun k (u : EuclideanSpace ℝ (Fin (n + 1))) => u (Fin.ofNat _ k) ≠ 0 ∨ u = 0)
    (fun k => measurable_toSL.comp (hB (Fin.ofNat _ k))) (fun k => (hp _).union (measurableSet_singleton 0)) ex,
    fun u hu => ?_⟩
  have h := (Nat.find_spec (ex u)).resolve_right hu
  ext i
  refine (congrFun₂ (coe_toSL (hd _ u h)) i 0).trans ?_
  simp [A, B, rowScale, Pi.mulSingle_eq_of_ne (Fin.ne_of_val_ne (by simp; omega) : (0 : Fin (n + 1)) ≠ Fin.last n)]

theorem vecs_ne_zero (g : SL (n + 1)) : vecs g 0 ≠ 0 := (linearIndependent_vecs g).ne_zero 0

/-- P03, proof of Lemma 17.1: `dw dg` is a left invariant measure on `P`. -/
private theorem lintegral_par_mul {φ : SL (n + 1) → ℝ≥0∞} (hφ : Measurable φ) (w : Fin n → ℝ) (g : SL n) :
    ∫⁻ p : (Fin n → ℝ) × SL n, φ (par w g * par p.1 p.2) ∂volume.prod (coneMeasure n) =
      ∫⁻ p, φ (par p.1 p.2) ∂volume.prod (coneMeasure n) := by
  rw [lintegral_prod_symm _ (hφ.fun_comp (measurable_par.const_mul _)).aemeasurable,
    lintegral_prod_symm _ (hφ.fun_comp measurable_par).aemeasurable,
    ← lintegral_mul_left_eq_self (fun h => ∫⁻ x, φ (par x h)) g]
  simp only [par_mul]
  exact lintegral_congr fun h => lintegral_add_right_eq_self (fun x => φ (par x (g * h))) _

/-- P03, proof of Lemma 17.1: Lebesgue measure on `G / P = ℝ^(n+1) ∖ 0` is invariant. -/
private theorem preserving_act (g : SL n) : MeasurePreserving (toEuclideanLin g.1) volume volume := by
  have h : LinearMap.det (toEuclideanLin g.1) = 1 := (LinearMap.det_toLpLin 2 _).trans g.2
  refine ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, ?_⟩
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (h.trans_ne one_ne_zero), h]
  simp

private theorem preserving_cons (α : Type) [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    MeasurePreserving (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α)) volume volume := by
  convert (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm using 2 with p
  simp
  rfl

/-- The last `n` columns of `g [1, w; 0, D]`. -/
private theorem preserving_columns (g : SL (n + 1)) :
    MeasurePreserving
      (fun (p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ) (j : Fin n) => g.1 *ᵥ Fin.cons (p.1 j) (p.2ᵀ j))
      (volume.prod (lebesgue n)) volume := by
  have act : MeasurePreserving (toLin' g.1) volume volume := ⟨by fun_prop, by
    simpa using Real.map_matrix_volume_pi_eq_smul_volume_pi (g.2.trans_ne one_ne_zero)⟩
  exact (volume_preserving_pi fun _ => act.comp (preserving_cons ℝ)).comp
    ((volume_measurePreserving_arrowProdEquivProdArrow ℝ (Fin n → ℝ) (Fin n)).symm.comp
      ((MeasurePreserving.id volume).prod preserving_transpose))

variable {sec : EuclideanSpace ℝ (Fin (n + 1)) → SL (n + 1)}

/-- The coordinates `g = g_u g'` on `G`. -/
@[expose] def coord (sec : EuclideanSpace ℝ (Fin (n + 1)) → SL (n + 1))
    (p : EuclideanSpace ℝ (Fin (n + 1)) × (Fin n → ℝ) × SL n) : SL (n + 1) := sec p.1 * par p.2.1 p.2.2

theorem measurable_coord (hm : Measurable sec) : Measurable (coord sec) :=
  (hm.comp measurable_fst).mul (measurable_par.comp measurable_snd)

theorem injOn_coord (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) : Set.InjOn (coord sec) ({0}ᶜ ×ˢ Set.univ) := by
  rintro ⟨u, w, g⟩ hu ⟨u', w', g'⟩ hu' e
  obtain rfl : u = u' := by
    rw [← hs u hu.1, ← hs u' hu'.1, ← vecs_mul_par_zero (sec u) w g, ← vecs_mul_par_zero (sec u') w' g']
    exact congrArg (vecs · 0) e
  obtain ⟨rfl, rfl⟩ := par_inj (mul_left_cancel e)
  rfl

theorem exists_coord (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) (g : SL (n + 1)) :
    ∃ w h, g = coord sec (vecs g 0, w, h) :=
  exists_eq_mul_par (hs _ (vecs_ne_zero g))

theorem measurableSet_image (hm : Measurable sec) (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) {S}
    (hS : MeasurableSet S) :
    MeasurableSet (coord sec '' (S ∩ {0}ᶜ ×ˢ Set.univ)) := by
  have : StandardBorelSpace (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (StandardBorelSpace (Fin n → Fin n → ℝ))
  have : StandardBorelSpace (SL n) := (continuous_id.matrix_det.measurable (measurableSet_singleton 1)).standardBorel
  exact (hS.inter ((measurableSet_singleton 0).compl.prod .univ)).image_of_measurable_injOn (measurable_coord hm)
    ((injOn_coord hs).mono Set.inter_subset_right)

theorem preimage_image (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) (S) :
    coord sec ⁻¹' (coord sec '' (S ∩ {0}ᶜ ×ˢ Set.univ)) =ᵐ[volume.prod (volume.prod (coneMeasure n))] S := by
  have h : ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).prod
      ((volume : Measure (Fin n → ℝ)).prod (coneMeasure n)), p.1 ≠ 0 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne _ 0)
  filter_upwards [h] with p hp
  exact propext ⟨fun ⟨q, hq, e⟩ => injOn_coord hs hq.2 ⟨hp, trivial⟩ e ▸ hq.1, fun h => ⟨p, ⟨h, hp, trivial⟩, rfl⟩⟩

/-- P03, proof of Lemma 17.1: by invariance, the Haar measure of `G` in the coordinates `g = g_u g'` is `c du dg'`. -/
theorem coneMeasure_eq_smul (hm : Measurable sec) (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) :
    ∃ c : ℝ≥0∞, coneMeasure (n + 1) = c • (volume.prod (volume.prod (coneMeasure n))).map (coord sec) := by
  set l :=
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).prod ((volume : Measure (Fin n → ℝ)).prod (coneMeasure n))
  have hc := measurable_coord hm
  have : SigmaFinite (l.map (coord sec)) := by
    refine ⟨⟨⟨fun k => coord sec '' (spanningSets l k ∩ {0}ᶜ ×ˢ Set.univ), fun _ => trivial, fun k => ?_,
      Set.eq_univ_of_forall fun g => ?_⟩⟩⟩
    · rw [Measure.map_apply hc (measurableSet_image hm hs (measurableSet_spanningSets l k)),
        measure_congr (preimage_image hs _)]
      exact measure_spanningSets_lt_top l k
    · obtain ⟨w, h, e⟩ := exists_coord hs g
      exact Set.mem_iUnion.2 ⟨_, (vecs g 0, w, h), ⟨mem_spanningSetsIndex l _, vecs_ne_zero g, trivial⟩, e.symm⟩
  have : (l.map (coord sec)).IsMulLeftInvariant := ⟨fun g => by
    ext S hS
    have meas : Measurable (S.indicator (1 : SL (n + 1) → ℝ≥0∞)) := measurable_one.indicator hS
    have meas_mul := meas.fun_comp (measurable_const_mul g)
    rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, lintegral_map meas (measurable_const_mul g),
      lintegral_map meas hc, lintegral_map meas_mul hc, lintegral_prod _ (meas_mul.fun_comp hc).aemeasurable,
      lintegral_prod _ (meas.fun_comp hc).aemeasurable,
      ← (preserving_act g).lintegral_comp (meas.fun_comp hc).lintegral_prod_right']
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne _ 0] with u hu
    have e : vecs (g * sec u) 0 = toEuclideanLin g.1 u := by rw [vecs_mul, hs u hu]
    obtain ⟨w, h, e'⟩ := exists_coord hs (g * sec u)
    simp only [coord, e] at e' ⊢
    simp only [← mul_assoc, e']
    simp only [mul_assoc]
    exact lintegral_par_mul (meas.fun_comp (measurable_const_mul _)) w h⟩
  have total_pos : 0 < l.map (coord sec) Set.univ := by
    rw [Measure.map_apply hc .univ, Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ,
      Measure.prod_prod]
    simp [pos_iff_ne_zero, NeZero.ne]
  obtain ⟨t, -, -, pos, finite⟩ := Measure.exists_subset_measure_lt_top .univ total_pos
  exact ⟨_, measure_eq_div_smul _ _ pos.ne' finite.ne⟩

/-- Lebesgue measure in the coordinates `A = g_u [1, w; 0, D]` is `du dw dD`. -/
private theorem lintegral_block (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) {F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ A, F A ∂lebesgue (n + 1) = ∫⁻ u, ∫⁻ p, F ((sec u).1 * block p.1 p.2) ∂volume.prod (lebesgue n) := by
  have columns := (preserving_transpose.comp (preserving_cons _)).comp
    ((PiLp.volume_preserving_ofLp (Fin (n + 1))).prod (.id (volume : Measure (Fin n → Fin (n + 1) → ℝ))))
  refine (columns.lintegral_comp hF).symm.trans ((lintegral_prod _ (hF.comp columns.measurable).aemeasurable).trans ?_)
  refine lintegral_congr_ae ((Measure.ae_ne _ 0).mono fun u hu => ?_)
  refine ((preserving_columns (sec u)).lintegral_comp
    (hF.comp (columns.measurable.comp measurable_prodMk_left))).symm.trans (lintegral_congr fun p => congrArg F ?_)
  ext i j
  rw [mul_apply]
  cases j using Fin.cases
  · change u i = _
    simpa [block, vecs, Fin.sum_univ_succ] using (congrArg (·.ofLp i) (hs u hu)).symm
  · change ∑ k : Fin (n + 1), _ = _
    exact Finset.sum_congr rfl fun k _ => by cases k using Fin.cases <;> rfl

/-- The Haar measure of `G` in the coordinates `g = g_u g'` is `n/(n+1) du dg'`: a matrix `A = g_u [1, w; 0, D]` of the
cone is brought to `G` by dividing its last `n` columns by `det(D)^(1/n)`. -/
theorem coneMeasure_eq_map (hn : 1 ≤ n) (hm : Measurable sec) (hs : ∀ u ≠ 0, vecs (sec u) 0 = u) :
    coneMeasure (n + 1) =
      ENNReal.ofReal (n / (n + 1)) • (volume.prod (volume.prod (coneMeasure n))).map (coord sec) := by
  refine Measure.ext_of_lintegral _ fun φ hφ => ?_
  let shrink (t : ℝ) := block 0 ((t ^ (n : ℝ)⁻¹)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
  have h_shrink : Measurable fun t => normalize (shrink t) :=
    measurable_normalize.comp (measurable_block.comp (measurable_const.prodMk (by fun_prop)))
  have hG : Measurable fun p : ℝ × SL (n + 1) => φ (p.2 * normalize (shrink p.1)) :=
    hφ.comp (measurable_snd.mul (h_shrink.comp measurable_fst))
  have hF := (hG.fun_comp measurable_polar).indicator measurableSet_det_mem_Ioc
  have hc := hφ.fun_comp (measurable_coord hm)
  have cone := lintegral_cone (Nat.le_add_left 1 n) hG
  simp only [lintegral_mul_right_eq_self, setLIntegral_const, radial_Iic (Nat.le_add_left 1 n)] at cone
  rw [max_eq_left zero_le_one, one_pow, ENNReal.ofReal_one, mul_one, ← lintegral_indicator measurableSet_det_mem_Ioc,
    lintegral_block hs hF] at cone
  rw [← cone, lintegral_smul_measure, lintegral_map hφ (measurable_coord hm), lintegral_prod _ hc.aemeasurable,
    smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u => ?_
  have hu := hc.fun_comp (measurable_prodMk_left (x := u))
  let Φ (h : SL n) := ∫⁻ w, φ (coord sec (u, w, h))
  have hΦ : Measurable Φ := hu.lintegral_prod_left'
  calc _ = ∫⁻ D, {D | D.det ∈ Set.Ioc 0 1}.indicator (fun D => .ofReal D.det * Φ (normalize D)) D ∂lebesgue n := by
        have blocks : Measurable fun p : (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ => (sec u).1 * block p.1 p.2 :=
          measurable_block.const_mul _
        rw [lintegral_prod_symm _ (hF.fun_comp blocks).aemeasurable]
        refine lintegral_congr fun D => ?_
        have det (w) : ((sec u).1 * block w D).det = D.det := by rw [det_mul, (sec u).2, one_mul, det_block]
        simp only [Set.indicator, Set.mem_ofPred_eq, det]
        split_ifs with hD
        swap
        · exact lintegral_zero
        have pos := hD.1
        have scaled (w) : normalize ((sec u).1 * block w D) * normalize (shrink D.det) =
            coord sec (u, (D.det ^ (n : ℝ)⁻¹)⁻¹ • w, normalize D) := by
          rw [← normalize_mul (det w ▸ pos) (by simp [shrink, det_block]; positivity), ← normalize_coe (coord ..),
            mul_assoc, block_mul]
          simp [coord, par, coe_normalize pos, vecMul_smul]
          rfl
        have measurable := hu.fun_comp (measurable_prodMk_right (y := normalize D))
        simp only [scaled]
        rw [← lintegral_map measurable (measurable_const_smul _), Measure.map_addHaar_smul _ (by positivity),
          lintegral_smul_measure, Module.finrank_fin_fun, inv_pow, inv_inv,
          Real.rpow_inv_natCast_pow pos.le (by omega), abs_of_pos pos]
        rfl
    _ = (∫⁻ t in Set.Iic 1, .ofReal t ∂radial n) * ∫⁻ h, Φ h ∂coneMeasure n := by
        rw [lintegral_indicator measurableSet_det_mem_Ioc, ← lintegral_mul_const _ (by fun_prop),
          lintegral_cone hn (G := fun p => .ofReal p.1 * Φ p.2) (by fun_prop)]
        exact lintegral_congr fun t => lintegral_const_mul (.ofReal t) hΦ
    _ = _ := by rw [lintegral_radial hn, lintegral_prod_symm _ hu.aemeasurable]

end QL.Haar
