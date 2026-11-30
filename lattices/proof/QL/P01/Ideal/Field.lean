/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Ideals.Ideals
public import QL.Algo.Field.Given.Ideal
public import QL.P01.Trace.Forms
public import QL.LinAlg.Form.Integer
import QL.Data.Matrix.Definite
import QL.NumberField.Ideal.Iso
import QL.LinAlg.Matrix.Inverse

/-! # Computing with the complex conjugations and the forms `b_θ` of a given number field (Definition 26.2, third
item) -/

public section

namespace QL.NumberFields

open NumberField Module Matrix

section One

variable {K : Type} [Field K] [NumberField K] {ι : Type} {m : ℕ}

/-- `b_θ` on `K` as a bilinear map. -/
@[expose] noncomputable def traceLin (θ : Conjugation K → K) : K →ₗ[ℚ] K →ₗ[ℚ] ℚ :=
  ∑ c, (Algebra.traceForm ℚ K).compl₁₂ (.mulLeft ℚ (θ c)) c.1.toLinearMap

@[simp] theorem traceLin_apply (θ : Conjugation K → K) (x y : K) : traceLin θ x y = traceForm θ x y := by
  simp [traceLin, traceForm, LinearMap.sum_apply]

@[simp] theorem gram_apply (θ : Conjugation K → K) (e : ι → K) (i j) : gram θ e i j = traceForm θ (e i) (e j) := rfl

theorem gram_eq (θ : Conjugation K → K) (e : ι → K) : gram θ e = gramOn (traceLin θ) e :=
  Matrix.ext fun _ _ => (traceLin_apply ..).symm

theorem quad_gram [Fintype ι] (θ : Conjugation K → K) (e : ι → K) (x : ι → ℚ) :
    quad (gram θ e) x = traceForm θ (∑ i, x i • e i) (∑ i, x i • e i) :=
  gram_eq θ e ▸ (quad_gramOn ..).trans (traceLin_apply ..)

theorem ratM_intGram {θ : Conjugation K → K} {e : ι → K} (h : ∀ i j, ∃ z : ℤ, traceForm θ (e i) (e j) = z) :
    ratM (intGram θ e) = gram θ e := by
  ext i j
  obtain ⟨z, hz⟩ := h i j
  simp [intGram, hz]

theorem subDual_eq_dualFam (e : Fin (finrank ℚ K) → K) : subDual e = traceDualBasis e := by
  rw [subDual, div_self (Nat.cast_ne_zero.2 finrank_pos.ne'), one_smul]

theorem subDual_algebraMap {E : Type} [Field E] [NumberField E] [Algebra E K] (d : Fin (finrank ℚ E) → E) (i) :
    subDual (fun j => algebraMap E K (d j)) i = algebraMap E K (traceDualBasis d i) := by
  have deg : (finrank E K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have ratio : (finrank ℚ K / finrank ℚ E : ℚ) = finrank E K := by
    rw [← finrank_mul_finrank ℚ E K, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  have trace : Algebra.traceMatrix ℚ (fun j => algebraMap E K (d j)) = (finrank E K : ℚ) • Algebra.traceMatrix ℚ d := by
    ext j l
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, ← map_mul, ← Algebra.trace_trace (S := E),
      Algebra.trace_algebraMap, map_nsmul]
    simp
  have dual : traceDualBasis (fun j => algebraMap E K (d j)) i =
      (finrank E K : ℚ)⁻¹ • algebraMap E K (traceDualBasis d i) := by
    simp [traceDualBasis, trace, Matrix.inv_smul_of_ne deg, Finset.smul_sum, mul_smul, map_rat_smul]
  rw [subDual, Pi.smul_apply, ratio, dual, smul_inv_smul₀ deg]

/-- `subDual` of a basis `d` of a subfield `E` is the dual basis for the trace form of `E`. -/
theorem exists_subDual {E : Type} [Field E] [NumberField E] [Algebra E K] {d : Fin m → E}
    (hm : m * finrank E K = finrank ℚ K) (li : LinearIndependent ℚ fun i => algebraMap E K (d i)) :
    ∃ d' : Fin m → E, (∀ i, subDual (fun j => algebraMap E K (d j)) i = algebraMap E K (d' i)) ∧
      (∀ i j, Algebra.trace ℚ E (d i * d' j) = if i = j then 1 else 0) ∧
      ∀ x : E, algebraMap E K x = ∑ j, Algebra.trace ℚ E (x * d j) • algebraMap E K (d' j) := by
  obtain rfl : m = finrank ℚ E := Nat.eq_of_mul_eq_mul_right finrank_pos (hm.trans (finrank_mul_finrank ℚ E K).symm)
  have li : LinearIndependent ℚ d := .of_comp (IsScalarTower.toAlgHom ℚ E K).toLinearMap li
  refine ⟨_, subDual_algebraMap d, trace_mul_traceDualBasis li, fun x => ?_⟩
  conv_lhs => rw [← sum_coordsIn (linearIndependent_traceDualBasis li) x]
  simp only [coordsIn_traceDualBasis li, map_sum, map_rat_smul]

theorem twists_ne_zero {I : FractionalIdealOf K} (hI : I ≠ 0) (c) : twists I c ≠ 0 :=
  mul_ne_zero hI (mapIdeal_ne_zero _ hI)

namespace Conjugation.IsBasis

variable {c : Conjugation K} {e : Fin m → K} (h : c.IsBasis e)
include h

theorem isLattice : c.IsLattice (Submodule.span ℤ (Set.range e)) :=
  ⟨Submodule.fg_span (Set.finite_range e), by rw [Submodule.span_span_of_tower, h.span]⟩

theorem mem (i) : e i ∈ c.fix := h.span.le (Submodule.subset_span ⟨i, rfl⟩)

theorem eq_finrank : m = finrank ℚ c.fix :=
  calc m = finrank ℚ (Submodule.span ℚ (Set.range e)) := by rw [finrank_span_eq_card h.indep, Fintype.card_fin]
    _ = finrank ℚ c.fix := by rw [h.span]; rfl

/-- The rank of a lattice in `K^c` is `n / d_c`. -/
theorem mul_deg : m * c.deg = finrank ℚ K := h.eq_finrank ▸ c.finrank_fix

@[sign] theorem pos : 1 ≤ m := h.eq_finrank ▸ finrank_pos

theorem le : m ≤ finrank ℚ K := h.mul_deg ▸ Nat.le_mul_of_pos_right m c.deg_pos

theorem div_eq : (m / finrank ℚ K : ℚ) = (c.deg : ℚ)⁻¹ := by
  rw [← h.mul_deg, Nat.cast_mul, div_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.ne_zero_of_lt h.pos))]

/-- The facts of `exists_subDual` for the subfield `K^c`. -/
private theorem exists_dual : ∃ d' : Fin m → c.fix, (∀ i, subDual e i = d' i) ∧
    (∀ i j, Algebra.trace ℚ c.fix (⟨e i, h.mem i⟩ * d' j) = if i = j then 1 else 0) ∧
    ∀ x : c.fix, (x : K) = ∑ j, Algebra.trace ℚ c.fix (x * ⟨e j, h.mem j⟩) • (d' j : K) :=
  exists_subDual (d := fun i => (⟨e i, h.mem i⟩ : c.fix)) h.mul_deg h.indep

private theorem subDual_mem (i) : subDual e i ∈ c.fix := by
  obtain ⟨d', hd', -⟩ := h.exists_dual
  exact hd' i ▸ (d' i).2

private theorem tr_mul (x : c.fix) (i) : c.tr (ι₀ (x * e i : K)) = Algebra.trace ℚ c.fix (x * ⟨e i, h.mem i⟩) := by
  rw [← c.tr_emb, MulMemClass.coe_mul]

private theorem tr_subDual_mul (i j) : c.tr (ι₀ (subDual e j * e i)) = if i = j then 1 else 0 := by
  obtain ⟨d', hd', dual, -⟩ := h.exists_dual
  rw [hd', h.tr_mul, mul_comm, dual, apply_ite Rat.cast, Rat.cast_one, Rat.cast_zero]

/-- An element of `K^c` is determined by the numbers `Tr_c(x e_j)`. -/
private theorem eq_sum_subDual {x : K} (hx : x ∈ c.fix) {z : Fin m → ℚ} (hz : ∀ j, c.tr (ι₀ (x * e j)) = z j) :
    x = ∑ j, z j • subDual e j := by
  obtain ⟨d', hd', -, expand⟩ := h.exists_dual
  have coord (j) : Algebra.trace ℚ c.fix (⟨x, hx⟩ * ⟨e j, h.mem j⟩) = z j := by
    rw [← Rat.cast_inj (α := ℝ), ← h.tr_mul, hz]
  simpa only [coord, ← hd'] using expand ⟨x, hx⟩

theorem sum_subDual_mem (z : Fin m → ℚ) : ∑ i, z i • subDual e i ∈ c.fix :=
  sum_mem fun i _ => c.fix.toSubmodule.smul_mem _ (h.subDual_mem i)

theorem tr_sum_subDual (z : Fin m → ℚ) (i) : c.tr (ι₀ ((∑ j, z j • subDual e j) * e i)) = z i := by
  simp [Finset.sum_mul, emb_rat_smul, h.tr_subDual_mul, -map_mul]

/-- `subDual e` is a basis of the trace dual of the lattice with the basis `e`. -/
theorem mem_traceDual {x : K} :
    x ∈ c.traceDual (Submodule.span ℤ (Set.range e)) ↔ ∃ z : Fin m → ℤ, x = ∑ i, (z i : ℚ) • subDual e i := by
  constructor
  · rintro ⟨hx, integral⟩
    choose z hz using fun i => integral _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨z, h.eq_sum_subDual hx (by simpa using hz)⟩
  · rintro ⟨z, rfl⟩
    refine ⟨h.sum_subDual_mem _, fun y hy => ?_⟩
    obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
    refine ⟨∑ i, w i * z i, ?_⟩
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_zsmul, h.tr_sum_subDual]
    simp

end Conjugation.IsBasis

section
variable {θ ω : Conjugation K → K}

/-- The Gram matrix of a positive definite form `b_θ`. -/
theorem posDef_gram [Fintype ι] (h : InV (embV θ)) (pos : ∀ x ≠ 0, 0 < traceForm θ x x) {e : ι → K}
    (li : LinearIndependent ℚ e) : (gram θ e).PosDef :=
  gram_eq θ e ▸ posDef_gramOn (by simpa using fun i j => traceForm_comm h _ _) li (by simpa using fun x _ => pos x)

/-- An inequality `a b_ω ≤ b b_θ` between forms, on Gram matrices. -/
theorem posSemidef_gram_sub [Fintype ι] (hω : InV (embV ω)) (hθ : InV (embV θ)) {a b : ℚ} (e : ι → K) :
    (b • gram θ e - a • gram ω e).PosSemidef ↔
      ∀ x ∈ Submodule.span ℚ (Set.range e), a * traceForm ω x x ≤ b * traceForm θ x x := by
  have symm (x y) : (b • traceLin θ - a • traceLin ω) x y = (b • traceLin θ - a • traceLin ω) y x := by
    simp [traceForm_comm hω x, traceForm_comm hθ x]
  simpa [gram_eq, gramOn_sub, gramOn_smul] using posSemidef_gramOn (e := e) fun i j => symm _ _

variable [GaloisOverReal K]

theorem IsOmega.traceForm_bounds (h : IsOmega (embV ω)) (x : K) :
    7 / 8 * canonicalNorm x ^ 2 ≤ traceForm ω x x ∧ traceForm ω x x ≤ 9 / 8 * canonicalNorm x ^ 2 := by
  simpa only [form_embV, norm_emb] using h.bounds (ι₀ x)

theorem IsOmega.traceForm_pos (h : IsOmega (embV ω)) {x : K} (hx : x ≠ 0) : 0 < traceForm ω x x := by
  simpa using h.pos IsOmega.lt_one ((emb_injective.ne_iff' (map_zero _)).2 hx)

theorem IsOmega.traceForm_nonneg (h : IsOmega (embV ω)) (x : K) : 0 ≤ traceForm ω x x :=
  Rat.cast_nonneg.1 (le_trans (by positivity) (h.traceForm_bounds x).1)

theorem IsOmega.posDef_innGram (h : IsOmega (embV ω)) {e : Fin m → K} (li : LinearIndependent ℚ e) :
    (innGram ω e).PosDef := by
  obtain _ | m := m
  · exact posDef_iff_quad.2 ⟨Subsingleton.elim .., fun x hx => absurd (Subsingleton.elim ..) hx⟩
  · have hn : 0 < finrank ℚ K := finrank_pos
    exact (posDef_gram h.inV (fun _ => h.traceForm_pos) li).smul (by positivity)

end

variable [Based K]

theorem Conjugation.isBasis_cut (c : Conjugation K) {I : FractionalIdealOf K} (hI : I ≠ 0) :
    c.IsBasis (zBasis (c.cut I)) := by
  have lattice : c.IsLattice (c.cut I) := c.isLattice_cut hI
  refine ⟨(isBasis_zBasis lattice.fg).indep, ?_⟩
  rw [← Submodule.span_span_of_tower ℤ, ← lattice.span]
  exact congrArg (fun X : Submodule ℤ K => Submodule.span ℚ (X : Set K)) (isBasis_zBasis lattice.fg).spannedLattice_eq

/-! ## Heights -/

section Heights

variable {a b : ℕ} {θ : Conjugation K → K} {S : K → Prop} {e : Fin m → K}

local notation "n" => finrank ℚ K

omit [Based K] in
theorem card_conj_le : Fintype.card (Conjugation K) ≤ n :=
  (Fintype.card_le_of_injective (fun c : Conjugation K => c.1) Subtype.val_injective).trans AlgEquiv.card_le

omit [Based K] in
private theorem htOn_div {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) : HtOn n (· = (x / y : ℚ)) := by
  obtain rfl | pos := y.eq_zero_or_pos
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ e => by simpa [e] using Tame.zero⟩
  exact .of_tame (.of_mul_eq (z := x) pos (by push_cast; field_simp)) pos (hy.trans Nat.lt_two_pow_self.le)
    (hx.trans Nat.lt_two_pow_self.le)

theorem htOn_traceForm (hθ : HtOn a fun x => ∃ c, x = θ c) (hS : HtOn b S) :
    HtOn (2 * n + a + 2 * b) fun q => ∃ x y, S x ∧ S y ∧ q = traceForm θ x y := by
  refine ((((hθ.mul hS).mul hS.aut).trace.sum n).mono ?_).of_le (by omega)
  rintro _ ⟨x, y, hx, hy, rfl⟩
  refine ⟨Finset.univ.toList.map fun c => Algebra.trace ℚ K (θ c * x * c.1 y), ?_, List.forall_mem_map.2 fun c _ => ?_,
    (Finset.sum_map_toList ..).symm⟩
  · simpa using card_conj_le.trans Nat.lt_two_pow_self.le
  · exact ⟨_, ⟨_, _, ⟨_, _, ⟨c, rfl⟩, hx, rfl⟩, ⟨y, c.1, hy, rfl⟩, rfl⟩, rfl⟩

theorem ht_gram {e : ι → K} (hθ : HtOn a fun x => ∃ c, x = θ c) (he : HtOn b fun x => ∃ i, x = e i) :
    Ht (2 * n + a + 2 * b) (gram θ e) :=
  (htOn_traceForm hθ he).ht fun i j => ⟨_, _, ⟨i, rfl⟩, ⟨j, rfl⟩, gram_apply ..⟩

theorem ht_innGram (le : m ≤ n) (hθ : HtOn a fun x => ∃ c, x = θ c) (he : HtOn b fun x => ∃ i, x = e i) :
    Ht (3 * n + a + 2 * b) (innGram θ e) :=
  Ht.mono (((htOn_div le le_rfl).mul (ht_gram hθ he)).ht fun i j => ⟨_, _, rfl, ⟨i, j, rfl⟩, rfl⟩) (by omega)

theorem htOn_subDual (le : m ≤ n) (he : HtOn b fun x => ∃ i, x = e i) :
    HtOn (5 * n * (b + n)) fun x => ∃ i, x = subDual e i := by
  obtain ⟨d, -, hd, -⟩ := exists_degree_eq_succ K
  have traces : Ht (n + (b + b)) (Algebra.traceMatrix ℚ e) :=
    (he.mul he).trace.ht fun i j => ⟨_, ⟨_, _, ⟨i, rfl⟩, ⟨j, rfl⟩, rfl⟩, rfl⟩
  have dual := (HtOn.ratCast' (K := K) traces.inv).dot (ν := Fin m) he
    ((Fintype.card_fin m).trans_le (le.trans Nat.lt_two_pow_self.le))
  refine (((htOn_div le_rfl le).ratCast'.mul dual).mono ?_).of_le ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨_, traceDualBasis e i, ⟨_, rfl, rfl⟩, ⟨_, e, fun j => ⟨_, ⟨i, j, rfl⟩, rfl⟩, (⟨·, rfl⟩), ?_⟩,
      Rat.smul_def ..⟩
    simp [traceDualBasis, dotProduct, Rat.smul_def]
  · grw [Fintype.card_fin, le, hd]
    ring_nf
    omega

/-- The height of the basis of `I ∩ K^c`; this group contains `(q₂ / q₁) (x + c(x))` for `x` in the basis of `𝓞_K`. -/
theorem Conjugation.htOn_cut (c : Conjugation K) {I : FractionalIdealOf K} {q₁ q₂ : ℕ} (h : Between I q₁ q₂)
    (h₁ : q₁ ∈ Set.Ioc 0 (2 ^ a)) (h₂ : q₂ ∈ Set.Ioc 0 (2 ^ a)) :
    HtOn (2 * n * (2 * a + 5 * leafCount (1 : K))) fun x => ∃ j, x = zBasis (c.cut I) j := by
  have fg : (c.cut I).FG := (fg_grp I).of_le inf_le_left
  have den : zDen (c.cut I) ≤ 2 ^ a := (Nat.le_of_dvd h₁.1 (zDen_dvd fg fun x hx j =>
    TableAlg.natCast_mul_mem_order.1 (h.up x hx.1) j)).trans h₁.2
  have pos₁ := h₁.1
  have pos₂ := h₂.1
  let t i : K := basisQ K i + c.1 (basisQ K i)
  have tame i : Tame 1 (2 ^ (leafCount (1 : K) + 1)) (t i) :=
    ((TableAlg.tame_basis 1 i).add ((TableAlg.tame_basis 1 i).aut c.1)).mono dvd_rfl (by omega)
  have degree := TableAlg.dim_le_leafCount (1 : K)
  have : 0 < n := finrank_pos
  suffices coords : HtOn (4 * n * (a + 2 * leafCount (1 : K))) fun q => ∃ j l, q = coordQ (zBasis (c.cut I) j) l from
    (coords.of_coord.mono fun _ ⟨j, e⟩ l => ⟨j, l, e ▸ rfl⟩).of_le
      (by nlinarith [TableAlg.dim_add_head_le (1 : K)])
  refine ⟨_, zDen_pos fg, den.trans (Nat.pow_le_pow_right two_pos (by nlinarith)), ?_⟩
  rintro _ ⟨j, l, rfl⟩
  refine tame_rat.2 ⟨(zDen_spec fg).2 _ ((isBasis_zBasis fg).mem j) l, ((abs_zBasis_le_of_span fg den
    (c := a + (2 * leafCount (1 : K) + 1)) (s := Set.range fun i => (q₂ / q₁ : ℚ) • t i) ?_ (fun x hx => ?_) ?_ j
      l).trans
    ?_).trans_eq (Nat.cast_pow 2 _).symm⟩
  · rintro _ ⟨i, rfl⟩
    have integral : IsIntegral ℤ ((1 : ℕ) * t i) := (tame i).den
    obtain ⟨y, hy, e⟩ := h.low (t i) (by simpa using integral)
    have eq : (q₂ / q₁ : ℚ) • t i = y := by
      rw [Rat.smul_def, Rat.cast_div, div_mul_eq_mul_div, div_eq_iff (by simpa using pos₁.ne'), mul_comm y]
      exact_mod_cast e
    exact ⟨show _ • t i ∈ I from eq.symm ▸ hy, c.mem_fix.2 (by rw [map_rat_smul, map_add, c.apply_apply, add_comm])⟩
  · refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨fun i => coordQ x i * q₁ / (2 * q₂), ?_⟩
    calc _ = (1 / 2 : ℚ) • ∑ i, coordQ x i • t i := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [smul_smul, smul_smul]
            congr 1
            field_simp
      _ = (1 / 2 : ℚ) • (x + c.1 x) := by
          conv_rhs => rw [← (basisQ K).sum_equivFun x]
          simp only [t, smul_add, Finset.sum_add_distrib, map_sum, map_rat_smul]
      _ = x := by rw [c.mem_fix.1 hx.2, ← two_smul ℚ, smul_smul]; simp
  · rintro _ ⟨i, rfl⟩ l
    obtain ⟨_, -, -, coords⟩ := (HtOn.of_tame (tame i) one_pos Nat.one_le_two_pow le_rfl).coord 1
    have ratio : (q₂ / q₁ : ℚ) ≤ 2 ^ a := (div_le_self (by positivity) (mod_cast pos₁)).trans (mod_cast h₂.2)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity), pow_add, two_mul, add_assoc]
    gcongr
    exact_mod_cast (tame_rat.1 (coords _ ⟨_, l, rfl, rfl⟩)).2
  · exact pow_le_pow_right₀ one_le_two (show n + a * (2 * n) + n * (n + _) ≤ _ by nlinarith)

end Heights

theorem Conjugation.leafCount_le (c : Conjugation K) : leafCount c ≤ 18 * finrank ℚ K ^ 2 * leafCount (1 : K) := by
  obtain ⟨n, s, hn, hs⟩ := exists_degree_eq_succ K
  have image j : leafCount (c.1 (basisQ K j)) ≤ _ :=
    (HtOn.of_tame ((TableAlg.tame_basis 1 j).aut c.1) one_pos Nat.one_le_two_pow le_rfl).leafCount_le_dim rfl
  refine (leafCount_fin_fun_le image).trans ?_
  rw [hn, hs]
  ring_nf
  omega

scoped instance : Enc.Injective (Conjugation K) where
  inj c c' h := by
    have images : (fun j => c.1 (basisQ K j)) = fun j => c'.1 (basisQ K j) := Enc.Injective.inj h
    exact Subtype.ext (AlgEquiv.toLinearMap_injective ((basisQ K).ext (congrFun images)))

/-- The test on the Gram matrices decides (Two-sided bound). -/
theorem twoSidedOn_iff {ω θ : Conjugation K → K} {T : ℚ} :
    TwoSidedOn (gram ω (basisQ K)) T (gram θ (basisQ K)) ↔ TwoSided ω T θ := by
  have onto : Function.Surjective fun z : Fin (finrank ℚ K) → ℚ => ∑ i, z i • basisQ K i := fun x =>
    ⟨_, (basisQ K).sum_equivFun x⟩
  simp only [TwoSidedOn, TwoSided, onto.forall, ← quad_gram]
  simp [quad_apply, sub_mulVec, smul_mulVec]

end One

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)] {x y : ∀ i, K i}
  {c : ∀ i, Conjugation (K i)} {I : ∀ i, FractionalIdealOf (K i)} {m : Γ.ι → ℕ} {e : ∀ i, Fin (m i) → K i}

@[poly] theorem poly_sum_smul {z : ∀ i, Fin (m i) → ℚ} (h1 : Poly Γ fun i => (1 : K i)) (hz : Poly Γ z)
    (he : Poly Γ e) : Poly Γ fun i => ∑ j, z i j • e i j := by
  refine .resize_htOn h1 ((hz.leafCount.add he.leafCount).add hz.leafCount) (fun i => ?_) (by poly)
  exact ((HtOn.values (z i)).ratCast'.dot (.values (e i)) (card_le_two_pow_leafCount (z i))).mono fun _ eq =>
    ⟨fun j => z i j, e i, fun j => ⟨_, ⟨j, rfl⟩, rfl⟩, (⟨·, rfl⟩), by simpa only [Rat.smul_def, dotProduct] using eq⟩

@[poly] theorem poly_conj_apply (h1 : Poly Γ fun i => (1 : K i)) (hc : Poly Γ c) (hx : Poly Γ x) :
    Poly Γ fun i => (c i).1 (x i) := by
  have images : Poly Γ fun i j => (c i).1 (basisQ (K i) j) := hc
  have expand (i) : ∑ j, coordQ (x i) j • (c i).1 (basisQ (K i) j) = (c i).1 (x i) := by
    conv_rhs => rw [← (basisQ (K i)).sum_equivFun (x i)]
    simp only [map_sum, map_rat_smul]
  refine .resize ((poly_sum_smul h1 (TableAlg.poly_coord hx) images).congr expand)
    (PBd.of_le (n := fun i => 16 * leafCount (x i) + 6 * leafCount (c i) * (leafCount (x i) + 1)) (by poly) fun i => ?_)
  have degree : finrank ℚ (K i) ≤ leafCount (c i) := (Enumeration.card_fin _).ge.trans (card_lt_leafCount _).le
  grw [(HtOn.elem (x i)).aut.leafCount_le_dim ⟨_, _, rfl, rfl⟩, TableAlg.leafCount_one_le (x i), degree]
  omega

/-- `I ∩ K^c` is the kernel of `c - 1` on `I`. -/
@[poly] theorem poly_cut (h1 : Poly Γ fun i => (1 : K i)) (hc : Poly Γ c) (hI : Poly Γ I) :
    Poly Γ fun i => (c i).cut (I i) := by
  let f (i) : K i →ₗ[ℤ] K i := ((c i).1.toLinearMap - .id).restrictScalars ℤ
  have apply (i x) : f i x = (c i).1 x - x := by simp [f]
  have kernel (i) : grp (I i) ⊓ LinearMap.ker (f i) = (c i).cut (I i) := by
    ext
    simp [apply, Conjugation.cut, Conjugation.mem_fix, sub_eq_zero]
  have values : Poly (Γ.all K) fun p => f p.1 p.2.1 := by
    simp only [apply]
    exact .ring_sub (poly_conj_apply h1.weaken hc.weaken .var) .var
  exact (Poly.zinf_ker h1.ring_zero hI values fun _ => fg_grp _).congr kernel

@[poly] theorem poly_mapIdeal (h1 : Poly Γ fun i => (1 : K i)) (hc : Poly Γ c) (hI : Poly Γ I) :
    Poly Γ fun i => mapIdeal (c i).1 (I i) := by
  let f (i) : K i →ₗ[ℤ] K i := (c i).1.toLinearMap.restrictScalars ℤ
  have values : Poly (Γ.all K) fun p => f p.1 p.2.1 := poly_conj_apply h1.weaken hc.weaken .var
  have image (i) : (grp (I i)).map (f i) = grp (mapIdeal (c i).1 (I i)) := by
    ext x
    simp [f, mem_mapIdeal, ← AlgEquiv.eq_symm_apply]
  exact (Poly.zmap h1.ring_zero hI values fun _ => fg_grp _).of_enc fun i => congrArg enc (image i)

section
variable (h1 : Poly Γ fun i => (1 : K i)) (le : ∀ i, m i ≤ finrank ℚ (K i))
include h1 le

/-- The indices of a family of at most `n` elements. -/
theorem enum_of_le (he : Poly Γ e) : PolyEnum Γ fun i => Fin (m i) :=
  he.enum_of_fun.resize ((enum_degree h1).leafCount.of_le fun i => leafCount_finRange_mono (le i))

@[poly] theorem poly_subDual (he : Poly Γ e) : Poly Γ fun i => subDual (e i) := by
  refine .resize (by poly [subDual]) (PBd.of_le (by poly) fun i => HtOn.leafCount_family_le (le i)
    (m := 5 * (leafCount (e i) + 1)) ((htOn_subDual (le i) (.values _)).of_le ?_))
  obtain ⟨n, -, hn, -⟩ := exists_degree_eq_succ (K i)
  rw [hn]
  ring_nf
  omega

end

variable [∀ i, Enumeration (Conjugation (K i))] {θ ω : ∀ i, Conjugation (K i) → K i}

@[poly_fwd] theorem un_conjCount (h : PolyEnum Γ fun i => Conjugation (K i)) :
    PolyU Γ fun i => conjugationCount (K i) :=
  h.enumCard.congr fun _ => congrArg UnaryNumber.mk ((Enumeration.card_eq _).trans conjCount_eq.symm)

/-- Families indexed by the complex conjugations, of which there are at most `n`. -/
theorem small_family {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop}
    (hk : PolyEnum Γ fun i => Conjugation (K i)) (hn : PBd Γ fun i => finrank ℚ (K i)) (h : Small Γ α P) :
    Small Γ (fun i => Conjugation (K i) → α i) fun i f => ∀ c, P i (f c) :=
  have ⟨_, hm, le⟩ := h
  .of_le (hk.leafCount.add (hn.mul hm)) fun i f hf => (leafCount_fun_le f fun c => le i _ (hf c)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Enumeration.card_eq _).trans_le card_conj_le)) _)

@[poly] theorem poly_twists (h1 : Poly Γ fun i => (1 : K i)) (hk : PolyEnum Γ fun i => Conjugation (K i))
    (hI : Poly Γ I) :
    Poly Γ fun i => twists (I i) :=
  hI.share fun hI => .lam hk.weaken (poly_ideal_mul h1.weaken.weaken hI.weaken
    (poly_mapIdeal h1.weaken.weaken .var hI.weaken))

private theorem poly_images (h1 : Poly Γ fun i => (1 : K i)) (hk : PolyEnum Γ fun i => Conjugation (K i))
    (hy : Poly Γ y) :
    Poly Γ fun i (c : Conjugation (K i)) => c.1 (y i) := .lam hk (poly_conj_apply h1.weaken .var hy.weaken)

/-- The form, from the images `c(y)`. -/
private theorem poly_traceForm (hθ : Poly Γ θ) (hx : Poly Γ x) (hy : PBd Γ fun i => leafCount (y i))
    (images : Poly Γ fun i (c : Conjugation (K i)) => c.1 (y i)) : Poly Γ fun i => traceForm (θ i) (x i) (y i) :=
  .resize_htOn (.const 1)
    (m := fun i => 2 * finrank ℚ (K i) + leafCount (θ i) + 2 * (leafCount (x i) + leafCount (y i)))
    (by poly) (fun _ => (htOn_traceForm (.values _) ((HtOn.elem _).union (.elem _))).mono fun _ e =>
      ⟨_, _, .inl rfl, .inr rfl, e⟩)
    (.finset_sum (.const 1) (.finset_univ hθ.enum_of_fun) (TableAlg.poly_trace
      (((hθ.weaken.app .var).ring_mul hx.weaken).ring_mul (images.weaken.app .var))))

private theorem poly_gram_of_images (hθ : Poly Γ θ) (he : Poly Γ e)
    (images : Poly Γ fun i j (c : Conjugation (K i)) => c.1 (e i j)) : Poly Γ fun i => gram (θ i) (e i) :=
  have entry : Poly (Γ.all fun i => Fin (m i) × Fin (m i)) fun p =>
      traceForm (θ p.1) (e p.1 p.2.1.1) (e p.1 p.2.1.2) :=
    poly_traceForm hθ.weaken (he.weaken.app Poly.var.fst) (he.weaken.app Poly.var.snd).leafCount
      (images.weaken.app Poly.var.snd)
  .matrix_ext he.enum_of_fun he.enum_of_fun entry

section
variable (h1 : Poly Γ fun i => (1 : K i)) (le : ∀ i, m i ≤ finrank ℚ (K i))
include h1 le

private theorem resize_gram {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} (hθ : Poly Γ θ) (he : Poly Γ e)
    (ht : ∀ i, Ht (3 * finrank ℚ (K i) + leafCount (θ i) + 2 * leafCount (e i)) (A i)) (hA : Poly Γ A) : Poly Γ A := by
  refine hA.resize (PBd.of_le (by poly) fun i => Ht.leafCount_le_of_degree (K := K i)
    (m := 3 + leafCount (θ i) + 2 * leafCount (e i)) ((ht i).mono ?_) (le i) (le i))
  obtain ⟨n, -, hn, -⟩ := exists_degree_eq_succ (K i)
  rw [hn]
  ring_nf
  omega

/-- The images `c(e_j)` are computed once. -/
@[poly] theorem poly_gram (hθ : Poly Γ θ) (he : Poly Γ e) : Poly Γ fun i => gram (θ i) (e i) :=
  have images : Poly Γ fun i j (c : Conjugation (K i)) => c.1 (e i j) :=
    .lam he.enum_of_fun (poly_images h1.weaken hθ.enum_of_fun.weaken (he.weaken.app .var))
  resize_gram h1 le hθ he (fun _ => (ht_gram (.values _) (.values _)).mono (by omega))
    (images.share fun images => poly_gram_of_images hθ.weaken he.weaken images)

omit le in
/-- On the given basis the images are the matrices by which the complex conjugations are given. -/
theorem poly_gram_basis (hθ : Poly Γ θ) : Poly Γ fun i => gram (θ i) (basisQ (K i)) :=
  have matrix : Poly ((Γ.all fun i => Fin (finrank ℚ (K i))).all fun p => Conjugation (K p.1))
      fun p j => p.2.1.1 (basisQ (K p.1.1) j) := .var
  have images : Poly Γ fun i j (c : Conjugation (K i)) => c.1 (basisQ (K i) j) :=
    .lam (enum_degree h1) (.lam hθ.enum_of_fun.weaken (matrix.app Poly.var.weaken))
  have basis : Poly Γ fun i => ⇑(basisQ (K i)) := TableAlg.poly_basis h1
  resize_gram h1 (fun _ => le_rfl) hθ basis (fun _ => (ht_gram (.values _) (.values _)).mono (by omega))
    (poly_gram_of_images hθ basis images)

@[poly] theorem poly_intGram (hθ : Poly Γ θ) (he : Poly Γ e) : Poly Γ fun i => intGram (θ i) (e i) := by poly [intGram]

@[poly] theorem poly_innGram (hω : Poly Γ ω) (he : Poly Γ e) : Poly Γ fun i => innGram (ω i) (e i) :=
  resize_gram h1 le hω he (fun i => ht_innGram (le i) (.values _) (.values _))
    (by poly [innGram, poly_gram h1 le hω he])

end

/-- Proof of 30.2, Step 1: that a quadratic form over `ℚ` is positive semidefinite is tested in polynomial time. -/
private theorem poly_forall_quad_nonneg {A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} (hA : Poly Γ A) :
    Poly Γ fun i => ∀ x, 0 ≤ quad (A i) x := by
  have double i x : quad (A i + (A i)ᵀ) x = 2 * quad (A i) x := by
    rw [quad_apply, add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_comm x (x ᵥ* A i), ← dotProduct_mulVec]
    exact (two_mul _).symm
  have symmetric : Poly Γ fun i => A i + (A i)ᵀ := hA.share fun hA => hA.matrix_add hA.transpose_sq
  exact symmetric.posSemidef.congr_iff fun i => by
    simp [posSemidef_iff_quad, isSymm_add_transpose_self, double]

@[poly] theorem poly_twoSidedOn {Ω Θ : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} {T : Γ.ι → ℚ} (hΩ : Poly Γ Ω)
    (hT : Poly Γ T) (hΘ : Poly Γ Θ) : Poly Γ fun i => TwoSidedOn (Ω i) (T i) (Θ i) :=
  have lower : Poly Γ fun i => Θ i - (2 / 3 * T i) • Ω i := by poly
  have upper : Poly Γ fun i => (4 / 3 * T i) • Ω i - Θ i := by poly
  ((poly_forall_quad_nonneg lower).and' (poly_forall_quad_nonneg upper)).congr_iff fun _ => forall_and.symm

end QL.NumberFields
