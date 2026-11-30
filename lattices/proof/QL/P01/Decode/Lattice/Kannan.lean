/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Module.Lines
public import QLStatement.P01.Lemmas.Data.Embedding
import QL.Lattice.Euclid.Sub.Extension
import QL.Lattice.Euclid.Integer.Points
public import QL.Algebra.Negacyclic.Embed

/-! # Kannan's embedding for module lattices (Definition 11.9, Lemma 11.10) -/

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {n : ℕ} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {t y : F} {w : ℝ} {h : ℕ}
  {c : EuclideanSpace ℝ (Fin n)} {u : EmbSpace F n}

omit [InnerProductSpace ℝ F] in
/-- PAPER. P01 Definition 11.9: `‖(y, c)‖² = ‖y‖² + w² ‖c‖²`. -/
public theorem norm_embVec_sq (w : ℝ) (y : F) (c : EuclideanSpace ℝ (Fin n)) :
    ‖embVec w y c‖ ^ 2 = ‖y‖ ^ 2 + w ^ 2 * ‖c‖ ^ 2 := by
  simp [embVec, WithLp.prod_norm_sq_eq_of_L2, norm_smul, mul_pow]

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] in
@[simp] public theorem fst_embVec (w : ℝ) (y : F) (c : EuclideanSpace ℝ (Fin n)) : (embVec w y c).fst = y := rfl

public theorem lastCoord_apply (w : ℝ) (u : EmbSpace F n) : lastCoord w u = w⁻¹ • u.snd := rfl

public theorem lastCoord_embVec (hw : w ≠ 0) (y : F) (c : EuclideanSpace ℝ (Fin n)) : lastCoord w (embVec w y c) = c :=
  inv_smul_smul₀ hw c

public theorem embVec_lastCoord (hw : w ≠ 0) (u : EmbSpace F n) : embVec w u.fst (lastCoord w u) = u := by
  rw [embVec, lastCoord_apply, smul_inv_smul₀ hw]; rfl

public theorem embInl_apply (w : ℝ) (y : F) : embInl n y = embVec w y 0 := by simp [embVec, embInl]

public theorem embInr_apply (w : ℝ) (c : EuclideanSpace ℝ (Fin n)) : embInr F w c = embVec w 0 c := rfl

omit [InnerProductSpace ℝ F] in
public theorem embVec_add (w : ℝ) (y y' : F) (c c' : EuclideanSpace ℝ (Fin n)) :
    embVec w y c + embVec w y' c' = embVec w (y + y') (c + c') := by simp [embVec, ← WithLp.toLp_add]

omit [InnerProductSpace ℝ F] in
public theorem embVec_sub (w : ℝ) (y y' : F) (c c' : EuclideanSpace ℝ (Fin n)) :
    embVec w y c - embVec w y' c' = embVec w (y - y') (c - c') := by simp [embVec, ← WithLp.toLp_sub, smul_sub]

@[simp] public theorem norm_embInl (y : F) : ‖embInl n y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), embInl_apply 1, norm_embVec_sq]; simp

public theorem norm_embInr (hw : 0 ≤ w) (c : EuclideanSpace ℝ (Fin n)) : ‖embInr F w c‖ = w * ‖c‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), embInr_apply, norm_embVec_sq]; simp [mul_pow]

/-- The map `z` has norm at most `1/w`. -/
public theorem norm_lastCoord_le (hw : 0 < w) (u : EmbSpace F n) : ‖lastCoord w u‖ ≤ w⁻¹ * ‖u‖ := by
  rw [lastCoord_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact WithLp.norm_snd_le _ _

public theorem mem_img_embInl (hw : w ≠ 0) : u ∈ linearImage (embInl n) Λ ↔ u.fst ∈ Λ ∧ lastCoord w u = 0 := by
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨_, h1, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, by simp [lastCoord_apply, embInl]⟩
  · rw [LinearMap.restrictScalars_apply, embInl_apply w, ← h2, embVec_lastCoord hw]

variable [NeZero n]

public theorem embZeta_pow_embVec (l : ℕ) (w : ℝ) (y : F) (c : EuclideanSpace ℝ (Fin n)) :
    (embZeta n ζ ^ l) (embVec w y c) = embVec w ((ζ ^ l) y) ((zetaIso n ^ l) c) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [add_comm l, pow_add_apply, ih, pow_one]
    simp [embZeta, embVec]

public theorem mem_overSubring : u ∈ overSubring n w h ↔ lastCoord w u ∈ subring n h := Iff.rfl

/-- The action `c ↦ c t` of `R_ℝ` on a vector `t`. -/
@[expose] public noncomputable def ringAct (ζ : F ≃ₗᵢ[ℝ] F) (t : F) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.constr ℝ fun i => (ζ ^ (i : ℕ)) t

omit [NeZero n] in
public theorem ringAct_apply (c : EuclideanSpace ℝ (Fin n)) : ringAct ζ t c = ∑ i, c i • (ζ ^ (i : ℕ)) t := by
  simp [ringAct]

public theorem ringAct_pow (ht : (ζ ^ n) t = -t) (l : ℕ) : ringAct ζ t ((zetaIso n ^ l) (ringOne n)) = (ζ ^ l) t := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases lt_or_ge l n with hl | hl
    · simp [zetaIso_pow_single ⟨l, hl⟩, ringAct_apply]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hl
      simp only [pow_add_apply, ht, zetaIso_pow_card, map_neg, ih i (by have := NeZero.pos n; omega)]

/-- `R_h` consists of the integer vectors whose coordinates vanish off the multiples of `2^h`. -/
public theorem mem_subring (hh : 2 ^ h ∣ n) :
    c ∈ subring n h ↔ c ∈ integerLattice (Fin n) ∧ ∀ j : Fin n, ¬2 ^ h ∣ (j : ℕ) → c j = 0 := by
  obtain ⟨m, hm⟩ := hh
  have h0 : 0 < m := Nat.pos_of_ne_zero fun e => NeZero.ne n (by simp [hm, e])
  have key (j : Fin n) (i : ℕ) (e : (j : ℕ) = 2 ^ h * i) :
      ((zetaIso n ^ 2 ^ h) ^ i) (ringOne n) = EuclideanSpace.single j 1 := by rw [← pow_mul, ← e, zetaIso_pow_single]
  refine ⟨fun hc => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [subring, cyc_eq_span h0 (by rw [← pow_mul, ← hm, zetaIso_pow_card])] at hc
    induction hc using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      have hi : 2 ^ h * i < n := hm ▸ Nat.mul_lt_mul_of_pos_left i.2 (by positivity)
      simp only [key ⟨_, hi⟩ i rfl]
      refine ⟨fun j => ⟨if j = ⟨_, hi⟩ then 1 else 0, by simp⟩, fun j hj => ?_⟩
      simpa using fun e => hj (by simp [e])
    | zero => simp
    | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, fun j hj => by simp [a.2 j hj, b.2 j hj]⟩
    | smul _ _ _ a => exact ⟨Submodule.smul_mem _ _ a.1, fun j hj => by simp [a.2 j hj]⟩
  · rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr c]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    by_cases hj : 2 ^ h ∣ (j : ℕ)
    · obtain ⟨⟨z, hz⟩, i, hi⟩ := And.intro (h1 j) hj
      rw [hz, Int.cast_smul_eq_zsmul, ← key j i hi]
      exact Submodule.smul_mem _ _ (pow_apply_mem_cyc _ _ i)
    · simp [h2 j hj]

public theorem subring_zero : subring n 0 = integerLattice (Fin n) := by
  ext; simp [mem_subring]

public theorem ringOne_mem_subring : ringOne n ∈ subring n h := mem_cyc_self _ _

/-- The map `c ↦ (c t, c)`. -/
noncomputable def embGraph (ζ : F ≃ₗᵢ[ℝ] F) (t : F) (w : ℝ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EmbSpace F n :=
  embInl n ∘ₗ ringAct ζ t + embInr F w

omit [NeZero n] in
theorem embGraph_apply : embGraph ζ t w c = embVec w (ringAct ζ t c) c := by
  simp [embGraph, embInl_apply w, embInr_apply, embVec_add]

theorem cyc_embVec (ht : (ζ ^ n) t = -t) :
    cyc (embZeta n ζ ^ 2 ^ h) (embVec w t (ringOne n)) = linearImage (embGraph ζ t w) (subring n h) := by
  rw [linearImage, subring, cyc, cyc, Submodule.map_span, ← Set.range_comp]
  congr 2
  funext i
  simp only [Function.comp_apply, LinearMap.restrictScalars_apply, embGraph_apply, ← pow_mul, ringAct_pow ht,
    embZeta_pow_embVec]

theorem mem_sup_cyc (ht : (ζ ^ n) t = -t) (hw : w ≠ 0) :
    u ∈ linearImage (embInl n) Λ ⊔ cyc (embZeta n ζ ^ 2 ^ h) (embVec w t (ringOne n)) ↔
      lastCoord w u ∈ subring n h ∧ u.fst - ringAct ζ t (lastCoord w u) ∈ Λ := by
  rw [cyc_embVec ht, Submodule.mem_sup]
  refine ⟨?_, fun ⟨h1, h2⟩ => ⟨_, ⟨_, h2, rfl⟩, _, ⟨_, h1, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    simpa [embGraph_apply, embInl_apply w, embVec_add, lastCoord_embVec hw] using And.intro hc hy
  · simp [embGraph_apply, embInl_apply w, embVec_add, embVec_lastCoord hw]

/-- The vectors of `X`: `(y, c)` with `c ∈ R` and `y - c t ∈ Λ`. -/
public theorem mem_kannan (ht : (ζ ^ n) t = -t) (hw : w ≠ 0) :
    u ∈ kannan n Λ ζ t w ↔ lastCoord w u ∈ integerLattice (Fin n) ∧ u.fst - ringAct ζ t (lastCoord w u) ∈ Λ := by
  simpa [kannan, subring_zero] using mem_sup_cyc (h := 0) ht hw

theorem subring_succ_le : subring n (h + 1) ≤ subring n h := Submodule.span_le.2 fun _ ⟨i, e⟩ =>
  e ▸ by
    simp only [← pow_mul, pow_succ, mul_assoc]
    exact pow_mul (zetaIso n) _ _ ▸ pow_apply_mem_cyc (zetaIso n ^ 2 ^ h) (ringOne n) (2 * i)

public theorem subring_antitone : Antitone (subring n) := antitone_nat_of_succ_le fun _ => subring_succ_le

public theorem subring_le : subring n h ≤ integerLattice (Fin n) := (subring_antitone h.zero_le).trans_eq subring_zero

/-- The vectors of `X^(h)`: `(y, c)` with `c ∈ R_h` and `y - c t ∈ Λ`. -/
public theorem mem_tower (ht : (ζ ^ n) t = -t) (hw : w ≠ 0) :
    u ∈ tower n Λ ζ t w h ↔ lastCoord w u ∈ subring n h ∧ u.fst - ringAct ζ t (lastCoord w u) ∈ Λ := by
  rw [tower, Submodule.mem_inf, mem_kannan ht hw, mem_overSubring]
  exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨subring_le a.1, a.2⟩, a.1⟩⟩

/-- PAPER. P01 Definition 11.9: `X^(h) = (Λ × 0) + R_h (t, 1)`. -/
public theorem tower_eq {n : ℕ} [NeZero n] (ht : (ζ ^ n) t = -t) (hw : w ≠ 0) :
    tower n Λ ζ t w h = linearImage (embInl n) Λ ⊔ cyc (embZeta n ζ ^ 2 ^ h) (embVec w t (ringOne n)) :=
  Submodule.ext fun _ => (mem_tower ht hw).trans (mem_sup_cyc ht hw).symm

/-- PAPER. P01 Definition 11.9: `X = X^(0)`. -/
public theorem tower_zero {n : ℕ} [NeZero n] (ht : (ζ ^ n) t = -t) (hw : w ≠ 0) :
    tower n Λ ζ t w 0 = kannan n Λ ζ t w := by
  simp [tower_eq ht hw, kannan]

/-- PAPER. P01 Definition 11.9: `X^(0) ⊇ X^(1) ⊇ ⋯`. -/
public theorem tower_antitone {n : ℕ} [NeZero n] : Antitone (tower n Λ ζ t w) := fun _ _ h =>
  inf_le_inf_left _ (Submodule.comap_mono (subring_antitone h))

/-- PAPER. P01 Definition 11.9: `X^(lg n) = (Λ × 0) + ℤ (t, 1)` is the embedding lattice over `ℤ`. -/
public theorem tower_last {n : ℕ} [NeZero n] (hn : n = 2 ^ h) (ht : (ζ ^ n) t = -t) (hw : w ≠ 0) :
    tower n Λ ζ t w h = linearImage (embInl n) Λ ⊔ ℤ ∙ embVec w t (ringOne n) := by
  rw [tower_eq ht hw, cyc_eq_span one_pos]
  · simp
  · rw [pow_one, ← hn, embZeta_pow_embVec, ht, zetaIso_pow_card]
    simp [embVec, ← WithLp.toLp_neg]

/-- PAPER. P01 Definition 11.9: the kernel of `z` on `X` is `Λ`. -/
public theorem mem_img_embInl_iff {n : ℕ} {u : EmbSpace F n} [NeZero n] (ht : (ζ ^ n) t = -t) (hw : w ≠ 0) :
    u ∈ linearImage (embInl n) Λ ↔ u ∈ kannan n Λ ζ t w ∧ lastCoord w u = 0 := by
  rw [mem_img_embInl hw, mem_kannan ht hw]
  exact ⟨fun a => by simpa [a.2] using a.1, fun a => ⟨by simpa [a.2] using a.1.2, a.2⟩⟩

/-- `(y, 1)` lies in `X^(h)` if and only if `y = t - x` with `x ∈ Λ`. -/
public theorem embVec_one_mem_tower {n : ℕ} [NeZero n] (ht : (ζ ^ n) t = -t) (hw : w ≠ 0) :
    embVec w y (ringOne n) ∈ tower n Λ ζ t w h ↔ t - y ∈ Λ := by
  have := ringAct_pow ht 0
  simp only [pow_zero, LinearIsometryEquiv.coe_one, id] at this
  rw [mem_tower ht hw, lastCoord_embVec hw, fst_embVec, this, ← neg_sub, neg_mem_iff, and_iff_right ringOne_mem_subring]

omit [InnerProductSpace ℝ F] in
/-- The norm of `(y, 1)` is `(‖y‖² + w²)^(1/2)`. -/
public theorem norm_embVec_one {n : ℕ} [NeZero n] (w : ℝ) (y : F) : ‖embVec w y (ringOne n)‖ = √(‖y‖ ^ 2 + w ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_embVec_sq]; simp

/-! ### The action of `ζ` -/

public theorem ringAct_zeta_pow (ht : (ζ ^ n) t = -t) (l : ℕ) (c : EuclideanSpace ℝ (Fin n)) :
    ringAct ζ t ((zetaIso n ^ l) c) = (ζ ^ l) (ringAct ζ t c) := by
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr c]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← zetaIso_pow_single, ← pow_add_apply, ringAct_pow ht, ringAct_pow ht, pow_add_apply]

theorem apply_mem_tower (ht : (ζ ^ n) t = -t) (hw : w ≠ 0) (hΛ : ∀ x ∈ Λ, (ζ ^ 2 ^ h) x ∈ Λ)
    (hu : u ∈ tower n Λ ζ t w h) : (embZeta n ζ ^ 2 ^ h) u ∈ tower n Λ ζ t w h := by
  rw [mem_tower ht hw] at hu ⊢
  rw [← embVec_lastCoord hw u, embZeta_pow_embVec, lastCoord_embVec hw, fst_embVec, ringAct_zeta_pow ht, ← map_sub]
  exact ⟨apply_mem_cyc hu.1, hΛ _ hu.2⟩

/-! ### Lemma 11.10 -/

/-- Proof of Lemma 11.10: `R_h` is spanned by a subset of the orthonormal basis `(ζ^i)` of `R`. -/
theorem orthonormal_subring {m : ℕ} (hm : n = 2 ^ h * m) :
    Orthonormal ℝ (fun i : Fin m => ((zetaIso n ^ 2 ^ h) ^ (i : ℕ)) (ringOne n)) ∧
      subring n h = .span ℤ (.range fun i : Fin m => ((zetaIso n ^ 2 ^ h) ^ (i : ℕ)) (ringOne n)) := by
  have pos : 0 < m := Nat.pos_of_ne_zero fun e => NeZero.ne n (by simp [hm, e])
  have lt (i : Fin m) : 2 ^ h * i < n := hm ▸ Nat.mul_lt_mul_of_pos_left i.2 (by positivity)
  refine ⟨?_, cyc_eq_span pos (by rw [← pow_mul, ← hm, zetaIso_pow_card])⟩
  simp only [← pow_mul, zetaIso_pow_single ⟨_, lt _⟩]
  exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).comp (fun i : Fin m => (⟨_, lt i⟩ : Fin n)) fun i j same => by
    simpa [Fin.ext_iff] using same

/-- Proof of Lemma 11.10: `R_h` is saturated in `R`. -/
theorem isSat_subring (hh : 2 ^ h ∣ n) : IsSaturated (subring n h) (integerLattice (Fin n)) :=
  ⟨subring_le, fun _ hc hs => (mem_subring hh).2 ⟨hc, fun j hj =>
    Submodule.span_le (p := LinearMap.ker (EuclideanSpace.proj j).toLinearMap).2
      (fun _ hv => ((mem_subring hh).1 hv).2 j hj) hs⟩⟩

/-- Proof of Lemma 11.10: `R_h` has rank `n_h` over `ℤ`, and `covol R_h = 1`, that is, `nd R_h = 1`. -/
theorem rk_covol_subring {m : ℕ} (hm : n = 2 ^ h * m) : latticeRank (subring n h) = m ∧ covolume (subring n h) = 1 := by
  obtain ⟨orthonormal, span⟩ := orthonormal_subring hm
  have indep := orthonormal.linearIndependent
  rw [span]
  refine ⟨(isBasis_spannedLattice indep).latticeRank_eq,
    (pow_eq_one_iff_of_nonneg (isLat_span indep).covol_pos.le two_ne_zero).1 ?_⟩
  rw [covol_sq_span indep, Matrix.gram_eq_one_iff_orthonormal.2 orthonormal, Matrix.det_one]

/-- `Y ∩ z⁻¹(R_h)` is saturated in `Y` if `z` takes `Y` into `R`. -/
public theorem isSat_inf_overSubring (hh : 2 ^ h ∣ n) {Y : Submodule ℤ (EmbSpace F n)}
    (hY : ∀ u ∈ Y, lastCoord w u ∈ integerLattice (Fin n)) : IsSaturated (Y ⊓ overSubring n w h) Y :=
  ⟨inf_le_left, fun u hu hs => ⟨hu, (isSat_subring hh).mem _ (hY u hu)
    (Submodule.span_le (p := (linearSpan (subring n h)).comap (lastCoord w)).2
      (fun _ hv => Submodule.subset_span hv.2) hs)⟩⟩

theorem embInr_subring [FiniteDimensional ℝ F] {m : ℕ} (hm : n = 2 ^ h * m) (hw : 0 < w) :
    latticeRank (linearImage (embInr F w) (subring n h)) = m ∧ covolume (linearImage (embInr F w) (subring n h)) =
      w ^ m := by
  have lattice : IsDiscreteLattice (subring n h) := isLat_integerLattice.mono subring_le
  have similar := lattice.similar_linearImage (f := embInr F w) hw fun c _ => norm_embInr hw.le c
  simp [similar.rk_eq, similar.covol_eq, rk_covol_subring hm]

namespace IsModLat

variable {k : ℕ} (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w) (hh : 2 ^ h ∣ n)

omit [NeZero n] in
include hΛ ht in
theorem ringAct_mem_sp (c : EuclideanSpace ℝ (Fin n)) : ringAct ζ t c ∈ linearSpan Λ := by
  have power (i : ℕ) : (ζ ^ i) t ∈ linearSpan Λ :=
    Submodule.span_le (p := (linearSpan Λ).comap ((ζ ^ i).toLinearEquiv : F →ₗ[ℝ] F)).2
      (fun x hx => Submodule.subset_span (pow_apply_mem (fun _ => hΛ.apply_mem) hx i)) ht
  exact ringAct_apply (ζ := ζ) (t := t) c ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (power i)

include hΛ ht hw in
theorem fst_mem_sp (hu : u ∈ kannan n Λ ζ t w) : u.fst ∈ linearSpan Λ := by
  simpa using add_mem (Submodule.subset_span ((mem_kannan (hΛ.pow_apply_sp ht) hw.ne').1 hu).2)
    (hΛ.ringAct_mem_sp ht (lastCoord w u))

/-- PAPER. P01 Lemma 11.10 (a): for `x ∈ Λ` the vector `(t - x, 1)` lies in `X^(h)`, and its norm is
`(‖t - x‖² + w²)^(1/2)`. -/
public theorem sub_mem_tower {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w) {x : F}
    (hx : x ∈ Λ) : embVec w (t - x) (ringOne n) ∈ tower n Λ ζ t w h ∧
      ‖embVec w (t - x) (ringOne n)‖ = √(‖t - x‖ ^ 2 + w ^ 2) :=
  ⟨(embVec_one_mem_tower (hΛ.pow_apply_sp ht) hw.ne').2 (by simpa using hx), norm_embVec_one ..⟩

/-- PAPER. P01 Lemma 11.10 (a): every `(y, 1) ∈ X` is of this form, with `x = t - y`. -/
public theorem sub_mem_of_mem_kannan {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w)
    (hy : embVec w y (ringOne n) ∈ kannan n Λ ζ t w) : t - y ∈ Λ :=
  (embVec_one_mem_tower (h := 0) (hΛ.pow_apply_sp ht) hw.ne').1 (tower_zero (hΛ.pow_apply_sp ht) hw.ne' ▸ hy)

include hΛ ht hw in
/-- `X^(h)` is an extension of `R_h` by `Λ`. -/
theorem lifts : Lifts (linearImage (embInl n) Λ) (subring n h) (embGraph ζ t w) (embInr F w) ∧
    tower n Λ ζ t w h = linearImage (embInl n) Λ ⊔ linearImage (embGraph ζ t w) (subring n h) := by
  refine ⟨⟨(Distorts.of_norm_eq hw fun c _ => norm_embInr hw.le c).disjoint_ker, fun c _ => ?_, fun c _ => ?_⟩,
    cyc_embVec (hΛ.pow_apply_sp ht) ▸ tower_eq (hΛ.pow_apply_sp ht) hw.ne'⟩ <;> rw [linearSpan_linearImage]
  · rintro _ ⟨y, -, rfl⟩
    simp [embInl, embInr, embVec]
  · exact ⟨_, hΛ.ringAct_mem_sp ht c, by simp [embGraph]⟩

/-- PAPER. P01 Lemma 11.10 (b): `X^(h)` is saturated in `X`. Here and below `2^h ∣ n` says `0 ≤ h ≤ lg n`. -/
public theorem isSat_tower {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w)
    (hh : 2 ^ h ∣ n) :
    IsSaturated (tower n Λ ζ t w h) (kannan n Λ ζ t w) :=
  isSat_inf_overSubring hh fun _ hu => ((mem_kannan (hΛ.pow_apply_sp ht) hw.ne').1 hu).1

variable [FiniteDimensional ℝ F]

include hΛ ht hw in
public theorem isLat_tower : IsDiscreteLattice (tower n Λ ζ t w h) := (hΛ.lifts ht hw).2 ▸ (hΛ.lifts ht hw).1.isLat
  (hΛ.isLat.isLat_linearImage (disjoint_ker_of_norm_eq fun y _ => norm_embInl y)) (isLat_integerLattice.mono subring_le)

include hΛ ht hw in
public theorem isLat_kannan : IsDiscreteLattice (kannan n Λ ζ t w) :=
  tower_zero (hΛ.pow_apply_sp ht) hw.ne' ▸ hΛ.isLat_tower ht hw

/-- PAPER. P01 Lemma 11.10 (c): `Λ` is saturated in `X^(h)`. -/
public theorem isSat_img_embInl {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w) :
    IsSaturated (linearImage (embInl n) Λ) (tower n Λ ζ t w h) :=
  (hΛ.lifts ht hw).2 ▸ (hΛ.lifts ht hw).1.isSat

include hΛ ht hw in
/-- Proof of Lemma 11.10(c): the orthogonal projection along `Λ_ℝ × 0` maps `(y, c)` to `(0, c)`. -/
public theorem projAlong_embVec (hy : y ∈ linearSpan Λ) :
    projAlong (linearImage (embInl n) Λ) (embVec w y c) = embInr F w c := by
  have below : embInl n (y - ringAct ζ t c) ∈ linearSpan (linearImage (embInl n) Λ) :=
    (linearSpan_linearImage ..).ge ⟨_, sub_mem hy (hΛ.ringAct_mem_sp ht c), rfl⟩
  simpa [embGraph_apply, embInl_apply w, embVec_add, -map_sub] using
    (hΛ.lifts (h := 0) ht hw).1.projAlong_add below (y := c) (by simp [subring_zero, linearSpan_integerLattice])

/-- PAPER. P01 Lemma 11.10 (c): `X^(h) / Λ` is `R_h` with the norm `w ‖·‖` (see `norm_embInr`). -/
public theorem along_tower {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w) :
    Euclid.quotientLattice (linearImage (embInl n) Λ) (tower n Λ ζ t w h) = linearImage (embInr F w) (subring n h) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨lastCoord w u, hu.2, ?_⟩
    conv_rhs => rw [← embVec_lastCoord hw.ne' u]
    exact (hΛ.projAlong_embVec ht hw (hΛ.fst_mem_sp ht hw hu.1)).symm
  · rintro _ ⟨c, hc, rfl⟩
    refine ⟨embVec w (ringAct ζ t c) c, ?_, hΛ.projAlong_embVec ht hw (hΛ.ringAct_mem_sp ht c)⟩
    simpa [mem_tower (hΛ.pow_apply_sp ht) hw.ne', lastCoord_embVec hw.ne'] using hc

omit [NeZero n] in
include hΛ in
theorem rk_img_embInl : latticeRank (linearImage (embInl n) Λ) = k * n :=
  (hΛ.isLat.rk_linearImage (disjoint_ker_of_norm_eq fun y _ => norm_embInl y)).trans hΛ.rk_eq

/-- PAPER. P01 Lemma 11.10 (c): `(X^(h), ζ_h)` is a module lattice of ring degree `n_h`, in the sense of the text after
Definition 11.9: the inner products need not be rational. Its rank is `2^h k + 1`; the print gives it for `h = 0`. -/
public theorem isModLat_tower {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w)
    (hh : 2 ^ h ∣ n) :
    IsModLat (n / 2 ^ h) (2 ^ h * k + 1) (tower n Λ ζ t w h) (embZeta n ζ ^ 2 ^ h) := by
  have ht' := hΛ.pow_apply_sp ht
  obtain ⟨m, hm⟩ := hh
  have e : n / 2 ^ h = m := Nat.div_eq_of_eq_mul_right (by positivity) hm
  have hp (u) (hu : u ∈ tower n Λ ζ t w h) : ((embZeta n ζ ^ 2 ^ h) ^ m) u = -u := by
    rw [← pow_mul, ← hm, ← embVec_lastCoord hw.ne' u, embZeta_pow_embVec, zetaIso_pow_card,
      hΛ.pow_apply_sp (hΛ.fst_mem_sp ht hw hu.1)]
    simp [embVec, ← WithLp.toLp_neg]
  have hi (u) (hu : u ∈ tower n Λ ζ t w h) :=
    apply_mem_tower ht' hw.ne' (fun x hx => pow_apply_mem (fun _ => hΛ.apply_mem) hx _) hu
  rw [e]
  have pos : 0 < m := Nat.pos_of_ne_zero fun e => NeZero.ne n (by simp [hm, e])
  refine ⟨?_, hΛ.isLat_tower ht hw, ?_, act_eq_of_pow pos hi hp, hp⟩
  · obtain ⟨a, ha⟩ := hΛ.pow_two
    obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (ha ▸ Dvd.intro_left _ hm.symm : m ∣ 2 ^ a)
    exact ⟨b, hb⟩
  · rw [← (hΛ.isSat_img_embInl ht hw).rk_along_add (hΛ.isLat_tower ht hw), hΛ.along_tower ht hw,
      (embInr_subring hm hw).1, hΛ.rk_img_embInl, hm]
    ring

/-- PAPER. P01 Lemma 11.10 (c): `(Λ, ζ_h)` is a submodule of `X^(h)`. -/
public theorem isSubmod_img_embInl {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w)
    (hh : 2 ^ h ∣ n) : IsSubmod (embZeta n ζ ^ 2 ^ h) (linearImage (embInl n) Λ) (tower n Λ ζ t w h) := by
  refine (hΛ.isModLat_tower ht hw hh).isSubmod_of_le (hΛ.isSat_img_embInl ht hw).le ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨_, pow_apply_mem (fun _ => hΛ.apply_mem) hy (2 ^ h), ?_⟩
  simp [embInl_apply w, embZeta_pow_embVec]

include hΛ ht hw hh in
public theorem rk_along_tower : latticeRank (Euclid.quotientLattice (linearImage (embInl n) Λ) (tower n Λ ζ t w h)) =
    n / 2 ^ h := by
  rw [hΛ.along_tower ht hw, (embInr_subring (Nat.mul_div_cancel' hh).symm hw).1]

/-- PAPER. P01 Lemma 11.10 (c): `X^(h) / Λ` is a module lattice of rank one. -/
public theorem isModLat_along_tower {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w)
    (hh : 2 ^ h ∣ n) :
    IsModLat (n / 2 ^ h) 1 (Euclid.quotientLattice (linearImage (embInl n) Λ) (tower n Λ ζ t w h))
    (embZeta n ζ ^ 2 ^ h) := by
  have := (hΛ.isModLat_tower ht hw hh).along (hΛ.isSubmod_img_embInl ht hw hh) (hΛ.isSat_img_embInl ht hw)
  exact { this with rk_eq := (hΛ.rk_along_tower ht hw hh).trans (one_mul _).symm }

/-- PAPER. P01 Lemma 11.10 (c): `X^(h) / Λ` has the normalized determinant `w`. -/
public theorem nd_along_tower {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w)
    (hh : 2 ^ h ∣ n) :
    normalizedDet (Euclid.quotientLattice (linearImage (embInl n) Λ) (tower n Λ ζ t w h)) = w := by
  obtain ⟨rank, det⟩ := embInr_subring (F := F) (Nat.mul_div_cancel' hh).symm hw
  rw [hΛ.along_tower ht hw, normalizedDet, rank, det,
    Real.pow_rpow_inv_natCast hw.le (hΛ.isModLat_tower ht hw hh).pos.ne']

/-- PAPER. P01 Lemma 11.10 (c): `X` is a module lattice of ring degree `n` and rank `k + 1`. -/
public theorem isModLat_kannan {n : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) (ht : t ∈ linearSpan Λ) (hw : 0 < w) :
    IsModLat n (k + 1) (kannan n Λ ζ t w) (embZeta n ζ) := by
  simpa [tower_zero (hΛ.pow_apply_sp ht) hw.ne'] using hΛ.isModLat_tower ht hw (h := 0) (one_dvd n)

end IsModLat

end QL.Euclid
