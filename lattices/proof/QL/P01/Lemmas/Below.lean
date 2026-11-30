/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Euclid.Dual.Rational
public import QLStatement.P01.Lemmas.Below
public import QL.Close.Short.FP
public import QLStatement.P01.Side.Eleven
import QL.P01.Decode.Trusted
import QL.P01.Claims.Numbers.Radii
import QL.Lattice.Module.Ideals

/-! # The trusted forms of results of Sections 11.1 and 11.3, and of claims in the running text of Section 11 -/

namespace QL.ModuleLattices

open Euclid Finset

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F}
  (h : IsDiscreteLattice X)

/-- PAPER. Definition 11.1; `IsBelow X l W` says that `W = X^{≤ λ}` for `λ = l`. -/
public theorem existsUnique_isBelow (h : IsDiscreteLattice X) {l} (hl : 0 < l) : ∃! W, IsBelow X l W :=
  ⟨_, (eq_below_iff h hl).1 rfl, fun _ => (eq_below_iff h hl).2⟩

/-- PAPER. Corollary 11.2. -/
public theorem belowContains (h : IsDiscreteLattice X) : BelowContains X where
  vectors _ hl _ hW := (eq_below_iff h hl).2 hW ▸ ⟨fun _ => mem_below h hl, fun _ => le_below h hl⟩
  covol_le _ hl _ hW := (eq_below_iff h hl).2 hW ▸ covol_below_le h hl
  mono _ hl _ le _ _ hW hW' :=
    (eq_below_iff h hl).2 hW ▸ (eq_below_iff h (hl.trans_le le)).2 hW' ▸ below_mono h hl le
  isometry l hl _ hW f onto norm := (eq_below_iff h hl).2 hW ▸ linearImage_below h f onto norm l
  chains Y p chain := by
    obtain ⟨flag, same⟩ := chain.isFlag
    exact ⟨le_trans (iInf₂_mono fun i hi => by rw [same i hi.le, same _ hi]) (iInf_le_ndMin h flag),
      (ndMax_le_iSup h flag).trans (iSup₂_mono fun i hi => by rw [same i hi.le, same _ hi])⟩

include h in
/-- The numbers `α_i` of a canonical filtration. -/
theorem nd_along_eq {Y s i} (hY : IsCanonical X Y s) (hi : i ≤ s) :
    normalizedDet (quotientLattice (Y (i - 1)) (Y i)) = stepNd h i := by
  obtain ⟨-, same⟩ := (isCanonical_iff h).1 hY
  rw [same i hi, same _ ((Nat.sub_le ..).trans hi), stepNd]

/-- PAPER. Corollary 11.4: the assertions on `X^{≤ λ}`, chains and bases. -/
public theorem profile (h : IsDiscreteLattice X) : Profile X where
  terms Y s hY i hi l hl low high := by
    obtain ⟨len, same⟩ := (isCanonical_iff h).1 hY
    rw [nd_along_eq h hY hi] at low
    rw [← eq_below_iff h hl, same i hi, eq_comm]
    refine (below_eq_term_iff h hl (len ▸ hi)).2 ⟨low, ?_⟩
    obtain rfl | lt := hi.eq_or_lt
    · exact .inl len
    · exact .inr (nd_along_eq h hY lt ▸ high.resolve_left lt.ne)
  least j hj := by
    convert isLeast_ndj h (mem_Icc.1 hj).1 (mem_Icc.1 hj).2 using 3 with l
    exact and_congr_right fun hl => by simp only [← eq_below_iff h hl, exists_eq_left]
  chains Y p chain i hi j hj := by
    obtain ⟨flag, same⟩ := chain.isFlag
    rw [mem_Ioc, ← same i hi.le, ← same _ hi] at hj
    obtain ⟨low, high⟩ := ndj_mem_Icc h flag hi hj.1 hj.2
    exact ⟨le_trans (iInf₂_mono fun m hm => by rw [same m hm.2.le, same _ hm.2]) low,
      high.trans (iSup₂_mono fun m hm => by rw [same m (hm.trans hi.le), same _ (hm.trans_lt hi)])⟩
  bases r b basis j := by
    obtain rfl := basis.spannedLattice_eq
    have indep : LinearIndependent ℤ b := basis.indep.restrict_scalars' ℤ
    have vectors : (fun m => (Module.Basis.span indep m : F)) = b := funext (Module.Basis.coe_span_apply indep)
    have bounds := ndj_mem_Icc_gramSchmidt h (Module.Basis.span indep) j
    erw [vectors] at bounds
    simpa only [inf'_le_iff, le_sup'_iff, mem_Ici, mem_Iic] using bounds

/-- PAPER. Lemma 11.6 (b). -/
public theorem belowIsTerm (h : IsDiscreteLattice X) {Y s l i} (hY : IsCanonical X Y s) (hl : 0 < l)
    (greatest : IsGreatest {i | i = 0 ∨ i ≤ s ∧ normalizedDet (quotientLattice (Y (i - 1)) (Y i)) ≤ l} i) :
    IsBelow X l (Y i) := by
  obtain ⟨len, same⟩ := (isCanonical_iff h).1 hY
  have hi : i ≤ s := greatest.1.elim (· ▸ s.zero_le) And.left
  rw [← eq_below_iff h hl, same i hi, eq_comm]
  refine below_eq_term h hl ?_
  convert greatest using 3 with m
  rw [← len]
  exact or_congr_right (and_congr_right fun hm => by rw [nd_along_eq h hY hm])

end

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Λ : Submodule ℤ F}
  {ζ : F ≃ₗᵢ[ℝ] F} {n k : ℕ}

/-- PAPER. Lemma 11.5: the assertions on `Λ^{≤ λ}` and on lines. -/
public theorem belowModule (h : IsModLat n k Λ ζ) : BelowModule n Λ ζ where
  submodule l hl _ hW := (eq_below_iff h.isLat hl).2 hW ▸ h.isSubmod_below l
  vector _ hx h0 := ⟨⟨_, ⟨h.isLine_lineOf hx h0, h.mem_lineOf_self hx⟩, fun _ hL => h.eq_lineOf hL.1 hL.2 h0⟩,
    fun _ line mem => h.eq_lineOf line mem h0 ▸ h.nd_lineOf_le hx⟩
  norm _ := h.nd_cyc_le
  lines _ hl _ hW :=
    (eq_below_iff h.isLat hl).2 hW ▸ ⟨fun _ => h.line_le_below hl, fun _ => h.mem_below_of_nd_cyc_le hl⟩

/-- PAPER. Proposition 11.11. -/
public theorem planted (h : IsModLat n k Λ ζ) [NeZero n] (hk : 1 ≤ k) {t x w Y s} (ht : t ∈ linearSpan Λ) (hw : 0 < w)
    (half : w = minNormalizedDet Λ / 2) (hx : x ∈ Λ) (close : ‖t - x‖ < w) (hY : IsCanonical (kannan n Λ ζ t w) Y s) :
    IsLine n (embZeta n ζ) (Y 1) (kannan n Λ ζ t w) ∧ embVec w (t - x) (ringOne n) ∈ Y 1 := by
  have min : extendedMinNormalizedDet Λ = .ofReal (2 * w) := by
    rw [half, mul_div_cancel₀ _ two_ne_zero, ofReal_minNormalizedDet (h.ne_bot hk)]
  have module := h.isModLat_kannan ht hw
  have mem := (h.sub_mem_tower ht hw (h := 0) hx).1.1
  have ne : embVec w (t - x) (ringOne n) ≠ 0 := fun zero => by
    simpa [lastCoord_embVec hw.ne'] using congrArg (lastCoord w) zero
  have first : Y 1 = lineOf _ _ _ := (((isCanonical_iff module.isLat).1 hY).2 1
    (hY.toIsSaturatedChain.pos (module.ne_bot k.succ_pos))).trans (h.planted ht hw min hx close).symm
  exact first ▸ ⟨module.isLine_lineOf mem ne, module.mem_lineOf_self mem⟩

end

/-- Lemma 11.6 (a). -/
public theorem exists_compares : ∃ᵈ (s : Machine.Source) (C : ℕ), Compares s.plain C := by
  have input := Poly.given (x := fun x : Comparison => x.2)
  have gram := input.fst
  have brisk : Brisk (.given fun x : Comparison => x.2) (fun _ => ⊤)
      fun x => compareNd (S := noInterface) x.2.1 x.2.2.1.n x.2.2.2 := by poly [compareNd]
  obtain ⟨s, C, runs⟩ := brisk.exists_fp fun _ => .step_bind (.pure rfl)
  refine ⟨s, C, _, runs C le_rfl, fun F _ _ _ W r b G a L l ne basis gram ha hl hL => ?_⟩
  obtain rfl : latOf b ⊤ = W := latOf_top.trans basis.spannedLattice_eq
  have pos : 1 ≤ r := r.pos_of_ne_zero (by rintro rfl; exact ne (by simp [latOf_top]))
  simpa only [decide_eq_true_eq, iff_comm] using IsGram.nd_lt_iff ⟨gram, basis.indep⟩ pos ha hl hL

/-- PAPER. Proof of Theorem 11.14, Step 3: a primitive sublattice `Z` of `X^(h)`, the printed `F`, and `D = Z ∩ Λ` are
primitive sublattices of `X`. -/
public theorem isSat_kannan {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {n k h : ℕ} [NeZero n] (hΛ : IsModLat n k Λ ζ) {t w Z} (ht : t ∈ linearSpan Λ)
    (hw : 0 < w) (hh : 2 ^ h ∣ n) (hZ : IsSaturated Z (tower n Λ ζ t w h)) :
    IsSaturated Z (kannan n Λ ζ t w) ∧ IsSaturated (Z ⊓ linearImage (embInl n) Λ) (kannan n Λ ζ t w) :=
  have tower := hΛ.isSat_tower ht hw hh
  have first := hZ.trans tower
  have second := (hΛ.isSat_img_embInl ht hw).trans tower
  ⟨first, inf_le_left.trans first.le, fun u hu span =>
    ⟨first.mem u hu (Submodule.span_mono inf_le_left span), second.mem u hu (Submodule.span_mono inf_le_right span)⟩⟩

/-! ## The claims in the running text -/

open Text Real

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Submodule ℤ F}

/-- PAPER. After Corollary 11.4: `nd_min(X / X_i) = α_(i+1) = nd_max(X_(i+1))`. -/
public theorem terms_roles [FiniteDimensional ℝ F] (h : IsDiscreteLattice X) {Y s i} (hY : IsCanonical X Y s)
    (hi : i < s) :
    extendedMinNormalizedDet (quotientLattice (Y i) X) = .ofReal (normalizedDet (quotientLattice (Y i) (Y (i + 1)))) ∧
      determinantSmoothing (Y (i + 1)) = (normalizedDet (quotientLattice (Y i) (Y (i + 1)))) := by
  obtain ⟨rfl, same⟩ := (isCanonical_iff h).1 hY
  rw [same i hi.le, same _ hi]
  exact ⟨ndMin_along_term h hi, ndMax_term h i.succ_pos hi⟩

/-- PAPER. Section 11.1, «Representation of points and sublattices»: `covol X_i ≤ max {1, covol X}`. -/
public theorem terms_covol_le [FiniteDimensional ℝ F] (h : IsDiscreteLattice X) {Y s i} (hY : IsCanonical X Y s)
    (hi : i ≤ s) :
    covolume (Y i) ≤ max 1 (covolume X) :=
  ((isCanonical_iff h).1 hY).2 i hi ▸ covol_term_le h i

open scoped RealInnerProductSpace in
/-- PAPER. After Definition 11.9: for `t ∈ Λ ⊗ ℚ` and `w² ∈ ℚ` the inner products of the embedding lattice are
rational. -/
public theorem isRational_kannan {ζ : F ≃ₗᵢ[ℝ] F} {n k d : ℕ} [NeZero n] (h : IsModLat n k X ζ)
    (rational : IsRational X) {t : F} (hd : d ≠ 0) (ht : d • t ∈ X) {w : ℝ} (hw : 0 < w) {W : ℚ} (hW : w ^ 2 = W) :
    IsRational (kannan n X ζ t w) := by
  have cast_ne : (d : ℝ) ≠ 0 := mod_cast hd
  have spanned : t ∈ linearSpan X :=
    (Submodule.smul_mem_iff _ cast_ne).1 (Nat.cast_smul_eq_nsmul ℝ d t ▸ Submodule.subset_span ht)
  have parts {u} (hu : u ∈ kannan n X ζ t w) : d • u.fst ∈ X ∧ ∃ z : Fin n → ℤ, ∀ j, u.snd j = w * z j := by
    obtain ⟨last, first⟩ := (mem_kannan (h.pow_apply_sp spanned) hw.ne').1 hu
    choose z hz using last
    refine ⟨?_, z, fun j => ?_⟩
    · have multiple : d • ringAct ζ t (lastCoord w u) ∈ X := by
        rw [ringAct_apply, Finset.smul_sum]
        refine X.sum_mem fun j _ => ?_
        rw [hz, smul_comm, ← map_nsmul, Int.cast_smul_eq_zsmul]
        exact X.smul_mem _ (pow_apply_mem (fun _ => h.apply_mem) ht j)
      simpa [smul_sub] using X.add_mem (nsmul_mem first d) multiple
    · rw [← hz, lastCoord_apply, PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hw.ne']
  intro x hx y hy
  obtain ⟨first, z, last⟩ := parts hx
  obtain ⟨first', z', last'⟩ := parts hy
  obtain ⟨q, hq⟩ := rational _ first _ first'
  have heads : ⟪x.fst, y.fst⟫ = q / d ^ 2 := by
    rw [← hq, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have tails : ⟪x.snd, y.snd⟫ = W * ∑ j, z j * z' j := by
    simp only [PiLp.inner_apply, last, last', ← hW, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp; ring
  refine ⟨q / d ^ 2 + W * ∑ j, z j * z' j, ?_⟩
  refine (WithLp.prod_inner_apply x y).trans ((congrArg₂ (· + ·) heads tails).trans ?_)
  norm_cast

/-- PAPER. After Corollary 11.4: Theorem B applies to `X / X_i` and to `X_i`, which are module lattices of the same ring
degree with rational inner products. What it yields is `Decoding.quotient`, `DGS.term`. -/
public theorem terms_isModLat [FiniteDimensional ℝ F] {ζ n k} (h : IsModLat n k X ζ) (rational : IsRational X) {Y s i}
    (hY : IsCanonical X Y s) (hi : i ≤ s) :
    ((∃ k', IsModLat n k' (quotientLattice (Y i) X) ζ) ∧ IsRational (quotientLattice (Y i) X)) ∧
      (∃ k', IsModLat n k' (Y i) ζ) ∧ IsRational (Y i) :=
  have submodule := h.isSubmod_term i
  ((isCanonical_iff h.isLat).1 hY).2 i hi ▸
    ⟨⟨⟨_, h.along submodule ((degree h.isLat).term i).2⟩, rational.along h.isLat submodule.le⟩, ⟨_, h.sub submodule⟩,
      rational.mono submodule.le⟩

/-- A point at distance less than `λ₁ / (γ √r)` is within `nd_min / γ`. -/
theorem le_of_relative (Λ : ModuleLattice) {γ x : ℝ} (hγ : 0 < γ)
    (hx : x < 1 / (γ * √Λ.r) * successiveMinimum (spannedLattice Λ.b) 1) :
    x ≤ minNormalizedDet (spannedLattice Λ.b) / γ := by
  obtain ⟨ζ, hq, hΛ⟩ := Λ.exists_realizes
  have minimum := (ndMin_mem hΛ Λ.one_le).1
  rw [← Nat.cast_mul, ← Λ.rank] at minimum
  refine hx.le.trans (le_of_eq_of_le ?_ (div_le_div_of_nonneg_right minimum hγ.le))
  rw [div_div, mul_comm γ, one_div_mul_eq_div]

/-- PAPER. After Theorem B: the algorithm of part (a) solves `BDD_a` for `a = 1 / (γ √r)`. -/
public theorem Decoding.bdd {P V C} (h : Decoding P V C) (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) {γ : ℚ} {κ : ℕ}
    (hγ : 1 < γ) (hκ : 1 ≤ κ) : SolvesWithin P κ (Λ.data, t, γ) (steps C Λ.n (decodingRank Λ.k γ) κ)
      fun o : (ℚ × List (Fin Λ.r → ℤ)) × List Bool =>
        ∀ x, ‖rationalPoint Λ.b t - latticePoint Λ.b x‖ < 1 / (γ * √Λ.r) * successiveMinimum (spannedLattice Λ.b) 1 →
          x ∈ o.1.2 :=
  (h.decodes Λ t γ κ hγ hκ).solves.mono le_rfl
    fun _ ⟨⟨far, _, lists, _⟩, _⟩ x hx => (lists x).2 ((le_of_relative Λ (mod_cast one_pos.trans hγ) hx).trans far)

/-- PAPER. Section 11.2, «Ideals»: the fractional ideals of `K`, that is, the `d⁻¹ 𝔞` for ideals `𝔞 ≠ 0` of `R`, are
module lattices of rank one. -/
public theorem isModLat_fractional {a d : ℕ} {𝔞 : Submodule (Negacyclic ℤ (2 ^ a)) (Unit → Negacyclic ℤ (2 ^ a))}
    (hd : d ≠ 0) (h : 𝔞 ≠ ⊥) : IsModLat (2 ^ a) 1 (modLat (fun _ => (d : ℝ)⁻¹) 𝔞) (zetaVec Unit _) := by
  let entry := LinearEquiv.funUnique Unit (Negacyclic ℤ (2 ^ a)) (Negacyclic ℤ (2 ^ a))
  have finite : (𝔞.map entry.toLinearMap).toAddSubgroup.index ≠ 0 :=
    Ideal.absNorm_eq_zero_iff.not.2 (by simpa using h)
  have same : (𝔞.map entry.toLinearMap).toAddSubgroup.index = 𝔞.toAddSubgroup.index :=
    AddSubgroup.index_map_equiv 𝔞.toAddSubgroup entry.toAddEquiv
  simpa only [Fintype.card_unit] using
    isModLat_modLat (w := fun _ : Unit => (d : ℝ)⁻¹) (fun _ => by simpa using hd) (same ▸ finite)

open scoped Matrix RealInnerProductSpace in
/-- PAPER. P01 Definition 9.3: a module lattice as it is given to an algorithm is a module lattice with rational inner
products, for the isometry `ζ` with the matrix `Z`. -/
public theorem ModuleLattice.exists_isModLat (Λ : ModuleLattice) :
    ∃ ζ : EuclideanSpace ℝ (Fin Λ.r) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin Λ.r),
      (∀ x, ζ (rationalPoint Λ.b x) = rationalPoint Λ.b (Λ.Z *ᵥ x)) ∧ IsModLat Λ.n Λ.k (spannedLattice Λ.b) ζ ∧
        IsRational (spannedLattice Λ.b) := by
  obtain ⟨ζ, realizes, module⟩ := Λ.exists_realizes
  refine ⟨ζ, fun x => (realizes.zeta x).symm, module, fun x hx y hy => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
  have entry (i j) : ⟪Λ.b i, Λ.b j⟫ = Λ.G i j := congrFun₂ Λ.isGram.gram_eq i j
  refine ⟨∑ i, ∑ j, c i * (d j * Λ.G i j), ?_⟩
  simp only [sum_inner, inner_sum, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, real_inner_smul_right, entry]
  rw [Finset.sum_comm]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- PAPER. P01, after Definition 11.9: for `t ∈ Λ ⊗ ℚ` and `w² ∈ ℚ` the inner products of the `X^(h)` are rational too.
Otherwise the paper still calls them module lattices, which is `IsModLat`. -/
public theorem isRational_tower {ζ : F ≃ₗᵢ[ℝ] F} {n k d : ℕ} [NeZero n] (h : IsModLat n k X ζ)
    (rational : IsRational X) {t : F} (hd : d ≠ 0) (ht : d • t ∈ X) {w : ℝ} (hw : 0 < w) {W : ℚ} (hW : w ^ 2 = W)
    (l : ℕ) : IsRational (tower n X ζ t w l) :=
  (isRational_kannan h rational hd ht hw hW).mono inf_le_left

end QL.ModuleLattices
