/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Exact
public import QL.P01.Data.Input.Basic
import QL.P01.Exact.Prime
import QL.P01.Exact.Vertices
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import QL.Lattice.Slope.Hull
import QL.NumberField.RealSubfield.Field
public import QL.NumberField.Place.Above
import QL.Lattice.Hermitian.Degree.Product
public import QL.Lattice.Hermitian.Filtration.Canonical
public import QL.Lattice.Slope.PolygonOf
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Tensor.Exterior

/-! # Elementary modifications at a prime (Section 24.2) -/

public section

namespace QL

open NumberField Module
open scoped nonZeroDivisors

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] {ι : Type} (p : Ideal (𝓞 E))

theorem finrank_eq_rk (X : Submodule (𝓞 E) (ι → E)) : finrank (𝓞 E) X = moduleRank X := by
  have := isLocalizedModule_id (𝓞 E)⁰ (ι → E) E
  rw [← IsLocalizedModule.finrank_eq (𝓞 E)⁰ (X.toLocalized' E (𝓞 E)⁰ LinearMap.id) le_rfl,
    ← IsFractionRing.finrank_right_eq (R := 𝓞 E) E, Submodule.localized'_eq_span, LinearMap.id_coe, Set.image_id,
    moduleRank]

variable {p}

theorem varpi_pos [p.IsMaximal] : 0 < varpi p := by
  have := Ideal.finiteQuotientOfFreeOfNeBot p ne_bot_of_isMaximal
  exact div_pos (Real.log_pos (Nat.one_lt_cast.2 Finite.one_lt_card)) degree_pos

namespace HermitianLattice

variable {U : HermitianLattice E ι 𝕜}

theorem rk_modif [Fintype ι] [p.IsMaximal] (S : Submodule (𝓞 E ⧸ p) (U.Residue p)) : (U.modif p S).rank = U.rank :=
  congrArg (fun X : Submodule E (ι → E) => finrank E X) (span_modif S).symm

/-! ### Lemma 24.3 -/

/-- Proof of 24.3, first sentence: there is a module `W₁` with `W' = W ⊕ W₁`. -/
private theorem exists_compl {W W' : U.Saturated} (h : W ≤ W') : ∃ W₁, Disjoint W.1 W₁ ∧ W.1 ⊔ W₁ = W'.1 :=
  have ⟨W₁, disjoint, sum⟩ := Saturated.exists_compl (M := W'.asLattice) ⟨W.1, h, fun x hx => W.2.mem x (W'.2.le hx)⟩
  ⟨W₁.1, disjoint_iff.2 disjoint, sum⟩

/-- Proof of 24.3, second sentence: `U_S = W + 𝔭W₁ + 𝔭W₂` if `U = W + W₁ + W₂`. -/
private theorem modif_eq {W : U.Saturated} {W₁ W₂} (h : W.1 ⊔ W₁ ⊔ W₂ = U.carrierModule) :
    (U.modif p (U.image p W)).carrierModule = W.1 ⊔ p • W₁ ⊔ p • W₂ := by
  refine (Residue.preimage_image (U := U.carrierModule) W.2.le).trans ?_
  rw [congrArg (p • ·) h.symm, Submodule.smul_sup, Submodule.smul_sup, ← sup_assoc, ← sup_assoc,
    sup_eq_left.2 (Submodule.smul_le_right (N := W.1))]

/-- PAPER. Lemma 24.3 (c). -/
theorem inf_modif [p.IsMaximal] {W W' : U.Saturated} (h : W ≤ W') :
    W'.1 ⊓ (U.modif p (U.image p W)).carrierModule = W.1 ⊔ p • W'.1 := by
  obtain ⟨W₁, -, e₁⟩ := exists_compl h
  obtain ⟨W₂, d₂, e₂⟩ := exists_compl (le_top (a := W'))
  have inf_eq : W'.1 ⊓ (W.1 ⊔ p • W₁ ⊔ p • W₂) = W.1 ⊔ p • W₁ := by
    rw [inf_comm, sup_inf_assoc_of_le _ ((sup_le_sup_left Submodule.smul_le_right _).trans_eq e₁),
      (d₂.symm.mono_left Submodule.smul_le_right).eq_bot, sup_bot_eq]
  rw [modif_eq (W₁ := W₁) (W₂ := W₂) (e₁ ▸ e₂), inf_eq, ← e₁, Submodule.smul_sup, ← sup_assoc,
    sup_eq_left.2 (Submodule.smul_le_right (N := W.1))]

/-- Proof of 24.3, third sentence: `W ∩ 𝔭U = 𝔭W = 𝔭U ∩ E W`, from `U = W ⊕ W₁`. -/
private theorem smul_inf (W : U.Saturated) :
    p • U.carrierModule ⊓ W.1 = p • W.1 ∧ p • W.1 = (U.idealMul p).intersection W.span := by
  obtain ⟨W₁, d, e⟩ := exists_compl (le_top (a := W))
  have h : p • U.carrierModule ⊓ W.1 = p • W.1 := by
    rw [show p • U.carrierModule = p • W.1 ⊔ p • W₁ from (congrArg (p • ·) e.symm).trans (Submodule.smul_sup ..),
      sup_inf_assoc_of_le _ Submodule.smul_le_right,
      (d.symm.mono_left Submodule.smul_le_right).eq_bot, sup_bot_eq]
  exact ⟨h, h ▸ le_antisymm (fun x hx => ⟨hx.1, Submodule.subset_span hx.2⟩)
    fun x hx => ⟨hx.1, W.2.mem x (Submodule.smul_le_right hx.1) hx.2⟩⟩

/-- PAPER. Lemma 24.3 (b). -/
theorem finrank_image [p.IsMaximal] (W : U.Saturated) :
    finrank (𝓞 E ⧸ p) (U.image p W) = QL.moduleRank W.1 ∧ (U.modif p (U.image p W)).carrierModule =
      W.1 ⊔ p • U.carrierModule :=
  ⟨(Residue.finrank_image U.finitelyGenerated W.2.le (smul_inf W).1).trans (finrank_eq_rk _),
    Residue.preimage_image W.2.le⟩

/-- Proof of 24.3, fourth sentence: every subspace of `U_E` is `E Y` for a saturated submodule `Y` of `U`. -/
private theorem exists_span_eq {S : Submodule E (ι → E)} (hS : S ≤ U.span) : ∃ Y : U.Saturated, Y.span = S :=
  ⟨U.saturatedCut S,
    (span_inf_eq U.carrierModule (S.restrictScalars _)).trans ((congrArg _ S.span_eq).trans (inf_eq_right.2 hS))⟩

/-- Proof of 24.3, fourth sentence: the first assertion of (a). -/
private theorem isSat_idealMul_iff [p.IsMaximal] {X : Submodule (𝓞 E) (ι → E)} :
    (U.idealMul p).IsSaturated X ↔ ∃ Y : U.Saturated, X = p • Y.1 := by
  refine ⟨fun hX => ?_, fun ⟨Y, e⟩ => (HermitianLattice.isSat_iff _).2 ⟨Y.span, e.trans (smul_inf Y).2⟩⟩
  obtain ⟨Y, hY⟩ := exists_span_eq (U := U) (Submodule.span_mono (hX.le.trans Submodule.smul_le_right))
  exact ⟨Y, (congrArg Subtype.val (Sat.satOf_coe ⟨X, hX⟩)).symm.trans (hY ▸ (smul_inf Y).2.symm :)⟩

variable [p.IsMaximal]

/-- Proof of 24.3, last sentence: `∧^g (𝔭Y) = 𝔭^g ∧^g Y`. -/
private theorem wedgeMod_smul {δ : ℕ} {Y : Submodule (𝓞 E) (Fin δ → E)} (hY : Y.FG) (g : ℕ) :
    exteriorPowerModule g (p • Y) = p ^ g • exteriorPowerModule g Y := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis hY
  rw [((b.ideal_smul (ne_bot_of_isMaximal (p := p))).wedge g).eq,
    ((b.wedge g).ideal_smul (pow_ne_zero g (ne_bot_of_isMaximal (p := p)))).eq]
  refine iSup_congr fun S => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, S.2, FractionalIdeal.coeIdeal_pow]

variable [Fintype ι] [AllPlaces E 𝕜]

/-- Proof of 24.3, last sentence: hence `deg 𝔭Y = deg Y - g ϖ` for `g = rk Y`; first in `E^δ` … -/
private theorem deg_smul_fin {δ : ℕ} (Y : HermitianLattice E (Fin δ) 𝕜) :
    Y.metric.degree (p • Y.carrierModule) = Y.deg - Y.rank * varpi p := by
  have hp := ne_bot_of_isMaximal (p := p)
  rw [← Y.metric.deg_exteriorPowerModule_top (X := p • Y.carrierModule) (Y.idealMul p).finitelyGenerated
    (moduleRank_ideal_smul hp),
    ← Y.deg_wedge_top]
  change (Y.metric.wedge _).degree (exteriorPowerModule _ (p • Y.carrierModule)) =
    (Y.metric.wedge _).degree (exteriorPowerModule _ Y.carrierModule) - _
  rw [wedgeMod_smul Y.finitelyGenerated, Metric.deg_ideal_smul _ (X := exteriorPowerModule _ _)
    (fg_wedgeSpan Y.finitelyGenerated) (pow_ne_zero _ hp),
    rk_wedgeMod Y.finitelyGenerated, Nat.choose_self, map_pow, Nat.cast_pow, Real.log_pow, Nat.cast_one, one_mul,
    mul_div_assoc]
  rfl

/-- Proof of 24.3, last sentence: … then for any coordinates. -/
private theorem deg_smul (Y : HermitianLattice E ι 𝕜) :
    Y.metric.degree (p • Y.carrierModule) = Y.deg - Y.rank * varpi p := by
  have e : imageUnder (subMat Y.span) Y.coords.carrierModule = Y.carrierModule := Y.exists_iso_coords.elim fun e he =>
    (he ⊤).symm.trans (congrArg Subtype.val e.map_top)
  have h := deg_smul_fin (p := p) Y.coords
  rw [deg_coords, Y.coords.rk_eq_card, Fintype.card_fin] at h
  have e' : imageUnder (subMat Y.span) (p • Y.coords.carrierModule) = p • Y.carrierModule :=
    (Submodule.map_smul'' ..).trans (congrArg _ e)
  rw [← h, ← e']
  exact (Y.metric.deg_pullBack (subMat_injective _) (Y.coords.idealMul p).finitelyGenerated).symm

/-- Proof of 24.3, last sentence: the second assertion of (a). -/
private theorem mu_smul {Y : U.Saturated} (hY : Y ≠ ⊥) :
    U.metric.submoduleSlope (p • Y.1) = U.metric.submoduleSlope Y.1 - varpi p := by
  have h : U.metric.degree (p • Y.1) = U.metric.degree Y.1 - QL.moduleRank Y.1 * varpi p := deg_smul (Y.asLattice)
  have h0 : (QL.moduleRank Y.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 fun e => hY (Sat.ext (moduleRank_eq_zero_iff.1 e))
  rw [Metric.submoduleSlope, Metric.submoduleSlope, h, moduleRank_ideal_smul ne_bot_of_isMaximal, sub_div,
    mul_div_cancel_left₀ _ h0]

/-- The last assertion of 24.3 (a) follows from the other two. -/
private theorem semistable_idealMul_iff : (U.idealMul p).Semistable ↔ U.Semistable := by
  have nz {X : (U.idealMul p).Saturated} {Y : U.Saturated} (e : X.1 = p • Y.1) : ⊥ < X ↔ ⊥ < Y := by
    simp only [bot_lt_iff_ne_bot, Ne, Sat.eq_bot_iff, ← moduleRank_eq_zero_iff, e,
      moduleRank_ideal_smul ne_bot_of_isMaximal]
  have le {X : (U.idealMul p).Saturated} {Y : U.Saturated} (e : X.1 = p • Y.1) (hY : ⊥ < Y) :
      (U.idealMul p).degree.slope ⊥ X ≤ (U.idealMul p).degree.slope ⊥ ⊤ ↔ U.degree.slope ⊥ Y ≤ U.degree.slope ⊥ ⊤ := by
    simp only [degree_slope_bot, e]
    change U.metric.submoduleSlope (p • Y.1) ≤ U.metric.submoduleSlope (p • (⊤ : U.Saturated).1) ↔ _
    rw [mu_smul hY.ne', mu_smul (hY.trans_le le_top).ne', sub_le_sub_iff_right]
  refine and_congr (nz rfl) ⟨fun h Y hY _ => ?_, fun h X hX _ => ?_⟩
  · have e : (⟨_, isSat_idealMul_iff.2 ⟨Y, rfl⟩⟩ : (U.idealMul p).Saturated).1 = p • Y.1 := rfl
    exact (le e hY).1 (h _ ((nz e).2 hY) le_top)
  · obtain ⟨Y, e⟩ := isSat_idealMul_iff.1 X.2
    exact (le e ((nz e).1 hX)).2 (h _ ((nz e).1 hX) le_top)

omit [p.IsMaximal] [AllPlaces E 𝕜] in
/-- PAPER. Lemma 24.3 (a). -/
theorem idealMul_spec [p.IsMaximal] [AllPlaces E 𝕜] :
    (∀ X, (U.idealMul p).IsSaturated X ↔ ∃ Y : U.Saturated, X = p • Y.1) ∧
    (∀ Y : U.Saturated, Y ≠ ⊥ → U.metric.submoduleSlope (p • Y.1) = U.metric.submoduleSlope Y.1 - varpi p) ∧
      ((U.idealMul p).Semistable ↔ U.Semistable) :=
  ⟨fun _ => isSat_idealMul_iff, fun _ => mu_smul, semistable_idealMul_iff⟩

/-! ### Proposition 24.4 -/

section Gap

variable [DecidableEq ι] {W a b : U.Saturated}

/-- Proof of 24.4: the saturated submodule `Y ∩ U_S` of `U_S`. -/
private noncomputable def trace (p : Ideal (𝓞 E)) (W Y : U.Saturated) : (U.modif p (U.image p W)).Saturated :=
  ⟨Y.1 ⊓ (U.modif p (U.image p W)).carrierModule, inf_le_right,
    fun x hx hs => ⟨Y.2.mem x (Residue.preimage_le hx) (Submodule.span_mono inf_le_left hs), hx⟩⟩

section
omit [AllPlaces E 𝕜]

/-- Proof of 24.4, first sentence: `M_l ∩ U_S = M_l` for `M_l ⊆ W`. -/
private theorem trace_of_le {ι : Type} {U : HermitianLattice E ι 𝕜} {W a : U.Saturated} (h : a ≤ W) :
    (trace p W a).1 = a.1 :=
  inf_eq_left.2 ((le_sup_of_le_left (Sat.le_iff.1 h)).trans (finrank_image W).2.ge)

/-- Proof of 24.4: the spans of `M_l ∩ U_S` and `M_l` agree. -/
private theorem span_trace {ι : Type} {U : HermitianLattice E ι 𝕜} [Fintype ι] {W a : U.Saturated} :
    (trace p W a).span = a.span :=
  (span_inf_eq _ _).trans (inf_eq_left.2 (a.span_le.trans (span_modif _).le))

/-- Proof of 24.4: as the spans agree, the quotient of `M_l ∩ U_S` by `M_{l-1} ∩ U_S` is the image of `M_l ∩ U_S` in
`U_E / E M_{l-1}`, with the metric of `Q_l`. -/
private theorem subquot_trace {P : ∀ {n : ℕ}, HermitianLattice E (Fin n) 𝕜 → Prop} (h : P
    (((trace p W b).asLattice).pushForward (quotientMatrix a.span) (quotientMatrix_surjective _))) :
    P ((U.modif p (U.image p W)).subquotient (trace p W a) (trace p W b)) := by
  rwa [← span_trace (p := p) (W := W)] at h

/-- Proof of 24.4: for `l ≤ i` the `l`-th successive quotient of the chain is `Q_l`. -/
private theorem push_trace_of_le (h : b ≤ W) :
    ((trace p W b).asLattice).pushForward (quotientMatrix a.span) (quotientMatrix_surjective _) = U.subquotient a b :=
  HermitianLattice.ext (congrArg (imageUnder _) (trace_of_le h)) rfl

/-- Proof of 24.4: for `l > i` the projection `M_l → Q_l` maps `W + 𝔭M_l` onto `𝔭Q_l`, as `W ⊆ M_{l-1}`, with kernel
`U_S ∩ M_{l-1}`. -/
private theorem mapMat_trace (h : W ≤ a) (hab : a ≤ b) :
    imageUnder (quotientMatrix a.span) (W.1 ⊔ p • b.1) = p • imageUnder (quotientMatrix a.span) b.1 ∧
      (W.1 ⊔ p • b.1) ⊓ (LinearMap.ker (quotientMatrix a.span).mulVecLin).restrictScalars _ = (trace p W a).1 := by
  constructor
  · rw [imageUnder, Submodule.map_sup, Submodule.map_smul'', sup_eq_right.2]
    · rfl
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_of_eq_of_mem ((ker_quotientMatrix _).ge (Submodule.subset_span (h hx))) (zero_mem _)
  · rw [← inf_modif (h.trans hab), ker_quotientMatrix]
    exact le_antisymm (fun x hx => ⟨a.2.mem x (b.2.le hx.1.1) hx.2, hx.1.2⟩)
      fun x hx => ⟨⟨hab hx.1, hx.2⟩, Submodule.subset_span hx.1⟩

/-- Proof of 24.4: for `l > i` the `l`-th successive quotient of the chain is the lattice `𝔭Q_l`. -/
private theorem push_trace_of_ge (h : W ≤ a) (hab : a ≤ b) :
    ((trace p W b).asLattice).pushForward (quotientMatrix a.span) (quotientMatrix_surjective _) =
      (U.subquotient a b).idealMul p :=
  HermitianLattice.ext ((congrArg (imageUnder _) (inf_modif (h.trans hab))).trans (mapMat_trace h hab).1) rfl

end

/-- Proof of 24.4: the successive quotients of the chain are semistable, of the slopes `μ_(l)` for `l ≤ i` and
`μ_(l) - ϖ` for `l > i`, by 24.3 (a). -/
private theorem semistable_trace (hab : a ≤ b) (hs : (U.subquotient a b).Semistable) {c : Prop} [Decidable c]
    (below : c → b ≤ W) (above : ¬c → W ≤ a) :
    let Q := (U.modif p (U.image p W)).subquotient (trace p W a) (trace p W b)
    Q.Semistable ∧ Q.slopeOfLattice = (U.subquotient a b).slopeOfLattice - if c then 0 else varpi p := by
  refine subquot_trace
    (P := fun Q => Q.Semistable ∧ Q.slopeOfLattice = (U.subquotient a b).slopeOfLattice - if c then 0 else varpi p) ?_
  split_ifs with hc
  · rw [push_trace_of_le (below hc), sub_zero]
    exact ⟨hs, rfl⟩
  · rw [push_trace_of_ge (above hc) hab]
    generalize U.subquotient _ _ = Q at hs
    exact ⟨idealMul_spec.2.2.2 hs, (idealMul_spec (U := Q)).2.1 ⊤ hs.1.ne'⟩

/-- Proof of 24.4, last sentence: the slopes decrease strictly along the chain of the `M_l ∩ U_S`. This holds for
`W = 0` and `W = U` as well. -/
private theorem exists_isModifiedChain_of_le {M : ℕ → U.Saturated} {s i : ℕ} (h : U.IsSlopeChain M s) (hi : i ≤ s) :
    ∃ M', U.IsModifiedChain p M s i (U.modif p (U.image p (M i))) M' := by
  have mono {a b} (hab : a ≤ b) (hb : b ≤ s) : M a ≤ M b := by
    induction hab with
    | refl => rfl
    | step _ ih => exact (ih (Nat.le_of_succ_le hb)).trans (h.lt _ hb).le
  have quot l (hl : l < s) := semistable_trace (p := p) (h.lt l hl).le (h.semistable l hl) (c := l < i)
    (mono · hi) fun c => mono (not_lt.1 c) hl.le
  refine ⟨fun l => trace p (M i) (M l), (finrank_image _).2, rfl,
    ⟨.of_lt (Sat.ext ?_) (Sat.ext ?_) fun l hl => ?_, fun l hl => (quot l hl).1, fun l hl => ?_⟩,
    fun l hl => trace_of_le (mono hl hi), fun l hl lt => inf_modif (mono lt.le hl), fun l hl => (quot l hl).2⟩
  · rw [h.zero]; exact bot_inf_eq _
  · rw [h.last]; exact inf_eq_right.2 Residue.preimage_le
  · have := h.lt l hl
    rwa [lt_iff_le_not_ge, ← Sat.span_le_span, ← Sat.span_le_span, ← span_trace (p := p) (W := M i),
      ← span_trace (a := M (l + 1)) (p := p) (W := M i), Sat.span_le_span, Sat.span_le_span,
      ← lt_iff_le_not_ge] at this
  · have := h.falls l hl
    have := varpi_pos (p := p)
    rw [(quot _ hl).2, (quot l (by omega)).2]
    split_ifs <;> first | omega | linarith

omit [p.IsMaximal] [AllPlaces E 𝕜] in
/-- PAPER. Proposition 24.4: the canonical filtration of `U_S = W + 𝔭U` for a term `W = M_i`, and its slopes. A chain
with `IsSlopeChain` is the canonical filtration by (Characterization) of Corollary 10.8. -/
theorem exists_isModifiedChain [p.IsMaximal] [AllPlaces E 𝕜] {M : ℕ → U.Saturated} {s i : ℕ} (h : U.IsSlopeChain M s)
    (hi : 0 < i ∧ i < s) :
    ∃ M', U.IsModifiedChain p M s i (U.modif p (U.image p (M i))) M' :=
  exists_isModifiedChain_of_le h hi.2.le

private theorem isSlopeChain_term : U.IsSlopeChain U.degree.term U.degree.len :=
  have ⟨flag, semistable, falls⟩ := U.eq_term_iff.1 ⟨rfl, fun _ _ => rfl⟩
  ⟨flag, semistable, falls⟩

/-- The members of a chain with `IsSlopeChain` are the terms. -/
private theorem IsSlopeChain.isTerm_iff {M : ℕ → U.Saturated} {s : ℕ} (h : U.IsSlopeChain M s) {Y : U.Saturated} :
    U.IsTerm Y ↔ ∃ i ≤ s, Y = M i := by
  obtain ⟨rfl, term_eq⟩ := U.eq_term_iff.2 ⟨h.toIsFlag, h.semistable, h.falls⟩
  exact (U.isFlag_term.2 Y).trans (exists_congr fun i => and_congr_right fun hi => by rw [term_eq i hi])

end Gap

omit [p.IsMaximal] in
open Classical in
/-- What Proposition 24.4 says, for the terms `D.term l`, by the uniqueness in Corollary 10.8. -/
private theorem term_modif {i : ℕ} (hi : i ≤ U.degree.len)
    (chain : ∃ M', U.IsModifiedChain p U.degree.term U.degree.len i (U.modif p (U.image p (U.degree.term i))) M') :
    let D := U.degree
    let D' := (U.modif p (U.image p (D.term i))).degree
    D.len = D'.len ∧ (∀ l ≤ i, (D'.term l).1 = (D.term l).1) ∧
      (∀ l ≤ D.len, i < l → (D'.term l).1 = (D.term i).1 ⊔ p • (D.term l).1) ∧
      ∀ l < D.len, D'.muTerm (l + 1) = D.muTerm (l + 1) - if l < i then 0 else varpi p := by
  obtain ⟨M', c⟩ := chain
  obtain ⟨e, ht⟩ := (eq_term_iff _).2 ⟨c.canonical.toIsFlag, c.canonical.semistable, c.canonical.falls⟩
  refine ⟨e, fun l hl => ht l (hl.trans hi) ▸ c.below l hl, fun l hl lt => ht l hl ▸ c.above l hl lt, fun l hl => ?_⟩
  rw [← (U.roles hl).2.1, ← c.slopes l hl, ht l hl.le, ht _ hl]
  exact (roles _ (e ▸ hl)).2.1.symm

omit [AllPlaces E 𝕜] in
theorem image_ne_bot {ι : Type} {U : HermitianLattice E ι 𝕜} {W : U.Saturated} [Finite ι] (h : W ≠ ⊥) :
    U.image p W ≠ ⊥ := fun e =>
  have := Fintype.ofFinite ι
  h (Sat.ext (moduleRank_eq_zero_iff.1 (by rw [← (finrank_image (p := p) W).1, e, finrank_bot])))

theorem image_ne_top {W : U.Saturated} (h : W ≠ ⊤) :
    U.image p W ≠ ⊤ := fun e => h (U.degree.eq_of_le_of_rk_eq le_top (by
  rw [degree_rk, ← (finrank_image (p := p) W).1, e, finrank_top, Residue.finrank_eq U.finitelyGenerated,
    finrank_eq_rk]; rfl))

/-- A nonzero proper term `W` is `U ∩ E X` for a member `X` of `𝒲^S`, `S = S_W` (proof of Theorem 24.5, first part). -/
theorem IsTerm.exists_mem {W : U.Saturated} (hW : U.IsTerm W) (hb : W ≠ ⊥) (ht : W ≠ ⊤) {S}
    (hS : S = U.image p W) {η : ℝ} (h₀ : 0 ≤ η) (hη : η < varpi p / 2) {𝒲 : Finset (U.modif p S).Saturated} (w₀ : ⊥ ∈ 𝒲)
    (w₁ : ⊤ ∈ 𝒲) (w₂ : ∀ g ≤ U.rank, (U.modif p S).polygon g ≤ (U.modif p S).polygonOf 𝒲 g + η) :
    ∃ X ∈ 𝒲, W = U.saturationOf X.1 := by
  classical
  subst hS
  obtain ⟨i, -, rfl⟩ := U.degree.isTerm_iff.1 hW
  have hi : i < U.degree.len := not_le.1 (mt U.degree.term_eq_top_iff.2 ht)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := i) fun e => hb (e ▸ rfl)
  obtain ⟨e, h₁, -, h₂⟩ := term_modif hi.le (exists_isModifiedChain (p := p) isSlopeChain_term ⟨j.succ_pos, hi⟩)
  set V := U.modif p (U.image p (U.degree.term (j + 1)))
  have term_of_gap := h₁ _ le_rfl
  have lt {l : ℕ} (hl : l < U.degree.len) : V.degree.term l < V.degree.term (l + 1) := V.isFlag_term.1.lt l (e ▸ hl)
  set g := V.degree.rk (V.degree.term (j + 1))
  have gap : varpi p < V.degree.succSlope g - V.degree.succSlope (g + 1) := by
    rw [V.degree.succSlope_eq_muTerm (V.degree.rk_strictMono (lt (by omega))) le_rfl,
      V.degree.succSlope_eq_muTerm (Nat.lt_succ_self _) (V.degree.rk_strictMono (lt hi)),
      h₂ j (by omega), h₂ _ hi, ite_eq_left j.lt_succ_self, ite_eq_right (lt_irrefl _)]
    linarith [U.degree.muTerm_lt (i := j + 1) (by omega) (Nat.lt_succ_self _) hi]
  have twice : 2 * η < varpi p := by linarith
  refine ⟨_, V.degree.mem_of_polygon_le w₀ w₁ h₀ (fun g hg => w₂ g (hg.trans (rk_modif _).le))
    (Degree.isTerm_term _ (j + 1)) (lt (by omega)).ne_bot (lt hi).ne_top (twice.trans gap), ?_⟩
  rw [term_of_gap]
  exact (Sat.satOf_coe _).symm

/-- For a term `W` the successive slopes `μ_j` of `W + 𝔭U` are those of `U`
for `j ≤ rk W`, and smaller by `ϖ` for `j > rk W`. -/
theorem IsTerm.succSlope_modif {W : U.Saturated} (hW : U.IsTerm W) {j : ℕ} (h₁ : 1 ≤ j) (hj : j ≤ U.rank) :
    (U.modif p (U.image p W)).degree.succSlope j =
      U.degree.succSlope j - if j ≤ QL.moduleRank W.1 then 0 else varpi p := by
  classical
  obtain ⟨i, hi, rfl⟩ := U.degree.isTerm_iff.1 hW
  obtain ⟨l, hl, a, b⟩ := U.degree.exists_term_of_le h₁ hj
  obtain ⟨-, below, above, slopes⟩ := term_modif hi (exists_isModifiedChain_of_le (p := p) isSlopeChain_term hi)
  have rank {l} (hl : l ≤ U.degree.len) :
      QL.moduleRank ((U.modif p (U.image p (U.degree.term i))).degree.term l).1 =
        QL.moduleRank (U.degree.term l).1 := by
    rcases le_or_gt l i with le | lt
    · rw [below l le]
    · have le : (U.degree.term i).1 ≤ (U.degree.term l).1 := U.degree.term_mono lt.le
      rw [above l hl lt]
      refine (moduleRank_mono (sup_le le Submodule.smul_le_right)).antisymm ?_
      exact (moduleRank_ideal_smul (𝔞 := p) ne_bot_of_isMaximal).ge.trans (moduleRank_mono le_sup_right)
  rw [U.degree.succSlope_eq_muTerm a b,
    Degree.succSlope_eq_muTerm (i := l) _ (by rwa [degree_rk, rank hl.le]) (by rwa [degree_rk, rank hl]), slopes l hl]
  refine congrArg _ (if_congr ⟨fun e => b.trans (U.degree.rk_strictMono.monotone (U.degree.term_mono e)), fun e => ?_⟩
    rfl rfl)
  exact not_le.1 fun e' => a.not_ge (e.trans (U.degree.rk_strictMono.monotone (U.degree.term_mono e')))

/-- For a term `W` the canonical filtrations of `W + 𝔭U` and of `U` have the same terms contained in `W`. -/
private theorem IsTerm.isTerm_modif_iff {W : U.Saturated} (hW : U.IsTerm W) {Y : Submodule (𝓞 E) (ι → E)}
    (hY : Y ≤ W.1) :
    (∃ X : (U.modif p (U.image p W)).Saturated, (U.modif p (U.image p W)).IsTerm X ∧ X.1 = Y) ↔
      ∃ X : U.Saturated, U.IsTerm X ∧ X.1 = Y := by
  classical
  obtain ⟨i, hi, rfl⟩ := U.degree.isTerm_iff.1 hW
  obtain ⟨e, h₁, h₂, -⟩ := term_modif hi (exists_isModifiedChain_of_le (p := p) isSlopeChain_term hi)
  simp only [Degree.isTerm_iff, ← e]
  constructor <;> rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩ <;> rcases le_or_gt l i with le | lt
  · exact ⟨_, ⟨l, hl, rfl⟩, (h₁ l le).symm⟩
  · exact ⟨_, ⟨i, hi, rfl⟩, le_antisymm (le_sup_left.trans_eq (h₂ l hl lt).symm) hY⟩
  · exact ⟨_, ⟨l, hl, rfl⟩, h₁ l le⟩
  · exact ⟨_, ⟨i, hi, rfl⟩, (h₁ i le_rfl).trans (le_antisymm (U.degree.term_mono lt.le) hY)⟩

/-- For a term `W` the canonical filtrations of `W + 𝔭U` and of `U` have the same terms of rank at most `rk W`. -/
theorem IsTerm.isTerm_modif_iff_of_rk_le {W : U.Saturated} (hW : U.IsTerm W) {Y : Submodule (𝓞 E) (ι → E)}
    (hY : QL.moduleRank Y ≤ QL.moduleRank W.1) :
    (∃ X : (U.modif p (U.image p W)).Saturated, (U.modif p (U.image p W)).IsTerm X ∧ X.1 = Y) ↔
      ∃ X : U.Saturated, U.IsTerm X ∧ X.1 = Y := by
  have le_of_rk {L : HermitianLattice E ι 𝕜} {X X' : L.Saturated} (hX : L.IsTerm X) (hX' : L.IsTerm X')
      (rank : QL.moduleRank X.1 ≤ QL.moduleRank X'.1) :
      X.1 ≤ X'.1 := (Degree.IsTerm.le_total hX hX').elim id fun ge =>
    (L.degree.eq_of_le_of_rk_eq ge ((L.degree.rk_strictMono.monotone ge).antisymm rank)).ge
  obtain ⟨W', hW', same⟩ := (hW.isTerm_modif_iff (p := p) le_rfl).2 ⟨W, hW, rfl⟩
  constructor <;> rintro ⟨X, hX, rfl⟩
  · exact (hW.isTerm_modif_iff (same ▸ le_of_rk hX hW' (same ▸ hY))).1 ⟨X, hX, rfl⟩
  · exact (hW.isTerm_modif_iff (le_of_rk hX hW hY)).2 ⟨X, hX, rfl⟩

omit [p.IsMaximal] [AllPlaces E 𝕜] in
/-- PAPER. Section 24.2, second sentence: for a term `W = M_i` the canonical filtrations `(M'_l)` of `V = W + 𝔭U` and
`(M_l)` of `U` have the same terms contained in `W`, and the successive slopes `μ_j = p(j) - p(j - 1)`, `j > rk W`, of
`V` are smaller than those of `U` by `ϖ`. -/
theorem terms_and_slopes_modif [p.IsMaximal] [AllPlaces E 𝕜] [DecidableEq ι] {M : ℕ → U.Saturated} {s s' i : ℕ}
    (h : U.IsSlopeChain M s) (hi : i ≤ s)
    {V : HermitianLattice E ι 𝕜} (hV : V = U.modif p (U.image p (M i))) {M' : ℕ → V.Saturated}
    (h' : V.IsSlopeChain M' s') :
    V.carrierModule = (M i).1 ⊔ p • U.carrierModule ∧ (∀ Y ≤ (M i).1, (∃ l ≤ s', (M' l).1 = Y) ↔ ∃ l ≤ s, (M l).1 = Y) ∧
      ∀ j, QL.moduleRank (M i).1 < j → j ≤ U.rank →
        V.polygon j - V.polygon (j - 1) = U.polygon j - U.polygon (j - 1) - varpi p := by
  subst hV
  have term := h.isTerm_iff.2 ⟨i, hi, rfl⟩
  refine ⟨(finrank_image _).2, fun Y hY => ?_, fun j lt hj => ?_⟩
  · simpa only [h.isTerm_iff, h'.isTerm_iff, ← exists_and_right, and_assoc, exists_comm (α := Saturated _),
      exists_and_left, exists_eq_left] using term.isTerm_modif_iff (p := p) hY
  · exact (term.succSlope_modif (by omega) hj).trans (congrArg _ (ite_eq_right lt.not_ge))

omit [p.IsMaximal] [AllPlaces E 𝕜] in
/-- PAPER. The sentence after Definition 24.2: the `U_S` are the lattices between `𝔭U` and `U`. -/
theorem exists_modif_eq_iff {ι : Type} {U : HermitianLattice E ι 𝕜} {X : Submodule (𝓞 E) (ι → E)} :
    (∃ S, (U.modif p S).carrierModule = X) ↔ p • U.carrierModule ≤ X ∧ X ≤ U.carrierModule :=
  Residue.exists_preimage_eq_iff

variable {η : ℝ} {𝒲 : ∀ S, Finset (U.modif p S).Saturated} (h₀ : 0 ≤ η) (hη : η < varpi p / 2)
  (h𝒲 : ∀ S, S ≠ ⊥ → S ≠ ⊤ → ⊥ ∈ 𝒲 S ∧ ⊤ ∈ 𝒲 S ∧
    ∀ g ≤ U.rank, (U.modif p S).polygon g ≤ (U.modif p S).polygonOf (𝒲 S) g + η)

include h₀ hη h𝒲 in
/-- Every term of the canonical filtration is a candidate (proof of Theorem 24.5, first part). -/
theorem IsTerm.isCandidate {W : U.Saturated} (hW : U.IsTerm W) : U.IsCandidate p 𝒲 W := by
  by_cases hb : W = ⊥
  · exact .inl hb
  by_cases ht : W = ⊤
  · exact .inr (.inl ht)
  obtain ⟨w₀, w₁, w₂⟩ := h𝒲 _ (image_ne_bot hb) (image_ne_top ht)
  exact .inr (.inr ⟨_, image_ne_bot hb, image_ne_top ht, hW.exists_mem hb ht rfl h₀ hη w₀ w₁ w₂⟩)

include h₀ hη h𝒲 in
/-- Proof of Theorem 24.5, second part: the points of the candidates lie on or below the graph, all its vertices are
points of candidates, and a saturated submodule whose point is a vertex is the corresponding term. -/
private theorem isDeterminedBy [DecidableEq ι] : U.IsDeterminedBy {Y | U.IsCandidate p 𝒲 Y} := by
  have graph {x} (hx : x ∈ Set.Icc (0 : ℝ) U.rank) :
      U.OnUpperBoundary {Y | U.IsCandidate p 𝒲 Y} x (U.degree.polygonR x) :=
    U.degree.upperBoundary_image_eq (fun _ h => IsTerm.isCandidate h₀ hη h𝒲 h) hx ▸
      U.degree.isGreatest_upperBoundary (.inl rfl) (.inr (.inl rfl)) hx
  refine ⟨fun x hx => ⟨_, by simpa only [← Set.image_univ] using! U.degree.isGreatest_polygonR hx, graph hx⟩,
    fun g hg => ?_,
    fun M s h Y => ?_⟩
  · exact (show _ = U.polygon g from U.degree.polygonR_natCast g) ▸ graph ⟨g.cast_nonneg, mod_cast hg⟩
  · rw [← h.isTerm_iff, ← U.isTerm_iff_isVertex.1]
    exact (and_iff_right_of_imp fun term => term.isCandidate h₀ hη h𝒲).symm

omit [p.IsMaximal] [AllPlaces E 𝕜] in
/-- PAPER. Theorem 24.5, with the convex hulls in `ℝ²`. The sets `𝒲 S` for `S = 0` and `S = U/𝔭U` are not read. -/
theorem isDeterminedBy_candidates [p.IsMaximal] [AllPlaces E 𝕜] [DecidableEq ι] (_rank : 2 ≤ U.rank) (h₀ : 0 ≤ η)
    (hη : η < varpi p / 2) (h𝒲 : ∀ S, S ≠ ⊥ → S ≠ ⊤ → ⊥ ∈ 𝒲 S ∧ ⊤ ∈ 𝒲 S ∧
      ∀ g ≤ U.rank, (U.modif p S).polygon g ≤ (U.modif p S).polygonOf (𝒲 S) g + η) :
    U.IsDeterminedBy {Y | U.IsCandidate p 𝒲 Y} :=
  isDeterminedBy h₀ hη h𝒲

include h₀ hη h𝒲 in
/-- Theorem 24.5 in the form that Find uses, for the finite set `𝒞` of the candidates: the terms are the candidates
whose points are vertices of the upper boundary of the convex hull of the points of `𝒞`. -/
theorem isTerm_iff_of_candidates (rank : 2 ≤ U.rank) {𝒞 : Finset U.Saturated} (h𝒞 : ∀ Y, Y ∈ 𝒞 ↔ U.IsCandidate p 𝒲 Y)
    (Y : U.Saturated) : U.IsTerm Y ↔ Y ∈ 𝒞 ∧ U.degree.OnVertex 𝒞 Y := by
  classical
  have exact := isDeterminedBy_candidates rank h₀ hη h𝒲
  have mem (W) (hW : U.IsTerm W) : W ∈ 𝒞 :=
    (h𝒞 W).2 ((exact.terms _ _ isSlopeChain_term W).1 (isSlopeChain_term.isTerm_iff.1 hW)).1
  exact ⟨fun hY => ⟨mem Y hY, (U.degree.isTerm_iff_onVertex mem).1 hY⟩,
    fun hY => (U.degree.isTerm_iff_onVertex mem).2 hY.2⟩

end HermitianLattice

end QL
