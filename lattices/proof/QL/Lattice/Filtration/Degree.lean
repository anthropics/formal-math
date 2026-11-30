/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Saturated.Image
public import QL.Lattice.Slope.Transport
public import QL.Lattice.Filtration.NdMin
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import QL.Lattice.Euclid.Sub.Submodular
import QL.Lattice.Euclid.Flag.Basic
public import QL.Lattice.Reduce.Finite
import QL.LinAlg.Saturated.Integer

/-! # Degrees and slopes of Euclidean lattices (P01 Section 10 for `𝓞 = ℤ`) -/

public section

namespace QL.Euclid

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] {X W Y : Submodule ℤ F}

/-- The degree `-log det X` of a Euclidean lattice (P01 (10.2) for `𝓞 = ℤ`). -/
@[expose] noncomputable def deg (X : Submodule ℤ F) : ℝ := -Real.log (covolume X)

/-- The slope of a Euclidean lattice. -/
@[expose] noncomputable def mu (X : Submodule ℤ F) : ℝ := deg X / latticeRank X

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ F']

/-! ## P01 Lemma 10.5 -/

/-- (Additivity) -/
theorem _root_.QL.IsSaturated.deg_along (hs : IsSaturated W X) (h : IsDiscreteLattice X) :
    deg X = deg W + deg (quotientLattice W X) := by
  rw [deg, hs.covol_eq_mul h, Real.log_mul (h.mono hs.le).covol_pos.ne' (hs.isLat_along h).covol_pos.ne', neg_add, deg,
    deg]

/-- (Index) -/
theorem IsDiscreteLattice.deg_eq_sub_log_relIndex (h : IsDiscreteLattice X) (hY : Y ≤ X)
    (hr : latticeRank Y = latticeRank X) :
    deg Y = deg X - Real.log (Y.toAddSubgroup.relIndex X.toAddSubgroup) := by
  rw [deg, h.covol_eq_relIndex_mul hY hr, Real.log_mul (mod_cast h.relIndex_ne_zero hY hr) h.covol_pos.ne', deg]
  ring

/-- (Index), last assertion, weak form. -/
theorem IsDiscreteLattice.deg_le_satOf (h : IsDiscreteLattice X) (hY : Y ≤ X) : deg Y ≤ deg (satOf X Y).1 :=
  ((h.mono (satOf X Y).2.le).deg_eq_sub_log_relIndex (le_satOf hY) (h.rk_satOf hY).symm).trans_le
    (sub_le_self _ (Real.log_natCast_nonneg _))

/-- (Index), last assertion: a sublattice that is not primitive has index at least 2 in its saturation. -/
theorem IsDiscreteLattice.deg_add_log_two_le (h : IsDiscreteLattice X) (hY : Y ≤ X) (hs : ¬IsSaturated Y X) :
    deg Y + Real.log 2 ≤ deg (satOf X Y).1 := by
  have lat := h.mono (satOf X Y).2.le
  have finite := lat.relIndex_ne_zero (le_satOf hY) (h.rk_satOf hY).symm
  have proper : Y.toAddSubgroup.relIndex (satOf X Y).1.toAddSubgroup ≠ 1 := fun e =>
    hs ((le_antisymm (le_satOf hY) (AddSubgroup.relIndex_eq_one.1 e)).symm ▸ (satOf X Y).2)
  rw [lat.deg_eq_sub_log_relIndex (le_satOf hY) (h.rk_satOf hY).symm, sub_add, sub_le_self_iff, sub_nonneg]
  exact Real.log_le_log two_pos (by exact_mod_cast (by omega))

/-- (Index), last assertion. -/
theorem IsDiscreteLattice.deg_lt_satOf (h : IsDiscreteLattice X) (hY : Y ≤ X) (hs : ¬IsSaturated Y X) :
    deg Y < deg (satOf X Y).1 :=
  (lt_add_of_pos_right _ (Real.log_pos one_lt_two)).trans_le (h.deg_add_log_two_le hY hs)

/-- (Images), without division: `Z = X ∩ ker f`, `‖f‖ ≤ c` on `X_ℝ`. -/
theorem IsDiscreteLattice.deg_sub_le_linearImage (h : IsDiscreteLattice X) (f : F →ₗ[ℝ] F')
    (h' : IsDiscreteLattice (linearImage f X)) {c : ℝ} (hc : 0 < c) (hf : ∀ x ∈ linearSpan X, ‖f x‖ ≤ c * ‖x‖) :
    deg X - deg (X ⊓ (LinearMap.ker f).restrictScalars ℤ) ≤
      deg (linearImage f X) + latticeRank (linearImage f X) * Real.log c := by
  have sat := isSaturated_inf X (LinearMap.ker f)
  have logs := Real.log_le_log h'.covol_pos (h.covol_linearImage_le_along h' hf)
  rw [Real.log_mul (pow_pos hc _).ne' (sat.isLat_along h).covol_pos.ne', Real.log_pow] at logs
  rw [sat.deg_along h, deg.eq_1 (quotientLattice _ _), deg.eq_1 (linearImage _ _)]
  linarith

/-- (Duality), first assertion. -/
theorem IsDiscreteLattice.deg_dual (h : IsDiscreteLattice X) : deg (dual X) = -deg X := by
  rw [deg, deg, h.covol_dual_eq, one_div, Real.log_inv]

/-- P01 Lemma 10.10 (a) for `𝓞 = ℤ`. -/
theorem IsDiscreteLattice.deg_add_deg_le (h : IsDiscreteLattice X) (a b : Sat X) :
    deg a.1 + deg b.1 ≤ deg (a ⊓ b).1 + deg (a ⊔ b).1 := by
  have submodular := h.log_covol_inf_add_sup_le a.2.le b.2 0
  have index := h.deg_le_satOf (sup_le a.2.le b.2.le)
  simp only [deg, Sat.sup_eq, Sat.coe_inf] at *
  linarith

/-- Rank and degree on the primitive sublattices of a Euclidean lattice. -/
@[expose] noncomputable def degree (h : IsDiscreteLattice X) : Degree (Sat X) where
  rk W := latticeRank W.1
  deg W := deg W.1
  rk_bot := latticeRank_bot
  deg_bot := by simp [deg, covol_bot]
  rk_strictMono _ b hab := (Sat.isSaturated_of_le hab.le).rk_lt (h.mono b.2.le) fun e => hab.ne (Sat.ext e)
  rk_modular a b := by
    rw [Sat.sup_eq, h.rk_satOf (sup_le a.2.le b.2.le), Sat.coe_inf, add_comm (latticeRank (a.1 ⊓ b.1)),
      h.rk_sup_add_rk_inf a.2.le b.2.le]
  supermodular := h.deg_add_deg_le
  finite_le c := ((h.finite_covol_le (Real.exp (-c))).preimage Subtype.val_injective.injOn).subset
    fun a ha => ⟨a.2.le, (Real.log_le_iff_le_exp (h.mono a.2.le).covol_pos).1 (le_neg.1 ha)⟩
  exists_rk g hg := by
    obtain ⟨b, hb⟩ := exists_isBasis h
    exact ⟨⟨_, hb.isSaturated_flag g⟩, hb.latticeRank_flag hg⟩

@[simp] theorem degree_rk (h : IsDiscreteLattice X) (W : Sat X) : (degree h).rk W = latticeRank W.1 := rfl

@[simp] theorem degree_deg (h : IsDiscreteLattice X) (W : Sat X) : (degree h).deg W = deg W.1 := rfl

section

variable (h : IsDiscreteLattice X) {a b : Sat X}
include h

theorem _root_.QL.Sat.isLat_along (le : a ≤ b) : IsDiscreteLattice (quotientLattice a.1 b.1) :=
  (Sat.isSaturated_of_le le).isLat_along (b.isLat h)

theorem _root_.QL.Sat.rk_mono (le : a ≤ b) : latticeRank a.1 ≤ latticeRank b.1 := (degree h).rk_mono le

theorem _root_.QL.Sat.eq_of_rk_le (le : a ≤ b) (rk_le : latticeRank b.1 ≤ latticeRank a.1) : a = b :=
  (degree h).eq_of_le_of_rk_eq le ((Sat.rk_mono h le).antisymm rk_le)

end

/-! ## The dictionary between determinants and slopes (P01, figure in Section 10) -/

theorem IsDiscreteLattice.nd_eq_exp (h : IsDiscreteLattice X) : normalizedDet X = Real.exp (-mu X) := by
  rw [normalizedDet, Real.rpow_def_of_pos h.covol_pos, mu, deg, neg_div, neg_neg, div_eq_mul_inv]

theorem IsDiscreteLattice.ofReal_nd (h : IsDiscreteLattice X) :
    ENNReal.ofReal (normalizedDet X) = EReal.exp (-(mu X : EReal)) := by
  rw [h.nd_eq_exp, ← EReal.coe_neg, EReal.exp_coe]

theorem IsDiscreteLattice.deg_eq_mu_mul (h : IsDiscreteLattice X) : deg X = mu X * latticeRank X := by
  by_cases h0 : latticeRank X = 0
  · rw [h0, h.rk_eq_zero_iff.1 h0]
    simp [deg, covol_bot]
  · rw [mu, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 h0)]

theorem IsDiscreteLattice.mu_degree (h : IsDiscreteLattice X) : (degree h).mu = mu X := (degree h).mu_eq

theorem slope_eq_mu_along (h : IsDiscreteLattice X) {a b : Sat X} (hab : a ≤ b) :
    (degree h).slope a b = mu (quotientLattice a.1 b.1) := by
  have hs := a.2.of_le hab b.2.le
  simp [Degree.slope, mu, hs.deg_along (h.mono b.2.le), ← hs.rk_along_add (h.mono b.2.le)]

/-- `μ_max` bounds the slopes of all nonzero sublattices. -/
theorem IsDiscreteLattice.mu_le_muMax (h : IsDiscreteLattice X) (hW : W ≤ X) (h0 : W ≠ ⊥) :
    (mu W : EReal) ≤ (degree h).muMax := by
  refine le_trans (EReal.coe_le_coe ?_) ((degree h).slope_le_muMaxOn (c := satOf X W)
    (bot_lt_iff_ne_bot.2 fun e => h0 (le_bot_iff.1 ((le_satOf hW).trans_eq (congrArg Subtype.val e)))) le_top)
  rw [Degree.slope_bot, degree_rk, degree_deg, h.rk_satOf hW]
  exact div_le_div_of_nonneg_right (h.deg_le_satOf hW) (Nat.cast_nonneg _)

theorem IsDiscreteLattice.ndMin_eq (h : IsDiscreteLattice X) :
    extendedMinNormalizedDet X = EReal.exp (-(degree h).muMax) := by
  refine le_antisymm ?_ (le_iInf₂ fun W hW => ?_)
  · rcases (bot_le : (⊥ : Sat X) ≤ ⊤).eq_or_lt with e | e
    · rw [Degree.muMax, e, Degree.muMaxOn_self]
      exact le_top
    obtain ⟨c, hc, -, e'⟩ := (degree h).exists_muMaxOn_eq e
    rw [Degree.muMax, e', Degree.slope_bot]
    exact iInf₂_le_of_le c.1 ⟨c.2.le, fun e => hc.ne' (Sat.ext e)⟩ (h.mono c.2.le).ofReal_nd.le
  · rw [(h.mono hW.1).ofReal_nd, EReal.exp_le_exp_iff, EReal.neg_le_neg_iff]
    exact h.mu_le_muMax hW.1 hW.2

theorem IsDiscreteLattice.ofReal_nd_eq_ndMin_iff (h : IsDiscreteLattice X) (hW : W ≤ X) :
    ENNReal.ofReal (normalizedDet W) = extendedMinNormalizedDet X ↔ (mu W : EReal) = (degree h).muMax := by
  rw [(h.mono hW).ofReal_nd, h.ndMin_eq, EReal.exp_strictMono.injective.eq_iff, neg_inj]

theorem IsDiscreteLattice.semistable_iff (h : IsDiscreteLattice X) : Semistable X ↔ (degree h).Semistable := by
  rw [semistable_iff_ndMin, Degree.Semistable, Degree.semistableOn_iff_muMaxOn, eq_comm,
    h.ofReal_nd_eq_ndMin_iff le_rfl,
    ← h.mu_degree, eq_comm, Sat.lt_iff, bot_lt_iff_ne_bot.symm]
  rfl

/-! ## Sublattices, quotients, duals and isometric images -/

variable (h : IsDiscreteLattice X)

/-- The primitive sublattices of `W' / W` are the `Y / W`, `W ⊆ Y ⊆ W'`. -/
@[expose] noncomputable def embAlong {a b : Sat X} (hab : a ≤ b) (h' : IsDiscreteLattice (quotientLattice a.1 b.1)) :
    Degree.Emb (degree h') (degree h) a b where
  toEmb := Sat.embComap (projAlong (a.1 : Set F)) b
  range_eq := Sat.range_embComap hab (le_antisymm (fun _ hx => projAlong_eq_zero_iff.1 hx.2)
    fun _ hx => ⟨Sat.span_le_span.2 hab hx, projAlong_eq_zero_iff.2 hx⟩)
  rk_eq y := (add_comm ..).trans ((Sat.isSaturated_of_le hab).rk_preim (b.isLat h) y.2.le).symm
  deg_eq y := by
    change deg y.1 + deg a.1 = deg (preim a.1 b.1 y.1)
    rw [((Sat.isSaturated_of_le hab).of_le (le_preim hab _) inf_le_left).deg_along ((b.isLat h).mono inf_le_left),
      along_preim y.2.le, add_comm]

/-- The primitive sublattices of a primitive sublattice. -/
@[expose] noncomputable def embSub (b : Sat X) (h' : IsDiscreteLattice b.1) :
    Degree.Emb (degree h') (degree h) ⊥ b where
  toEmb := Sat.embSub b
  range_eq := Sat.range_embSub b
  rk_eq _ := congrArg _ (degree h).rk_bot
  deg_eq _ := (congrArg _ (degree h).deg_bot).trans (add_zero _)

/-- (Duality): `W ↦ W^⊥` is a bijection onto the primitive sublattices of the dual. -/
@[expose] noncomputable def isoDual : Degree.Iso (degree h).dual (degree h.isLat_dual) :=
  .ofSurjective (.ofMapLEIff (fun W => ⟨_, isSat_ann X (OrderDual.ofDual W).1⟩) fun W W' =>
      ⟨fun hW => (W'.2.ann_ann h).ge.trans ((ann_anti hW).trans (W.2.ann_ann h).le), ann_anti⟩)
    (fun V => ⟨OrderDual.toDual ⟨_, h.dual_dual ▸ isSat_ann (dual X) V.1⟩,
      Sat.ext (by simpa only [h.dual_dual] using! V.2.ann_ann h.isLat_dual)⟩)
    (fun W => by
      change latticeRank X - latticeRank W.1 = latticeRank (ann X W.1)
      rw [← dual_along W.2.le, (W.2.isLat_along h).rk_dual, W.2.rk_along h])
    fun W => by
      change deg W.1 - deg X = deg (ann X W.1)
      rw [← dual_along W.2.le, (W.2.isLat_along h).deg_dual, W.2.deg_along h]
      ring

/-- A linear map that keeps the norms on `X_ℝ` keeps ranks and degrees. -/
@[expose] noncomputable def isoLinearImage {f : F →ₗ[ℝ] F'} (hf : ∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖)
    (h' : IsDiscreteLattice (linearImage f X)) : Degree.Iso (degree h) (degree h') :=
  have similar (W : Sat X) := (W.isLat h).isometric_linearImage fun x hx => hf x (Submodule.span_mono W.2.le hx)
  .ofSurjective (Sat.mapIso f (disjoint_ker_of_norm_eq hf)).toOrderEmbedding (OrderIso.surjective _)
    (fun W => (similar W).rk_eq.symm)
    fun W => congrArg (-Real.log ·) (similar W).covol_eq.symm

/-- (Duality) of P01 Lemma 10.5, last assertion. -/
theorem IsDiscreteLattice.muMax_dual : (degree h.isLat_dual).muMax = -(degree h).muMin :=
  (isoDual h).muMax_eq.symm.trans ((degree h).muMaxOn_dual ⊥ ⊤)

theorem muMax_along (a b : Sat X) (hab : a ≤ b) (h' : IsDiscreteLattice (quotientLattice a.1 b.1)) :
    (degree h').muMax = (degree h).muMaxOn a b := (embAlong h hab h').muMax_eq

theorem muMin_along (a b : Sat X) (hab : a ≤ b) (h' : IsDiscreteLattice (quotientLattice a.1 b.1)) :
    (degree h').muMin = (degree h).muMinOn a b := (embAlong h hab h').muMin_eq

theorem muMin_sub (b : Sat X) (h' : IsDiscreteLattice b.1) : (degree h').muMin = (degree h).muMinOn ⊥ b :=
  (embSub h b h').muMin_eq

theorem semistableOn_iff {a b : Sat X} (hab : a ≤ b) :
    (degree h).SemistableOn a b ↔ Semistable (quotientLattice a.1 b.1) :=
  have h' := Sat.isLat_along h hab
  (embAlong h hab h').semistable_iff.symm.trans h'.semistable_iff.symm

end QL.Euclid
