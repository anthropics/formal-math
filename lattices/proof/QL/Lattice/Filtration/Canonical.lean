/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Filtration.Scale
public import QL.Lattice.Euclid.Flag.Chain
public import QL.Lattice.Slope.Canonical
public import PaperDefs.Common.Lattices

/-! # The canonical filtration of a Euclidean lattice (P01 Theorem 10.1, without the module structure) -/

public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X W : Submodule ℤ F} {Y : ℕ → Submodule ℤ F}
  {t : ℝ} {i j s : ℕ}

theorem IsSaturatedChain.isFlag {p : ℕ} (hY : IsSaturatedChain X Y p) :
    IsFlag (fun i => satOf X (Y i)) p ∧ ∀ i ≤ p, (satOf X (Y i)).1 = Y i :=
  have e (i) (hi : i ≤ p) : (satOf X (Y i)).1 = Y i := (hY.isSat i hi).satOf_eq
  ⟨.of_lt (Sat.ext ((e 0 p.zero_le).trans hY.zero)) (Sat.ext ((e p le_rfl).trans hY.last)) fun i hi => by
    rw [Sat.lt_iff, e i hi.le, e _ hi]; exact hY.lt i hi, e⟩

private theorem isChain_of_isFlag {Z : ℕ → Sat X} {p : ℕ} (hZ : IsFlag Z p)
    (e : ∀ i ≤ p, Y i = (Z i).1) : IsSaturatedChain X Y p :=
  ⟨(e 0 p.zero_le).trans (congrArg _ hZ.zero), (e p le_rfl).trans (congrArg _ hZ.last), fun i hi => e i hi ▸ (Z i).2,
    fun i hi => by rw [e i hi.le, e _ hi]; exact hZ.lt i hi⟩

/-- `X` is its own destabilizing sublattice if and only if it is semistable; as printed:
`ModuleLattices.destab_eq_iff`. -/
theorem isDestabilizing_self_iff : IsDestabilizing X X ↔ Semistable X :=
  ⟨fun H => ⟨H.1.2.1, H.1.2.2.symm⟩, fun H => ⟨⟨le_rfl, H.1, H.2.symm⟩, fun _ hW => hW.1⟩⟩

theorem IsDestabilizing.ndMin_eq (h : IsDestabilizing W X) : .ofReal (normalizedDet W) = extendedMinNormalizedDet X :=
  h.1.2.2 ▸ ofReal_minNormalizedDet (ne_bot_of_le_ne_bot h.1.2.1 h.1.1)

variable [FiniteDimensional ℝ F]

/-- The term `X_i` of the canonical filtration. -/
noncomputable abbrev term (h : IsDiscreteLattice X) (i : ℕ) : Submodule ℤ F := ((degree h).term i).1

theorem isLat_along_term (h : IsDiscreteLattice X) (hij : i ≤ j) :
    IsDiscreteLattice (quotientLattice (term h i) (term h j)) :=
  Sat.isLat_along h ((degree h).term_mono hij)

/-- The chains of Theorem 10.1, first assertion, in terms of slopes. -/
theorem isStableChain_iff_isCanonical (h : IsDiscreteLattice X) :
    IsStableChain X Y s ↔ ∃ Z, (degree h).IsCanonical Z s ∧ ∀ i ≤ s, Y i = (Z i).1 := by
  have key {a b c : Sat X} (h₁ : a ≤ b) (h₂ : b ≤ c) :
      (degree h).slope b c < (degree h).slope a b ↔ normalizedDet (quotientLattice a.1 b.1) <
        normalizedDet (quotientLattice b.1 c.1) := by
    rw [(Sat.isLat_along h h₁).nd_eq_exp, (Sat.isLat_along h h₂).nd_eq_exp, Real.exp_lt_exp, neg_lt_neg_iff,
      slope_eq_mu_along h h₁, slope_eq_mu_along h h₂]
  constructor
  · intro H
    obtain ⟨flag, e⟩ := H.isFlag
    refine ⟨_, ⟨flag, fun i hi => ?_, fun i hi => ?_⟩, fun i hi => (e i hi).symm⟩
    · rw [semistableOn_iff h (flag.lt i hi).le, e i hi.le, e _ hi]
      exact H.semistable i hi
    · rw [key (flag.lt i (by omega)).le (flag.lt _ hi).le, e i (by omega), e _ hi.le, e _ hi]
      exact H.rises i hi
  · rintro ⟨Z, hc, e⟩
    refine ⟨isChain_of_isFlag hc.toIsFlag e, fun i hi => ?_, fun i hi => ?_⟩
    · rw [e i hi.le, e _ hi, ← semistableOn_iff h (hc.lt i hi).le]
      exact hc.semistable i hi
    · rw [e i (by omega), e _ hi.le, e _ hi, ← key (hc.lt i (by omega)).le (hc.lt _ hi).le]
      exact hc.falls i hi

/-- Theorem 10.1, first assertion: there is exactly one such chain, that of the terms. -/
theorem isStableChain_iff (h : IsDiscreteLattice X) :
    IsStableChain X Y s ↔ s = (degree h).len ∧ ∀ i ≤ s, Y i = term h i :=
  (isStableChain_iff_isCanonical h).trans
    ⟨fun ⟨_, hc, e⟩ => ⟨hc.eq_term.1, fun i hi => (e i hi).trans (congrArg _ (hc.eq_term.2 i hi))⟩,
      fun ⟨len_eq, e⟩ => ⟨_, len_eq ▸ (degree h).isCanonical_term, e⟩⟩

/-- An isometry of `X` onto itself keeps the terms. -/
theorem linearImage_term_eq (h : IsDiscreteLattice X) (f : F →ₗ[ℝ] F) (hm : linearImage f X = X)
    (hf : ∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖) (i : ℕ) :
    linearImage f (term h i) = term h i := by
  obtain ⟨t, e⟩ := (degree h).isTerm_term i
  rw [term, e, linearImage_ge_eq h f hm hf t]

theorem IsDiscreteLattice.len_pos (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) : 0 < (degree h).len :=
  Nat.pos_of_ne_zero fun e => h0 (congrArg Subtype.val ((degree h).len_eq_zero_iff.1 e)).symm

/-- P01, proof of Theorem 10.1, last assertion: for `t = μ_max(X)` we have `deg W - t rk W ≤ 0` for all sublattices `W`,
with equality if and only if `W = 0` or `nd W = nd_min X`. -/
private theorem deg_sub_nonpos (h : IsDiscreteLattice X) (ht : (degree h).muMax = t) (hW : W ≤ X) :
    deg W - t * latticeRank W ≤ 0 ∧
      (deg W - t * latticeRank W = 0 ↔ W = ⊥ ∨ normalizedDet W = minNormalizedDet X) := by
  have hL := h.mono hW
  rcases eq_or_ne W ⊥ with rfl | h0
  · simp [deg, covol_bot, hL.rk_eq_zero_iff.2 rfl]
  have hr : (0 : ℝ) < latticeRank W := Nat.cast_pos.2 (Nat.pos_of_ne_zero (hL.rk_eq_zero_iff.not.2 h0))
  rw [eq_comm (b := minNormalizedDet X), ← ndMin_eq_ofReal_iff (ne_bot_of_le_ne_bot h0 hW) hL.nd_pos.le,
    eq_comm (b := ENNReal.ofReal _),
    h.ofReal_nd_eq_ndMin_iff hW, ht, EReal.coe_eq_coe_iff, hL.deg_eq_mu_mul, ← sub_mul, mul_eq_zero, sub_eq_zero]
  exact ⟨mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (EReal.coe_le_coe_iff.1 ((h.mu_le_muMax hW h0).trans_eq ht)))
    hr.le, by simp [hr.ne', h0]⟩

/-- P01 Definition 9.3: the destabilizing sublattice exists; it is the first term (proof of 10.1, last assertion, by
10.8 (a), (b) and 10.7 (b)). -/
theorem isDestabilizing_term_one (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) : IsDestabilizing (term h 1) X := by
  have hl : 1 ≤ (degree h).len := h.len_pos h0
  have ht : (degree h).muMax = (degree h).muTerm 1 := (degree h).muMaxOn_term (i := 0) hl
  have ge_eq_first := (degree h).ge_muTerm le_rfl hl
  have hT := ((degree h).term 1).2.le
  have h0 : term h 1 ≠ ⊥ := fun e => ((degree h).term_lt_term one_pos hl).ne' (Sat.ext e)
  obtain ⟨nonpos, zero_iff⟩ := deg_sub_nonpos h ht hT
  refine ⟨⟨hT, h0, (zero_iff.1 (nonpos.antisymm ?_)).resolve_left h0⟩, fun W ⟨hW, _, hn⟩ => ?_⟩
  · exact ((deg_sub_nonpos h ht bot_le).2.2 (.inl rfl)).ge.trans
      (by simpa only [ge_eq_first] using deg_sub_le_ge h bot_le ((degree h).muTerm 1))
  · simpa only [ge_eq_first] using le_ge_of_deg_sub_eq (t := (degree h).muTerm 1) h hW
      (by rw [ge_eq_first]; exact nonpos.trans ((deg_sub_nonpos h ht hW).2.2 (.inr hn)).ge)

/-- `M_{i+1} / M_i` is the destabilizing sublattice of `X / M_i`. -/
theorem isDestabilizing_along_term (h : IsDiscreteLattice X) (hi : i < (degree h).len) :
    IsDestabilizing (quotientLattice (term h i) (term h (i + 1))) (quotientLattice (term h i) X) := by
  have hle := (degree h).term_mono hi.le
  have h' := Sat.isLat_along h hle
  let e := embAlong h hle h'
  have := isDestabilizing_term_one h' fun e0 => by
    have := e.len_of_term le_rfl
    rw [(degree h').len_eq_zero_iff.2 (Sat.ext e0.symm)] at this
    omega
  rwa [term, ← along_preim ((degree h').term 1).2.le, show preim _ _ _ = _ from congrArg Subtype.val
    (e.term_of_term le_rfl hi), Degree.term_len] at this

/-- Theorem 10.1, last assertion: the chain is that of P01 Definition 9.3. -/
theorem isCanonical_iff (h : IsDiscreteLattice X) :
    IsCanonical X Y s ↔ s = (degree h).len ∧ ∀ i ≤ s, Y i = term h i := by
  constructor
  · intro H
    have step (i) (hi : i < s) (e : Y i = term h i) : i < (degree h).len := not_le.1 fun hl => by
      rw [term, (degree h).term_eq_top_iff.2 hl] at e
      exact (H.lt i hi).not_ge ((H.isSat _ hi).le.trans_eq e.symm)
    have e (i) (hi : i ≤ s) : Y i = term h i := by
      induction i with
      | zero => exact H.zero
      | succ i ih =>
        have e := ih (by omega)
        have hu := (H.destabilizing i hi).unique (e ▸ isDestabilizing_along_term h (step i hi e))
        have hT := ((degree h).term (i + 1)).2
        exact le_antisymm (hT.le_of_along_le (e.trans_le ((degree h).term_mono i.le_succ)) (H.isSat _ hi).le hu.le)
          ((H.isSat _ hi).le_of_along_le (H.lt i hi).le hT.le hu.ge)
    refine ⟨le_antisymm (not_lt.1 fun hl => (step _ hl (e _ hl.le)).false) ((degree h).term_eq_top_iff.1 ?_), e⟩
    exact Sat.ext ((e s le_rfl).symm.trans H.last)
  · rintro ⟨rfl, e⟩
    refine ⟨isChain_of_isFlag (degree h).isCanonical_term.toIsFlag e, fun i hi => ?_⟩
    rw [e i hi.le, e _ hi]
    exact isDestabilizing_along_term h hi

theorem isCanonical_term {L : Submodule ℤ F} (h : IsDiscreteLattice L) : IsCanonical L (term h) (degree h).len :=
  (isCanonical_iff h).2 ⟨rfl, fun _ _ => rfl⟩

/-- GUARD. The canonical filtration is the chain with semistable quotients of increasing normalized determinants. -/
theorem isCanonical_iff_isStableChain {L : Submodule ℤ F} {Y : ℕ → Submodule ℤ F} {k : ℕ} (h : IsDiscreteLattice L) :
    IsCanonical L Y k ↔ IsStableChain L Y k :=
  (isCanonical_iff h).trans (isStableChain_iff h).symm

/-- The terms of the canonical filtration, from `0` to `X`. -/
@[expose] noncomputable def terms {L : Submodule ℤ F} (h : IsDiscreteLattice L) : List (Submodule ℤ F) :=
  (List.range ((degree h).len + 1)).map (term h)

theorem isCanonicalList_iff {L : Submodule ℤ F} (h : IsDiscreteLattice L) {Y : List (Submodule ℤ F)} :
    IsCanonicalList L Y ↔ Y = terms h := by
  rw [IsCanonicalList, isCanonical_iff h]
  constructor
  · rintro ⟨h0, e, H⟩
    have len : Y.length = (degree h).len + 1 := by have := List.length_pos_iff.2 h0; omega
    exact List.ext_getElem (by simp [terms, len]) fun i hi _ => by simpa [terms, hi] using H i (by omega)
  · rintro rfl
    exact ⟨by simp [terms], by simp [terms], fun i hi => by simp [terms, Nat.lt_succ_iff.2 (by simpa [terms] using hi)]⟩

end QL.Euclid
