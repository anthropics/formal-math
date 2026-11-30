/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Slope.Basic

/-! # Duals, quotients and isomorphisms of degree functions -/

public section

namespace QL.Degree

variable {α α' : Type} [Lattice α] [BoundedOrder α] [Lattice α'] [BoundedOrder α'] (D : Degree α) {a b w : α}

/-- The dual lattice: `W` stands for `W^⊥ = (M / W)^∨` ((Duality) of P01 Lemma 10.5). -/
@[expose] def dual : Degree αᵒᵈ where
  rk x := D.rk ⊤ - D.rk (OrderDual.ofDual x)
  deg x := D.deg (OrderDual.ofDual x) - D.deg ⊤
  rk_bot := Nat.sub_self _
  deg_bot := sub_self _
  rk_strictMono a b h := by
    have h1 := D.rk_strictMono (show OrderDual.ofDual b < OrderDual.ofDual a from h)
    have h2 := D.rk_strictMono.monotone (le_top : OrderDual.ofDual a ≤ ⊤)
    dsimp only
    omega
  rk_modular a b := by
    have h := D.rk_modular (OrderDual.ofDual a) (OrderDual.ofDual b)
    have h1 (x : α) : D.rk x ≤ D.rk ⊤ := D.rk_strictMono.monotone le_top
    have := h1 (OrderDual.ofDual a)
    have := h1 (OrderDual.ofDual b)
    have := h1 (OrderDual.ofDual a ⊓ OrderDual.ofDual b)
    have := h1 (OrderDual.ofDual a ⊔ OrderDual.ofDual b)
    simp only [ofDual_inf, ofDual_sup]
    omega
  supermodular a b := by
    simp only [ofDual_inf, ofDual_sup]
    linarith [D.supermodular (OrderDual.ofDual a) (OrderDual.ofDual b)]
  finite_le c := (D.finite_le (c + D.deg ⊤)).subset fun _ hx => le_sub_iff_add_le.1 hx
  exists_rk g hg := by
    obtain ⟨a, ha⟩ := D.exists_rk (D.rk ⊤ - g) (Nat.sub_le _ _)
    have : g ≤ D.rk ⊤ := hg.trans (Nat.sub_le _ _)
    exact ⟨OrderDual.toDual a, by simp only [OrderDual.ofDual_toDual, ha]; omega⟩

theorem slope_dual (a b : α) : D.dual.slope (OrderDual.toDual b) (OrderDual.toDual a) = -D.slope a b := by
  simp only [slope, dual, OrderDual.ofDual_toDual, Nat.cast_sub (D.rk_le_top _)]
  rw [← neg_div]
  congr 1 <;> ring

theorem muMaxOn_dual (a b : α) : D.dual.muMaxOn (OrderDual.toDual b) (OrderDual.toDual a) = -D.muMinOn a b := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) (EReal.neg_le.1 (le_iInf₂ fun x hx => EReal.neg_le.1 ?_))
  · exact (congrArg _ (D.slope_dual (OrderDual.ofDual x) b)).trans_le
      (EReal.neg_le_neg_iff.2 (D.muMinOn_le_slope (c := OrderDual.ofDual x) hx.2 hx.1))
  · rw [← EReal.coe_neg, ← slope_dual]
    exact D.dual.slope_le_muMaxOn hx.2 hx.1

theorem semistableOn_dual :
    D.dual.SemistableOn (OrderDual.toDual b) (OrderDual.toDual a) ↔ D.SemistableOn a b := by
  rw [semistableOn_iff_muMaxOn, semistableOn_iff_muMinOn, muMaxOn_dual, slope_dual, EReal.coe_neg, neg_inj]
  rfl

/-- `D'` is the quotient `b / a` in `D`: its saturated submodules are those between `a` and `b`. -/
structure Emb (D' : Degree α') (D : Degree α) (a b : α) where
  /-- the saturated submodule of `D` that belongs to one of `D'` -/
  toEmb : α' ↪o α
  range_eq : Set.range toEmb = Set.Icc a b
  rk_eq : ∀ x, D'.rk x + D.rk a = D.rk (toEmb x)
  deg_eq : ∀ x, D'.deg x + D.deg a = D.deg (toEmb x)

/-- An isomorphism of two degree functions. -/
abbrev Iso (D' : Degree α') (D : Degree α) := Emb D' D ⊥ ⊤

instance {D' : Degree α'} {D : Degree α} {a b : α} : CoeFun (Emb D' D a b) fun _ => α' → α := ⟨fun e => e.toEmb⟩

namespace Emb

variable {D} {D' : Degree α'} (e : Emb D' D a b)

theorem left_le (x : α') : a ≤ e x := (e.range_eq.subset ⟨x, rfl⟩).1

theorem le_right (x : α') : e x ≤ b := (e.range_eq.subset ⟨x, rfl⟩).2

theorem exists_eq (h : a ≤ w) (h' : w ≤ b) : ∃ x, e x = w := e.range_eq.superset ⟨h, h'⟩

theorem le_iff_le {x y : α'} : e x ≤ e y ↔ x ≤ y := e.toEmb.le_iff_le

theorem lt_iff_lt {x y : α'} : e x < e y ↔ x < y := e.toEmb.lt_iff_lt

theorem map_bot : e ⊥ = a := by
  obtain ⟨x, hx⟩ := e.exists_eq le_rfl ((e.left_le ⊥).trans (e.le_right ⊥))
  exact le_antisymm ((e.le_iff_le.2 bot_le).trans_eq hx) (e.left_le ⊥)

theorem map_top : e ⊤ = b := by
  obtain ⟨x, hx⟩ := e.exists_eq ((e.left_le ⊥).trans (e.le_right ⊥)) le_rfl
  exact le_antisymm (e.le_right ⊤) (hx.ge.trans (e.le_iff_le.2 le_top))

theorem slope_eq (x y : α') : D'.slope x y = D.slope (e x) (e y) := by
  simp only [slope, ← e.rk_eq, ← e.deg_eq, Nat.cast_add, add_sub_add_right_eq_sub]

theorem muMaxOn_eq (x y : α') : D'.muMaxOn x y = D.muMaxOn (e x) (e y) := by
  refine le_antisymm (iSup₂_le fun z hz => ?_) (iSup₂_le fun z hz => ?_)
  · exact e.slope_eq x z ▸ D.slope_le_muMaxOn (e.lt_iff_lt.2 hz.1) (e.le_iff_le.2 hz.2)
  · obtain ⟨z, rfl⟩ := e.exists_eq ((e.left_le x).trans hz.1.le) (hz.2.trans (e.le_right y))
    exact e.slope_eq x z ▸ D'.slope_le_muMaxOn (e.lt_iff_lt.1 hz.1) (e.le_iff_le.1 hz.2)

theorem muMinOn_eq (x y : α') : D'.muMinOn x y = D.muMinOn (e x) (e y) := by
  refine le_antisymm (le_iInf₂ fun z hz => ?_) (le_iInf₂ fun z hz => ?_)
  · obtain ⟨z, rfl⟩ := e.exists_eq ((e.left_le x).trans hz.1) (hz.2.le.trans (e.le_right y))
    exact e.slope_eq z y ▸ D'.muMinOn_le_slope (e.le_iff_le.1 hz.1) (e.lt_iff_lt.1 hz.2)
  · exact e.slope_eq z y ▸ D.muMinOn_le_slope (e.le_iff_le.2 hz.1) (e.lt_iff_lt.2 hz.2)

theorem semistableOn_iff (x y : α') : D'.SemistableOn x y ↔ D.SemistableOn (e x) (e y) := by
  rw [semistableOn_iff_muMaxOn, semistableOn_iff_muMaxOn, e.muMaxOn_eq, e.slope_eq, e.lt_iff_lt]

include e

theorem mu_eq : D'.mu = D.slope a b := by rw [mu, e.slope_eq, e.map_bot, e.map_top]

theorem muMax_eq : D'.muMax = D.muMaxOn a b := by rw [muMax, e.muMaxOn_eq, e.map_bot, e.map_top]

theorem muMin_eq : D'.muMin = D.muMinOn a b := by rw [muMin, e.muMinOn_eq, e.map_bot, e.map_top]

theorem semistable_iff : D'.Semistable ↔ D.SemistableOn a b := by
  rw [Semistable, e.semistableOn_iff, e.map_bot, e.map_top]

omit e

/-- An isomorphism from a surjective order embedding that keeps rank and degree. -/
@[expose] def ofSurjective (f : α' ↪o α) (onto : Function.Surjective f) (hr : ∀ x, D'.rk x = D.rk (f x))
    (hd : ∀ x, D'.deg x = D.deg (f x)) : Iso D' D where
  toEmb := f
  range_eq := onto.range_eq.trans Set.Icc_bot_top.symm
  rk_eq x := by simp [D.rk_bot, hr]
  deg_eq x := by simp [D.deg_bot, hd]

theorem point_eq (e : Iso D' D) : D'.point = D.point ∘ e.toEmb := by
  ext x
  · simpa [point, D.rk_bot] using e.rk_eq x
  · simpa [point, D.deg_bot] using e.deg_eq x

end Emb

end QL.Degree
