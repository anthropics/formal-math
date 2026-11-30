/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Slope.Transport
import QL.Comb.Sequence

/-! # The slope filtration `M^{≥ t}` (P01 Theorem 10.7, for a `Degree`)

Lemma 10.6 is used for canonical maps between quotients of saturated submodules only (`le_of_slopes`). -/

public section

namespace QL.Degree

variable {α α' : Type} [Lattice α] [BoundedOrder α] [Lattice α'] [BoundedOrder α'] (D : Degree α) {a b w : α} {t : ℝ}

/-- `H(W) = deg W - t rk W` is maximal at `w / a` among the saturated submodules of `b / a`. -/
private def IsMaxH (t : ℝ) (a b w : α) : Prop :=
  (a ≤ w ∧ w ≤ b) ∧ ∀ x, a ≤ x → x ≤ b → D.deg x - t * D.rk x ≤ D.deg w - t * D.rk w

/-- Proof of P01 Theorem 10.7 (a), (b): by (Finiteness) the function `H` attains a maximum. -/
private theorem exists_isMaxH (t : ℝ) (h : a ≤ b) : ∃ w, D.IsMaxH t a b w :=
  (D.exists_max_sub t (S := Set.Icc a b) ⟨a, le_rfl, h⟩).imp fun _ hw => ⟨hw.1, fun x h₁ h₂ => hw.2 x ⟨h₁, h₂⟩⟩

variable {D} in
/-- Proof of P01 Theorem 10.7 (a), (b): if `H` is maximal at `Y`, then `μ_min(Y) ≥ t`; for `W ⊊ Y` the inequality
`H(W) ≤ H(Y)` is `μ(Y / W) ≥ t`. -/
private theorem IsMaxH.le_muMinOn (h : D.IsMaxH t a b w) : (t : EReal) ≤ D.muMinOn a w :=
  D.le_muMinOn_iff.2 fun x h₁ h₂ => (D.le_slope_iff h₂).2 (by linarith [h.2 x h₁ (h₂.le.trans h.1.2)])

/-- Proof of P01 Theorem 10.7 (a), for `b / a`: among the points of maximum of `H`, one of maximal rank has the
properties in (a). -/
private theorem exists_isMaxH_rk (t : ℝ) (h : a ≤ b) :
    ∃ F, D.IsMaxH t a b F ∧ (t : EReal) ≤ D.muMinOn a F ∧ D.muMaxOn F b < t := by
  obtain ⟨w, hw⟩ := D.exists_isMaxH t h
  obtain ⟨_, ⟨F, hF, rfl⟩, hrk⟩ := Set.exists_max_image (D.rk '' {x | D.IsMaxH t a b x}) id
    ((Set.finite_Iic (D.rk ⊤)).subset (by rintro _ ⟨y, -, rfl⟩; exact D.rk_le_top y)) ⟨_, w, hw, rfl⟩
  refine ⟨F, hF, hF.le_muMinOn, D.muMaxOn_lt_iff.2 fun y hy hy' => (D.slope_lt_iff hy).2 ?_⟩
  have smaller : D.deg y - t * D.rk y < D.deg F - t * D.rk F := not_le.1 fun e => (D.rk_strictMono hy).not_ge
    (hrk _ ⟨y, ⟨⟨hF.1.1.trans hy.le, hy'⟩, fun x h₁ h₂ => (hF.2 x h₁ h₂).trans e⟩, rfl⟩)
  linarith

/-- Part (a) of P01 Theorem 10.7 for a `Degree`; the statement for lattices is `HermitianLattice.existsUnique_ge`. -/
theorem existsUnique_ge (t : ℝ) : ∃! F, (t : EReal) ≤ D.muMinOn ⊥ F ∧ D.muMaxOn F ⊤ < t :=
  let ⟨F, _, h⟩ := D.exists_isMaxH_rk t (bot_le : ⊥ ≤ ⊤)
  ⟨F, h, fun _ hG => le_antisymm (D.le_of_slopes bot_le bot_le le_top (h.2.trans_le hG.1))
    (D.le_of_slopes bot_le bot_le le_top (hG.2.trans_le h.1))⟩

/-- `M^{≥ t}` (P01 Theorem 10.7). -/
@[expose] noncomputable def ge (t : ℝ) : α := (D.existsUnique_ge t).choose

theorem le_muMinOn_ge (t : ℝ) : (t : EReal) ≤ D.muMinOn ⊥ (D.ge t) := (D.existsUnique_ge t).choose_spec.1.1

theorem muMaxOn_ge_lt (t : ℝ) : D.muMaxOn (D.ge t) ⊤ < t := (D.existsUnique_ge t).choose_spec.1.2

theorem eq_ge (h : (t : EReal) ≤ D.muMinOn ⊥ w) (h' : D.muMaxOn w ⊤ < t) : w = D.ge t :=
  (D.existsUnique_ge t).choose_spec.2 w ⟨h, h'⟩

theorem ge_eq_iff : D.ge t = w ↔ (t : EReal) ≤ D.muMinOn ⊥ w ∧ D.muMaxOn w ⊤ < t :=
  ⟨fun h => h ▸ ⟨D.le_muMinOn_ge t, D.muMaxOn_ge_lt t⟩, fun h => (D.eq_ge h.1 h.2).symm⟩

/-- P01 Theorem 10.7 (b), first assertion, for saturated submodules. -/
theorem le_ge (h : (t : EReal) ≤ D.muMinOn ⊥ w) : w ≤ D.ge t :=
  D.le_of_slopes bot_le bot_le le_top ((D.muMaxOn_ge_lt t).trans_le h)

/-- P01 Theorem 10.7 (b), second assertion. -/
theorem ge_le (h : D.muMaxOn w ⊤ < t) : D.ge t ≤ w :=
  D.le_of_slopes bot_le bot_le le_top (h.trans_le (D.le_muMinOn_ge t))

/-- P01 Theorem 10.7 (b), third assertion: `deg W - t rk W` is maximal at `M^{≥ t}`. -/
theorem deg_sub_le_ge (t : ℝ) (w : α) : D.deg w - t * D.rk w ≤ D.deg (D.ge t) - t * D.rk (D.ge t) :=
  let ⟨_, hF, h⟩ := D.exists_isMaxH_rk t (bot_le : ⊥ ≤ ⊤)
  D.eq_ge h.1 h.2 ▸ hF.2 w bot_le le_top

/-- P01 Theorem 10.7 (b), third assertion: `M^{≥ t}` is the largest point of maximum. -/
theorem le_ge_of_deg_sub_eq (h : D.deg (D.ge t) - t * D.rk (D.ge t) ≤ D.deg w - t * D.rk w) : w ≤ D.ge t :=
  D.le_ge (IsMaxH.le_muMinOn (b := ⊤) ⟨⟨bot_le, le_top⟩, fun x _ _ => (D.deg_sub_le_ge t x).trans h⟩)

/-- P01 Theorem 10.7 (c): `M^{≥ t} ⊆ M^{≥ t'}` for `t ≥ t'` (Lemma 10.6 with `c = t - t'`). -/
theorem ge_anti : Antitone D.ge := fun _ t h => D.le_ge ((EReal.coe_le_coe_iff.2 h).trans (D.le_muMinOn_ge t))

theorem ge_eq_bot_iff : D.ge t = ⊥ ↔ D.muMax < t := by simp [ge_eq_iff, muMinOn_self, muMax]

theorem ge_eq_top_iff : D.ge t = ⊤ ↔ (t : EReal) ≤ D.muMin := by simp [ge_eq_iff, muMaxOn_self, muMin]

/-- P01 Theorem 10.7 (d) for a chain of two steps `0 ⊆ A ⊆ M`, with `A = b / a` and `M = c / a`. -/
theorem muMaxOn_le_max {c : α} (h : a ≤ b) (h' : b ≤ c) : D.muMaxOn a c ≤ max (D.muMaxOn a b) (D.muMaxOn b c) := by
  refine EReal.le_of_forall_lt_iff_le.1 fun t ht => ?_
  obtain ⟨ha, hb⟩ := max_lt_iff.1 ht
  obtain ⟨F, ⟨hF, -⟩, h₁, h₂⟩ := D.exists_isMaxH_rk t (h.trans h')
  have to_quot_zero : F ≤ b := D.le_of_slopes hF.1 h (sup_le hF.2 h') (hb.trans_le h₁)
  have inclusion_zero : F ≤ a := D.le_of_slopes hF.1 le_rfl (sup_le to_quot_zero h) (ha.trans_le h₁)
  exact (le_antisymm inclusion_zero hF.1 ▸ h₂ :).le

/-- P01 Theorem 10.7 (d) for a chain of two steps `0 ⊆ A ⊆ M`, with `A = b / a` and `M = c / a`. -/
theorem min_le_muMinOn {c : α} (h : a ≤ b) (h' : b ≤ c) : min (D.muMinOn a b) (D.muMinOn b c) ≤ D.muMinOn a c := by
  rcases h.eq_or_lt with rfl | hab
  · exact min_le_right _ _
  rcases h'.eq_or_lt with rfl | hbc
  · exact min_le_left _ _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, min (D.muMinOn a b) (D.muMinOn b c) = t := by
    obtain ⟨_, -, -, e⟩ := D.exists_muMinOn_eq hab
    obtain ⟨_, -, -, e'⟩ := D.exists_muMinOn_eq hbc
    exact ⟨_, by rw [e, e', EReal.coe_strictMono.monotone.map_min]⟩
  obtain ⟨F, ⟨hF, -⟩, h₁, h₂⟩ := D.exists_isMaxH_rk t (h.trans h')
  have from_sub_zero : b ≤ F := D.le_of_slopes h hF.1 (sup_le h' hF.2) (h₂.trans_le (ht ▸ min_le_left _ _))
  have induced_zero : c ≤ F :=
    D.le_of_slopes h' from_sub_zero (sup_le le_rfl hF.2) (h₂.trans_le (ht ▸ min_le_right _ _))
  exact ht ▸ le_antisymm hF.2 induced_zero ▸ h₁

/-- P01 Theorem 10.7 (d), for the part `Y_i ⊆ … ⊆ Y_j` of a chain. -/
theorem muMaxOn_le_iSup {Y : ℕ → α} {i j : ℕ} (hY : ∀ l, i ≤ l → l < j → Y l ≤ Y (l + 1)) (hij : i ≤ j) :
    D.muMaxOn (Y i) (Y j) ≤ ⨆ l ∈ Set.Ico i j, D.muMaxOn (Y l) (Y (l + 1)) := by
  induction j, hij using Nat.le_induction with
  | base => simp [muMaxOn_self]
  | succ j hij ih =>
    have hY' (l : ℕ) (h : i ≤ l) (h' : l < j) := hY l h (by omega)
    refine (D.muMaxOn_le_max (le_of_steps hY' hij) (hY j hij (by omega))).trans (max_le ((ih hY').trans ?_) ?_)
    · exact biSup_mono fun l hl => ⟨hl.1, hl.2.trans (by omega)⟩
    · exact le_biSup (fun l => D.muMaxOn (Y l) (Y (l + 1))) (show j ∈ Set.Ico i (j + 1) from ⟨hij, by omega⟩)

/-- P01 Theorem 10.7 (d), for the part `Y_i ⊆ … ⊆ Y_j` of a chain. -/
theorem iInf_le_muMinOn {Y : ℕ → α} {i j : ℕ} (hY : ∀ l, i ≤ l → l < j → Y l ≤ Y (l + 1)) (hij : i ≤ j) :
    ⨅ l ∈ Set.Ico i j, D.muMinOn (Y l) (Y (l + 1)) ≤ D.muMinOn (Y i) (Y j) := by
  induction j, hij using Nat.le_induction with
  | base => simp [muMinOn_self]
  | succ j hij ih =>
    have hY' (l : ℕ) (h : i ≤ l) (h' : l < j) := hY l h (by omega)
    refine le_trans (le_min (le_trans ?_ (ih hY')) ?_) (D.min_le_muMinOn (le_of_steps hY' hij) (hY j hij (by omega)))
    · exact biInf_mono fun l hl => ⟨hl.1, hl.2.trans (by omega)⟩
    · exact biInf_le (fun l => D.muMinOn (Y l) (Y (l + 1))) (show j ∈ Set.Ico i (j + 1) from ⟨hij, by omega⟩)

theorem Emb.map_ge {D : Degree α} {D' : Degree α'} (e : Iso D' D) (t : ℝ) : e (D'.ge t) = D.ge t := by
  refine D.eq_ge ?_ ?_
  · simpa [e.muMinOn_eq, e.map_bot] using D'.le_muMinOn_ge t
  · simpa [e.muMaxOn_eq, e.map_top] using D'.muMaxOn_ge_lt t

end QL.Degree
