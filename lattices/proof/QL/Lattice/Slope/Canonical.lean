/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Slope.Scale
public import QL.Comb.Flag
import Mathlib.Data.Fintype.Sort
import QL.Comb.Sequence

/-! # The canonical filtration (P01 Corollary 10.8, for a `Degree`) -/

public section

namespace QL.Degree

variable {α α' : Type} [Lattice α] [BoundedOrder α] [Lattice α'] [BoundedOrder α'] (D : Degree α) {a b w : α} {t : ℝ}
  {i : ℕ}

/-- `w` is a term of the canonical filtration (P01 Definition 10.9): one of the `M^{≥ t}`. -/
@[expose] def IsTerm (w : α) : Prop := ∃ t, w = D.ge t

open Classical in
/-- The terms `M_0, M_1, …` of the canonical filtration, from below; `M_i = M` for `i ≥ s`. -/
@[expose] noncomputable def term : ℕ → α
  | 0 => ⊥
  | i + 1 => if term i = ⊤ then ⊤ else D.ge (D.muMaxOn (term i) ⊤).toReal

/-- The length `s` of the canonical filtration. -/
@[expose] noncomputable def len : ℕ := sInf {i | D.term i = ⊤}

/-- `μ_(i) = μ(M_i / M_{i-1})`, for `1 ≤ i ≤ s`. -/
@[expose] noncomputable def muTerm (i : ℕ) : ℝ := D.slope (D.term (i - 1)) (D.term i)

/-- A chain from `0` to `M` with semistable successive quotients of strictly decreasing slopes. -/
structure IsCanonical (Y : ℕ → α) (p : ℕ) : Prop extends IsFlag Y p where
  semistable : ∀ i < p, D.SemistableOn (Y i) (Y (i + 1))
  falls : ∀ i, i + 1 < p → D.slope (Y (i + 1)) (Y (i + 2)) < D.slope (Y i) (Y (i + 1))

@[simp] theorem term_zero : D.term 0 = ⊥ := rfl

/-- `w` is a term if and only if `μ_max(M / w) < μ_min(w)`. -/
theorem isTerm_iff_lt : D.IsTerm w ↔ D.muMaxOn w ⊤ < D.muMinOn ⊥ w := by
  refine ⟨fun ⟨t, h⟩ => h ▸ (D.muMaxOn_ge_lt t).trans_le (D.le_muMinOn_ge t), fun h => ?_⟩
  obtain ⟨t, above, below⟩ := EReal.lt_iff_exists_real_btwn.1 h
  exact ⟨t, D.eq_ge below.le above⟩

/-- The chain `(Y_i)_{i ≤ p}` lists the submodules `M^{≥ t}`. -/
private structure IsList (Y : ℕ → α) (p : ℕ) : Prop extends IsFlag Y p where
  isTerm_iff : ∀ w, D.IsTerm w ↔ ∃ i ≤ p, w = Y i

/-- Proof of P01 Corollary 10.8 (a), (b): the `M^{≥ t}` form a chain by Theorem 10.7 (c), which is finite, as ranks are
integers, and contains `M` and `0`. -/
private theorem exists_isList : ∃ Y p, D.IsList Y p := by
  classical
  have chain : IsChain (· < ·) {w | D.IsTerm w} := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
    exact (le_total t s).imp (fun h' => (D.ge_anti h').lt_of_ne h) fun h' => (D.ge_anti h').lt_of_ne h.symm
  have finite : {w | D.IsTerm w}.Finite := .of_injOn (f := D.rk) (t := Set.Iic (D.rk ⊤))
    (fun w _ => D.rk_le_top w) (fun a ha b hb e => by_contra fun h =>
      (chain ha hb h).elim (fun h => (D.rk_strictMono h).ne e) fun h => (D.rk_strictMono h).ne' e)
    (Set.finite_Iic _)
  have ends : D.IsTerm ⊤ ∧ D.IsTerm ⊥ := by
    rcases (bot_le : (⊥ : α) ≤ ⊤).eq_or_lt with e | e
    · exact ⟨⟨0, (top_le_iff.1 (e.ge.trans bot_le)).symm⟩, ⟨0, (le_bot_iff.1 (le_top.trans e.ge)).symm⟩⟩
    obtain ⟨a, -, -, ha⟩ := D.exists_muMinOn_eq e
    obtain ⟨b, -, -, hb⟩ := D.exists_muMaxOn_eq e
    exact ⟨⟨_, (D.ge_eq_top_iff.2 ha.ge).symm⟩,
      ⟨D.slope ⊥ b + 1, (D.ge_eq_bot_iff.2 (hb.trans_lt (EReal.coe_lt_coe_iff.2 (lt_add_one _)))).symm⟩⟩
  let _ := chain.linearOrder
  let _ := finite.fintype
  obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨(⟨⊤, ends.1⟩ : {w | D.IsTerm w})⟩).ne'
  let e := monoEquivOfFin _ hp
  have mono {i j} (h : i ≤ j) : (e i).1 ≤ (e j).1 := e.monotone h
  refine ⟨fun i => (e ⟨min i p, by omega⟩).1, p, IsFlag.of_lt ?_ ?_ fun i hi => ?_, fun W => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := e.surjective ⟨⊥, ends.2⟩
    exact le_bot_iff.1 ((mono (by simp)).trans_eq (congrArg Subtype.val hj))
  · obtain ⟨j, hj⟩ := e.surjective ⟨⊤, ends.1⟩
    exact top_le_iff.1 ((congrArg Subtype.val hj).ge.trans (mono (by have := j.2; simp [Fin.le_def]; omega)))
  · exact e.strictMono (by simp [Fin.lt_def]; omega)
  · obtain ⟨j, hj⟩ := e.surjective ⟨W, h⟩
    exact ⟨j, Nat.lt_succ_iff.1 j.2, by simp [Nat.lt_succ_iff.1 j.2, hj]⟩
  · rintro ⟨i, -, rfl⟩
    exact (e _).2

section List

variable {D} {Y : ℕ → α} {p : ℕ}

/-- Proof of P01 Corollary 10.8 (a), (b): by Theorem 10.7 (a) the `t` with `M^{≥ t} = M_i` form the interval
`(μ_max(M / M_i), μ_min(M_i)]`, and these intervals form a partition of `ℝ`. -/
private theorem IsList.muMaxOn_eq (h : D.IsList Y p) (hi : i < p) :
    D.muMaxOn (Y i) ⊤ = D.muMinOn ⊥ (Y (i + 1)) := by
  obtain ⟨a, ha⟩ := (h.isTerm_iff _).2 ⟨i, hi.le, rfl⟩
  obtain ⟨b, hb⟩ := (h.isTerm_iff _).2 ⟨i + 1, hi, rfl⟩
  obtain ⟨a₂, a₁⟩ := D.ge_eq_iff.1 ha.symm
  obtain ⟨b₂, b₁⟩ := D.ge_eq_iff.1 hb.symm
  have hab : b ≤ a := le_of_not_ge fun e => (h.lt i hi).not_ge (ha ▸ hb ▸ D.ge_anti e)
  refine le_antisymm (not_lt.1 fun gap => ?_) (not_lt.1 fun overlap => ?_)
  · obtain ⟨t, t₁, t₂⟩ := EReal.lt_iff_exists_real_btwn.1 gap
    have ta : t ≤ a := (EReal.coe_lt_coe_iff.1 (t₂.trans a₁)).le
    have tb : b ≤ t := (EReal.coe_lt_coe_iff.1 (b₂.trans_lt t₁)).le
    obtain ⟨j, hj, e'⟩ := (h.isTerm_iff _).1 ⟨t, rfl⟩
    rcases le_or_gt j i with hji | hji
    · exact (D.ge_eq_iff.1 (le_antisymm (e'.le.trans (h.toIsWeakFlag.mono hji hi.le)) (ha ▸ D.ge_anti ta))).2.not_gt t₂
    · exact (D.ge_eq_iff.1 (le_antisymm (hb ▸ D.ge_anti tb) ((h.toIsWeakFlag.mono hji hj).trans e'.ge))).1.not_gt t₁
  · obtain ⟨t, t₁, t₂⟩ := EReal.lt_iff_exists_real_btwn.1 overlap
    have coe_eq : ((max b (min t a) : ℝ) : EReal) = max (b : EReal) (min (t : EReal) a) := by
      rw [EReal.coe_strictMono.monotone.map_max, EReal.coe_strictMono.monotone.map_min]
    have in_first : D.ge (max b (min t a)) = Y i := D.ge_eq_iff.2 (coe_eq ▸
      ⟨max_le ((EReal.coe_le_coe_iff.2 hab).trans a₂) ((min_le_right _ _).trans a₂), lt_max_of_lt_right (lt_min t₁ a₁)⟩)
    have in_second : D.ge (max b (min t a)) = Y (i + 1) :=
      D.ge_eq_iff.2 (coe_eq ▸ ⟨max_le b₂ ((min_le_left _ _).trans t₂.le), lt_max_of_lt_left b₁⟩)
    exact (h.lt i hi).ne (in_first.symm.trans in_second)

/-- Proof of P01 Corollary 10.8 (a), (b): the numbers `μ'_i` decrease strictly. -/
private theorem IsList.muMinOn_lt (h : D.IsList Y p) (hi : i < p) :
    D.muMinOn ⊥ (Y (i + 1)) < D.muMinOn ⊥ (Y i) :=
  h.muMaxOn_eq hi ▸ D.isTerm_iff_lt.1 ((h.isTerm_iff _).2 ⟨i, hi.le, rfl⟩)

/-- Proof of P01 Corollary 10.8 (a): `μ'_i ≥ μ_max(Q_i) ≥ μ(Q_i) ≥ μ_min(Q_i) ≥ μ'_i`; so `Q_i` is semistable and
`μ_(i) = μ'_i`. -/
private theorem IsList.semistableOn (h : D.IsList Y p) (hi : i < p) :
    D.SemistableOn (Y i) (Y (i + 1)) ∧ D.muMinOn ⊥ (Y (i + 1)) = D.slope (Y i) (Y (i + 1)) := by
  have as_submodule : D.muMaxOn (Y i) (Y (i + 1)) ≤ D.muMinOn ⊥ (Y (i + 1)) :=
    h.muMaxOn_eq hi ▸ iSup₂_le fun _ hx => D.slope_le_muMaxOn hx.1 le_top
  have le_max := D.slope_le_muMaxOn (h.lt i hi) le_rfl
  have min_le := D.muMinOn_le_slope le_rfl (h.lt i hi)
  have as_quotient : D.muMinOn ⊥ (Y (i + 1)) ≤ D.muMinOn (Y i) (Y (i + 1)) :=
    le_iInf₂ fun _ hx => D.muMinOn_le_slope bot_le hx.2
  exact ⟨D.semistableOn_iff_muMaxOn.2 ⟨h.lt i hi, le_antisymm (as_submodule.trans (as_quotient.trans min_le)) le_max⟩,
    le_antisymm (as_quotient.trans min_le) (le_max.trans as_submodule)⟩

/-- The list of the `M^{≥ t}` is `term`, which is defined by `M_{i+1} = M^{≥ μ_max(M / M_i)}`. -/
private theorem IsList.eq_term (h : D.IsList Y p) : p = D.len ∧ ∀ i ≤ p, Y i = D.term i := by
  have same (i : ℕ) (hi : i ≤ p) : Y i = D.term i := by
    induction i with
    | zero => exact h.zero
    | succ i ih =>
      have e := (h.semistableOn hi).2
      rw [term, ← ih (by omega), ite_eq_right (h.lt i hi).ne_top, h.muMaxOn_eq hi, e, EReal.toReal_coe]
      refine D.eq_ge e.ge ?_
      rcases hi.eq_or_lt with e' | e'
      · simp [e', h.last, muMaxOn_self]
      · exact (h.muMaxOn_eq e').trans_lt (e ▸ h.muMinOn_lt e')
  have hp : D.term p = ⊤ := same p le_rfl ▸ h.last
  refine ⟨le_antisymm (not_lt.1 fun e => (h.lt _ e).ne_top ?_) (Nat.sInf_le hp), same⟩
  exact (same _ e.le).trans (Nat.sInf_mem (s := {i | D.term i = ⊤}) ⟨p, hp⟩)

end List

private theorem isList_term : D.IsList D.term D.len := by
  obtain ⟨Y, p, h⟩ := D.exists_isList
  obtain ⟨rfl, e⟩ := h.eq_term
  exact ⟨.of_lt rfl (e _ le_rfl ▸ h.last) fun i hi => e i hi.le ▸ e _ hi ▸ h.lt i hi,
    fun W => (h.isTerm_iff W).trans (exists_congr fun i => and_congr_right fun hi => by rw [e i hi])⟩

private theorem term_of_le (h : D.len ≤ i) : D.term i = ⊤ := by
  induction i, h using Nat.le_induction with
  | base => exact D.isList_term.last
  | succ i _ ih => rw [term, ite_eq_left ih]

theorem isTerm_term (i : ℕ) : D.IsTerm (D.term i) :=
  (D.isList_term.isTerm_iff _).2 ((le_total i D.len).elim (⟨i, ·, rfl⟩) fun h =>
    ⟨_, le_rfl, (D.term_of_le h).trans D.isList_term.last.symm⟩)

theorem term_mono : Monotone D.term := monotone_nat_of_le_succ fun i =>
  (lt_or_ge i D.len).elim (fun h => (D.isList_term.lt i h).le) fun h => le_top.trans (D.term_of_le (by omega)).ge

theorem term_eq_top_iff : D.term i = ⊤ ↔ D.len ≤ i := ⟨fun h => Nat.sInf_le h, D.term_of_le⟩

@[simp] theorem term_len : D.term D.len = ⊤ := D.term_eq_top_iff.2 le_rfl

theorem term_lt_term {j : ℕ} (h : i < j) (hj : j ≤ D.len) : D.term i < D.term j :=
  (D.isList_term.lt i (h.trans_le hj)).trans_le (D.term_mono h)

theorem le_of_term_le {j : ℕ} (hi : i ≤ D.len) (h : D.term i ≤ D.term j) : i ≤ j :=
  not_lt.1 fun h' => (D.term_lt_term h' hi).not_ge h

theorem len_le_rk : D.len ≤ D.rk ⊤ := by
  have le_rk (i : ℕ) (hi : i ≤ D.len) : i ≤ D.rk (D.term i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact (ih (by omega)).trans_lt (D.rk_strictMono (D.isList_term.lt i hi))
  exact (le_rk _ le_rfl).trans (D.rk_le_top _)

theorem len_eq_zero_iff : D.len = 0 ↔ (⊥ : α) = ⊤ := Nat.le_zero.symm.trans D.term_eq_top_iff.symm

/-- P01 (10.3), second equation. -/
theorem muMinOn_term (h : i < D.len) : D.muMinOn ⊥ (D.term (i + 1)) = D.muTerm (i + 1) :=
  (D.isList_term.semistableOn h).2

/-- P01 (10.3), first equation. -/
theorem muMaxOn_term (h : i < D.len) : D.muMaxOn (D.term i) ⊤ = D.muTerm (i + 1) :=
  (D.isList_term.muMaxOn_eq h).trans (D.muMinOn_term h)

/-- P01 Corollary 10.8 (a): `μ_(1) > … > μ_(s)`. -/
theorem muTerm_lt {j : ℕ} (hi : 1 ≤ i) (h : i < j) (hj : j ≤ D.len) : D.muTerm j < D.muTerm i := by
  have step (l : ℕ) (h₁ : 1 ≤ l) (hl : l < D.len) : D.muTerm (l + 1) < D.muTerm l := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' h₁
    have falls := D.isList_term.muMinOn_lt hl
    rwa [D.muMinOn_term hl, D.muMinOn_term hl.le, EReal.coe_lt_coe_iff] at falls
  induction j, h using Nat.le_induction with
  | base => exact step i hi hj
  | succ j h ih => exact (step j (by omega) hj).trans (ih (by omega))

/-- P01 Corollary 10.8 (b). -/
theorem ge_eq_term_iff (h : i ≤ D.len) :
    D.ge t = D.term i ↔ (i = 0 ∨ t ≤ D.muTerm i) ∧ (i = D.len ∨ D.muTerm (i + 1) < t) := by
  refine D.ge_eq_iff.trans (and_congr ?_ ?_)
  · rcases i with _ | i
    · simp [muMinOn_self]
    · simp [D.muMinOn_term h]
  · rcases h.eq_or_lt with rfl | h
    · simp [muMaxOn_self]
    · simp [D.muMaxOn_term h, h.ne]

theorem ge_muTerm (hi : 1 ≤ i) (h : i ≤ D.len) : D.ge (D.muTerm i) = D.term i :=
  (D.ge_eq_term_iff h).2 ⟨.inr le_rfl, h.eq_or_lt.imp id fun h => D.muTerm_lt hi i.lt_succ_self h⟩

/-- P01 Corollary 10.8, for a `Degree`: the `M^{≥ t}` form the chain `M_0 ⊊ … ⊊ M_s`. -/
theorem isTerm_iff : D.IsTerm w ↔ ∃ i ≤ D.len, w = D.term i := D.isList_term.isTerm_iff w

theorem isTerm_bot : D.IsTerm ⊥ := D.isTerm_term 0

theorem isTerm_top : D.IsTerm ⊤ := D.term_len ▸ D.isTerm_term D.len

/-- P01 Corollary 10.8 (a), first two assertions. -/
theorem isCanonical_term : D.IsCanonical D.term D.len where
  __ := D.isList_term.toIsFlag
  semistable _ h := (D.isList_term.semistableOn h).1
  falls i h := D.muTerm_lt (i := i + 1) (j := i + 2) (by omega) (by omega) h

variable {D}

theorem IsTerm.le_total (ha : D.IsTerm a) (hb : D.IsTerm b) : a ≤ b ∨ b ≤ a := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  exact (_root_.le_total t s).imp (D.ge_anti ·) (D.ge_anti ·)

theorem IsTerm.eq_of_rk_eq (ha : D.IsTerm a) (hb : D.IsTerm b) (h : D.rk a = D.rk b) : a = b :=
  (ha.le_total hb).elim (D.eq_of_le_of_rk_eq · h) fun h' => (D.eq_of_le_of_rk_eq h' h.symm).symm

/-- Proof of (Characterization), uniqueness: by P01 Theorem 10.7 (d), `μ_min(Y_i) ≥ c_i` and `μ_max(M / Y_i) ≤ c_{i+1}`
for `c_i = μ(Y_i / Y_{i-1})`; hence `Y_i = M^{≥ t}` for `c_i ≥ t > c_{i+1}`, by Theorem 10.7 (a). -/
private theorem IsCanonical.ge_eq {Y : ℕ → α} {p : ℕ} (h : D.IsCanonical Y p) (hi : i ≤ p)
    (h₁ : ∀ j, i = j + 1 → t ≤ D.slope (Y j) (Y (j + 1))) (h₂ : i < p → D.slope (Y i) (Y (i + 1)) < t) :
    D.ge t = Y i := by
  have anti {i l : ℕ} (hil : i ≤ l) (hl : l < p) : D.slope (Y l) (Y (l + 1)) ≤ D.slope (Y i) (Y (i + 1)) :=
    le_of_steps (α := ℝᵒᵈ) (Y := fun l => D.slope (Y l) (Y (l + 1))) (fun m _ hm => (h.falls m (by omega)).le) hil
  refine D.ge_eq_iff.2 ⟨?_, ?_⟩
  · rcases i with _ | i
    · simp [h.zero, muMinOn_self]
    refine (EReal.coe_le_coe_iff.2 (h₁ i rfl)).trans ?_
    refine h.zero ▸ le_trans (le_iInf₂ fun l hl => ?_)
      (D.iInf_le_muMinOn (fun l _ hl => (h.lt l (hl.trans_le hi)).le) (Nat.zero_le _))
    rw [(D.semistableOn_iff_muMinOn.1 (h.semistable l (hl.2.trans_le hi))).2]
    exact EReal.coe_le_coe_iff.2 (anti (Nat.lt_succ_iff.1 hl.2) hi)
  · rcases hi.eq_or_lt with rfl | hi
    · simp [h.last, muMaxOn_self]
    refine lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.2 (h₂ hi))
    refine h.last ▸ (D.muMaxOn_le_iSup (fun l _ hl => (h.lt l hl).le) hi.le).trans (iSup₂_le fun l hl => ?_)
    rw [(D.semistableOn_iff_muMaxOn.1 (h.semistable l hl.2)).2]
    exact EReal.coe_le_coe_iff.2 (anti hl.1 hl.2)

/-- (Characterization) of P01 Corollary 10.8, first assertion; every `t` satisfies the inequalities of
`IsCanonical.ge_eq` for some `i`. -/
theorem IsCanonical.eq_term {Y : ℕ → α} {p : ℕ} (h : D.IsCanonical Y p) : p = D.len ∧ ∀ i ≤ p, Y i = D.term i := by
  refine IsList.eq_term ⟨h.toIsFlag, fun W => ⟨?_, ?_⟩⟩
  · rintro ⟨t, rfl⟩
    have hP : ∃ i, i < p → D.slope (Y i) (Y (i + 1)) < t := ⟨p, fun h => absurd h (lt_irrefl p)⟩
    refine ⟨_, Nat.find_min' hP fun h => absurd h (lt_irrefl p), h.ge_eq
      (Nat.find_min' hP fun h => absurd h (lt_irrefl p)) (fun j e => ?_) (Nat.find_spec hP)⟩
    exact not_lt.1 fun h' => Nat.find_min hP (m := j) (by omega) fun _ => h'
  · rintro ⟨_ | i, hi, rfl⟩
    · exact ⟨_, (h.ge_eq hi (by omega) fun _ => lt_add_one _).symm⟩
    · exact ⟨_, (h.ge_eq hi (fun j e => by rw [Nat.succ_injective e]) (h.falls i)).symm⟩

theorem isCanonical_iff_eq_term {Y : ℕ → α} {p : ℕ} : D.IsCanonical Y p ↔ p = D.len ∧ ∀ i ≤ p, Y i = D.term i := by
  refine ⟨IsCanonical.eq_term, fun ⟨hp, hY⟩ => ?_⟩
  have terms := hp ▸ D.isCanonical_term
  exact ⟨.of_lt ((hY 0 p.zero_le).trans terms.zero) ((hY p le_rfl).trans terms.last) fun i hi => by
      rw [hY i hi.le, hY _ hi]; exact terms.lt i hi,
    fun i hi => by rw [hY i hi.le, hY _ hi]; exact terms.semistable i hi,
    fun i hi => by rw [hY i (by omega), hY _ hi.le, hY (i + 2) hi]; exact terms.falls i hi⟩

variable (D)

theorem len_eq_one_iff : D.len = 1 ↔ D.Semistable := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [← h, Semistable] using D.isCanonical_term.semistable 0 (by omega)
  · refine (IsCanonical.eq_term (Y := fun i => if i = 0 then ⊥ else ⊤) ⟨.of_lt rfl rfl ?_, ?_, by omega⟩).1.symm
    · simpa using h.1
    · simpa [Semistable] using h

private theorem isCanonical_dual : D.dual.IsCanonical (fun i => OrderDual.toDual (D.term (D.len - i))) D.len where
  toIsFlag := .of_lt (congrArg _ D.term_len) (by simp) fun i h => D.term_lt_term (by omega) (by omega)
  semistable i h := by
    rw [semistableOn_dual, show D.len - i = D.len - (i + 1) + 1 by omega]
    exact D.isCanonical_term.semistable _ (by omega)
  falls i h := by
    rw [slope_dual, slope_dual, neg_lt_neg_iff, show D.len - i = D.len - (i + 2) + 2 by omega,
      show D.len - (i + 1) = D.len - (i + 2) + 1 by omega]
    exact D.isCanonical_term.falls _ (by omega)

/-- P01 Corollary 10.8 (c), first assertion: the length. -/
theorem len_dual : D.dual.len = D.len := D.isCanonical_dual.eq_term.1.symm

/-- P01 Corollary 10.8 (c), first assertion: the terms. -/
theorem term_dual (h : i ≤ D.len) : D.dual.term i = OrderDual.toDual (D.term (D.len - i)) :=
  (D.isCanonical_dual.eq_term.2 i h).symm

namespace Emb

variable {D} {D' : Degree α'}

private theorem exists_isCanonical {i j : ℕ} (e : Emb D' D (D.term i) (D.term j)) (hj : j ≤ D.len) :
    ∃ Y, D'.IsCanonical Y (j - i) ∧ ∀ l, e (Y l) = D.term (min (i + l) j) := by
  have hij := (e.left_le ⊥).trans (e.le_right ⊥)
  choose Y hY using fun l : ℕ => e.exists_eq (w := D.term (min (i + l) j))
    (by rcases le_total (i + l) j with h | h <;> simp [h, hij, D.term_mono (Nat.le_add_right i l)])
      (D.term_mono (by omega))
  have hY' (l : ℕ) (hl : l ≤ j - i) (h : 0 < j - i) : e (Y l) = D.term (i + l) := by rw [hY, min_eq_left (by omega)]
  refine ⟨Y, ⟨.of_lt (le_bot_iff.1 (e.le_iff_le.1 ?_)) (top_le_iff.1 (e.le_iff_le.1 ?_)) fun l hl => e.lt_iff_lt.1 ?_,
    fun l hl => ?_, fun l hl => ?_⟩, hY⟩
  · exact hY 0 ▸ (D.term_mono (by omega)).trans (e.left_le ⊥)
  · exact hY _ ▸ (e.le_right ⊤).trans (D.term_mono (by omega))
  · rw [hY' _ hl.le (by omega), hY' _ hl (by omega)]
    exact D.term_lt_term (by omega) (by omega)
  · rw [e.semistableOn_iff, hY' _ hl.le (by omega), hY' _ hl (by omega)]
    exact D.isCanonical_term.semistable _ (by omega)
  · rw [e.slope_eq, e.slope_eq, hY' l (by omega) (by omega), hY' _ hl.le (by omega), hY' _ hl (by omega)]
    exact D.isCanonical_term.falls (i + l) (by omega)

/-- P01 Corollary 10.8 (c), second assertion: the length. -/
theorem len_of_term {i j : ℕ} (e : Emb D' D (D.term i) (D.term j)) (hj : j ≤ D.len) : D'.len = j - i :=
  let ⟨_, h, _⟩ := e.exists_isCanonical hj
  h.eq_term.1.symm

/-- P01 Corollary 10.8 (c), second assertion: the terms. -/
theorem term_of_term {i j : ℕ} (e : Emb D' D (D.term i) (D.term j)) (hj : j ≤ D.len) {l : ℕ}
    (hl : i + l ≤ j) : e (D'.term l) = D.term (i + l) := by
  obtain ⟨Y, h, hY⟩ := e.exists_isCanonical hj
  rw [← h.eq_term.2 l (by omega), hY, min_eq_left hl]

variable (e : Iso D' D)

private theorem eq_top_iff {x : α'} : e x = ⊤ ↔ x = ⊤ :=
  e.toEmb.injective.eq_iff' e.map_top

theorem map_term (i : ℕ) : e (D'.term i) = D.term i := by
  induction i with
  | zero => exact e.map_bot
  | succ i ih =>
    rw [term, term, ← ih, e.muMaxOn_eq, e.map_top, e.eq_top_iff]
    split_ifs
    exacts [e.map_top, e.map_ge _]

include e

theorem len_eq : D'.len = D.len := by simp only [len, ← e.map_term, e.eq_top_iff]

end Emb

end QL.Degree
