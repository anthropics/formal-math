/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Short.Distance
public import QL.Lattice.Euclid.Image
import QL.LinAlg.Euclid.Norm

/-! # Successive minima, in any norm -/

public section

namespace QL.Euclid

open Module Submodule Set
open scoped Pointwise

variable {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedSpace ℝ E] [NormedSpace ℝ E']
  {L L' : Submodule ℤ E} {i j n : ℕ} {l r c : ℝ} {t u x y : E} {ι : Type}

/-! ## Without discreteness -/

private theorem nonneg_of_le_finrank (h1 : 1 ≤ j) (h : j ≤ finrank ℝ (span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l})) : 0 ≤ l := by
  by_contra hl
  rw [show {x | x ∈ L ∧ ‖x‖ ≤ l} = ∅ from eq_empty_of_forall_notMem fun x hx => hl ((norm_nonneg x).trans hx.2),
    span_empty, finrank_bot] at h
  omega

@[simp] theorem lam_zero (L : Submodule ℤ E) : successiveMinimum L 0 = 0 := by
  simp [successiveMinimum]

@[sign] theorem lam_nonneg (L : Submodule ℤ E) (j : ℕ) : 0 ≤ successiveMinimum L j := by
  rcases j.eq_zero_or_pos with rfl | h
  exacts [(lam_zero L).ge, Real.sInf_nonneg fun _ => nonneg_of_le_finrank h]

theorem lam_le_of_le_finrank (h1 : 1 ≤ j) (h : j ≤ finrank ℝ (span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l})) :
    successiveMinimum L j ≤ l :=
  csInf_le ⟨0, fun _ => nonneg_of_le_finrank h1⟩ h

theorem exists_zsmul_of_norm_le (hu : u ∈ L) (h0 : u ≠ 0) (least : ∀ y ∈ L, y ≠ 0 → ‖u‖ ≤ ‖y‖) (hx : x ∈ L)
    (hx' : x ∈ span ℝ {u}) : ∃ k : ℤ, x = k • u := by
  obtain ⟨a, rfl⟩ := mem_span_singleton.1 hx'
  have e : a • u - ⌊a⌋ • u = Int.fract a • u := by rw [← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, Int.self_sub_floor]
  refine ⟨⌊a⌋, sub_eq_zero.1 (by_contra fun ne => (least _ (sub_mem hx (L.smul_mem _ hu)) ne).not_gt ?_)⟩
  rw [e, norm_smul, Real.norm_of_nonneg (Int.fract_nonneg a)]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 h0) (Int.fract_lt_one a)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- At least `j` independent vectors of norm at most `l` give `λ_j ≤ l`. -/
theorem lam_le_of_linearIndependent [Fintype ι] {v : ι → E} (h1 : 1 ≤ j) (hj : j ≤ Fintype.card ι) (mem : ∀ i, v i ∈ L)
    (hv : LinearIndependent ℝ v) (le : ∀ i, ‖v i‖ ≤ l) : successiveMinimum L j ≤ l :=
  lam_le_of_le_finrank h1 <| hj.trans <| (finrank_span_eq_card hv).ge.trans <| Submodule.finrank_mono <| span_mono <|
    range_subset_iff.2 fun i => ⟨mem i, le i⟩

theorem lam_succ_le {v : Fin j → E} (mem : ∀ i, v i ∈ L) (hv : LinearIndependent ℝ v) (le : ∀ i, ‖v i‖ ≤ l) (hx : x ∈ L)
    (hx' : x ∉ span ℝ (range v)) (lx : ‖x‖ ≤ l) : successiveMinimum L (j + 1) ≤ l :=
  lam_le_of_linearIndependent (v := Fin.cons x v) j.succ_pos (Fintype.card_fin _).ge (Fin.cases hx mem)
    (hv.finCons hx') (Fin.cases lx le)

/-- If `v₁, …, v_j` attain `λ₁, …, λ_j`, then the vectors outside their span have norm at least `λ_(j+1)`. -/
theorem lam_succ_le_of_le {v : Fin j → E} (mem : ∀ i, v i ∈ L) (hv : LinearIndependent ℝ v)
    (le : ∀ i, ‖v i‖ ≤ successiveMinimum L (i + 1)) (hx : x ∈ L) (hx' : x ∉ span ℝ (range v)) (lx : ‖x‖ ≤ l) :
    successiveMinimum L (j + 1) ≤ l := by
  suffices ∀ k ≤ j, successiveMinimum L (k + 1) ≤ l from this j le_rfl
  intro k hk
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  exact lam_succ_le (v := v ∘ Fin.castLE hk) (fun _ => mem _) (hv.comp _ (Fin.castLE_injective _))
    (fun i => (le _).trans (ih i i.2 (i.2.le.trans hk))) hx (fun e => hx' (span_mono (range_comp_subset_range ..) e)) lx

theorem lam_one_le (hx : x ∈ L) (h0 : x ≠ 0) : successiveMinimum L 1 ≤ ‖x‖ :=
  lam_le_of_linearIndependent (v := fun _ : Unit => x) le_rfl le_rfl (fun _ => hx) (.of_subsingleton () h0)
    fun _ => le_rfl

theorem eq_zero_of_norm_lt_lam (hx : x ∈ L) (lt : ‖x‖ < successiveMinimum L 1) : x = 0 :=
  by_contra fun h0 => lt.not_ge (lam_one_le hx h0)

/-- Two lattice points near `t` are equal. -/
theorem eq_of_norm_sub_add_lt (hx : x ∈ L) (hy : y ∈ L) (lt : ‖x - t‖ + ‖y - t‖ < successiveMinimum L 1) : x = y :=
  sub_eq_zero.1
    (eq_zero_of_norm_lt_lam (sub_mem hx hy) (lt_of_le_of_lt (by simpa using norm_sub_le (x - t) (y - t)) lt))

/-- Below `λ₁/2` the closest vector is unique. -/
theorem closest_unique (hx : x ∈ L) (hy : y ∈ L) (lt : ‖x - t‖ < successiveMinimum L 1 / 2)
    (le : ‖y - t‖ ≤ Metric.infDist t L) : y = x :=
  eq_of_norm_sub_add_lt (t := t) hy hx (by linarith [distanceTo_le hx t])

/-! ## Lattices -/

/-- `λ_j` is attained. -/
theorem isLeast_lam (h : IsDiscreteLattice L) (h1 : 1 ≤ j) (hj : j ≤ latticeRank L) :
    IsLeast {l | j ≤ finrank ℝ (span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l})} (successiveMinimum L j) := by
  set S := {l | j ≤ finrank ℝ (span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l})}
  have key {l} (hl : l ∈ S) : ∃ x ∈ L, ‖x‖ ≤ l ∧ ‖x‖ ∈ S := by
    obtain ⟨x, hx, hm⟩ := exists_max_image _ norm (h.finite_norm_le l)
      ⟨0, L.zero_mem, norm_zero.trans_le (nonneg_of_le_finrank h1 hl)⟩
    exact ⟨x, hx.1, hx.2, hl.trans (Submodule.finrank_mono (span_mono fun z hz => And.intro hz.1 (hm z hz)))⟩
  obtain ⟨b, hb⟩ := exists_isBasis h
  have hR : ∑ i, ‖b i‖ ∈ S := by
    refine hj.trans ((Fintype.card_fin _).ge.trans ((finrank_span_eq_card hb.indep).ge.trans
      (Submodule.finrank_mono (span_mono (range_subset_iff.2 fun i => ⟨hb.mem i, ?_⟩)))))
    exact Finset.single_le_sum (f := fun i => ‖b i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨y, hy, -, hyS⟩ := key hR
  obtain ⟨x, hx, least⟩ := h.exists_nearest (s := {x ∈ L | ‖x‖ ∈ S}) (fun _ => And.left) ⟨y, hy, hyS⟩ 0
  have : IsLeast S ‖x‖ := ⟨hx.2, fun l hl =>
    have ⟨z, hz, hz', hzS⟩ := key hl
    le_trans (by simpa using least z ⟨hz, hzS⟩) hz'⟩
  rwa [successiveMinimum, this.csInf_eq]

theorem lam_le_iff (h : IsDiscreteLattice L) (h1 : 1 ≤ j) (hj : j ≤ latticeRank L) :
    successiveMinimum L j ≤ l ↔ j ≤ finrank ℝ (span ℝ {x | x ∈ L ∧ ‖x‖ ≤ l}) :=
  ⟨fun le => (isLeast_lam h h1 hj).1.trans (Submodule.finrank_mono (span_mono fun _ hx => ⟨hx.1, hx.2.trans le⟩)),
    lam_le_of_le_finrank h1⟩

theorem lam_le_iff_exists (h : IsDiscreteLattice L) (h1 : 1 ≤ j) (hj : j ≤ latticeRank L) :
    successiveMinimum L j ≤ l ↔ ∃ v : Fin j → E, LinearIndependent ℝ v ∧ ∀ i, v i ∈ L ∧ ‖v i‖ ≤ l := by
  refine ⟨fun le => ?_, fun ⟨v, hv, short⟩ =>
    lam_le_of_linearIndependent h1 (Fintype.card_fin j).ge (fun i => (short i).1) hv fun i => (short i).2⟩
  obtain ⟨v, mem, -, hv⟩ := exists_fun_fin_finrank_span_eq ℝ {x | x ∈ L ∧ ‖x‖ ≤ l}
  have := (lam_le_iff h h1 hj).1 le
  exact ⟨v ∘ Fin.castLE this, hv.comp _ (Fin.castLE_injective _), fun i => mem _⟩

theorem lam_of_rk_lt (h : IsDiscreteLattice L) (hj : latticeRank L < j) : successiveMinimum L j = 0 := by
  rw [successiveMinimum, eq_empty_of_forall_notMem (s := {l | j ≤ _}), Real.sInf_empty]
  exact fun l hl => hj.not_ge
    (hl.trans ((Submodule.finrank_mono (span_mono fun _ hx => hx.1)).trans_eq h.rk_eq_finrank_linearSpan.symm))

theorem lam_mono (h : IsDiscreteLattice L) (le : i ≤ j) (hj : j ≤ latticeRank L) :
    successiveMinimum L i ≤ successiveMinimum L j := by
  rcases i.eq_zero_or_pos with rfl | hi
  exacts [(lam_zero L).trans_le (lam_nonneg L j),
    lam_le_of_le_finrank hi (le.trans (isLeast_lam h (hi.trans_le le) hj).1)]

/-- Independent vectors with `‖v_i‖ ≤ λ_i` have `‖v_i‖ = λ_i`. -/
theorem _root_.QL.IsFull.norm_eq_lam {k : ℕ} {v : Fin k → E} (full : IsFull L v)
    (le : ∀ i, ‖v i‖ ≤ successiveMinimum L (i + 1))
    (i : Fin k) : ‖v i‖ = successiveMinimum L (i + 1) := by
  refine (le i).antisymm (not_lt.1 fun lt => ?_)
  have found : ∃ j, successiveMinimum L (i + 1) ≤ successiveMinimum L (j + 1) := ⟨i, le_rfl⟩
  have first : Nat.find found ≤ i := Nat.find_min' found le_rfl
  let e (l : Fin (Nat.find found + 1)) : Fin k := if hl : l.1 < Nat.find found then ⟨l, by omega⟩ else i
  have injective : e.Injective := fun a b => by grind
  obtain ⟨l, longest⟩ := Finite.exists_max fun l => ‖v (e l)‖
  have short : ‖v (e l)‖ < successiveMinimum L (i + 1) := by
    unfold e
    split_ifs with hl
    exacts [(le _).trans_lt (not_le.1 (Nat.find_min found hl)), lt]
  exact (((Nat.find_spec found).trans (lam_le_of_linearIndependent (Nat.succ_pos _) (Fintype.card_fin _).ge
    (fun _ => full.mem _) (full.indep.comp _ injective) longest)).trans_lt short).false

/-- A subspace of dimension below `j` misses a vector of norm at most `λ_j`. -/
theorem exists_notMem_norm_le_lam (h : IsDiscreteLattice L) (hj : j ≤ latticeRank L) {W : Submodule ℝ E}
    (hW : finrank ℝ W < j) :
    ∃ x ∈ L, x ∉ W ∧ ‖x‖ ≤ successiveMinimum L j := by
  by_contra! H
  refine hW.not_ge
    ((isLeast_lam h (Nat.one_le_of_lt hW) hj).1.trans (Submodule.finrank_mono (span_le.2 fun x hx => ?_)))
  exact by_contra fun hx' => (H x hx.1 hx').not_ge hx.2

theorem lam_pos (h : IsDiscreteLattice L) (h1 : 1 ≤ j) (hj : j ≤ latticeRank L) : 0 < successiveMinimum L j := by
  obtain ⟨x, hx, h0, le⟩ := exists_notMem_norm_le_lam h hj (W := ⊥) (by simpa)
  exact (norm_pos_iff.2 h0).trans_le le

/-- If `v₁, …, v_j` attain `λ₁, …, λ_j`, then `λ_(j+1)` is the least norm outside their span. -/
theorem isLeast_lam_succ (h : IsDiscreteLattice L) (hj : j < latticeRank L) {v : Fin j → E} (mem : ∀ i, v i ∈ L)
    (hv : LinearIndependent ℝ v) (le : ∀ i, ‖v i‖ ≤ successiveMinimum L (i + 1)) :
    IsLeast (norm '' {x | x ∈ L ∧ x ∉ span ℝ (range v)}) (successiveMinimum L (j + 1)) := by
  constructor
  · obtain ⟨x, hx, hx', lx⟩ := exists_notMem_norm_le_lam h hj (W := span ℝ (range v))
      (by rw [finrank_span_eq_card hv, Fintype.card_fin]; exact j.lt_succ_self)
    exact ⟨x, ⟨hx, hx'⟩, lx.antisymm (lam_succ_le_of_le mem hv le hx hx' le_rfl)⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact lam_succ_le_of_le mem hv le hx.1 hx.2 le_rfl

/-- The successive minima are attained by independent vectors. -/
theorem exists_minima (h : IsDiscreteLattice L) (hn : n ≤ latticeRank L) :
    ∃ v : Fin n → E, (∀ i, v i ∈ L) ∧ LinearIndependent ℝ v ∧ ∀ i, ‖v i‖ = successiveMinimum L (i + 1) := by
  induction n with
  | zero => exact ⟨Fin.elim0, nofun, linearIndependent_empty_type, nofun⟩
  | succ n ih =>
    obtain ⟨v, mem, hv, e⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨x, hx, e'⟩ := (isLeast_lam_succ h hn mem hv fun i => (e i).le).1
    exact ⟨Fin.snoc v x, Fin.lastCases (by simpa using hx.1) (by simpa using mem), hv.finSnoc hx.2,
      Fin.lastCases (by simpa using e') (by simpa using e)⟩

/-- There are linearly independent vectors whose norms are the successive minima. -/
theorem exists_isFull_lam (h : IsDiscreteLattice L) :
    ∃ u : Fin (latticeRank L) → E, IsFull L u ∧ ∀ i, ‖u i‖ = successiveMinimum L (i + 1) :=
  have ⟨u, mem, indep, norm_eq⟩ := exists_minima h le_rfl
  ⟨u, ⟨indep, mem, rfl⟩, norm_eq⟩

/-- GUARD. `λ₁` is the least norm of a nonzero vector. -/
theorem isLeast_lam_one (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) :
    IsLeast (norm '' {x | x ∈ L ∧ x ≠ 0}) (successiveMinimum L 1) := by
  simpa using isLeast_lam_succ (v := Fin.elim0) h (h.one_le_rk_iff.2 h0) nofun linearIndependent_empty_type nofun

theorem exists_shortest (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) : ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ = successiveMinimum L 1 :=
  have ⟨x, hx, e⟩ := (isLeast_lam_one h h0).1
  ⟨x, hx.1, hx.2, e⟩

@[sign] theorem lam_one_pos (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) : 0 < successiveMinimum L 1 :=
  lam_pos h le_rfl (h.one_le_rk_iff.2 h0)

theorem le_lam_one_iff (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) : r ≤ successiveMinimum L 1 ↔ ∀ x ∈ L, x ≠ 0 → r ≤ ‖x‖ :=
  have ⟨x, hx, hx0, e⟩ := exists_shortest h h0
  ⟨fun le _ hy hy0 => le.trans (lam_one_le hy hy0), fun H => e ▸ H x hx hx0⟩

theorem lt_lam_one_iff (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) : r < successiveMinimum L 1 ↔ ∀ x ∈ L, x ≠ 0 → r < ‖x‖ :=
  have ⟨x, hx, hx0, e⟩ := exists_shortest h h0
  ⟨fun lt _ hy hy0 => lt.trans_le (lam_one_le hy hy0), fun H => e ▸ H x hx hx0⟩

/-- The lattice vectors on the line through a shortest vector are its multiples. -/
theorem exists_zsmul_of_shortest (hu : u ∈ L) (h0 : u ≠ 0) (le : ‖u‖ ≤ successiveMinimum L 1) (hx : x ∈ L)
    (hx' : x ∈ span ℝ {u}) : ∃ k : ℤ, x = k • u :=
  exists_zsmul_of_norm_le hu h0 (fun _ hy hy0 => le.trans (lam_one_le hy hy0)) hx hx'

/-- The vectors of norm below `λ₂` are multiples of a shortest vector. -/
theorem exists_zsmul_of_lt_lam_two (hu : u ∈ L) (h0 : u ≠ 0) (le : ‖u‖ ≤ successiveMinimum L 1) (hx : x ∈ L)
    (lt : ‖x‖ < successiveMinimum L 2) :
    ∃ k : ℤ, x = k • u :=
  exists_zsmul_of_shortest hu h0 le hx <| by_contra fun hx' => lt.not_ge <|
    lam_succ_le_of_le (v := fun _ : Fin 1 => u) (fun _ => hu) (.of_subsingleton 0 h0) (by simpa) hx (by simpa) le_rfl

/-! ## Sublattices and images -/

theorem lam_anti (h : IsDiscreteLattice L) (le : L' ≤ L) (hj : j ≤ latticeRank L') :
    successiveMinimum L j ≤ successiveMinimum L' j := by
  rcases j.eq_zero_or_pos with rfl | h1
  · simp
  · exact lam_le_of_le_finrank h1 ((isLeast_lam (h.mono le) h1 hj).1.trans
      (Submodule.finrank_mono (span_mono fun _ hx => ⟨le hx.1, hx.2⟩)))

/-- A map that multiplies norms by at most `c`. -/
theorem lam_map_le (h : IsDiscreteLattice L) {f : E →ₗ[ℝ] E'} (hf : Disjoint (linearSpan L) (LinearMap.ker f))
    (hc : 0 ≤ c) (le : ∀ x ∈ L, ‖f x‖ ≤ c * ‖x‖) (j : ℕ) :
    successiveMinimum (linearImage f L) j ≤ c * successiveMinimum L j := by
  rcases j.eq_zero_or_pos with rfl | h1
  · simp
  rcases lt_or_ge (latticeRank L) j with hj | hj
  · rw [lam_of_rk_lt h hj, lam_of_rk_lt (h.isLat_linearImage hf) (by rwa [h.rk_linearImage hf]), mul_zero]
  obtain ⟨v, hv, short⟩ := (lam_le_iff_exists h h1 hj).1 le_rfl
  obtain ⟨mem, lv⟩ := forall_and.1 short
  exact lam_le_of_linearIndependent (v := f ∘ v) h1 (Fintype.card_fin j).ge (fun i => ⟨_, mem i, rfl⟩)
    (hv.map (hf.mono_left (span_mono (range_subset_iff.2 mem))))
    fun i => (le _ (mem i)).trans (mul_le_mul_of_nonneg_left (lv i) hc)

theorem BiLipschitz.lam_le {a b : ℝ} {M : Submodule ℤ E'} (h : BiLipschitz a b L M) (j : ℕ) :
    successiveMinimum M j ≤ b * successiveMinimum L j := by
  obtain ⟨hL, f, rfl, hf⟩ := h
  exact lam_map_le hL hf.disjoint_ker hf.upper_pos.le (fun x hx => hf.upper x (subset_span hx)) j

theorem BiLipschitz.le_lam {a b : ℝ} {M : Submodule ℤ E'} (h : BiLipschitz a b L M) (j : ℕ) :
    a * successiveMinimum L j ≤ successiveMinimum M j :=
  (le_inv_mul_iff₀ h.pos.1).1 (h.symm.lam_le j)

theorem BiLipschitz.lam_eq {M : Submodule ℤ E'} (h : BiLipschitz c c L M) (j : ℕ) :
    successiveMinimum M j = c * successiveMinimum L j := (h.lam_le j).antisymm (h.le_lam j)

theorem Isometric.lam_eq {M : Submodule ℤ E'} (h : Isometric L M) (j : ℕ) :
    successiveMinimum M j = successiveMinimum L j := (BiLipschitz.lam_eq h j).trans (one_mul _)

theorem lam_smul (h : IsDiscreteLattice L) (c : ℝ) (j : ℕ) :
    successiveMinimum (c • L) j = |c| * successiveMinimum L j := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases j.eq_zero_or_pos with rfl | h1
    · simp
    · rw [lam_of_rk_lt (h.smul 0), abs_zero, zero_mul]
      rwa [(h.smul 0).rk_eq_zero_iff.2 (eq_bot_iff.2 (by rintro _ ⟨x, -, rfl⟩; exact zero_smul ℝ x))]
  · exact (h.similar_linearImage (f := LinearMap.lsmul ℝ E c) (abs_pos.2 hc) fun x _ => norm_smul c x).lam_eq j

end QL.Euclid
