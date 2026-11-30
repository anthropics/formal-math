/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MV13.Basic
import Mathlib.GroupTheory.IndexNSmul
import QL.Comb.List.Basic
import QL.Comb.List.Fold

/-! # The geometry of the Voronoi cell [MV13, Section 3] -/

public section

namespace QL.Voronoi

open Matrix Pointwise

variable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (L : Submodule ℤ (Fin n → ℤ))

/-! ## The open cell and Voronoi's theorem -/

/-- The squared norm `‖x‖²` of a real point. -/
@[expose] noncomputable def realNm (x : Fin n → ℝ) : ℝ := quad (matR Q) x

/-- The half-space `H_v = {x : ‖x‖ < ‖x - v‖}`. -/
@[expose] def halfSpace (v : Fin n → ℤ) : Set (Fin n → ℝ) := {x | realNm Q x < realNm Q (x - fun i => (v i : ℝ))}

/-- The open Voronoi cell: the points that are closer to the origin than to any other lattice point. -/
@[expose] def openCell : Set (Fin n → ℝ) := {x | ∀ v ∈ L, v ≠ 0 → realNm Q x < realNm Q (x - fun i => (v i : ℝ))}

/-- `V` is a set of lattice vectors whose half-spaces cut out the cell. -/
@[expose] def Cuts (V : Set (Fin n → ℤ)) : Prop := V ⊆ L ∧ openCell Q L = ⋂ v ∈ V, halfSpace Q v

section Voronoi

variable {Q L} (hQ : Q.PosDef) {x : Fin n → ℝ} {u v w : Fin n → ℤ}
include hQ

private theorem mem_halfSpace : x ∈ halfSpace Q v ↔ 2 * (matR Q).bilin x (fun i => (v i : ℝ)) < quadZ Q v := by
  have cast : quad (matR Q) (fun i => (v i : ℝ)) = quadZ Q v := quad_map (Rat.castHom ℝ) Q (ratV v)
  have expand : realNm Q (x - fun i => (v i : ℝ)) =
      realNm Q x - 2 * (matR Q).bilin x (fun i => (v i : ℝ)) + quadZ Q v := by
    rw [realNm, sub_eq_add_neg, quad_add (hQ.isSymm.map _), map_neg, quad_neg, cast, realNm]
    ring
  rw [halfSpace, Set.mem_ofPred_eq, expand]
  constructor <;> intro <;> linarith

/-- When `v/2` lies in `H_w`. -/
theorem half_mem_halfSpace :
    ((2 : ℝ)⁻¹ • fun i => (v i : ℝ)) ∈ halfSpace Q w ↔ Q.bilin (ratV v) (ratV w) < quadZ Q w := by
  have cast : (matR Q).bilin (fun i => (v i : ℝ)) (fun i => (w i : ℝ)) = (Q.bilin (ratV v) (ratV w) : ℚ) :=
    Matrix.bilin_map (Rat.castHom ℝ) Q (ratV v) (ratV w)
  rw [mem_halfSpace hQ, LinearMap.map_smul₂, cast, smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero, Rat.cast_lt]

/-- The half of a nonzero lattice vector `v` is as far from `v` as from the origin. -/
theorem half_notMem_openCell (hv : v ∈ L) (ne : v ≠ 0) : ((2 : ℝ)⁻¹ • fun i => (v i : ℝ)) ∉ openCell Q L :=
  fun mem => ((half_mem_halfSpace hQ).1 (mem v hv ne)).false

/-- The half-spaces of the relevant vectors cut out the cell. -/
theorem cuts_isRel : Cuts Q L {v | IsRel (quadZ Q) L v} := by
  refine ⟨fun _ h => h.mem, Set.ext fun x => ?_⟩
  simp only [Set.mem_iInter]
  refine ⟨fun h v hv => h v hv.mem hv.ne, fun h v hv ne => ?_⟩
  refine rel_induction (discrete_quadZ hQ L) (p := fun v => x ∈ halfSpace Q v) h (fun a b _ _ le ha hb => ?_) hv ne
  rw [mem_halfSpace hQ] at *
  have cast : (fun i => ((a + b) i : ℝ)) = (fun i => (a i : ℝ)) + fun i => (b i : ℝ) := by ext; simp
  have real_le : (quadZ Q a : ℝ) + quadZ Q b ≤ quadZ Q (a + b) := mod_cast le
  rw [cast, map_add]
  linarith

/-- A lattice vector `u` that is neither zero nor relevant is told by a shorter relevant vector: otherwise `u/2` would
lie in the open cell. -/
theorem exists_isRel_le_pair (hu : u ∈ L) (ne : u ≠ 0) (not_rel : ¬IsRel (quadZ Q) L u) :
    ∃ v, IsRel (quadZ Q) L v ∧ quadZ Q v < quadZ Q u ∧ quadZ Q v ≤ Q.bilin (ratV u) (ratV v) := by
  by_contra! inside
  refine half_notMem_openCell hQ hu ne ((cuts_isRel hQ).2 ▸ Set.mem_iInter₂.2 fun v (hv : IsRel (quadZ Q) L v) => ?_)
  refine (half_mem_halfSpace hQ).2 ((lt_or_ge (quadZ Q v) (quadZ Q u)).elim (inside v hv) fun long => ?_)
  have apart : 0 < quadZ Q (u - v) := quadZ_pos hQ (sub_ne_zero.2 fun e => not_rel (e ▸ hv))
  rw [quadZ_sub hQ.isSymm] at apart
  linarith

end Voronoi

/-! ## Multiples of the closed cell -/

/-- `t` lies in `c` times the closed Voronoi cell of `L`. -/
@[expose] def InCell (c : ℚ) (t : Fin n → ℚ) : Prop := ∀ v ∈ L, 2 * Q.bilin t (ratV v) ≤ c * quadZ Q v

/-- The greatest ratio `α = max 2⟨t,v⟩/‖v‖²`. -/
abbrev maxRatio (V : List (Fin n → ℤ)) (t : Fin n → ℚ) : ℚ := ratio Q t (best Q V t)

/-- A number `m` such that `t / 2^m` lies in the cell. -/
@[expose] def depth (V : List (Fin n → ℤ)) (t : Fin n → ℚ) : ℕ := ⌈maxRatio Q V t⌉₊.size

variable {Q L} {s s' : Fin n → ℚ} {t u u' v : Fin n → ℤ} {V : List (Fin n → ℤ)} {a b : ℚ} {c : ℤ}

@[simp] theorem ratio_zero : ratio Q s 0 = 0 := by simp [ratio]

theorem best_mem_or_eq_zero : best Q V s ∈ V ∨ best Q V s = 0 := by
  unfold best
  cases h : V.argmax (ratio Q s) with
  | none => exact .inr rfl
  | some v => exact .inl (List.argmax_mem h)

theorem best_ne_zero (h : 0 < maxRatio Q V s) : best Q V s ≠ 0 := fun e => by simp [maxRatio, e] at h

theorem best_mem (h : 0 < maxRatio Q V s) : best Q V s ∈ V := best_mem_or_eq_zero.resolve_right (best_ne_zero h)

theorem Covers.best_mem (hV : Covers Q L V) (s : Fin n → ℚ) : best Q V s ∈ L :=
  best_mem_or_eq_zero.elim (hV.mem _) fun e => e ▸ L.zero_mem

/-- `V(cΛ) = c V(Λ)`. -/
theorem inCell_smul (hc : 0 < c) : InCell Q (c • L) a s ↔ InCell Q L (a * c) s := by
  have pos : (0 : ℚ) < c := mod_cast hc
  have scaled (v) :
      2 * Q.bilin s (ratV (c • v)) ≤ a * quadZ Q (c • v) ↔ 2 * Q.bilin s (ratV v) ≤ a * c * quadZ Q v := by
    rw [map_zsmul, map_zsmul, zsmul_eq_mul, quadZ_zsmul, ← mul_le_mul_iff_right₀ pos (c := a * c * quadZ Q v)]
    ring_nf
  refine ⟨fun h v hv => (scaled v).1 (h _ (Submodule.smul_mem_pointwise_smul v c L hv)), fun h w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 hw
  exact (scaled v).2 (h v hv)

/-- The relevant vectors of `cΛ` are `c` times those of `Λ`. -/
theorem Covers.smul (hV : Covers Q L V) (hc : 0 < c) : Covers Q (c • L) (V.map (c • ·)) := by
  refine ⟨List.forall_mem_map.2 fun v hv => Submodule.smul_mem_pointwise_smul v c L (hV.mem v hv), fun w hw => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 hw.mem
  refine List.mem_map_of_mem (hV.rel v ⟨hv, right_ne_zero_of_smul hw.ne, fun y hy le => ?_⟩)
  have only := hw.only _ (Submodule.smul_mem_pointwise_smul y c L hy)
  rw [smul_comm, ← smul_add, quadZ_zsmul, quadZ_zsmul, ← smul_neg] at only
  exact (only (by gcongr)).imp (smul_right_injective _ hc.ne' ·) (smul_right_injective _ hc.ne' ·)

/-- The cell is convex. -/
theorem InCell.convex (hs : InCell Q L a s) (hs' : InCell Q L a s') {δ : ℚ} (nonneg : 0 ≤ δ) (le_one : δ ≤ 1) :
    InCell Q L a ((1 - δ) • s + δ • s') := fun v hv => by
  calc 2 * Q.bilin ((1 - δ) • s + δ • s') (ratV v)
      = (1 - δ) * (2 * Q.bilin s (ratV v)) + δ * (2 * Q.bilin s' (ratV v)) := by
        rw [LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂, smul_eq_mul]
        ring
    _ ≤ (1 - δ) * (a * quadZ Q v) + δ * (a * quadZ Q v) := by
        gcongr (1 - δ) * ?_ + δ * ?_
        exacts [hs v hv, hs' v hv]
    _ = a * quadZ Q v := by ring

variable (hQ : Q.PosDef)
include hQ

theorem InCell.mono (h : InCell Q L a s) (le : a ≤ b) : InCell Q L b s := fun v hv =>
  (h v hv).trans (mul_le_mul_of_nonneg_right le (quadZ_nonneg hQ v))

theorem InCell.ratio_le (h : InCell Q L a s) (ha : 0 ≤ a) (hv : v ∈ L) : ratio Q s v ≤ a :=
  div_le_of_le_mul₀ (quadZ_nonneg hQ v) ha (h v hv)

theorem ratio_mul_quadZ (ne : v ≠ 0) : ratio Q s v * quadZ Q v = 2 * Q.bilin s (ratV v) :=
  div_mul_cancel₀ _ (quadZ_pos hQ ne).ne'

/-- The relevant vectors define the closed cell. -/
theorem inCell_of_isRel (ha : 0 ≤ a) (h : ∀ v, IsRel (quadZ Q) L v → 2 * Q.bilin s (ratV v) ≤ a * quadZ Q v) :
    InCell Q L a s := by
  intro v hv
  rcases eq_or_ne v 0 with rfl | ne
  · simp
  refine rel_induction (discrete_quadZ hQ L) (p := fun v => 2 * Q.bilin s (ratV v) ≤ a * quadZ Q v) h
    (fun x y _ _ le hx hy => ?_) hv ne
  calc 2 * Q.bilin s (ratV (x + y)) = 2 * Q.bilin s (ratV x) + 2 * Q.bilin s (ratV y) := by
        rw [map_add, map_add, mul_add]
    _ ≤ a * (quadZ Q x + quadZ Q y) := by linarith
    _ ≤ a * quadZ Q (x + y) := by gcongr

theorem Covers.inCell (hV : Covers Q L V) (ha : 0 ≤ a) (h : maxRatio Q V s ≤ a) : InCell Q L a s := by
  refine inCell_of_isRel hQ ha fun v hv => (div_le_iff₀ (quadZ_pos hQ hv.ne)).1 (le_trans ?_ h)
  obtain ⟨w, -, e, max⟩ := List.exists_argmax (ratio Q s) (List.ne_nil_of_mem (hV.rel v hv))
  rw [maxRatio, best, e]
  exact max v (hV.rel v hv)

theorem Covers.inCell_depth (hV : Covers Q L V) (s : Fin n → ℚ) : InCell Q L (2 ^ depth Q V s) s :=
  hV.inCell hQ (by positivity) ((Nat.le_ceil _).trans (mod_cast (Nat.lt_size_self _).le))

/-- [MV13, Observation 3.1], 1 and 2, for integer points: the points of the closed cell are the
shortest vectors of their cosets. -/
theorem shortestIn_iff : ShortestIn (quadZ Q) L t u ↔ u ≡ t [SMOD L] ∧ InCell Q L 1 (ratV u) := by
  have cell : InCell Q L 1 (ratV u) ↔ ∀ w, w ≡ u [SMOD L] → quadZ Q u ≤ quadZ Q w := by
    refine ⟨fun h w hw => ?_, fun h v hv => ?_⟩
    · have side : 2 * Q.bilin (ratV u) (ratV (u - w)) ≤ 1 * quadZ Q (u - w) := h _ (SModEq.sub_mem.1 hw.symm)
      calc quadZ Q u ≤ quadZ Q u - 2 * Q.bilin (ratV u) (ratV (u - w)) + quadZ Q (u - w) := by linarith
        _ = quadZ Q w := by rw [← quadZ_sub hQ.isSymm, sub_sub_cancel]
    · linarith [h _ (sub_modEq u hv), quadZ_sub hQ.isSymm u v]
  rw [cell]
  exact ⟨fun h => ⟨h.modEq, h.self.le⟩, fun h => ShortestIn.congr ⟨.rfl, h.2⟩ h.1⟩

/-- Observation 3.1, from 2 to 3: if `s - x` lies in the cell, then `x` is closest to `s` in `x + L`. -/
theorem InCell.far_le {x : Fin n → ℤ} (h : InCell Q L 1 (s - ratV x)) (hv : v ∈ L) : far Q s x ≤ far Q s (x + v) := by
  have expand : far Q s (x + v) = far Q s x - 2 * Q.bilin (s - ratV x) (ratV v) + quadZ Q v := by
    rw [far, map_add, ← sub_sub, sub_eq_add_neg _ (ratV v), quad_add hQ.isSymm, map_neg, quad_neg, far, quadZ]
    ring
  linarith [h v hv]

/-- [MV13, Lemma 3.4], for the lattice `αΛ`. -/
theorem InCell.sub_smul (h : InCell Q L a s) (hv : v ∈ L) (on_plane : 2 * Q.bilin s (ratV v) = a * quadZ Q v) :
    InCell Q L a (s - a • ratV v) := fun w hw => by
  have side : 2 * Q.bilin s (ratV (v + w)) ≤ a * quadZ Q (v + w) := h _ (L.add_mem hv hw)
  rw [map_add, map_add, quadZ_add hQ.isSymm] at side
  rw [LinearMap.map_sub₂, LinearMap.map_smul₂, smul_eq_mul]
  linarith

/-- [MV13, Lemma 3.5], for the lattice `αΛ` and `z = (1 - δ) y + δ x`, `z - u = αv`. -/
theorem InCell.add_sub {x y z u : Fin n → ℚ} {δ : ℚ} (hx : InCell Q L a x) (hy : InCell Q L a y) (hu : InCell Q L a u)
    (pos : 0 < δ) (lt : δ < 1) (segment : z = (1 - δ) • y + δ • x) (hv : v ∈ L) (apart : z - u = a • ratV v) :
    InCell Q L a (u + y - z) := by
  have z_far : a * quadZ Q v ≤ 2 * Q.bilin z (ratV v) := by
    have side := hu _ (L.neg_mem hv)
    rw [show u = z - a • ratV v by rw [← apart, sub_sub_cancel], map_neg, map_neg, quadZ_neg, LinearMap.map_sub₂,
      LinearMap.map_smul₂, smul_eq_mul, bilin_self, ← quadZ] at side
    linarith
  have on_plane : 2 * Q.bilin y (ratV v) = a * quadZ Q v := by
    refine (hy v hv).antisymm (le_of_mul_le_mul_left ?_ (sub_pos.2 lt))
    rw [segment, LinearMap.map_add₂, LinearMap.map_smul₂, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul] at z_far
    linarith [mul_le_mul_of_nonneg_left (hx v hv) pos.le]
  convert hy.sub_smul hQ hv on_plane using 1
  rw [← apart]
  abel

/-- The first claim of [MV13, Lemma 3.6] holds for every `v` with ratio above 1. -/
theorem quadZ_sub_lt (h : 1 < ratio Q (ratV t) v) : quadZ Q (t - v) < quadZ Q t := by
  have ne : v ≠ 0 := by
    rintro rfl
    exact h.not_ge (by simp)
  have outside : quadZ Q v < 2 * Q.bilin (ratV t) (ratV v) := (one_lt_div (quadZ_pos hQ ne)).1 h
  rw [quadZ_sub hQ.isSymm]
  linarith

/-- [MV13, Lemma 3.6]. -/
theorem Covers.sub_best (hV : Covers Q L V) (h : 1 < maxRatio Q V (ratV t)) :
    quadZ Q (t - best Q V (ratV t)) < quadZ Q t ∧
      InCell Q L (maxRatio Q V (ratV t)) (ratV (t - best Q V (ratV t))) := by
  refine ⟨quadZ_sub_lt hQ h, ?_⟩
  have pos : 0 < maxRatio Q V (ratV t) := one_pos.trans h
  have inside : InCell Q L (maxRatio Q V (ratV t)) (ratV t) := hV.inCell hQ pos.le le_rfl
  have opposite : InCell Q L (maxRatio Q V (ratV t)) (ratV t - maxRatio Q V (ratV t) • ratV (best Q V (ratV t))) :=
    inside.sub_smul hQ (hV.best_mem _) (ratio_mul_quadZ hQ (best_ne_zero pos)).symm
  convert inside.convex opposite (inv_pos.2 pos).le (inv_le_one_of_one_le₀ h.le) using 1
  rw [map_sub, smul_sub, inv_smul_smul₀ pos.ne']
  module

/-- [MV13, Lemma 3.7]: points of `(t + Λ) ∩ kV̄` have at most `kⁿ` different norms. -/
theorem card_shells_le {k : ℕ} (hk : 0 < k) {ι : Type} [Finite ι] {x : ι → Fin n → ℤ} (coset : ∀ j, x j ≡ t [SMOD L])
    (cell : ∀ j, InCell Q L k (ratV (x j))) (inj : Function.Injective fun j => quadZ Q (x j)) : Nat.card ι ≤ k ^ n := by
  let multiples := (nsmulAddMonoidHom k : L →+ L).range
  have index : Nat.card (L ⧸ multiples) = k ^ Module.finrank ℤ L := AddSubgroup.index_range_nsmul L k
  have : Finite (L ⧸ multiples) := Nat.finite_of_card_ne_zero (index.trans_ne (pow_pos hk _).ne')
  let cls (j) : L ⧸ multiples := QuotientAddGroup.mk ⟨x j - t, SModEq.sub_mem.1 (coset j)⟩
  have shortest (j) : ShortestIn (quadZ Q) ((k : ℤ) • L) (x j) (x j) :=
    (shortestIn_iff hQ).2 ⟨.rfl, (inCell_smul (mod_cast hk)).2 (by simpa using cell j)⟩
  have le_of_cls {i j} (same : cls i = cls j) : quadZ Q (x i) ≤ quadZ Q (x j) := by
    obtain ⟨z, hz⟩ := QuotientAddGroup.eq.1 same
    have diff : k • (z : Fin n → ℤ) = -(x i - t) + (x j - t) := congrArg Subtype.val hz
    exact (shortest i).le _ (modEq_smul_iff.2 ⟨z, z.2, by rw [natCast_zsmul, diff]; abel⟩)
  calc Nat.card ι ≤ Nat.card (L ⧸ multiples) :=
        Nat.card_le_card_of_injective cls fun i j same => inj ((le_of_cls same).antisymm (le_of_cls same.symm))
    _ = k ^ Module.finrank ℤ L := index
    _ ≤ k ^ n := Nat.pow_le_pow_right hk (L.finrank_le.trans_eq (by simp))

/-! ## The shortest vectors of a coset -/

local notation "⟪" x ", " y "⟫" => Q.bilin (ratV x) (ratV y)

variable {l : List (Fin n → ℤ)} {x y : Fin n → ℤ}

omit hQ in
private theorem bilin_sum_nonneg (h : ∀ x ∈ l, 0 ≤ ⟪y, x⟫) :
    0 ≤ ⟪y, l.sum⟫ ∧ (⟪y, l.sum⟫ ≤ 0 → ∀ x ∈ l, ⟪y, x⟫ = 0) := by
  induction l with
  | nil => simp [map_zero]
  | cons z l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    obtain ⟨nonneg, zero⟩ := ih rest
    rw [List.sum_cons, map_add, map_add]
    exact ⟨by linarith, fun le => List.forall_mem_cons.2 ⟨by linarith, zero (by linarith)⟩⟩

omit hQ in
private theorem bilin_sum_eq_zero (h : ∀ x ∈ l, ⟪y, x⟫ = 0) : ⟪y, l.sum⟫ = 0 := by
  induction l with
  | nil => simp [map_zero]
  | cons z l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 h
    rw [List.sum_cons, map_add, map_add, first, ih rest, add_zero]

private theorem bilin_sum_self (orth : l.Pairwise fun x y => ⟪x, y⟫ = 0) (hx : x ∈ l) : ⟪x, l.sum⟫ = quadZ Q x := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.1 orth
    rw [List.sum_cons, map_add, map_add]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [bilin_sum_eq_zero first, add_zero, bilin_self, quadZ]
    · rw [ih rest hx, hQ.isSymm.bilin_comm, first x hx, zero_add]

/-- A summand of an orthogonal sum in `2V̄` lies in `2V̄`. -/
private theorem InCell.left (h : InCell Q L 2 (ratV (x + y))) (hy : y ∈ L) (orth : ⟪x, y⟫ = 0) :
    InCell Q L 2 (ratV x) :=
  fun v hv => by
    have plain := h v hv
    have shifted := h _ (L.add_mem hv hy)
    simp only [map_add, LinearMap.add_apply, quadZ_add hQ.isSymm, orth, bilin_self, ← quadZ.eq_1,
      hQ.isSymm.bilin_comm (ratV v)] at plain shifted
    linarith

/-- If `x + y` lies in `2V̄` and `x` is the orthogonal sum of `l`, then `y ⊥ x` is orthogonal to the members of `l`. -/
private theorem InCell.bilin_eq_zero (h : InCell Q L 2 (ratV (l.sum + y))) (mem : ∀ x ∈ l, x ∈ L)
    (orth : l.Pairwise fun x y => ⟪x, y⟫ = 0) (sum : ⟪l.sum, y⟫ = 0) : ∀ x ∈ l, ⟪x, y⟫ = 0 := by
  have nonneg (x) (hx : x ∈ l) : 0 ≤ ⟪-y, x⟫ := by
    have := h x (mem x hx)
    rw [map_add, LinearMap.map_add₂, hQ.isSymm.bilin_comm (ratV l.sum), bilin_sum_self hQ orth hx] at this
    rw [hQ.isSymm.bilin_comm, map_neg, map_neg, hQ.isSymm.bilin_comm]
    linarith
  intro x hx
  have := (bilin_sum_nonneg nonneg).2 (by rw [hQ.isSymm.bilin_comm, map_neg, map_neg, sum, neg_zero]) x hx
  rwa [hQ.isSymm.bilin_comm, map_neg, map_neg, neg_eq_zero] at this

/-- [MV13, Theorem 3.3] (Horváth): a nonzero lattice point of `2V̄` is a sum of mutually orthogonal
relevant vectors. -/
theorem InCell.exists_orthogonal (hv : v ∈ L) (ne : v ≠ 0) (h : InCell Q L 2 (ratV v)) :
    ∃ l : List (Fin n → ℤ), (∀ x ∈ l, IsRel (quadZ Q) L x) ∧ (l.Pairwise fun x y => ⟪x, y⟫ = 0) ∧ l.sum = v := by
  refine (rel_induction (discrete_quadZ hQ L) (p := fun v => v ∈ L ∧ (InCell Q L 2 (ratV v) → ∃ l : List (Fin n → ℤ),
    (∀ x ∈ l, IsRel (quadZ Q) L x) ∧ (l.Pairwise fun x y => ⟪x, y⟫ = 0) ∧ l.sum = v))
    (fun v hv => ⟨hv.mem, fun _ => ⟨[v], by simpa using hv, by simp, by simp⟩⟩) ?_ hv ne).2 h
  rintro a b - - le ⟨ha, left⟩ ⟨hb, right⟩
  refine ⟨L.add_mem ha hb, fun h => ?_⟩
  have orth : ⟪a, b⟫ = 0 := by
    have in_cell := h b hb
    rw [map_add, LinearMap.map_add₂, bilin_self, ← quadZ] at in_cell
    linarith [quadZ_add hQ.isSymm a b]
  have orth_symm : ⟪b, a⟫ = 0 := (hQ.isSymm.bilin_comm ..).trans orth
  have swapped : InCell Q L 2 (ratV (b + a)) := add_comm a b ▸ h
  obtain ⟨l, rel, pairwise, rfl⟩ := left (h.left hQ hb orth)
  obtain ⟨l', rel', pairwise', rfl⟩ := right (swapped.left hQ ha orth_symm)
  have first := h.bilin_eq_zero hQ (fun x hx => (rel x hx).mem) pairwise orth
  have second := swapped.bilin_eq_zero hQ (fun x hx => (rel' x hx).mem) pairwise' orth_symm
  refine ⟨l ++ l', List.forall_mem_append.2 ⟨rel, rel'⟩, List.pairwise_append.2 ⟨pairwise, pairwise', fun x hx => ?_⟩,
    List.sum_append⟩
  refine (bilin_sum_nonneg fun y hy => ?_).2 (first x hx).le
  have in_cell := h _ (L.add_mem (rel x hx).mem (rel' y hy).mem)
  rw [hQ.isSymm.bilin_comm, map_add ratV, map_add ratV, LinearMap.map_add₂, map_add, map_add,
    bilin_sum_self hQ pairwise hx, bilin_sum_self hQ pairwise' hy, first x hx, second y hy,
    quadZ_add hQ.isSymm] at in_cell
  linarith

/-- If `u` and `u + x + y` are shortest in their coset and `x ⊥ y`, then `u + x` is shortest too. -/
private theorem ShortestIn.add_left (hu : ShortestIn (quadZ Q) L t u) (hx : x ∈ L) (hy : y ∈ L) (orth : ⟪x, y⟫ = 0)
    (hu' : ShortestIn (quadZ Q) L t (u + (x + y))) : ShortestIn (quadZ Q) L t (u + x) := by
  refine hu.of_le ((add_modEq u hx).trans hu.modEq) ?_
  have sum_le : quadZ Q (u + (x + y)) ≤ quadZ Q u := hu'.le u hu.modEq
  have le_add : quadZ Q u ≤ quadZ Q (u + y) := hu.le_add hy
  rw [quadZ_add hQ.isSymm, map_add, map_add, quadZ_add hQ.isSymm, orth] at sum_le
  rw [quadZ_add hQ.isSymm] at le_add ⊢
  linarith

/-- The second part of the proof of [MV13, Lemma 3.8]. -/
private theorem ShortestIn.add_sublist (mem : ∀ x ∈ l, x ∈ L) (orth : l.Pairwise fun x y => ⟪x, y⟫ = 0)
    (hu : ShortestIn (quadZ Q) L t u) (hu' : ShortestIn (quadZ Q) L t (u + l.sum)) {s : List (Fin n → ℤ)}
    (hs : s.Sublist l) : ShortestIn (quadZ Q) L t (u + s.sum) := by
  induction l generalizing u s with
  | nil => simpa [List.sublist_nil.1 hs] using hu
  | cons x l ih =>
    obtain ⟨hx, mem⟩ := List.forall_mem_cons.1 mem
    obtain ⟨first, orth⟩ := List.pairwise_cons.1 orth
    have sum := bilin_sum_eq_zero first
    rw [List.sum_cons] at hu'
    rcases List.sublist_cons_iff.1 hs with skip | ⟨s, rfl, tail⟩
    · exact ih mem orth hu (hu.add_left hQ (L.list_sum_mem mem) hx ((hQ.isSymm.bilin_comm ..).trans sum)
        (add_comm x _ ▸ hu')) skip
    · rw [List.sum_cons, ← add_assoc]
      exact ih mem orth (hu.add_left hQ hx (L.list_sum_mem mem) sum hu') (add_assoc u x _ ▸ hu') tail

/-- [MV13, Lemma 3.8]. -/
theorem ShortestIn.exists_orthogonal (hu : ShortestIn (quadZ Q) L t u) (hu' : ShortestIn (quadZ Q) L t u') :
    ∃ l : List (Fin n → ℤ), (∀ x ∈ l, IsRel (quadZ Q) L x) ∧ (l.Pairwise fun x y => ⟪x, y⟫ = 0) ∧ u' = u + l.sum ∧
      ∀ s : List (Fin n → ℤ), s.Sublist l → ShortestIn (quadZ Q) L t (u + s.sum) := by
  obtain ⟨w, hw, rfl⟩ := modEq_iff_exists.1 (hu'.modEq.trans hu.modEq.symm)
  obtain rfl | ne := eq_or_ne w 0
  · exact ⟨[], by simp, by simp, by simp, by simpa using hu⟩
  have double : InCell Q L 2 (ratV w) := fun v hv => by
    have start := ((shortestIn_iff hQ).1 hu).2 _ (L.neg_mem hv)
    have stop := ((shortestIn_iff hQ).1 hu').2 v hv
    rw [map_neg, map_neg, quadZ_neg] at start
    rw [map_add, LinearMap.map_add₂] at stop
    linarith
  obtain ⟨l, rel, orth, rfl⟩ := double.exists_orthogonal hQ hw ne
  exact ⟨l, rel, orth, rfl, fun _ => hu.add_sublist hQ (fun x hx => (rel x hx).mem) orth hu'⟩

/-- The shortest vectors of a coset are connected by relevant vectors. -/
theorem ShortestIn.connected {p : (Fin n → ℤ) → Prop}
    (step : ∀ u v, ShortestIn (quadZ Q) L t u → IsRel (quadZ Q) L v → ShortestIn (quadZ Q) L t (u + v) →
      p u → p (u + v))
    (hu : ShortestIn (quadZ Q) L t u) (hu' : ShortestIn (quadZ Q) L t u') (h : p u) : p u' := by
  obtain ⟨l, rel, -, rfl, between⟩ := hu.exists_orthogonal hQ hu'
  clear hu'
  induction l using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton l x ih =>
    have last := between _ (.refl _)
    rw [List.sum_append, List.sum_singleton, ← add_assoc] at last ⊢
    exact step _ x (between l (List.sublist_append_left ..)) (rel x (by simp)) last
      (ih (fun y hy => rel y (by simp [hy])) fun s hs => between s (hs.trans (List.sublist_append_left ..)))

end QL.Voronoi
