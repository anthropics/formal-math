/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Canonical.Entries
import QL.LinAlg.Hermite.Sizes
public import QL.Data.ZModule.Coord
public import QL.Data.ZModule.Basis

/-! # The height of the coordinates of a set of vectors -/

public section

namespace QL

open Module Submodule

section
variable {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] {m m' b n : ℕ} {s s' : Set V}

/-- The coordinates of the vectors in `s` have height `m`. -/
@[expose] def CoordHt (m : ℕ) (s : Set V) : Prop := HtOn m fun q : ℚ => ∃ x ∈ s, ∃ j, q = qcoord x j

theorem CoordHt.abs_le (h : CoordHt m s) (x) (hx : x ∈ s) (j) : |qcoord x j| ≤ 2 ^ m :=
  have ⟨_, _, _, tame⟩ := h
  mod_cast (tame_rat.1 (tame _ ⟨x, hx, j, rfl⟩)).2

theorem CoordHt.den_le (h : CoordHt m s) (x) (hx : x ∈ s) (j) : (qcoord x j).den ≤ 2 ^ m :=
  have ⟨_, pos, le, tame⟩ := h
  ((tame _ ⟨x, hx, j, rfl⟩).den.den_le pos).trans le

theorem CoordHt.zDen_le (h : CoordHt m s) (fg : (Submodule.span ℤ s).FG) :
    zDen (Submodule.span ℤ s) ≤ 2 ^ m := by
  obtain ⟨d, pos, le, tame⟩ := h
  exact (Nat.le_of_dvd pos (zDen_dvd fg (smul_qcoord_mem_of_span fun x hx j =>
    (tame_rat.1 (tame _ ⟨x, hx, j, rfl⟩)).1))).trans le

theorem CoordHt.abs_zNum_le (h : CoordHt m s) (fg : (span ℤ s).FG) (x) (hx : x ∈ s) (j) :
    |zNum (zDen (span ℤ s)) x j| ≤ 2 ^ (m + m) :=
  QL.abs_zNum_le fg (subset_span hx) (h.zDen_le fg) (h.abs_le x hx j)

theorem CoordHt.mono (h : CoordHt m s) (e : s' ⊆ s) : CoordHt m s' :=
  HtOn.mono h fun _ ⟨x, hx, j⟩ => ⟨x, e hx, j⟩

theorem CoordHt.union (h : CoordHt m s) (h' : CoordHt m' s') : CoordHt (m + m') (s ∪ s') :=
  (HtOn.union h h').mono fun _ ⟨x, hx, j⟩ => hx.imp (⟨x, ·, j⟩) (⟨x, ·, j⟩)

theorem CoordHt.neg (h : CoordHt m s) : CoordHt m (Neg.neg '' s) :=
  h.imp fun _ h => ⟨h.1, h.2.1, by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, j, rfl⟩
    simpa using (h.2.2 _ ⟨x, hx, j, rfl⟩).neg⟩

/-- The coordinates of a tuple are those of its entries. -/
theorem coordHt_pi {J : Type} [Enumeration J] {s : Set (J → V)} :
    CoordHt m s ↔ CoordHt m {y | ∃ x ∈ s, ∃ j, y = x j} := by
  refine ⟨fun h => HtOn.mono h ?_, fun h => HtOn.mono h fun _ ⟨x, hx, _, e⟩ => ⟨_, ⟨x, hx, _, rfl⟩, _, e⟩⟩
  rintro _ ⟨_, ⟨x, hx, j, rfl⟩, b, rfl⟩
  obtain ⟨a, rfl⟩ := (Enumeration.equiv J).surjective j
  exact ⟨x, hx, finProdFinEquiv (a, b), (qcoord_pi x a b).symm⟩

theorem coordHt_vec {J : Type} [Enumeration J] {s : Set (J → ℚ)} :
    CoordHt m s ↔ HtOn m fun q => ∃ x ∈ s, ∃ j, q = x j :=
  coordHt_pi.trans ⟨fun h => HtOn.mono h fun q hq => ⟨q, hq, ⟨0, Nat.one_pos⟩, rfl⟩,
    fun h => h.mono fun _ ⟨_, hq, _, e⟩ => e ▸ hq⟩

theorem coordHt_vec₂ {J K : Type} [Enumeration J] [Enumeration K] {s : Set (J → K → ℚ)} :
    CoordHt m s ↔ HtOn m fun q => ∃ A ∈ s, ∃ j k, q = A j k :=
  (coordHt_pi (V := K → ℚ)).trans (coordHt_vec.trans ⟨fun h => h.mono fun _ ⟨A, hA, j, e⟩ => ⟨_, ⟨A, hA, j, rfl⟩, e⟩,
    fun h => h.mono fun _ ⟨_, ⟨A, hA, j, e⟩, e'⟩ => ⟨A, hA, j, e ▸ e'⟩⟩)

/-- Integer combinations with coefficients of `b` bits. -/
theorem CoordHt.combinations {g : Fin n → V} (h : CoordHt m (Set.range g)) :
    CoordHt (b + m + n) {x | ∃ z : Fin n → ℤ, (∀ t, |z t| ≤ 2 ^ b) ∧ x = latticePoint g z} := by
  have ints : HtOn b fun a : ℚ => ∃ z : ℤ, |z| ≤ 2 ^ b ∧ a = z := ⟨1, one_pos, Nat.one_le_two_pow,
    fun _ ⟨z, hz, e⟩ => e ▸ (Tame.intCast z).mono dvd_rfl (by zify; exact hz)⟩
  refine (ints.dot (ν := Fin n) h (by simpa using Nat.lt_two_pow_self.le)).mono ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, j, rfl⟩
  exact ⟨fun t => z t, fun t => qcoord (g t) j, fun t => ⟨_, hz t, rfl⟩, fun t => ⟨_, ⟨t, rfl⟩, j, rfl⟩,
    by simp [latticePoint_apply, dotProduct, map_zsmul]⟩

theorem coordHt_zBasis {X : Submodule ℤ V} (hX : X.FG) (den : zDen X ≤ 2 ^ m)
    (h : ∀ j l, |qcoord (zBasis X j) l| ≤ 2 ^ m) :
    CoordHt m (Set.range (zBasis X)) := by
  refine ⟨_, zDen_pos hX, den, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, l, rfl⟩
  exact tame_rat.2 ⟨(zDen_spec hX).2 _ ((isBasis_zBasis hX).mem j) l, mod_cast h j l⟩

/-- The bits of the HNF basis of a group in dimension `d` that is spanned by vectors of height `m`. -/
@[expose] def basisBits (d m : ℕ) : ℕ := m + (d + m * (2 * d) + d * (d + 2 * m))

theorem CoordHt.basis {X : Submodule ℤ V} (h : CoordHt m s) (hX : X.FG) (e : span ℤ s = X) :
    CoordHt (basisBits (QCoord.dim V) m) (Set.range (zBasis X)) :=
  have den : zDen X ≤ 2 ^ m := e ▸ h.zDen_le (e ▸ hX)
  coordHt_zBasis hX (den.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))) fun j l =>
    (abs_zBasis_le_of_span hX den (e ▸ subset_span) (e ▸ span_le_restrictScalars ℤ ℚ s) h.abs_le j l).trans
      (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))

/-- The basis is a Hermite normal form divided by the denominator, so that the coordinates in it are small. -/
theorem abs_le_of_latPoint_zBasis {X : Submodule ℤ V} (fg : X.FG) (den : zDen X ≤ 2 ^ b)
    {Z : Matrix (Fin n) (Fin (finrank ℤ X)) ℤ} (h : CoordHt m (Set.range fun t => latticePoint (zBasis X) (Z t)))
    (t j) :
    |Z t j| ≤ 2 ^ (finrank ℤ X + (b + m)) := by
  refine abs_le_of_mul_isHNF (hnfBasis_spec (finrank_zInt fg)).1 (fun t j => ?_) t j
  have pos : (0 : ℚ) < zDen X := mod_cast zDen_pos fg
  have coord : ((Z * hnfBasis (finrank ℤ X) (zInt (zDen X) X)) t j : ℤ) =
      zDen X * qcoord (latticePoint (zBasis X) (Z t)) j := by
    simp [latticePoint_apply, zBasis, zDiv_apply, Matrix.mul_apply, map_zsmul, Finset.mul_sum,
      pos.ne']
  rw [← Int.cast_le (R := ℚ), Int.cast_abs, coord, abs_mul, abs_of_pos pos]
  push_cast
  rw [pow_add]
  exact mul_le_mul (mod_cast den) (h.abs_le _ ⟨t, rfl⟩ j) (abs_nonneg _) (by positivity)

end

section
variable {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [∀ i, Enc (V i)]
  [PCoord V] {i : ι} (X : Submodule ℤ (V i))

theorem coordHt_list (l : List (V i)) : CoordHt (leafCount l) {x | x ∈ l} :=
  HtOn.bind (fun x => (HtOn.iUnion fun j => .elem (qcoord x j)).of_le (PCoord.vals_le i x).2) l

theorem coordHt_family {n : ℕ} (g : Fin n → V i) : CoordHt (leafCount g) (Set.range g) :=
  HtOn.of_le ((coordHt_list (Enumeration.list.map g)).mono fun _ ⟨j, e⟩ =>
    e ▸ List.mem_map_of_mem (Enumeration.complete j)) (leafCount_values_le g)

section
variable {X}

theorem qdim_le_leafCount (X : Submodule ℤ (V i)) : QCoord.dim (V i) ≤ leafCount X :=
  (PCoord.vals_le i 0).1.trans (Nat.le_add_right ..)

theorem zDen_le_leafCount (hX : X.FG) : zDen X ≤ 2 ^ leafCount X := by
  have height := (coordHt_list (List.ofFn (zgen X))).zDen_le ((span_ofFn_zgen hX).symm ▸ hX)
  rw [span_ofFn_zgen hX] at height
  exact height.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ (leafCount (0 : V i))))

theorem abs_qcoord_le (x : V i) (j) : |qcoord x j| ≤ 2 ^ leafCount x := by
  refine rat_abs_le_of_leafCount (le_trans ?_ (PCoord.vals_le i x).2)
  exact Finset.single_le_sum (f := fun j => leafCount (qcoord x j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem abs_qcoord_zBasis_le (X : Submodule ℤ (V i)) (a j) : |qcoord (zBasis X a) j| ≤ 2 ^ leafCount X :=
  (abs_qcoord_le _ j).trans (pow_le_pow_right₀ one_le_two
    ((leafCount_le_of_mem ((List.mem_ofFn' (zBasis X) _).2 ⟨a, rfl⟩)).trans (Nat.le_add_left _ (leafCount (0 : V i)))))

theorem coordHt_leafCount (hX : X.FG) : CoordHt (leafCount X) (Set.range (zBasis X)) :=
  coordHt_zBasis hX (zDen_le_leafCount hX) (abs_qcoord_zBasis_le X)

end

/-- Each vector of the basis is written with all its coordinates. -/
theorem finrank_mul_qdim_le : finrank ℤ X * QCoord.dim (V i) ≤ leafCount X := by
  refine le_trans ?_ (Nat.le_add_left (leafCount (List.ofFn (zBasis X))) (leafCount (0 : V i)))
  rw [leafCount_list, List.map_ofFn, List.sum_ofFn]
  exact le_add_right (by simpa using Finset.card_nsmul_le_sum .univ _ _ fun t _ => (PCoord.vals_le i (zBasis X t)).1)

theorem finrank_mul_self_le : finrank ℤ X * finrank ℤ X ≤ leafCount X :=
  (Nat.mul_le_mul_left _ (finrank_le_qdim X)).trans (finrank_mul_qdim_le X)

theorem leafCount_zBasis_le : leafCount (zBasis X) ≤ 4 * leafCount X := by
  have list : leafCount (List.ofFn (zBasis X)) ≤ leafCount X := Nat.le_add_left ..
  linarith [leafCount_fin_fun (zBasis X), leafCount_finRange_le (finrank ℤ X), finrank_mul_self_le X]

end

@[poly] theorem PBd.basisBits {Γ : Ctx} {d m : Γ.ι → ℕ} (hd : PBd Γ d) (hm : PBd Γ m) :
    PBd Γ fun i => basisBits (d i) (m i) := by poly [basisBits]

/-! ## Sizes -/

variable {Γ : Ctx} {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)]
  [∀ i, Enc (V i)] {b c m : Γ.ι → ℕ}

/-- A subgroup of `ℤ^n` is small if the entries of its HNF basis are. -/
theorem Small.intSub {n : Γ.ι → ℕ} (hn : PBd Γ n) (hb : PBd Γ b) :
    Small Γ (fun i => Submodule ℤ (Fin (n i) → ℤ)) fun i X => ∀ a j, |zgen X a j| ≤ 2 ^ b i :=
  have rows := Small.finPi hn (.int_abs_le_two_pow hb)
  (rows.prod (rows.list hn)).of_leafCount_le fun i X h => ⟨(0, List.ofFn (zgen X)), ⟨by simp,
    List.length_ofFn.trans_le (X.finrank_le.trans_eq (finrank_fin_fun ℤ)), List.forall_mem_ofFn_iff.2 h⟩, le_rfl⟩

variable [PCoord V] (h0 : Poly Γ fun i => (0 : V i)) (hd : PBd Γ fun i => QCoord.dim (V i))
include h0 hd

/-- A vector is small if its coordinates are. -/
theorem Small.coords (hb : PBd Γ b) (hc : PBd Γ c) :
    Small Γ V fun i x => ∀ j, (qcoord x j).den ≤ 2 ^ b i ∧ |qcoord x j| ≤ 2 ^ c i := by
  obtain ⟨n, hn, coord_le⟩ := Small.rat hb hc
  refine .of_le (h0.leafCount.add (hd.mul hn)) fun i x hx => (PCoord.le_vals i 0 x).trans (Nat.add_le_add_left ?_ _)
  simpa [vals] using Finset.sum_le_card_nsmul .univ _ _ fun j _ => coord_le i _ (hx j)

/-- A group is small if the entries of its HNF basis are. -/
theorem Small.of_zBasis (hb : PBd Γ b) (hc : PBd Γ c) : Small Γ (fun i => Submodule ℤ (V i)) fun i X =>
    X.FG ∧ zDen X ≤ 2 ^ b i ∧ ∀ j l, |qcoord (zBasis X j) l| ≤ 2 ^ c i := by
  refine (h0.small.prod ((Small.coords h0 hd hb hc).list hd)).of_leafCount_le
    fun i X ⟨hX, hb, hc⟩ => ⟨(0, List.ofFn (zBasis X)), ⟨rfl, ?_⟩, le_rfl⟩
  exact ⟨List.length_ofFn.trans_le (finrank_le_qdim _),
    List.forall_mem_ofFn_iff.2 fun j l => ⟨(den_qcoord_le hX ((isBasis_zBasis hX).mem j) l).trans hb, hc j l⟩⟩

theorem Small.basis (hm : PBd Γ m) :
    Small Γ (fun i => Submodule ℤ (V i)) fun i X => X.FG ∧ CoordHt (m i) (Set.range (zBasis X)) :=
  (of_zBasis h0 hd hm hm).mono fun _ _ ⟨hX, h⟩ => ⟨hX, (congrArg zDen (isBasis_zBasis hX).spannedLattice_eq).ge.trans
    (h.zDen_le (Submodule.fg_span (Set.finite_range _))), fun j => h.abs_le _ ⟨j, rfl⟩⟩

end QL
