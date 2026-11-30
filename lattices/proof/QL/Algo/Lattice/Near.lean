/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Height.Matrix
public import QL.Data.ZModule.Height
import QL.Algo.Lattice.Given.Sizes
import QL.LinAlg.Positive.Factor
import QL.Data.ZModule.Size
import QL.Poly.Tactic.Reuse.Keep
import QL.LinAlg.Matrix.Inverse
public import QL.Num.Real.Error

/-! # Subgroups of rational vector spaces: heights of relations, and the distance between two groups

Relations between vectors, integer solutions and kernels have heights that are read off the height of the given
vectors; the size of a group is also read off its distance from another group (`ZNear`). -/

public section

namespace QL

open Matrix Module Submodule
open scoped Pointwise

/-! ## Relations between vectors, kernels, solutions -/

/-- The bits of the entries of the HNF basis of the relations between `n` vectors of height `m` in dimension `d`. -/
@[expose] def relBits (n d m : ℕ) : ℕ := n + (n + 2 * (m + m)) * min n d

section Relations
variable {V V' : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] [AddCommGroup V'] {n a m : ℕ} {g : Fin n → V}

private theorem abs_sum_le_two_pow {R : Type} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {r : ℕ} (hr : r ≤ n)
    {f : Fin r → R} (h : ∀ l, |f l| ≤ 2 ^ m) : |∑ l, f l| ≤ 2 ^ (n + m) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => h l).trans ?_)
  rw [Finset.card_fin, nsmul_eq_mul, pow_add]
  gcongr
  exact_mod_cast hr.trans Nat.lt_two_pow_self.le

theorem CoordHt.abs_ker_le (h : CoordHt m (Set.range g)) (l j) :
    |zgen (LinearMap.ker (latticePoint g)) l j| ≤ 2 ^ relBits n (QCoord.dim V) m := by
  obtain ⟨d, pos, le, tame⟩ := id h
  choose A hA using fun p q => (tame_rat.1 (tame _ ⟨g q, ⟨q, rfl⟩, p, rfl⟩)).1
  have entries p q : |A p q| ≤ 2 ^ (m + m) := (Int.cast_le (R := ℚ)).1 <| by
    push_cast
    rw [← hA, abs_mul, pow_add, Nat.abs_cast]
    exact mul_le_mul (mod_cast le) (h.abs_le _ ⟨q, rfl⟩ p) (abs_nonneg _) (by positivity)
  have value z p : ((of A *ᵥ z) p : ℚ) = d * qcoord (latticePoint g z) p := by
    simp [latticePoint_apply, mulVec, dotProduct, ← hA, map_zsmul, Finset.mul_sum, mul_comm, mul_left_comm]
  have ker : LinearMap.ker (latticePoint g) = LinearMap.ker (of A).mulVecLin := Submodule.ext fun z => by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, ← qcoord.map_eq_zero_iff]
    simp only [funext_iff, Pi.zero_apply, ← Int.cast_eq_zero (α := ℚ), value, mul_eq_zero, Nat.cast_eq_zero, pos.ne',
      false_or]
  revert l
  rw [ker]
  exact fun l => (abs_hnfOf_ker_le (of A) entries l j).trans_eq (by rw [relBits, Enumeration.card_fin])

theorem CoordHt.abs_intSolve_le {b : V} (h : CoordHt m (Set.range (Fin.cons (-b) g : Fin (n + 1) → V))) (j) :
    |intSolve g b j| ≤ 2 ^ (n + 1 + 2 * relBits (n + 1) (QCoord.dim V) m) := by
  have entries := h.abs_ker_le
  rw [intSolve, Fin.tail, latticePoint_apply, Finset.sum_apply]
  refine abs_sum_le_two_pow (finrank_le_dim _) fun l => (abs_mul ..).trans_le ?_
  rw [two_mul, pow_add]
  exact mul_le_mul (entries l 0) (entries l _) (abs_nonneg _) (by positivity)

/-- The kernel of `f` on `X` is the image of the relations between the `f(x_j)`. -/
private theorem map_ker_latPoint {X : Submodule ℤ V} (hX : X.FG) (f : V →ₗ[ℤ] V') :
    (LinearMap.ker (latticePoint fun j => f (zBasis X j))).map (latticePoint (zBasis X)) = X ⊓ LinearMap.ker f := by
  refine le_antisymm ?_ fun x hx => ⟨zCoord X x, ?_, (isBasis_zgen hX).latticePoint_intSolve hx.1⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(isBasis_zgen hX).latticePoint_mem z, (map_latticePoint ..).trans hz⟩
  · exact (map_latticePoint ..).symm.trans ((congrArg f ((isBasis_zgen hX).latticePoint_intSolve hx.1)).trans hx.2)

variable [Module ℚ V'] [QCoord V'] {X : Submodule ℤ V} {f : V →ₗ[ℤ] V'} (h : CoordHt a (Set.range (zBasis X)))
  (h' : CoordHt m (Set.range fun j => f (zBasis X j)))
include h h'

/-- The vectors that span the kernel of `f` on `X`. -/
private theorem coordHt_kernel : CoordHt (relBits (finrank ℤ X) (QCoord.dim V') m + a + finrank ℤ X)
    (Set.range fun l => latticePoint (zBasis X) (zgen (LinearMap.ker (latticePoint fun j => f (zBasis X j))) l)) :=
  h.combinations.mono (Set.range_subset_iff.2 fun l => ⟨_, h'.abs_ker_le l, rfl⟩)

/-- The basis of the kernel of `f` on `X`. -/
theorem CoordHt.inf_ker (hX : X.FG) :
    CoordHt (basisBits (QCoord.dim V) (relBits (finrank ℤ X) (QCoord.dim V') m + a + finrank ℤ X))
      (Set.range (zBasis (X ⊓ LinearMap.ker f))) :=
  (coordHt_kernel h h').basis (hX.of_le inf_le_left)
  ((map_eq_span_zgen (Submodule.FG.of_finite) _).symm.trans (map_ker_latPoint hX f))

end Relations

section
variable {Γ : Ctx} {n d m a : Γ.ι → ℕ}

@[poly] theorem PBd.relBits (hn : PBd Γ n) (hd : PBd Γ d) (hm : PBd Γ m) :
    PBd Γ fun i => relBits (n i) (d i) (m i) :=
  hn.add ((hn.add ((PBd.const 2).mul (hm.add hm))).mul (hn.min hd))

namespace Poly

variable {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [∀ i, Enc (V i)]
  [PCoord V] {g : ∀ i, Fin (n i) → V i} {x : ∀ i, V i} (h0 : Poly Γ fun i => (0 : V i))
  (dim : PBd Γ fun i => QCoord.dim (V i))
include h0 dim

/-- The relations between vectors of height `m`. -/
theorem relations_of_ht (hn : PolyEnum Γ fun i => Fin (n i)) (count : PBd Γ n) (hg : Poly Γ g) (hm : PBd Γ m)
    (height : ∀ i, CoordHt (m i) (Set.range (g i))) (hν : Known h0.enum_dim := by poly) :
    Poly Γ fun i => LinearMap.ker (latticePoint (g i)) :=
  (zker_of_ht h0 dim hn count hg hm height hν).resize_small (.intSub count (count.relBits dim hm))
    fun i => (height i).abs_ker_le

/-- The span of `n` vectors of height `m`. -/
theorem zspan_range_of_ht (hg : Poly Γ g) (count : PBd Γ n) (hm : PBd Γ m)
    (height : ∀ i, CoordHt (m i) (Set.range (g i))) (hν : Known h0.enum_dim := by poly) :
    Poly Γ fun i => span ℤ (Set.range (g i)) :=
  (zspan_list_of_ht h0 dim hg.ofFn_fun (count.of_le fun _ => List.length_ofFn.le) hm
    (fun i => (height i).mono fun _ => by simp) hν).congr fun _ => congrArg _ (Set.ext fun _ => by simp)

/-- The kernel of `f` on `X`, from the images of the basis and the heights. -/
theorem zinf_ker_of_ht {V' : Γ.ι → Type} [∀ i, AddCommGroup (V' i)] [∀ i, Module ℚ (V' i)] [∀ i, QCoord (V' i)]
    [∀ i, Enc (V' i)] [PCoord V'] {X : ∀ i, Submodule ℤ (V i)} {f : ∀ i, V i →ₗ[ℤ] V' i}
    (h0' : Poly Γ fun i => (0 : V' i)) (dim' : PBd Γ fun i => QCoord.dim (V' i)) (hX : Poly Γ X) (fg : ∀ i, (X i).FG)
    (images : Poly Γ fun i j => f i (QL.zBasis (X i) j)) (ha : PBd Γ a) (hm : PBd Γ m)
    (h : ∀ i, CoordHt (a i) (Set.range (QL.zBasis (X i))))
    (h' : ∀ i, CoordHt (m i) (Set.range fun j => f i (QL.zBasis (X i) j)))
    (hν : Known h0.enum_dim := by poly) (hν' : Known h0'.enum_dim := by poly) :
    Poly Γ fun i => X i ⊓ LinearMap.ker (f i) := by
  have rank : PBd Γ fun i => finrank ℤ (X i) := dim.of_le fun _ => finrank_le_qdim _
  have relations := relations_of_ht h0' dim' (hX.enum_zrank h0) rank images hm h' hν'
  exact (zspan_range_of_ht h0 dim (relations.zgen.fun_map (φ := fun i => latticePoint (QL.zBasis (X i)))
    (latPoint_fin h0.weaken hX.zBasis.weaken var)) (rank.of_le fun _ => finrank_le_dim _)
    (((rank.relBits dim' hm).add ha).add rank) (fun i => coordHt_kernel (h i) (h' i)) hν).congr
      fun i => (map_eq_span_zgen .of_finite _).symm.trans (map_ker_latPoint (fg i) (f i))

/-- The coordinates of `x` in the family `g`, for a system of height `m`. -/
theorem intSolve_of_ht (hn : PolyU Γ n) (hg : Poly Γ g) (hx : Poly Γ fun i => -x i) (hm : PBd Γ m)
    (height : ∀ i, CoordHt (m i) (Set.range (Fin.cons (-x i) (g i) : Fin (n i + 1) → V i)))
    (hν : Known h0.enum_dim := by poly) : Poly Γ fun i => QL.intSolve (g i) (x i) :=
  have count := hn.un_succ.bd
  have indices := PolyEnum.fin hn.un_succ
  (intSolve_of_relations indices (relations_of_ht h0 dim indices count (hx.fin_cons hg) hm height hν)).resize_small
    (.finPi hn.bd (.int_abs_le_two_pow (count.add ((PBd.const 2).mul (count.relBits dim hm)))))
    fun i => (height i).abs_intSolve_le

/-- The same from a height for `g` and `x`. -/
theorem intSolve_of_union (hn : PolyU Γ n) (hg : Poly Γ g) (hx : Poly Γ x) (hm : PBd Γ m)
    (height : ∀ i, CoordHt (m i) (Set.range (g i) ∪ {x i})) (hν : Known h0.enum_dim := by poly) :
    Poly Γ fun i => QL.intSolve (g i) (x i) :=
  intSolve_of_ht h0 dim hn hg (hx.z_neg h0) (hm.add hm) (fun i => ((height i).union (height i).neg).mono
    (Set.range_subset_iff.2 fun t => t.cases (.inr ⟨_, .inr rfl, rfl⟩) fun t => .inl (.inl ⟨t, rfl⟩))) hν

end Poly

end

/-! ## The distance between two groups -/

section Near

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M'] {X Y Z A B : Submodule ℤ M} {a b : ℕ}

/-- `d X ⊆ Z` and `d Z ⊆ X` for a positive integer `d` of at most `b` bits. -/
@[expose] def ZNear (b : ℕ) (X Z : Submodule ℤ M) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ b ∧ (∀ x ∈ X, d • x ∈ Z) ∧ ∀ z ∈ Z, d • z ∈ X

namespace ZNear

theorem refl : ZNear 0 X X := ⟨1, one_pos, le_rfl, by simp, by simp⟩

theorem symm (h : ZNear a X Z) : ZNear a Z X := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.symm⟩

theorem mono (h : ZNear a X Z) (e : a ≤ b) : ZNear b X Z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans (Nat.pow_le_pow_right two_pos e), h.2.2⟩

/-- The product of two multipliers. -/
theorem combine {X' Z' : Submodule ℤ M'} {N : Type} [AddCommGroup N] {U W : Submodule ℤ N} (h : ZNear a X Z)
    (h' : ZNear b X' Z')
    (left : ∀ d d' : ℕ, (∀ z ∈ Z, d • z ∈ X) → (∀ x ∈ X, d • x ∈ Z) → (∀ x ∈ X', d' • x ∈ Z') →
      ∀ u ∈ U, d • d' • u ∈ W)
    (right : ∀ d d' : ℕ, (∀ x ∈ X, d • x ∈ Z) → (∀ z ∈ Z, d • z ∈ X) → (∀ z ∈ Z', d' • z ∈ X') →
      ∀ w ∈ W, d • d' • w ∈ U) : ZNear (a + b) U W := by
  obtain ⟨d, pos, le, XZ, ZX⟩ := h
  obtain ⟨d', pos', le', XZ', ZX'⟩ := h'
  refine ⟨d * d', mul_pos pos pos', (Nat.mul_le_mul le le').trans_eq (pow_add ..).symm, ?_, ?_⟩ <;>
    simp only [mul_smul]
  exacts [left d d' ZX XZ XZ', right d d' XZ ZX ZX']

theorem trans (h : ZNear a X Y) (h' : ZNear b Y Z) : ZNear (a + b) X Z :=
  h.combine h' (fun d d' _ XY YZ x hx => smul_comm d' d x ▸ YZ _ (XY x hx)) fun _ _ _ YX ZY z hz => YX _ (ZY z hz)

theorem sup (hA : ZNear a A Z) (hB : ZNear b B Z) (h : Y ≤ B) : ZNear (a + b) (A ⊔ Y) Z := by
  refine hA.combine hB (fun d d' _ AZ BZ x hx => ?_) fun _ _ _ ZA _ _ hz => mem_sup_left (ZA _ (nsmul_mem hz _))
  obtain ⟨u, hu, y, hy, rfl⟩ := mem_sup.1 hx
  rw [smul_add, smul_add]
  exact add_mem (AZ _ (nsmul_mem hu _)) (nsmul_mem (BZ y (h hy)) _)

theorem inf (hA : ZNear a A Z) (hB : ZNear b B Z) : ZNear (a + b) (A ⊓ B) Z :=
  hA.combine hB (fun _ _ _ AZ _ _ hx => AZ _ (nsmul_mem hx.1 _)) fun _ _ _ ZA CanonicalBases _ hz =>
    ⟨ZA _ (nsmul_mem hz _), nsmul_mem (CanonicalBases _ hz) _⟩

theorem of_two_pow_le (h : (2 : ℤ) ^ a • A ≤ X) (h' : X ≤ A) : ZNear a X A :=
  ⟨2 ^ a, Nat.two_pow_pos a, le_rfl, fun _ hx => nsmul_mem (h' hx) _, fun z hz =>
    h ⟨z, hz, by simp [← natCast_zsmul]⟩⟩

theorem of_two_le (h : (2 : ℤ) • A ≤ X) (h' : X ≤ A) : ZNear 1 X A := of_two_pow_le (by simpa) h'

end ZNear

end Near

section Height

variable {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] {X Z : Submodule ℤ V} {a : ℕ}

/-- `X` has a denominator of at most `b` bits, and vectors of `X` with coordinates of at most `b` bits span its
space. -/
@[expose] def ZHt (b : ℕ) (X : Submodule ℤ V) : Prop :=
  X.FG ∧ zDen X ≤ 2 ^ b ∧ ∃ s : Set V, s ⊆ X ∧ (X : Set V) ⊆ span ℚ s ∧ ∀ x ∈ s, ∀ j, |qcoord x j| ≤ 2 ^ b

omit [QCoord V] in
theorem ZNear.fg (h : ZNear a X Z) (hZ : Z.FG) : X.FG := by
  obtain ⟨d, pos, -, XZ, -⟩ := h
  refine fg_of_fg_map_injective (d • LinearMap.id) (fun x y e => ?_) (hZ.of_le (map_le_iff_le_comap.2 XZ))
  exact smul_right_injective V (Nat.cast_ne_zero.2 pos.ne' : (d : ℚ) ≠ 0) (by simpa [Nat.cast_smul_eq_nsmul] using e)

theorem ZNear.zDen_le (h : ZNear a X Z) (hZ : Z.FG) : zDen X ≤ 2 ^ a * zDen Z := by
  obtain ⟨d, pos, le, XZ, -⟩ := id h
  refine (Nat.le_of_dvd (mul_pos pos (zDen_pos hZ)) (zDen_dvd (h.fg hZ) fun x hx j => ?_)).trans (by gcongr)
  simpa [mul_assoc, mul_left_comm] using (zDen_spec hZ).2 _ (XZ x hx) j

/-- If `Z` consists of the vectors with integer coordinates, the entries of the basis are at most the multiplier. -/
theorem ZNear.abs_zBasis_le (h : ZNear a X Z) (hZ : Z.FG) (whole : ∀ z, zDiv V 1 z ∈ Z) (j l) :
    |qcoord (zBasis X j) l| ≤ 2 ^ a := by
  have fg := h.fg hZ
  obtain ⟨d, pos, le, -, ZX⟩ := h
  refine (abs_zBasis_le_of_mul_mem fg pos (fun v hv => ZX v ?_) j l).trans (mod_cast le)
  obtain ⟨z, hz⟩ := mem_integerVectors_iff_ratV.1 hv
  convert whole z
  simp [zDiv_apply, hz]

theorem ZNear.coordHt (h : ZNear a X Z) (hZ : Z.FG) (int : ∀ x ∈ Z, ∀ j, ∃ z : ℤ, qcoord x j = z)
    (whole : ∀ z, zDiv V 1 z ∈ Z) : CoordHt a (Set.range (zBasis X)) :=
  have one : zDen Z ≤ 1 := Nat.le_of_dvd one_pos (zDen_dvd hZ (by simpa [mem_integerVectors] using int))
  coordHt_zBasis (h.fg hZ) ((h.zDen_le hZ).trans (by grw [one, mul_one])) (h.abs_zBasis_le hZ whole)

/-- The height of the matrix that gives the solutions of a system of height `m` in `D` unknowns. -/
@[expose] def kerHt (D m : ℕ) : ℕ := D * (4 * m + 3 * D + 3) + m

section
variable {μ : Type} {r D m : ℕ} {A : Matrix μ (Fin D) ℚ} {j : Fin r → Fin D}

/-- The solutions of `A y = 0` from their coordinates `j`, through a left inverse of the independent rows of `A`
together with the rows that select these coordinates. -/
private theorem exists_leftInverse [DecidableEq μ] [Enumeration μ] (hA : Ht m A) (hr : r ≤ D)
    (inj : ∀ y, A *ᵥ y = 0 → y ∘ j = 0 → y = 0) :
    ∃ C : Matrix (Fin D) (Fin r) ℚ, Ht (kerHt D m) C ∧ ∀ y, A *ᵥ y = 0 → C *ᵥ (y ∘ j) = y := by
  let B := A.submatrix (Subtype.val : indepRows ℚ A → μ) id
  have ker (y) (zero : B *ᵥ y = 0) : A *ᵥ y = 0 := funext fun k =>
    span_le (p := LinearMap.ker ((dotProductBilin ℚ ℚ).flip y)) |>.2
      (by rintro _ ⟨l, hl, rfl⟩; exact congrFun zero ⟨l, hl⟩) ((span_indepRows A).ge (subset_span ⟨k, rfl⟩))
  let M := fromRows B ((1 : Matrix _ _ ℚ).submatrix j id)
  have value (y) : M *ᵥ y = Sum.elim (B *ᵥ y) (y ∘ j) :=
    (fromRows_mulVec ..).trans (congrArg _ (funext fun l => congrFun (one_mulVec y) (j l)))
  have injective : M.mulVec.Injective := (injective_iff_map_eq_zero M.mulVecLin).2 fun y zero =>
    have zero := (value y).symm.trans zero
    inj y (ker y (funext fun k => congrFun zero (.inl k))) (funext fun l => congrFun zero (.inr l))
  have unit : IsUnit (Mᵀ * M).det := (PosDef.conjTranspose_mul_self M injective).isUnit_det
  have hM : Ht m M := (HtOn.union hA (Ht.one (μ := Fin D))).mono <| by
    rintro _ ⟨k | l, k', rfl⟩
    exacts [.inl ⟨k, k', rfl⟩, .inr ⟨j l, k', rfl⟩]
  have few : Fintype.card (indepRows ℚ A) ≤ D := by simpa using (card_indepRows (K := ℚ) A).trans_le (finrank_le _)
  have rows : Fintype.card (indepRows ℚ A ⊕ Fin r) ≤ 2 ^ (D + 1) := by
    have := D.lt_two_pow_self
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨((Mᵀ * M)⁻¹ * Mᵀ).toCols₂, ?_, fun y solution => ?_⟩
  · refine (((hM.transpose.mul_of_le hM rows).inv.mul hM.transpose).sub fun k l => ⟨k, .inr l, rfl⟩).mono ?_
    rw [Fintype.card_fin]
    exact le_of_eq (by rw [kerHt]; ring)
  · have left : ((Mᵀ * M)⁻¹ * Mᵀ) *ᵥ M *ᵥ y = y := by
      rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ unit, one_mulVec]
    rwa [value, show B *ᵥ y = 0 from funext fun k => congrFun solution k, ← fromCols_toCols (_ * Mᵀ),
      fromCols_mulVec_sumElim, mulVec_zero, zero_add] at left

private theorem exists_unit_solution {T : Matrix (Fin r) (Fin D) ℚ} (regular : (T.submatrix id j).det ≠ 0)
    (solves : ∀ i, A *ᵥ T i = 0) (l) : ∃ y, A *ᵥ y = 0 ∧ y ∘ j = Pi.single l 1 := by
  refine ⟨(Pi.single l 1 ᵥ* (T.submatrix id j)⁻¹) ᵥ* T, by simp [vecMul_eq_sum, mulVec_sum, mulVec_smul, solves], ?_⟩
  change _ ᵥ* T.submatrix id j = _
  rw [inv_vecMul_cancel _ regular.isUnit]

end

/-- Let `Z` be the group of the integer solutions of `A x = 0`. The solutions are determined by their pivot coordinates,
through a left inverse `C`; the denominator of `C` bounds the pivots. -/
theorem ZNear.abs_zBasis_le_of_ker {μ : Type} [Fintype μ] [Enumeration μ] {A : Matrix μ (Fin (QCoord.dim V)) ℚ} {m : ℕ}
    (h : ZNear a X Z) (hZ : Z.FG) (hA : Ht m A)
    (mem : ∀ x, x ∈ Z ↔ (∀ k, ∃ z : ℤ, qcoord x k = z) ∧ A *ᵥ qcoord x = 0) (i k) :
    |qcoord (zBasis X i) k| ≤ 2 ^ (a + 2 * kerHt (QCoord.dim V) m + QCoord.dim V) := by
  classical
  have fg := h.fg hZ
  have den := zDen_pos fg
  obtain ⟨d, pos, le, XZ, ZX⟩ := h
  obtain ⟨hnf, rows⟩ := hnfBasis_spec (finrank_zInt fg)
  obtain ⟨j, regular, pivots⟩ := hnf.exists_pivots
  have rank : Module.finrank ℤ X ≤ QCoord.dim V := finrank_le_qdim X
  set T := hnfBasis (Module.finrank ℤ X) (zInt (zDen X) X)
  have basis (i k) : qcoord (zBasis X i) k = T i k / zDen X := by
    rw [← mul_qcoord_zBasis fg, mul_div_cancel_left₀ _ (mod_cast den.ne')]
  have solves (i) : A *ᵥ qcoord (zBasis X i) = 0 := by
    have multiple := ((mem _).1 (XZ _ ((isBasis_zBasis fg).mem i))).2
    rwa [map_nsmul, mulVec_smul, smul_eq_zero_iff_right pos.ne'] at multiple
  have scaled {y : Fin _ → ℤ} (hy : A *ᵥ ratV y = 0) : ((d * zDen X : ℕ) : ℤ) • y ∈ rowSpan T := by
    rw [rows, zInt, mem_comap]
    convert ZX (qcoord.symm (ratV y)) ((mem _).2 ⟨fun k => ⟨y k, by simp [ratV]⟩, by simpa using hy⟩) using 1
    rw [zDiv_apply, ← map_nsmul]
    refine congrArg _ (funext fun k => ?_)
    simp [field]
  have inj (y) (solution : A *ᵥ y = 0) (zero : y ∘ j = 0) : y = 0 := by
    obtain ⟨⟨c, hc⟩, integer⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) y
    choose z e using integer
    have multiple : ratV z = c • y := funext e
    obtain ⟨u, hu⟩ := Matrix.mem_span_row.1 (scaled (y := z) (by rw [multiple, mulVec_smul, solution, smul_zero]))
    obtain rfl : u = 0 := eq_zero_of_vecMul_eq_zero regular (funext fun l => by
      have : (z (j l) : ℚ) = 0 := (e _).trans (smul_eq_zero_of_right _ (congrFun zero l))
      exact (congrFun hu (j l)).trans (mul_eq_zero_of_right _ (mod_cast this)))
    obtain rfl : z = 0 := (smul_eq_zero_iff_right (by positivity)).1 (hu.symm.trans (zero_vecMul T))
    exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hc)).1 (multiple.symm.trans (funext fun _ => Int.cast_zero))
  obtain ⟨C, hC, left⟩ := exists_leftInverse hA rank inj
  generalize kerHt (QCoord.dim V) m = K at *
  obtain ⟨δ, δpos, δle, entries⟩ := ht_rat.1 hC
  have pivot (l) : |qcoord (zBasis X i) (j l)| ≤ 2 ^ (a + K) := by
    have bound := pivots ((d * zDen X : ℕ) * δ) (by positivity) (fun l => ?_) i l
    · rw [basis, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity), pow_add, mul_right_comm]
      exact_mod_cast bound.trans (by rw [abs_of_nonneg (by positivity)]; push_cast; gcongr <;> norm_cast)
    obtain ⟨y, solution, unit⟩ := exists_unit_solution (T := T.map (Int.castRingHom ℚ)) (j := j)
      (((Int.castRingHom ℚ).map_det _).symm.trans_ne (Int.cast_ne_zero.2 regular)) (fun i => by
        rw [show T.map (Int.castRingHom ℚ) i = (zDen X : ℚ) • qcoord (zBasis X i) from funext fun k => by
          simp [basis, mul_div_cancel₀, den.ne'], mulVec_smul, solves, smul_zero]) l
    have column (k) : y k = C k l := by rw [← left y solution, unit, mulVec_single_one, col_apply]
    choose z hz using fun k => (entries k l).1
    have multiple : ratV z = (δ : ℚ) • y := funext fun k => by simp [ratV, column, hz]
    refine ⟨_, scaled (y := z) (by rw [multiple, mulVec_smul, solution, smul_zero]), funext fun l' => ?_⟩
    have : (z (j l') : ℚ) = δ * Pi.single (M := fun _ => ℚ) l 1 l' := unit ▸ congrFun multiple (j l')
    refine Int.cast_injective (α := ℚ) ?_
    simp [this, Pi.single_apply]
  rw [← left _ (solves i), mulVec, dotProduct]
  refine (abs_sum_le_two_pow (m := K + (a + K)) rank fun l => (abs_mul ..).trans_le ?_).trans_eq (by ring)
  exact (mul_le_mul (entries k l).2 (pivot l) (abs_nonneg _) (by positivity)).trans_eq (pow_add ..).symm

end Height

variable {Γ : Ctx} {a : Γ.ι → ℕ}

/-- Groups near the group of all vectors with integer coordinates are small. -/
theorem Small.znear_whole {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)]
    [∀ i, Enc (V i)] [PCoord V] {Z : ∀ i, Submodule ℤ (V i)} (h0 : Poly Γ fun i => (0 : V i)) (ha : PBd Γ a)
    (fg : ∀ i, (Z i).FG) (int : ∀ i, ∀ x ∈ Z i, ∀ j, ∃ z : ℤ, qcoord x j = z) (whole : ∀ i z, zDiv (V i) 1 z ∈ Z i) :
    Small Γ (fun i => Submodule ℤ (V i)) fun i X => ZNear (a i) X (Z i) :=
  (Small.basis h0 (.qdim h0) ha).mono fun i _ h => ⟨h.fg (fg i), h.coordHt (fg i) (int i) (whole i)⟩

end QL
