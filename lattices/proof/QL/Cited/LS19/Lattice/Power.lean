/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.LS19.Lattice.Short
public import QL.Algo.Lattice.Rat.Reduce
public import QL.Cited.LS19.Order.Modules
import QL.Algo.Lattice.Routines
import QL.Cited.LS19.Lattice.Cyclic
import QL.LinAlg.Matrix.Inverse

/-! # Reduced bases, products and powers of invertible lattices (LS19) -/

public section

namespace QL.LS

open Matrix Routines IdealLattice

/-! ## Reduced bases and short vectors in cosets (LS19, Section 5 and step (i) of Algorithm 6.2)

The lattice lies in a rational vector space with the inner product `B`. -/

section Nearest

variable {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (B : RatForm V)

/-- `b` is an LLL-reduced basis of the lattice `X`, which has full rank (LS19, Definition 5.1). -/
structure IsReducedBasis (X : Submodule ℤ V) (b : Fin n → V) : Prop extends IsBasis b X ℚ where
  full : Submodule.span ℚ (Set.range b) = ⊤
  lll : IsLLL (gramOn B b)

/-- The LLL algorithm, applied to the basis `e`. -/
@[expose] noncomputable def reduceBasis (e : Fin n → V) (i : Fin n) : V := latticePoint e (lllRat (gramOn B e) i)

/-- The element of the coset of `c` that the nearest plane algorithm finds with the basis `b`. -/
@[expose] noncomputable def nearestIn (b : Fin n → V) (c : V) : V :=
  c - latticePoint b (nearestPlane (gramOn B b) (B.coords b c))

variable {B} {X : Submodule ℤ V} {b e : Fin n → V} {c x : V}

theorem _root_.QL.IsInner.isReducedBasis (hB : IsInner B) (indep : LinearIndependent ℚ e)
    (full : Submodule.span ℚ (Set.range e) = ⊤) :
    IsReducedBasis B (Submodule.span ℤ (Set.range e)) (reduceBasis B e) := by
  obtain ⟨unit, lll⟩ := lllRat_spec (hB.posDef indep)
  have unit_rat := (det_map_ringHom (Int.castRingHom ℚ) (lllRat (gramOn B e))).symm ▸ unit.map (Int.castRingHom ℚ)
  have rows : reduceBasis B e = fun i => ∑ j, (lllRat (gramOn B e)).map (Int.cast : ℤ → ℚ) i j • e j :=
    funext fun i => latticePoint_eq_sum_cast ℚ e _
  refine ⟨⟨?_, Matrix.span_comb_of_isUnit unit e⟩, ?_, ?_⟩ <;> rw [rows]
  exacts [Matrix.linearIndependent_comb_of_isUnit unit_rat indep, (Matrix.span_comb_of_isUnit unit_rat e).trans full,
    gramOn_comb B e _ ▸ (rowsGram_eq (gramOn B e) _ ▸ lll :)]

theorem nearestIn_sub_mem (B : RatForm V) (b : Fin n → V) (c : V) :
    nearestIn B b c - c ∈ Submodule.span ℤ (Set.range b) := by
  rw [nearestIn, sub_sub_cancel_left, neg_mem_iff]
  exact mem_span_iff_latticePoint.2 ⟨_, rfl⟩

namespace IsReducedBasis

variable (hB : IsInner B) (h : IsReducedBasis B X b)
include hB h

private theorem posDef : (gramOn B b).PosDef := hB.posDef h.indep

theorem sum_coords (c : V) : ∑ i, B.coords b c i • b i = c :=
  LinearMap.BilinForm.sum_coords (h.posDef hB).isUnit_det (h.full.ge trivial)

private theorem quad_sub (z : Fin n → ℤ) :
    quad (gramOn B b) (fun j => B.coords b c j - z j) = B (c - latticePoint b z) (c - latticePoint b z) := by
  simp only [quad_gramOn, sub_smul, Finset.sum_sub_distrib, h.sum_coords hB, latticePoint_eq_sum_cast ℚ]

/-- LS19, Algorithm 6.2, step (i): `⟨y, y⟩ ≤ (2 ^ n - 1) ⟨x, x⟩` for all `x` in the coset. -/
theorem nearestIn_le (hn : 0 < n) (hx : x - c ∈ X) :
    B (nearestIn B b c) (nearestIn B b c) ≤ (2 ^ n - 1) * B x x := by
  obtain ⟨z, hz⟩ := mem_span_iff_latticePoint.1 (h.spannedLattice_eq.ge (X.neg_mem hx))
  have one_le : (1 : ℚ) ≤ 2 ^ n - 1 := by
    have : (2 : ℚ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hn
    linarith
  have drop (i : Fin n) : ∑ j ∈ Finset.Iic i, gsSq (gramOn B b) j ≤ (2 ^ n - 1) * gsSq (gramOn B b) i := by
    refine (h.lll.sum_gsSq_le (h.posDef hB) i).trans ?_
    gcongr
    exacts [(gsSq_pos (h.posDef hB) i).le, one_le_two, i.2]
  have := nearestPlane_le_mul (h.posDef hB) one_le drop (B.coords b c) z
  rwa [h.quad_sub hB, h.quad_sub hB, hz, neg_sub, sub_sub_cancel] at this

variable {D : ℤ} (hD : D ≠ 0) (long : ∀ x ∈ X, x ≠ 0 → 1 ≤ B x x)
  (dual : ∀ y, (∀ x ∈ X, ∃ z : ℤ, B x y = z) → D • y ∈ X)
include hD long dual

/-- The last vector `y` of the dual basis has the length `1 / |b*|`, and `D y` is a nonzero vector of the lattice. -/
private theorem gsSq_le_of_last {k : Fin n} (last : ∀ j, j ≤ k) : gsSq (gramOn B b) k ≤ D ^ 2 := by
  set t := (gramOn B b)⁻¹ *ᵥ Pi.single k 1
  have solves : gramOn B b *ᵥ t = Pi.single k 1 := by
    rw [mulVec_inv_cancel _ (h.posDef hB).isUnit_det]
  have reciprocal : gsSq (gramOn B b) k * t k = 1 := by
    have := gsDual_mulVec (h.posDef hB).isSymm (gsSq_ne_zero (h.posDef hB)) t k
    rw [solves, gsDual_eq_of_zero _ fun j lt => Pi.single_eq_of_ne lt.ne _,
      gsCenter_eq_zero fun j lt => absurd (last j) lt.not_ge] at this
    simpa using this.symm
  have norm : B (∑ i, t i • b i) (∑ i, t i • b i) = t k := by
    rw [← sesq_gramOn, bilin_apply, solves, dotProduct_single_one]
  have mem : D • ∑ i, t i • b i ∈ X := by
    refine dual _ fun x hx => ?_
    obtain ⟨z, rfl⟩ := mem_span_iff_latticePoint.1 (h.spannedLattice_eq ▸ hx)
    refine ⟨z k, ?_⟩
    rw [latticePoint_eq_sum_cast ℚ, ← sesq_gramOn, bilin_apply, solves, dotProduct_single_one]
  have scaled : B (D • ∑ i, t i • b i) (D • ∑ i, t i • b i) = D ^ 2 * t k := by
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, norm, zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, sq]
  have pos := gsSq_pos (h.posDef hB) k
  have one_le : 1 ≤ D ^ 2 * t k := by
    refine scaled ▸ long _ mem fun vanish => ?_
    rw [vanish, map_zero, eq_comm, mul_eq_zero, pow_eq_zero_iff two_ne_zero, Int.cast_eq_zero] at scaled
    simp [scaled.resolve_left hD] at reciprocal
  calc gsSq (gramOn B b) k ≤ gsSq (gramOn B b) k * (D ^ 2 * t k) := le_mul_of_one_le_right pos.le one_le
    _ = D ^ 2 := by rw [mul_left_comm, reciprocal, mul_one]

/-- Compare LS19, Proposition 5.5 (i); here `D` times the dual lattice lies in the lattice. -/
theorem sum_gsSq_le : ∑ i, gsSq (gramOn B b) i ≤ 2 ^ n * D ^ 2 := by
  obtain _ | n := n
  · simp [sq_nonneg]
  have pos := gsSq_pos (h.posDef hB) (Fin.last n)
  calc ∑ i, gsSq (gramOn B b) i = ∑ i ∈ Finset.Iic (Fin.last n), gsSq (gramOn B b) i := by
        rw [← Fin.top_eq_last, Finset.Iic_top]
    _ ≤ (2 ^ (Fin.last n + 1 : ℕ) - 1) * gsSq (gramOn B b) (Fin.last n) :=
        h.lll.sum_gsSq_le (h.posDef hB) _
    _ ≤ 2 ^ (n + 1) * D ^ 2 := by
        gcongr
        · simp
        · exact h.gsSq_le_of_last hB hD long dual Fin.le_last

/-- Compare LS19, Proposition 5.5 (ii). -/
theorem basis_le (i) : B (b i) (b i) ≤ 2 ^ n * D ^ 2 :=
  (diag_le_sum_gsSq (h.posDef hB) h.lll.size i).trans (h.sum_gsSq_le hB hD long dual)

end IsReducedBasis

/-! ### Polynomial time -/

theorem poly_gramOn {Γ : Ctx} {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, Enc (V i)]
    {n : Γ.ι → ℕ} {B : ∀ i, V i →ₗ[ℚ] V i →ₗ[ℚ] ℚ} {b : ∀ i, Fin (n i) → V i}
    (hB : Poly (Γ.all fun i => V i × V i) fun p => B p.1 p.2.1.1 p.2.1.2) (hb : Poly Γ b) :
    Poly Γ fun i => gramOn (B i) (b i) := by
  have hn := hb.enum_of_fun
  refine .matrix_ext hn hn ?_
  simp only [gramOn_apply]
  poly

end Nearest

/-! ## Invertible lattices -/

section
variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]

/-- The output of `reduced`. -/
@[expose]
noncomputable def reducedBasis (L : IdealLattice K) : Fin (rank K) → K := reduceBasis L.form (fracBasis L.ideal)

namespace IdealLattice

/-- `b` is an LLL-reduced basis of the lattice `L`. -/
abbrev IsReducedBasis (L : IdealLattice K) (b : Fin (rank K) → K) : Prop := LS.IsReducedBasis L.form (grp L.ideal) b

variable {L : IdealLattice K} {x y c : K} {𝔞 : Ideal (order K)} {X : Submodule (order K) K}

namespace Invertible

variable (hL : L.Invertible)
include hL

theorem isInner : IsInner L.form := ⟨hL.inner_comm, fun _ => hL.inner_self_pos⟩

@[poly_side] theorem full : Full L.ideal :=
  have ⟨d, pos, mem⟩ := hL.exists_nsmul_mem 1
  full_one.of_nsmul_mem hL.fg pos.ne' fun a ha => by
    simpa [Subring.smul_def, mul_comm] using L.ideal.smul_mem ⟨a, mem_one_iff.1 ha⟩ mem

theorem posDef_gram (hX : Full X) : (gramOn L.form (fracBasis X)).PosDef :=
  hL.isInner.posDef linearIndependent_rankBasis_dim

private theorem isReducedBasis_reduceBasis (hX : Full X) :
    LS.IsReducedBasis L.form (grp X) (reduceBasis L.form (fracBasis X)) :=
  span_rankBasis_dim (X := grp X) (fg_grp hX.fg) ▸
    hL.isInner.isReducedBasis linearIndependent_rankBasis_dim span_rat_rankBasis

theorem reducedBasis_spec : L.IsReducedBasis (reducedBasis L) := hL.isReducedBasis_reduceBasis hL.full

theorem reducedBasis_sub (finite : 𝔞.cardQuot ≠ 0) : (L.sub 𝔞).IsReducedBasis (reducedBasis (L.sub 𝔞)) :=
  hL.isReducedBasis_reduceBasis (hL.full.smul finite)

/-- LS19, Algorithm 6.2 (i). -/
theorem inner_nearestIn_le {b : Fin (rank K) → K} (hb : (L.sub 𝔞).IsReducedBasis b) (hx : x - c ∈ 𝔞 • L.ideal) :
    L.inner (nearestIn L.form b c) (nearestIn L.form b c) ≤ (2 ^ rank K - 1) * L.inner x x := by
  rcases (rank K).eq_zero_or_pos with zero | pos
  · have : Subsingleton K := Module.finrank_zero_iff.1 (finrank_rat.trans zero)
    simp [Subsingleton.elim (nearestIn L.form b c) 0, Subsingleton.elim x 0, inner]
  · exact LS.IsReducedBasis.nearestIn_le (B := L.form) hL.isInner hb pos hx

/-- LS19, proof of Proposition 6.3: the vector of step (i) is the only one in its coset of squared length at most
`n`. -/
theorem eq_of_inner_le (long : L.Long 𝔞) {z : K} (mem : z - y ∈ 𝔞 • L.ideal) (short : L.inner z z ≤ rank K)
    (near : L.inner y y ≤ (2 ^ rank K - 1) * L.inner z z) : z = y := by
  by_contra ne
  have rank_pos : (0 : ℝ) < rank K := by
    have : Nontrivial K := ⟨_, _, ne⟩
    exact_mod_cast finrank_rat (K := K) ▸ Module.finrank_pos
  have square : (√2 ^ rank K) ^ 2 = (2 : ℝ) ^ rank K := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
  have hz : (L.inner z z : ℝ) ≤ rank K := mod_cast short
  have hy : (L.inner y y : ℝ) ≤ (2 ^ rank K - 1) * rank K := by
    have factor_nonneg : (0 : ℚ) ≤ 2 ^ rank K - 1 := sub_nonneg.2 (one_le_pow₀ one_le_two)
    exact_mod_cast near.trans (mul_le_mul_of_nonneg_left short factor_nonneg)
  have cross : |(L.inner z y : ℝ)| ≤ √2 ^ rank K * rank K := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc (L.inner z y : ℝ) ^ 2 ≤ L.inner z z * L.inner y y := mod_cast hL.inner_sq_le z y
      _ ≤ rank K * ((2 ^ rank K - 1) * rank K) := by gcongr
      _ ≤ (√2 ^ rank K * rank K) ^ 2 := by
          rw [mul_pow, square]
          nlinarith
  have expand : L.inner (z - y) (z - y) = L.inner z z - 2 * L.inner z y + L.inner y y := by
    simp only [← form_apply, map_sub, LinearMap.sub_apply]
    rw [form_apply L y z, hL.inner_comm y z, form_apply L z y]
    ring
  have := long _ mem (sub_ne_zero.2 ne)
  rw [expand, add_sq, square] at this
  push_cast at this
  linarith [(abs_le.1 cross).1]

/-- Compare LS19, Proposition 5.5 (ii). -/
theorem inner_basis_le {b : Fin (rank K) → K} (hb : L.IsReducedBasis b) (i) :
    L.inner (b i) (b i) ≤ 2 ^ rank K * disc (tab (basisZ K)) ^ 2 :=
  hb.basis_le hL.isInner disc_ne_zero (fun _ => hL.one_le_inner_self) (fun _ => hL.disc_smul_mem) i

/-- The length of a combination of the basis vectors with coefficients of absolute value at most `N`. -/
theorem inner_sum_le {b : Fin (rank K) → K} (hb : L.IsReducedBasis b) {z : Fin (rank K) → ℤ} {N : ℕ}
    (hz : ∀ i, |z i| ≤ N) : L.inner (∑ i, z i • b i) (∑ i, z i • b i) ≤
      (rank K * N) ^ 2 * (2 ^ rank K * disc (tab (basisZ K)) ^ 2) := by
  have entry (i j) : |L.inner (b i) (b j)| ≤ 2 ^ rank K * disc (tab (basisZ K)) ^ 2 := by
    refine abs_le_of_sq_le_sq ((hL.inner_sq_le ..).trans ?_) (by positivity)
    rw [sq]
    exact mul_le_mul (hL.inner_basis_le hb i) (hL.inner_basis_le hb j) (hL.inner_self_nonneg _) (by positivity)
  have term (i j) : (z i : ℚ) * (z j * L.inner (b i) (b j)) ≤ N * (N * (2 ^ rank K * disc (tab (basisZ K)) ^ 2)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
    exacts [mod_cast hz i, mod_cast hz j, entry i j]
  calc L.inner (∑ i, z i • b i) (∑ i, z i • b i) = ∑ j, ∑ i, (z i : ℚ) * (z j * L.inner (b i) (b j)) := by
        simp only [← form_apply, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
        simp only [zsmul_eq_mul, Finset.mul_sum, mul_left_comm]
    _ ≤ ∑ _ : Fin (rank K), ∑ _ : Fin (rank K), N * (N * (2 ^ rank K * disc (tab (basisZ K)) ^ 2) : ℚ) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => term i j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Invertible

end IdealLattice

/-- The LLL algorithm ends with its basis if the form is positive definite. -/
theorem sure_reduced {S : Interface} {ans : AllowedAnswers S} {L : IdealLattice K}
    (pos : (gramOn L.form (fracBasis L.ideal)).PosDef) :
    (reduced L).Sure ans (· = reducedBasis L) :=
  .step_bind (.step_bind ((sure_lllText pos).bind fun _ reduces => .step (reduces ▸ rfl)))

theorem sure_nearShortest {S : Interface} {ans : AllowedAnswers S} (L : IdealLattice K) (b : Fin (rank K) → K) (c : K) :
    (nearShortest L b c).Sure ans (· = nearestIn L.form b c) :=
  .step_bind (.step_bind (sure_planeText.bind fun _ found => .step (found ▸ rfl)))

/-- LS19, Proposition 6.3. -/
theorem sure_shortIn {S : Interface} {ans : AllowedAnswers S} {L : IdealLattice K} {𝔞 : Ideal (order K)}
    (hL : L.Invertible) (finite : 𝔞.cardQuot ≠ 0) (c : K) : (shortIn L 𝔞 c).Sure ans fun o =>
      (∀ y ∈ o, y - c ∈ 𝔞 • L.ideal ∧ L.inner y y = rank K) ∧
        (L.Long 𝔞 → ∀ y, y - c ∈ 𝔞 • L.ideal → L.inner y y = rank K → o = some y) := by
  have reduced := hL.reducedBasis_sub finite
  have mem := reduced.spannedLattice_eq.le (nearestIn_sub_mem L.form _ c)
  refine (sure_reduced (L := L.sub 𝔞) (hL.posDef_gram (hL.full.smul finite))).bind ?_
  rintro _ rfl
  refine (sure_nearShortest L _ c).bind ?_
  rintro _ rfl
  refine .step_bind (.step ⟨fun y hy => ?_, fun long y hy norm => ?_⟩)
  · obtain ⟨norm, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hy
    exact ⟨mem, norm⟩
  · have found : y = nearestIn L.form (reducedBasis (L.sub 𝔞)) c := hL.eq_of_inner_le long
      (by simpa using Submodule.sub_mem _ hy mem) norm.le (hL.inner_nearestIn_le reduced hy)
    rw [← found, ite_eq_left norm]

end

/-! ## Products and powers of invertible lattices (LS19, Theorem 13.1) -/

variable [Routines] {S : Interface} {ans : AllowedAnswers S} {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K]
  [CMOrder K] {L : IdealLattice K}

/-! ### The element `e₂` -/

/-- The element `e₂` of the lattice `L`, given by the reduced basis that the algorithms choose. -/
@[expose] noncomputable def realizerOf (L : IdealLattice K) : K := Pointed.realizer ⟨L, reducedBasis L, ![]⟩

/-- The routine finds a generator modulo `𝔞`, since there is one (LS19, Corollary 10.4). -/
theorem generates_generator {𝔞 : Ideal (order K)} (hL : L.Invertible) (finite : 𝔞.cardQuot ≠ 0) :
    Generates 𝔞 L.ideal ((generator 𝔞 L.ideal).getD 0) := by
  obtain ⟨sound, complete⟩ := generator_spec hL.fg finite
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 (complete (hL.exists_generates finite))
  simpa [he] using sound e he

theorem generates_realizerOf (hL : L.Invertible) : Generates (.span {2}) L.ideal (realizerOf L) :=
  (generates_generator hL cardQuot_span_two_ne_zero).of_sub_mem (represent_spec ..)

theorem isUnit_realizerOf (hL : L.Invertible) : IsUnit (realizerOf L) :=
  (generates_realizerOf hL).isUnit hL (good_span_natCast (m := 2) one_lt_two)

/-- The lattice `L_(I,w)` as which `L` is realized (LS17, Algorithm 15.1 (i)). -/
@[expose] noncomputable def realized (L : IdealLattice K) : IdealLattice K := L.scale (Ring.inverse (realizerOf L))

theorem invertible_realized (hL : L.Invertible) : (realized L).Invertible := hL.scale (isUnit_realizerOf hL).ringInverse

theorem mul_inverse_mem_realized {x : K} (hx : x ∈ L.ideal) : x * Ring.inverse (realizerOf L) ∈ (realized L).ideal :=
  mem_smul_iff.2 ⟨x, hx, mul_comm ..⟩

/-! ### Products -/

variable {m : ℕ} {𝔞 : Fin m → Ideal (order K)} {P Q : Pointed K m} {d : Fin m → K}

/-- An invertible lattice with the chosen basis and some of its vectors. -/
structure Pointed.Valid (P : Pointed K m) : Prop where
  invertible : P.lattice.Invertible
  basis : P.basis = reducedBasis P.lattice
  mem : ∀ i, P.point i ∈ P.lattice.ideal

/-- The result of `Pointed.realize`. -/
@[expose] noncomputable def Pointed.realization (P : Pointed K m) : IdealLattice K × (Fin m → K) :=
  (realized P.lattice, fun i => P.point i * Ring.inverse (realizerOf P.lattice))

/-- The result of `tensor`. -/
@[expose] noncomputable def Pointed.product (𝔞 : Fin m → Ideal (order K)) (P Q : Pointed K m) : Pointed K m :=
  let L := realized P.lattice * realized Q.lattice
  ⟨L, reducedBasis L, fun i => represent (reducedBasis L) (𝔞 i • L.ideal)
    (P.point i * Ring.inverse (realizerOf P.lattice) * (Q.point i * Ring.inverse (realizerOf Q.lattice)))⟩

theorem Pointed.Valid.realizer_eq (hP : P.Valid) : P.realizer = realizerOf P.lattice := by
  rw [realizerOf, ← hP.basis]
  rfl

theorem Pointed.Valid.sure_realize (hP : P.Valid) : (P.realize (S := S)).Sure ans (· = P.realization) := by
  unfold Pointed.realize
  rw [hP.realizer_eq]
  exact .step_bind (.step_bind (.step rfl))

theorem sure_tensor (hP : P.Valid) (hQ : Q.Valid) :
    (tensor 𝔞 P.realization Q.realization).Sure ans (· = P.product 𝔞 Q) := by
  have product := (invertible_realized hP.invertible).mul (invertible_realized hQ.invertible)
  refine .step_bind ((sure_reduced (product.posDef_gram product.full)).bind ?_)
  rintro _ rfl
  exact .step_bind (.pure rfl)

theorem Pointed.product_point_sub_mem (𝔞 : Fin m → Ideal (order K)) (P Q : Pointed K m) (i) :
    (P.product 𝔞 Q).point i -
      P.point i * Ring.inverse (realizerOf P.lattice) * (Q.point i * Ring.inverse (realizerOf Q.lattice)) ∈
      𝔞 i • ((realized P.lattice).ideal * (realized Q.lattice).ideal) :=
  represent_spec ..

theorem Pointed.Valid.product (hP : P.Valid) (hQ : Q.Valid) : (P.product 𝔞 Q).Valid := by
  refine ⟨(invertible_realized hP.invertible).mul (invertible_realized hQ.invertible), rfl, fun i => ?_⟩
  have mem := Submodule.mul_mem_mul (mul_inverse_mem_realized (hP.mem i)) (mul_inverse_mem_realized (hQ.mem i))
  simpa using! Submodule.add_mem _ (Submodule.smul_le_right (P.product_point_sub_mem 𝔞 Q i)) mem

/-! ### Powers -/

/-- `P` is the image of `L ^ k` and of the classes of `d_i ^ k` modulo `𝔞_i` under multiplication by the unit `u`. -/
structure IsPowerBy (𝔞 : Fin m → Ideal (order K)) (L : IdealLattice K) (d : Fin m → K) (k : ℕ) (u : K)
    (P : Pointed K m) : Prop where
  isUnit : IsUnit u
  lattice : P.lattice = (L ^ k).scale u
  basis : P.basis = reducedBasis P.lattice
  point : ∀ i, P.point i - u * d i ^ k ∈ 𝔞 i • P.lattice.ideal

/-- The exponent and the unit that belong to the product of `(L ^ j).scale u` and `(L ^ k).scale v`. -/
@[expose] noncomputable def scaleProduct (L : IdealLattice K) (s t : ℕ × K) : ℕ × K :=
  (s.1 + t.1, Ring.inverse (realizerOf ((L ^ s.1).scale s.2)) * s.2 *
    (Ring.inverse (realizerOf ((L ^ t.1).scale t.2)) * t.2))

/-- The exponent and the unit after the binary digits `u` that follow the leading one. -/
@[expose] noncomputable def scaleAfter (L : IdealLattice K) (u : List Bool) : ℕ × K :=
  u.foldl (fun s bit => if bit then scaleProduct L (scaleProduct L s s) (1, 1) else scaleProduct L s s) (1, 1)

/-- The unit by which `L ^ k` is mapped to the lattice that `power` computes. It is never computed. -/
@[expose] noncomputable def powerScale (L : IdealLattice K) (k : ℕ) : K := (scaleAfter L k.bits.reverse.tail).2

/-- `P` represents `L ^ k`, and `d_i ^ k` modulo `𝔞_i`. -/
abbrev IsPower (𝔞 : Fin m → Ideal (order K)) (L : IdealLattice K) (d : Fin m → K) (k : ℕ) : Pointed K m → Prop :=
  IsPowerBy 𝔞 L d k (powerScale L k)

namespace IsPowerBy

variable {j k : ℕ} {u v : K}

omit [Routines] in
theorem invertible (h : IsPowerBy 𝔞 L d k u P) (hL : L.Invertible) : P.lattice.Invertible :=
  h.lattice ▸ (hL.pow k).scale h.isUnit

omit [Routines] in
theorem valid (h : IsPowerBy 𝔞 L d k u P) (hL : L.Invertible) (hd : ∀ i, d i ∈ L.ideal) : P.Valid := by
  refine ⟨h.invertible hL, h.basis, fun i => ?_⟩
  have mem : u * d i ^ k ∈ P.lattice.ideal := h.lattice ▸ mem_smul_iff.2 ⟨_, Submodule.pow_mem_pow _ (hd i) k, rfl⟩
  simpa using Submodule.add_mem _ (Submodule.smul_le_right (h.point i)) mem

omit [Routines] in
/-- The vector number `i` generates modulo `𝔞_i` if `d_i` does. -/
theorem generates (h : IsPowerBy 𝔞 L d k u P) (i) (hd : Generates (𝔞 i) L.ideal (d i)) :
    Generates (𝔞 i) P.lattice.ideal (P.point i) :=
  (h.lattice ▸ generates_scale (L := L ^ k) (hd.pow k) u).of_sub_mem (h.point i)

private theorem realized (h : IsPowerBy 𝔞 L d k u P) :
    realized P.lattice = (L ^ k).scale (Ring.inverse (realizerOf P.lattice) * u) ∧ ∀ i,
      P.point i * Ring.inverse (realizerOf P.lattice) - Ring.inverse (realizerOf P.lattice) * u * d i ^ k ∈
        𝔞 i • (realized P.lattice).ideal := by
  refine ⟨by rw [← scale_scale, ← h.lattice, LS.realized], fun i => ?_⟩
  rw [mul_comm (P.point i), mul_assoc, ← mul_sub]
  exact mul_mem_smul_scale (h.point i) _

/-- LS19, Theorem 13.1 (ii), for two powers of one lattice. -/
theorem product (hL : L.Invertible) (hd : ∀ i, d i ∈ L.ideal) (hP : IsPowerBy 𝔞 L d j u P)
    (hQ : IsPowerBy 𝔞 L d k v Q) :
    IsPowerBy 𝔞 L d (scaleProduct L (j, u) (k, v)).1 (scaleProduct L (j, u) (k, v)).2 (P.product 𝔞 Q) := by
  obtain ⟨left_eq, left_mem⟩ := hP.realized
  obtain ⟨right_eq, right_mem⟩ := hQ.realized
  simp only [scaleProduct, ← hP.lattice, ← hQ.lattice]
  refine ⟨((isUnit_realizerOf (hP.invertible hL)).ringInverse.mul hP.isUnit).mul
    ((isUnit_realizerOf (hQ.invertible hL)).ringInverse.mul hQ.isUnit), ?_, rfl, fun i => ?_⟩
  · rw [pow_add, ← scale_mul_scale, ← left_eq, ← right_eq]
    rfl
  · have left := Submodule.mul_mem_mul (left_mem i) (mul_inverse_mem_realized ((hQ.valid hL hd).mem i))
    have power_mem : Ring.inverse (realizerOf P.lattice) * u * d i ^ j ∈ (LS.realized P.lattice).ideal :=
      left_eq ▸ mem_smul_iff.2 ⟨_, Submodule.pow_mem_pow _ (hd i) j, rfl⟩
    have right := Submodule.mul_mem_mul (right_mem i) power_mem
    rw [smul_mul_assoc] at left right
    rw [mul_comm (LS.realized Q.lattice).ideal] at right
    convert! Submodule.add_mem _ (P.product_point_sub_mem 𝔞 Q i) (Submodule.add_mem _ left right) using 1
    ring

end IsPowerBy

private theorem scaleAfter_fst (L : IdealLattice K) {k : ℕ} (hk : 0 < k) :
    (scaleAfter L k.bits.reverse.tail).1 = k := by
  induction k using Nat.binaryRec' with
  | zero => omega
  | bit bit k h ih =>
    rw [Nat.bits_append_bit _ _ h, List.reverse_cons]
    rcases k.eq_zero_or_pos with rfl | pos
    · simp [scaleAfter, h rfl]
    · have nonempty : k.bits.reverse ≠ [] := by
        simpa [← List.length_eq_zero_iff, Nat.size_eq_bits_len, Nat.size_eq_zero] using pos.ne'
      rw [List.tail_append_of_ne_nil nonempty, scaleAfter, List.foldl_concat, ← scaleAfter]
      cases bit <;> simp [scaleProduct, ih pos, Nat.bit, two_mul, -List.tail_reverse]

omit [Routines] in
theorem isPowerBy_start (𝔞 : Fin m → Ideal (order K)) (L : IdealLattice K) (d : Fin m → K) :
    IsPowerBy 𝔞 L d 1 1 ⟨L, reducedBasis L, d⟩ := ⟨isUnit_one, by simp, rfl, by simp⟩

/-- One round of `power`. -/
theorem sure_power_round (hP : P.Valid) (hQ : Q.Valid) (bit : Bool) :
    (do let Q ← .step [1919, 15, 3, 1] Q
        let q ← Q.realize
        let square ← tensor 𝔞 q q
        if bit then square.realize >>= (tensor 𝔞 · P.realization) else return square : Alg S (Pointed K m)).Sure ans
      (· = if bit then (Q.product 𝔞 Q).product 𝔞 P else Q.product 𝔞 Q) := by
  refine .step_bind (hQ.sure_realize.bind ?_)
  rintro _ rfl
  refine (sure_tensor hQ hQ).bind ?_
  rintro _ rfl
  cases bit
  · exact .pure rfl
  · refine (hQ.product hQ).sure_realize.bind ?_
    rintro _ rfl
    exact sure_tensor (hQ.product hQ) hP

/-- LS19, Theorem 13.1 (iii). -/
theorem sure_power (hL : L.Invertible) (hd : ∀ i, d i ∈ L.ideal) {k : ℕ} (hk : 0 < k) :
    (power 𝔞 L (reducedBasis L) d k).Sure ans (IsPower 𝔞 L d k) := by
  have start := isPowerBy_start 𝔞 L d
  refine .step_bind ((start.valid hL hd).sure_realize.bind ?_)
  rintro _ rfl
  refine .mono (.forEach (fun u => IsPowerBy 𝔞 L d (scaleAfter L u).1 (scaleAfter L u).2) start
    fun u bit _ Q _ hQ => ?_) fun Q hQ => by rwa [scaleAfter_fst L hk] at hQ
  refine (sure_power_round (start.valid hL hd) (hQ.valid hL hd) bit).mono ?_
  rintro _ rfl
  rw [scaleAfter, List.foldl_concat, ← scaleAfter]
  cases bit
  exacts [hQ.product hL hd hQ, (hQ.product hL hd hQ).product hL hd start]

end QL.LS
