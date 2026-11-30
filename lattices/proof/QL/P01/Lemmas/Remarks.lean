/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Lattices
import QL.Host.Device.Formats
import QL.P01.Claims.Lattices.Modules
public import QLStatement.P01.Lemmas.Forms.Embedding
public import QL.Lattice.Hermitian.Degree.Laws
import QL.P01.LongCircuits.Bridge
import QL.Lattice.Filtration.Polygon

/-! # Lemmas and claims of Sections 9.2 to 9.4 and of the Overview that speak of no program -/

public section

namespace QL.ModuleLattices

open Euclid Matrix

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X : Submodule ℤ F}

/-- PAPER. Definition 9.3, fifth item: among the nonzero sublattices `W` with `nd W = nd_min X` there is one that
contains all the others. -/
theorem exists_isDestab (h : IsDiscreteLattice X) (ne : X ≠ ⊥) : ∃ W, IsDestabilizing W X :=
  ⟨_, isDestabilizing_term_one h ne⟩

/-- PAPER. Definition 9.3, fourth item: `nd_min X` is the minimum of `nd` over the nonzero sublattices. -/
theorem exists_ndMin_eq (h : IsDiscreteLattice X) (ne : X ≠ ⊥) :
    ∃ W ≤ X, W ≠ ⊥ ∧ extendedMinNormalizedDet X = .ofReal (normalizedDet W) :=
  have ⟨W, densest⟩ := exists_isDestab h ne
  ⟨W, densest.1.1, densest.1.2.1, densest.ndMin_eq.symm⟩

omit [FiniteDimensional ℝ F] in
/-- PAPER. Definition 9.3, fifth item: the destabilizing sublattice equals `X` if and only if `X` is semistable. -/
theorem destab_eq_iff {W : Submodule ℤ F} (_h : IsDiscreteLattice X) (hW : IsDestabilizing W X) :
    W = X ↔ Euclid.Semistable X :=
  ⟨fun same => isDestabilizing_self_iff.1 (same ▸ hW), fun stable => hW.unique (isDestabilizing_self_iff.2 stable)⟩

/-- PAPER. P01 Overview, «Informal outline of the methods»: for a Euclidean lattice, where `deg = -log covol`, the slope
is `-log nd`, and the convex canonical polygon is the graph of `-p` for the least concave function `p` with
`p(rk W) ≥ deg W` for all primitive sublattices `W`. -/
theorem slope_and_polygon (h : IsDiscreteLattice X) :
    -Real.log (covolume X) / latticeRank X = -Real.log (normalizedDet X) ∧
    let p (x : ℝ) := -polygon X x
    ConcaveOn ℝ (Set.Icc 0 (latticeRank X : ℝ)) p ∧
      (∀ W, IsSaturated W X → -Real.log (covolume W) ≤ p (latticeRank W)) ∧
      ∀ u, ConcaveOn ℝ (Set.Icc 0 (latticeRank X : ℝ)) u →
        (∀ W, IsSaturated W X → -Real.log (covolume W) ≤ u (latticeRank W)) →
        ∀ x ∈ Set.Icc 0 (latticeRank X : ℝ), p x ≤ u x := by
  refine ⟨by rw [h.nd_eq_exp, Real.log_exp, neg_neg]; rfl, h.convexOn_polygon.neg,
    fun W hW => neg_le_neg (h.polygon_le hW.le), fun u concave above x hx => ?_⟩
  have all (W) (hW : W ≤ X) : -Real.log (covolume W) ≤ u (latticeRank W) :=
    (h.deg_le_satOf hW).trans (h.rk_satOf hW ▸ above _ (satOf X W).2)
  exact neg_le.1 (h.le_polygon concave.neg (fun W hW => neg_le.1 (all W hW)) hx)

/-- PAPER. P01 Overview, «Informal outline of the methods»: `p_U` is the least concave function with `p_U(rk W) ≥ deg W`
for all saturated submodules `W` of `U`. -/
theorem polygon_least {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι]
    (U : HermitianLattice E ι 𝕜) :
    ConcaveUpTo U.rank U.polygon ∧ (∀ W : U.Saturated, U.metric.degree W.1 ≤ U.polygon (QL.moduleRank W.1)) ∧
      ∀ u, ConcaveUpTo U.rank u → (∀ W : U.Saturated, U.metric.degree W.1 ≤ u (QL.moduleRank W.1)) → ∀ g ≤ U.rank,
        U.polygon g ≤ u g :=
  ⟨U.degree.concave_polygon, U.degree.deg_le_polygon, fun _ concave above _ => U.degree.polygon_le concave above⟩

omit [FiniteDimensional ℝ F] in
/-- PAPER. After Definition 9.3: `ζ = -1` in ring degree `1`. -/
theorem zeta_eq_neg {k : ℕ} {ζ : F ≃ₗᵢ[ℝ] F} (h : IsModLat 1 k X ζ) : ∀ x ∈ X, ζ x = -x := by
  simpa using h.pow_apply

end

/-- A group in `K^ι` that `ζ` maps into itself, as an `R`-module. -/
private def ringModule {a : ℕ} {ι : Type} (M : Submodule ℤ (ι → Negacyclic ℚ (2 ^ a)))
    (stable : ∀ z ∈ M, Negacyclic.zeta ℚ (2 ^ a) • z ∈ M) :
    Submodule (Negacyclic ℤ (2 ^ a)) (ι → Negacyclic ℚ (2 ^ a)) :=
  have same (z : ι → Negacyclic ℚ (2 ^ a)) : Negacyclic.zeta ℤ (2 ^ a) • z = Negacyclic.zeta ℚ (2 ^ a) • z := by
    ext1
    simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, Negacyclic.toRat]
  { M with smul_mem' c _ hz := Negacyclic.smul_mem_of_zeta (L := M) (fun z hz => same z ▸ stable z hz) c hz }

private theorem mem_fieldLat_ringModule {a : ℕ} {ι : Type} {M : Submodule ℤ (ι → Negacyclic ℚ (2 ^ a))} {stable} {x} :
    x ∈ Text.fieldLat (ringModule M stable) ↔ ∃ z ∈ M, ∀ p, x p = ((z p.1).coefficients p.2 : ℚ) :=
  ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, fun p => e ▸ rfl⟩, fun ⟨z, hz, e⟩ => ⟨z, hz, by ext p; exact (e p).symm⟩⟩

/-- PAPER. Two algorithms for ideals (P01 Overview, «Informal outline of the methods»): for `n = 2^(a+1) ≥ 2` the module
lattice `Λ` of a fractional ideal `I` of `K` is a lattice of rank two over `𝒪_(n/2)`, not of rank one. -/
theorem ideal_rank_two {a : ℕ} (I : Submodule ℤ (Unit → Negacyclic ℚ (2 ^ (a + 1)))) (fg : I.FG) (ne : I ≠ ⊥)
    (stable : ∀ z ∈ I, Negacyclic.zeta ℚ (2 ^ (a + 1)) • z ∈ I) :
    ∃ Λ, IsModLat (2 ^ (a + 1)) 1 Λ (zetaVec Unit _) ∧
      (∀ x, x ∈ Λ ↔ ∃ z ∈ I, ∀ p, x p = ((z p.1).coefficients p.2 : ℚ)) ∧
      ∃ (k δ : ℕ) (M : HermitianLattice (EN k) (Fin δ)) (φ : _),
        k = a ∧ IsLatticeOver (2 ^ (a + 1)) Λ (zetaVec Unit _) M φ ∧ M.rank = 2 :=
  have fg' : (ringModule I stable).FG := .of_restrictScalars ℤ fg
  have ne' : ringModule I stable ≠ ⊥ := fun zero => ne (eq_bot_iff.2 fun _ hz => zero.le hz)
  ⟨_, Text.isModLat_ideal fg' ne', fun _ => mem_fieldLat_ringModule, Text.exists_rk_ideal fg' ne'⟩

/-- PAPER. After Definition 9.3: the finitely generated `R`-modules `M ⊆ K^ℓ`. -/
theorem coefficientClaims (a l : ℕ) : CoefficientClaims a l where
  modules M fg stable :=
    have ⟨⟨k, module⟩, rational⟩ := Text.isModLat_fieldLat (M := ringModule M stable) (.of_restrictScalars ℤ fg)
    ⟨_, k, module, rational, fun _ => mem_fieldLat_ringModule⟩
  norm z := by
    rw [← (Text.norm_embedK z).2, EuclideanSpace.norm_eq]
    simp [Text.embedK, -Rat.norm_cast_real]

/-- PAPER. After Definition 9.3: `kn` is at most the bit length of `(Λ, ζ)`. -/
theorem rank_le_bits (Λ : ModuleLattice) : Λ.k * Λ.n ≤ (bitsOf (Λ.G, Λ.Z)).length :=
  Λ.rank.ge.trans (((Enumeration.card_fin Λ.r).ge.trans (card_lt_leafCount (δ := fun _ => Fin Λ.r → ℚ) Λ.G).le).trans
    ((Nat.le_add_right _ (leafCount Λ.Z)).trans (leafCount_le_length_bitsOf (Λ.G, Λ.Z))))

section Instances

open Sampler

variable {I : SamplingInstance} {Sg : Matrix (Fin I.D) (Fin I.D) ℝ} {c' : Fin I.D → ℝ}

/-- The operator `Σ` of Lemma 9.6 has the matrix `b⁻¹ S`. -/
private theorem operator_iff (valid : I.Valid) :
    (∀ x y, I.SR.bilin x y = I.bR.bilin (Sg *ᵥ x) y) ↔ Sg = I.bR⁻¹ * I.SR := by
  have symm_b := valid.posDef_b.isSymm
  have symm_S := valid.posDef_S.isSymm
  have product : (∀ x y, I.SR.bilin x y = I.bR.bilin (Sg *ᵥ x) y) ↔ I.SR = I.bR * Sg := by
    have swap (x y) : (I.SR.bilin x y = I.bR.bilin (Sg *ᵥ x) y) ↔ I.SR.bilin y x = (I.bR * Sg).bilin y x := by
      rw [symm_b.bilin_comm, symm_S.bilin_comm, bilin_apply, bilin_apply, bilin_apply, mulVec_mulVec]
    simp only [swap]
    exact ⟨fun h => ext fun i j => by simpa [bilin_apply] using h (Pi.single j 1) (Pi.single i 1),
      fun h _ _ => by rw [h]⟩
  have unit := valid.posDef_b.isUnit_det
  rw [product]
  exact ⟨fun h => by rw [h, nonsing_inv_mul_cancel_left _ _ unit],
    fun h => by rw [h, mul_nonsing_inv_cancel_left _ _ unit]⟩

/-- The point `c'` of Lemma 9.6 is `b⁻¹ c`. -/
private theorem point_iff (valid : I.Valid) : (∀ x, I.cR ⬝ᵥ x = I.bR.bilin c' x) ↔ c' = I.bR⁻¹ *ᵥ I.cR := by
  have product : (∀ x, I.cR ⬝ᵥ x = I.bR.bilin c' x) ↔ I.cR = I.bR *ᵥ c' := by
    simp only [valid.posDef_b.isSymm.bilin_comm c']
    simp only [bilin_apply, dotProduct_comm I.cR]
    exact ⟨fun h => funext fun i => by simpa using h (Pi.single i 1), fun h _ => by rw [h]⟩
  have unit := valid.posDef_b.isUnit_det
  rw [product]
  exact ⟨fun h => by rw [h, inv_mulVec_cancel _ unit],
    fun h => by rw [h, mulVec_inv_cancel _ unit]⟩

private theorem cast_inv (I : SamplingInstance) : matR (ratM I.b)⁻¹ = I.bR⁻¹ :=
  (inv_map_ringHom _ (ratM I.b)).symm

/-- PAPER. Lemma 9.6: the operator `Σ` with `S(x, y) = b(Σ x, y)` and the point `c' ∈ L ⊗ ℚ` with `c = b(c', ·)`. -/
theorem existsUnique_operator (valid : I.Valid) :
    (∃! Sg : Matrix (Fin I.D) (Fin I.D) ℝ, ∀ x y, I.SR.bilin x y = I.bR.bilin (Sg *ᵥ x) y) ∧
      ∃! c' : Fin I.D → ℚ, ∀ x, I.cR ⬝ᵥ x = I.bR.bilin (fun i => c' i) x := by
  simp only [operator_iff valid, point_iff valid, existsUnique_eq, true_and]
  have center : (fun i => (((ratM I.b)⁻¹ *ᵥ I.c) i : ℝ)) = I.bR⁻¹ *ᵥ I.cR :=
    cast_inv I ▸ castVec_mulVec (Rat.castHom ℝ) ..
  exact ⟨_, center, fun _ h => funext fun i => Rat.cast_injective (α := ℝ) (congrFun (h.trans center.symm) i)⟩

/-- PAPER. Lemma 9.6 (a): `Σ` is positive definite and symmetric with respect to `b`, it has a rational matrix, and
`(Σ, ε)` satisfies (Width). -/
theorem operator_wide (valid : I.Valid) (operator : ∀ x y, I.SR.bilin x y = I.bR.bilin (Sg *ᵥ x) y) :
    (∀ y ≠ 0, 0 < I.bR.bilin y (Sg *ᵥ y)) ∧ (∀ y y', I.bR.bilin y (Sg *ᵥ y') = I.bR.bilin (Sg *ᵥ y) y') ∧
      (∃ A : Matrix (Fin I.D) (Fin I.D) ℚ, Sg = matR A) ∧ WidthCond Sg I.eps := by
  have matrix : Sg = matR ((ratM I.b)⁻¹ * I.S) := by
    rw [(operator_iff valid).1 operator, matR, Matrix.map_mul, ← cast_inv]
    rfl
  have posDef : (I.bR * Sg).PosDef := by
    rw [(operator_iff valid).1 operator, mul_inv_mul valid.posDef_b]
    exact valid.posDef_S
  obtain ⟨symmetric, positive⟩ := (posDef_mul_iff_pair valid.posDef_b).1 posDef
  exact ⟨positive, symmetric, ⟨_, matrix⟩, matrix ▸ widthCond_of_valid valid⟩

/-- PAPER. Lemma 9.6 (b): the map `y ↦ b(y, ·)` identifies `L♯` with `L^∨`, whose members are given by their values at
the basis, and `D_{L♯,√Σ,c'}` with `D_{L^∨,√S,c}`. -/
theorem map_sharpLaw (valid : I.Valid) (operator : ∀ x y, I.SR.bilin x y = I.bR.bilin (Sg *ᵥ x) y)
    (point : ∀ x, I.cR ⬝ᵥ x = I.bR.bilin c' x) : ∃ e : Sampler.sharp I.bR ≃ (Fin I.D → ℤ),
      (∀ y i, (e y i : ℝ) = I.bR.bilin y (Pi.single i 1)) ∧ (sharpLaw I.bR Sg c').map e = I.law := by
  refine ⟨.ofBijective _ (ints_bijective valid.posDef_b), fun y i => ?_, ?_⟩
  · rw [valid.posDef_b.isSymm.bilin_comm, bilin_apply, single_one_dotProduct]
    exact cast_ints y i
  · rw [(operator_iff valid).1 operator, (point_iff valid).1 point]
    exact map_ints_sharpLaw_inv valid.posDef_b valid.posDef_S I.cR

end Instances

open IntLat Sampler in
/-- PAPER. Proof of Lemma 9.6 (c): parts (a) and (b) in the words of Corollary 1.5, for the input `b`, `Σ`, `c'`, `ε` of
`𝒜₁`. -/
theorem samplingInstances {I : SamplingInstance} (valid : I.Valid) : ∃ Sg c', InstanceLaws I Sg c' := by
  have hb : Matrix.PosDef I.b := isForm_of_valid valid
  have symm := hb.map_intCast.isSymm
  have product : ratM I.b * ((ratM I.b)⁻¹ * I.S) = I.S := mul_S valid
  have posDef : (ratM I.b * ((ratM I.b)⁻¹ * I.S)).PosDef := posDef_mul_S valid
  have right (x y) : (ratM I.b).bilin x (((ratM I.b)⁻¹ * I.S) *ᵥ y) = I.S.bilin x y := by
    rw [bilin_apply, mulVec_mulVec, product, bilin_apply]
  have left (x y) : (ratM I.b).bilin (((ratM I.b)⁻¹ * I.S) *ᵥ x) y = I.S.bilin x y := by
    rw [symm.bilin_comm, right, (product ▸ posDef : I.S.PosDef).isSymm.bilin_comm]
  refine ⟨(ratM I.b)⁻¹ * I.S, (ratM I.b)⁻¹ *ᵥ I.c, fun x y => (left x y).symm, fun x => ?_,
    ⟨posDef, widthCond_of_valid valid⟩, fun n y => ?_, fun A => ?_⟩
  · rw [symm.bilin_comm, bilin_apply, mulVec_inv_cancel _ hb.map_intCast.isUnit_det, dotProduct_comm]
  · have unit := (posDef_realM hb).isUnit_det
    have cast : (fun j => (Pair.ofDual I.b n j : ℝ)) = (realM I.b)⁻¹ *ᵥ fun i => (n i : ℝ) := by
      rw [show realM I.b = matR (ratM I.b) from rfl, Matrix.inv_map_ringHom]
      ext j
      simp [Pair.ofDual, ratV, mulVec, dotProduct]
    have values : (∀ i, ∑ j, y j * I.b j i = n i) ↔ realM I.b *ᵥ y = fun i => (n i : ℝ) := by
      have entry (i j) : I.b j i = I.b i j := hb.isSymm.apply i j
      simp [funext_iff, mulVec, dotProduct, entry, mul_comm]
    rw [values, cast]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← h, inv_mulVec_cancel _ unit]
    · rw [h, mulVec_inv_cancel _ unit]
  · rw [gaussProb_eq hb posDef, ← gauss_spec.law (X := 0) (ε := I.eps) hb posDef]
    exact congrArg (·.prob A) (law_instDraw valid 0)

end QL.ModuleLattices
