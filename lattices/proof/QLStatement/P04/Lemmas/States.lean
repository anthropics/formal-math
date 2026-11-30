/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Model
public import QLStatement.Base.Lattice.Gauss.Operator
public import QLStatement.Base.Math.RealMatrix

/-! TRUSTED; no machine here. Paper 4, Sections 2 to 4 as printed: operators, families of sublattices, states.

The spaces `𝒱_(≥j)` and their blocks are subspaces of one space `(ℝ^n)^k ⊕ ℝ`; a block `i < j` has the lattice `0`. -/

public section

namespace QL.P04.Printed

open MeasureTheory ProbabilityTheory Matrix Real Euclid Module
open scoped MatrixOrder ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator

/-! ## Section 2 -/

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Positive definite. -/
abbrev IsPosDef (Ω : V →L[ℝ] V) : Prop := Operator.IsPositiveDefinite Ω

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- P04 Definition 2.7: `𝒲_R(H)` is the distribution of `Zᵀ Z = ∑ z_r z_rᵀ`; `normal H` is `D_√H` (`normal_density`). -/
@[expose] noncomputable def wishart (R : ℕ) (H : V →L[ℝ] V) : Measure (V →L[ℝ] V) :=
  (Measure.pi fun _ : Fin R => normal H).map fun Z => ∑ r, InnerProductSpace.rankOne ℝ (Z r) (Z r)

/-- Section 2.1: `D_(𝒦,√Σ)`; its density with respect to the Haar measure `μ` of `𝒦` is proportional to `ρ_√Σ`. -/
@[expose] noncomputable def dgauss (μ : Measure V) (S : V →L[ℝ] V) : Measure V :=
  μ.tilted fun y => -π * ⟪y, Ring.inverse S y⟫_ℝ

end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U V W : Submodule ℝ E}

/-- The orthogonal projection of `W` to `V`: the inclusion if `W ⊆ V`. -/
@[expose] noncomputable def tr (W V : Submodule ℝ E) : W →L[ℝ] V := V.orthogonalProjectionOnto ∘L W.subtypeL

variable (W) in
/-- The compression of `Ω` to a subspace `W` of `V`. -/
@[expose] noncomputable def compress (Ω : V →L[ℝ] V) : W →L[ℝ] W := tr V W ∘L Ω ∘L tr W V

variable (W) in
/-- Section 2.3: the Schur complement `((Ω⁻¹)_WW)⁻¹` at the block `W`. -/
@[expose] noncomputable def schur (Ω : V →L[ℝ] V) : W →L[ℝ] W := Ring.inverse (compress W (Ring.inverse Ω))

/-- Section 2.3: the shear `y ↦ y + Xᵀ p(y)` of `V`; it changes the component in `W` only. -/
@[expose] noncomputable def shearOp {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (p : V →L[ℝ] F) (X : W →L[ℝ] F) : V →L[ℝ] V := 1 + tr W V ∘L X.adjoint ∘L p

/-- The lattice `X`, in its span. -/
@[expose] def inside (X : Submodule ℤ E) : Submodule ℤ (linearSpan X) :=
  X.comap ((linearSpan X).subtype.restrictScalars ℤ)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (p : V →L[ℝ] F)

/-- `c I ⊕ Ω₀` -/
@[expose] noncomputable def diag (c : ℝ) (Ω₀ : W →L[ℝ] W) : V →L[ℝ] V := c • (p.adjoint ∘L p) + tr W V ∘L Ω₀ ∘L tr V W

/-- `S_X (c I ⊕ Ω₀) S_Xᵀ`, where `X` is the extension of `x` by zero. -/
@[expose] noncomputable def sheared (x : U →L[ℝ] F) (c : ℝ) (Ω₀ : W →L[ℝ] W) : V →L[ℝ] V :=
  shearOp p x ∘L diag p c Ω₀ ∘L (shearOp p x).adjoint

end

/-! ## Section 3 -/

/-- The space `(ℝ^n)^k ⊕ ℝ`. -/
abbrev Amb (k n : ℕ) : Type := EuclideanSpace ℝ ((Fin k × Fin n) ⊕ Unit)

section
variable {k n : ℕ} (q : ℕ) [NeZero q] (B : Matrix (Fin n) (Fin n) ℝ) (L : ℕ → Submodule ℤ (Amb k n))

/-- The inclusion of `ℝ^n` as block `i < k`. -/
@[expose] noncomputable def place (i : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] Amb k n := LinearMap.toContinuousLinearMap
  { toFun u := .toLp 2 (Sum.elim (fun p => if i = p.1 then u p.2 else 0) 0)
    map_add' u w := by ext (p | p) <;> simp [ite_add_ite]
    map_smul' c u := by ext (p | p) <;> simp }

/-- The vector `1` of block `k`. -/
@[expose] noncomputable def last : Amb k n := EuclideanSpace.single (.inr ()) 1

/-- The vector of `Λ` with the coordinates `z`; the rows of `B` are the basis of `Λ`. -/
@[expose] noncomputable def point (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) := .toLp 2 ((fun r => (z r : ℝ)) ᵥ* B)

/-- The lattice `Λ` in the block `i < k`, and `ℤ` in the block `k`. -/
@[expose] noncomputable def full (i : ℕ) : Submodule ℤ (Amb k n) :=
  if i < k then linearImage (place i).toLinearMap (rowLat B) else if i = k then .span ℤ {last} else ⊥

/-- Primitive sublattices `Λ_i`, each in its block. -/
@[expose] def IsFam : Prop := ∀ i, IsSaturated (L i) (full B i)

/-- P04 Definition 3.1, part (a): `Λ_i ≠ 0` for `j ≤ i ≤ k` (so `Λ_k = ℤ`); the blocks `i < j` are empty. -/
structure IsFamily (j : ℕ) : Prop where
  fam : IsFam B L
  eq_bot : ∀ i ≤ k, L i = ⊥ ↔ i < j

/-- Definition 3.1 (a): `𝒱_(≥j) = V_j ⊕ … ⊕ V_(k-1) ⊕ ℝ`, `V_i = span Λ_i`. -/
noncomputable abbrev Space : Submodule ℝ (Amb k n) := linearSpan (⨆ i, L i)

/-- `𝒦_(≥j) = K_j ⊕ … ⊕ K_(k-1) ⊕ ℝ`, `K_i = Λ_i^*`. -/
@[expose] noncomputable def dualGroup : Submodule ℤ (Space L) where
  carrier := {y | ∀ i < k, ∀ w ∈ L i, ∃ z : ℤ, ⟪w, y.1⟫_ℝ = z}
  zero_mem' _ _ _ _ := ⟨0, by simp⟩
  add_mem' hx hy i hi w hw :=
    have ⟨a, ha⟩ := hx i hi w hw
    have ⟨b, hb⟩ := hy i hi w hw
    ⟨a + b, by simp [inner_add_right, ha, hb]⟩
  smul_mem' c _ hx i hi w hw :=
    have ⟨a, ha⟩ := hx i hi w hw
    ⟨c * a, by simp [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, ha]⟩

theorem isClosed_dualGroup : IsClosed (dualGroup L : Set (Space L)) := by
  simp only [dualGroup, Submodule.coe_set_mk, AddSubmonoid.coe_set_mk, AddSubsemigroup.coe_set_mk, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun w => isClosed_iInter fun _ => ?_
  have : Continuous fun y : Space L => ⟪w, y.1⟫_ℝ := by fun_prop
  simpa only [Set.preimage, Set.mem_range, eq_comm] using Int.isClosedEmbedding_coe_real.isClosed_range.preimage this

instance : LocallyCompactSpace (dualGroup L) := (isClosed_dualGroup L).locallyCompactSpace

/-- Definition 3.1 (b): the homomorphisms `Λ → ℤ_q`, given by their values on the basis, whose restriction to `Λ_i` is
`w ↦ ⟨y_i, w⟩ mod q`. -/
@[expose] def homs (y : Amb k n) (i : Fin k) : Set (Fin n → ZMod q) :=
  {a | ∀ z, place i (point B z) ∈ L i → ∀ m : ℤ, ⟪place i (point B z), y⟫_ℝ = m → ∑ r, a r * z r = m}

variable {L}

/-- Definition 3.1 (b): the hybrid distribution `ℛ_j(𝚲, Ω)`; for `𝚲 = 0` it is `ℛ_(k+1)` (`hybrid_bot`). -/
@[expose] noncomputable def hybrid (Ω : Space L →L[ℝ] Space L) : Measure (Sample k n q) :=
  (dgauss ((Measure.addHaar : Measure (dualGroup L)).map Subtype.val) Ω).bind fun y =>
    ((Measure.pi fun i => uniformOn (homs q B L y i)).map Function.uncurry).prod
      (if L k = ⊥ then AddCircle.haarAddCircle else .dirac ⟪last, y.1⟫_ℝ)

/-- P04 Definition 3.8: `a_j(𝚲, H)`; for `𝚲 = 0` it is `a_(k+1)` (`accept_bot`). -/
@[expose] noncomputable def accept {P : Par} (O : Oracle P.Query) (B : Matrix (Fin P.n) (Fin P.n) ℝ)
    {L : ℕ → Submodule ℤ (Amb P.k P.n)} (H : Space L →L[ℝ] Space L) : ℝ :=
  ∫ Ω, P.acc O (hybrid P.q B Ω) ∂wishart P.R H

end

/-! ## Section 4 -/

section
variable {P : Par} (O : Oracle P.Query) (B : Matrix (Fin P.n) (Fin P.n) ℝ) {L : ℕ → Submodule ℤ (Amb P.k P.n)}
  {l f : ℕ} (H : Space L →L[ℝ] Space L) (Φ : EuclideanSpace ℝ (Fin f) ≃L[ℝ] linearSpan (L l))

/-- `Φ Δ Φᵀ` -/
@[expose] noncomputable def carry (Δ : Matrix (Fin f) (Fin f) ℝ) : linearSpan (L l) →L[ℝ] linearSpan (L l) :=
  Φ.toContinuousLinearMap ∘L op Δ ∘L Φ.toContinuousLinearMap.adjoint

variable (l) in
/-- P04 (4.0) (Schur bound) for the blocks `i ≥ l`. -/
@[expose] def Inv : Prop := ∀ i, l ≤ i → i ≤ P.k → ((P.e i : ℝ) ^ 2 / 2) • 1 ≤ schur (linearSpan (L i)) H

/-- P04 Definition 4.1; the rows of `B` are the basis of `Λ`. -/
structure IsState : Prop where
  unit : IsUnit B.det
  one_le : 1 ≤ l
  le_k : l ≤ P.k
  fam : IsFamily B L l
  posDef : IsPosDef H
  inv : Inv l H
  root : (0.99 : ℝ) • schur (linearSpan (L l)) H ≤ carry Φ 1 ∧ carry Φ 1 ≤ schur (linearSpan (L l)) H

/-- `H + Φ Δ Φᵀ`, the second term being added to diagonal block `l`. -/
@[expose] noncomputable def raised (Δ : Matrix (Fin f) (Fin f) ℝ) : Space L →L[ℝ] Space L :=
  H + tr _ _ ∘L carry Φ Δ ∘L tr _ _

/-- P04 Definition 4.2: `B(Δ)`. -/
@[expose] noncomputable def bee (Δ : Matrix (Fin f) (Fin f) ℝ) : ℝ := accept O B (raised H Φ Δ)

variable (l) in
/-- `B_∞`; for `l = k` it is `a_(k+1)` (`IsFamily.update_top`, `accept_bot`). -/
@[expose] noncomputable def beeInf : ℝ := accept O B (L := Function.update L l ⊥) (compress _ H)

/-- The advantage of the state. -/
@[expose] noncomputable def adv : ℝ := |bee O B H Φ 0 - beeInf O B l H|

/-- `x̂ = σ⁻¹ x Φᵀ : V_l → ℝ^n` -/
@[expose] noncomputable def hat (x : Matrix (Fin P.n) (Fin f) ℝ) : linearSpan (L l) →L[ℝ] EuclideanSpace ℝ (Fin P.n) :=
  (P.σ (l - 1) : ℝ)⁻¹ • op x ∘L Φ.toContinuousLinearMap.adjoint

variable (L l) in
/-- The family `(Λ, 𝚲)`; its space is `ℝ^n ⊕ 𝒱_(≥l)`. -/
noncomputable abbrev below : ℕ → Submodule ℤ (Amb P.k P.n) := Function.update L (l - 1) (full B (l - 1))

variable (L l) in
/-- The component `y_(l-1) ∈ ℝ^n`. -/
@[expose] noncomputable def low : Space (below B L l) →L[ℝ] EuclideanSpace ℝ (Fin P.n) :=
  (place (l - 1)).adjoint ∘L Submodule.subtypeL _

/-- `H[x] = S_x̂ (e² I_n ⊕ H) S_x̂ᵀ` -/
@[expose] noncomputable def ext (x : Matrix (Fin P.n) (Fin f) ℝ) : Space (below B L l) →L[ℝ] Space (below B L l) :=
  sheared (low B L l) (hat Φ x) (P.e (l - 1) ^ 2) H

/-- `a^G(x)` -/
@[expose] noncomputable def aG (x : Matrix (Fin P.n) (Fin f) ℝ) : ℝ := accept O B (ext B H Φ x)

/-- `a^U(x)` -/
@[expose] noncomputable def aU (x : Matrix (Fin P.n) (Fin f) ℝ) : ℝ := accept O B (L := L) (compress _ (ext B H Φ x))

/-- The lattice `ℳ = σ Λ ⊗ Φ⁻¹ K_l` of Lemma 4.5 as printed. -/
@[expose] noncomputable def periods : Submodule ℤ (EuclideanSpace ℝ (Fin P.n × Fin f)) :=
  tensorProduct (linearImage (K := ℝ) ((P.σ (l - 1) : ℝ) • .id) (rowLat B))
    (linearImage Φ.symm.toLinearEquiv.toLinearMap (dual (inside (L l))))

variable (l) in
/-- The lattice `N^(-1/2) K_l` of Lemmas 7.1 and 7.2. -/
@[expose] noncomputable def scaledDual : Submodule ℤ (linearSpan (L l)) :=
  linearImage (CFC.sqrt (Ring.inverse (schur (linearSpan (L l)) H)) : Operator.Op (linearSpan (L l))).toLinearMap
    (dual (inside (L l)))

/-- The property of `Θ` in Lemma 4.9. -/
@[expose] def IsTheta (Θ : Matrix (Fin f) (Fin f) ℝ) : Prop := Θ.IsSymm ∧ ∀ Δ : Matrix (Fin f) (Fin f) ℝ, Δ.PosSemidef →
  |bee O B H Φ Δ - bee O B H Φ 0 - (Θ * Δ).trace| ≤ P.R ^ 2 * Δ.trace ^ 2

end

/-- `Λ ⊗ K`, the integer combinations of the operators `w χᵀ`. -/
@[expose]
def tensOp {U W : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (Λ : Submodule ℤ W) (K : Submodule ℤ U) : Submodule ℤ (U →L[ℝ] W) :=
  .span ℤ {z | ∃ w ∈ Λ, ∃ χ ∈ K, z = InnerProductSpace.rankOne ℝ w χ}

end QL.P04.Printed
