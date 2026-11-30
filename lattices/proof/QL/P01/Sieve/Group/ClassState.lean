/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.Gamma
public import QL.P01.Pair.Reduced
import QL.LinAlg.Positive.Factor
public import QL.P01.Pair.Integral
import QL.LinAlg.Form.Integer
public import QL.LinAlg.Form.Rational
import QL.Lattice.Euclid.Sub.Primitive
import QL.LinAlg.Matrix.Inverse

/-! # The class state (Section 3.1)

It is the class state of Section 33.2 for `L = J^♯`, `Ω = ∅` and the level structure `J^♯ → J^♯ / 2^κ J`. -/

public section

namespace QL.Sieve

open Crypto Matrix QL.Ket Real Pair
open scoped Pointwise

variable {r ν k κ : ℕ} {G W : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G)

/-! ## Coordinates in the dual basis -/

/-- The element `∑ n_i e_i^*` of `J^♯`. -/
@[expose] noncomputable def dualVec : (Fin r → ℤ) ≃ₗ[ℤ] dualLat G :=
  .ofBijective ((((ratM G)⁻¹.mulVecLin.restrictScalars ℤ) ∘ₗ ratV).codRestrict _
      fun n => (mem_dualLat hG).2 ⟨n, rfl⟩)
    ⟨fun _ _ e => ratV_injective (mulVec_injective_of_isUnit hG.map_intCast.inv.isUnit (congrArg Subtype.val e)),
      fun y => ((mem_dualLat hG).1 y.2).imp fun _ e => Subtype.ext e.symm⟩

theorem coe_dualVec (n : Fin r → ℤ) : (dualVec hG n : Fin r → ℚ) = ofDual G n := rfl

/-- The coordinates of `y` in the dual basis are the entries of `G y`. -/
theorem dualVec_symm (y : dualLat G) : (dualVec hG).symm y = fun j => ((ratM G *ᵥ y.1) j).num := by
  obtain ⟨n, rfl⟩ := (dualVec hG).surjective y
  rw [LinearEquiv.symm_apply_apply, coe_dualVec, ofDual, mulVec_inv_cancel _ hG.map_intCast.isUnit_det]
  rfl

/-- The tuple whose coordinates are the columns of `Y`. -/
@[expose]
noncomputable def dualTuple {n : ℕ} (Y : Matrix (Fin r) (Fin n) ℤ) : Fin n → dualLat G := fun j => dualVec hG (Yᵀ j)

theorem comb_dualTuple {n : ℕ} (U : Matrix (Fin r) (Fin n) ℤ) (T : Matrix (Fin n) (Fin ν) ℤ) :
    comb (dualTuple hG U) T = dualTuple hG (U * T) :=
  (map_comb (dualVec hG).toLinearMap Uᵀ.row T).trans (congrArg (dualVec hG ∘ ·) (by
    ext j i; simp [Pair.comb, mul_apply, mul_comm]))

theorem isBasis_dualTuple {U : Matrix (Fin r) (Fin r) ℤ} :
    IsBasis (vecs (dualTuple hG U)) (dualLat G) ℚ ↔ IsUnit U.det := by
  have : IsBasis (vecs (dualTuple (n := r) hG 1)) (dualLat G) ℚ := by
    let b := (Pi.basisFun ℤ (Fin r)).map (dualVec hG)
    have e : dualTuple hG 1 = b := funext fun i => congrArg (dualVec hG) (by ext; simp [one_apply, Pi.single_apply])
    exact Pair.isBasis_iff.2 (e ▸ ⟨b.linearIndependent, b.span_eq⟩)
  rw [← this.comb_iff, comb_dualTuple, Matrix.one_mul]

variable (G) in
/-- `Gram(B)` for the tuple whose coordinates are the columns of `B`. -/
@[expose] noncomputable def gramDual {n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℚ :=
  (ratM B)ᵀ * (ratM G)⁻¹ * ratM B

theorem gram_dualTuple {n : ℕ} (B : Matrix (Fin r) (Fin n) ℤ) : gramOn (ratM G).bilin
    (vecs (dualTuple hG B)) = gramDual G B :=
  gram_dualRows hG Bᵀ

theorem bijOn_dualTuple :
    Set.BijOn (fun p => (dualTuple hG p.1, p.2)) (Sieve.pairs r ν) (Pair.pairs (dualLat G) r ν) := by
  refine ⟨fun _ h => ⟨(isBasis_dualTuple hG).2 h.1, h.2⟩, fun p _ q _ e => Prod.ext ?_ (Prod.ext_iff.1 e).2,
    fun p hp => ?_⟩
  · exact transpose_injective (funext fun j => (dualVec hG).injective (congrFun (congrArg Prod.fst e) j))
  · have e : dualTuple hG (of fun j => (dualVec hG).symm (p.1 j))ᵀ = p.1 :=
      funext fun _ => LinearEquiv.apply_symm_apply ..
    exact ⟨(_, p.2), ⟨(isBasis_dualTuple hG).1 (e.symm ▸ hp.1), hp.2⟩, Prod.ext e rfl⟩

include hG in
/-- The dual basis `(e_j^*)` is `dualRows G 1`. -/
theorem isBasis_dualRows_one : IsBasis (dualRows G (1 : Matrix (Fin r) (Fin r) ℤ)) (dualLat G) ℚ := by
  have basis : IsBasis (dualRows G 1ᵀ) (dualLat G) ℚ := (isBasis_dualTuple hG (U := 1)).2 (by simp)
  rwa [transpose_one] at basis

theorem latPoint_dualRows_one (n : Fin r → ℤ) : latticePoint
    (dualRows G (1 : Matrix (Fin r) (Fin r) ℤ)) n = ofDual G n := by
  simp only [latticePoint_apply, dualRows, ← mulVec_smul, ← mulVec_sum, ofDual]
  congr 1
  ext j
  simp [ratV, one_apply, Finset.sum_apply]

include hG in
theorem linearIndependent_dualRows (hW : W.det ≠ 0) : LinearIndependent ℚ (dualRows G W) :=
  hG.linearIndependent_ofDual.2 hW

include hG in
theorem isFrame_dualRows (hW : W.det ≠ 0) {R : ℝ} (h : ∀ i, (gsSq (ratM W * (ratM G)⁻¹ * (ratM W)ᵀ) i : ℚ) ≤ R) :
    IsFrame (ratM G) (dualLat G) (dualRows G W) R := by
  refine ⟨Fintype.card_fin r, dualRows_mem hG W, linearIndependent_dualRows hG hW, fun i => ?_⟩
  rw [quad_gs_eq hG.map_intCast.isSymm, gram_dualRows hG]
  exact h i

/-! ## The classes modulo `2^κ J` -/

/-- The map `J^♯ → J^♯ / 2^κ J`. -/
@[expose] noncomputable def level (κ : ℕ) : dualLat G →ₗ[ℤ] Cls G κ := Submodule.mkQ _ ∘ₗ (dualVec hG).symm.toLinearMap

theorem level_dualVec (n : Fin r → ℤ) : level hG κ (dualVec hG n) = Submodule.Quotient.mk n :=
  congrArg _ ((dualVec hG).symm_apply_apply n)

theorem level_eq_iff {y y' : dualLat G} :
    level hG κ y = level hG κ y' ↔ ∃ u : Fin r → ℤ, (y : Fin r → ℚ) - y' = 2 ^ κ • ratV u := by
  obtain ⟨n, rfl⟩ := (dualVec hG).surjective y
  obtain ⟨n', rfl⟩ := (dualVec hG).surjective y'
  rw [level_dualVec, level_dualVec, mk_eq_mk_iff hG, coe_dualVec, coe_dualVec]

/-- The kernel is `2^κ J`; so Definition 3.4 is the case `L = J^♯`, `Ω = ∅` of Definition 33.5 (Section 33, first
paragraph). -/
theorem kernel_level : kernel (level hG κ) = (2 : ℤ) ^ κ • ℤ^r := by
  ext y
  simp only [mem_kernel, ← (level hG κ).map_zero, level_eq_iff, Submodule.mem_smul_pointwise_iff_exists,
    mem_integerVectors_iff_ratV, Submodule.coe_zero, sub_zero]
  refine ⟨fun ⟨_, u, e⟩ => ⟨_, ⟨u, rfl⟩, mod_cast e.symm⟩, ?_⟩
  rintro ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨Submodule.smul_mem _ _ (std_le_sharp (ratV_mem_std u)), u, by norm_cast⟩

theorem kernel_level_le (hκ : 2 ≤ κ) : kernel (level hG κ) ≤ (4 : ℤ) • dualLat G := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hκ
  rw [kernel_level, pow_add, mul_smul]
  exact smul_mono_right (4 : ℤ) ((Submodule.smul_le_self_of_tower ..).trans std_le_sharp)

include hG in
theorem linearIndependent_modulus : LinearIndependent ℤ ((2 : ℤ) ^ κ • G).row :=
  linearIndependent_rows_of_det_ne_zero ((det_smul G _).trans_ne (by simp [hG.det_pos.ne']))

include hG in
private theorem rowSpan_hnf_modulus :
    rowSpan (hnf ((2 : ℤ) ^ κ • G)) = LinearMap.range ((2 : ℤ) ^ κ • G).mulVecLin := by
  rw [rowSpan_hnf (linearIndependent_modulus hG), range_mulVecLin, col, (hG.isSymm.smul _).eq]
  rfl

include hG in
/-- After Definition 3.4: every class modulo `2^κ J` has exactly one element `(c_i)` with `0 ≤ c_i < τ_i`. -/
theorem existsUnique_rep (a : Cls G κ) : ∃! c : Fin r → ℤ,
    (∀ i, 0 ≤ c i ∧ c i < hnf ((2 : ℤ) ^ κ • G) i i) ∧ Submodule.Quotient.mk c = a := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  simpa only [rowSpan_hnf_modulus hG, ← Submodule.Quotient.eq, eq_comm] using
    (isHNF_hnf (linearIndependent_modulus hG)).existsUnique_rep x

include hG in
theorem finite_cls : Finite (Cls G κ) := by
  refine Set.finite_univ_iff.1 (((Set.Finite.pi' fun i => Set.finite_Ico 0 (hnf ((2 : ℤ) ^ κ • G) i i)).image
    Submodule.Quotient.mk).subset fun a _ => (existsUnique_rep hG a).exists)

open scoped Pointwise in
/-- PAPER. Section 1.2 and Section 3.2: `b(2^κ J, χ) ⊆ 2^κ ℤ`, so the class of `y` modulo `2^κ J` determines `b(y, χ)`
modulo `2^κ`, hence `b(y, χ)` itself if `|b(y, χ)| < 2^(κ-1)`. -/
theorem pair_of_sub_mem {r κ : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G) {χ : Fin r → ℚ}
    (hχ : χ ∈ dualLat G) :
    (∀ u ∈ (2 : ℤ) ^ κ • ℤ^r, ∃ n : ℤ, (ratM G).bilin u χ = 2 ^ κ * n) ∧
    ∀ y y' : Fin r → ℚ, y - y' ∈ (2 : ℤ) ^ κ • ℤ^r →
      (∃ n : ℤ, (ratM G).bilin y χ - (ratM G).bilin y' χ = 2 ^ κ * n) ∧
      (|(ratM G).bilin y χ| < 2 ^ κ / 2 → |(ratM G).bilin y' χ| < 2 ^ κ / 2 →
        (ratM G).bilin y χ = (ratM G).bilin y' χ) := by
  have multiple (u) (hu : u ∈ (2 : ℤ) ^ κ • ℤ^r) : ∃ n : ℤ, (ratM G).bilin u χ = 2 ^ κ * n := by
    obtain ⟨v, hv, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).1 hu
    refine (mem_sharp.1 hχ v hv).imp fun n hn => ?_
    rw [← Int.cast_smul_eq_zsmul ℚ, LinearMap.map_smul₂, hG.map_intCast.isSymm.bilin_comm, hn, Int.cast_pow,
      Int.cast_ofNat, smul_eq_mul]
  refine ⟨multiple, fun y y' same => ?_⟩
  obtain ⟨n, diff⟩ := multiple _ same
  rw [LinearMap.map_sub₂] at diff
  refine ⟨⟨_, diff⟩, fun small small' => ?_⟩
  have diff_lt : |(2 : ℚ) ^ κ * n| < 2 ^ κ * 1 := diff ▸ (abs_sub _ _).trans_lt (by linarith)
  rw [abs_mul, abs_of_pos (by positivity), mul_lt_mul_iff_right₀ (by positivity)] at diff_lt
  obtain rfl : n = 0 := Int.abs_lt_one_iff.1 (mod_cast diff_lt)
  simpa [sub_eq_zero] using diff

/-- `level` is a level structure (Section 33, first paragraph). -/
theorem isLevel_level : IsLevel (level hG κ) :=
  ⟨finite_cls hG, (Submodule.mkQ_surjective _).comp (dualVec hG).symm.surjective⟩

/-- The element `(c_i)` with `0 ≤ c_i < τ_i` that represents a class (after Definition 3.4). -/
@[expose] noncomputable def Cls.rep (a : Cls G κ) : Fin r → ℤ := reduceByRows (hnf ((2 : ℤ) ^ κ • G)) a.out

section
include hG

private theorem reduceByRows_spec (y : Fin r → ℤ) :
    (∀ i, 0 ≤ reduceByRows (hnf ((2 : ℤ) ^ κ • G)) y i ∧
      reduceByRows (hnf ((2 : ℤ) ^ κ • G)) y i < hnf ((2 : ℤ) ^ κ • G) i i) ∧
    (Submodule.Quotient.mk (reduceByRows (hnf ((2 : ℤ) ^ κ • G)) y) : Cls G κ) = Submodule.Quotient.mk y := by
  obtain ⟨reduced, mem⟩ := (isHNF_hnf (linearIndependent_modulus hG)).reduceByRows_spec y
  exact ⟨reduced, ((Submodule.Quotient.eq _).2 ((rowSpan_hnf_modulus hG).le mem)).symm⟩

theorem Cls.mk_rep (a : Cls G κ) : Submodule.Quotient.mk a.rep = a :=
  (reduceByRows_spec hG a.out).2.trans a.out_eq

theorem Cls.rep_mem (a : Cls G κ) (i : Fin r) :
    0 ≤ a.rep i ∧ a.rep i < hnf ((2 : ℤ) ^ κ • G) i i :=
  (reduceByRows_spec hG a.out).1 i

theorem Cls.rep_mk (y : Fin r → ℤ) :
    Cls.rep (Submodule.Quotient.mk y : Cls G κ) = reduceByRows (hnf ((2 : ℤ) ^ κ • G)) y :=
  (existsUnique_rep hG _).unique ⟨Cls.rep_mem hG _, Cls.mk_rep hG _⟩ (reduceByRows_spec hG y)

end

/-! ## The action of `Γ` -/

/-- The automorphisms of the group `J^♯ / 2^κ J`. -/
abbrev Aut (G : Matrix (Fin r) (Fin r) ℤ) (κ : ℕ) : Type := Cls G κ ≃ₗ[ℤ] Cls G κ

/-- The automorphism by which an element of `Γ` acts. -/
@[expose]
def toAut (G : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) : Gamma G k →* Aut G (k + 1) :=
  DistribMulAction.toModuleAut ℤ _

theorem induces_level_iff {X : Matrix (Fin r) (Fin r) ℚ} {γ : Aut G κ} : Induces (level hG κ) X γ ↔
    ∀ n n', ofDual G n' = X *ᵥ ofDual G n → γ (Submodule.Quotient.mk n) = Submodule.Quotient.mk n' := by
  simp only [Induces, (dualVec hG).surjective.forall, level_dualVec, coe_dualVec, eq_comm (b := γ _)]

/-- The isometries of `J^♯` are those of `J`. -/
theorem mem_induced_level {γ : Aut G κ} :
    γ ∈ induced (ratM G) [] (level hG κ) ↔ ∃ h ∈ Orth G, Induces (level hG κ) (ratM h) γ := by
  have := isLattice_sharp (L := ℤ^r) (S := ratM G) hG.map_intCast
  constructor
  · rintro ⟨h, hh, -, ind⟩
    obtain ⟨h', hh', e⟩ := (isometries_std hG).le ((isIsometry_sharp_iff hG.map_intCast).1 hh.1)
    exact ⟨h', hh', e ▸ ind⟩
  · rintro ⟨h, hh, ind⟩
    have iso := ((isIsometry_ratM hG).2 hh).sharp hG.map_intCast
    obtain ⟨h₁, e, e'⟩ := iso.exists_inv hG.map_intCast
    exact ⟨⟨ratM h, h₁, e', e⟩, ⟨iso, .nil⟩, Induces.act_kernel (h := ⟨ratM h, h₁, e', e⟩) iso ind, ind⟩

/-- By 2.5 (d), `H` consists of the elements of `Γ` that act as an isometry. -/
theorem comap_induced :
    (induced (ratM G) [] (level hG (k + 1))).comap (toAut G k) = Gamma.hidden k hG := by
  ext g
  calc toAut G k g ∈ induced (ratM G) [] (level hG (k + 1))
      ↔ ∃ h ∈ Orth G, Induces (level hG (k + 1)) (ratM h) (toAut G k g) := mem_induced_level hG
    _ ↔ ∃ h ∈ Orth G, ∀ n n', ofDual G n' = ratM h *ᵥ ofDual G n →
          toAut G k g (Submodule.Quotient.mk n) = Submodule.Quotient.mk n' := by simp only [induces_level_iff]
    _ ↔ g ∈ Gamma.hidden k hG := (mem_hidden_iff_ofDual hG).symm

/-! ## The state -/

/-- The basis states `|a, M, T⟩`; the further entry of Section 33.2 is empty. -/
abbrev Label (G : Matrix (Fin r) (Fin r) ℤ) (κ ν : ℕ) : Type := Pair.Label (Cls G κ) r ν

variable (s sStar : ℝ) {Λ : Type} [DecidableEq Λ]

/-- Definition 3.4: the class state `Θ`, in a register `Λ` that stores `|a, M, T⟩` as `enc ⟨a, M, ∅, T⟩`. -/
noncomputable abbrev classState (enc : Label G κ ν → Λ) : Λ → ℂ :=
  Pair.classState (ratM G) [] s sStar (level hG κ) enc

/-- The basis states whose entries `M` and `T` occur in `Θ`. -/
abbrev occurring (G : Matrix (Fin r) (Fin r) ℤ) (sStar : ℝ) (ν κ : ℕ) : Set (Label G κ ν) :=
  Pair.occurring (Cls G κ) (dualLat G) (ratM G) [] sStar r ν

variable {s sStar} (h : ClassData (dualLat G) (ratM G) s sStar r ν)
include h

/-- Theorem 3.5: `Θ` hides `H`, so it is a unit vector (`Hides.nsq_eq`), in every register that represents the basis
states which occur. -/
theorem hides_classState [Fintype Λ] [MulAction (Gamma G k) Λ] (hk : 1 ≤ k) {enc : Label G (k + 1) ν → Λ}
    (henc : Stores (toAut G k) (occurring G sStar ν (k + 1)) enc) :
    Hides (permRep (Gamma G k) Λ) (Gamma.hidden k hG) (classState hG s sStar enc) :=
  comap_induced hG ▸ h.hides_nil henc (kernel_level_le hG (by omega))

open Classical in
/-- The same for a space with any set `Λ` of basis states, on which `Δ(x)` is `shift x`. -/
theorem inner_shift_classState [MulAction (Gamma G k) Λ] (hk : 1 ≤ k) {enc : Label G (k + 1) ν → Λ}
    (henc : Stores (toAut G k) (occurring G sStar ν (k + 1)) enc) (x : Gamma G k) :
    Pair.inner (classState hG s sStar enc) (shift x (classState hG s sStar enc)) =
      if x ∈ Gamma.hidden k hG then 1 else 0 := by
  have value := h.inner_shift_nil henc (kernel_level_le hG (by omega)) x
  rw [← comap_induced hG, Subgroup.mem_comap]
  split
  · next hidden => exact value.1 hidden
  · next not_hidden => exact value.2 not_hidden

end QL.Sieve
