/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Given.Base
import QL.Poly.Tactic.Reuse.Keep
public import QL.Algo.Field.Ideals

/-! # Ideals and their bases in polynomial time -/

public section

namespace QL.NumberFields

open NumberField Module Matrix FractionalIdeal
open TableAlg (small_coordHt bd_dim bd_cells)
open scoped nonZeroDivisors

section One

variable {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K}

/-- The field is given by a basis of `𝓞_K`; the basis of the codifferent is the dual one. -/
@[expose, reducible] noncomputable def based (o : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) : Based K where
  given :=
    { o
      dual := (Algebra.traceMatrix ℚ fun i => (o i : K))⁻¹
      isBasis := by simpa [vee] using! (isIdealBasis_one o).traceDual
      m := 0
      σ _ := .refl
      cyc h := absurd rfl h }

/-- The unit is then at most cubic in the multiplication table. -/
private theorem leafCount_one_based_le (o : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) :
    letI := based o; leafCount (1 : K) ≤ 2 ^ 18 * leafCount (mulTable o) ^ 3 := by
  let _ := based o
  have cast : leafCount (fun j k l => (mulTable o j k l : ℚ)) ≤ leafCount (mulTable o) * (3 + 1) :=
    leafCount_fun_le_mul fun j => leafCount_fun_le_mul fun k => leafCount_fun_le_mul fun l => by
      have : 0 < leafCount (mulTable o j k l) := BinaryTree.size_pos _
      rw [leafCount_intCast]
      omega
  have inverse := Described.leafCount_traceInverse_le (b := basisQ K) (t := fun j k l => mulTable o j k l) fun j k =>
    funext (coordQ_basis_mul j k)
  have data : leafCount (Described.data K) =
      leafCount (mulTable o) + (leafCount (Algebra.traceMatrix ℚ (basisQ K))⁻¹ + 1) := by
    rw [funext basisQ_apply]
    rfl
  have dim : finrank ℚ K + 1 ≤ leafCount (mulTable o) := dim_lt_leafCount _
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_one.2 (Nat.succ_pos _ |>.trans_le dim)
  grw [Described.leafCount_one_le_data, data, add_assoc _ _ 1, inverse, cast, dim, ht]
  ring_nf
  omega

variable [Based K]

theorem isIdealBasis_idealBasis (hI : I ≠ 0) : IsIdealBasis I (idealBasis I) := isIdealBasis_rankBasis hI

/-- Proof of P01 Proposition 30.4 (b): integers `q₁ = q` and `q₂ = q²` of polynomially many bits exist. -/
theorem near_leafCount (I : FractionalIdealOf K) : Near (3 * (finrank ℚ K * leafCount I)) I := .of_leafCount I

/-- Proof of P01 Proposition 30.4 (b): the least `q` with `q I ⊆ 𝓞_K` divides `q₁`, so that `q₂ 𝓞_K ⊆ q I`. -/
theorem Between.zDen {q₁ q₂ : ℕ} (h : Between I q₁ q₂) :
    zDen (grp I) ∣ q₁ ∧ ∀ z, (q₂ : ℤ) • z ∈ zInt (zDen (grp I)) (grp I) := by
  have dvd : QL.zDen (grp I) ∣ q₁ := zDen_dvd (fg_grp I) fun x hx j =>
    TableAlg.natCast_mul_mem_order.1 (h.up x hx) j
  refine ⟨dvd, fun z => ?_⟩
  obtain ⟨m, hm⟩ := dvd
  obtain ⟨y, hy, e⟩ := h.low (zDiv K 1 z) (isIntegral_iff_coordQ.2 fun j =>
    ⟨z j, (congrFun (LinearEquiv.apply_symm_apply ..) j).trans (by simp)⟩)
  have h0 : (QL.zDen (grp I) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (zDen_pos (fg_grp I)).ne'
  have e' : zDiv K (QL.zDen (grp I)) ((q₂ : ℤ) • z) = ((QL.zDen (grp I) : ℚ)⁻¹ * q₂) • zDiv K 1 z := by
    rw [zDiv_apply, zDiv_apply, ← map_smul qcoord.symm]
    exact congrArg _ (funext fun j => by simp [mul_assoc])
  change zDiv _ _ _ ∈ I
  rw [e', mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, e, hm, Nat.cast_mul, mul_assoc, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ h0, ← nsmul_eq_mul]
  exact nsmul_mem (S := (I : Submodule (𝓞 K) K)) hy m

/-- Proof of P01 Proposition 30.4 (b): the basis by which `I` is given is `q⁻¹` times a matrix `T` in Hermite normal
form (`zBasis`), with `q ∣ q₁`, pivots that divide `q₂` and entries at most `q₂`. -/
theorem Between.basis {q₁ q₂ : ℕ} (h : Between I q₁ q₂) (h₂ : 0 < q₂) {T}
    (hT : T = hnfBasis (finrank ℤ (grp I)) (zInt (QL.zDen (grp I)) (grp I))) :
    QL.zDen (grp I) ∣ q₁ ∧ (∀ j, IsHNFWith T j → ∀ l, T l (j l) ∣ q₂) ∧ ∀ a b, T a b ∈ Set.Icc (0 : ℤ) q₂ := by
  obtain ⟨dvd, mem⟩ := h.zDen
  obtain ⟨hnf, span⟩ := hT ▸ hnfBasis_spec (finrank_zInt (fg_grp I))
  rw [← span] at mem
  refine ⟨dvd, fun j hj l => ?_, hnf.entry_mem (by positivity) mem⟩
  obtain ⟨l', e, h⟩ := hj.pivot_dvd (by positivity) mem (j l)
  rwa [hj.mono.injective e] at h

end One

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)]
  {I : ∀ i, FractionalIdealOf (K i)}

/-- Proof of P01 Proposition 30.4 (b): a basis `q⁻¹ T` has polynomially many bits if `q` and the entries of `T` have. -/
theorem small_between (h1 : Poly Γ fun i => (1 : K i)) {m : Γ.ι → ℕ} (hm : PBd Γ m) :
    Small Γ (fun i => FractionalIdealOf (K i)) fun i I =>
      ∃ q₁ ∈ Set.Ioc 0 (2 ^ m i), ∃ q₂ ∈ Set.Ioc 0 (2 ^ m i), Between I q₁ q₂ := by
  refine (small_coordHt h1 (bd_dim h1) (bd_cells h1 hm)).of_leafCount_le fun i I ⟨q₁, h₁, q₂, h₂, h⟩ =>
    ⟨grp I, ⟨fg_grp I, ?_⟩, le_rfl⟩
  obtain ⟨dvd, -, entry⟩ := h.basis h₂.1 rfl
  refine coordHt_zBasis (fg_grp I) ((Nat.le_of_dvd h₁.1 dvd).trans h₁.2) fun j l => ?_
  refine (le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.2 (zDen_pos (fg_grp I)))).trans ?_
  rw [← Nat.abs_cast (zDen _), ← abs_mul, mul_qcoord_zBasis (fg_grp I), abs_of_nonneg (mod_cast (entry j l).1)]
  exact mod_cast (entry j l).2.trans (mod_cast h₂.2)

/-- An ideal is written as its group. -/
scoped instance {ι : Type} {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)] :
    PIdeal K where
  grp _ _ _ := id
  of_grp _ _ := id
  near _ _ h1 hI := ⟨_, (PBd.const 3).mul ((bd_dim h1).mul hI.leafCount), fun _ => .of_leafCount _⟩
  small _ _ h1 hm := (small_coordHt h1 (bd_dim h1) (bd_cells h1 hm)).of_leafCount_le
    fun _ I h => ⟨grp I, ⟨fg_grp I, h.coordHt⟩, le_rfl⟩

omit [∀ i, Based (K i)] in
/-- The field is known from the multiplication table of the basis `o`. -/
theorem poly_one_based {o : ∀ i, Basis (Fin (finrank ℚ (K i))) ℤ (𝓞 (K i))}
    (h : Poly Γ fun i => mulTable (o i)) :
    @Poly Γ K (fun i => @encK _ _ _ (based (o i))) fun _ => 1 := by
  let _ i := based (o i)
  have same i : (Algebra.traceMatrix ℚ (basisQ (K i)))⁻¹ = (Algebra.traceMatrix ℚ fun j => (o i j : K i))⁻¹ :=
    congrArg (fun b => (Algebra.traceMatrix ℚ b)⁻¹) (funext basisQ_apply)
  exact (poly_one_of_data (h.mk (Poly.mk ((poly_traceMatrix_inv h).congr same) (.const 0)))).resize
    (((PBd.const _).mul (h.leafCount.pow 3)).of_le fun i => leafCount_one_based_le (o i))

end QL.NumberFields
