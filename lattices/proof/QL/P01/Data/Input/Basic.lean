/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Data
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.NumberTheory.NumberField.FractionalIdeal
import QL.LinAlg.Canonical.Relations
import QL.NumberField.RealSubfield.PrimeTwo
import QL.NumberField.Ideal.Basic
import QL.Lattice.Hermitian.Product.Wedge

/-! # Lattices given by ideals and a Gram matrix; `ℤ`-bases of `𝓞`-modules (Definition C.2) -/

public section

namespace QL

open NumberField Module

variable {E : Type} [Field E] {ι : Type}

noncomputable instance instEncSatRealOfFintype [NumberField E] [Enc E] [QCoord E] [Enumeration ι] [Enc ι] [Fintype ι]
    {M : HermitianLattice E ι} : Enc M.Saturated := ⟨fun W => enc W.1⟩

/-- `|x| ≤ Y` in the notation of Definition C.2: all entries are at most `Y` in absolute value at all places. -/
@[expose] def PlaceLe (x : ι → E) (Y : ℝ) : Prop := ∀ (v : Place E) i, |v (x i)| ≤ Y

/-- A metric determines its matrix over `E`. -/
theorem Metric.Over.unique [NumberField E] [IsTotallyReal E] {h : Metric E ι} {G G' : Matrix ι ι E} (hG : h.Over G)
    (hG' : h.Over G') : G = G' :=
  have ⟨v⟩ : Nonempty (Place E) := inferInstance
  Matrix.map_injective v.injective ((hG v).symm.trans (hG' v))

/-- The submodule is finitely generated. -/
class IsFG {V : Type} [AddCommGroup V] [Module (𝓞 E) V] (X : Submodule (𝓞 E) V) : Prop where
  fg : X.FG

instance (M : HermitianLattice E ι) : IsFG M.carrierModule := ⟨M.finitelyGenerated⟩

theorem coe_idealOf [NumberField E] {I : Submodule (𝓞 E) E} (h : I.FG) : (idealOf I : Submodule (𝓞 E) E) = I :=
  congrArg Subtype.val (dite_eq_left (FractionalIdeal.isFractional_of_fg h))

namespace LatData

variable (U : LatData E ι) [NumberField E] [Fintype ι]

@[simp] theorem lat_mod : U.lat.carrierModule = directSumOfIdeals U.ideal := rfl

@[simp] theorem lat_h : U.lat.metric = U.h := rfl

theorem isPseudoBasis [DecidableEq ι] : IsPseudoBasis U.lat.carrierModule U.ideal fun i => Pi.single i 1 :=
  isPseudoBasis_directSumOfIdeals U.ne

end LatData

section ZBasis

variable [NumberField E] {V : Type} [AddCommGroup V] [Module ℚ V] [Module (𝓞 E) V] [QCoord V] {X : Submodule (𝓞 E) V}

omit [Module ℚ V] [QCoord V] in
theorem fg_restrictScalars (hX : X.FG) : (X.restrictScalars ℤ).FG := hX.restrictScalars

theorem zb_mem (hX : X.FG) (i) : zb X i ∈ X := (isBasis_zBasis (fg_restrictScalars hX)).mem i

theorem span_int_zb (hX : X.FG) : Submodule.span ℤ (Set.range (zb X)) = X.restrictScalars ℤ :=
  (isBasis_zBasis (fg_restrictScalars hX)).spannedLattice_eq

theorem span_zb (hX : X.FG) : Submodule.span (𝓞 E) (Set.range (zb X)) = X :=
  le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 (zb_mem hX))) fun _ hx =>
    Submodule.span_le_restrictScalars ℤ _ _ (span_int_zb hX ▸ hx)

end ZBasis

/-- The product `𝔞 X` of a fractional ideal and a module, such as `𝓞^♯ M`. -/
@[expose] noncomputable def idealSmul (𝔞 : FractionalIdealOf E) (X : Submodule (𝓞 E) (ι → E)) :
    Submodule (𝓞 E) (ι → E) :=
  (𝔞 : Submodule (𝓞 E) E) • X

theorem smul_mem_idealSmul {𝔞 : FractionalIdealOf E} {X : Submodule (𝓞 E) (ι → E)} {a : E} {x : ι → E} (ha : a ∈ 𝔞)
    (hx : x ∈ X) : a • x ∈ idealSmul 𝔞 X := Submodule.smul_mem_smul ha hx

theorem idealSmul_le {𝔞 : FractionalIdealOf E} {X Y : Submodule (𝓞 E) (ι → E)} :
    idealSmul 𝔞 X ≤ Y ↔ ∀ a ∈ 𝔞, ∀ x ∈ X, a • x ∈ Y := Submodule.smul_le

theorem idealSmul_one (X : Submodule (𝓞 E) (ι → E)) : idealSmul 1 X = X :=
  le_antisymm (idealSmul_le.2 fun _ ha _ hx => X.smul_mem ⟨_, isIntegral_iff_mem_one.2 ha⟩ hx) fun x hx =>
    one_smul E x ▸ smul_mem_idealSmul (isIntegral_iff_mem_one.1 isIntegral_one) hx

/-- Lemma C.6 (a): `𝓞^♯ M = ⨁ 𝓞^♯ 𝔞_i e_i`, for any ideal in the place of `𝓞^♯`. -/
theorem idealSmul_idealPi [Fintype ι] (𝔟 : FractionalIdealOf E) (𝔞 : ι → FractionalIdealOf E) :
    idealSmul 𝔟 (directSumOfIdeals 𝔞) = directSumOfIdeals fun i => 𝔟 * 𝔞 i := by
  classical
  refine le_antisymm (idealSmul_le.2 fun b hb x hx => mem_directSumOfIdeals.2 fun i =>
    FractionalIdeal.mul_mem_mul hb (mem_directSumOfIdeals.1 hx i)) fun x hx => ?_
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun i _ => FractionalIdeal.mul_induction_on (C := fun c => Pi.single i c ∈ _)
    (mem_directSumOfIdeals.1 hx i)
    (fun b hb a ha => ?_) fun c d hc hd => Pi.single_add (f := fun _ => E) i c d ▸ add_mem hc hd
  rw [← smul_eq_mul, Pi.single_smul]
  exact smul_mem_idealSmul hb (single_mem_directSumOfIdeals ha)

variable [NumberField E]

theorem zrk_eq [Fintype ι] {X : Submodule (𝓞 E) (ι → E)} (hX : X.FG) : zrk X = moduleRank X * finrank ℚ E := by
  have := Module.Finite.of_fg (fg_restrictScalars hX)
  have e : Submodule.span ℚ (X.restrictScalars ℤ : Set (ι → E)) =
      (Submodule.span E (X : Set (ι → E))).restrictScalars ℚ := by
    refine le_antisymm (Submodule.span_le_restrictScalars ℚ E _) fun x hx => ?_
    obtain ⟨d, hd, h⟩ := exists_nsmul_mem hx
    rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ] at h
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hd)).1 (Submodule.subset_span h)
  rw [zrk, ← Submodule.finrank_span_eq_finrank (A := ℚ), e, mul_comm]
  exact (finrank_mul_finrank ℚ E (Submodule.span E (X : Set (ι → E)))).symm

theorem fg_coe_ideal (𝔞 : FractionalIdealOf E) : (𝔞 : Submodule (𝓞 E) E).FG :=
  (Submodule.fg_top _).1 ((FractionalIdeal.isNoetherian 𝔞).noetherian ⊤)

theorem zrk_ideal {𝔞 : FractionalIdealOf E} (h : 𝔞 ≠ 0) : zrk (𝔞 : Submodule (𝓞 E) E) = finrank ℚ E :=
  (fractionalIdeal_rank E (Units.mk0 𝔞 h)).trans (RingOfIntegers.rank E)

/-! ## Modules between `𝔭U` and `U` have the span of `U` -/

namespace Residue

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {q : Ideal R} {U : Submodule R V}

theorem mk_eq_zero {x : U} : (Submodule.Quotient.mk x : Residue q U) = 0 ↔ x.1 ∈ q • U := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff]

theorem smul_le_preimage {S : Submodule (R ⧸ q) (Residue q U)} : q • U ≤ preimage q U S := fun x hx =>
  mem_preimage.2 ⟨Submodule.smul_le_right hx, by rw [mk_eq_zero.2 hx]; exact S.zero_mem⟩

end Residue

variable {p : Ideal (𝓞 E)}

theorem ne_bot_of_isMaximal [p.IsMaximal] : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField E)

variable [Fintype ι]

theorem span_ideal_smul (hp : p ≠ ⊥) (X : Submodule (𝓞 E) (ι → E)) :
    Submodule.span E ((p • X : Submodule (𝓞 E) (ι → E)) : Set (ι → E)) = Submodule.span E (X : Set (ι → E)) :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono Submodule.smul_le_right) (moduleRank_ideal_smul hp)

theorem HermitianLattice.span_modif {𝕜 : Type} [RCLike 𝕜] {U : HermitianLattice E ι 𝕜} [p.IsMaximal]
    (S : Submodule (𝓞 E ⧸ p) (U.Residue p)) :
    U.span = (U.modif p S).span :=
  le_antisymm ((span_ideal_smul ne_bot_of_isMaximal _).ge.trans (Submodule.span_mono Residue.smul_le_preimage))
    (Submodule.span_mono Residue.preimage_le)

end QL
