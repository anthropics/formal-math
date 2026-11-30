/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Weyl
public import QL.P01.Weyl.Standard
public import QL.P01.Weyl.Places
public import QL.Lattice.Hermitian.Product.Family
import QL.P01.Weyl.Word
import QL.P01.Weyl.Tab
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Tensor.Exterior
import QL.LinAlg.Tensor.Family
import QL.Lattice.Hermitian.Product.Wedge

/-! # Weyl modules (Definition 15.10, Lemma 20.10 (b)) -/

public section

namespace QL

open Matrix NumberField Module

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {δ : ℕ} {ι : Type} [Fintype ι] {d : ι → ℕ} {ν : Shape δ}

/-- PAPER. Definition 15.10, third item: `wordVal d x` is the tensor `⨂_i (x_1 ∧ ⋯ ∧ x_(d i))` of the columns of `x`. -/
theorem piVec_wedge {R : Type*} [CommRing R] (h : ∀ i, d i ≤ δ) (x : Matrix (Fin δ) (Fin δ) R) :
    (tensorOfFamily fun i => wedge fun r => x.col (Fin.castLE (h i) r)) = wordVal d x := rfl

theorem fg_wordMod {W : ι → Submodule (𝓞 E) (Fin δ → E)} (h : ∀ i, (W i).FG) : (wordMod d W).FG :=
  fg_tensorSpanOfFamily fun i => fg_wedgeSpan (h i)

/-- `𝒯 = ⨂_i ∧^(d i) U` is the tensor product of the exterior powers. -/
theorem HermitianLattice.word_eq_pi (U : HermitianLattice E (Fin δ) 𝕜) (d : ι → ℕ) :
    U.word d = .pi fun i => U.wedge (d i) := rfl

theorem idealPow_add (𝔞 : Fin δ → FractionalIdealOf E) (σ σ' : Fin δ → ℕ) :
    idealPow 𝔞 (σ + σ') = idealPow 𝔞 σ * idealPow 𝔞 σ' := by
  simp [idealPow, pow_add, Finset.prod_mul_distrib]

theorem idealPow_sum (𝔞 : Fin δ → FractionalIdealOf E) (σ : ι → Fin δ → ℕ) :
    idealPow 𝔞 (∑ i, σ i) = ∏ i, idealPow 𝔞 (σ i) := by
  simp only [idealPow, Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm

theorem prod_pow_wt {M : Type*} [CommMonoid M] (x : Fin δ → M) (A : Word δ d) :
    ∏ a, x a ^ A.wt a = ∏ i, ∏ a ∈ (A i).1, x a := by
  simp only [Word.wt, Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  simp [QL.indicatorVector]

/-- An integer matrix that keeps the ideals carries `⨁ 𝔟_i e_i` to `⨁ 𝔠_j e_j`. -/
theorem intCast_mulVec_mem_idealPi {κ τ : Type} [Fintype κ] {𝔟 : κ → FractionalIdealOf E} {𝔠 : τ → FractionalIdealOf E}
    {π : Matrix τ κ ℤ} (hπ : ∀ j i, π j i ≠ 0 → 𝔠 j = 𝔟 i) {x : κ → E} (hx : x ∈ directSumOfIdeals 𝔟) :
    π.map Int.cast *ᵥ x ∈ directSumOfIdeals 𝔠 := by
  refine mem_directSumOfIdeals.2 fun j => (𝔠 j : Submodule (𝓞 E) E).sum_mem fun i _ => ?_
  by_cases h0 : π j i = 0
  · simp [h0]
  · simpa [hπ j i h0] using zsmul_mem (S := Submodule (𝓞 E) E) (K := 𝔟 i) (mem_directSumOfIdeals.1 hx i) (π j i)

/-- A module with a pseudo-basis of columns of `γ` is the image of `⨁ 𝔟_k e_k` under `γ`. -/
theorem IsPseudoBasis.eq_mapMat_col {κ : Type} {X : Submodule (𝓞 E) (κ → E)} {𝔟 : ι → FractionalIdealOf E}
    {γ : Matrix κ ι E} (b : IsPseudoBasis X 𝔟 γ.col) : X = QL.imageUnder γ (directSumOfIdeals 𝔟) := b.eq_imageUnder

variable [DecidableEq ι]

instance (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (d : ι → ℕ) : (U.word d).Full :=
  inferInstanceAs (HermitianLattice.pi fun i => U.wedge (d i)).Full

theorem isPseudoBasis_idealPi_col {𝔟 : ι → FractionalIdealOf E} (h : ∀ i, 𝔟 i ≠ 0) :
    IsPseudoBasis (directSumOfIdeals 𝔟) 𝔟 (1 : Matrix ι ι E).col := by
  convert isPseudoBasis_directSumOfIdeals h using 2 with i
  exact funext fun j => by simp [one_apply, Pi.single_apply]

theorem isUnit_wordMat {γ : Matrix (Fin δ) (Fin δ) E} (h : IsUnit γ) : IsUnit (wordMat d γ) :=
  mat_wordRep (d := d) γ ▸ (wordRep δ d).isUnit_mat h

namespace Metric

variable {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : Rep δ ι} {ρ' : Rep δ κ} (h : Metric E (Fin δ) 𝕜)

/-- The metric that `h` induces on the space of a representation. -/
@[expose] noncomputable def rep (ρ : Rep δ ι) : Metric E ι 𝕜 :=
  ⟨fun v => ρ.mat (h.gram v), fun v => ρ.posDef_mat (h.posDef v),
    fun v => (congrArg _ (h.gram_star v)).trans (ρ.mat_transpose _)⟩

theorem rep_wordRep (d : ι → ℕ) : h.rep (wordRep δ d) = h.word d := Metric.ext (funext fun _ => mat_wordRep _)

theorem rep_kron (ρ : Rep δ ι) (ρ' : Rep δ κ) : h.rep (ρ.kron ρ') = (h.rep ρ).kron (h.rep ρ') :=
  Metric.ext (funext fun _ => ρ.mat_kron ρ' _)

theorem rep_pi {σ : ι → Type} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] (ρ : ∀ i, Rep δ (σ i)) :
    h.rep (.pi ρ) = .pi fun i => h.rep (ρ i) := Metric.ext (funext fun _ => Rep.mat_pi ..)

theorem reindex_rep {e : ι ≃ κ} (he : ρ.Reindex ρ' e) : (h.rep ρ).reindex e = h.rep ρ' := by
  exact Metric.ext (funext fun v => (he.symm.mat_eq (h.gram v)).symm)

end Metric

variable [NumberField E]

variable {U : HermitianLattice E (Fin δ) 𝕜} {𝔞 : Fin δ → FractionalIdealOf E}

theorem mem_weylLattice {x : Tab ν → E} :
    x ∈ (weylLattice ν U).carrierModule ↔ x ∈ (U.word ν.len).carrierModule ∧ x ∈ V ν E := Iff.rfl

theorem weylLattice_h : (weylLattice ν U).metric = U.metric.word ν.len := rfl

theorem isSat_weylLattice : (U.word ν.len).IsSaturated (weylLattice ν U).carrierModule := isSaturated_inf ..

theorem span_weylLattice [U.Full] : (weylLattice ν U).span = V ν E := (U.word ν.len).span_saturatedCut _

/-- (20.2), first equality: `rk L_ν = dim V_ν`. -/
theorem rk_weylLattice [U.Full] : (weylLattice ν U).rank = dimV ν :=
  (congrArg (fun S : Submodule E (Tab ν → E) => finrank E S) span_weylLattice).trans finrank_V

/-- PAPER. For Definition 15.10, with (Irreducibility) of Fact 20.2: over every field `K ⊇ E`, as at a place, `L_ν`
spans `V_ν(K)`. -/
theorem fiber_weylLattice [U.Full] {K : Type} [Field K] [CharZero K] (f : E →+* K) :
    (weylLattice ν U).fiber f = V ν K := by
  refine le_antisymm (Submodule.span_le.2 ?_) (extQ_VW.ge.trans (extQ_le_iff.2 fun x hx => ?_))
  · rintro _ ⟨x, hx, rfl⟩
    exact comp_mem_V f hx.2
  · obtain ⟨n, hn, h⟩ := exists_nsmul_mem (X := (weylLattice ν U).carrierModule)
      (span_weylLattice.ge (extQ_VW.le (ratCast_mem_extQ hx)))
    exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hn : (n : K) ≠ 0)).1
      (Submodule.subset_span ⟨_, h, funext fun A => by simp⟩)

/-! ### Pseudo-bases -/

/-- For `U = ⨁ 𝔞_a γ e_a` we have `⨂ ∧^(d i) U = ⨁ 𝔞^σ(A) γ e_A`. -/
theorem IsPseudoBasis.word {X : Submodule (𝓞 E) (Fin δ → E)} {γ : Matrix (Fin δ) (Fin δ) E}
    (b : IsPseudoBasis X 𝔞 γ.col) (d : ι → ℕ) :
    IsPseudoBasis (wordMod d fun _ => X) (fun A : Word δ d => idealPow 𝔞 A.wt) (wordMat d γ).col := by
  simpa only [idealPow, prod_pow_wt, funext (wedge_col γ _)] using! IsPseudoBasis.pi fun i => b.wedge (d i)

theorem wordMod_idealPi (h : ∀ a, 𝔞 a ≠ 0) :
    (wordMod d fun _ => directSumOfIdeals 𝔞) = directSumOfIdeals fun A : Word δ d => idealPow 𝔞 A.wt := by
  rw [((isPseudoBasis_idealPi_col h).word d).eq_mapMat_col, wordMat_one, imageUnder_one]

theorem HermitianLattice.exists_isPseudoBasis_col (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] :
    ∃ (𝔞 : Fin δ → FractionalIdealOf E) (γ : Matrix (Fin δ) (Fin δ) E),
      IsUnit γ ∧ IsPseudoBasis U.carrierModule 𝔞 γ.col := by
  have h := exists_isPseudoBasis U.finitelyGenerated
  rw [show QL.moduleRank U.carrierModule = δ from U.rk_fin] at h
  obtain ⟨𝔞, e, b⟩ := h
  exact ⟨𝔞, (of e)ᵀ, linearIndependent_cols_iff_isUnit.1 b.indep, b⟩

/-! ### The module that a representation makes from a module -/

section Carries

variable {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] {ρ : Rep δ ι} {ρ' : Rep δ κ}
  {M : Submodule (𝓞 E) (Fin δ → E)} {T : Submodule (𝓞 E) (ι → E)} {T' : Submodule (𝓞 E) (κ → E)}
  {γ : Matrix (Fin δ) (Fin δ) E}

/-- `T` is the module that `ρ` makes from `X`: for `X = ⨁ 𝔞_a γ e_a` it is `⨁ 𝔞^σ(i) ρ(γ) e_i`. -/
@[expose] def Rep.Carries (ρ : Rep δ ι) (X : Submodule (𝓞 E) (Fin δ → E)) (T : Submodule (𝓞 E) (ι → E)) : Prop :=
  ∀ (𝔞 : Fin δ → FractionalIdealOf E) (γ : Matrix (Fin δ) (Fin δ) E), IsPseudoBasis X 𝔞 γ.col →
    T = imageUnder (ρ.mat γ) (directSumOfIdeals fun i => idealPow 𝔞 (ρ.wt i))

theorem carries_word (d : ι → ℕ) : (wordRep δ d).Carries M (wordMod d fun _ => M) := fun _ _ b =>
  (b.word d).eq_mapMat_col.trans (by rw [mat_wordRep]; rfl)

theorem Rep.Carries.isPseudoBasis (h : ρ.Carries M T) (b : IsPseudoBasis M 𝔞 γ.col) :
    IsPseudoBasis T (fun i => idealPow 𝔞 (ρ.wt i)) (ρ.mat γ).col := by
  rw [h _ _ b]
  exact .of_imageUnder (fun _ => idealPow_ne_zero b.ne _)
    (mulVec_injective_iff_isUnit.2 (ρ.isUnit_mat (linearIndependent_cols_iff_isUnit.1 b.indep)))

theorem Rep.Carries.kron (h : ρ.Carries M T) (h' : ρ'.Carries M T') : (ρ.kron ρ').Carries M (tensorSpan T T') := by
  refine fun 𝔞 γ b => IsPseudoBasis.eq_mapMat_col ?_
  have := (h.isPseudoBasis b).tensor (h'.isPseudoBasis b)
  simp only [← idealPow_add] at this
  rw [Rep.mat_kron]
  exact this

theorem Rep.Carries.pi {J : Type} [Fintype J] [DecidableEq J] {σ : J → Type} [∀ j, Fintype (σ j)]
    [∀ j, DecidableEq (σ j)] {ρ : ∀ j, Rep δ (σ j)} {T : ∀ j, Submodule (𝓞 E) (σ j → E)}
    (h : ∀ j, (ρ j).Carries M (T j)) : (Rep.pi ρ).Carries M (tensorSpanOfFamily T) := by
  refine fun 𝔞 γ b => IsPseudoBasis.eq_mapMat_col ?_
  have := IsPseudoBasis.pi fun j => (h j).isPseudoBasis b
  simp only [← idealPow_sum] at this
  rw [Rep.mat_pi]
  exact this

omit [NumberField E] in
private theorem Rep.Reindex.comp_mem_mapMat {e : ι ≃ κ} (he : ρ.Reindex ρ' e) {y : κ → E}
    (hy : y ∈ imageUnder (ρ'.mat γ) (directSumOfIdeals fun j => idealPow 𝔞 (ρ'.wt j))) :
    y ∘ e ∈ imageUnder (ρ.mat γ) (directSumOfIdeals fun i => idealPow 𝔞 (ρ.wt i)) := by
  obtain ⟨z, hz, rfl⟩ := mem_imageUnder.1 hy
  refine mem_imageUnder.2 ⟨z ∘ e, mem_directSumOfIdeals.2 fun i => he.wt i ▸ mem_directSumOfIdeals.1 hz (e i), ?_⟩
  rw [he.mat_eq, submatrix_mulVec_equiv, Function.comp_assoc, e.self_comp_symm, Function.comp_id]

omit [NumberField E] in
theorem Rep.Carries.reindex (h : ρ.Carries M T) {e : ι ≃ κ} (he : ρ.Reindex ρ' e) (hT : ∀ y, y ∈ T' ↔ y ∘ e ∈ T) :
    ρ'.Carries M T' := by
  refine fun 𝔞 γ b => Submodule.ext fun y => ?_
  rw [hT, h _ _ b]
  refine ⟨fun h => ?_, he.comp_mem_mapMat⟩
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using he.symm.comp_mem_mapMat h

theorem Rep.Reindex.carries {d : τ → ℕ} {e : Word δ d ≃ ι} (he : (wordRep δ d).Reindex ρ e) :
    ρ.Carries U.carrierModule ((U.word d).reindex e).carrierModule :=
  (carries_word d).reindex he fun _ => HermitianLattice.mem_reindex _

variable [U.Full]

theorem Rep.Carries.unique (h : ρ.Carries U.carrierModule T) {T₁ : Submodule (𝓞 E) (ι → E)}
    (h₁ : ρ.Carries U.carrierModule T₁) : T = T₁ :=
  let ⟨_, _, _, b⟩ := U.exists_isPseudoBasis_col
  (h _ _ b).trans (h₁ _ _ b).symm

theorem Rep.Carries.mem_iff (h : ρ.Carries U.carrierModule T) {d : τ → ℕ} {e : Word δ d ≃ ι}
    (he : (wordRep δ d).Reindex ρ e) (x : ι → E) : x ∈ T ↔ x ∘ e ∈ (U.word d).carrierModule :=
  h.unique he.carries ▸ HermitianLattice.mem_reindex _

theorem Rep.Carries.span_eq (h : ρ.Carries U.carrierModule T) : Submodule.span E (T : Set (ι → E)) = ⊤ := by
  obtain ⟨_, _, _, b⟩ := U.exists_isPseudoBasis_col
  rw [(h.isPseudoBasis b).span_eq]
  exact (h.isPseudoBasis b).indep.span_eq_top_of_card_eq_finrank' (by simp)

/-- After Definition 20.4: a natural map keeps the modules, as it commutes with `γ` and keeps weights. -/
theorem IsEquivariant.mulVec_mem {π : Matrix κ ι ℤ} (hπ : IsEquivariant ρ ρ' (π.map (Int.cast : ℤ → E)))
    (h : ρ.Carries U.carrierModule T) (h' : ρ'.Carries U.carrierModule T') {x : ι → E} (hx : x ∈ T) :
    π.map Int.cast *ᵥ x ∈ T' := by
  obtain ⟨_, _, _, b⟩ := U.exists_isPseudoBasis_col
  obtain ⟨y, hy, rfl⟩ := mem_imageUnder.1 ((h _ _ b).le hx)
  refine (h' _ _ b).ge (mem_imageUnder.2 ⟨_, intCast_mulVec_mem_idealPi (π := π)
    (fun _ _ h0 => congrArg (idealPow _) (hπ.wt_eq (Int.cast_ne_zero.2 h0))) hy, ?_⟩)
  rw [mulVec_mulVec, mulVec_mulVec, hπ.mul_mat]

end Carries

/-! ### The Weyl module in the coordinates `x_Q` -/

variable {h : Metric E (Fin δ) 𝕜}

/-- Proof of 20.10 (b), last sentence: the first condition is necessary, as `𝒯_ν(U) = ⨁ 𝔞^σ(A) e_A`. -/
private theorem coord_mem (h𝔞 : ∀ a, 𝔞 a ≠ 0) {x : Tab ν → E} (hx : x ∈ (weylLattice ν (.ofIdeals 𝔞 h)).carrierModule)
    (Q : SST ν) :
    x Q.1 ∈ idealPow 𝔞 Q.1.wt := mem_directSumOfIdeals.1 ((wordMod_idealPi h𝔞).le hx.1) Q.1

/-- Proof of 20.10 (b), last sentence: the second condition is sufficient, as the `b_Q` are weight vectors with integral
coordinates. -/
private theorem bMat_mulVec_mem_weyl (h𝔞 : ∀ a, 𝔞 a ≠ 0) {z : SST ν → E} (hz : ∀ Q, z Q ∈ idealPow 𝔞 Q.1.wt) :
    (bMat ν).map Int.cast *ᵥ z ∈ (weylLattice ν (.ofIdeals 𝔞 h)).carrierModule :=
  ⟨(wordMod_idealPi h𝔞).ge (intCast_mulVec_mem_idealPi
    (fun _ _ h0 => congrArg (idealPow 𝔞) (wt_eq_of_bVec_ne_zero h0)) (mem_directSumOfIdeals.2 hz)), bMat_mulVec_mem z⟩

omit [NumberField E] in
private theorem forall_mem_idealPow_iff (z : SST ν → E) :
    (∀ Q : SST ν, ((bMat ν).map Int.cast *ᵥ z) Q.1 ∈ idealPow 𝔞 Q.1.wt) ↔ ∀ Q : SST ν, z Q ∈ idealPow 𝔞 Q.1.wt :=
  SsCoord.forall_mem_iff (fun σ => (idealPow 𝔞 σ : Submodule (𝓞 E) E).toAddSubgroup) z

/-- Lemma 20.10 (b): `x ∈ V_ν(E)` lies in `L_ν(U)` if and only if `x_Q ∈ 𝔞^σ(Q)` for all `Q`. -/
theorem mem_weylLattice_ofIdeals (h𝔞 : ∀ a, 𝔞 a ≠ 0) {x : Tab ν → E} (hx : x ∈ V ν E) :
    x ∈ (weylLattice ν (.ofIdeals 𝔞 h)).carrierModule ↔ ∀ Q : SST ν, x Q.1 ∈ idealPow 𝔞 Q.1.wt := by
  obtain ⟨z, rfl⟩ := SsCoord.exists_eq hx
  exact ⟨coord_mem h𝔞, fun h => bMat_mulVec_mem_weyl h𝔞 ((forall_mem_idealPow_iff z).1 h)⟩

/-- Lemma 20.10 (b): `L_ν(U) = ⨁_Q 𝔞^σ(Q) b_Q`. The `e_a` are the standard basis vectors, so that `U = ⨁ 𝔞_a e_a` is
`HermitianLattice.ofIdeals 𝔞 h`. -/
theorem isPseudoBasis_bVec (h𝔞 : ∀ a, 𝔞 a ≠ 0) : IsPseudoBasis (weylLattice ν (.ofIdeals 𝔞 h)).carrierModule
    (fun Q : SST ν => idealPow 𝔞 Q.1.wt) fun Q A => (bVec Q.1 A : E) := by
  have b : IsPseudoBasis _ (fun Q : SST ν => idealPow 𝔞 Q.1.wt) ((bMat ν).map Int.cast).col :=
    ⟨fun Q => idealPow_ne_zero h𝔞 _, linearIndependent_bVec, rfl⟩
  refine ⟨b.ne, b.indep, Eq.trans (le_antisymm (fun x hx => ?_) ?_) b.eq_mapMat_col.symm⟩
  · obtain ⟨z, rfl⟩ := SsCoord.exists_eq hx.2
    exact mem_imageUnder.2 ⟨z, mem_directSumOfIdeals.2 ((forall_mem_idealPow_iff z).1 (coord_mem h𝔞 hx)), rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact bMat_mulVec_mem_weyl h𝔞 (mem_directSumOfIdeals.1 hz)

/-- PAPER. Lemma 20.10 (b), before `U ⊗ E` is identified with `E^δ`: `L_ν(U) = ⨁_Q 𝔞^σ(Q) b_Q` for `U = ⨁ 𝔞_a e_a`, the
`e_a` being the columns of `γ`. -/
theorem IsPseudoBasis.weylLattice {γ : Matrix (Fin δ) (Fin δ) E}
    (b : IsPseudoBasis U.carrierModule 𝔞 γ.col) (ν : Shape δ) : IsPseudoBasis (weylLattice ν U).carrierModule
      (fun Q : SST ν => idealPow 𝔞 Q.1.wt) fun Q => wordMat ν.len γ *ᵥ fun A => (bVec Q.1 A : E) := by
  have hγ : IsUnit γ := linearIndependent_cols_iff_isUnit.1 b.indep
  have hi : wordMat ν.len γ⁻¹ * wordMat ν.len γ = 1 := by
    rw [← wordMat_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hγ), wordMat_one]
  have hu : IsUnit (wordMat ν.len γ) := isUnit_wordMat hγ
  have hV (γ : Matrix (Fin δ) (Fin δ) E) {x : Tab ν → E} (hx : x ∈ V ν E) : wordMat ν.len γ *ᵥ x ∈ V ν E := by
    rw [← mat_wordRep]
    exact invariant_VW.mulVec_mem γ hx
  have e (x) : wordMat ν.len γ *ᵥ x ∈ (QL.weylLattice ν U).carrierModule ↔
      x ∈ (QL.weylLattice ν (.ofIdeals 𝔞 U.metric)).carrierModule := by
    rw [mem_weylLattice, mem_weylLattice]
    refine and_congr ?_ ⟨fun hx => by simpa only [mulVec_mulVec, hi, one_mulVec] using hV γ⁻¹ hx, hV γ⟩
    have h := SetLike.ext_iff.1 ((b.word ν.len).preimageUnder_eq.trans (wordMod_idealPi b.ne).symm) x
    rw [mem_preimageUnder] at h
    exact h
  have e' : (QL.weylLattice ν U).carrierModule =
      QL.imageUnder (wordMat ν.len γ) (QL.weylLattice ν (.ofIdeals 𝔞 U.metric)).carrierModule := by
    ext y
    obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 hu y
    rw [e, mem_imageUnder]
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hx, h⟩ => mulVec_injective_iff_isUnit.2 hu h ▸ hx⟩
  rw [e']
  exact (isPseudoBasis_bVec b.ne).imageUnder ((linearIndependent_bVec (F := E)).map' (wordMat ν.len γ).mulVecLin
    (LinearMap.ker_eq_bot.2 fun _ _ h => mulVec_injective_iff_isUnit.2 hu h))

/-- In the basis `(y_Q)` the Weyl module is `⨁_Q 𝔞^σ(Q) e_Q`. -/
theorem comapMat_yMat (h𝔞 : ∀ a, 𝔞 a ≠ 0) :
    preimageUnder ((yMat ν).map Int.cast) (weylLattice ν (.ofIdeals 𝔞 h)).carrierModule =
      directSumOfIdeals fun Q : SST ν => idealPow 𝔞 Q.1.wt := by
  ext z
  simp only [mem_preimageUnder, mem_weylLattice_ofIdeals h𝔞 (yMat_mulVec_mem z), yMat_mulVec_apply,
    mem_directSumOfIdeals]

/-- `L_ν(U)` in the basis `(y_Q)` of `V_ν`, where it has full rank. -/
@[expose] noncomputable def weylFull (ν : Shape δ) (U : HermitianLattice E (Fin δ) 𝕜) : HermitianLattice E (SST ν) 𝕜 :=
  (weylLattice ν U).pull ((yMat ν).map Int.cast) yMat_injective

instance [U.Full] : (weylFull ν U).Full := HermitianLattice.full_pull _ _ (range_yMat.trans span_weylLattice.symm).le

end QL
