/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Product.Facts
public import QL.Lattice.Hermitian.Module.PseudoBasis
public import QL.Lattice.Hermitian.Metric.Basic
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Tensor.Two
import QL.NumberField.Place.Span

/-! # The tensor product of two lattices -/

public section

namespace QL

open NumberField Matrix
open scoped Kronecker

variable {E K 𝕜 : Type} [Field E] [Field K] [RCLike 𝕜] {ι κ : Type}

theorem atPlace_tensorOfTwo (v : E →+* K) (x : ι → E) (y : κ → E) :
    atPlace v (tensorOfTwo x y) = tensorOfTwo (atPlace v x) (atPlace v y) := castVec_tensorOfTwo v x y

theorem spanAt_tensorSpan (X : Submodule (𝓞 E) (ι → E)) (Y : Submodule (𝓞 E) (κ → E)) (v : E →+* K) :
    spanAt (tensorSpan X Y) v = tensorSpan (spanAt X v) (spanAt Y v) := by
  rw [tensorSpan, tensorBy, spanAt_span, spanAt_eq, spanAt_eq, tensorSpan, tensorBy_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, atPlace_tensorOfTwo v x y⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, y, hy, rfl⟩, atPlace_tensorOfTwo v x y⟩

theorem span_tensorSpan (X : Submodule (𝓞 E) (ι → E)) (Y : Submodule (𝓞 E) (κ → E)) :
    Submodule.span E (tensorSpan X Y : Set (ι × κ → E)) =
      tensorSpan (Submodule.span E (X : Set (ι → E))) (Submodule.span E (Y : Set (κ → E))) := by
  simpa only [spanAt_id] using spanAt_tensorSpan X Y (.id E)

theorem tensorSpan_imageUnder {σ τ : Type} [Fintype σ] [Fintype τ] (A : Matrix ι σ E) (B : Matrix κ τ E)
    (X : Submodule (𝓞 E) (σ → E)) (Y : Submodule (𝓞 E) (τ → E)) :
    tensorSpan (imageUnder A X) (imageUnder B Y) = imageUnder (A ⊗ₖ B) (tensorSpan X Y) :=
  tensorSpan_map A B X Y

theorem tensorSpan_directSumOfIdeals [Fintype ι] [Fintype κ] (𝔞 : ι → FractionalIdealOf E)
    (𝔟 : κ → FractionalIdealOf E) :
    tensorSpan (directSumOfIdeals 𝔞) (directSumOfIdeals 𝔟) = directSumOfIdeals fun p : ι × κ => 𝔞 p.1 * 𝔟 p.2 := by
  classical
  refine le_antisymm (Submodule.span_le.2 ?_) (directSumOfIdeals_le fun p a ha => ?_)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact mem_directSumOfIdeals.2 fun p => FractionalIdeal.mul_mem_mul (mem_directSumOfIdeals.1 hx _)
      (mem_directSumOfIdeals.1 hy _)
  · refine FractionalIdeal.mul_induction_on ha (fun a ha b hb => ?_) fun a b ha hb => by
      simpa only [Pi.single_add] using add_mem ha hb
    have : (Pi.single p (a * b) : ι × κ → E) = tensorOfTwo (Pi.single p.1 a) (Pi.single p.2 b) := by
      ext q
      simp only [tensorOfTwo_apply, Pi.single_apply, Prod.ext_iff]
      grind
    exact this ▸ mem_tensorBy (single_mem_directSumOfIdeals ha) (single_mem_directSumOfIdeals hb)

theorem IsPseudoBasis.tensor [NumberField E] {σ τ : Type} [Fintype ι] [Fintype κ] [Fintype σ] [Fintype τ]
    {X : Submodule (𝓞 E) (ι → E)} {Y : Submodule (𝓞 E) (κ → E)} {𝔞 : σ → FractionalIdealOf E} {e : σ → ι → E}
    {𝔟 : τ → FractionalIdealOf E} {f : τ → κ → E} (b : IsPseudoBasis X 𝔞 e) (b' : IsPseudoBasis Y 𝔟 f) :
    IsPseudoBasis (tensorSpan X Y) (fun p : σ × τ => 𝔞 p.1 * 𝔟 p.2) fun p => tensorOfTwo (e p.1) (f p.2) := by
  rw [b.eq_imageUnder, b'.eq_imageUnder, tensorSpan_imageUnder, tensorSpan_directSumOfIdeals]
  exact (of_imageUnder (fun p : σ × τ => mul_ne_zero (b.ne p.1) (b'.ne p.2))
    (Matrix.injective_kronecker_mulVec (mulVec_injective_iff.2 b.indep) (mulVec_injective_iff.2 b'.indep)) :)

variable [Fintype ι] [Fintype κ]

instance [DecidableEq ι] [DecidableEq κ] (M : HermitianLattice E ι 𝕜) (M' : HermitianLattice E κ 𝕜) [M.Full] [M'.Full] :
    (M.tensor M').Full :=
  ⟨(span_tensorSpan ..).trans ((congrArg₂ _ HermitianLattice.Full.span_eq HermitianLattice.Full.span_eq).trans
    tensorSpan_top)⟩

section
variable (h : Metric E ι 𝕜) (h' : Metric E κ 𝕜) (v : Place E 𝕜)

theorem Metric.form_kron (x x' : ι → 𝕜) (y y' : κ → 𝕜) :
    (h.kron h').form v (tensorOfTwo x y) (tensorOfTwo x' y') = h.form v x x' * h'.form v y y' :=
  sesq_kronecker_tensorOfTwo ..

theorem Metric.bilinearAt_kron (x x' : ι → E) (y y' : κ → E) :
    (h.kron h').bilinearAt v (tensorOfTwo x y) (tensorOfTwo x' y') = h.bilinearAt v x x' * h'.bilinearAt v y y' := by
  rw [Metric.bilinearAt, atPlace_tensorOfTwo, atPlace_tensorOfTwo]
  exact h.form_kron h' v _ _ _ _

end

variable [NumberField E]

theorem rk_tensorSpan {X : Submodule (𝓞 E) (ι → E)} {Y : Submodule (𝓞 E) (κ → E)} (hX : X.FG) (hY : Y.FG) :
    moduleRank (tensorSpan X Y) = moduleRank X * moduleRank Y := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis hX
  obtain ⟨𝔟, f, b'⟩ := exists_isPseudoBasis hY
  simpa using (b.tensor b').rk_eq

/-- The tensor product of saturated submodules is saturated. -/
theorem HermitianLattice.isSat_tensor {M : HermitianLattice E ι 𝕜} {M' : HermitianLattice E κ 𝕜} (W : M.Saturated)
    (W' : M'.Saturated) : (M.tensor M').IsSaturated (tensorSpan W.1 W'.1) := by
  obtain ⟨P, hP, hP'⟩ := W.exists_proj
  obtain ⟨Q, hQ, hQ'⟩ := W'.exists_proj
  refine M.tensor M' |>.isSat_of_proj (P := P ⊗ₖ Q) (tensorBy_mono W.2.le W'.2.le) (fun x hx => ?_) ?_
  · exact tensorBy_mono (Submodule.map_le_iff_le_comap.2 hP) (Submodule.map_le_iff_le_comap.2 hQ)
      ((tensorSpan_imageUnder P Q M.carrierModule M'.carrierModule).ge ⟨x, hx, rfl⟩)
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [kronecker_mulVec_tensorOfTwo, hP' x (Submodule.subset_span hx), hQ' y (Submodule.subset_span hy)]

end QL
