/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import PaperDefs.Common.Lattices
public import QLStatement.Base.Math.Positive
public import QLStatement.Base.Number.Saturated
public import PaperDetails.Common.Places

/-! TRUSTED. No machine here. Beyond `PaperDefs/P01/Hermitian` and `PaperDetails/Common/Places`: restriction of
places, totally real fields. -/

public section

namespace QL

open NumberField Module Matrix
open scoped nonZeroDivisors

variable {E K 𝕜 : Type} [Field E] [Field K] [RCLike 𝕜] {ι : Type}

section

variable (v : E →+* K)

@[simp] theorem atPlace_apply (x : ι → E) (i : ι) : atPlace v x i = v (x i) := rfl

end

/-- The place of `E'` below a place of `E`. -/
@[expose] noncomputable def Place.below (E' : Type) [Field E'] [Algebra E' E] (v : Place E 𝕜) : Place E' 𝕜 :=
  v.comp (algebraMap E' E)

variable [NumberField E]

omit [NumberField E] in
theorem bijective_ofReal_comp [IsTotallyReal E] : Function.Bijective (Complex.ofRealHom.comp : Place E → Place E ℂ) :=
  ⟨fun _ _ e => RingHom.ext fun x => Complex.ofReal_injective congr($e x), fun φ =>
    ⟨_, RingHom.ext (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply⟩⟩

instance [IsTotallyReal E] : AllPlaces E ℝ :=
  ⟨(Fintype.card_of_bijective bijective_ofReal_comp).trans (Embeddings.card E ℂ)⟩

/-- In a totally real field a sum of squares is zero only if all terms are. -/
instance [IsTotallyReal E] : IsFormallyReal E := .of_eq_zero_of_eq_zero_of_mul_self_add fun {s a} hs h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  let v := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  have nonneg : 0 ≤ v s := by
    clear h
    induction hs with
    | zero => simp
    | sq_add a _ ih => simpa using add_nonneg (mul_self_nonneg (v a)) ih
  have sum : v a * v a + v s = 0 := by rw [← map_mul, ← map_add, h, map_zero]
  exact (map_eq_zero v).1 (by nlinarith)

end QL
