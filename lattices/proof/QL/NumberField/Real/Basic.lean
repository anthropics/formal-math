/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Ideals

/-! # `K_ℝ` as an algebra: components at places and at embeddings, conjugation, change of field -/

public section

namespace QL.NumberFields

open NumberField NumberField.ComplexEmbedding Module
open scoped ComplexConjugate InnerProductSpace

variable {K E : Type} [Field K] [Field E]

theorem mult_cases (v : InfinitePlace K) : v.IsReal ∧ v.mult = 1 ∨ ¬v.IsReal ∧ v.mult = 2 := by
  by_cases h : v.IsReal <;> simp [InfinitePlace.mult, h]

namespace RealAlgebra

variable (x y : RealAlgebra K) (v : InfinitePlace K) (σ : K →+* ℂ)

@[ext] theorem ext {x y : RealAlgebra K} (h : ∀ v, x.at v = y.at v) : x = y := Subtype.ext (funext h)

/-- The component at `v` as a homomorphism. -/
@[expose] def atHom (v : InfinitePlace K) : RealAlgebra K →ₐ[ℝ] ℂ where
  toFun x := x.at v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem at_add : (x + y).at v = x.at v + y.at v := rfl
@[simp] theorem at_mul : (x * y).at v = x.at v * y.at v := rfl
@[simp] theorem at_smul (r : ℝ) : (r • x).at v = r * x.at v := rfl
@[simp] theorem at_zero : (0 : RealAlgebra K).at v = 0 := rfl
@[simp] theorem at_one : (1 : RealAlgebra K).at v = 1 := rfl
@[simp] theorem at_emb (a : K) : (ι₀ a : RealAlgebra K).at v = v.embedding a := rfl

theorem im_at (x : RealAlgebra K) {v : InfinitePlace K} (hv : v.IsReal) : (x.at v).im = 0 := x.2 v hv

theorem at_ofFun {f : InfinitePlace K → ℂ} {v : InfinitePlace K} (h : v.IsReal → (f v).im = 0) :
    (ofFun f).at v = f v := by
  by_cases hv : v.IsReal
  · exact (ite_eq_left hv).trans (Complex.ext (by simp) (by simp [h hv]))
  · exact ite_eq_right hv

theorem at_single_self {v : InfinitePlace K} {u : ℂ} (hu : u ∈ completionAt v) : (single v u).at v = u := by
  rw [single, at_ofFun (by simpa using! hu)]; simp

theorem at_single_of_ne {v v' : InfinitePlace K} (h : v' ≠ v) (u : ℂ) : (single v u).at v' = 0 := by
  rw [single, at_ofFun (by simp [h])]; simp [h]

/-! ## Complex conjugation -/

noncomputable instance : Star (RealAlgebra K) := ⟨fun x => ofFun fun v => conj (x.at v)⟩

@[simp] theorem at_star : (star x).at v = conj (x.at v) := at_ofFun fun hv => by simp [x.im_at hv]

noncomputable instance : StarRing (RealAlgebra K) where
  star_involutive x := ext (by simp)
  star_mul x y := ext (by simp [mul_comm])
  star_add x y := ext (by simp)

instance : StarModule ℝ (RealAlgebra K) := ⟨fun r x => ext (by simp)⟩

/-! ## The components at the embeddings -/

/-- The embedding `σ`, extended to `K_ℝ`, as a homomorphism. -/
@[expose] noncomputable def evHom : RealAlgebra K →ₐ[ℝ] ℂ where
  toFun x := x.ev σ
  map_one' := by simp [ev]
  map_mul' _ _ := by unfold ev; split <;> simp
  map_zero' := by simp [ev]
  map_add' _ _ := by unfold ev; split <;> simp
  commutes' r := by unfold ev; split <;> simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem ev_add : (x + y).ev σ = x.ev σ + y.ev σ := map_add (evHom σ) ..
@[simp] theorem ev_sub : (x - y).ev σ = x.ev σ - y.ev σ := map_sub (evHom σ) ..
@[simp] theorem ev_mul : (x * y).ev σ = x.ev σ * y.ev σ := map_mul (evHom σ) ..
@[simp] theorem ev_smul (r : ℝ) : (r • x).ev σ = r * x.ev σ := map_smul (evHom σ) ..
@[simp] theorem ev_zero : (0 : RealAlgebra K).ev σ = 0 := map_zero (evHom σ)
@[simp] theorem ev_one : (1 : RealAlgebra K).ev σ = 1 := map_one (evHom σ)
@[simp] theorem ev_sum {ι : Type} (s : Finset ι) (f : ι → RealAlgebra K) : (∑ i ∈ s, f i).ev σ = ∑ i ∈ s, (f i).ev σ :=
  map_sum (evHom σ) ..

@[simp] theorem ev_emb (a : K) : (ι₀ a : RealAlgebra K).ev σ = σ a := by
  unfold ev
  split
  · rename_i h; exact (RingHom.congr_fun h a).symm
  · rename_i h
    rw [at_emb, (InfinitePlace.embedding_mk_eq σ).resolve_left (Ne.symm h)]; simp

theorem norm_ev : ‖x.ev σ‖ = ‖x.at (.mk σ)‖ := by unfold ev; split <;> simp

theorem ev_embedding : x.ev v.embedding = x.at v := by simp [ev]

@[simp] theorem ev_conjugate : x.ev (conjugate σ) = conj (x.ev σ) := by
  by_cases hr : IsReal σ
  · have := Complex.conj_eq_iff_im.2 (x.im_at (v := .mk σ) (InfinitePlace.isReal_mk_iff.2 hr))
    rw [isReal_iff.1 hr, ev]
    split <;> simp [this]
  · rw [isReal_iff] at hr
    unfold ev
    rw [InfinitePlace.mk_conjugate_eq]
    rcases InfinitePlace.embedding_mk_eq σ with h | h <;> simp [h, hr, Ne.symm hr]

@[simp] theorem ev_star : (star x).ev σ = conj (x.ev σ) := by unfold ev; split <;> simp

theorem ext_ev {x y : RealAlgebra K} (h : ∀ σ, x.ev σ = y.ev σ) : x = y :=
  ext fun v => by rw [← ev_embedding, h, ev_embedding]

/-- A tuple `(x_σ)` with `x_(conj σ) = conj x_σ` consists of the components of a point. -/
theorem ev_ofFun {g : (K →+* ℂ) → ℂ} (h : ∀ σ, g (conjugate σ) = conj (g σ)) :
    (ofFun fun v => g v.embedding).ev σ = g σ := by
  have e (v : InfinitePlace K) : (ofFun fun v => g v.embedding).at v = g v.embedding := at_ofFun fun hv =>
    Complex.conj_eq_iff_im.1 (by rw [← h, isReal_iff.1 (InfinitePlace.isReal_iff.1 hv)])
  rcases InfinitePlace.embedding_mk_eq σ with h' | h'
  · rw [← h', ev_embedding, e]
  · rw [← involutive_conjugate K σ, ← h', ev_conjugate, ev_embedding, e, h]

private theorem ev_comp (f : E →+* K) (x : RealAlgebra E) :
    (ofFun fun v => x.ev (v.embedding.comp f)).ev σ = x.ev (σ.comp f) :=
  ev_ofFun σ (g := fun σ => x.ev (σ.comp f)) fun σ => x.ev_conjugate (σ.comp f)

/-- The extension of `f : E → K` to `E_ℝ → K_ℝ`. -/
@[expose] noncomputable def map (f : E →+* K) : RealAlgebra E →ₐ[ℝ] RealAlgebra K where
  toFun x := ofFun fun v => x.ev (v.embedding.comp f)
  map_one' := ext_ev fun σ => by rw [ev_comp]; simp
  map_mul' _ _ := ext_ev fun σ => by rw [ev_comp]; simp [ev_comp]
  map_zero' := ext_ev fun σ => by rw [ev_comp]; simp
  map_add' _ _ := ext_ev fun σ => by rw [ev_comp]; simp [ev_comp]
  commutes' r := ext_ev fun σ => by rw [ev_comp]; simp [Algebra.algebraMap_eq_smul_one]

/-- P01, Definition 29.1: `(τ x)_σ = x_(σ τ)`. -/
@[simp] theorem ev_map (f : E →+* K) (x : RealAlgebra E) : (map f x).ev σ = x.ev (σ.comp f) := ev_comp σ f x

@[simp] theorem map_emb (f : E →+* K) (a : E) : map f (ι₀ a) = ι₀ (f a) := ext_ev fun σ => by simp

theorem map_star (f : E →+* K) (x : RealAlgebra E) : map f (star x) = star (map f x) := ext_ev fun σ => by simp

end RealAlgebra

theorem emb_rat_smul [NumberField K] (q : ℚ) (a : K) : (ι₀ (q • a) : RealAlgebra K) = (q : ℝ) • ι₀ a := by
  ext v; simp [Rat.smul_def]

theorem emb_injective [NumberField K] : Function.Injective (ι₀ : K → RealAlgebra K) := fun a b h => by
  obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
  exact v.embedding.injective (congrArg (·.at v) h)

end QL.NumberFields
