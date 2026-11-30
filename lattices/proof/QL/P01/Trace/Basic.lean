/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Ideal.Basic
public import QLStatement.P01.Lemmas.Trace
import QL.NumberField.Real.Span

/-! # The canonical embedding and the complex conjugations (Definitions 26.2, 29.1, 29.3, Lemma 29.4, Remark
26.4(c)) -/

public section

namespace QL.NumberFields

open NumberField NumberField.ComplexEmbedding Module RealAlgebra
open scoped ComplexConjugate

variable {K : Type} [Field K] [NumberField K]

/-- `(τ x)_σ = x_(σ τ)`. -/
noncomputable abbrev act (τ : K ≃ₐ[ℚ] K) : RealAlgebra K →ₐ[ℝ] RealAlgebra K := RealAlgebra.map τ

/-- PAPER. Definition 29.1, first item: `K_ℝ` is the set of the tuples with `x_σ̄ = conj x_σ`; `exists_tensor_equiv`
says that it is `K ⊗ ℝ`. -/
theorem bijOn_ev {K : Type} [Field K] : Set.BijOn (ev (K := K)) .univ {x | ∀ σ, x (conjugate σ) = conj (x σ)} :=
  ⟨fun x _ => x.ev_conjugate, fun _ _ _ _ h => ext_ev (congrFun h), fun _ h => ⟨_, trivial, funext (ev_ofFun · h)⟩⟩

/-- PAPER. Definition 29.1, first item: the ring operations are those of the tuples, and `x_σ = σ(x)` for `x ∈ K`. -/
theorem ev_ring {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) :
    (∃ f : RealAlgebra K →ₐ[ℝ] ℂ, ∀ x, f x = x.ev σ) ∧ ∀ x : K, (ι₀ x : RealAlgebra K).ev σ = σ x :=
  ⟨⟨evHom σ, fun _ => rfl⟩, ev_emb σ⟩

/-- PAPER. Definition 29.1, second item: `Tr x = ∑ x_σ`; the points `x̄` and `τ x`. -/
theorem trace_bar_act {K : Type} [Field K] [NumberField K] (x : RealAlgebra K) : (realTrace x : ℂ) = ∑ σ, x.ev σ ∧
    (∃ y : RealAlgebra K, ∀ σ, y.ev σ = conj (x.ev σ)) ∧ ∀ τ : K ≃ₐ[ℚ] K, ∃ y : RealAlgebra K,
      ∀ σ, y.ev σ = x.ev (σ.comp τ) :=
  ⟨ofReal_realTrace x, ⟨(star x), fun _ => ev_star ..⟩, fun τ => ⟨act τ x, fun _ => ev_map ..⟩⟩

/-- PAPER. Definition 29.1, third item: `⟨x, y⟩ = ∑ x_σ conj y_σ` induces the norm of Definition 26.2. -/
theorem inner_components {K : Type} [Field K] [NumberField K] :
    (∀ x y : RealAlgebra K, (inner ℝ x y : ℝ) = ∑ σ, x.ev σ * conj (y.ev σ)) ∧ ∀ x : K,
      ‖(ι₀ x : RealAlgebra K)‖ = canonicalNorm x :=
  ⟨fun x y => by simp [inner_eq_realTrace, ofReal_realTrace], norm_emb⟩

/-- PAPER. Text after Definition 26.2: `K` is Galois over a totally real subfield if and only if every `c_σ` exists. -/
theorem galoisOverReal_iff {K : Type} [Field K] [NumberField K] :
    GaloisOverReal K ↔ ∀ σ : K →+* ℂ, ∃ c : K ≃ₐ[ℚ] K, ∀ x, σ (c x) = conj (σ x) := by
  refine ⟨fun ⟨F, _, _⟩ σ => ?_, fun h => ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_comp_symm_eq_of_comp_eq (k := F) σ (conjugate σ)
      (IsTotallyReal.complexEmbedding_isReal (σ.comp (algebraMap F K))).symm
    exact ⟨τ.symm.restrictScalars ℚ, RingHom.congr_fun hτ⟩
  choose c hc using h
  refine ⟨IntermediateField.fixedField (.closure (.range c)), ⟨fun v => ?_⟩, IsGalois.of_fixed_field K _⟩
  refine InfinitePlace.isReal_iff.2 (RingHom.ext fun x => ?_)
  have := hc (lift K v.embedding) x
  rw [show c _ x = x from x.2 ⟨c _, Subgroup.subset_closure ⟨_, rfl⟩⟩,
    show lift K v.embedding x = _ from lift_algebraMap_apply K _ x] at this
  exact this.symm

/-- PAPER. Text after Definition 26.2: `c_σ` exists if and only if `σ(K)` is closed under complex conjugation. -/
theorem exists_conj_iff {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) :
    (∃ c : K ≃ₐ[ℚ] K, ∀ x, σ (c x) = conj (σ x)) ↔ ∀ z ∈ σ.range, conj z ∈ σ.range := by
  refine ⟨fun ⟨c, hc⟩ _ ⟨x, hx⟩ => ⟨c x, hx ▸ hc x⟩, fun h => ?_⟩
  choose f hf using fun x => h _ ⟨x, rfl⟩
  let g : K →+* K :=
    { toFun := f
      map_one' := σ.injective (by simp [hf])
      map_mul' x y := σ.injective (by simp [hf])
      map_zero' := σ.injective (by simp [hf])
      map_add' x y := σ.injective (by simp [hf]) }
  exact ⟨.ofBijective g.toRatAlgHom (AlgHom.bijective _), hf⟩

/-- PAPER. Text after Definition 26.2: the fields that are Galois over a totally real subfield are those that are closed
under complex conjugation in the sense of [MS20, Section 1.2.1]. -/
theorem galoisOverReal_iff_closed {K : Type} [Field K] [NumberField K] :
    GaloisOverReal K ↔ ∀ σ : K →+* ℂ, ∀ z ∈ σ.range, conj z ∈ σ.range :=
  galoisOverReal_iff.trans (forall_congr' exists_conj_iff)

/-- PAPER. Text after Definition 26.2: `c_σ` is unique, because `σ` is injective. -/
theorem conj_unique {K : Type} [Field K] [NumberField K] {σ : K →+* ℂ} {c c' : K ≃ₐ[ℚ] K}
    (h : ∀ x, σ (c x) = conj (σ x)) (h' : ∀ x, σ (c' x) = conj (σ x)) : c = c' :=
  AlgEquiv.ext fun x => σ.injective ((h x).trans (h' x).symm)

theorem conjCount_eq : conjugationCount K = Fintype.card (Conjugation K) := Nat.card_eq_fintype_card

namespace Conjugation

variable (c : Conjugation K)

/-- `K^c_ℝ`. -/
@[expose] noncomputable def fixR : Submodule ℝ (RealAlgebra K) := (act c.1).toLinearMap.eqLocus .id

theorem mem_fixR {x : RealAlgebra K} : x ∈ c.fixR ↔ act c.1 x = x := .rfl

theorem ev_comp_of_mem {c : Conjugation K} {x : RealAlgebra K} (hx : x ∈ c.fixR) (σ) : x.ev (σ.comp c.1) = x.ev σ := by
  rw [← ev_map, c.mem_fixR.1 hx]

theorem fixes_iff {x : RealAlgebra K} : c.Fixes x ↔ x ∈ c.fixR :=
  ⟨fun h => ext_ev fun σ => (ev_map ..).trans (h σ), ev_comp_of_mem⟩

/-- Proof of 29.10: `K^c_ℝ` is closed under `x ↦ x̄`. -/
theorem bar_mem {x : RealAlgebra K} (hx : x ∈ c.fixR) : star x ∈ c.fixR :=
  (RealAlgebra.map_star ..).trans (congrArg star hx)

theorem tr_apply (x : RealAlgebra K) : c.tr x = realTrace x / c.deg := (div_eq_inv_mul ..).symm

theorem deg_pos : 0 < c.deg := finrank_pos

theorem mem_fix {x : K} : x ∈ c.fix ↔ c.1 x = x := by
  rw [fix, IntermediateField.mem_fixedField_iff]
  refine ⟨fun h => h _ (Subgroup.mem_zpowers _), fun h _ hf => ?_⟩
  exact (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer _ x) h) hf

theorem emb_mem_fixR {x : K} : ι₀ x ∈ c.fixR ↔ x ∈ c.fix := by
  simp [mem_fixR, mem_fix, emb_injective.eq_iff]

/-- PAPER. Definition 29.3: `Tr_c` extends the trace of `K^c`. -/
theorem tr_emb {K : Type} [Field K] [NumberField K] (c : Conjugation K) (x : c.fix) :
    c.tr (ι₀ (x : K)) = Algebra.trace ℚ c.fix x := by
  rw [tr_apply, realTrace_emb, ← Algebra.trace_trace (S := c.fix), show (x : K) = algebraMap c.fix K x from rfl,
    Algebra.trace_algebraMap, map_nsmul, div_eq_iff (Nat.cast_pos.2 c.deg_pos).ne']
  simp [deg, mul_comm]

/-- Proof of 29.4: `c² = 1`. -/
theorem mul_self : c.1 * c.1 = 1 := by
  obtain ⟨σ, h⟩ := c.2
  exact AlgEquiv.ext fun x => σ.injective (by simp [h])

instance : IsGalois c.fix K := IsGalois.of_fixed_field K (Subgroup.zpowers c.1)

/-- The automorphisms of `K` over `K^c` are `1` and `c`. -/
theorem aut_cases (τ : K ≃ₐ[c.fix] K) : (∀ x, τ x = x) ∨ ∀ x, τ x = c.1 x := by
  obtain ⟨i, hi⟩ : τ.restrictScalars ℚ ∈ Subgroup.zpowers c.1 := by
    rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers c.1)]
    exact fun x => τ.commutes x
  replace hi := (zpow_eq_zpow_emod i ((zpow_two _).trans c.mul_self)).symm.trans hi
  rcases i.emod_two_eq_zero_or_one with h | h <;> rw [h] at hi
  exacts [.inl fun x => (AlgEquiv.congr_fun hi x).symm,
    .inr fun x => (AlgEquiv.congr_fun ((zpow_one _).symm.trans hi) x).symm]

@[simp] theorem apply_apply (x : K) : c.1 (c.1 x) = x := DFunLike.congr_fun c.mul_self x

@[simp] theorem comp_comp (σ : K →+* ℂ) : (σ.comp (c.1 : K →+* K)).comp c.1 = σ := by ext; simp

@[simp] theorem act_act (x : RealAlgebra K) : act c.1 (act c.1 x) = x := ext_ev fun σ => by simp

theorem conjugate_mem {c : Conjugation K} {σ} (h : σ ∈ c.set) : conjugate σ ∈ c.set := fun x => congrArg conj (h x)

theorem ev_ind (σ) : c.ind.ev σ = c.set.indicator 1 σ := ev_ofFun σ fun σ => by
  by_cases h : σ ∈ c.set
  · simp [h, conjugate_mem h]
  · simp [h, show conjugate σ ∉ c.set from fun h' => h (involutive_conjugate K σ ▸ conjugate_mem h')]

/-- Proof of 29.4: `𝟏_c ∈ K^c_ℝ`. -/
theorem ind_mem : c.ind ∈ c.fixR := ext_ev fun σ => by
  rw [AlgHom.toLinearMap_apply, ev_map, LinearMap.id_apply, ev_ind, ev_ind]
  exact Set.indicator_const_eq_indicator_const ⟨fun h x => by simpa using h (c.1 x), fun h x => h (c.1 x)⟩

/-- `Tr(c(x) y) = Tr(x c(y))`. -/
theorem trR_act_mul (x y : RealAlgebra K) : realTrace (act c.1 x * y) = realTrace (x * act c.1 y) := by
  rw [← realTrace_map c.1 (x * _), map_mul (map _), act_act]

/-- A `ℚ`-basis of `K^c` spans `K^c_ℝ`. -/
theorem span_emb_fix {ι : Type} {e : ι → K} (sp : Submodule.span ℚ (Set.range e) = c.fix.toSubmodule) :
    Submodule.span ℝ (Set.range fun i => ι₀ (e i)) = c.fixR := by
  refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    c.emb_mem_fixR.2 (sp.le (Submodule.subset_span ⟨i, rfl⟩)))) fun x hx => ?_
  have h : ⊤ ≤ (Submodule.span ℝ (Set.range fun i => ι₀ (e i))).comap (.id + (act c.1).toLinearMap) := by
    rw [← span_emb_basis (finBasis ℚ K), Submodule.span_le, Set.range_subset_iff]
    exact fun i => by simpa using emb_mem_span (sp.ge (c.mem_fix.2 (by simp [add_comm]) : _ + c.1 (finBasis ℚ K i) ∈ _))
  simpa [c.mem_fixR.1 hx, ← two_smul ℝ x] using h (Submodule.mem_top (x := x))

/-- `K^c_ℝ` is the image of `(K^c)_ℝ`. -/
theorem exists_map_eq {c : Conjugation K} {x} (hx : x ∈ c.fixR) : ∃ z, map (algebraMap c.fix K) z = x := by
  let b := finBasis ℚ c.fix
  have sp : Submodule.span ℚ (Set.range fun i => (b i : K)) = c.fix.toSubmodule := by
    rw [← Submodule.map_subtype_top c.fix.toSubmodule, ← b.span_eq, Submodule.map_span, ← Set.range_comp]; rfl
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((c.span_emb_fix sp).ge hx)
  exact ⟨∑ i, r i • ι₀ (b i), by simp⟩

open Classical in
/-- Proof of 29.4: `d_c ∈ {1, 2}`. -/
theorem deg_eq : c.deg = if c.1 = 1 then 1 else 2 := by
  rw [deg, fix, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers]
  split_ifs with h
  · exact orderOf_eq_one_iff.2 h
  · exact orderOf_eq_prime ((sq _).trans c.mul_self) h

theorem finrank_fix : finrank ℚ c.fix * c.deg = finrank ℚ K := finrank_mul_finrank ..

end Conjugation

variable [GaloisOverReal K]

/-- The automorphism `c_σ`. -/
@[expose] noncomputable def conjAt (σ : K →+* ℂ) : Conjugation K :=
  ⟨(galoisOverReal_iff.1 ‹_› σ).choose, σ, (galoisOverReal_iff.1 ‹_› σ).choose_spec⟩

theorem mem_set_iff {σ : K →+* ℂ} {c : Conjugation K} : σ ∈ c.set ↔ conjAt σ = c :=
  ⟨fun h => Subtype.ext (conj_unique (galoisOverReal_iff.1 ‹_› σ).choose_spec h),
    fun h => h ▸ (galoisOverReal_iff.1 ‹_› σ).choose_spec⟩

theorem conjAt_surjective : Function.Surjective (conjAt (K := K)) := fun c => c.2.imp fun _ => mem_set_iff.1

/-- `c_σ` is the identity if and only if `σ` is real; the printed half is `Conjugation.eq_one_of_isReal`. -/
theorem conjAt_eq_one_iff {σ : K →+* ℂ} : (conjAt σ).1 = 1 ↔ IsReal σ :=
  have h := mem_set_iff.2 (rfl : conjAt σ = _)
  ⟨fun e => RingHom.ext fun x => ((h x).symm.trans (by rw [e]; rfl)), fun e => conj_unique h fun x =>
    (RingHom.congr_fun e x).symm⟩

@[sign] theorem one_le_conjCount : 1 ≤ conjugationCount K :=
  have : Nonempty (Conjugation K) := ⟨conjAt (Classical.arbitrary _)⟩
  Nat.card_pos

/-- For `k = 1` all embeddings have the same conjugation. -/
theorem mem_set_of_unique (hk : conjugationCount K = 1) (c : Conjugation K) (σ : K →+* ℂ) : σ ∈ c.set :=
  mem_set_iff.2 ((Nat.card_eq_one_iff_unique.1 hk).1.elim ..)

/-- PAPER. Section 29, second sentence: for `k = 1` the inner product that induces the norm is `Tr(x c(y))`. -/
theorem inner_emb_of_unique {K : Type} [Field K] [NumberField K] [GaloisOverReal K] (hk : conjugationCount K = 1)
    (c : Conjugation K) (x y : K) : inner ℝ (ι₀ x : RealAlgebra K) (ι₀ y) = Algebra.trace ℚ K (x * c.1 y) := by
  rw [← inner_emb_star, show (star (ι₀ (c.1 y) : RealAlgebra K)) = ι₀ y from RealAlgebra.ext_ev fun σ => by
    simp [mem_set_of_unique hk c σ y]]

/-- Proof of 29.4: `k ≤ n`. -/
theorem conjCount_le : conjugationCount K ≤ finrank ℚ K := by
  rw [conjCount_eq, ← Embeddings.card K ℂ]
  exact Fintype.card_le_of_surjective _ conjAt_surjective

/-- PAPER. Lemma 29.4. -/
theorem conjugations {K : Type} [Field K] [NumberField K] [GaloisOverReal K] : Conjugations K where
  sq_eq_one c := (sq _).trans c.mul_self
  partition _ := ⟨_, mem_set_iff.2 rfl, fun _ h => (mem_set_iff.1 h).symm⟩
  nonempty c := c.2
  comp_eq _ _ h := RingHom.ext h
  conjugate_mem _ _ := Conjugation.conjugate_mem
  count_le := conjCount_le
  deg c := by rw [c.deg_eq]; split_ifs <;> simp
  ind c := ⟨c.fixes_iff.2 c.ind_mem, funext c.ev_ind⟩
  involutive c σ := by ext; simp [Conjugation.perm]
  fixed c σ := ⟨fun h x => by simpa [Conjugation.perm] using congrArg conj (RingHom.congr_fun h x),
    fun h => by ext x; simp [Conjugation.perm, h x]⟩
  injective σ _ _ h := Subtype.ext (AlgEquiv.ext fun x => σ.injective (star_injective (RingHom.congr_fun h x)))

/-- `c_(σ τ) = τ⁻¹ c_σ τ`; by the sets `S_c` this is `Conjugation.eq_conj_of_comp`. -/
theorem conjAt_comp (σ : K →+* ℂ) (τ : K ≃ₐ[ℚ] K) : (conjAt (σ.comp τ)).1 = τ⁻¹ * (conjAt σ).1 * τ :=
  conj_unique (mem_set_iff.2 rfl) fun x => by simpa using mem_set_iff.2 (rfl : conjAt σ = _) (τ x)

/-- PAPER. Definition 26.2, first item: `c_σ`, the `c` with `σ ∈ S_c`, is the identity if `σ` is real. -/
theorem Conjugation.eq_one_of_isReal {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {c : Conjugation K}
    {σ : K →+* ℂ} (mem : σ ∈ c.set) (real : IsReal σ) : c.1 = 1 :=
  mem_set_iff.1 mem ▸ conjAt_eq_one_iff.2 real

/-- PAPER. Remark 26.4 (c): `c_(σ τ) = τ⁻¹ c_σ τ`, for `c = c_σ`, `c' = c_(σ τ)`. -/
theorem Conjugation.eq_conj_of_comp {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {c c' : Conjugation K}
    {σ : K →+* ℂ} (τ : K ≃ₐ[ℚ] K) (mem : σ ∈ c.set) (mem' : σ.comp τ ∈ c'.set) : c'.1 = τ⁻¹ * c.1 * τ :=
  mem_set_iff.1 mem ▸ mem_set_iff.1 mem' ▸ conjAt_comp σ τ

end QL.NumberFields
