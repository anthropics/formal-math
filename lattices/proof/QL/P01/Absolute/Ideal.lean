/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Slopes
public import QL.P01.Absolute.Extension
import Mathlib.RingTheory.Nullstellensatz
import QL.LinAlg.Tensor.Family

/-! # Homogeneous ideals, the tensors that they annihilate, and their zeros

A tensor `f` of order `m` defines the form `∑_w f_w x_(w_1) ⋯ x_(w_m)`. For an ideal `I`, the space `annih I m` is dual
to the part of degree `m` of `F[x] / I`; multiplication by a form `g` is dual to the contraction with `g`. -/

public section

namespace QL

open Matrix MvPolynomial Module Filter
open scoped Pointwise Classical

variable {F : Type} [Field F] {ι : Type} {e m : ℕ}

private theorem exists_prod_X {p : MvPolynomial ι F} (hp : p ∈ Set.range (X : ι → MvPolynomial ι F) ^ m) :
    ∃ w : Fin m → ι, ∏ i, X (w i) = p := by
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 hp
  choose w hw using fun i => (f i).2
  exact ⟨w, by simp [List.prod_ofFn, hw]⟩

attribute [local instance] gradedAlgebra

/-- The ideal is homogeneous for the grading by the degree. -/
@[expose] def IsGraded (I : Ideal (MvPolynomial ι F)) : Prop := I.IsHomogeneous (homogeneousSubmodule ι F)

private theorem homogeneousComponent_mul {p : MvPolynomial ι F} (hp : p.IsHomogeneous e) (q : MvPolynomial ι F)
    (n : ℕ) :
    homogeneousComponent n (p * q) = if e ≤ n then p * homogeneousComponent (n - e) q else 0 := by
  simp only [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem (homogeneousSubmodule ι F) n hp

theorem isGraded_bot : IsGraded (⊥ : Ideal (MvPolynomial ι F)) := Ideal.IsHomogeneous.bot _

variable [Fintype ι]

/-- The tensors of order `m` that are orthogonal to all `f` whose form lies in `I`. -/
@[expose] def annih (I : Ideal (MvPolynomial ι F)) (m : ℕ) : Submodule F ((Fin m → ι) → F) where
  carrier := {t | ∀ f, tensForm f ∈ I → f ⬝ᵥ t = 0}
  add_mem' ht hs f hf := by rw [dotProduct_add, ht f hf, hs f hf, add_zero]
  zero_mem' f _ := dotProduct_zero f
  smul_mem' c t ht f hf := by rw [dotProduct_smul, ht f hf, smul_zero]

/-- The Hilbert function of `F[x] / I`. -/
@[expose] noncomputable def hilb (I : Ideal (MvPolynomial ι F)) (m : ℕ) : ℕ := finrank F (annih I m)

/-- The contraction `t ↦ (w ↦ ∑_u g_u t_(u w))` of the first `e` factors with `g`. -/
@[expose] noncomputable def contr (g : (Fin e → ι) → F) (m : ℕ) : Matrix (Fin m → ι) (Fin (e + m) → ι) F :=
  of fun w z => if (fun i => z (Fin.natAdd e i)) = w then g fun i => z (Fin.castAdd m i) else 0

/-- No product of two forms outside `I` lies in `I`. -/
@[expose] def IsFormPrime (I : Ideal (MvPolynomial ι F)) : Prop :=
  ∀ {e e' : ℕ} (g : (Fin e → ι) → F) (g' : (Fin e' → ι) → F), tensForm g * tensForm g' ∈ I →
    tensForm g ∈ I ∨ tensForm g' ∈ I

/-- `I + (g)`. -/
noncomputable abbrev addForm (I : Ideal (MvPolynomial ι F)) (g : (Fin e → ι) → F) : Ideal (MvPolynomial ι F) :=
  I ⊔ Ideal.span {tensForm g}

/-- `I : g`. -/
noncomputable abbrev colForm (I : Ideal (MvPolynomial ι F)) (g : (Fin e → ι) → F) : Ideal (MvPolynomial ι F) :=
  Submodule.colon I {tensForm g}

variable {I I' : Ideal (MvPolynomial ι F)} {g : (Fin e → ι) → F}

theorem contr_mulVec (t : (Fin (e + m) → ι) → F) (w : Fin m → ι) :
    (contr g m *ᵥ t) w = g ⬝ᵥ fun u => t (Fin.append u w) := by
  simp [mulVec, dotProduct, contr, ← (Fin.appendEquiv e m).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The form of a tensor, as a linear map. -/
@[expose] noncomputable def tensFormLin (F ι : Type) [Field F] [Fintype ι] (m : ℕ) :
    ((Fin m → ι) → F) →ₗ[F] MvPolynomial ι F where
  toFun := tensForm
  map_add' f f' := by simp [tensForm, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by simp [tensForm, Finset.mul_sum, smul_eq_C_mul, mul_assoc]

theorem tensForm_sub (f f' : (Fin m → ι) → F) : tensForm (f - f') = tensForm f - tensForm f' :=
  (tensFormLin F ι m).map_sub f f'

theorem tensForm_smul (c : F) (f : (Fin m → ι) → F) : tensForm (c • f) = C c * tensForm f :=
  ((tensFormLin F ι m).map_smul c f).trans (smul_eq_C_mul ..)

theorem tensForm_single [DecidableEq ι] (w : Fin m → ι) : tensForm (Pi.single w (1 : F)) = ∏ i, X (w i) := by
  simp [tensForm, Pi.single_apply, apply_ite]

/-- The form of `g ⊗ f` is the product of the forms. -/
theorem tensForm_vecMul_contr (f : (Fin m → ι) → F) : tensForm (f ᵥ* contr g m) = tensForm g * tensForm f := by
  simp only [tensForm, ← (Fin.appendEquiv e m).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  simp [vecMul, dotProduct, contr, Fin.prod_univ_add]
  ring

theorem isHomogeneous_tensForm (f : (Fin m → ι) → F) : (tensForm f).IsHomogeneous m :=
  IsHomogeneous.sum _ _ _ fun w _ => by
    simpa using (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun i _ => isHomogeneous_X F (w i)).C_mul (f w)

theorem exists_tensForm_eq {p : MvPolynomial ι F} (hp : p.IsHomogeneous m) : ∃ f : (Fin m → ι) → F, tensForm f = p := by
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X,
    Submodule.span_pow] at hp
  refine Submodule.span_le (p := LinearMap.range (tensFormLin F ι m)).2 (fun q hq => ?_) hp
  obtain ⟨w, rfl⟩ := exists_prod_X hq
  exact ⟨_, tensForm_single w⟩

theorem aeval_tensForm {F' : Type} [Field F'] [Algebra F F'] (f : (Fin m → ι) → F) (ξ : ι → F') :
    aeval ξ (tensForm f) = atPlace (algebraMap F F') f ⬝ᵥ tensorPowerVector ξ m := by
  simp [tensForm, dotProduct, tensorOfFamily_apply]

theorem annih_anti (h : I ≤ I') (m : ℕ) : annih I' m ≤ annih I m := fun _ ht f hf => ht f (h hf)

theorem tensForm_mem_iff : tensForm g ∈ I ↔ ∀ t ∈ annih I e, g ⬝ᵥ t = 0 :=
  ⟨fun h _ ht => ht g h, fun h => Submodule.mem_of_forall_mem_perp
    (W := (I.restrictScalars F).comap (tensFormLin F ι e)) fun t ht => (dotProduct_comm ..).trans (h t ht)⟩

private theorem dotProduct_contr {t : (Fin (e + m) → ι) → F} (ht : t ∈ annih I (e + m)) {f : (Fin m → ι) → F}
    (hf : tensForm g * tensForm f ∈ I) : f ⬝ᵥ contr g m *ᵥ t = 0 :=
  (dotProduct_mulVec ..).trans (ht _ (tensForm_vecMul_contr (g := g) f ▸ hf))

/-- The slices of a tensor that `I` annihilates are annihilated by `I`. -/
theorem slice_mem_annih {t : (Fin (e + m) → ι) → F} (ht : t ∈ annih I (e + m)) (w : Fin m → ι) :
    (fun u => t (Fin.append u w)) ∈ annih I e := fun g hg => by
  simpa [contr_mulVec] using dotProduct_contr (g := g) ht (f := Pi.single w 1) (I.mul_mem_right _ hg)

theorem IsGraded.addForm (h : IsGraded I) (g : (Fin e → ι) → F) : IsGraded (addForm I g) :=
  h.sup (Ideal.homogeneous_span _ _ fun _ e => e ▸ ⟨_, isHomogeneous_tensForm g⟩)

theorem lt_addForm (hg : tensForm g ∉ I) : I < addForm I g :=
  left_lt_sup.2 fun h => hg (h (Ideal.mem_span_singleton_self _))

theorem mem_colForm {p : MvPolynomial ι F} : p ∈ colForm I g ↔ tensForm g * p ∈ I := by
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

theorem le_colForm : I ≤ colForm I g := fun _ hp => mem_colForm.2 (I.mul_mem_left _ hp)

theorem IsGraded.colForm (h : IsGraded I) (g : (Fin e → ι) → F) : IsGraded (colForm I g) :=
  fun n f hf => Set.mem_of_eq_of_mem (decomposition.decompose'_apply f n) <| mem_colForm.2 <| by
    simpa [homogeneousComponent_mul (isHomogeneous_tensForm g)] using
      homogeneousComponent_mem_of_mem h (mem_colForm.1 hf) (e + n)

theorem IsGraded.annih_inf_ker (h : IsGraded I) (g : (Fin e → ι) → F) (m : ℕ) :
    annih I (e + m) ⊓ LinearMap.ker (contr g m).mulVecLin = annih (QL.addForm I g) (e + m) := by
  refine le_antisymm (fun t ht f hf => ?_) fun t ht => ⟨annih_anti le_sup_left _ ht, ?_⟩
  · obtain ⟨ht, h0⟩ := ht
    obtain ⟨a, ha, b, hb, hf⟩ := Submodule.mem_sup.1 hf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hb
    obtain ⟨f', hf'⟩ := exists_tensForm_eq (homogeneousComponent_isHomogeneous m c)
    have e1 := congrArg (homogeneousComponent (e + m)) hf
    rw [map_add, homogeneousComponent_mul (isHomogeneous_tensForm g), ite_eq_left (Nat.le_add_right ..),
      Nat.add_sub_cancel_left, homogeneousComponent_eq_self (isHomogeneous_tensForm f), ← hf'] at e1
    have e2 := ht (f - f' ᵥ* contr g m) <| by
      rw [tensForm_sub, tensForm_vecMul_contr, ← e1, add_sub_cancel_right]
      exact homogeneousComponent_mem_of_mem h ha _
    rwa [sub_dotProduct, ← dotProduct_mulVec, show contr g m *ᵥ t = 0 from h0, dotProduct_zero, sub_zero] at e2
  · refine funext fun w => ?_
    simpa using dotProduct_contr (g := g) ht (f := Pi.single w 1)
      (Ideal.mul_mem_right _ _ (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)))

theorem map_contr_annih (I : Ideal (MvPolynomial ι F)) (g : (Fin e → ι) → F) (m : ℕ) :
    (annih I (e + m)).map (contr g m).mulVecLin = annih (colForm I g) m := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun t ht f hf => dotProduct_contr ht (mem_colForm.1 hf))
    fun s hs => Submodule.mem_of_forall_mem_perp fun f hf => hs f (mem_colForm.2 ?_)
  rw [← tensForm_vecMul_contr, tensForm_mem_iff]
  exact fun t ht => (dotProduct_mulVec ..).symm.trans ((dotProduct_comm ..).trans (hf _ ⟨t, ht, rfl⟩))

theorem IsGraded.hilb_add (h : IsGraded I) (g : (Fin e → ι) → F) (m : ℕ) :
    hilb I (e + m) = hilb (QL.addForm I g) (e + m) + hilb (QL.colForm I g) m := by
  rw [hilb, hilb, hilb, ← h.annih_inf_ker, ← map_contr_annih]
  exact (LinearMap.finrank_map_add_finrank_inf_ker ..).symm.trans (add_comm ..)

theorem IsFormPrime.annih_colForm (h : IsFormPrime I) (hg : tensForm g ∉ I) (m : ℕ) :
    annih (colForm I g) m = annih I m :=
  le_antisymm (annih_anti le_colForm m) fun _ ht f hf => ht f ((h g f (mem_colForm.1 hf)).resolve_left hg)

theorem IsFormPrime.hilb_add (hp : IsFormPrime I) (h : IsGraded I) (hg : tensForm g ∉ I) (m : ℕ) :
    hilb I (e + m) = hilb (addForm I g) (e + m) + hilb I m := by
  rw [h.hilb_add g, hilb.eq_1 (colForm I g), hp.annih_colForm hg, hilb.eq_1 I m]

/-- Noetherian induction over the graded ideals above a given one: a graded ideal either is prime for forms or is cut
by a form into two larger ideals. -/
theorem IsGraded.induction {P : Ideal (MvPolynomial ι F) → Prop}
    (prime : ∀ I, IsGraded I → IsFormPrime I → (∀ I', I < I' → IsGraded I' → P I') → P I)
    (split : ∀ I, IsGraded I → ∀ (e : ℕ) (g : (Fin e → ι) → F), P (QL.addForm I g) → P (QL.colForm I g) → P I)
    (h : IsGraded I) : P I := by
  induction I using IsNoetherian.induction with | _ I ih => ?_
  by_cases hp : IsFormPrime I
  · exact prime I h hp ih
  simp only [IsFormPrime, not_forall, not_or] at hp
  obtain ⟨e, e', g, g', product, left, right⟩ := hp
  exact split I h e g (ih _ (lt_addForm left) (h.addForm g))
    (ih _ (SetLike.lt_iff_le_and_exists.2 ⟨le_colForm, _, mem_colForm.2 product, right⟩) (h.colForm g))

/-- The Hilbert function vanishes at `m` if and only if `I` contains all forms of degree `m`. -/
theorem hilb_eq_zero_iff : hilb I m = 0 ↔ Ideal.span (Set.range X) ^ m ≤ I := by
  rw [hilb, Submodule.finrank_eq_zero]
  refine ⟨fun h => ?_, fun h => (Submodule.eq_bot_iff _).2 fun t ht => funext fun w => ?_⟩
  · refine (Submodule.span_pow _ m).trans_le (Submodule.span_le.2 fun p hp => ?_)
    obtain ⟨w, rfl⟩ := exists_prod_X hp
    simp [← tensForm_single, tensForm_mem_iff, h]
  · have := Ideal.prod_mem_prod (s := Finset.univ) fun i _ =>
      (Ideal.subset_span ⟨w i, rfl⟩ : (X (w i) : MvPolynomial ι F) ∈ Ideal.span (Set.range X))
    simpa using ht (Pi.single w 1) (h (by simpa [tensForm_single] using this))

theorem hilb_eq_zero_of_le (h : hilb I e = 0) (he : e ≤ m) : hilb I m = 0 :=
  hilb_eq_zero_iff.2 ((Ideal.pow_le_pow_right he).trans (hilb_eq_zero_iff.1 h))

/-- The Hilbert function of a prime ideal is bounded, or it grows at least linearly: cut with a coordinate. -/
theorem IsFormPrime.hilb_cases (hp : IsFormPrime I) (h : IsGraded I) :
    (∃ s, ∀ᶠ m in atTop, hilb I m ≤ s) ∨ ∀ m, m ≤ hilb I m := by
  by_cases hX : ∀ i, X i ∈ I
  · have zero : hilb I 1 = 0 :=
      hilb_eq_zero_iff.2 ((pow_one _).trans_le (Ideal.span_le.2 (Set.range_subset_iff.2 hX)))
    exact .inl ⟨0, (eventually_ge_atTop 1).mono fun m hm => (hilb_eq_zero_of_le zero hm).le⟩
  obtain ⟨i, hi⟩ := not_forall.1 hX
  let g : (Fin 1 → ι) → F := Pi.single (fun _ => i) 1
  have step (m) : hilb I (m + 1) = hilb (addForm I g) (m + 1) + hilb I m :=
    add_comm 1 m ▸ hp.hilb_add h (by simpa [g, tensForm_single] using hi) m
  by_cases cut : ∃ N, hilb (addForm I g) N = 0
  · obtain ⟨N, hN⟩ := cut
    refine .inl ⟨hilb I N, eventually_atTop.2 ⟨N, Nat.le_induction le_rfl fun m hm ih => ?_⟩⟩
    rwa [step, hilb_eq_zero_of_le hN (hm.trans m.le_succ), zero_add]
  · refine .inr (Nat.rec (Nat.zero_le _) fun m ih => ?_)
    rw [step, Nat.succ_eq_add_one, add_comm m]
    exact add_le_add (Nat.pos_of_ne_zero (not_exists.1 cut _)) ih

/-! ## Extension of the field; zeros -/

/-- The ideal that `I` generates over an extension `F'`. -/
noncomputable abbrev idealExt (F' : Type) [Field F'] [Algebra F F'] (I : Ideal (MvPolynomial ι F)) :
    Ideal (MvPolynomial ι F') := I.map (MvPolynomial.map (algebraMap F F'))

/-- `ξ ≠ 0` is a zero of all elements of `I`. -/
@[expose] def IsZeroOf {F' : Type} [Field F'] [Algebra F F'] (ξ : ι → F') (I : Ideal (MvPolynomial ι F)) : Prop :=
  ξ ≠ 0 ∧ ∀ f ∈ I, aeval ξ f = 0

section
omit [Fintype ι]
variable (F' : Type) [Field F'] [Algebra F F']

theorem IsGraded.idealExt (h : IsGraded I) : IsGraded (idealExt F' I) := by
  obtain ⟨S, rfl⟩ := (Ideal.IsHomogeneous.iff_exists ..).1 h
  rw [QL.idealExt, Ideal.map_span]
  refine Ideal.homogeneous_span _ _ ?_
  rintro _ ⟨_, ⟨⟨p, n, hp⟩, -, rfl⟩, rfl⟩
  exact ⟨n, IsHomogeneous.map hp _⟩

variable {F'} in
/-- A linear form on `F'` applied to all coefficients. -/
private noncomputable def coeffMap (φ : Dual F F') : MvPolynomial ι F' →ₗ[F] MvPolynomial ι F :=
  (TensorProduct.lid F _).toLinearMap ∘ₗ φ.rTensor _ ∘ₗ
    ((algebraTensorAlgEquiv F F').symm.toLinearMap.restrictScalars F)

private theorem coeffMap_smul (φ : Dual F F') (c : F') (q : MvPolynomial ι F) :
    coeffMap φ (c • MvPolynomial.map (algebraMap F F') q) = φ c • q := by
  simp [coeffMap, ← algebraTensorAlgEquiv_tmul]

private theorem coeffMap_mem (φ : Dual F F') {p : MvPolynomial ι F'} (hp : p ∈ idealExt F' I) : coeffMap φ p ∈ I := by
  suffices ∀ r, coeffMap φ (r * p) ∈ I by simpa using this 1
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨q, hq, rfl⟩ := hp
    intro r
    obtain ⟨z, rfl⟩ := (algebraTensorAlgEquiv F F').surjective r
    induction z with
    | tmul c q' =>
      rw [algebraTensorAlgEquiv_tmul, smul_mul_assoc, ← map_mul, coeffMap_smul]
      exact I.smul_of_tower_mem _ (I.mul_mem_left _ hq)
    | add a b ha hb => simpa [add_mul] using add_mem ha hb
  | zero => simp
  | add a b _ _ ha hb => exact fun r => by simpa [mul_add] using add_mem (ha r) (hb r)
  | smul s a _ ha => exact fun r => by simpa [mul_assoc] using ha (r * s)

private theorem coeffMap_tensForm [Fintype ι] (φ : Dual F F') {m : ℕ} (f : (Fin m → ι) → F') :
    coeffMap φ (tensForm f) = tensForm (φ ∘ f) := by
  simp only [tensForm, map_sum, ← smul_eq_C_mul]
  exact Finset.sum_congr rfl fun w _ => by simpa using coeffMap_smul F' φ (f w) (∏ i, X (w i))

theorem annih_idealExt [Fintype ι] (I : Ideal (MvPolynomial ι F)) (m : ℕ) :
    annih (idealExt F' I) m = spanExt F' (annih I m) := by
  refine le_antisymm (fun t ht => (mem_spanExt F').2 fun φ => ?_) (Submodule.span_le.2 ?_)
  · intro f hf
    have := ht (atPlace (algebraMap F F') f)
      (by simpa [tensForm] using Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap F F')) hf)
    simpa [dotProduct, ← Algebra.smul_def] using congrArg φ this
  · rintro _ ⟨t, ht, rfl⟩ f hf
    refine (forall_dual_apply_eq_zero_iff F _).1 fun φ => ?_
    have := ht _ (coeffMap_tensForm F' φ f ▸ coeffMap_mem F' φ hf)
    rw [dotProduct_comm] at this ⊢
    simpa [dotProduct, ← Algebra.smul_def] using this

theorem hilb_idealExt [Fintype ι] (I : Ideal (MvPolynomial ι F)) (m : ℕ) :
    hilb (idealExt F' I) m = hilb I m := by
  rw [hilb, annih_idealExt, finrank_spanExt, hilb]

theorem isZeroOf_idealExt {F'' : Type} [Field F''] [Algebra F' F''] [Algebra F F''] [IsScalarTower F F' F'']
    {ξ : ι → F''} : IsZeroOf ξ (idealExt F' I) ↔ IsZeroOf ξ I := and_congr_right fun _ =>
  ⟨fun h f hf => (aeval_map_algebraMap F' ξ f).symm.trans (h _ (Ideal.mem_map_of_mem _ hf)),
    fun h => Ideal.map_le_iff_le_comap (K := RingHom.ker (aeval ξ)).2 fun f hf =>
      (aeval_map_algebraMap F' ξ f).trans (h f hf)⟩

end

theorem IsZeroOf.vpow_mem_annih {ξ : ι → F} (h : IsZeroOf ξ I) (m : ℕ) : tensorPowerVector ξ m ∈ annih I m :=
  fun f hf => (aeval_tensForm f ξ).symm.trans (h.2 _ hf)

/-- The Nullstellensatz: an ideal whose Hilbert function does not vanish from some degree on has a zero over a finite
extension. -/
theorem exists_isZeroOf [NumberField F] (h0 : ¬∀ᶠ m in atTop, hilb I m = 0) :
    ∃ (F' : Type) (_ : Field F') (_ : NumberField F') (_ : Algebra F F') (ξ : ι → F'), IsZeroOf ξ I := by
  obtain ⟨ξ, h1, h2⟩ : ∃ ξ : ι → AlgebraicClosure F, IsZeroOf ξ I := by_contra fun hn => h0 <| by
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := Ideal.span (Set.range X)) (J := I)
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
        rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure F)]
        intro x hx
        obtain rfl : x = 0 := by_contra fun h => hn ⟨x, h, hx⟩
        simp)) (IsNoetherian.noetherian _)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hilb_eq_zero_of_le (hilb_eq_zero_iff.2 hn) hm
  let L := IntermediateField.adjoin F (Set.range ξ)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨L, inferInstance, .of_module_finite F L, inferInstance,
    fun i => ⟨ξ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩,
    fun h => h1 (funext fun i => congrArg Subtype.val (congrFun h i)), fun f hf => ?_⟩
  exact (map_eq_zero (algebraMap L (AlgebraicClosure F))).1 ((aeval_algebraMap_apply ..).symm.trans (h2 f hf))

theorem IsZeroOf.hilb_pos {ξ : ι → F} (h : IsZeroOf ξ I) (m : ℕ) : 0 < hilb I m :=
  finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, h.vpow_mem_annih m⟩, Subtype.coe_ne_coe.1 (tensorOfFamily_ne_zero fun _ => h.1)⟩

theorem IsZeroOf.addForm {ξ : ι → F} (h : IsZeroOf ξ I) (hg : aeval ξ (tensForm g) = 0) : IsZeroOf ξ (addForm I g) :=
  ⟨h.1, sup_le (a := I) (c := RingHom.ker (aeval ξ)) h.2 ((Ideal.span_singleton_le_iff_mem _).2 hg)⟩

theorem IsZeroOf.colForm {ξ : ι → F} (h : IsZeroOf ξ I) (hg : aeval ξ (tensForm g) ≠ 0) : IsZeroOf ξ (colForm I g) :=
  ⟨h.1, fun _ hf => (mul_eq_zero.1 ((map_mul ..).symm.trans (h.2 _ (mem_colForm.1 hf)))).resolve_left hg⟩

/-- A prime ideal with a bounded Hilbert function and a rational zero is the ideal of this point: a form outside `I`
that vanishes at the point would make the Hilbert function grow. -/
theorem IsFormPrime.hilb_eq_one (hp : IsFormPrime I) (h : IsGraded I) {ξ : ι → F} (hξ : IsZeroOf ξ I) {s : ℕ}
    (hs : ∀ᶠ m in atTop, hilb I m ≤ s) (m : ℕ) : hilb I m = 1 := by
  have le_line : annih I m ≤ .span F {tensorPowerVector ξ m} := fun t ht => by
    refine Submodule.mem_of_forall_mem_perp fun f hf => ht f (by_contra fun outside => ?_)
    have vanishes : aeval ξ (tensForm f) = 0 :=
      (aeval_tensForm f ξ).trans ((dotProduct_comm ..).trans (hf _ (Submodule.mem_span_singleton_self _)))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hs
    have grows (j : ℕ) : j ≤ hilb I (j * m + N) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        rw [show (j + 1) * m + N = m + (j * m + N) by ring, hp.hilb_add h outside, add_comm j]
        exact add_le_add ((hξ.addForm vanishes).hilb_pos _) ih
    exact (grows (s + 1)).not_gt (Nat.lt_succ_of_le (hN _ (Nat.le_add_left ..)))
  exact ((Submodule.finrank_mono le_line).trans
    (finrank_span_singleton (tensorOfFamily_ne_zero fun _ => hξ.1)).le).antisymm
    (hξ.hilb_pos m)

end QL
