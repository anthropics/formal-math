/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Module.Ideals
public import QL.P01.Square.Filtered
import QL.P01.Weyl.Decomp
import QL.P01.Weyl.Full
import QL.P01.Weyl.Tab

/-! # The proof of Lemma D.1, Step 2: the projections `ϖ_α`

In each weight space a `ℤ`-basis that is adapted to the chain of the `X_(≤ α)` is put together from Hermite normal
forms; `ϖ_α` is the projection onto the span of an initial segment along the span of the other elements. Vectors of `V_ν
⊗ V_ν` are written in the basis `(y_Q ⊗ y_Q')`. -/

public section

namespace QL.Maps

open Matrix NumberField Submodule Module Square

open scoped Kronecker

section General

variable {J σ 𝒜 : Type} {wt : J → σ} {s : σ}

/-! ## Lists as bases -/

variable {Λ : Submodule ℤ (J → ℚ)} {Y Y' : Submodule ℚ (J → ℚ)} {b : List (J → ℚ)} {k : ℕ}

private theorem indep_ofFn {n : ℕ} {f : Fin n → J → ℚ} (h : LinearIndependent ℤ f) :
    LinearIndependent ℤ (List.ofFn f).get := by
  convert h.comp _ (Fin.cast_injective List.length_ofFn) using 1
  exact funext fun i => List.get_ofFn f i

section
variable (h : IsBasis b.get Λ ℤ)
include h

/-- Proof of D.1, Step 2: the projection onto the span of the first `k` elements along the span of the others. -/
@[expose] noncomputable def cutAt (k : ℕ) : Λ →ₗ[ℤ] J → ℚ :=
  h.toBasis.constr ℤ fun i => if i.1 < k then b.get i else 0

private theorem mem_span_basis {S : Set (Fin b.length)} {x : Λ} (hx : x.1 ∈ span ℤ (b.get '' S)) :
    x ∈ span ℤ (h.toBasis '' S) := by
  rw [← apply_mem_span_image_iff_mem_span Λ.subtype_injective, Set.image_image]
  simpa only [subtype_apply, h.coe_toBasis] using hx

theorem cut_of_mem_segment {x : Λ} (hx : x.1 ∈ span ℤ (b.get '' {i | i.1 < k})) : cutAt h k x = x := by
  refine (span_le (p := LinearMap.eqLocus (cutAt h k) Λ.subtype)).2 ?_ (mem_span_basis h hx)
  rintro _ ⟨i, hi, rfl⟩
  exact (h.toBasis.constr_basis ..).trans ((ite_eq_left hi).trans (h.coe_toBasis i).symm)

theorem cut_mem_segment (x : Λ) : cutAt h k x ∈ span ℤ (b.get '' {i | i.1 < k}) := by
  refine mem_comap.1 ((span_le (p := .comap (cutAt h k) _)).2 ?_ (h.toBasis.mem_span x))
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_comap, cutAt, Basis.constr_basis]
  split_ifs with hi
  exacts [subset_span ⟨i, hi, rfl⟩, zero_mem _]

end

theorem cutAfter_eq (h : IsBasis b.get Λ ℤ) (x : Λ) : cutAfter b k x = cutAt h k x := by
  have coord : intSolve b.get x = h.toBasis.equivFun x := by
    refine h.indep.fintypeLinearCombination_injective ((h.latticePoint_intSolve x.2).trans ?_)
    conv_lhs => rw [← h.toBasis.sum_equivFun x]
    simp only [AddSubmonoidClass.coe_finsetSum, coe_smul, h.coe_toBasis]
    rfl
  rw [cutAfter, coord, cutAt, Basis.constr_apply_fintype, latticePoint_apply]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-! ## Weight spaces -/

/-- The subspace `X` is the sum of its weight spaces. -/
@[expose] def Graded [DecidableEq σ] (wt : J → σ) (X : Submodule ℚ (J → ℚ)) : Prop :=
  ∀ x ∈ X, ∀ s, (fun j => if wt j = s then x j else 0) ∈ X

theorem mem_wtSpace {A F : Type} [Ring A] [AddCommGroup F] [Module A F] {x : J → F} :
    x ∈ wtSpace A F wt s ↔ ∀ j, wt j ≠ s → x j = 0 := by simp [wtSpace]

/-- Submodules of the different weight spaces form a direct sum. -/
theorem iSupIndep_of_le {A F : Type} [Ring A] [AddCommGroup F] [Module A F] {M : σ → Submodule A (J → F)}
    (h : ∀ s, M s ≤ wtSpace A F wt s) : iSupIndep M := fun s => disjoint_def.2 fun x hx hx' => funext fun j => by
  by_cases e : wt j = s
  · exact (iSup₂_le (a := LinearMap.ker (LinearMap.proj j)) fun t ht y hy =>
      mem_wtSpace.1 (h t hy) j (e ▸ Ne.symm ht)) hx'
  · exact mem_wtSpace.1 (h s hx) j e

/-- The entry for the weight of an index, in a table over the list of the weights. -/
theorem getD_weights [Enumeration J] [DecidableEq σ] {β : Type} (f : σ → β) (d : β) (j : J) :
    ((Enumeration.list.map wt).dedup.map f).getD ((Enumeration.list.map wt).dedup.idxOf (wt j)) d = f (wt j) := by
  have mem : wt j ∈ (Enumeration.list.map wt).dedup := List.mem_dedup.2 (List.mem_map_of_mem (Enumeration.complete j))
  simp [List.getD_eq_getElem?_getD, List.getElem?_idxOf mem]

theorem single_mem_wtLat [DecidableEq J] (j : J) : Pi.single j 1 ∈ wtLat wt (wt j) :=
  ⟨fun i => ⟨if i = j then 1 else 0, by simp [Pi.single_apply]⟩,
    mem_wtSpace.2 fun _ h => Pi.single_eq_of_ne (fun e => h (congrArg wt e)) _⟩

/-- For a subspace `X` that is the sum of its weight spaces, `B^ℤ ∩ X` is the sum of the `B^ℤ_σ ∩ X`. -/
theorem iSup_wtLat_inf [Fintype J] [DecidableEq σ] {X : Submodule ℚ (J → ℚ)} (hX : Graded wt X) :
    ⨆ s, wtLat wt s ⊓ X.restrictScalars ℤ = integerVectors J ⊓ X.restrictScalars ℤ := by
  refine le_antisymm (iSup_le fun _ => inf_le_inf_right _ inf_le_left) fun x hx => ?_
  have e : x = ∑ s ∈ Finset.univ.image wt, fun j => if wt j = s then x j else 0 := funext fun j => by
    simp [Finset.sum_apply]
  refine e ▸ sum_mem fun s _ => mem_iSup_of_mem s ⟨⟨fun j => ?_, mem_wtSpace.2 fun j h => ?_⟩, hX x hx.2 s⟩
  · beta_reduce
    split_ifs
    exacts [hx.1 j, ⟨0, Int.cast_zero.symm⟩]
  · exact ite_eq_right h

variable [Fintype J] [DecidableEq J]

/-- Proof of D.1, Step 2: the `y_Q ⊗ y_Q'` of weight `σ` form a basis of `B^ℤ_σ`. -/
theorem basis_wtLat : LinearIndependent ℤ (fun j : {j // wt j = s} => (Pi.single j.1 1 : J → ℚ)) ∧
    span ℤ (Set.range fun j : {j // wt j = s} => (Pi.single j.1 1 : J → ℚ)) = wtLat wt s := by
  refine ⟨?_, le_antisymm (span_le.2 (Set.range_subset_iff.2 ?_)) fun x hx => ?_⟩
  · simpa [Function.comp_def] using ((Pi.basisFun ℚ J).linearIndependent.restrict_scalars' ℤ).comp
      (Subtype.val : {j // wt j = s} → J) Subtype.val_injective
  · rintro ⟨j, rfl⟩
    exact single_mem_wtLat j
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun j _ => ?_
  by_cases e : wt j = s
  · obtain ⟨z, hz⟩ := hx.1 j
    convert smul_mem _ z (subset_span (Set.mem_range_self (⟨j, e⟩ : {j // wt j = s})))
    rw [← Pi.single_smul, zsmul_one, ← hz]
  · simp [mem_wtSpace.1 hx.2 j e]

/-- Proof of D.1, Step 2: `B^ℤ` is the direct sum of its weight spaces. -/
theorem iSup_wtLat : iSupIndep (fun s => wtLat wt s) ∧ ⨆ s, wtLat wt s = integerVectors J := by
  refine ⟨iSupIndep_of_le (wt := wt) fun _ => inf_le_right, le_antisymm (iSup_le fun _ => inf_le_left) fun x hx => ?_⟩
  choose z hz using hx
  rw [show x = ∑ j, z j • Pi.single j 1 from funext fun j => by simp [Pi.single_apply, hz]]
  exact sum_mem fun j _ => zsmul_mem (mem_iSup_of_mem _ (single_mem_wtLat j)) _

theorem fg_wtLat (s : σ) : (wtLat wt s).FG := basis_wtLat (wt := wt).2 ▸ fg_span (Set.finite_range _)

/-! ## Bases that are adapted to a chain of subspaces -/

theorem ker_compl : LinearMap.ker ((1 - projOf Y).mulVecLin.restrictScalars ℤ) = Y.restrictScalars ℤ :=
  congrArg (restrictScalars ℤ) (ker_one_sub_projOf Y)

variable [Enumeration J]

theorem append_piece (hΛ : Λ.FG) (h : IsBasis b.get (Λ ⊓ Y.restrictScalars ℤ) ℤ) (le : Y ≤ Y') :
    IsBasis (b ++ piece Λ Y Y').get (Λ ⊓ Y'.restrictScalars ℤ) ℤ := by
  let f := (1 - projOf Y).mulVecLin.restrictScalars ℤ
  have hf : LinearMap.ker f = Y.restrictScalars ℤ := ker_compl
  have fg : (Λ ⊓ Y'.restrictScalars ℤ).FG := hΛ.of_le inf_le_left
  refine ⟨?_, ?_⟩
  · rw [piece, ← List.ofFn_get b, ← List.ofFn_fin_append]
    refine indep_ofFn ((linearIndependent_equiv finSumFinEquiv).1 ?_)
    convert h.indep.sum_type (linearIndependent_zLift fg f)
      ((disjoint_zLift fg f).mono_left (h.spannedLattice_eq.trans_le (hf ▸ inf_le_right))) using 1
    ext (i | i) : 1 <;> simp [f]
  · rw [spannedLattice, ← sup_zLift fg f, hf, inf_assoc,
      inf_eq_right (a := Y'.restrictScalars ℤ) |>.2 fun _ hx => le hx, ← h.spannedLattice_eq, ← span_union,
      Set.range_list_get, Set.range_list_get]
    congr 1
    ext
    simp [piece, f]

private theorem glue_spec (hΛ : Λ.FG) {L : List (Submodule ℚ (J → ℚ))} (hL : (Y :: L).Pairwise (· ≤ ·))
    (h : IsBasis b.get (Λ ⊓ Y.restrictScalars ℤ) ℤ) :
    IsBasis (b ++ glue Λ Y L).get (Λ ⊓ (L.getLastD Y).restrictScalars ℤ) ℤ ∧
      ∀ Y' ∈ L, ∃ b', b' <+: b ++ glue Λ Y L ∧ IsBasis b'.get (Λ ⊓ Y'.restrictScalars ℤ) ℤ := by
  induction L generalizing Y b with
  | nil => exact ⟨by rwa [show glue Λ Y [] = [] from rfl, List.append_nil], nofun⟩
  | cons Y' L ih =>
    have h' := append_piece hΛ h (List.rel_of_pairwise_cons hL List.mem_cons_self)
    have e : b ++ glue Λ Y (Y' :: L) = b ++ piece Λ Y Y' ++ glue Λ Y' L := (List.append_assoc ..).symm
    obtain ⟨h₁, h₂⟩ := ih hL.of_cons h'
    rw [e, List.getLastD_cons]
    exact ⟨h₁, List.forall_mem_cons.2 ⟨⟨_, List.prefix_append .., h'⟩, h₂⟩⟩

variable [LinearOrder 𝒜] [Enumeration 𝒜] {X : 𝒜 → Submodule ℚ (J → ℚ)}

/-- Proof of D.1, Step 2: the list is a `ℤ`-basis of `Λ`, and for every `α` an initial segment is a basis of `Λ ∩
X_α`. -/
theorem flagList_spec (hX : Monotone X) (hΛ : Λ.FG) : IsBasis (flagList Λ X).get Λ ℤ ∧ ∀ α,
    IsBasis ((flagList Λ X).take (finrank ℤ ↥(Λ ⊓ (X α).restrictScalars ℤ))).get (Λ ⊓ (X α).restrictScalars ℤ) ℤ := by
  obtain ⟨h₁, h₂⟩ := glue_spec (Y := ⊥) (b := [])
    (L := ((Enumeration.list : List 𝒜).insertionSort (· ≤ ·)).map X ++ [⊤]) hΛ
    (.cons (fun _ _ => bot_le) (List.pairwise_append.2 ⟨(List.pairwise_insertionSort _ _).map _ fun _ _ h => hX h,
      List.pairwise_singleton .., by simp +contextual⟩))
        ⟨@linearIndependent_empty_type _ _ _ _ _ _ _ (Fin.isEmpty' ..), by simp [spannedLattice]⟩
  refine ⟨by simpa [flagList] using h₁, fun α => ?_⟩
  obtain ⟨b', hb, h⟩ := h₂ (X α) (by simp)
  rw [show finrank ℤ _ = b'.length from h.latticeRank_eq,
    ← List.prefix_iff_eq_take.1 (show b' <+: flagList Λ X from hb)]
  exact h

theorem span_flagList_segment (hX : Monotone X) (hΛ : Λ.FG) (α : 𝒜) : span ℤ ((flagList Λ X).get ''
    {i | i.1 < finrank ℤ ↥(Λ ⊓ (X α).restrictScalars ℤ)}) = Λ ⊓ (X α).restrictScalars ℤ := by
  refine Eq.trans (congrArg _ ?_) ((flagList_spec hX hΛ).2 α).spannedLattice_eq
  rw [Set.range_list_get]
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_take_iff_getElem, lt_min_iff]
  exact ⟨fun ⟨i, hi, e⟩ => ⟨i, ⟨hi, i.2⟩, e⟩, fun ⟨i, hi, e⟩ => ⟨⟨i, hi.2⟩, hi.1, e⟩⟩

/-! ## The projections -/

variable (hX : Monotone X) (α : 𝒜)
include hX

private theorem cut_mem (x : wtLat wt s) : cutAt (flagList_spec hX (fg_wtLat s)).1
    (finrank ℤ ↥(wtLat wt s ⊓ (X α).restrictScalars ℤ)) x ∈ wtLat wt s ⊓ (X α).restrictScalars ℤ :=
  (span_flagList_segment hX (fg_wtLat s) α).le (cut_mem_segment _ x)

/-- On `B^ℤ_σ` the matrix acts as the projection. -/
theorem projZ_mulVec (x : wtLat wt s) : (projZ wt X α).map Int.cast *ᵥ x.1 =
    cutAt (flagList_spec hX (fg_wtLat s)).1 (finrank ℤ ↥(wtLat wt s ⊓ (X α).restrictScalars ℤ)) x := by
  refine LinearMap.congr_fun (LinearMap.ext_on_range (f := (mulVecLin _).restrictScalars ℤ ∘ₗ (wtLat wt s).subtype)
    ((span_range_subtype_eq_top_iff _ fun _ => basis_wtLat.2.le (subset_span ⟨_, rfl⟩)).2 basis_wtLat.2) ?_) x
  rintro ⟨j, rfl⟩
  ext i
  obtain ⟨z, hz⟩ := (cut_mem hX α ⟨_, single_mem_wtLat (wt := wt) j⟩).1.1 i
  rw [← cutAfter_eq] at hz ⊢
  simp [projZ, hz]

/-- Proof of D.1, Step 2: `ϖ_α` maps `B^ℤ_σ` to `B^ℤ_σ ∩ X_(≤ α)`. -/
theorem projZ_mulVec_mem {x : J → ℚ} (hx : x ∈ wtLat wt s) :
    (projZ wt X α).map Int.cast *ᵥ x ∈ wtLat wt s ⊓ (X α).restrictScalars ℤ :=
  projZ_mulVec hX α ⟨x, hx⟩ ▸ cut_mem hX α _

/-- Proof of D.1, Step 2: `ϖ_α` is the identity on `B^ℤ_σ ∩ X_(≤ α)`. -/
theorem projZ_mulVec_eq {x : J → ℚ} (hx : x ∈ wtLat wt s ⊓ (X α).restrictScalars ℤ) :
    (projZ wt X α).map Int.cast *ᵥ x = x :=
  (projZ_mulVec hX α ⟨x, hx.1⟩).trans
    (cut_of_mem_segment _ ((span_flagList_segment hX (fg_wtLat s) α).ge hx))

variable [DecidableEq σ] {α} (graded : Graded wt (X α))
include graded

/-- `ϖ_α` is a projection of `B^ℤ` onto `B^ℤ ∩ X_(≤ α)` that preserves the weight spaces. -/
theorem projZ_spec :
    (∀ x ∈ integerVectors J, (projZ wt X α).map Int.cast *ᵥ x ∈ integerVectors J ⊓ (X α).restrictScalars ℤ) ∧
    (∀ x ∈ integerVectors J ⊓ (X α).restrictScalars ℤ, (projZ wt X α).map Int.cast *ᵥ x = x) ∧
    ∀ s, ∀ x ∈ wtLat wt s, (projZ wt X α).map Int.cast *ᵥ x ∈ wtLat wt s := by
  let f := ((projZ wt X α).map (Int.cast : ℤ → ℚ)).mulVecLin.restrictScalars ℤ
  have maps : ⨆ s, wtLat wt s ≤ (integerVectors J ⊓ (X α).restrictScalars ℤ).comap f := iSup_le fun s y hy =>
    ⟨(projZ_mulVec_mem hX α hy).1.1, (projZ_mulVec_mem hX α hy).2⟩
  have fix : ⨆ s, wtLat wt s ⊓ (X α).restrictScalars ℤ ≤ LinearMap.eqLocus f LinearMap.id :=
    iSup_le fun s y hy => projZ_mulVec_eq hX α hy
  rw [iSup_wtLat.2] at maps
  rw [iSup_wtLat_inf graded] at fix
  exact ⟨fun _ hx => maps hx, fun _ hx => fix hx, fun s x hx => (projZ_mulVec_mem hX α hx).1⟩

/-- It is the identity on `X_(≤ α)` over every field. -/
theorem projZ_mulVec_extQ {E : Type} [Field E] [CharZero E] {x : J → E} (hx : x ∈ extQ E (X α)) :
    (projZ wt X α).map Int.cast *ᵥ x = x := by
  refine extQ_le_iff (W := LinearMap.eqLocus (mulVecLin _) LinearMap.id) |>.2 (fun y hy => ?_) hx
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) y
  have h := (projZ_spec hX graded).2.1 (d.1 • y) ⟨fun j => (hd j).imp fun _ => .symm, zsmul_mem hy _⟩
  rw [mulVec_smul, smul_right_inj (nonZeroDivisors.coe_ne_zero d)] at h
  exact funext fun j => by simpa [mulVec, dotProduct] using congrArg (Rat.cast : ℚ → E) (congrFun h j)

end General

/-! ## Modules `⨁_σ 𝔠_σ Λ_σ` -/

section Ideals

variable {J σ 𝒜 : Type} {wt : J → σ} {s : σ} {E : Type} [Field E]

/-- The module `𝔞 Λ ⊆ E^J` for a lattice `Λ ⊆ ℚ^J`. -/
@[expose] noncomputable def idealLat (𝔞 : FractionalIdealOf E) (Λ : Submodule ℤ (J → ℚ)) : Submodule (𝓞 E) (J → E) :=
  idealSmul 𝔞 (span (𝓞 E) ((fun x j => (x j : E)) '' (Λ : Set (J → ℚ))))

theorem smul_mem_idealLat {𝔞 : FractionalIdealOf E} {Λ : Submodule ℤ (J → ℚ)} {c : E} (hc : c ∈ 𝔞) {x : J → ℚ}
    (hx : x ∈ Λ) :
    (c • fun j => (x j : E)) ∈ idealLat 𝔞 Λ := smul_mem_idealSmul hc (subset_span ⟨x, hx, rfl⟩)

theorem idealLat_le {𝔞 : FractionalIdealOf E} {Λ : Submodule ℤ (J → ℚ)} {Y : Submodule (𝓞 E) (J → E)}
    (h : ∀ c ∈ 𝔞, ∀ x ∈ Λ, (c • fun j => (x j : E)) ∈ Y) : idealLat 𝔞 Λ ≤ Y :=
  idealSmul_le.2 fun c hc _ hx => span_le (p := Y.comap (DistribSMul.toLinearMap _ _ c)).2
    (Set.forall_mem_image.2 (h c hc)) hx

variable (𝔠 : σ → FractionalIdealOf E)

private theorem idealLat_wtLat_le :
    idealLat (𝔠 s) (wtLat wt s) ≤ directSumOfIdeals (fun j => 𝔠 (wt j)) ⊓ wtSpace (𝓞 E) E wt s := by
  refine idealLat_le fun c hc x hx => ⟨mem_directSumOfIdeals.2 fun j => ?_, mem_wtSpace.2 fun j h => ?_⟩
  · by_cases e : wt j = s
    · obtain ⟨z, hz⟩ := hx.1 j
      rw [Pi.smul_apply, hz, Rat.cast_intCast, smul_eq_mul, mul_comm, ← zsmul_eq_mul, e]
      exact (𝔠 s : Submodule (𝓞 E) E).toAddSubgroup.zsmul_mem hc _
    · simp [mem_wtSpace.1 hx.2 j e, FractionalIdeal.zero_mem]
  · simp [mem_wtSpace.1 hx.2 j h]

variable [Fintype J] [DecidableEq J]

/-- `B = ⨁_σ 𝔞^σ B^ℤ_σ`, for any ideals in the place of the `𝔞^σ`. -/
theorem idealPi_eq_iSup : iSupIndep (fun s => idealLat (𝔠 s) (wtLat wt s)) ∧
    directSumOfIdeals (fun j => 𝔠 (wt j)) = ⨆ s, idealLat (𝔠 s) (wtLat wt s) := by
  refine ⟨iSupIndep_of_le fun s => (idealLat_wtLat_le 𝔠).trans inf_le_right,
    le_antisymm (fun x hx => ?_) (iSup_le fun s => (idealLat_wtLat_le 𝔠).trans inf_le_left)⟩
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun j _ => mem_iSup_of_mem (wt j) ?_
  convert smul_mem_idealLat (mem_directSumOfIdeals.1 hx j) (single_mem_wtLat j) using 1
  ext i
  by_cases h : i = j <;> simp [h]

/-- `B_(≤ α) = ⨁_σ 𝔞^σ (B^ℤ_σ ∩ X_(≤ α))`, for any ideals in the place of the `𝔞^σ`. -/
theorem idealPi_inf_eq_iSup [CharZero E] [DecidableEq σ] [Enumeration J] [LinearOrder 𝒜] [Enumeration 𝒜]
    {X : 𝒜 → Submodule ℚ (J → ℚ)} (hX : Monotone X) {α : 𝒜} (graded : Graded wt (X α)) :
    iSupIndep (fun s => idealLat (𝔠 s) (wtLat wt s ⊓ (X α).restrictScalars ℤ)) ∧
    directSumOfIdeals (fun j => 𝔠 (wt j)) ⊓ (extQ E (X α)).restrictScalars (𝓞 E) =
      ⨆ s, idealLat (𝔠 s) (wtLat wt s ⊓ (X α).restrictScalars ℤ) := by
  have le (s) : idealLat (𝔠 s) (wtLat wt s ⊓ (X α).restrictScalars ℤ) ≤ idealLat (𝔠 s) (wtLat wt s) :=
    idealLat_le fun c hc x hx => smul_mem_idealLat hc hx.1
  refine ⟨(idealPi_eq_iSup 𝔠).1.mono le, le_antisymm (fun x hx => ?_) (iSup_le fun s => le_inf
    ((le s).trans ((idealLat_wtLat_le 𝔠).trans inf_le_left))
    (idealLat_le fun c _ x hx => (extQ E (X α)).smul_mem c (ratCast_mem_extQ hx.2)))⟩
  rw [← projZ_mulVec_extQ hX graded hx.2, mulVec_eq_sum]
  refine sum_mem fun j _ => mem_iSup_of_mem (wt j) ?_
  convert smul_mem_idealLat (mem_directSumOfIdeals.1 hx.1 j) (projZ_mulVec_mem hX α (single_mem_wtLat j)) using 1
  ext i
  simp [mul_comm]

end Ideals

/-! ## The lattices `B = L_ν(U) ⊗ L_ν(U)` -/

variable {δ : ℕ} {ν : Shape δ} {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ}
  {R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν) ℚ} {E : Type} [Field E]

/-- PAPER. Proof of Lemma D.1, Step 2: in the basis `(y_Q ⊗ y_Q')` the lattice `B^ℤ = L_ν(ℤ^δ) ⊗ L_ν(ℤ^δ)` consists of
the integer vectors. -/
theorem mem_sqLat_free {T : Matrix (Fin δ) (Fin δ) ℚ} (hT : TotPos T) {x : SST ν × SST ν → ℚ} :
    x ∈ (((LatData.free T hT).weyl ν).lat.tensor
      ((LatData.free T hT).weyl ν).lat).carrierModule ↔ x ∈ integerVectors _ := by
  rw [LatData.tensor_weyl_mod, mem_directSumOfIdeals]
  refine forall_congr' fun p => ?_
  rw [show idealPow (LatData.free T hT).ideal _ = 1 by simp [idealPow, LatData.free], ← isIntegral_iff_mem_one,
    IsIntegrallyClosed.isIntegral_iff]
  exact exists_congr fun _ => eq_comm

/-- PAPER. Proof of Lemma D.1, Step 2: in the basis `(y_Q ⊗ y_Q')` the weight spaces of `V_ν ⊗ V_ν` are the
`wtSpace`. -/
theorem mem_weightSpace_iff {F : Type} [Field F] {s : Fin δ → ℕ} {x : SST ν × SST ν → F} :
    (yM ν F ⊗ₖ yM ν F) *ᵥ x ∈ (pairRep ν ν).weightSpace F s ↔ x ∈ wtSpace F F pairWt s := by
  refine ⟨fun h => mem_wtSpace.2 fun p hp => Eq.trans ?_ (h (p.1.1, p.2.1) hp), fun h q hq =>
    Finset.sum_eq_zero fun p _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun h0 => mem_wtSpace.1 h p fun e => hq ?_)⟩
  · conv_lhs => rw [← one_mulVec x, ← one_kronecker_one, ← yM_submatrix]
    rfl
  · have h₁ := wt_eq_of_yMat_ne_zero (A := q.1) (Q := p.1) fun e => left_ne_zero_of_mul h0 (by simp [e])
    have h₂ := wt_eq_of_yMat_ne_zero (A := q.2) (Q := p.2) fun e => right_ne_zero_of_mul h0 (by simp [e])
    exact (congrArg₂ (· + ·) h₁ h₂).trans e

theorem monotone_ssFil : Monotone (ssFil ℚ R) := fun _ _ h _ hx =>
  mem_ssFil.2 fun β hβ => mem_ssFil.1 hx β (h.trans_lt hβ)

theorem extQ_ssFil [Finite 𝒜] [CharZero E] (α : 𝒜) : extQ E (ssFil ℚ R α) = ssFil E R α := by
  have e (K : Type) [Field K] : ssFil K R α = LinearMap.ker ((of fun p : Σ β : {β // α < β}, SST (lam β) =>
      ssMap (R p.1) p.2).map (Rat.cast : ℚ → K)).mulVecLin := by
    ext x
    simp only [ssFil, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, funext_iff, Sigma.forall, Subtype.forall]
    rfl
  rw [e, e, map_ratCast_self, extQ_ker]

/-- Proof of D.1, Step 2: `B = ⨁_σ 𝔞^σ B^ℤ_σ`. -/
theorem sqLat_mod_eq [NumberField E] (U : LatData E (Fin δ)) :
    iSupIndep (fun s => idealLat (idealPow U.ideal s) (wtLat (pairWt (ν := ν)) s)) ∧
      (sqLat U ν).carrierModule = ⨆ s, idealLat (idealPow U.ideal s) (wtLat pairWt s) :=
  ⟨(idealPi_eq_iSup _).1, (U.tensor_weyl_mod ν ν).trans (idealPi_eq_iSup (wt := pairWt) _).2⟩

/-- PAPER. Definition 20.5: `ssFil` is the space `X_(≤ α)` in the coordinates `y_Q ⊗ y_Q'`. -/
theorem mem_ssFil_iff_filLE [CharZero E] (hR : ∀ α, R α ∈ HomTo (pairRep ν ν) (VV ν ν ℚ) (lam α)) (α : 𝒜)
    (x : SST ν × SST ν → E) :
    x ∈ ssFil E R α ↔ kroneckerMap (· * ·) (yM ν E) (yM ν E) *ᵥ x ∈ filLE (extQ E (VV ν ν ℚ)) R α := by
  rw [mem_ssFil, mem_filLE]
  exact (forall₂_congr fun β _ => ssMap_mulVec_eq_zero_iff (hR β)).trans
    (and_iff_right (extQ_VV.ge (range_kronecker_yM.le ⟨x, rfl⟩))).symm

variable (hR : ∀ α, R α ∈ HomTo (pairRep ν ν) (VV ν ν ℚ) (lam α))
include hR

theorem graded_ssFil (α : 𝒜) : Graded pairWt (ssFil ℚ R α) := by
  simp only [Graded, ssFil, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
  refine fun x hx s β hβ => funext fun Q => Eq.trans ?_ (show ∑ p, (if Q.1.wt = s then ssR ℚ (R β) Q p * x p else 0) = 0
    by rw [Finset.sum_ite_irrel, Finset.sum_const_zero]; exact ite_eq_right_iff.2 fun _ => congrFun (hx β hβ) Q)
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : ssMap (R β) Q p = 0
  · simp [h]
  · simp [pairWt, wt_eq_of_ssMap_ne_zero (hR β) h]

variable [Enumeration 𝒜]

/-- Proof of Lemma D.1, Step 2, for (a) (iii): `ϖ_α` projects `B^ℤ` onto `B^ℤ ∩ X_(≤ α)` and preserves the weight
spaces. -/
theorem varpiZ_spec (α : 𝒜) :
    (∀ x ∈ integerVectors _, (varpiZ R α).map Int.cast *ᵥ x ∈ integerVectors _ ⊓ (ssFil ℚ R α).restrictScalars ℤ) ∧
    (∀ x ∈ integerVectors _ ⊓ (ssFil ℚ R α).restrictScalars ℤ, (varpiZ R α).map Int.cast *ᵥ x = x) ∧
    ∀ s, ∀ x ∈ wtLat pairWt s, (varpiZ R α).map Int.cast *ᵥ x ∈ wtLat pairWt s :=
  projZ_spec monotone_ssFil (graded_ssFil hR α)

variable [NumberField E] (U : LatData E (Fin δ))

/-- Proof of D.1, Step 2: `B_(≤ α) = ⨁_σ 𝔞^σ (B^ℤ_σ ∩ X_(≤ α))`. -/
theorem sqLat_cut_eq (α : 𝒜) :
    iSupIndep (fun s => idealLat (idealPow U.ideal s) (wtLat pairWt s ⊓ (ssFil ℚ R α).restrictScalars ℤ)) ∧
    (sqLat U ν).intersection (ssFil E R α) =
      ⨆ s, idealLat (idealPow U.ideal s) (wtLat pairWt s ⊓ (ssFil ℚ R α).restrictScalars ℤ) := by
  have : Finite 𝒜 := .of_equiv _ (Enumeration.equiv 𝒜)
  rw [HermitianLattice.intersection, U.tensor_weyl_mod, ← extQ_ssFil (E := E)]
  exact idealPi_inf_eq_iSup (wt := pairWt) (idealPow U.ideal) monotone_ssFil (graded_ssFil hR α)

/-- Proof of D.1, Step 2, last sentence: the `ϖ_α` extend to `𝓞`-linear projections of `B` onto the `B_(≤ α)`. -/
theorem isProj_varpi : Square.IsProj U R (varpi R E) := by
  have act (α) (c : E) (x : SST ν × SST ν → ℚ) : varpi R E α *ᵥ (c • fun j => (x j : E)) =
      c • fun j => (((varpiZ R α).map Int.cast *ᵥ x) j : E) := by
    rw [mulVec_smul, varpi]
    exact congrArg _ (funext fun j => by simp [mulVec, dotProduct])
  let f (α) := (varpi R E α).mulVecLin.restrictScalars (𝓞 E)
  have maps (α) : (sqLat U ν).carrierModule ≤ ((sqLat U ν).intersection (ssFil E R α)).comap (f α) := by
    rw [(sqLat_mod_eq U).2, (sqLat_cut_eq hR U α).2]
    refine iSup_le fun s => idealLat_le fun c hc y hy => mem_comap.2 (mem_iSup_of_mem s ?_)
    exact (congrArg (· ∈ _) (act α c y)).mpr (smul_mem_idealLat hc (projZ_mulVec_mem monotone_ssFil α hy))
  have fix (α) : (sqLat U ν).intersection (ssFil E R α) ≤ LinearMap.eqLocus (f α) LinearMap.id := by
    rw [(sqLat_cut_eq hR U α).2]
    refine iSup_le fun s => idealLat_le fun c _ y hy => (act α c y).trans ?_
    rw [varpiZ, projZ_mulVec_eq monotone_ssFil α hy]
    rfl
  exact ⟨fun α _ hx => maps α hx, fun α _ hx => fix α hx⟩

end QL.Maps
