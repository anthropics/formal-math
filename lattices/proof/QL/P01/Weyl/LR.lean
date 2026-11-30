/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Weyl.Pieri
import QL.P01.Weyl.Irreducible
public import QL.P01.Weyl.Dim
import Mathlib.Algebra.MvPolynomial.Funext
import QL.LinAlg.Tensor.Two
import QL.P01.Weyl.Standard
public import QLStatement.P01.Lemmas.Three.Filtration

/-! # The Littlewood-Richardson rule and Pieri's formula -/

public section

namespace QL

/-! ## Characters and the Littlewood-Richardson rule (Fact 20.8, proof of (Multiplicities)) -/

section Characters

open Matrix Finset

variable {δ l : ℕ} {c : Fin l → ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {ρ : Rep δ ι} {ρ' : Rep δ κ} {X : Submodule ℚ (ι → ℚ)} {Y : Submodule ℚ (κ → ℚ)}

namespace LR

/-- The indeterminates `x_1, …, x_δ`. -/
noncomputable abbrev x (δ : ℕ) : Fin δ → MvPolynomial (Fin δ) ℚ := MvPolynomial.X

/-- The Schur polynomial `s_μ = ∑_T x^σ(T)`. -/
noncomputable abbrev schur (μ : Shape δ) : MvPolynomial (Fin δ) ℚ := schurPoly μ.len (x δ)

/-- The character `∑_σ dim X[σ] x^σ` of a subrepresentation. -/
@[expose] noncomputable def character (ρ : Rep δ ι) (X : Submodule ℚ (ι → ℚ)) : MvPolynomial (Fin δ) ℚ :=
  ∑ σ ∈ univ.image ρ.wt, Module.finrank ℚ (X ⊓ ρ.weightSpace ℚ σ :) • ∏ a, x δ a ^ σ a

/-- The value of the character at `z` is the trace of the diagonal matrix `z` on `X`. -/
theorem aeval_character {F : Type*} [Field F] [CharZero F] (hX : ρ.Invariant X) (z : Fin δ → F) :
    MvPolynomial.aeval z (character ρ X) = ((projOf X).map Rat.cast * ρ.mat (diagonal z)).trace := by
  rw [ρ.mat_diagonal, trace, ← sum_fiberwise_of_maps_to (g := ρ.wt) fun i hi => mem_image_of_mem _ hi, character,
    map_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp only [nsmul_eq_mul, _root_.map_mul, map_natCast, map_prod, map_pow, MvPolynomial.aeval_X,
    ← Rat.cast_natCast (α := F), hX.finrank_inf_weightSpace, Rat.cast_sum, sum_mul]
  exact sum_congr rfl fun i hi => by rw [diag_apply, mul_diagonal, (mem_filter.1 hi).2, map_apply]

private theorem eval_character (hX : ρ.Invariant X) (z : Fin δ → ℚ) :
    MvPolynomial.eval z (character ρ X) = (projOf X * ρ.mat (diagonal z)).trace := aeval_character hX z

/-- Proof of 20.8, first sentence: by (Characters) the character of `V_μ` is the Schur polynomial `s_μ`. -/
theorem character_V (μ : Shape δ) : character (tabRep μ) (V μ ℚ) = schur μ := by
  rw [schur, schurPoly, sum_subtype (p := Word.Semistandard) _ (by simp),
    ← sum_fiberwise_of_maps_to (g := fun Q : SST μ => Q.1.wt) (t := univ.image (tabRep μ).wt)
      fun Q _ => mem_image_of_mem _ (mem_univ Q.1), character]
  refine sum_congr rfl fun σ _ => ?_
  rw [finrank_V_inf_weightSpace, ← sum_const]
  exact sum_congr rfl fun Q hQ => by rw [(mem_filter.1 hQ).2]

/-- The character of a tensor product is the product of the characters. -/
theorem character_tensorSpan (hX : ρ.Invariant X) (hY : ρ'.Invariant Y) :
    character (ρ.kron ρ') (tensorSpan X Y) = character ρ X * character ρ' Y := MvPolynomial.funext fun z => by
  rw [_root_.map_mul, eval_character hX, eval_character hY, eval_character (hX.tensorSpan hY), projOf_tensorSpan,
    Rep.mat_kron, ← mul_kronecker_mul, trace_kronecker]

/-- The trace of `γ` on the `λ`-isotypic component is `dim Hom(X, V_λ)` times its trace on `V_λ`. -/
private theorem trace_projOf_isotypic (lam : Shape δ) (γ : Matrix (Fin δ) (Fin δ) ℚ) :
    (projOf (isotypic ρ X lam) * ρ.mat γ).trace =
      Module.finrank ℚ (HomTo ρ X lam) * (pr lam * (tabRep lam).mat γ).trace := by
  obtain ⟨b, h0, hb⟩ := exists_projOf_isotypic_eq ρ lam X
  have e (i) : ((b i).1ᵀ * (b i).1 * ρ.mat γ).trace =
      homInner (b i).1 (b i).1 * (pr lam * (tabRep lam).mat γ).trace := by
    rw [Matrix.mul_assoc, (b i).2.1.mul_mat, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm,
      HomTo.mul_transpose (b i).2 (b i).2, Matrix.smul_mul, trace_smul, smul_eq_mul]
  simp [hb, Matrix.sum_mul, trace_sum, e, h0]

/-- By (Isotypic components), the character of a tensor representation is `∑_λ dim Hom(X, V_λ) s_λ`. -/
theorem character_eq_sum (hX : ρ.Invariant X) (s : Finset (Shape δ)) (hs : ∀ lam ∉ s, HomTo ρ X lam = ⊥) :
    character ρ X = ∑ lam ∈ s, (Module.finrank ℚ (HomTo ρ X lam) : ℚ) • schur lam := by
  refine MvPolynomial.funext fun z => ?_
  rw [eval_character hX, ← sum_projOf_isotypic hX hs, Matrix.sum_mul, trace_sum, map_sum]
  refine sum_congr rfl fun lam _ => ?_
  rw [trace_projOf_isotypic, MvPolynomial.smul_eval, ← character_V, eval_character invariant_VW, pr]

/-- The weight of `T_(≥ j)`, the part of `T` in the columns `j, j + 1, …`, counted from the left and from 1. -/
@[expose] def wtFrom (T : Word δ c) (j : ℕ) : Fin δ → ℕ := ∑ i : Fin l with j ≤ i.rev.1 + 1, indicatorVector (T i).1

/-- Proof of 20.8: for `T = P` the part `T_(≥ j)` consists of `P_1, …, P_(l+1-j)`. -/
theorem wtFrom_eq_pwt (P : Word δ c) (j : ℕ) : wtFrom P j = P.pwt (l + 1 - j) :=
  sum_congr (filter_congr fun i _ => by rw [Fin.val_rev]; omega) fun _ _ => rfl

/-- Proof of 20.8: the tableaux of Stembridge's corollary are the `ν`-dominant ones. -/
theorem dominant_iff (ν : Shape δ) (T : Word δ c) :
    T.Dominant ν ↔ T.Semistandard ∧ ∀ j ≥ 1, Antitone (⇑ν + wtFrom T j) := by
  refine and_congr_right' ⟨fun h j hj => ?_, fun h i hi => ?_⟩
  · rw [wtFrom_eq_pwt]
    exact h _ (by omega)
  · simpa only [wtFrom_eq_pwt, show l + 1 - (l + 1 - i) = i by omega] using h (l + 1 - i) (by omega)

open Classical in
/-- PAPER. [Ste02, second Corollary, for the empty inner shape], as the proof of Fact 20.8 quotes it:
`s_ν s_ν' = ∑_T s_(ν + σ(T))`, over the semistandard tableaux `T` of shape `ν'` such that `ν + σ(T_(≥ j))` is a shape
for all `j ≥ 1`. The columns of `T` are listed from the right. -/
theorem stembridge (ν ν' : Shape δ) :
    let s (μ : Shape δ) : MvPolynomial (Fin δ) ℚ := ∑ T : Tab μ with T.Semistandard, ∏ a, .X a ^ T.wt a
    let σ (T : Tab ν') (j : ℕ) : Fin δ → ℕ := ∑ i with j ≤ i.rev.1 + 1, indicatorVector (T i).1
    s ν * s ν' = ∑ T : Tab ν' with T.Semistandard ∧ ∀ j ≥ 1, Antitone (⇑ν + σ T j), s (ν.addVec T.wt) :=
  (schur_mul_schur ν'.monotone_len ν (x δ)).trans (sum_congr (filter_congr fun T _ => dominant_iff ν T) fun _ _ => rfl)

/-- Proof of 20.8: the sum in Stembridge's corollary is over the `ν`-dominant tableaux. -/
theorem schur_mul_schur_eq (ν ν' : Shape δ) :
    schur ν * schur ν' = ∑ P : Tab ν' with Word.Dominant ν P, schur (ν.addVec P.wt) := by
  classical
  exact (stembridge ν ν').trans (sum_congr (filter_congr fun T _ => (dominant_iff ν T).symm) fun _ _ => rfl)

/-- The alternants of strictly decreasing exponents have different leading monomials. -/
private theorem coeff_alternant {σ τ : Fin δ → ℕ} (hσ : StrictAnti σ) (hτ : StrictAnti τ) :
    (alternant σ (x δ)).coeff (Finsupp.equivFunOnFinite.symm τ) = if σ = τ then 1 else 0 := by
  have e (w : Equiv.Perm (Fin δ)) : ∏ b, x δ (w b) ^ σ b =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (σ ∘ w.symm)) 1 := by
    rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
    exact Fintype.prod_equiv w _ _ fun b => by simp
  simp only [alternant, det_apply, of_apply, e, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_monomial, EmbeddingLike.apply_eq_iff_eq]
  rw [Fintype.sum_eq_single 1 fun w hw => ?_]
  · simp [← Equiv.Perm.inv_def]
  · rw [ite_eq_right fun h => hw ?_, smul_zero]
    have m : StrictMono w.symm := fun a b hab => hσ.lt_iff_gt.1 ((h ▸ hτ : StrictAnti (σ ∘ w.symm)) hab)
    exact Equiv.ext fun a => by simpa using (m.apply_eq (x := w a)).symm

private theorem strictAnti_add_staircase (ν : Shape δ) : StrictAnti (⇑ν + staircase δ) := fun _ _ hab =>
  add_lt_add_of_le_of_lt (ν.antitone hab.le) (Fin.rev_lt_rev.2 hab)

/-- Proof of 20.8, last sentence: the `s_λ` are linearly independent. -/
theorem linearIndependent_schur : LinearIndependent ℚ (schur : Shape δ → _) := by
  refine linearIndependent_iff'.2 fun s g h lam hl => ?_
  have e := congrArg (fun p => (alternant (staircase δ) (x δ) * p).coeff
    (Finsupp.equivFunOnFinite.symm (⇑lam + staircase δ))) h
  simpa [mul_sum, alternant_staircase_mul_schur, MvPolynomial.coeff_sum,
    coeff_alternant (strictAnti_add_staircase _) (strictAnti_add_staircase lam), hl] using e

end LR

/-- PAPER. Fact 20.8 (Multiplicities): the dimension of the space of equivariant maps `V_ν ⊗ V_ν' → V_λ` is the number
of `ν`-dominant tableaux of shape `ν'` and weight `λ - ν`. -/
theorem finrank_pairHom (ν ν' lam : Shape δ) :
    Module.finrank ℚ (PairHom ν ν' lam) = #{P : Tab ν' | Word.Dominant ν P ∧ ⇑ν + P.wt = lam} := by
  classical
  obtain ⟨s₀, hwt, hbot⟩ := exists_finset_homTo_eq_bot (pairRep ν ν') (VV ν ν' ℚ)
  let s := insert lam s₀
  have hs (μ : Shape δ) (h : ∃ p, (pairRep ν ν').wt p = μ) : μ ∈ s := mem_insert_of_mem (hwt μ h)
  have characters := LR.character_eq_sum invariant_VV s fun μ hμ => hbot μ fun h => hμ (mem_insert_of_mem h)
  rw [VV, LR.character_tensorSpan invariant_VW invariant_VW, LR.character_V, LR.character_V,
    LR.schur_mul_schur_eq,
    ← sum_fiberwise_of_maps_to (g := fun P : Tab ν' => ν.addVec P.wt) (t := s) fun P hP => hs _ ⟨(top ν, P), by
      rw [Shape.coe_addVec (mem_filter.1 hP).2.antitone_wt, ← wt_top ν]; rfl⟩] at characters
  refine Nat.cast_injective (R := ℚ) (linearIndependent_iff'ₛ.1 LR.linearIndependent_schur s _
    (fun μ => #{P : Tab ν' | Word.Dominant ν P ∧ ⇑ν + P.wt = μ})
    (characters.symm.trans (sum_congr rfl fun μ _ => ?_)) lam (mem_insert_self ..))
  rw [sum_congr rfl fun P hP => by rw [(mem_filter.1 hP).2], sum_const, filter_filter, Nat.cast_smul_eq_nsmul]
  congr 2
  exact filter_congr fun P _ => and_congr_right fun h => by rw [← Shape.coe_addVec h.antitone_wt, DFunLike.coe_fn_eq]

/-! ## Pieri's formula (after Fact 20.8): (Multiplicities) for one column -/

namespace LR

/-- An identification of bases identifies the equivariant maps to `V_λ`. -/
private theorem finrank_homTo_reindex {e : ι ≃ κ} (h : ρ.Reindex ρ' e) (hX : projOf X = (projOf Y).submatrix e e)
    (lam : Shape δ) : Module.finrank ℚ (HomTo ρ X lam) = Module.finrank ℚ (HomTo ρ' Y lam) := by
  rw [← (reindexLinearEquiv ℚ ℚ (Equiv.refl (Tab lam)) e.symm).finrank_map_eq]
  refine congrArg (fun W : Submodule ℚ _ => Module.finrank ℚ W) (le_antisymm (fun A hA => ?_) ?_)
  · exact ⟨_, Hom.submatrix hA h.symm (.refl _) (by simp [hX]) rfl, by simp⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact Hom.submatrix hA h (.refl _) hX rfl

/-- A tableau with at most one column is `ν`-dominant if and only if `ν + σ(P)` is a shape. -/
theorem dominant_iff_of_le_one (hl : l ≤ 1) {ν : Shape δ} {P : Word δ c} :
    P.Dominant ν ↔ Antitone (⇑ν + P.wt) := by
  refine ⟨(·.antitone_wt), fun h => ⟨fun i j hij => by omega, fun i _ => ?_⟩⟩
  rcases i.eq_zero_or_pos with rfl | hi
  · simpa using ν.antitone
  · rwa [P.pwt_of_le (hl.trans hi)]

/-- `∧^k = 𝒯_(ω_k)`. -/
private theorem exists_reindex_ω {k : ℕ} (hk : k ≤ δ) :
    ∃ e : IndexSubset δ k ≃ Tab (Shape.ω δ k), (colRep δ k).Reindex (tabRep (Shape.ω δ k)) e := by
  refine ⟨_, (reindex_uniqueEquiv (d := fun _ : Fin 1 => k)).symm.trans
    ((Shape.ω δ k).matching (fun _ : Fin 1 => k) fun g hg => ?_).reindex⟩
  rcases k.eq_zero_or_pos with rfl | h0
  · simp [hg.symm]
  · rw [Shape.mult_ω h0 hk]
    split_ifs with h <;> simp [h, Ne.symm]

end LR

/-- (Multiplicities) for one column, `ν' = ω_c`. -/
private theorem finrank_homTo_VCol (μ μ' : Shape δ) (c : ℕ) :
    Module.finrank ℚ (HomTo (colPairRep μ c) (VCol μ c ℚ) μ') =
      if ∃ S : IndexSubset δ c, ⇑μ' = ⇑μ + indicatorVector S.1 then 1 else 0 := by
  rcases le_or_gt c δ with hc | hc
  · obtain ⟨e, he⟩ := LR.exists_reindex_ω hc
    have hw (S : IndexSubset δ c) : Word.wt (e S) = indicatorVector S.1 := he.wt S
    rw [LR.finrank_homTo_reindex (Y := VV μ (Shape.ω δ c) ℚ) ((Rep.Reindex.refl _).kron he) (by
      rw [projOf_VCol, projOf_VV, pr.eq_1 (Shape.ω δ c), V_ω, projOf_top]
      ext p q
      simp [one_apply]), finrank_pairHom]
    split_ifs with h
    · obtain ⟨S, h⟩ := h
      refine card_eq_one.2 ⟨e S, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _,
        (LR.dominant_iff_of_le_one (Shape.cols_ω_le c)).2 ?_, ?_⟩, fun P hP => ?_⟩⟩
      · rw [hw, ← h]
        exact μ'.antitone
      · rw [hw, h]
      · obtain ⟨T, rfl⟩ := e.surjective P
        exact congrArg e (Subtype.ext (eps_injective (add_left_cancel
          ((hw T ▸ (mem_filter.1 hP).2.2).trans h))))
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun P _ hP => h ?_)
      obtain ⟨T, rfl⟩ := e.surjective P
      exact ⟨T, hw T ▸ hP.2.symm⟩
  · have : IsEmpty (IndexSubset δ c) := ⟨fun S => S.le.not_gt hc⟩
    rw [ite_eq_right fun ⟨S, _⟩ => this.elim S]
    exact Module.finrank_zero_of_subsingleton

/-- The maps to the `V_(μ + ε_S)` give an isomorphism. -/
private theorem exists_pieri_iso (μ : Shape δ) (k : ℕ) :
    ∃ W : ∀ S : {S : IndexSubset δ k // Antitone (⇑μ + indicatorVector S.1)},
      Matrix (Tab ⟨_, S.2⟩) (Tab μ × IndexSubset δ k) ℚ, (∀ S, W S ∈ HomTo (colPairRep μ k) (VCol μ k ℚ) ⟨_, S.2⟩) ∧
        ∀ y : ∀ S, Tab ⟨_, S.2⟩ → ℚ, (∀ S, y S ∈ V _ ℚ) → ∃! x, x ∈ VCol μ k ℚ ∧ ∀ S, W S *ᵥ x = y S := by
  have h1 (S : {S : IndexSubset δ k // Antitone (⇑μ + indicatorVector S.1)}) :
      Module.finrank ℚ (HomTo (colPairRep μ k) (VCol μ k ℚ) ⟨_, S.2⟩) = 1 :=
    (finrank_homTo_VCol ..).trans (ite_eq_left ⟨S.1, rfl⟩)
  choose W hW0 hW1 using fun S => finrank_eq_one_iff'.1 (h1 S)
  have h0 (S) : homInner (W S).1 (W S).1 ≠ 0 :=
    (HomTo.homInner_self_pos (W S).2 fun e => hW0 S (Subtype.ext e)).ne'
  refine ⟨fun S => W S, fun S => (W S).2, fun y hy => existsUnique_of_exists_of_unique
    ⟨∑ S, (homInner (W S).1 (W S).1)⁻¹ • (W S).1ᵀ *ᵥ y S, sum_mem fun S _ =>
      Submodule.smul_mem _ _ (projOf_mul_eq_iff.1 (Hom.transpose (W S).2).2.2 _), fun T => ?_⟩
    fun x x' hx hx' => sub_eq_zero.1 ?_⟩
  · rw [mulVec_sum, Fintype.sum_eq_single T fun S hS => by
      rw [mulVec_smul, mulVec_mulVec, HomTo.mul_transpose_of_ne (W T).2 (W S).2 fun e => hS (Subtype.ext (Subtype.ext
        (eps_injective (add_left_cancel (congrArg DFunLike.coe e))))), zero_mulVec, smul_zero],
      mulVec_smul, mulVec_mulVec, HomTo.mul_transpose (W T).2 (W T).2, smul_mulVec, inv_smul_smul₀ (h0 T)]
    exact projOf_mulVec (hy T)
  · refine eq_zero_of_forall_hom invariant_VCol (fun S => (W S).2.1) (fun lam A hA z hz => ?_) (sub_mem hx.1 hx'.1)
      fun S => by rw [mulVec_sub, hx.2, hx'.2, sub_self]
    by_cases h : ∃ S : IndexSubset δ k, ⇑lam = ⇑μ + indicatorVector S.1
    · obtain ⟨S, h⟩ := h
      have hS : Antitone (⇑μ + indicatorVector S.1) := by rw [← h]; exact lam.antitone
      obtain rfl : lam = ⟨_, hS⟩ := DFunLike.coe_injective h
      obtain ⟨c, hc⟩ := hW1 ⟨S, hS⟩ ⟨A, hA⟩
      rw [← show c • (W ⟨S, hS⟩).1 = A from congrArg Subtype.val hc, smul_mulVec, hz, smul_zero]
    · rw [(Submodule.eq_bot_iff _).1 (Submodule.finrank_eq_zero.1
        ((finrank_homTo_VCol μ lam k).trans (ite_eq_right h))) A hA, zero_mulVec]

/-- PAPER. After Fact 20.8, Pieri's formula: `V_μ ⊗ ∧^c` is isomorphic to the direct sum of the `V_(μ + ε_S)`, each with
multiplicity one, for the sets `S` of `c` elements such that `μ + ε_S` is a shape. -/
theorem pieri_formula (μ : Shape δ) (c : ℕ) :
    (∃ W : ∀ S : {S : IndexSubset δ c // Antitone (⇑μ + indicatorVector S.1)},
      Matrix (Tab ⟨_, S.2⟩) (Tab μ × IndexSubset δ c) ℚ, (∀ S, W S ∈ HomTo (colPairRep μ c) (VCol μ c ℚ) ⟨_, S.2⟩) ∧
        ∀ y : ∀ S, Tab ⟨_, S.2⟩ → ℚ, (∀ S, y S ∈ V _ ℚ) → ∃! x, x ∈ VCol μ c ℚ ∧ ∀ S, W S *ᵥ x = y S) ∧
    ∀ μ', Module.finrank ℚ (HomTo (colPairRep μ c) (VCol μ c ℚ) μ') =
      if ∃ S : IndexSubset δ c, ⇑μ' = ⇑μ + indicatorVector S.1 then 1 else 0 :=
  ⟨exists_pieri_iso μ c, fun μ' => finrank_homTo_VCol μ μ' c⟩

end Characters

/-! ## The number `κ(μ, S)` (proof of Lemma 20.12 (b), before Step 1)

As printed, the proof works over `ℝ`. -/

namespace Pieri

open Matrix

open scoped Kronecker

variable {δ c : ℕ} {μ μ' : Shape δ} {S : IndexSubset δ c}

/-- `pr_μ` over `ℝ`. -/
noncomputable abbrev prR (μ : Shape δ) : Matrix (Tab μ) (Tab μ) ℝ := (pr μ).map Rat.cast

theorem prR_transpose : (prR μ)ᵀ = prR μ := by rw [← transpose_map, pr_transpose]

theorem prR_mulVec_hw : prR μ *ᵥ hw μ ℝ = hw μ ℝ := mem_V_iff.1 hw_mem_V

theorem extQ_VCol : extQ ℝ (VCol μ c ℚ) = VCol μ c ℝ := by
  rw [VCol, extQ_tensorSpan, extQ_VW, extQ_top, VCol]

theorem mem_VCol_iff {w : Tab μ × IndexSubset δ c → ℝ} : w ∈ VCol μ c ℝ ↔ (prR μ ⊗ₖ 1) *ᵥ w = w := by
  rw [← extQ_VCol, mem_extQ_iff, projOf_VCol]
  congr! 2
  ext p q
  simp [one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

/-- An isometric equivariant map `Φ : V_μ' → V_μ ⊗ ∧^c`, extended by zero on the orthogonal complement of `V_μ'`. -/
structure IsIso (μ μ' : Shape δ) (c : ℕ) (Φ : Matrix (Tab μ × IndexSubset δ c) (Tab μ') ℝ) : Prop where
  equivariant : IsEquivariant (tabRep μ') (colPairRep μ c) Φ
  mul_prR : Φ * prR μ' = Φ
  mem : ∀ y, Φ *ᵥ y ∈ VCol μ c ℝ
  isometric : Φᵀ * Φ = prR μ'

/-- Proof of 20.12 (b): by Pieri's formula there is an isometric equivariant map `Φ`, and every equivariant map from
`V_μ ⊗ ∧^c` to `V_μ'` is a multiple of `Φ*`. -/
theorem exists_isIso (h : ⇑μ' = ⇑μ + indicatorVector S.1) : ∃ Φ, IsIso μ μ' c Φ ∧
    ∀ A ∈ HomTo (colPairRep μ c) (VCol μ c ℚ) μ', ∃ x : ℝ, A.map Rat.cast = x • Φᵀ := by
  obtain ⟨⟨B, hB⟩, h0, H⟩ := finrank_eq_one_iff'.1 (((pieri_formula μ c).2 μ').trans (ite_eq_left ⟨S, h⟩))
  have hs : (0 : ℝ) < homInner B B := Rat.cast_pos.2 (HomTo.homInner_self_pos hB fun e => h0 (Subtype.ext e))
  have hs' := Real.sqrt_pos.2 hs
  refine ⟨(√(homInner B B))⁻¹ • Bᵀ.map Rat.cast, ⟨hB.1.transpose.map_ratCast.smul _, ?_, fun y => ?_, ?_⟩,
    fun A hA => ?_⟩
  · rw [Matrix.smul_mul, prR, ← Rat.coe_castHom, ← Matrix.map_mul, pr, (Hom.transpose hB).2.1]
  · rw [smul_mulVec, ← extQ_VCol]
    exact Submodule.smul_mem _ _ (Hom.mulVec_mem (Hom.transpose hB) y)
  · rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← transpose_map, transpose_transpose, ← Rat.coe_castHom,
      ← Matrix.map_mul, Rat.coe_castHom, HomTo.mul_transpose hB hB, smul_smul, ← mul_inv, Real.mul_self_sqrt hs.le]
    ext
    simp [hs.ne']
  · obtain ⟨q, e⟩ := H ⟨A, hA⟩
    refine ⟨q * √(homInner B B), ?_⟩
    rw [← show q • B = A from congrArg Subtype.val e]
    ext
    simp [mul_assoc, hs'.ne']

variable (h : ⇑μ' = ⇑μ + indicatorVector S.1)

/-- Proof of 20.12 (b): the map `Φ`. -/
@[expose] noncomputable def iso : Matrix (Tab μ × IndexSubset δ c) (Tab μ') ℝ := (exists_isIso h).choose

theorem isIso_iso : IsIso μ μ' c (iso h) := (exists_isIso h).choose_spec.1

/-- Proof of 20.12 (b): `ŵ = Φ(𝗉_μ')`. -/
@[expose] noncomputable def hat : Tab μ × IndexSubset δ c → ℝ := iso h *ᵥ hw μ' ℝ

/-- Proof of 20.12 (b): `κ(μ, S) = ⟨𝗉_μ ⊗ e_S, ŵ⟩²`. -/
@[expose] noncomputable def kappa : ℝ := (tensorOfTwo (hw μ ℝ) (Pi.single S 1) ⬝ᵥ hat h) ^ 2

theorem tensorOfTwo_hw_dotProduct (w : Tab μ × IndexSubset δ c → ℝ) :
    tensorOfTwo (hw μ ℝ) (Pi.single S 1) ⬝ᵥ w = w (top μ, S) := by
  rw [hw, tensorOfTwo_single, single_one_dotProduct]

theorem hat_dotProduct_hat : hat h ⬝ᵥ hat h = 1 := by
  rw [hat, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, (isIso_iso h).isometric, prR_mulVec_hw]
  simp [hw]

/-- Proof of 20.12 (b): `ŵ` is a highest weight vector of norm one and weight `μ'` of `V_μ ⊗ ∧^c`. -/
theorem hat_spec : hat h ∈ VCol μ c ℝ ∧ (colPairRep μ c).IsHighest μ' (hat h) ∧ hat h ⬝ᵥ hat h = 1 :=
  ⟨(isIso_iso h).mem _, (isIso_iso h).equivariant.isHighest isHighest_hw fun e => by
    simpa [show hat h = 0 from e] using hat_dotProduct_hat h, hat_dotProduct_hat h⟩

/-- Proof of 20.12 (b): by multiplicity one, the highest weight vectors of weight `μ'` are multiples of `ŵ`. -/
theorem exists_eq_smul_hat {w : Tab μ × IndexSubset δ c → ℝ} (hm : w ∈ VCol μ c ℝ)
    (hw : (colPairRep μ c).IsHighest μ' w) :
    ∃ r : ℝ, r • hat h = w := by
  let row : Matrix (Tab μ') (Tab μ × IndexSubset δ c) ℚ →ₗ[ℚ] Tab μ × IndexSubset δ c → ℚ := LinearMap.proj (top μ')
  refine Submodule.mem_span_singleton.1 (extQ_le_iff (X := (HomTo (colPairRep μ c) (VCol μ c ℚ) μ').map row).2 ?_
    (mem_extQ_iff_dual.2 fun φ => ?_))
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨x, e⟩ := (exists_isIso h).choose_spec.2 A hA
    exact Submodule.mem_span_singleton.2 ⟨x, by
      rw [hat, QL.hw, mulVec_single_one]
      exact (congrFun e (top μ')).symm⟩
  by_cases h0 : φ ∘ w = 0
  · exact h0 ▸ zero_mem _
  exact (hw.comp_dual φ h0).exists_hom invariant_VCol (mem_extQ_iff_dual.1 (extQ_VCol.ge hm) φ)

/-- Proof of 20.12 (b): up to sign, `ŵ` is the only highest weight vector of norm one and weight `μ'`. -/
theorem eq_hat_or {w : Tab μ × IndexSubset δ c → ℝ} (hm : w ∈ VCol μ c ℝ) (hw : (colPairRep μ c).IsHighest μ' w)
    (h1 : w ⬝ᵥ w = 1) : w = hat h ∨ w = -hat h := by
  obtain ⟨r, rfl⟩ := exists_eq_smul_hat h hm hw
  rw [smul_dotProduct, dotProduct_smul, hat_dotProduct_hat, smul_smul, smul_eq_mul, mul_one] at h1
  exact (mul_self_eq_one_iff.1 h1).imp (fun e => by simp [e]) fun e => by simp [e]

/-- The number `κ(μ, S)` read from a highest weight vector of norm one. -/
theorem kappa_eq {w : Tab μ × IndexSubset δ c → ℝ} (hm : w ∈ VCol μ c ℝ) (hw : (colPairRep μ c).IsHighest μ' w)
    (h1 : w ⬝ᵥ w = 1) : kappa h = (tensorOfTwo (QL.hw μ ℝ) (Pi.single S 1) ⬝ᵥ w) ^ 2 := by
  obtain rfl | rfl := eq_hat_or h hm hw h1
  · rfl
  · rw [dotProduct_neg, neg_sq, kappa]

/-- The number `κ(μ, S)` read from a highest weight vector of any norm. -/
theorem kappa_mul {w : Tab μ × IndexSubset δ c → ℝ} (hm : w ∈ VCol μ c ℝ) (hw : (colPairRep μ c).IsHighest μ' w) :
    kappa h * w ⬝ᵥ w = (tensorOfTwo (QL.hw μ ℝ) (Pi.single S 1) ⬝ᵥ w) ^ 2 := by
  obtain ⟨r, rfl⟩ := exists_eq_smul_hat h hm hw
  simp only [smul_dotProduct, dotProduct_smul, hat_dotProduct_hat, smul_eq_mul, kappa]
  ring

/-- Proof of 20.12 (b): `W_(μ,S) = x Φ*`, `1 = x ⟨𝗉_μ ⊗ e_S, ŵ⟩` and `W_(μ,S) W_(μ,S)* = x²`. -/
theorem exists_pieriW_eq : ∃ x : ℝ, (pieriW μ μ' S).map Rat.cast = x • (iso h)ᵀ ∧
    1 = x * tensorOfTwo (hw μ ℝ) (Pi.single S 1) ⬝ᵥ hat h ∧
    (pieriW μ μ' S).map (Rat.cast : ℚ → ℝ) * ((pieriW μ μ' S).map Rat.cast)ᵀ = x ^ 2 • prR μ' := by
  obtain ⟨x, e⟩ := (exists_isIso h).choose_spec.2 _ (pieriW_mem h)
  refine ⟨x, e, ?_, ?_⟩
  · have := congrFun₂ e (top μ') (top μ, S)
    rw [map_apply, pieriW_top h, ite_eq_left rfl, Rat.cast_one] at this
    rwa [tensorOfTwo_hw_dotProduct, hat, hw, mulVec_single_one]
  · rw [e, transpose_smul, transpose_transpose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq,
      ← (isIso_iso h).isometric, iso]

/-- Proof of 20.12 (b): the assertion is that `κ(μ, S) = 1 / Π_S(μ)`. -/
theorem pieriW_mul_transpose_of_kappa (hκ : kappa h = 1 / μ.pieriNorm S.1) :
    pieriW μ μ' S * (pieriW μ μ' S)ᵀ = μ.pieriNorm S.1 • pr μ' := by
  obtain ⟨x, -, h₁, h₂⟩ := exists_pieriW_eq h
  have e : x ^ 2 = μ.pieriNorm S.1 := by
    rw [eq_inv_of_mul_eq_one_left (a := x ^ 2) (b := kappa h) (by rw [kappa, ← mul_pow, ← h₁, one_pow]), hκ, one_div,
      inv_inv]
  rw [← transpose_map, ← Rat.coe_castHom, ← Matrix.map_mul, e] at h₂
  ext A B
  exact Rat.cast_injective (α := ℝ) ((congrFun₂ h₂ A B).trans (Rat.cast_mul ..).symm)

end Pieri

end QL
