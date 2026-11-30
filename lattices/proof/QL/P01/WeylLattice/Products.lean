/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.WeylLattice.Basic
public import QL.Lattice.Hermitian.Degree.Extend
import QL.LinAlg.Tensor.Exterior
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Word
import QL.P01.Weyl.Tab
import QL.Lattice.Hermitian.Module.Adapted
import QL.Lattice.Hermitian.Degree.Product
import QL.LinAlg.Tensor.Family
public import QL.Lattice.Hermitian.Degree.Complexify

/-! # Weyl modules (Definition 15.10, Lemma 15.11) -/

public section

namespace QL

open Matrix NumberField Module

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {δ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {ν ν' : Shape δ}

theorem Metric.reindex_word_add (h : Metric E (Fin δ) 𝕜) (ν ν' : Shape δ) :
    (h.word (ν + ν').len).reindex (Tab.addEquiv ν ν') = (h.word ν.len).kron (h.word ν'.len) := by
  rw [← rep_wordRep, h.reindex_rep (reindex_addEquiv ν ν'), rep_kron, rep_wordRep, rep_wordRep]

theorem wordVal_ne_zero {x : Matrix (Fin δ) (Fin δ) E} (hx : IsUnit x) : wordVal ν.len x ≠ 0 :=
  (wordVal_eq_mulVec_hw x).trans_ne <| (mulVec_single_one _ _).trans_ne
    ((linearIndependent_cols_iff_isUnit.2 (isUnit_wordMat hx)).ne_zero _)

variable [NumberField E] {U : HermitianLattice E (Fin δ) 𝕜}

/-! ### Products and chains -/

/-- The lattice `B = 𝒯(U) ∩ X(E)` of (20.3), for `X = V_ν ⊗ V_ν'`, is `L_ν ⊗ L_ν'`. -/
theorem tensor_weylLattice [U.Full] : ((weylLattice ν U).tensor (weylLattice ν' U)).carrierModule =
    ((U.word ν.len).tensor (U.word ν'.len)).intersection (VV ν ν' E) := by
  rw [VV, ← span_weylLattice (U := U), ← span_weylLattice (U := U), HermitianLattice.span, HermitianLattice.span,
    ← span_tensorSpan]
  exact congrArg Subtype.val (Sat.satOf_coe
    ⟨_, HermitianLattice.isSat_tensor ⟨_, isSat_weylLattice (ν := ν)⟩ ⟨_, isSat_weylLattice (ν := ν')⟩⟩).symm

theorem reindex_word_add [U.Full] (ν ν' : Shape δ) :
    (U.word (ν + ν').len).reindex (Tab.addEquiv ν ν') = (U.word ν.len).tensor (U.word ν'.len) :=
  HermitianLattice.ext
    (((carries_word _).reindex (reindex_addEquiv ν ν') fun _ => HermitianLattice.mem_reindex _).unique
    ((carries_word _).kron (carries_word _))) (U.metric.reindex_word_add ν ν')

/-- Lemma 15.11 (a): `L_(ν+ν')` is a saturated submodule of `L_ν ⊗ L_ν'`. -/
theorem isSat_weylLattice_add [U.Full] (ν ν' : Shape δ) : ((weylLattice ν U).tensor (weylLattice ν' U)).IsSaturated
    ((weylLattice (ν + ν') U).reindex (Tab.addEquiv ν ν')).carrierModule := by
  refine (HermitianLattice.isSat_iff _).2 ⟨(V (ν + ν') E).comap (LinearMap.funLeft E E (Tab.addEquiv ν ν')),
    Submodule.ext fun y => ?_⟩
  rw [HermitianLattice.mem_reindex, mem_weylLattice, ← HermitianLattice.mem_reindex, reindex_word_add,
    HermitianLattice.mem_intersection, tensor_weylLattice, HermitianLattice.mem_intersection]
  refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  simpa only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using comp_addEquiv_symm_mem_VV h.2

/-- Lemma 15.11 (a): `L_(ν+ν')` is a saturated submodule of `L_ν ⊗ L_ν'` with the induced metric. -/
theorem exists_sat_weylLattice_add [U.Full] (ν ν' : Shape δ) : let T := (weylLattice ν U).tensor (weylLattice ν' U)
    (∃ W : T.Saturated, ∀ y, y ∈ W.1 ↔ y ∘ Tab.addEquiv ν ν' ∈ (weylLattice (ν + ν') U).carrierModule) ∧ ∀ v,
      (weylLattice (ν + ν') U).metric.gram v = (T.metric.gram v).submatrix (Tab.addEquiv ν ν') (Tab.addEquiv ν ν') := by
  refine ⟨⟨⟨_, isSat_weylLattice_add ν ν'⟩, fun _ => HermitianLattice.mem_reindex _⟩, fun v => ?_⟩
  rw [show ((weylLattice ν U).tensor (weylLattice ν' U)).metric = _ from (U.metric.reindex_word_add ν ν').symm]
  simp [Metric.reindex, weylLattice_h]

/-- The top exterior power of a module with a pseudo-basis. -/
theorem IsPseudoBasis.wedgeMod_top {c : ℕ} {X : Submodule (𝓞 E) (Fin δ → E)} {𝔟 : Fin c → FractionalIdealOf E}
    {e : Fin c → Fin δ → E} (b : IsPseudoBasis X 𝔟 e) :
    exteriorPowerModule c X = idealLine (∏ r, 𝔟 r) (QL.wedge e) := by
  refine (b.wedge c).eq.trans ((iSup_congr fun S => ?_).trans iSup_const)
  rw [Subsingleton.elim S (head le_rfl), IndexSubset.prod_eq_prod_increasingList, increasingList_head]
  rfl

/-- The degree of `⨂_i ∧^(d i) X_i` for modules `X_i` of rank `d i`, by (Tensor products), as `deg ∧^g W_g = deg
W_g`. -/
theorem Metric.deg_wordMod [AllPlaces E 𝕜] (h : Metric E (Fin δ) 𝕜) {X : ι → Submodule (𝓞 E) (Fin δ → E)}
    (hX : ∀ i, (X i).FG) (hr : ∀ i, moduleRank (X i) = d i) :
    (h.word d).degree (wordMod d X) = ∑ i, h.degree (X i) := by
  simp only [← fun i => h.deg_exteriorPowerModule_top (hX i) (hr i)]
  refine HermitianLattice.deg_pi_of_rk_one (M := fun i => HermitianLattice.wedge ⟨X i, hX i, h⟩ (d i)) fun i => ?_
  exact (rk_wedgeMod (hX i)).trans (by rw [hr, Nat.choose_self])

theorem Shape.mult_len_ne_zero (ν : Shape δ) (i : Fin ν.cols) : ν.mult (ν.len i) ≠ 0 :=
  ν.card_len_eq (ν.len_pos i).ne' ▸ Finset.card_ne_zero.2 ⟨i, by simp⟩

theorem Shape.sum_len (ν : Shape δ) (u : ℕ → ℝ) : ∑ i, u (ν.len i) = ν.eval u := by
  rw [ν.eval_eq, ← Finset.sum_fiberwise_of_maps_to (g := ν.len) (t := Finset.Icc 1 δ)
    fun i _ => Finset.mem_Icc.2 ⟨ν.len_pos i, ν.len_le i⟩]
  refine Finset.sum_congr rfl fun g hg => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    ν.card_len_eq (Nat.ne_of_gt (Finset.mem_Icc.1 hg).1), nsmul_eq_mul]

variable {W : ℕ → U.Saturated}

/-- In a pseudo-basis `(𝔞, γ)` adapted to the chain, `flagLine` is `𝔞^ν γ 𝗉_ν`. -/
theorem IsFlagFor.exists_eq_idealLine [U.Full] (hW : IsFlagFor ν W) :
    ∃ (𝔞 : Fin δ → FractionalIdealOf E) (γ : Matrix (Fin δ) (Fin δ) E), IsPseudoBasis U.carrierModule 𝔞 γ.col ∧
      flagLine ν W = idealLine (idealPow 𝔞 (top ν).wt) (wordVal ν.len γ) := by
  have h := U.exists_isPseudoBasis_chain (C := Set.range fun i => W (ν.len i)) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hW.total _ _ (ν.mult_len_ne_zero i) (ν.mult_len_ne_zero j))
  rw [U.rk_eq_card, Fintype.card_fin] at h
  obtain ⟨𝔞, e, b, h⟩ := h
  refine ⟨𝔞, (of e)ᵀ, b,
    (congrArg tensorSpanOfFamily (funext fun i => IsPseudoBasis.wedgeMod_top (𝔟 := 𝔞 ∘ Fin.castLE (ν.len_le i))
    ⟨fun _ => b.ne _, b.indep.comp _ (Fin.castLE_injective (ν.len_le i)), ?_⟩)).trans
      ((tensorSpanOfFamily_idealLine ..).trans ?_)⟩
  · rw [h _ ⟨i, rfl⟩, hW.rk_eq _ (ν.mult_len_ne_zero i)]
    exact le_antisymm (iSup₂_le fun a ha => le_iSup_of_le ⟨a, ha⟩ le_rfl)
      (iSup_le fun r => le_iSup₂_of_le (r.castLE (ν.len_le i)) r.2 le_rfl)
  · simp only [idealPow, prod_pow_wt, IndexSubset.prod_eq_prod_increasingList, top, headWord, increasingList_head]
    rfl

theorem IsFlagFor.isSat_word [U.Full] (hW : IsFlagFor ν W) : (U.word ν.len).IsSaturated (flagLine ν W) := by
  obtain ⟨𝔞, γ, b, e⟩ := hW.exists_eq_idealLine
  have := IsPseudoBasis.isSat_iSup (M := U.word ν.len) (b.word ν.len) {top ν}
  rwa [iSup_singleton, ← mulVec_single_one, ← hw, ← wordVal_eq_mulVec_hw, ← e] at this

private theorem eq_line {X : Submodule (𝓞 E) (Tab ν → E)} (hX : (U.word ν.len).IsSaturated X) {𝔟 : FractionalIdealOf E}
    (h𝔟 : 𝔟 ≠ 0) {p : Tab ν → E} (hp : p ∈ V ν E) (h0 : p ≠ 0) (e : X = idealLine 𝔟 p) :
    X = ((weylLattice ν U).line p).1 := by
  have s : Submodule.span E (X : Set (Tab ν → E)) = Submodule.span E {p} := by
    rw [e, (isPseudoBasis_idealLine h𝔟 h0).span_eq, Set.range_const]
  refine le_antisymm (fun x hx => ?_) fun x hx => hX.mem x hx.1.1 (s.ge hx.2)
  have := s.le (Submodule.subset_span hx)
  exact ⟨⟨hX.le hx, (Submodule.span_singleton_le_iff_mem _ _).2 hp this⟩, this⟩

/-- Lemma 15.11 (b): it is the line of `L_ν` that a flag vector over `E` spans. -/
theorem IsFlagFor.exists_line [U.Full] (hW : IsFlagFor ν W) :
    ∃ p, IsFlagTensor ν.len p ∧ p ≠ 0 ∧ flagLine ν W = (weylLattice ν U).intersection (.span E {p}) := by
  obtain ⟨𝔞, γ, b, e⟩ := hW.exists_eq_idealLine
  have hγ := linearIndependent_cols_iff_isUnit.1 b.indep
  exact ⟨_, ⟨1, γ, hγ, (one_smul _ _).symm⟩, wordVal_ne_zero hγ,
    eq_line hW.isSat_word (idealPow_ne_zero b.ne _) (wordVal_mem_VW γ) (wordVal_ne_zero hγ) e⟩

/-- Lemma 15.11 (b): it is saturated in `L_ν` … -/
theorem IsFlagFor.isSat [U.Full] (hW : IsFlagFor ν W) : (weylLattice ν U).IsSaturated (flagLine ν W) :=
  let ⟨p, _, _, e⟩ := hW.exists_line
  e ▸ ((weylLattice ν U).line p).2

/-- Lemma 15.11 (b): … and has rank one. -/
theorem IsFlagFor.rk_flagLine [U.Full] (hW : IsFlagFor ν W) : moduleRank (flagLine ν W) = 1 := by
  obtain ⟨p, hp, h0, e⟩ := hW.exists_line
  exact e ▸ HermitianLattice.rk_line _ (span_weylLattice.ge (Submodule.subset_span hp)) h0

/-- Lemma 15.11 (b): its degree is `∑_g a_g deg W_g`. -/
theorem IsFlagFor.deg_flagLine [AllPlaces E 𝕜] (hW : IsFlagFor ν W) :
    (weylLattice ν U).metric.degree (flagLine ν W) = ν.eval fun g => U.metric.degree (W g).1 :=
  (U.metric.deg_wordMod (fun _ => U.fg_of_le (W _).2.le) fun i => hW.rk_eq _ (ν.mult_len_ne_zero i)).trans
    (ν.sum_len fun g => U.metric.degree (W g).1)

omit [NumberField E] in
/-- Lemma 15.11 (b), the case of `L_(m,g)`: `flagLine (m • ω g) fun _ => W` is `(∧^g W)^(⊗ m)`. -/
theorem isFlagFor_const {g : ℕ} (m : ℕ) {W : U.Saturated} (hW : moduleRank W.1 = g) :
    IsFlagFor (m • Shape.ω δ g) fun _ => W := by
  refine ⟨fun g' h => hW.trans ?_, fun _ _ _ _ => .inl le_rfl⟩
  have hg : g ≤ δ := hW ▸ (moduleRank_le_card _).trans_eq (Fintype.card_fin δ)
  rcases g.eq_zero_or_pos with rfl | h0
  · simp at h
  · rw [Shape.mult_smul, Shape.mult_ω h0 hg] at h
    grind

/-- Lemma 15.11 (b), last assertion: `(∧^g W)^(⊗ m)` has degree `m deg W`. -/
theorem deg_flagLine_const [AllPlaces E 𝕜] {g : ℕ} (m : ℕ) {W : U.Saturated} (hW : moduleRank W.1 = g) :
    (weylLattice (m • Shape.ω δ g) U).metric.degree (flagLine (m • Shape.ω δ g) fun _ => W) =
      m * U.metric.degree W.1 := by
  rw [(isFlagFor_const m hW).deg_flagLine, Shape.eval_smul]
  rcases g.eq_zero_or_pos with rfl | h0
  · simp [moduleRank_eq_zero_iff.1 hW]
  · rw [Shape.eval_ω_of_pos h0 (hW ▸ (moduleRank_le_card _).trans_eq (Fintype.card_fin δ))]

/-- `flagLine` is spanned by the flag vector of any basis whose first `c` vectors span `W c` for the lengths `c` of the
columns. -/
theorem IsFlagFor.eq_line [U.Full] (hW : IsFlagFor ν W) {x : Matrix (Fin δ) (Fin δ) E} (hx : IsUnit x)
    (h : ∀ i (r : Fin (ν.len i)), x.col (r.castLE (ν.len_le i)) ∈ (W (ν.len i)).span) :
    flagLine ν W = ((weylLattice ν U).line (wordVal _ x)).1 := by
  obtain ⟨𝔟, h𝔟, e⟩ := QL.exists_eq_idealLine (fg_wordMod fun i => U.fg_of_le (W (ν.len i)).2.le) hW.rk_flagLine
    ((span_tensorSpanOfFamily E _).ge (mem_multiSpan fun i =>
      (span_exteriorPowerModule _).ge (Submodule.subset_span ⟨_, h i, rfl⟩)))
    (wordVal_ne_zero hx)
  exact QL.eq_line hW.isSat_word h𝔟 (wordVal_mem_VW x) (wordVal_ne_zero hx) e

/-- Lemma 15.11 (b), the case of `L_(m,g)`: the line `(∧^g W)^(⊗ m)` is spanned by `w^m`, where the first `g` columns of
`x` span `W_E`. -/
theorem flagLine_const_eq_line [U.Full] {g : ℕ} (hg : g ≤ δ) (m : ℕ) {W : U.Saturated} {x : Matrix (Fin δ) (Fin δ) E}
    (hx : IsUnit x) (hW : W.span = Submodule.span E (Set.range fun r : Fin g => x.col (r.castLE hg))) :
    (flagLine (m • Shape.ω δ g) fun _ => W) = ((weylLattice _ U).line (wordVal _ x)).1 := by
  refine (isFlagFor_const m ?_).eq_line hx fun i r => hW.ge (Submodule.subset_span
    ⟨r.cast (Shape.len_smul_ω hg i), rfl⟩)
  exact (congrArg (fun S : Submodule E (Fin δ → E) => finrank E S) hW).trans ((finrank_span_eq_card
    ((linearIndependent_cols_iff_isUnit.2 hx).comp _ (Fin.castLE_injective hg))).trans (Fintype.card_fin g))

/-! ### The shape `ω_1` -/

theorem tensorOfFamily_wedge_ω_one {R : Type*} [CommRing R] (hδ : 0 < δ)
    (x : ∀ i, Fin ((Shape.ω δ 1).len i) → Fin δ → R) :
    (tensorOfFamily fun i => wedge (x i)) = x ⟨0, (Shape.cols_ω one_pos hδ).ge⟩ ⟨0, Shape.len_pos _ _⟩ ∘
      Tab.oneEquiv hδ := by
  ext A
  have e (i) : Subsingleton (Fin ((Shape.ω δ 1).len i)) := Fin.subsingleton_iff_le_one.2 (Shape.len_ω_one hδ i).le
  rw [tensorOfFamily_apply, Fintype.prod_subsingleton _ ⟨0, (Shape.cols_ω one_pos hδ).ge⟩, wedge_apply,
    det_eq_elem_of_subsingleton _ ⟨0, Shape.len_pos _ _⟩]
  rfl

theorem wordMat_ω_one {R : Type*} [CommRing R] (hδ : 0 < δ) (γ : Matrix (Fin δ) (Fin δ) R) :
    wordMat (Shape.ω δ 1).len γ = γ.submatrix (Tab.oneEquiv hδ) (Tab.oneEquiv hδ) :=
  Matrix.ext fun A B => (Fintype.prod_congr _ _ fun i => (wedge_col γ (B i) (A i)).symm).trans
    (congrFun (tensorOfFamily_wedge_ω_one hδ fun i s => γ.col ((B i).increasingList s)) A)

/-- `L_(ω_1)(U) = U`. -/
theorem reindex_weylLattice_ω_one (hδ : 0 < δ) : (weylLattice (Shape.ω δ 1) U).reindex (Tab.oneEquiv hδ) = U := by
  refine HermitianLattice.ext (Submodule.ext fun y => ?_) (Metric.ext (funext fun v => ?_))
  · rw [HermitianLattice.mem_reindex, mem_weylLattice, V_ω, and_iff_left Submodule.mem_top]
    refine ⟨fun h => ?_, fun h => tensorOfFamily_wedge_ω_one hδ (fun _ _ => y) ▸
      mem_multiSpan fun _ => wedge_mem_exteriorPowerModule fun _ => h⟩
    have := (multiSpan_le (P := U.carrierModule.comap (LinearMap.funLeft (𝓞 E) E (Tab.oneEquiv hδ).symm))).2
      (fun _ => tensorOfFamily_mem_of_span fun z hz => ?_) h
    · simpa [LinearMap.funLeft, Function.comp_assoc] using this
    · choose x hx e using hz
      obtain rfl := funext e
      rw [tensorOfFamily_wedge_ω_one hδ]
      simpa [LinearMap.funLeft, Function.comp_assoc] using hx _ _
  · exact (congrArg (Matrix.reindex _ _) (wordMat_ω_one hδ _)).trans (by simp)

/-! ### Real and complex places -/

omit [NumberField E] in
theorem Metric.herm_word [IsTotallyReal E] (h : Metric E (Fin δ)) (d : ι → ℕ) :
    (h.word d).complexify = h.complexify.word d :=
  Metric.ext (funext fun _ => (wordMat_map Complex.ofRealHom _).symm)

theorem HermitianLattice.herm_weylLattice [IsTotallyReal E] (U : HermitianLattice E (Fin δ)) (ν : Shape δ) :
    (weylLattice ν U).complexify = weylLattice ν U.complexify :=
  HermitianLattice.ext rfl (U.metric.herm_word _)

end QL
