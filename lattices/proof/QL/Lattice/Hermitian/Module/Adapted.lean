/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Module.PseudoBasis

/-! # Existence of pseudo-bases, adapted to chains of saturated submodules; complements -/

public section

namespace QL

open NumberField Module Matrix

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ : Type} {X W : Submodule (𝓞 E) (ι → E)} {𝔞 : κ → FractionalIdealOf E}
  {e : κ → ι → E} [NumberField E] [Fintype ι]

/-- One step of a pseudo-basis: `M ∩ (S + E w) = (M ∩ S) ⊕ 𝔟 u`. -/
theorem HermitianLattice.exists_intersection_sup_eq (M : HermitianLattice E ι 𝕜) (S : Submodule E (ι → E)) {w : ι → E}
    (hw : w ∉ S) (hM : ∃ x ∈ M.span, x - w ∈ S) :
    ∃ (𝔟 : FractionalIdealOf E) (u : ι → E), 𝔟 ≠ 0 ∧ u - w ∈ S ∧
      M.intersection (S ⊔ Submodule.span E {w}) = M.intersection S ⊔ idealLine 𝔟 u := by
  obtain ⟨f₀, hf₀, hS₀⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
  let f : (ι → E) →ₗ[E] E := (f₀ w)⁻¹ • f₀
  have f_w : f w = 1 := by simp [f, hf₀]
  have f_zero (s : ι → E) (hs : s ∈ S) : f s = 0 := by
    have zero : f₀ s = 0 := (Submodule.eq_bot_iff _).1 hS₀ _ ⟨s, hs, rfl⟩
    simp [f, zero]
  set T := S ⊔ Submodule.span E {w}
  have hwT : w ∈ T := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have mem_S {x : ι → E} (hx : x ∈ T) (h0 : f x = 0) : x ∈ S := by
    obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [map_add, f_zero s hs, map_smul, f_w, zero_add, smul_eq_mul, mul_one] at h0
    rwa [h0, zero_smul, add_zero]
  let 𝔟 : FractionalIdealOf E := ⟨(M.intersection T).map (f.restrictScalars (𝓞 E)),
    FractionalIdeal.isFractional_of_fg ((M.fg_of_le (M.intersection_le T)).map _)⟩
  have mem_𝔟 {c : E} : c ∈ 𝔟 ↔ ∃ x ∈ M.intersection T, f x = c := Iff.rfl
  have h𝔟 : 𝔟 ≠ 0 := fun h => by
    obtain ⟨x, hx, hxw⟩ := hM
    obtain ⟨d, hd, hdx⟩ := exists_nsmul_mem hx
    have hfx : f x = 1 := by rw [← f_w, ← sub_eq_zero, ← map_sub, f_zero _ hxw]
    have d_mem : (d : E) ∈ 𝔟 := mem_𝔟.2 ⟨(d : E) • x, ⟨hdx, T.smul_mem _ (sub_add_cancel x w ▸
      T.add_mem (Submodule.mem_sup_left hxw) hwT)⟩, by rw [map_smul, hfx, smul_eq_mul, mul_one]⟩
    rw [h, FractionalIdeal.mem_zero_iff] at d_mem
    exact hd (Nat.cast_eq_zero.1 d_mem)
  have lifts : ∀ r ∈ 𝔟 * 𝔟⁻¹, ∃ y ∈ T, f y = r ∧ ∀ b ∈ 𝔟, b • y ∈ M.carrierModule := by
    refine fun r hr => FractionalIdeal.mul_induction_on hr (fun b₀ hb₀ c₀ hc₀ => ?_) ?_
    · obtain ⟨x₀, hx₀, rfl⟩ := mem_𝔟.1 hb₀
      refine ⟨c₀ • x₀, T.smul_mem c₀ hx₀.2, by rw [map_smul, smul_eq_mul, mul_comm], fun b hb => ?_⟩
      have integral : b * c₀ ∈ (1 : FractionalIdealOf E) := mul_inv_cancel₀ h𝔟 ▸ FractionalIdeal.mul_mem_mul hb hc₀
      obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).1 integral
      rw [smul_smul, ← hz]
      exact M.carrierModule.smul_mem z hx₀.1
    · rintro _ _ ⟨y, hy, rfl, mem⟩ ⟨y', hy', rfl, mem'⟩
      exact ⟨y + y', T.add_mem hy hy', map_add _ _ _, fun b hb =>
        smul_add b y y' ▸ M.carrierModule.add_mem (mem b hb) (mem' b hb)⟩
  obtain ⟨u, huT, f_u, hu⟩ := lifts 1 (by rw [mul_inv_cancel₀ h𝔟]; exact FractionalIdeal.one_mem_one _)
  refine ⟨𝔟, u, h𝔟, mem_S (T.sub_mem huT hwT) (by rw [map_sub, f_u, f_w, sub_self]), le_antisymm (fun x hx => ?_)
    (sup_le (fun x hx => ⟨hx.1, Submodule.mem_sup_left hx.2⟩) ?_)⟩
  · have hc : f x ∈ 𝔟 := mem_𝔟.2 ⟨x, hx, rfl⟩
    have rest_mem : x - f x • u ∈ M.intersection S := ⟨M.carrierModule.sub_mem hx.1 (hu _ hc),
      mem_S (T.sub_mem hx.2 (T.smul_mem _ huT)) (by rw [map_sub, map_smul, f_u, smul_eq_mul, mul_one, sub_self])⟩
    rw [← sub_add_cancel x (f x • u)]
    exact Submodule.add_mem_sup rest_mem (smul_mem_idealLine hc u)
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨hu b hb, T.smul_mem b huT⟩

/-- The first `n` steps of a pseudo-basis adapted to a chain that contains `⊤`. -/
private theorem HermitianLattice.exists_steps (M : HermitianLattice E ι 𝕜) {C : Set M.Saturated}
    (hC : IsChain (· ≤ ·) C) (hT : ⊤ ∈ C) :
    ∀ n ≤ M.rank, ∃ (V : M.Saturated) (𝔞 : Fin n → FractionalIdealOf E) (e : Fin n → ι → E), IsPseudoBasis V.1 𝔞 e ∧
      (∀ W ∈ C, n ≤ QL.moduleRank W.1 → V ≤ W) ∧
      ∀ W ∈ C, QL.moduleRank W.1 ≤ n → W.1 = ⨆ i ∈ {i : Fin n | i.1 < QL.moduleRank W.1}, idealLine (𝔞 i) (e i)
  | 0, _ => ⟨⊥, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, linearIndependent_empty_type, by simp⟩, fun _ _ _ => bot_le,
      fun W _ h => by simpa [moduleRank_eq_zero_iff] using h⟩
  | n + 1, hn => by
    obtain ⟨V, 𝔞, e, b, below, adapted⟩ := M.exists_steps hC hT n (by omega)
    have hV : QL.moduleRank V.1 = n := by simpa using b.rk_eq
    obtain ⟨W₀, ⟨hW₀, hn₀⟩, hmin⟩ :=
      exists_minimalFor_of_wellFoundedLT (fun W : M.Saturated => W ∈ C ∧ n + 1 ≤ QL.moduleRank W.1)
      (fun W => QL.moduleRank W.1) ⟨⊤, hT, hn⟩
    obtain ⟨w, hw, hwV⟩ := SetLike.not_le_iff_exists.1 fun h : W₀.1 ≤ V.1 => by have := moduleRank_mono h; omega
    have hwS : w ∉ V.span := fun h => hwV (V.2.mem w (W₀.2.le hw) h)
    obtain ⟨𝔟, u, h𝔟, hu, hcut⟩ := M.exists_intersection_sup_eq V.span hwS
      ⟨w, Submodule.subset_span (W₀.2.le hw), by simp⟩
    have b' := b.snoc h𝔟 (u := u) (b.span_eq ▸ fun h => hwS (by simpa using V.span.sub_mem h hu))
    rw [← congrArg Subtype.val V.saturatedCut_span, show (M.saturatedCut V.span).1 = M.intersection V.span from rfl,
      ← hcut] at b'
    have hle (W) (hW : W ∈ C) (h : n + 1 ≤ QL.moduleRank W.1) : M.saturatedCut (V.span ⊔ Submodule.span E {w}) ≤ W := by
      have h₀ : W₀ ≤ W := (hC.total hW₀ hW).elim id fun h' =>
        (Saturated.eq_of_le_of_rk_le h' (hmin ⟨hW, h⟩ (moduleRank_mono h'))).ge
      refine fun x hx =>
        W.2.mem x hx.1 ((sup_le (Sat.span_le_span.2 (below W hW (by omega))) ?_ : _ ≤ W.span) hx.2)
      exact (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span (h₀ hw))
    refine ⟨M.saturatedCut _, _, _, b', hle, fun W hW h => ?_⟩
    obtain h | h := h.lt_or_eq
    · refine (adapted W hW (by omega)).trans (le_antisymm (iSup₂_le fun i hi => le_iSup₂_of_le i.castSucc hi (by simp))
        (iSup₂_le fun i hi => ?_))
      induction i using Fin.lastCases with
      | last => simp at hi; omega
      | cast i => exact le_iSup₂_of_le i hi (by simp)
    · have same := Saturated.eq_of_le_of_rk_le (hle W hW h.ge) (h.trans (b'.rk_eq.trans (Fintype.card_fin _)).symm).le
      rw [h, ← same]
      exact b'.eq.trans (iSup_congr fun i => by rw [iSup_pos (show i ∈ _ from i.2)])

/-- A pseudo-basis adapted to a chain of saturated submodules. -/
theorem HermitianLattice.exists_isPseudoBasis_chain (M : HermitianLattice E ι 𝕜) {C : Set M.Saturated}
    (hC : IsChain (· ≤ ·) C) :
    ∃ (𝔞 : Fin M.rank → FractionalIdealOf E) (e : Fin M.rank → ι → E), IsPseudoBasis M.carrierModule 𝔞 e ∧
      ∀ W ∈ C, W.1 = ⨆ i ∈ {i : Fin M.rank | i.1 < QL.moduleRank W.1}, idealLine (𝔞 i) (e i) := by
  obtain ⟨V, 𝔞, e, b, -, h⟩ := M.exists_steps (hC.insert fun _ _ _ => .inr le_top) (Set.mem_insert _ _) _ le_rfl
  obtain rfl : V = ⊤ := Saturated.eq_of_le_of_rk_le le_top (by simpa using b.rk_eq.ge)
  exact ⟨𝔞, e, b, fun W hW => h W (Set.mem_insert_of_mem _ hW) (moduleRank_mono W.2.le)⟩

/-- PAPER. After P01 Definition 10.4: every finitely generated submodule has a pseudo-basis. -/
theorem exists_isPseudoBasis (hX : X.FG) :
    ∃ (𝔞 : Fin (moduleRank X) → FractionalIdealOf E) (e : Fin (moduleRank X) → ι → E), IsPseudoBasis X 𝔞 e := by
  classical
  obtain ⟨𝔞, e, b, -⟩ := (⟨X, hX, .std⟩ : HermitianLattice E ι).exists_isPseudoBasis_chain IsChain.empty
  exact ⟨𝔞, e, b⟩

/-! ## Complements -/

omit [Fintype ι] in
/-- P01, proof of Lemma 10.5, beginning: `M / W` is torsion-free, hence projective. -/
private theorem HermitianLattice.Saturated.projective_quotient {M : HermitianLattice E ι 𝕜} (W : M.Saturated) :
    Module.Projective (𝓞 E) (M.carrierModule ⧸ W.1.submoduleOf M.carrierModule) := by
  have := Module.Finite.iff_fg.2 M.finitelyGenerated
  have := W.2.isTorsionFree_quotient
  have := Module.finitePresentation_of_finite (𝓞 E) (M.carrierModule ⧸ W.1.submoduleOf M.carrierModule)
  exact Module.Flat.projective_of_finitePresentation

omit [Fintype ι] in
/-- P01, proof of Lemma 10.5, beginning: so a saturated submodule is a direct summand. -/
theorem HermitianLattice.Saturated.exists_compl {M : HermitianLattice E ι 𝕜} (W : M.Saturated) :
    ∃ W' : M.Saturated, W.1 ⊓ W'.1 = ⊥ ∧ W.1 ⊔ W'.1 = M.carrierModule := by
  have := W.projective_quotient
  obtain ⟨s, section_eq⟩ :=
    Module.projective_lifting_property (W.1.submoduleOf M.carrierModule).mkQ .id (Submodule.mkQ_surjective _)
  let p := s ∘ₗ (W.1.submoduleOf M.carrierModule).mkQ
  have kills {x : M.carrierModule} (hx : x.1 ∈ W.1) : p x = 0 :=
    (congrArg s ((Submodule.Quotient.mk_eq_zero _).2 hx)).trans s.map_zero
  have rest (x : M.carrierModule) : (x - p x).1 ∈ W.1 :=
    (Submodule.Quotient.eq (W.1.submoduleOf M.carrierModule)).1 (LinearMap.congr_fun section_eq _).symm
  have fixed (x : M.carrierModule) : p (p x) = p x := congrArg s (LinearMap.congr_fun section_eq _)
  let W' := (LinearMap.range p).map M.carrierModule.subtype
  have image (x : M.carrierModule) : (p x).1 ∈ W' := ⟨_, ⟨x, rfl⟩, rfl⟩
  have disjoint : W.1 ⊓ W' = ⊥ := eq_bot_iff.2 fun _ ⟨hx, _, ⟨x, rfl⟩, e⟩ =>
    e.symm.trans (congrArg Subtype.val ((fixed x).symm.trans (kills (e.symm ▸ hx :))))
  refine ⟨⟨W', Submodule.map_subtype_le .., fun x hx span => ?_⟩, disjoint,
    le_antisymm (sup_le W.2.le (Submodule.map_subtype_le ..)) fun x hx =>
      Submodule.mem_sup.2 ⟨_, rest ⟨x, hx⟩, _, image ⟨x, hx⟩, sub_add_cancel ..⟩⟩
  obtain ⟨d, hd, hdx⟩ := exists_nsmul_mem span
  rw [Nat.cast_smul_eq_nsmul] at hdx
  have multiple : d • (x - (p ⟨x, hx⟩).1) = 0 :=
    disjoint.le ⟨nsmul_mem (rest ⟨x, hx⟩) d, smul_sub d x _ ▸ sub_mem hdx (nsmul_mem (image _) d)⟩
  exact sub_eq_zero.1 ((smul_eq_zero_iff_right hd).1 multiple) ▸ image ⟨x, hx⟩

/-- P01, proof of Lemma 10.5, first display: a pseudo-basis of `W` extends to a pseudo-basis of `M`. -/
theorem IsPseudoBasis.exists_extend {M : HermitianLattice E ι 𝕜} [Fintype κ] (hW : M.IsSaturated W)
    (b : IsPseudoBasis W 𝔞 e) :
    ∃ (𝔟 : Fin (M.rank - moduleRank W) → FractionalIdealOf E) (f : Fin (M.rank - moduleRank W) → ι → E),
      IsPseudoBasis M.carrierModule (Sum.elim 𝔞 𝔟) (Sum.elim e f) := by
  obtain ⟨W', hi, hs⟩ := HermitianLattice.Saturated.exists_compl (⟨W, hW⟩ : M.Saturated)
  have ranks := moduleRank_inf_add_sup W W'.1
  rw [hi, hs, moduleRank_bot] at ranks
  rw [show M.rank - moduleRank W = moduleRank W'.1 by unfold HermitianLattice.rank; omega]
  obtain ⟨𝔟, f, b'⟩ := exists_isPseudoBasis (M.fg_of_le W'.2.le)
  exact ⟨𝔟, f, (congrArg (IsPseudoBasis · _ _) hs).mp (b.sum_elim b' hi)⟩

/-- There is an `𝓞`-linear projection of `M` onto a saturated submodule. -/
theorem HermitianLattice.Saturated.exists_proj {M : HermitianLattice E ι 𝕜} (W : M.Saturated) :
    ∃ P : Matrix ι ι E, (∀ x ∈ M.carrierModule, P *ᵥ x ∈ W.1) ∧ ∀ x ∈ W.span, P *ᵥ x = x := by
  classical
  obtain ⟨W', hi, hs⟩ := W.exists_compl
  have hd : Disjoint W'.span W.span := by
    rw [disjoint_iff, Sat.span, Sat.span, ← span_inf_eq, inf_comm, hi]
    simp
  obtain ⟨U, hU, hc⟩ := hd.exists_isCompl
  have hP (x) (hx : x ∈ W.span) : LinearMap.toMatrix' (W.span.projection U hc.symm) *ᵥ x = x := by
    rw [LinearMap.toMatrix'_mulVec, Submodule.projection_apply_of_mem_left _ hx]
  refine ⟨_, fun x hx => ?_, hP⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hs.ge hx)
  rwa [mulVec_add, hP y (Submodule.subset_span hy), LinearMap.toMatrix'_mulVec,
    Submodule.projection_apply_of_mem_right _ (hU (Submodule.subset_span hz)), add_zero]

end QL
