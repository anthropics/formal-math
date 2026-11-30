/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Square.Chart
public import QL.P01.Square.Components
import QL.P01.Square.PurityCore
import QL.P01.Weyl.Irreducible
import QL.LinAlg.Tensor.Exterior
import QL.P01.Shape.Dominance
import QL.P01.Weyl.Tab
import QL.P01.Weyl.Decomp
import QL.P01.Shape.Alpha
import QL.P01.Square.Alpha
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Field.RowOperations

/-! # Theorem 21.2 and the text after it; part (c) is stated in `Pieces` -/

public section

/-! ## The tensor square of `V_(m,g)` (Theorem 21.2), up to the assertion on lattices in part (c) -/

namespace QL.Square

open Matrix Shape

variable {δ g m : ℕ} {F : Type} [Field F]

private theorem Alpha.R_top {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) : α.R (top α.nu) = α.sigma ℚ :=
  (mulVec_single_one α.Rᵀ _).symm

/-- Proof of 21.2, Step 1: the triples `(ν(α), R_α, π_α)` satisfy the hypotheses of Proposition 20.6. -/
theorem decompHyp (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) :
    DecompHyp (m • ω δ g) (m • ω δ g) (Alpha.nu (hg := hg) (m := m)) Alpha.R Alpha.pi where
  hom := Alpha.R_mem
  ne_zero α h := α.sigma_ne_zero (by rw [← α.R_top, h]; rfl)
  elementary := Alpha.isElementary_pi
  orth α α' h := HomTo.mul_transpose_of_ne α.R_mem α'.R_mem (Alpha.nu_injective.ne h.symm)
  eq_zero x hx h := by
    let W := VV (m • ω δ g) (m • ω δ g) ℚ ⊓ ⨅ α : Alpha hg m, LinearMap.ker α.R.mulVecLin
    have hW {y} : y ∈ W ↔ y ∈ VV _ _ ℚ ∧ ∀ α : Alpha hg m, α.R *ᵥ y = 0 := by simp [W]
    have hI : (pairRep _ _).Invariant W := invariant_VV.inf (.iInf fun α => α.R_mem.1.invariant_ker)
    by_contra h0
    obtain ⟨χ, y, hy, hχ⟩ := hI.exists_isHighest ((Submodule.ne_bot_iff _).2 ⟨x, hW.2 ⟨hx, h⟩, h0⟩)
    obtain ⟨α, z, rfl⟩ := chart_highest hg (hW.1 hy).1 hχ
    have e := congrFun ((hW.1 hy).2 α) (top _)
    rw [mulVec_smul] at e
    change z * (α.R (top _) ⬝ᵥ α.sigma ℚ) = 0 at e
    rw [α.R_top] at e
    exact (mul_eq_zero.1 e).elim (fun e => hχ.ne_zero (by rw [e, zero_smul]))
      fun e => α.sigma_ne_zero (dotProduct_self_eq_zero.1 e)
  lt_of_lt _ _ := Alpha.lt_of_nu_lt
  triangular α := (sub_self α.R).symm ▸ Submodule.zero_mem _

/-- PAPER. Theorem 21.2 (a), over every field `F ⊇ ℚ`. The last clause: `X = ∑ u_α ∘ R_α` holds for the components
`u_α = [X]_α = X ∘ R_α* / Π_α`, and for them only. -/
theorem square_filtration [CharZero F] (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) :
    DecompHyp (m • ω δ g) (m • ω δ g) (Alpha.nu (hg := hg) (m := m)) Alpha.R Alpha.pi ∧
    IsWeylFil (pairRep (m • ω δ g) (m • ω δ g)) (Word.sumEquiv _ _) (VV (m • ω δ g) (m • ω δ g) ℚ)
      (Alpha.nu (hg := hg) (m := m)) Alpha.R Alpha.pi ∧
    Function.Injective (Alpha.nu : Alpha hg m → Shape δ) ∧
    (∀ α α' : Alpha hg m, α ≠ α' → ∀ x ∈ piece F Alpha.R α, ∀ y ∈ piece F Alpha.R α', x ⬝ᵥ y = 0) ∧
    ∀ (X : Matrix _ _ F) (u : ∀ α : Alpha hg m, SST α.nu → F),
      X = ∑ α, formOf (ssR F α.R) (u α) ↔ ∀ α, u α = ssComp α.R X := by
  refine ⟨decompHyp hg m, (decompHyp hg m).isWeylFil, Alpha.nu_injective,
    fun _ _ ne _ hx _ hy => (decompHyp hg m).orthogonal ne hx hy, fun X u => ⟨fun sum α => ?_, fun comp => ?_⟩⟩
  · exact (sum ▸ ssComp_sum (decompHyp hg m) Function.injective_id u α).symm
  · simpa only [comp] using (sum_formOf_ssComp (decompHyp hg m) X).symm

variable {hg : g ∈ Set.Ioo 0 δ}

/-- PAPER. After Theorem 21.2, multiplicity one, and Step 3 of its proof: the equivariant maps `V_m ⊗ V_m → V_ν(α)` are
the multiples of `R_α`. -/
theorem Alpha.hom_eq_span {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) :
    HomTo (pairRep (m • ω δ g) (m • ω δ g)) (VV (m • ω δ g) (m • ω δ g) ℚ) α.nu = Submodule.span ℚ {α.R} := by
  rw [(square_filtration (F := ℚ) hg m).1.hom_eq_span]
  congr 1
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨α, rfl, rfl⟩, ?_⟩
  rintro _ ⟨β, e, rfl⟩
  obtain rfl := nu_injective e
  rfl

private theorem swap_mem {ν μ : Shape δ} {A : Matrix (Tab μ) (Tab ν × Tab ν) ℚ}
    (h : A ∈ HomTo (pairRep ν ν) (VV ν ν ℚ) μ) : A.submatrix id Prod.swap ∈ HomTo (pairRep ν ν) (VV ν ν ℚ) μ := by
  refine Hom.submatrix h (Rep.reindex_prodComm _ _) (.refl _) ?_ rfl
  rw [projOf_VV]
  exact Matrix.ext fun _ _ => mul_comm _ _

/-- Proof of 21.2, Step 3, for the matrix: it is a multiple of `R_α`, and Lemma 21.4 (a)
gives the factor. -/
theorem Alpha.R_swap (α : Alpha hg m) : α.R.submatrix id Prod.swap = (-1 : ℚ) ^ α.size • α.R := by
  obtain ⟨c, multiple⟩ := Submodule.mem_span_singleton.1 (α.hom_eq_span.le (swap_mem α.R_mem))
  have factor_eq : c • α.sigma ℚ = (-1 : ℚ) ^ α.size • α.sigma ℚ := by
    rw [← α.sigma_swap, ← α.R_top]
    exact congrFun multiple (top _)
  rw [← multiple, smul_left_injective ℚ α.sigma_ne_zero factor_eq]

theorem Alpha.R_swap_even (α : Alpha hg m) (h : Even α.size) : α.R.submatrix id Prod.swap = α.R := by
  rw [α.R_swap, h.neg_one_pow, one_smul]

theorem Alpha.R_swap_odd (α : Alpha hg m) (h : ¬Even α.size) : α.R.submatrix id Prod.swap = -α.R := by
  rw [α.R_swap, (Nat.not_even_iff_odd.1 h).neg_one_pow, neg_one_smul]

/-- Proof of 21.2, Step 3: `R_α (y ⊗ x) = (-1)^|α| R_α (x ⊗ y)`. -/
theorem Alpha.R_mulVec_swap [CharZero F] (α : Alpha hg m) (x y : Tab (m • ω δ g) → F) :
    α.R.map Rat.cast *ᵥ tensorOfTwo y x = (-1 : F) ^ α.size • α.R.map Rat.cast *ᵥ tensorOfTwo x y := by
  have e := submatrix_mulVec_equiv (α.R.map (Rat.cast : ℚ → F)) (tensorOfTwo x y) id (Equiv.prodComm _ _)
  rw [submatrix_map, Equiv.coe_prodComm, α.R_swap] at e
  rw [show tensorOfTwo y x = tensorOfTwo x y ∘ (Equiv.prodComm _ _).symm from funext fun _ => mul_comm _ _,
    ← smul_mulVec]
  refine e.symm.trans (congrArg (· *ᵥ _) ?_)
  ext
  simp

theorem Alpha.R_mulVec_of_odd [CharZero F] (α : Alpha hg m) (h : Odd α.size) (y : Tab (m • ω δ g) → F) :
    α.R.map Rat.cast *ᵥ tensorOfTwo y y = 0 := by simpa [h.neg_one_pow, self_eq_neg] using α.R_mulVec_swap y y

theorem Alpha.nu_bot_eq_add : (⊥ : Alpha hg m).nu = m • ω δ g + m • ω δ g := by
  rw [Alpha.nu_bot, two_mul, add_smul]

section
variable {ν μ : Shape δ}

/-- The projection onto `V_(2ν)` is `pr_(2ν)`. -/
theorem projOf_Vsq :
    projOf (Vsq ν ℚ) = (pr (ν + ν)).submatrix (Tab.addEquiv ν ν).symm (Tab.addEquiv ν ν).symm := by
  exact projOf_eq_submatrix fun _ => Iff.rfl

theorem sqProj_eq (h : μ = ν + ν) : sqProj h = (pr (ν + ν)).submatrix (Tab.cast h) (Tab.addEquiv ν ν).symm := by
  ext
  simp [sqProj, projOf_Vsq]

/-- The projection is an equivariant map `V_ν ⊗ V_ν → V_(2ν)`. -/
theorem sqProj_mem (h : μ = ν + ν) : sqProj h ∈ HomTo (pairRep ν ν) (VV ν ν ℚ) μ := by
  rw [sqProj_eq]
  subst h
  refine pr_transpose (ν + ν) ▸ Hom.transpose (A := (pr (ν + ν)).submatrix (Tab.addEquiv ν ν).symm (Equiv.refl _))
    ⟨(isEquivariant_pr _).submatrix (.refl _) (reindex_addEquiv ν ν).symm,
      congrArg (submatrix · (Tab.addEquiv ν ν).symm id) (pr_mul_self _),
      projOf_mul_eq_iff.2 fun x => comp_addEquiv_symm_mem_VV (projOf_mulVec_mem _ x)⟩

/-- Its adjoint sends `𝗉_(2ν)` to `𝗉_ν ⊗ 𝗉_ν`. -/
private theorem sqProj_top (h : μ = ν + ν) : sqProj h (top μ) = tensorOfTwo (hw ν ℚ) (hw ν ℚ) := by
  rw [sqProj_eq]
  subst h
  have e := pr_mulVec_hw (ν := ν + ν)
  rw [hw, mulVec_single_one, ← pr_transpose, ← hw, ← wordVal_one_eq_hw, wordVal_add, wordVal_one_eq_hw] at e
  exact funext fun p => (congrFun e _).trans (by simp)

private theorem map_sqProj [CharZero F] (h : μ = ν + ν) :
    (V μ F).map ((sqProj h)ᵀ.map (Rat.cast : ℚ → F)).mulVecLin = Vsq ν F := by
  rw [sqProj_eq]
  subst h
  rw [transpose_submatrix, pr_transpose]
  ext z
  refine ⟨?_, fun hz => ⟨_, hz, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    have e : (pr (ν + ν)).map Rat.cast *ᵥ y ∈ V (ν + ν) F := (mem_V_iff.1 hy).symm ▸ hy
    change (((pr (ν + ν)).map Rat.cast *ᵥ y) ∘ (Tab.addEquiv ν ν).symm) ∘ Tab.addEquiv ν ν ∈ V (ν + ν) F
    rwa [Function.comp_assoc, Equiv.symm_comp_self]
  · exact funext fun p => (congrFun (mem_V_iff.1 hz) _).trans (by simp)

end

/-- `𝒯_(m ω_g) ⊗ 𝒯_(m ω_g) = (∧^g)^(⊗ 2m)`. -/
private noncomputable def sqEquiv (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) :
    (Fin m ⊕ Fin m → IndexSubset δ g) ≃ Tab (m • ω δ g) × Tab (m • ω δ g) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans ((powEquiv hg m).prodCongr (powEquiv hg m))

private theorem tensorOfTwo_sqEquiv (x : Matrix (Fin δ) (Fin δ) F) (A : Fin m ⊕ Fin m → IndexSubset δ g) :
    tensorOfTwo (wordVal _ x) (wordVal _ x) (sqEquiv hg m A) = wordVal (fun _ => g) x A :=
  (congrArg₂ (· * ·) (Matching.wordVal_word _ x _) (Matching.wordVal_word _ x _)).trans
    (by simp only [wordVal, Fintype.prod_sum_type, Function.comp_apply])

/-- `V_(2m)` is spanned by powers `ξ^(2m)` of decomposable vectors. -/
private theorem comp_sqEquiv_mem {t : Tab (m • ω δ g) × Tab (m • ω δ g) → F} (ht : t ∈ Vsq (m • ω δ g) F) :
    t ∘ sqEquiv hg m ∈ VW δ (fun _ : Fin m ⊕ Fin m => g) F := by
  rw [Vsq_eq_span] at ht
  refine (Submodule.span_le (p := .comap (LinearMap.funLeft F F (sqEquiv hg m)) (VW δ (fun _ => g) F))).2 ?_ ht
  rintro _ ⟨_, ⟨z, x, hx, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨z * z, x, hx, funext fun A =>
    (mul_mul_mul_comm ..).trans (congrArg _ (tensorOfTwo_sqEquiv x A))⟩

/-- A matching of factors of positive degrees is a permutation of the factors. -/
private theorem exists_equiv_word {ι κ : Type} {d : ι → ℕ} {d' : κ → ℕ} (σ : Matching d d') (h : ∀ i, d i ≠ 0)
    (h' : ∀ j, d' j ≠ 0) : ∃ φ : ι ≃ κ, ∀ (A : Word δ d) i, (σ.word δ A (φ i)).1 = (A i).1 :=
  ⟨((Equiv.subtypeUnivEquiv h).symm.trans σ.equiv).trans (Equiv.subtypeUnivEquiv h'),
    fun A i => σ.word_apply A ⟨i, h i⟩⟩

private theorem piC_of_eq_zero {c : ℕ} (h : c = 0) (P : IndexSubset δ (g - c)) (Q : IndexSubset δ (g + c))
    (S S' : IndexSubset δ g) :
    piC δ g c (P, Q) (S, S') = if P.1 = S.1 ∧ Q.1 = S'.1 then 1 else 0 := by
  subst h
  exact (congrFun₂ piC_zero (P, Q) (S, S')).trans (by simp [one_apply, Subtype.ext_iff])

/-- The identification of `𝒯_ν(∅) = 𝒯_(2m ω_g)` with `𝒯_(m ω_g) ⊗ 𝒯_(m ω_g)` that `V_(2m) ⊆ V_m ⊗ V_m` refers to. -/
private noncomputable abbrev botEquiv (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) :
    Tab (⊥ : Alpha hg m).nu ≃ Tab (m • ω δ g) × Tab (m • ω δ g) :=
  (Tab.cast Alpha.nu_bot_eq_add).trans (Tab.addEquiv _ _)

/-- Proof of 21.2, Step 3: `π_∅` only permutes the `2m` factors. -/
private theorem exists_perm_pi_bot : ∃ τ : Equiv.Perm (Fin m ⊕ Fin m), ∀ A A',
    (⊥ : Alpha hg m).pi ((botEquiv hg m).symm (sqEquiv hg m A)) (sqEquiv hg m A') = if A ∘ τ = A' then 1 else 0 := by
  have hc (i : ℕ) : (⊥ : Alpha hg m).sh.colLen i = 0 := colLen_eq_zero.2 (by simp)
  have key {μ : Shape δ} (h : μ = m • ω δ g + m • ω δ g) {d : Fin m ⊕ Fin m → ℕ} (hd : ∀ k, d k ≠ 0)
      (σ : Matching d μ.len) : ∃ τ : Equiv.Perm (Fin m ⊕ Fin m), ∀ A k, ((σ.word δ).symm
        (((Tab.cast h).trans (Tab.addEquiv _ _)).symm (sqEquiv hg m A)) k).1 = (A (τ k)).1 := by
    subst h
    obtain ⟨φ₀, h₀⟩ := exists_equiv_word (δ := δ) ((m • ω δ g).matching _ (card_const_eq hg m)) (fun _ => hg.1.ne')
      fun j => (Shape.len_pos _ j).ne'
    obtain ⟨φ₁, h₁⟩ := exists_equiv_word (δ := δ) ((m • ω δ g + m • ω δ g).matching _ (card_sum_len _ _))
      (Sum.rec (fun j => (Shape.len_pos _ j).ne') fun j => (Shape.len_pos _ j).ne') fun j => (Shape.len_pos _ j).ne'
    obtain ⟨φ₂, h₂⟩ := exists_equiv_word (δ := δ) σ hd fun j => (Shape.len_pos _ j).ne'
    refine ⟨(φ₂.trans φ₁.symm).trans (φ₀.sumCongr φ₀).symm, fun A k => ?_⟩
    rw [← h₂, Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.trans_apply]
    generalize φ₂ k = j
    obtain ⟨k, rfl⟩ := ((φ₀.sumCongr φ₀).trans φ₁).surjective j
    simp only [Tab.cast_rfl, Equiv.refl_trans, Tab.addEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.trans_apply, Equiv.symm_apply_apply, h₁]
    rcases k with k | k
    exacts [h₀ (A ∘ Sum.inl) k, h₀ (A ∘ Sum.inr) k]
  obtain ⟨τ, hτ⟩ := key Alpha.nu_bot_eq_add (d := (⊥ : Alpha hg m).lens)
    (by rintro (i | i) <;> simp [Alpha.lens, -Alpha.sh_bot, hc, hg.1.ne'])
      ((⊥ : Alpha hg m).nu.matching _ (Alpha.card_lens_eq _))
  refine ⟨τ, fun A A' => ?_⟩
  rw [Alpha.pi, of_apply]
  refine (Finset.prod_congr rfl fun (i : Fin m) _ => piC_of_eq_zero (δ := δ) (g := g) (hc i) _ _ _ _).trans ?_
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ rfl rfl
  rw [funext_iff, Sum.forall, ← forall_and]
  refine forall_congr' fun i => (forall_prop_of_true (Finset.mem_univ i)).trans (and_congr ?_ ?_) <;>
    exact (Eq.congr (hτ A _)
      (congrArg (fun C => (C i).1) ((powEquiv hg m).symm_apply_apply _))).trans Subtype.val_inj

/-- Proof of 21.2, Step 3: `π_∅` and its transpose, the inverse permutation, fix every vector of `V_(2m)`, which
consists of symmetric tensors. -/
private theorem pi_bot_mulVec {t : Tab (m • ω δ g) × Tab (m • ω δ g) → ℚ} (ht : t ∈ Vsq (m • ω δ g) ℚ) :
    (⊥ : Alpha hg m).pi.map (Int.cast : ℤ → ℚ) *ᵥ t = t ∘ botEquiv hg m ∧
      ((⊥ : Alpha hg m).pi.map (Int.cast : ℤ → ℚ))ᵀ *ᵥ (t ∘ botEquiv hg m) = t := by
  obtain ⟨τ, hτ⟩ := exists_perm_pi_bot (hg := hg) (m := m)
  have hs := Purity.comp_perm (comp_sqEquiv_mem (hg := hg) ht)
  refine ⟨funext fun B => ?_, funext fun p => ?_⟩
  · obtain ⟨A, rfl⟩ := ((sqEquiv hg m).trans (botEquiv hg m).symm).surjective B
    rw [mulVec, dotProduct, ← (sqEquiv hg m).sum_comp]
    simp only [map_apply, Equiv.trans_apply (sqEquiv hg m), hτ]
    simpa using hs τ A
  · obtain ⟨A', rfl⟩ := (sqEquiv hg m).surjective p
    rw [mulVec, dotProduct, ← ((sqEquiv hg m).trans (botEquiv hg m).symm).sum_comp]
    simp only [transpose_apply, map_apply, Equiv.trans_apply (sqEquiv hg m), hτ, ← Equiv.eq_comp_symm]
    simpa using hs τ.symm A'

/-- Proof of 21.2, Step 3: `R_∅` is the orthogonal projection onto `V_(2m)`, the restriction of `pr_(2m ω_g)`. -/
theorem R_bot {hg : g ∈ Set.Ioo 0 δ} : (⊥ : Alpha hg m).R = sqProj Alpha.nu_bot_eq_add := by
  have key {μ : Shape δ} (h : μ = m • ω δ g + m • ω δ g) (π : Matrix (Tab μ) (Tab (m • ω δ g) × Tab (m • ω δ g)) ℚ)
      (hπ : ∀ t ∈ Vsq (m • ω δ g) ℚ, πᵀ *ᵥ (t ∘ (Tab.cast h).trans (Tab.addEquiv _ _)) = t) :
      pr μ * π = sqProj h := by
    rw [sqProj_eq]
    subst h
    refine transpose_injective (toLin'.injective (LinearMap.ext fun x => ?_))
    have e : ((pr _ *ᵥ x) ∘ (Tab.addEquiv (m • ω δ g) (m • ω δ g)).symm) ∘ Tab.addEquiv _ _ = pr _ *ᵥ x := by
      simp [Function.comp_assoc]
    have := hπ ((pr _ *ᵥ x) ∘ (Tab.addEquiv _ _).symm) (e.symm ▸ projOf_mulVec_mem _ x :)
    rw [Tab.cast_rfl, Equiv.refl_trans, e] at this
    rw [toLin'_apply, toLin'_apply, transpose_mul, ← mulVec_mulVec, transpose_submatrix, pr_transpose, this]
    rfl
  rw [Alpha.R, key _ _ fun t ht => (pi_bot_mulVec ht).2, ← projOf_VV]
  exact (sqProj_mem _).2.1

/-- Proof of 21.2, Step 3: `I_∅ = V_(2m)`. -/
theorem piece_bot [CharZero F] : piece F (Alpha.R (hg := hg) (m := m)) ⊥ = Vsq (m • ω δ g) F := by
  rw [piece, R_bot, map_sqProj]

theorem pieceNorm_bot : pieceNorm (Alpha.R (hg := hg) (m := m)) ⊥ = 1 := by
  change (⊥ : Alpha hg m).R _ ⬝ᵥ (⊥ : Alpha hg m).R _ = 1
  rw [R_bot, sqProj_top, tensorOfTwo_dotProduct]
  simp [hw]

/-- PAPER. Theorem 21.2 (b). -/
theorem square_symmetry [CharZero F] (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) :
    (∀ α : Alpha hg m, ∀ x ∈ V (m • ω δ g) F, ∀ y ∈ V (m • ω δ g) F,
      α.R.map Rat.cast *ᵥ tensorOfTwo y x = (-1 : F) ^ α.size • α.R.map Rat.cast *ᵥ tensorOfTwo x y) ∧
    piece F Alpha.R (⊥ : Alpha hg m) = Vsq (m • ω δ g) F ∧ ∃ h, (⊥ : Alpha hg m).R = sqProj h :=
  ⟨fun α x _ y _ => α.R_mulVec_swap x y, piece_bot, _, R_bot⟩

/-- PAPER. After Theorem 21.2: a form is symmetric if and only if its components at odd `|α|` vanish. -/
theorem isSymm_iff_odd [CharZero F] (hg : g ∈ Set.Ioo 0 δ) {X : Matrix (SST (m • ω δ g)) (SST (m • ω δ g)) F} :
    X.IsSymm ↔ ∀ α : Alpha hg m, Odd α.size → ssComp α.R X = 0 := by
  simpa only [Nat.not_even_iff_odd] using isSymm_iff_ssComp (decompHyp hg m) Alpha.R_swap_even Alpha.R_swap_odd

/-- Proof of Theorem 21.2 (c), over a field: `y = z w^m` with `w = x_1 ∧ … ∧ x_g ≠ 0`. (The hypothesis `y ∈ V_m` follows
from `y ⊗ y ∈ V_(2m) ⊆ V_m ⊗ V_m`.) -/
theorem exists_eq_pow_of_mem_Vsq (hg : g ∈ Set.Ioo 0 δ) (hm : 0 < m) {y : Tab (m • ω δ g) → F} (h0 : y ≠ 0)
    (h : tensorOfTwo y y ∈ Vsq (m • ω δ g) F) : ∃ (z : F) (x : Fin g → Fin δ → F), LinearIndependent F x ∧
      ∀ A, y (powEquiv hg m A) = z * ∏ i, wedge x (A i) := by
  obtain ⟨B, hB⟩ := Function.ne_iff.1 h0
  have hy : y ∈ V (m • ω δ g) F := by
    have e := comp_addEquiv_symm_mem_VV (y := tensorOfTwo y y ∘ Tab.addEquiv _ _) h
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at e
    exact (Submodule.smul_mem_iff _ hB).1 (row_mem_of_mem_tensorSpan e B)
  exact exists_eq_pow_wedge hg.2.le hm (fun e => h0 ((powEquiv hg m).surjective.injective_comp_right e))
    ((Matching.comp_mem_VW _).2 hy) (comp_sqEquiv_mem h)

/-- A multiple of `w^m` with `w = x_1 ∧ … ∧ x_g ≠ 0` is a flag vector, formed from a basis that begins with the
`x_a`. -/
theorem exists_eq_smul_wordVal (hg : g ∈ Set.Ioo 0 δ) {x : Fin g → Fin δ → F} (hx : LinearIndependent F x) {z : F}
    {y : Tab (m • ω δ g) → F} (hy : ∀ A, y (powEquiv hg m A) = z * ∏ i, wedge x (A i)) :
    ∃ γ : Matrix (Fin δ) (Fin δ) F, IsUnit γ ∧ (∀ a, γ.col (a.castLE hg.2.le) = x a) ∧ y = z • wordVal _ γ := by
  obtain ⟨_, γ, hγ, e⟩ := Matrix.exists_isUnit_col hx
  refine ⟨γ, hγ, e, funext ((powEquiv hg m).forall_congr_right.1 fun A => (hy A).trans ?_)⟩
  rw [Pi.smul_apply, powEquiv, Matching.wordVal_word, ← funext e]
  rfl

/-- If `y` lies in `V_m` and `R_α (y ⊗ y) = 0` for all `α ≠ ∅` with `|α|` even, then `y ⊗ y ∈ V_(2m)` (Step 2 of the
proof of Proposition 21.13). -/
theorem tensorOfTwo_self_mem_Vsq [CharZero F] {y : Tab (m • ω δ g) → F} (hy : y ∈ V (m • ω δ g) F)
    (h : ∀ α : Alpha hg m, α ≠ ⊥ → Even α.size → α.R.map Rat.cast *ᵥ tensorOfTwo y y = 0) :
    tensorOfTwo y y ∈ Vsq (m • ω δ g) F := by
  have e := (decompHyp hg m).filLE_eq (F := F) ⊥
  simp only [le_bot_iff, iSup_iSup_eq_left, (square_symmetry hg m).2.1] at e
  exact e.le (mem_filLE.2 ⟨Submodule.subset_span ⟨y, hy, y, hy, rfl⟩,
    fun α hα => (Nat.even_or_odd α.size).elim (h α hα.ne') (α.R_mulVec_of_odd · y)⟩)

/-! ## The order of vanishing along the diagonal -/

open Finset Polynomial

variable {l : ℕ} {hg : g ∈ Set.Ioo 0 (g + l)}

/-- The number of entries of a tableau that exceed `g`. -/
private def low {ν : Shape (g + l)} (B : Tab ν) : ℕ := ∑ b : Fin l, B.wt (Fin.natAdd g b)

variable (α : Alpha hg m)

private theorem low_top : low (top α.nu) = α.size := by
  have h₁ := psum_nuOf hg.2 α.mem
  have h₂ := size_nuOf hg.2 α.mem
  simp only [psum, sum_filter, size, Fin.sum_univ_add, Fin.val_castAdd, Fin.is_lt, ite_true, Fin.val_natAdd,
    add_lt_iff_neg_left, not_lt_zero, ite_false, sum_const_zero, add_zero] at h₁ h₂
  rw [low, wt_top, Alpha.size, size, Fin.sum_univ_add, Alpha.nu]
  omega

private theorem le_low (B : Tab α.nu) : α.size ≤ low B := by
  have h₁ := (Tab.dom_wt B).1 g
  have h₂ := (Tab.dom_wt B).2
  simp only [psum, sum_filter, Fin.sum_univ_add, Fin.val_castAdd, Fin.is_lt, ite_true, Fin.val_natAdd,
    add_lt_iff_neg_left, not_lt_zero, ite_false, sum_const_zero, add_zero] at h₁ h₂
  rw [← low_top, low, low, wt_top]
  omega

/-- `R_α(ξ(0)^m ⊗ ξ(w)^m)`. -/
private noncomputable def val (w : Matrix (Fin l) (Fin g) F) : Tab α.nu → F :=
  α.R.map Rat.cast *ᵥ tensorOfTwo (xiPow hg m 0) (xiPow hg m w)

/-- The value of `f ∘ R_α` at `γ (ξ(0)^m ⊗ ξ(t w)^m)`. -/
private noncomputable def lin (f : Tab α.nu → F) (γ : Matrix (Fin (g + l)) (Fin (g + l)) F)
    (w : Matrix (Fin l) (Fin g) F) : F[X] :=
  (fun B => C (f B)) ⬝ᵥ (α.R.map fun x => C (x : F)) *ᵥ tensorOfTwo (wordVal _ (γ.map C * gam 0))
    (wordVal _ (γ.map C * gam ((X : F[X]) • w.map C)))

variable (f : Tab α.nu → F)

private theorem lin_gam (u w : Matrix (Fin l) (Fin g) F) : lin α f (gam u) w = alongLine α f u w := by
  rw [lin, ← gam_map, ← gam_add, ← gam_add, add_zero, alongLine, xiPow_eq_wordVal, xiPow_eq_wordVal]

private theorem lin_eq [CharZero F] (γ : Matrix (Fin (g + l)) (Fin (g + l)) F) (w : Matrix (Fin l) (Fin g) F) :
    lin α f γ w = ∑ B, C ((f ᵥ* (tabRep α.nu).mat γ) B * val α w B) * X ^ low B := by
  let d : Matrix _ _ F[X] := blk (1 : Matrix (Fin g) _ _) (diagonal fun _ : Fin l => X)
  have e (w : Matrix (Fin l) (Fin g) F) : wordVal (m • ω (g + l) g).len (γ.map C * gam ((X : F[X]) • w.map C)) =
      (tabRep _).mat (γ.map C * d) *ᵥ fun A => C (xiPow hg m w A) := by
    have := wordMat_blk_mulVec (hg := hg) (m := m) 1 (diagonal fun _ : Fin l => (X : F[X])) (w.map C)
    rw [Matrix.mul_one, det_one, one_pow, one_smul, ← smul_eq_diagonal_mul] at this
    rw [mat_wordRep, wordMat_mul, ← mulVec_mulVec, ← funext (xiPow_map C w), this, xiPow_eq_wordVal, wordVal_mul]
  have hd : d = diagonal (Fin.addCases (fun _ => 1) fun _ => X) := blk_diagonal ..
  have e₀ := e 0
  rw [Matrix.map_zero _ C_0, smul_zero] at e₀
  have hv : (α.R.map fun x => C (x : F)) *ᵥ tensorOfTwo (fun A => C (xiPow hg m 0 A)) (fun A => C (xiPow hg m w A)) =
      fun B => C (val α w B) := funext fun B => by simp [val, mulVec, dotProduct, tensorOfTwo_apply]
  have hE := α.R_mem.1.map_mul_mat (C.comp (Rat.castHom F)) (γ.map C * d)
  rw [lin, e₀, e, ← kronecker_mulVec_tensorOfTwo, ← Rep.mat_kron, mulVec_mulVec]
  erw [hE]
  rw [← mulVec_mulVec]
  erw [hv]
  rw [Rep.mat_mul, ← mulVec_mulVec, dotProduct_mulVec, hd, Rep.mat_diagonal, Rep.mat_map]
  refine sum_congr rfl fun B _ => ?_
  simp [mulVec_diagonal, Fin.prod_univ_add, prod_pow_eq_pow_sum, low, vecMul, dotProduct, wordRep]
  ring

private theorem lin_mul_blk (u w : Matrix (Fin l) (Fin g) F) (A : Matrix (Fin g) (Fin g) F)
    (D : Matrix (Fin l) (Fin l) F) : ∃ c, lin α f (gam u * blk A D) (w * A) = c * alongLine α f u (D * w) := by
  have e (w : Matrix (Fin l) (Fin g) F) : (gam u * blk A D).map C * gam ((X : F[X]) • (w * A).map C) =
      (gam u).map C * gam ((X : F[X]) • (D * w).map C) * blk (A.map C) (D.map C) := by
    rw [Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    simp [blk, gam, fromBlocks_multiply, ← submatrix_map, fromBlocks_map, Matrix.mul_assoc]
  have e₀ := e 0
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.map_zero _ C_0, smul_zero] at e₀
  refine ⟨((A.map C).det ^ m) ^ 2, ?_⟩
  rw [← lin_gam, lin, lin, e, e₀, wordVal_mul_blk hg, wordVal_mul_blk hg, ← smul_eq_mul (_ ^ 2),
    ← dotProduct_smul, ← mulVec_smul]
  congr 2
  ext1 p
  simp only [tensorOfTwo_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- PAPER. After Theorem 21.2: a form `f ∘ R_α ≠ 0` vanishes along the diagonal to order exactly `|α|`: in the affine
chart, to at least this order on every line that leaves it, no higher on some line. -/
theorem order_along_diagonal {hg : g ∈ Set.Ioo 0 (g + l)} (α : Alpha hg m) [CharZero F] {f : Tab α.nu → F}
    (h0 : f ᵥ* α.R.map Rat.cast ≠ 0) :
    (∀ u w, X ^ α.size ∣ alongLine α f u w) ∧ ∃ u w, ¬X ^ (α.size + 1) ∣ alongLine α f u w := by
  refine ⟨fun u w => ?_, by_contra fun h => h0 ?_⟩
  · rw [← lin_gam, lin_eq]
    exact dvd_sum fun B _ => (pow_dvd_pow _ (le_low α B)).mul_left _
  push Not at h
  have dvd_of_lower {γ : Matrix (Fin (g + l)) (Fin (g + l)) F} (hγ : ∀ i j, i < j → γ i j = 0)
      (hγ' : ∀ i, γ i i ≠ 0) (w) : X ^ (α.size + 1) ∣ lin α f γ w := by
    let A := γ.submatrix (Fin.castAdd l) (Fin.castAdd l)
    have hA : IsUnit A.det := by
      rw [det_of_isLowerTriangular A fun i j hij => hγ _ _ hij]
      exact (prod_ne_zero_iff.2 fun i _ => hγ' _).isUnit
    obtain ⟨c, hc⟩ := lin_mul_blk α f (γ.submatrix (Fin.natAdd g) (Fin.castAdd l) * A⁻¹) (w * A⁻¹) A
      (γ.submatrix (Fin.natAdd g) (Fin.natAdd g))
    rw [nonsing_inv_mul_cancel_right _ _ hA] at hc
    convert (hc ▸ (h _ _).mul_left c) using 2
    simp only [gam, blk, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, nonsing_inv_mul_cancel_right _ _ hA]
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [A]
    exact hγ _ _ (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
  obtain ⟨w, hw⟩ : ∃ w : Matrix (Fin l) (Fin g) F, val α w (top _) ≠ 0 := by
    refine by_contra fun hn => α.sigma_ne_zero (funext fun p => Rat.cast_eq_zero (α := F).1 ?_)
    push Not at hn
    have e (w : Matrix (Fin l) (Fin g) F) : Dsh α.sh w = 0 := by
      rw [← sub_zero w, ← chart_exchange, Alpha.sigma, sigmaOf_eq, transpose_map, transpose_mulVec_hw, dotProduct_comm]
      exact hn w
    exact congrFun (eq_zero_of_xiPow₂ α.sigma_mem fun u u' => (chart_exchange α u u').trans (e _)) p
  have h₂ {n : Matrix (Fin (g + l)) (Fin (g + l)) F} (hn : LowerUni n) : f ⬝ᵥ wordVal α.nu.len n = 0 := by
    have : Infinite F := .of_injective _ Nat.cast_injective
    let y := f ᵥ* (tabRep α.nu).mat n
    have key := coeff_mem_of_eval_mem (LinearMap.ker (dotProductBilin F F y))
      (fun B => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm B.wt) (if low B = α.size then val α w B else 0))
      (Q := ∏ a, MvPolynomial.X a) (prod_ne_zero_iff.2 fun a _ => MvPolynomial.X_ne_zero a) (fun z hz => ?_)
      (Finsupp.equivFunOnFinite.symm α.nu)
    · have e : y (top _) * val α w (top _) = 0 := by
        refine Eq.trans ?_ key
        rw [dotProductBilin_apply_apply, dotProduct, Fintype.sum_eq_single (top _) fun B hB => ?_]
        · simp [wt_top, low_top]
        · rw [MvPolynomial.coeff_monomial, ite_eq_right fun e => hB (Tab.eq_top (by simpa using e)), mul_zero]
      rw [wordVal_eq_mulVec_hw, dotProduct_mulVec, QL.hw, dotProduct_single_one, ← mat_wordRep]
      exact (mul_eq_zero.1 e).resolve_right hw
    · simp only [map_prod, MvPolynomial.eval_X, prod_ne_zero_iff, mem_univ, forall_const] at hz
      have e := X_pow_dvd_iff.1 (dvd_of_lower (γ := n * diagonal z) (fun i j hij => by simp [hn.2 i j hij])
        (fun i => by simp [hn.1, hz]) w) _ (Nat.lt_succ_self _)
      rw [lin_eq, finsetSum_coeff] at e
      refine Eq.trans (sum_congr rfl fun B _ => ?_) e
      beta_reduce
      rw [coeff_C_mul_X_pow, Rep.mat_mul, Rep.mat_diagonal, ← vecMul_vecMul, vecMul_diagonal,
        MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      by_cases hB : low B = α.size <;> simp [hB, eq_comm, y, wordRep, mul_assoc, mul_comm]
  refine funext fun p => ?_
  have hV : V α.nu F ≤ LinearMap.ker (dotProductBilin F F f) :=
    span_wordVal_lowerUni.ge.trans (Submodule.span_le.2 (Set.forall_mem_image.2 fun n hn => h₂ hn))
  have := hV ((decompHyp hg m).mulVec_mem_V α (Pi.single p 1))
  rwa [mulVec_single_one] at this

end QL.Square
