/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Twostep.Basic
import QL.Algebra.Rep.Matrix
import QL.P01.Pair.Signs
import QL.P01.Eight.Isometry.Basic
import QL.P01.Weyl.Rep
import QL.P01.Adjoint.Chains.Series

/-! # Absolutely irreducible actions and the order of `P(L, X)` (Section 41.1)

Burnside's criterion for absolute irreducibility (the sentence after Definition 41.1), and Proposition 41.2 (a), (b):
`P(L, X)` is a `2`-group, and it is extraspecial of order `2n²` if it acts absolutely irreducibly. -/

public section

namespace QL.Pair

open Matrix
open scoped Pointwise

/-! ## Burnside's theorem on matrix algebras -/

variable {ι : Type} [Fintype ι]

/-- Rational matrices span all complex matrices if and only if they span all rational ones. -/
private theorem span_map_eq_top_iff {s : Set (Matrix ι ι ℚ)} :
    Submodule.span ℂ ((·.map (↑)) '' s : Set (Matrix ι ι ℂ)) = ⊤ ↔ Submodule.span ℚ s = ⊤ := by
  let entries (F : Type) [Field F] : Matrix ι ι F ≃ₗ[F] (ι × ι → F) :=
    (ofLinearEquiv F).symm ≪≫ₗ (LinearEquiv.curry F F ι ι).symm
  have image : entries ℂ '' ((·.map (↑)) '' s) = (fun x i => (x i : ℂ)) '' (entries ℚ '' s) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [← Submodule.map_eq_top_iff (e := entries ℂ), ← Submodule.map_eq_top_iff (e := entries ℚ), Submodule.map_span,
    Submodule.map_span, LinearEquiv.coe_coe, image, ← extQ_span, Submodule.eq_top_iff_finrank_eq,
    Submodule.eq_top_iff_finrank_eq, finrank_extQ, Module.finrank_pi, Module.finrank_pi, LinearEquiv.coe_coe]

variable [DecidableEq ι]

/-- PAPER. After Definition 41.1: a group acts absolutely irreducibly if and only if `V ⊗ ℂ` is an irreducible
representation (Burnside). -/
theorem absIrr_iff {G : Subgroup (GL ι ℚ)} : AbsIrr G ↔ Nonempty ι ∧ ∀ W : Submodule ℂ (ι → ℂ),
    (∀ g ∈ G, ∀ w ∈ W, g.val.map (↑) *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · refine fun hG => ⟨hG.pos, fun W hW => eq_bot_or_top_of_span (span_map_eq_top_iff.2 hG.span) ?_⟩
    rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact hW g hg
  · rintro ⟨pos, irreducible⟩
    refine ⟨pos, span_map_eq_top_iff.1 (top_le_iff.1 fun M _ => ?_)⟩
    let ρ : G →* Matrix ι ι ℂ := (Rat.castHom ℂ).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp G.subtype)
    obtain ⟨M', hM', e⟩ := exists_mem_span_mulVec_eq (ρ := ρ) (X := ⊤) (M := M) (fun _ _ _ => trivial)
      (fun W _ h => irreducible W fun g hg => h ⟨g, hg⟩) fun _ _ => trivial
    rw [← ext_iff_mulVec.2 fun x => e x trivial]
    refine Submodule.span_mono ?_ hM'
    rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g, g.2, rfl⟩, rfl⟩

/-- A group that acts absolutely irreducibly in dimension at least `2` is not abelian. -/
private theorem AbsIrr.exists_not_comm {G : Subgroup (GL ι ℚ)} (hG : AbsIrr G) (hn : 2 ≤ Fintype.card ι) :
    ∃ g ∈ G, ∃ h ∈ G, g * h ≠ h * g := by
  by_contra! comm
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card hn
  have span_le : Submodule.span ℚ (Units.val '' (G : Set (GL ι ℚ))) ≤ LinearMap.ker (entryLinearMap ℚ ℚ i j) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨c, scalar⟩ := hG.eq_smul_one (Y := g.val) fun h hh => congrArg Units.val (comm h hh g hg)
    simp [scalar, hij]
  simpa using span_le (x := single i j 1) (hG.span ▸ Submodule.mem_top)

variable {S : Matrix ι ι ℚ} {L X : Submodule ℤ (ι → ℚ)} {g h z : GL ι ℚ} {Y : Matrix ι ι ℚ}

/-! ## Part (a) -/

/-- `2𝔫 ⊆ 𝔮`, `𝔮𝔮 ⊆ 𝔮` and `𝔮³ ⊆ 2𝔫`. -/
private theorem isNil_qq (hXL : X ≤ L) : IsNil (nn L X) (qq L X) 3 := by
  have doubled : (2 : ℤ) • X ≤ (2 : ℤ) • L := Submodule.map_mono hXL
  have hq : qq L X * qq L X ≤ nn X ((2 : ℤ) • X) :=
    Submodule.mul_le.2 fun _ hY _ hY' => mul_mem_nn (nn_le_nn_smul _ _ _ hY.1) hY'.2
  refine ⟨inf_le_left, le_inf (Submodule.smul_le_self_of_tower _ _) ?_,
    le_inf ?_ (hq.trans (nn_mono le_rfl doubled)), by norm_num, ?_⟩
  · rw [smul_nn two_ne_zero]; exact nn_mono hXL doubled
  · exact (mul_le_mul' inf_le_left inf_le_left).trans (nn_mul_nn hXL)
  · rw [smul_nn two_ne_zero, pow_succ, sq]
    exact Submodule.mul_le.2 fun _ hY _ hY' => mul_mem_nn (hq hY) hY'.1

/-- `P = O(L; 𝔮)` for `Ω = ∅`. -/
private theorem coe_Tw (hXL : X ≤ L) : (Tw S L X : Set (GL ι ℚ)) = OrthQ S L [] (qq L X) := by
  ext h
  rw [SetLike.mem_coe, mem_Tw hXL, mem_OrthQ, OrthE_nil, ← mem_nn_iff_act, ← mem_nn_iff_act]; rfl

/-- PAPER. Proposition 41.2 (a). The last assertions are Proposition 35.3 (c). -/
theorem twostep_ring (hp : IsPair S X L) : TwRing S L X := by
  have nil := isNil_qq hp.le
  have setup : Setup S L X [] (qq L X) 2 := ⟨hp, ⟨3, rr_nil (L := L) (N := X) ▸ nil⟩, le_rfl⟩
  have Tw_eq : Tw S L X = orthQ setup.pair [] setup.mul_le := SetLike.coe_injective (coe_Tw hp.le)
  obtain ⟨finite, isPGroup, act_eq⟩ := Tw_eq ▸ setup.embedding.1
  exact ⟨nil, (mem_Tw hp.le).trans (and_congr_right' (and_congr mem_nn_iff_act mem_nn_iff_act).symm), finite,
    isPGroup, fun mem => act_eq _ ((coe_Tw hp.le).le mem)⟩

theorem TwRing.eq (h : TwRing S L X) : (Tw S L X : Set (GL ι ℚ)) = OrthQ S L [] (qq L X) :=
  Set.ext fun _ => h.mem.trans (by rw [mem_OrthQ, OrthE_nil, mem_Orth])

/-! ## Part (b), Step 1: squares and commutators -/

/-- The `Y` with `Y L ⊆ 2 L` and `Y X ⊆ 2 X`. -/
private def even (L X : Submodule ℤ (ι → ℚ)) : Submodule ℤ (Matrix ι ι ℚ) :=
  nn L ((2 : ℤ) • L) ⊓ nn X ((2 : ℤ) • X)

omit [DecidableEq ι] in
private theorem two_smul_mem (hY : Y ∈ nn L X) : (2 : ℤ) • Y ∈ nn L ((2 : ℤ) • X) :=
  smul_nn (L := L) (N := X) two_ne_zero ▸ Submodule.smul_mem_pointwise_smul _ _ _ hY

private theorem commutator_sub_one (g h : GL ι ℚ) :
    (g * h * g⁻¹ * h⁻¹).val - 1 = (g.val * h.val - h.val * g.val) * (g⁻¹ * h⁻¹).val := by
  simp [sub_mul, mul_assoc]

private theorem commutator_mem {G : Subgroup (GL ι ℚ)} (hg : g ∈ G) (hh : h ∈ G) : g * h * g⁻¹ * h⁻¹ ∈ G :=
  mul_mem (mul_mem (mul_mem hg hh) (inv_mem hg)) (inv_mem hh)

/-- `(g - 1) L ⊆ X` for `g ∈ P`. -/
private theorem sub_one_mem_nn (hg : g ∈ Tw S L X) : g.val - 1 ∈ nn L X := hg.2.1

section Pair

variable (hp : IsPair S X L)
include hp

/-- `(g - 1) X ⊆ 2 L` for `g ∈ P`. -/
private theorem sub_one_mem_nn_two (hg : g ∈ Tw S L X) : g.val - 1 ∈ nn X ((2 : ℤ) • L) :=
  mem_nn_iff_act.2 ((mem_Tw hp.le).1 hg).2.2

private theorem mem_nn_self (hg : g ∈ Tw S L X) : g.val ∈ nn X X := mem_nn_iff_act.2 ((twostep_ring hp).act_eq hg).le

/-- Step 1: `(g - 1)(h - 1)` maps `L` into `(g - 1) X ⊆ 2 L`, and `X` into `(g - 1)(2 L) ⊆ 2 X`. -/
private theorem mul_mem_even (hg : g ∈ Tw S L X) (hh : h ∈ Tw S L X) : (g.val - 1) * (h.val - 1) ∈ even L X :=
  ⟨mul_mem_nn (sub_one_mem_nn_two hp hg) (sub_one_mem_nn hh),
    mul_mem_nn (nn_le_nn_smul 2 L X (sub_one_mem_nn hg)) (sub_one_mem_nn_two hp hh)⟩

/-- Step 1, squares. -/
private theorem sq_mem_even (hg : g ∈ Tw S L X) : (g * g).val - 1 ∈ even L X := by
  have expand : (g * g).val - 1 = (g.val - 1) * (g.val - 1) + (2 : ℤ) • (g.val - 1) := by
    rw [Units.val_mul]
    noncomm_ring
  have maps_L : g.val - 1 ∈ nn L L := nn_mono le_rfl hp.le (sub_one_mem_nn hg)
  have maps_X : g.val - 1 ∈ nn X X := nn_mono hp.le le_rfl (sub_one_mem_nn hg)
  rw [expand]
  exact add_mem (mul_mem_even hp hg hg) ⟨two_smul_mem maps_L, two_smul_mem maps_X⟩

/-- Step 1, commutators. -/
private theorem commutator_mem_even (hg : g ∈ Tw S L X) (hh : h ∈ Tw S L X) :
    (g * h * g⁻¹ * h⁻¹).val - 1 ∈ even L X := by
  have expand : g.val * h.val - h.val * g.val = (g.val - 1) * (h.val - 1) - (h.val - 1) * (g.val - 1) := by
    noncomm_ring
  have diff_mem : g.val * h.val - h.val * g.val ∈ even L X :=
    expand ▸ sub_mem (mul_mem_even hp hg hh) (mul_mem_even hp hh hg)
  have inv_mem_Tw : g⁻¹ * h⁻¹ ∈ Tw S L X := mul_mem (inv_mem hg) (inv_mem hh)
  rw [commutator_sub_one]
  exact ⟨mul_mem_nn diff_mem.1 (mem_nn_of_mem_Orth inv_mem_Tw.1), mul_mem_nn diff_mem.2 (mem_nn_self hp inv_mem_Tw)⟩

/-- An element of `O(L; 2𝔫)` is `1 - 2p` with `p ∈ 𝔅(L, X)` (Theorem 33.2 (b)). -/
private theorem exists_proj (hz : z ∈ Orth S L) (hX : z.val - 1 ∈ nn L ((2 : ℤ) • X)) :
    ∃ p ∈ BB S L X, 1 - 2 • p = z.val :=
  hp.levelTwo.bijection.surjOn ⟨z, mem_OrthQ_two.2 ⟨hz, hX⟩, rfl⟩

/-- Step 1, last sentence. -/
private theorem exists_proj_even (hz : z ∈ Tw S L X) (he : z.val - 1 ∈ even L X) :
    ∃ p ∈ BB S L L, p ∈ nn X X ∧ 1 - 2 • p = z.val := by
  have self_pair : IsPair S L L := ⟨hp.posDef, hp.latL, hp.latL, le_rfl, hp.pos⟩
  obtain ⟨p, p_mem, z_eq⟩ := exists_proj self_pair hz.1 he.1
  obtain ⟨q, q_mem, two_q⟩ : z.val - 1 ∈ (2 : ℤ) • nn X X := smul_nn (L := X) (N := X) two_ne_zero ▸ he.2
  have two_smul_eq : (2 : ℤ) • p = (2 : ℤ) • -q := by
    rw [smul_neg, show (2 : ℤ) • q = z.val - 1 from two_q, ← z_eq]
    simp [two_smul]
  obtain rfl : p = -q := by linear_combination (norm := module) (1 / 2 : ℚ) • two_smul_eq
  exact ⟨_, p_mem, neg_mem q_mem, z_eq⟩

/-! ## Step 2: the commutators `h z h⁻¹ z⁻¹` -/

/-- Step 2: `h z - z h = -2 ((h - 1) p - p (h - 1))` maps `L` into `2 X`; so `h z h⁻¹ z⁻¹ ∈ O(L; 2𝔫)`. -/
private theorem commutator_sub_one_mem_nn (hz : z ∈ Tw S L X) (he : z.val - 1 ∈ even L X) (hh : h ∈ Tw S L X) :
    (h * z * h⁻¹ * z⁻¹).val - 1 ∈ nn L ((2 : ℤ) • X) := by
  obtain ⟨p, ⟨-, -, maps_L⟩, maps_X, z_eq⟩ := exists_proj_even hp hz he
  have expand : h.val * z.val - z.val * h.val = (2 : ℤ) • (p * (h.val - 1) - (h.val - 1) * p) := by
    rw [← z_eq]
    noncomm_ring
  have diff_mem : p * (h.val - 1) - (h.val - 1) * p ∈ nn L X :=
    sub_mem (mul_mem_nn maps_X (sub_one_mem_nn hh)) (mul_mem_nn (sub_one_mem_nn hh) maps_L)
  rw [commutator_sub_one, expand]
  exact mul_mem_nn (two_smul_mem diff_mem) (mem_nn_of_mem_Orth (mul_mem (inv_mem hh.1) (inv_mem hz.1)))

/-! ## Step 3: the group `O(L; 2𝔫)` -/

/-- Step 3: for the largest `p₀ ∈ 𝔅(L, X)`, `p₀ L` is the sum of the orthogonal summands of `L` that lie in `X`. -/
private theorem act_top {p₀ : Matrix ι ι ℚ} (h₀ : p₀ ∈ BB S L X) (top : ∀ p ∈ BB S L X, p₀ * p = p) :
    act p₀ L = sSup {P | S.bilin.IsSummand P L ∧ P ≤ X} := by
  refine le_antisymm (le_sSup (hp.levelTwo.summands.mapsTo h₀)) (sSup_le fun P hP => ?_)
  obtain ⟨p, p_mem, rfl⟩ := hp.levelTwo.summands.surjOn hP
  exact (act_le_act hp.nested h₀ p_mem).2 (top p p_mem)

/-- Step 3: every isometry that preserves `L` and `X` preserves `p₀ L`. -/
private theorem act_act_top_le {p₀ : Matrix ι ι ℚ} (h₀ : p₀ ∈ BB S L X) (top : ∀ p ∈ BB S L X, p₀ * p = p)
    (hg : g ∈ Orth S L) (hX : act g.val X = X) : act g.val (act p₀ L) ≤ act p₀ L := by
  rw [act_top hp h₀ top]
  refine Submodule.map_le_iff_le_comap.2 (sSup_le fun P ⟨summand, le_X⟩ => Submodule.map_le_iff_le_comap.1 ?_)
  exact le_sSup ⟨IsIsometry.isSummand hg summand, (Submodule.map_mono le_X).trans_eq hX⟩

/-- Step 3: as `P` acts irreducibly, `p₀ = 0` or `p₀ = 1`, and then `L = X`. -/
private theorem top_eq_zero_or_eq (hG : AbsIrr (Tw S L X)) {p₀ : Matrix ι ι ℚ} (h₀ : p₀ ∈ BB S L X)
    (top : ∀ p ∈ BB S L X, p₀ * p = p) : p₀ = 0 ∨ L = X := by
  have : L.IsLattice ℚ := hp.latL
  have invariant : ∀ g ∈ Tw S L X, ∀ w ∈ p₀.mulVecLin.range, g.val *ᵥ w ∈ p₀.mulVecLin.range := by
    rintro g hg _ ⟨w, rfl⟩
    have fixes : p₀ * (g.val * p₀) = g.val * p₀ := ext_of_lattice (L := L) fun y hy => by
      have image_mem : g.val *ᵥ p₀ *ᵥ y ∈ act p₀ L :=
        act_act_top_le hp h₀ top hg.1 ((twostep_ring hp).act_eq hg) (mulVec_mem_act (mulVec_mem_act hy))
      simpa only [mulVec_mulVec] using ((mem_act_iff hp.nested h₀).1 image_mem).2
    exact ⟨(g.val * p₀) *ᵥ w, by simpa using congrArg (· *ᵥ w) fixes⟩
  refine (hG.eq_bot_or_top invariant).imp (fun range_bot => ?_) fun range_top => ?_
  · exact toLin'.injective ((LinearMap.range_eq_bot.1 range_bot).trans (map_zero _).symm)
  · refine le_antisymm (fun y hy => ?_) hp.le
    obtain ⟨idem, -, maps⟩ := h₀
    obtain ⟨w, rfl⟩ : y ∈ p₀.mulVecLin.range := range_top ▸ Submodule.mem_top
    simpa [idem] using maps _ hy

end Pair

/-- Step 3: if `L = X`, then `P = O(L; 2𝔫)` is abelian. -/
private theorem mul_comm_of_mem_Tw_self (hp : IsPair S L L) (hg : g ∈ Tw S L L) (hh : h ∈ Tw S L L) :
    g * h = h * g := by
  obtain ⟨p, p_mem, g_eq⟩ := exists_proj hp hg.1 (sub_one_mem_nn_two hp hg)
  obtain ⟨q, q_mem, h_eq⟩ := exists_proj hp hh.1 (sub_one_mem_nn_two hp hh)
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, ← g_eq, ← h_eq, one_sub_mul_one_sub, one_sub_mul_one_sub,
    (hp.levelTwo.idems.comm p_mem q_mem).eq, add_comm]

/-- Step 3: `O(L; 2𝔫) = 1`. -/
private theorem eq_one_of_sub_one_mem_nn (hp : IsPair S X L) (hn : 2 ≤ Fintype.card ι) (hG : AbsIrr (Tw S L X))
    (hz : z ∈ Orth S L) (hX : z.val - 1 ∈ nn L ((2 : ℤ) • X)) : z = 1 := by
  obtain ⟨p₀, h₀, top⟩ := hp.levelTwo.idems.exists_top
  obtain rfl | rfl := top_eq_zero_or_eq hp hG h₀ top
  · obtain ⟨p, p_mem, z_eq⟩ := exists_proj hp hz hX
    obtain rfl : p = 0 := (top p p_mem).symm.trans (zero_mul p)
    exact Units.ext (by simpa using z_eq.symm)
  · obtain ⟨g, hg, h, hh, not_comm⟩ := hG.exists_not_comm hn
    exact absurd (mul_comm_of_mem_Tw_self hp hg hh) not_comm

/-! ## Step 4: the center and the order -/

/-- A scalar isometry is `±1`. -/
private theorem eq_or_of_smul_one (hS : S.PosDef) [Nonempty ι] (hz : z ∈ Orth S L) {c : ℚ} (hc : z.val = c • 1) :
    z = 1 ∨ z = -1 := by
  obtain ⟨i⟩ : Nonempty ι := inferInstance
  have entry_eq : c * c * S i i = S i i := by simpa [hc, mul_assoc] using congrFun₂ hz.form i i
  have sq_eq : c * c = 1 := (mul_left_eq_self₀.1 entry_eq).resolve_right hS.diag_pos.ne'
  rcases mul_self_eq_one_iff.1 sq_eq with rfl | rfl
  · exact .inl (Units.ext (by simpa using hc))
  · exact .inr (Units.ext (by simpa using hc))

/-- The form `Tr(Y^† Y')` on `End L_ℚ`. -/
private noncomputable def traceAdj (S : Matrix ι ι ℚ) : LinearMap.BilinForm ℚ (Matrix ι ι ℚ) :=
  LinearMap.mk₂ ℚ (fun Y Y' => (adj S Y * Y').trace) (fun _ _ _ => by simp [adj, mul_add, add_mul])
    (fun _ _ _ => by simp [adj]) (fun _ _ _ => by simp [mul_add]) fun _ _ _ => by simp

private theorem traceAdj_apply (Y Y' : Matrix ι ι ℚ) : traceAdj S Y Y' = (adj S Y * Y').trace := rfl

open scoped Kronecker in
/-- Step 4: the form `Tr(Y^† Y')` is positive definite: its Gram matrix on the entries is `(S⁻¹)ᵀ ⊗ S`. -/
private theorem traceAdj_pos (hS : S.PosDef) (hY : Y ≠ 0) : 0 < traceAdj S Y Y := by
  have real := (Matrix.posDef_map_ratCast_iff.2 hS.inv.transpose).kronecker (Matrix.posDef_map_ratCast_iff.2 hS)
  have gram : (S⁻¹ᵀ ⊗ₖ S).PosDef := Matrix.posDef_map_ratCast_iff.1 (by convert real; ext; simp)
  have pos := gram.dotProduct_mulVec_pos (vec_eq_zero_iff.not.2 hY)
  rwa [star_trivial, kronecker_mulVec_vec, vec_dotProduct_vec, transpose_transpose, ← mul_assoc, ← mul_assoc,
    trace_mul_comm, ← mul_assoc, ← mul_assoc] at pos

/-- Step 4: `Tr(g^† g') = Tr(g⁻¹ g')` for an isometry `g`. -/
private theorem traceAdj_eq (hS : S.PosDef) (hg : g ∈ Orth S L) : traceAdj S g.val h.val = (g⁻¹ * h).val.trace := by
  rw [traceAdj_apply, ← Units.inv_eq_of_mul_eq_one_left (Eight.adj_mul_self hS hg.form), Units.val_mul]

section Irreducible

variable (hp : IsPair S X L) (hn : 2 ≤ Fintype.card ι) (hG : AbsIrr (Tw S L X))
include hp hG

/-- Step 4: an element that commutes with `P` is a scalar, that is, `±1`. -/
private theorem eq_or_of_comm (hz : z ∈ Tw S L X) (comm : ∀ h ∈ Tw S L X, h * z = z * h) : z = 1 ∨ z = -1 := by
  have : Nonempty ι := hp.pos
  obtain ⟨c, scalar⟩ := hG.eq_smul_one (Y := z.val) fun h hh => congrArg Units.val (comm h hh)
  exact eq_or_of_smul_one hp.posDef hz.1 scalar

private theorem mem_center_Tw {z : Tw S L X} : z ∈ Subgroup.center (Tw S L X) ↔ z.1 = 1 ∨ z.1 = -1 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · exact fun comm => eq_or_of_comm hp hG z.2 fun h hh => congrArg Subtype.val (comm ⟨h, hh⟩)
  · rintro (sign | sign) g <;> exact Subtype.ext (by simp [sign])

include hn

private theorem eq_or_of_mem_even (hz : z ∈ Tw S L X) (he : z.val - 1 ∈ even L X) : z = 1 ∨ z = -1 := by
  refine eq_or_of_comm hp hG hz fun h hh => commutatorElement_eq_one_iff_mul_comm.1 ?_
  exact eq_one_of_sub_one_mem_nn hp hn hG (commutator_mem hh hz).1 (commutator_sub_one_mem_nn hp hz he hh)

/-- Squares in `P` are `±1`. -/
private theorem sq_eq_of_mem_Tw (hg : g ∈ Tw S L X) : g * g = 1 ∨ g * g = -1 :=
  eq_or_of_mem_even hp hn hG (mul_mem hg hg) (sq_mem_even hp hg)

/-- Commutators in `P` are `±1`. -/
private theorem mul_comm_of_mem_Tw (hg : g ∈ Tw S L X) (hh : h ∈ Tw S L X) : g * h = h * g ∨ g * h = -(h * g) := by
  simpa [mul_inv_eq_iff_eq_mul] using eq_or_of_mem_even hp hn hG (commutator_mem hg hh) (commutator_mem_even hp hg hh)

/-- As `P` is not abelian, `-1` is a commutator; so it lies in `P`. -/
private theorem neg_one_mem_Tw_of_absIrr : -1 ∈ Tw S L X := by
  obtain ⟨g, hg, h, hh, not_comm⟩ := hG.exists_not_comm hn
  have anticomm : g * h = -(h * g) := (mul_comm_of_mem_Tw hp hn hG hg hh).resolve_left not_comm
  simpa [anticomm] using mul_mem (mul_mem hg hh) (inv_mem (mul_mem hh hg))

private theorem map_center_Tw :
    ((Subgroup.center (Tw S L X)).map (Subgroup.subtype _) : Set (GL ι ℚ)) = {1, -1} := by
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact (mem_center_Tw hp hG).1 hz
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact ⟨⟨_, neg_one_mem_Tw_of_absIrr hp hn hG⟩, (mem_center_Tw hp hG).2 (.inr rfl), rfl⟩

private theorem card_center : Nat.card (Subgroup.center (Tw S L X)) = 2 := by
  obtain ⟨i⟩ := hp.pos
  have one_ne : (1 : GL ι ℚ) ≠ -1 := fun e => by
    have entry : (1 : ℚ) = -1 := by simpa using congrArg (·.val i i) e
    norm_num at entry
  rw [← Subgroup.card_map_of_injective (Subgroup.subtype_injective _), ← SetLike.coe_sort_coe,
    map_center_Tw hp hn hG, Nat.card_coe_set_eq, Set.ncard_pair one_ne]

private theorem isExtraspecial_Tw : IsExtraspecial 2 (Tw S L X) where
  finite := (twostep_ring hp).finite
  isPGroup := (twostep_ring hp).isPGroup
  card_center := card_center hp hn hG
  center_ne center_top := by
    obtain ⟨g, hg, h, hh, not_comm⟩ := hG.exists_not_comm hn
    have central : (⟨h, hh⟩ : Tw S L X) ∈ Subgroup.center _ := center_top ▸ Subgroup.mem_top _
    exact not_comm (congrArg Subtype.val (Subgroup.mem_center_iff.1 central ⟨g, hg⟩))
  commutator_le := by
    refine Subgroup.commutator_le.2 fun g _ h _ => (mem_center_Tw hp hG).2 ?_
    simpa [commutatorElement_def, mul_inv_eq_iff_eq_mul] using mul_comm_of_mem_Tw hp hn hG g.2 h.2
  pow_mem g := (mem_center_Tw hp hG).2 (by simpa [sq] using sq_eq_of_mem_Tw hp hn hG g.2)

/-- Step 4: if `g ∈ P` is not `±1`, then `h g h⁻¹ = -g` for some `h ∈ P`; hence `Tr g = 0`. -/
private theorem trace_eq_zero {g : Tw S L X} (hg : g ∉ Subgroup.center (Tw S L X)) : g.1.val.trace = 0 := by
  obtain ⟨h, not_comm⟩ := not_forall.1 (Subgroup.mem_center_iff.not.1 hg)
  have anticomm : h.1 * g.1 = -(g.1 * h.1) :=
    (mul_comm_of_mem_Tw hp hn hG h.2 g.2).resolve_left fun e => not_comm (Subtype.ext e)
  have conj_eq : h.1 * g.1 * h.1⁻¹ = -g.1 := by simp [anticomm]
  have trace_eq_neg : g.1.val.trace = -g.1.val.trace :=
    calc g.1.val.trace = (h.1 * g.1 * h.1⁻¹).val.trace := (trace_units_conj h.1 g.1.val).symm
      _ = -g.1.val.trace := by rw [conj_eq, Units.val_neg, trace_neg]
  linarith

/-- Step 4, end: the representatives of `P/{±1}` are orthogonal for `Tr(Y^† Y')` and span `End L_ℚ`; so `P` has
order `2n²`. -/
private theorem card_Tw : Nat.card (Tw S L X) = 2 * Fintype.card ι ^ 2 := by
  have : Finite (Tw S L X) := (twostep_ring hp).finite
  have : Nonempty ι := hp.pos
  let rep (q : Tw S L X ⧸ Subgroup.center (Tw S L X)) : Matrix ι ι ℚ := q.out.1.val
  have orth : (traceAdj S).iIsOrtho rep := fun q q' ne => by
    have not_central : q.out⁻¹ * q'.out ∉ Subgroup.center (Tw S L X) :=
      fun e => ne (by simpa using QuotientGroup.eq.2 e)
    exact (traceAdj_eq hp.posDef q.out.2.1).trans (trace_eq_zero hp hn hG not_central)
  have indep : LinearIndependent ℚ rep := LinearMap.BilinForm.linearIndependent_of_iIsOrtho orth
    fun q => (traceAdj_pos hp.posDef q.out.1.ne_zero).ne'
  have span : ⊤ ≤ Submodule.span ℚ (Set.range rep) := by
    rw [← hG.span, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨z, out_eq⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center (Tw S L X)) ⟨g, hg⟩
    have rep_mem : rep (⟨g, hg⟩ : Tw S L X) ∈ Submodule.span ℚ (Set.range rep) := Submodule.subset_span ⟨_, rfl⟩
    rcases (mem_center_Tw hp hG).1 z.2 with sign | sign <;> simpa [rep, out_eq, sign] using rep_mem
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center _), card_center hp hn hG,
    ← Module.finrank_eq_nat_card_basis (Module.Basis.mk indep span), Module.finrank_matrix]
  simp [sq, mul_comm]

omit hp hn hG in
/-- PAPER. Part (b) of Proposition 41.2. -/
theorem twostep_order (hp : IsPair S X L) (hn : 2 ≤ Fintype.card ι) (hG : AbsIrr (Tw S L X)) : TwOrder S L X :=
  ⟨isExtraspecial_Tw hp hn hG, card_Tw hp hn hG, neg_one_mem_Tw_of_absIrr hp hn hG, mem_center_Tw hp hG,
    fun hz hL hX => eq_or_of_mem_even hp hn hG hz ⟨mem_nn_iff_act.2 hL, mem_nn_iff_act.2 hX⟩⟩

/-- `P/{±1} ≅ 𝔽₂^t` with `t = 2 lg n` (proof of Theorem 41.3 (b)). -/
theorem quotient_center_Tw : ∃ t, 2 ^ t = Fintype.card ι ^ 2 ∧
    Nonempty (Tw S L X ⧸ Subgroup.center (Tw S L X) ≃* Multiplicative (Fin t → ZMod 2)) := by
  obtain ⟨extraspecial, card_eq, -⟩ := twostep_order hp hn hG
  have : Finite (Tw S L X) := extraspecial.finite
  have : IsMulCommutative (Tw S L X ⧸ Subgroup.center (Tw S L X)) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.2 extraspecial.commutator_le
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center _), extraspecial.card_center, mul_comm,
    mul_right_inj' two_ne_zero] at card_eq
  set Q := Tw S L X ⧸ Subgroup.center (Tw S L X)
  let _ : CommGroup Q := { (inferInstance : Group Q) with mul_comm := mul_comm' }
  let _ : Module (ZMod 2) (Additive Q) := AddCommGroup.zmodModule fun x => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective (x : Q)
    exact (QuotientGroup.eq_one_iff _).2 (extraspecial.pow_mem g)
  have card_pow : Nat.card Q = Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) (Additive Q) :=
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive Q)
  refine ⟨Module.finrank (ZMod 2) (Additive Q), by simpa [card_eq] using card_pow.symm, ⟨?_⟩⟩
  exact AddEquiv.toMultiplicativeRight (Module.finBasis (ZMod 2) (Additive Q)).equivFun.toAddEquiv

end Irreducible

end QL.Pair
