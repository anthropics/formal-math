/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.Hybrid.Haar
import QL.Prob.Measure.Kernel
import QL.Gauss.Family.Tilted
import QL.P04.Prelim.Lattice
import QL.P04.State.State
public import QL.Text.Alg.Ask.Task
public import QL.Algo.Draw.Lattice.Bits
import QL.Prob.Tail.Fractions
public import QL.P04.Printed.Family
import QL.P04.Prelim.Wishart
import QL.Num.Logs.Basic
import QL.Lattice.Reduce.Reduced
import QL.Prob.Pmf.Bits
public import QL.Text.Alg.Value.Det
public import QL.LinAlg.Gram.Reversed

/-! # Paper 4, Section 5.1 -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Euclid
open scoped MatrixOrder

/-! ## Tools for Section 5.1 -/

section
variable {κ : Type} [Fintype κ]

/-- The reversed dual basis. -/
theorem distSq_dual [DecidableEq κ] {N : Matrix κ κ ℝ} (hN : N.PosDef) {pos : κ → ℕ} (hp : pos.Injective) (a : κ) :
    distSq N⁻¹ {b | pos a < pos b} a = (distSq N {b | pos b < pos a} a)⁻¹ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin (Fintype.card κ) ≃ κ, ∀ i j, pos (σ i) < pos (σ j) ↔ i < j := by
    let := LinearOrder.lift' pos hp
    exact ⟨(monoEquivOfFin κ rfl).toEquiv, fun i j => (monoEquivOfFin κ rfl).lt_iff_lt⟩
  obtain ⟨i, rfl⟩ := σ.surjective a
  have hG := hN.submatrix σ.injective
  have h := gsSq_dual_rev hG.isSymm (gsSq_ne_zero hG) i.rev
  rw [gsSq_eq_distSq (hG.inv.submatrix Fin.rev_injective), gsSq_eq_distSq hG, Fin.rev_rev, inv_submatrix_equiv,
    submatrix_submatrix, distSq_block (σ.injective.comp Fin.rev_injective) hN.inv.posSemidef,
    distSq_block σ.injective hN.posSemidef, Function.comp_apply, Fin.rev_rev] at h
  convert h using 3 <;> ext b <;> obtain ⟨j, rfl⟩ := σ.surjective b
  · simp [hσ, Fin.rev_eq_iff, Fin.rev_lt_rev]
  · simp [hσ]

/-- The point of `𝒦` with the integer coordinates `p.1` and the last coordinate `p.2`. -/
private def point (p : (κ → ℤ) × ℝ) : κ ⊕ Unit → ℝ := Sum.elim (fun a => (p.1 a : ℝ)) fun _ => p.2

private theorem measurable_point : Measurable (point (κ := κ)) := .of_eval fun
  | .inl a => (Measurable.of_discrete (f := fun z : κ → ℤ => (z a : ℝ))).comp measurable_fst
  | .inr _ => measurable_snd

open Classical in
private theorem haar_last : haar (Set.range (Sum.inr : Unit → κ ⊕ Unit)) = (Measure.count.prod volume).map point := by
  have hc : MeasurableEmbedding ((↑) : ℤ → ℝ) := Int.isClosedEmbedding_coe_real.measurableEmbedding
  have := hc.sigmaFinite_map (μ := Measure.count)
  have i (s : Set (κ ⊕ Unit)) (a) :
      SigmaFinite (if a ∈ s then volume else (Measure.count : Measure ℤ).map ((↑) : ℤ → ℝ)) := by
    split <;> infer_instance
  have := i (Set.range Sum.inr)
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_point (.univ_pi hs), show point ⁻¹' Set.univ.pi s =
    (Set.univ.pi fun a => (↑) ⁻¹' s (.inl a)) ×ˢ s (.inr ()) by ext; simp [point, Unique.forall_iff], Measure.prod_prod,
      count_eq_pi, Measure.pi_pi]
  simp [Fintype.prod_sum_type, hc.map_apply]

variable [DecidableEq κ]

/-- PAPER. P04, after Definition 5.3, in coordinates: for `y ∼ D_(𝒦,√Ω)`, `y'` has the distribution `D_(𝒦',Ω')`, and
`y_k` is Gaussian, given `y'`. -/
theorem Par.dgauss_last {Ω : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ} (hΩ : Ω.PosDef) :
    dgauss (Set.range Sum.inr) Ω =
      ((dualLaw Ω.toBlocks₁₁ 0).toMeasure.prod (Common.realGaussian √(schurComplement Ω () ()))).map fun p =>
      Sum.elim (fun a => (p.1 a : ℝ)) fun _ => ((fun a => (p.1 a : ℝ)) ᵥ* regr Ω) () + p.2 := by
  have hA : Ω.toBlocks₁₁⁻¹.PosDef := (hΩ.submatrix Sum.inl_injective).inv
  have hD : 0 < schurComplement Ω () () := (posDef_schurComplement hΩ).diag_pos
  have hT : MeasurePreserving (fun p : (κ → ℤ) × ℝ => (p.1, ((fun a => (p.1 a : ℝ)) ᵥ* regr Ω) () + p.2))
      (Measure.count.prod volume) (Measure.count.prod volume) :=
    (MeasurePreserving.id _).skew_product (g := fun (z : κ → ℤ) t => ((fun a => (z a : ℝ)) ᵥ* regr Ω) () + t)
      (((Measurable.of_discrete (f := fun z : κ → ℤ => ((fun a => (z a : ℝ)) ᵥ* regr Ω) ())).comp measurable_fst).add
        measurable_snd) (.of_forall fun z => map_add_left_eq_self _ _)
  have hΦ := measurable_point.comp hT.measurable
  rw [dgauss, haar_last, ← hT.map_eq, Measure.map_map measurable_point hT.measurable,
    ← map_tilted_comp _ hΦ (measurable_exponent_right Ω), dualLaw, formLaw,
    toMeasure_gaussianLaw (gaussSummable_form hA 0), ← gaussianMeasure_real, gaussianMeasure_eq_tilted (sqrt_pos.2 hD),
    prod_tilted _ _ .of_discrete (by fun_prop)]
  congr 2 with p
  rw [Function.comp_apply, point, quad_inv_elim hΩ, mulVec_transpose, sq_sqrt hD.le]
  simp [quad_apply, inv_subsingleton, dotProduct, mulVec, div_eq_mul_inv, sq, mul_assoc, mul_comm, mul_add]

end

/-! ## Gram–Schmidt norms for the norm that an operator gives -/

namespace Printed

open Module
open scoped InnerProductSpace

section
variable {U κ : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable [Fintype κ] [DecidableEq κ] {N N' : U →L[ℝ] U} {d : κ → U}

/-- The distance in terms of the Gram matrix. -/
theorem gsNorm_eq (N : U →L[ℝ] U) (b : κ → U) (s : Set κ) (a : κ) :
    gsNorm N b s a = √(distSq (gramOp b N) s a) := by
  have value (u : κ → ℝ) : quad (gramOp b N) (Pi.single a 1 + u) =
      ⟪b a + ∑ c, u c • b c, N (b a + ∑ c, u c • b c)⟫_ℝ := by
    simp [quad_gramOp_sum, Operator.qf_eq, add_smul, Finset.sum_add_distrib, Pi.single_apply]
  refine congrArg (√·) (congrArg sInf (Set.ext fun x => ⟨fun ⟨u, e⟩ => ?_, fun ⟨u, e⟩ => ?_⟩))
  · obtain ⟨l, hl, el⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 u.2
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at el
    exact ⟨⟨l, (Finsupp.mem_supported' ..).1 hl⟩, (value l).trans (el ▸ e)⟩
  · refine ⟨⟨∑ c, u.1 c • b c, Submodule.sum_mem _ fun c _ => ?_⟩, (value u).symm.trans e⟩
    by_cases hc : c ∈ s
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, hc, rfl⟩)
    · simp [u.2 c hc]

/-- The distance for a norm that is at most `√c` times another norm. -/
theorem gsNorm_le_mul (hN : IsPosDef N) {c : ℝ} (hc : 0 < c) (h : N ≤ c • N') (b : κ → U) (s : Set κ) (a : κ) :
    gsNorm N b s a ≤ √c * gsNorm N' b s a := by
  have le : gramOp b N ≤ c • gramOp b N' := by
    rw [le_iff, ← map_smul, ← map_sub]
    exact posSemidef_gramOp (sub_nonneg.2 h) b
  rw [gsNorm_eq, gsNorm_eq, ← sqrt_mul hc.le]
  exact sqrt_le_sqrt (distSq_le_mul (posSemidef_gramOp hN.nonneg b) hc le s a)

variable [FiniteDimensional ℝ U] (b : Basis κ ℝ U) (dual : ∀ a c, ⟪b a, d c⟫_ℝ = if a = c then 1 else 0)
include dual

/-- The reversed dual basis has the inverse Gram–Schmidt norms (Section 2.1). -/
theorem gsNorm_dual (hN : IsPosDef N) {pos : κ → ℕ} (hp : pos.Injective) (a : κ) :
    gsNorm (Ring.inverse N) d {c | pos a < pos c} a = (gsNorm N b {c | pos c < pos a} a)⁻¹ := by
  rw [gsNorm_eq, gsNorm_eq, gramOp_dual b dual, distSq_dual ((posDef_gramOp b).2 hN) hp, sqrt_inv]

end

/-- The distance from a span is at most the distance from the span of fewer vectors; these lie in a subspace `W`, on
which the norm is given by the compression. -/
theorem gsNorm_le_compress {E ι κ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {V W : Submodule ℝ E} {A : V →L[ℝ] V} (hA : IsPosDef A)
    {d : ι → V} {e : κ → ι} (he : e.Injective) (mem : ∀ a, (d (e a)).1 ∈ W) {s : Set κ} {t : Set ι} (sub : e '' s ⊆ t)
    (a : κ) : gsNorm A d t (e a) ≤ gsNorm (compress W A) (fun c => tr V W (d (e c))) s a := by
  have same : proj V (Subtype.val ∘ d) = d := funext fun a => Subtype.ext (coe_proj (d a).2)
  have block := gramOp_compress (c := Subtype.val ∘ d) mem A
  have psd := posSemidef_gramOp hA.nonneg d
  rw [same] at block
  rw [gsNorm_eq, gsNorm_eq, show (fun c => tr V W (d (e c))) = proj W ((Subtype.val ∘ d) ∘ e) from rfl, block,
    distSq_block he psd]
  exact sqrt_le_sqrt (distSq_mono psd le_rfl sub _)

end Printed

/-! ## Section 5.1: estimation of acceptance probabilities -/

namespace Fam

variable {n r k : ℕ} {F : Fam n (Fin r)}

theorem mem_order {b} : b ∈ F.order k ↔ F.lev b < k := by simp [order]

theorem nodup_order : (F.order k).Nodup :=
  (List.perm_insertionSort ..).nodup_iff.2 ((List.nodup_finRange _).filter _)

theorem Valid.length_order_le (hF : F.Valid k) : (F.order k).length ≤ k * n + 1 :=
  nodup_order.length_le_card.trans hF.card_le

/-- The list `order` consists of the basis vectors of the blocks `i < k`, in the order of Lemma 5.2. -/
theorem Valid.order_spec (hF : F.Valid k) : ∃ σ : Fin (F.order k).length ≃ F.Lower k,
    (∀ l, (σ l : Fin r) = (F.order k).get l) ∧ ∀ l l', F.Precedes (σ l) (σ l') ↔ l < l' := by
  let rel (a b : Fin r) := F.lev a < F.lev b ∨ F.lev a = F.lev b ∧ F.pos b ≤ F.pos a
  have : Std.Total rel := ⟨fun a b => by simp only [rel]; omega⟩
  have : IsTrans _ rel := ⟨fun a b c => by simp only [rel]; omega⟩
  have sorted : (F.order k).Pairwise rel := List.pairwise_insertionSort ..
  have precedes {l l'} (lt : l < l') : F.Precedes ((F.order k).get l) ((F.order k).get l') := by
    have weakly : rel _ _ := List.pairwise_iff_get.1 sorted l l' lt
    have differ : (F.order k).get l ≠ (F.order k).get l' := mt nodup_order.get_inj_iff.1 lt.ne
    by_contra other
    simp only [rel, Precedes] at weakly other
    exact differ (hF.inj _ _ (by omega) (by omega))
  have asymm {a b} (before : F.Precedes a b) : ¬F.Precedes b a := by
    simp only [Precedes] at before ⊢
    omega
  refine ⟨(nodup_order.getEquiv _).trans (.subtypeEquivRight fun _ => mem_order), fun _ => rfl,
    fun l l' => ⟨fun before => ?_, precedes⟩⟩
  obtain lt | rfl | gt := lt_trichotomy l l'
  exacts [lt, absurd before (asymm before), absurd (precedes gt) (asymm before)]

/-- The basis vectors: those of the blocks `i < k` in the order of Lemma 5.2, then the one of block `k`. -/
theorem Valid.bijective_order (hF : F.Valid k) {t} (ht : F.lev t = k) :
    (Sum.elim (F.order k).get fun _ : Unit => t).Bijective := by
  have lower (l) : (F.order k).get l ≠ t := fun e => (mem_order.1 (e ▸ List.get_mem _ l)).ne ht
  refine ⟨(List.nodup_iff_injective_get.1 nodup_order).sumElim (Function.injective_of_subsingleton _)
    fun l _ => lower l, fun b => ?_⟩
  rcases (hF.lev_le b).lt_or_eq with hb | hb
  · obtain ⟨l, e⟩ := List.get_of_mem (mem_order.2 hb)
    exact ⟨.inl l, e⟩
  · exact ⟨.inr (), hF.top _ _ ht hb⟩

variable {Ω : Matrix (Fin r) (Fin r) ℝ}

theorem posDef_lowerInv (hΩ : Ω.PosDef) : (F.lowerInv k Ω).PosDef :=
  (hΩ.submatrix (List.nodup_iff_injective_get.1 nodup_order)).inv

/-- In this numbering: the squared width and the mean of `y_k`, given `y'`. -/
theorem Valid.last_given (hF : F.Valid k) {t} (ht : F.lev t = k) (hΩ : Ω.PosDef) :
    let σ := Equiv.ofBijective _ (hF.bijective_order ht)
    schurComplement (Ω.submatrix σ σ) () () = (Ω⁻¹ t t)⁻¹ ∧
      ∀ y, (y ᵥ* regr (Ω.submatrix σ σ)) () = (fun l => Ω t ((F.order k).get l)) ⬝ᵥ F.lowerInv k Ω *ᵥ y := by
  intro σ
  refine ⟨?_, fun y => ?_⟩
  · rw [← sch_eq_schurComplement hΩ, sch_apply_self]
    rfl
  · have row (l) : (Ω.submatrix σ σ).toBlocks₁₂ l () = Ω t ((F.order k).get l) := hΩ.posSemidef.isSymm.apply _ _
    rw [regr, ← vecMul_vecMul, show (Ω.submatrix σ σ).toBlocks₁₁⁻¹ = F.lowerInv k Ω from rfl,
      ← mulVec_transpose (F.lowerInv k Ω), (posDef_lowerInv hΩ).posSemidef.isSymm.eq]
    simp [vecMul, dotProduct, row, mul_comm]

end Fam

/-- P04, proof of Lemma 5.2: `e_k ≥ 2^(n/2-1)/(6 √(kn))`. -/
theorem Par.Ok.le_e_top {P : Par} (hP : P.Ok) : 2 ^ (P.n / 2 : ℝ) / 2 / (6 * √(P.k * P.n)) ≤ P.e P.k := by
  obtain ⟨-, ⟨-, s_lt⟩, ⟨lt_ah, -⟩, -⟩ := @powers P
  rw [show (P.e P.k : ℝ) = P.ah * P.q / P.s by simp [e]]
  grw [hP.modulus, ← s_lt, ← lt_ah]
  exact le_of_eq (by ring)

/-- P04, Appendix A.2: `e_k ≥ 2`, by the proof of Lemma 5.2. -/
theorem Par.Ok.two_le_e {P : Par} (hP : P.Ok) : (2 : ℝ) ≤ P.e P.k :=
  le_trans (by logs [hP.k_le, hP.lg_le, hP.pow_le_n]) hP.le_e_top

/-- The numbers in the proof of Lemma 5.2. -/
private theorem Par.Ok.low_le {P : Par} (hP : P.Ok) {i : ℕ} (hi : i < P.k) :
    √(2 * π / P.n) / P.low i ≤ 2 ^ (-(P.n : ℝ) / 8) := by
  have widths : (P.e P.k : ℝ) ≤ P.e i * P.γ := by
    have := P.e_top_le hi.le
    rw [γi, ite_eq_right hi.not_ge] at this
    exact_mod_cast this
  calc _ ≤ √(2 * π / P.n) * 2 ^ (P.n / 4 + 1 : ℝ) / P.e P.k := by logs [low]
    _ ≤ 24 * √(2 * π * P.k) * 2 ^ (-(P.n : ℝ) / 4) := by logs [hP.le_e_top]
    _ ≤ _ := by logs [hP.k_le, hP.lg_le, hP.pow_le_n]

namespace Printed

open scoped InnerProductSpace

variable {P : Par} {L : ℕ → Submodule ℤ (Amb P.k P.n)} {H : Space L →L[ℝ] Space L}
  {B : Matrix (Fin P.n) (Fin P.n) ℝ} {ι : Type} [Fintype ι] [DecidableEq ι] {F : Fam P.n ι}

/-- PAPER. P04 Lemma 5.2; `F` consists of the given bases. -/
theorem sampling (hP : P.Ok) (h : Bases B L F) (hH : IsPosDef H)
    (adm : ∀ i < P.k, Admissible H i (fun a : F.At i => F.pos a) (level B L F i)) {Ω : Space L →L[ℝ] Space L}
    (hΩ : IsPosDef Ω) (large : ∀ i < P.k, (P.n / (2 * π)) • schur (linearSpan (L i)) H ≤ schur (linearSpan (L i)) Ω)
    {d : F.Lower P.k → Lower L} (hd : Duals B d) (a : F.Lower P.k) :
    gsNorm (Ring.inverse (compress (Lower L) Ω)) d {c | F.Precedes c a} a ≤ 2 ^ (-(P.n : ℝ) / 8) := by
  have hc : 0 < P.n / (2 * π) := by positivity
  let e : F.At (F.lev a) → F.Lower P.k := fun c => ⟨c, c.2.trans_lt a.2⟩
  have he : e.Injective := fun b c h => Subtype.ext (congrArg (Subtype.val : F.Lower P.k → ι) h)
  have lower : Lower L ≤ Space L := space_update_le bot_le
  have block : linearSpan (L (F.lev a)) ≤ Lower L := Function.update_of_ne a.2.ne ⊥ L ▸ le_space (F.lev a)
  have mem (c) : (d (e c)).1 ∈ linearSpan (L (F.lev a)) := c.2 ▸ hd.mem (e c)
  have hΩ' := hΩ.compress lower
  have hN := hH.schur (le_space (F.lev a))
  have schur_le : (P.n / (2 * π)) • schur (linearSpan (L (F.lev a))) H ≤ schur _ (compress (Lower L) Ω) :=
    (large _ a.2).trans (schur_le_compress block lower hΩ)
  have norm_le : compress (linearSpan (L (F.lev a))) (Ring.inverse (compress (Lower L) Ω)) ≤
      (2 * π / P.n) • Ring.inverse (schur (linearSpan (L (F.lev a))) H) := by
    have := (hN.smul hc).inv_anti schur_le
    rwa [Operator.inv_smul hN.isUnit hc.ne', inv_div, schur,
      Operator.IsPositiveDefinite.inv_inv (IsPosDef.compress hΩ'.inv block)] at this
  obtain ⟨b, eb⟩ := h.frames_lists (F.lists_val (F.lev a))
  have dual (c c') : ⟪b c, tr _ _ (d (e c'))⟫_ℝ = if c = c' then 1 else 0 := by
    rw [eb, inner_proj, coe_tr (mem c')]
    exact (hd.dual (e c) (e c')).trans (if_congr he.eq_iff rfl rfl)
  have order : (fun c : F.At (F.lev a) => F.pos c).Injective :=
    fun c c' same => Subtype.ext (h.inj _ _ (c.2.trans c'.2.symm) same)
  have low_pos : 0 < P.low (F.lev a) := by unfold Par.low; positivity
  calc _ ≤ gsNorm (compress _ (Ring.inverse (compress (Lower L) Ω))) (fun c => tr _ _ (d (e c)))
        {c | F.pos a < F.pos c} ⟨a, rfl⟩ :=
        gsNorm_le_compress hΩ'.inv he mem (by rintro _ ⟨c, hc, rfl⟩; exact .inr ⟨c.2, hc⟩) _
    _ ≤ √(2 * π / P.n) * (gsNorm (schur _ H) b {c | F.pos c < F.pos a} ⟨a, rfl⟩)⁻¹ := by
        rw [← gsNorm_dual b dual hN order ⟨a, rfl⟩]
        exact gsNorm_le_mul (IsPosDef.compress hΩ'.inv block) (by positivity) norm_le ..
    _ ≤ √(2 * π / P.n) / P.low (F.lev a) := by
        rw [div_eq_mul_inv _ (P.low _), eb]
        gcongr
        exact adm _ a.2 ⟨a, rfl⟩
    _ ≤ _ := hP.low_le a.2

/-- PAPER. P04 Appendix A.2: Definition 5.1 in coordinates. -/
theorem Bases.admissible_iff (h : Bases B L F) {G} (gram : IsGram B H F G) (i : ℕ) :
    Admissible H i (fun a : F.At i => F.pos a) (level B L F i) ↔ P.AdmAt F G i := by
  obtain rfl := isGram_iff.1 gram
  simp only [Admissible, gsNorm_eq, h.gramOp_schur (F.lists_val i)]
  rfl

/-- PAPER. P04, in Lemma 5.2: the dual bases exist. -/
theorem Bases.exists_duals (h : Bases B L F) : ∃ d : F.Lower P.k → Lower L, Duals B d := by
  choose b eb using fun i => h.frames_lists (F.lists_val i)
  have nd (i) : (innerₗ (linearSpan (L i))).Nondegenerate :=
    ⟨fun x hx => inner_self_eq_zero.1 (hx x), fun x hx => inner_self_eq_zero.1 (hx x)⟩
  let d (i) := LinearMap.BilinForm.dualBasis (innerₗ (linearSpan (L i))) (nd i) (b i)
  have block (a : F.Lower P.k) : linearSpan (L (F.lev a)) ≤ Lower L :=
    Function.update_of_ne a.2.ne ⊥ L ▸ le_space (F.lev a)
  refine ⟨fun a => ⟨_, block a (d _ ⟨a, rfl⟩).2⟩, fun a => (d _ ⟨a, rfl⟩).2, fun a c => ?_⟩
  rw [← inner_proj (V := linearSpan (L (F.lev c))) _ _ (d _ ⟨c, rfl⟩)]
  by_cases same : F.lev a = F.lev c
  · refine (congrArg (⟪·, _⟫_ℝ) (congrFun (eb _) ⟨a, same⟩).symm).trans ((real_inner_comm ..).trans ?_)
    refine (LinearMap.BilinForm.apply_dualBasis_left (nd _) (b _) _ _).trans (if_congr ?_ rfl rfl)
    simp [Subtype.ext_iff]
  · rw [h.proj_eq_zero le_rfl same, inner_zero_left, ite_eq_right fun e : a = c => same (e ▸ rfl)]

end Printed

namespace Par

variable {P : Par} {O : Oracle P.Query} {ι : Type} [Fintype ι] [DecidableEq ι] {F : Fam P.n ι} {H Ω : Matrix ι ι ℝ}

open Printed in
/-- Lemma 5.2 in the coordinates of Appendix A.2: in the values of `y` on the bases, the dual bases are the standard
basis. -/
theorem lem_sampling (hP : P.Ok) (hF : F.Valid P.k) (hH : H.PosDef) (ha : P.Adm F H) (hΩ : P.Kept F H Ω)
    (a : F.Lower P.k) :
    √(distSq (Ω.submatrix (Subtype.val : F.Lower P.k → ι) Subtype.val)⁻¹ {b | F.Precedes b a} a) ≤
      2 ^ (-(P.n : ℝ) / 8) := by
  obtain ⟨L, h⟩ : ∃ L, Bases 1 L F := ⟨_, hF.bases (by simp)⟩
  obtain ⟨b, eb⟩ := h.frames
  obtain ⟨H, rfl⟩ := h.frames.surjective H
  obtain ⟨Ω, rfl⟩ := h.frames.surjective Ω
  have lower : Bases 1 (Function.update L P.k ⊥) (F.comap (Subtype.val : F.Lower P.k → ι)) :=
    h.comap_bot Subtype.val_injective fun c => by simpa using (h.lev_le c).lt_iff_ne
  obtain ⟨b', eb'⟩ := lower.frames
  obtain ⟨d, hd⟩ := h.exists_duals
  have pd := h.frames.posDef_iff.1 hΩ.1
  have large (i) (hi : i < P.k) :
      (P.n / (2 * π)) • Printed.schur (linearSpan (L i)) H ≤ Printed.schur (linearSpan (L i)) Ω := by
    rw [← (h.frames_lists (F.lists_val i)).le_iff, map_smul, h.gramOp_schur (F.lists_val i),
      h.gramOp_schur (F.lists_val i)]
    exact hΩ.2 i hi
  have printed := sampling hP h (h.frames.posDef_iff.1 hH)
    (fun i hi => (h.admissible_iff (isGram_iff.2 rfl) i).2 (ha i hi)) pd large hd a
  rwa [gsNorm_eq, gramOp_dual b' (fun c c' => by rw [eb', inner_proj]; exact hd.dual c c'), eb',
    lower.gramOp_compress] at printed

/-- PAPER. P04, after Definition 5.3: Lemma 5.2 for the matrix `Ω'⁻¹` to which the sampler is applied. -/
theorem sqrt_gsSq_lowerInv_le {r : ℕ} {F : Fam P.n (Fin r)} {H Ω : Matrix (Fin r) (Fin r) ℝ} (hP : P.Ok)
    (hF : F.Valid P.k) (hH : H.PosDef) (ha : P.Adm F H) (hΩ : P.Kept F H Ω) (l) :
    √(gsSq (F.lowerInv P.k Ω) l) ≤ 2 ^ (-(P.n : ℝ) / 8) := by
  obtain ⟨σ, hσ, order⟩ := hF.order_spec
  have hΩ' : (Ω.submatrix (Subtype.val : F.Lower P.k → _) Subtype.val).PosDef := hΩ.1.submatrix Subtype.val_injective
  have listed : F.lowerInv P.k Ω = (Ω.submatrix Subtype.val Subtype.val)⁻¹.submatrix σ σ := by
    rw [← inv_submatrix_equiv, submatrix_submatrix, Fam.lowerInv, ← funext hσ]
    rfl
  have before : σ '' Set.Iio l = {b : F.Lower P.k | F.Precedes b (σ l)} := by
    ext b
    obtain ⟨b, rfl⟩ := σ.surjective b
    simp [order]
  rw [gsSq_eq_distSq (Fam.posDef_lowerInv hΩ.1), listed, distSq_block σ.injective hΩ'.inv.posSemidef, before]
  exact lem_sampling hP hF hH ha hΩ (σ l)

theorem Ok.mul_exp_le (hP : P.Ok) : P.k * exp (-P.n / 2) ≤ P.eps / 8 := by
  have : (1 : ℝ) ≤ P.ms := by exact_mod_cast ms_pos
  grw [hP.exp_le, hP.k_le, ← this, eps_real]
  exact le_of_eq (by field_simp)

/-- PAPER. P04, after Definition 5.3: `Ω` is rejected with probability at most `k e^(-n/2) ≤ ε`. -/
theorem rejected_le (hP : P.Ok) (hF : F.Valid P.k) (hH : H.PosDef) :
    (wishartLaw P.R H).real {Ω | P.Kept F H Ω}ᶜ ≤ P.k * exp (-P.n / 2) ∧ P.k * exp (-P.n / 2) ≤ P.eps := by
  let small (i : ℕ) := {Ω | ¬(P.n / (2 * π)) • sch (Subtype.val : F.At i → ι) H ≤ sch Subtype.val Ω}
  have each (i) : (wishartLaw P.R H).real (small i) ≤ exp (-P.n / 2) :=
    res_lower hF.card_le hH Subtype.val_injective (hF.card_at (one_le_two.trans P.two_le_n) i)
  have cover : {Ω | P.Kept F H Ω}ᶜ ≤ᵐ[wishartLaw P.R H] ⋃ i ∈ Finset.range P.k, small i := by
    filter_upwards [ae_posDef hF hH] with Ω pos rejected
    by_contra large
    exact rejected ⟨pos, by simpa [small] using large⟩
  refine ⟨?_, hP.mul_exp_le.trans (div_le_self (by positivity) (by norm_num))⟩
  calc _ ≤ (wishartLaw P.R H).real (⋃ i ∈ Finset.range P.k, small i) :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae cover)
    _ ≤ ∑ i ∈ Finset.range P.k, (wishartLaw P.R H).real (small i) := measureReal_biUnion_finset_le ..
    _ ≤ _ := (Finset.sum_le_card_nsmul _ _ _ fun i _ => each i).trans_eq (by simp)

/-- A repetition counts as accepted with probability `a_j(𝚲, H)`, up to `ε`. -/
theorem repetition_near (hP : P.Ok) (hF : F.Valid P.k) (hH : H.PosDef) :
    |P.repetition O F H (hybrid P.k P.q F) - P.accept O F H| ≤ P.eps := by
  have hK : MeasurableSet {Ω | P.Kept F H Ω} := by
    simp only [Kept, Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_posDef measurable_id).inter
      (.iInter fun i => .iInter fun _ => measurableSet_loewner measurable_const (by fun_prop))
  have hm := acc_hybrid_mem (O := O) F
  have hi : Integrable _ (wishartLaw P.R H) := .of_mem_Icc 0 1 (measurable_acc_hybrid F).aemeasurable (.of_forall hm)
  obtain ⟨rejected, small⟩ := rejected_le hP hF hH
  rw [repetition, accept, ← integral_add_compl hK hi,
    ← integral_indicator hK, abs_sub_comm]
  refine le_trans (le_of_eq (congrArg _ (add_sub_cancel_left ..))) (le_trans ?_ (rejected.trans small))
  simpa using norm_setIntegral_le_of_norm_le_const_ae (C := 1) (measure_lt_top _ _)
    (.of_forall fun Ω => (norm_of_nonneg (hm Ω).1).trans_le (hm Ω).2)

/-- Hoeffding's inequality for the estimate. -/
theorem fraction_near {x a : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (h : |x - a| ≤ P.eps) :
    (fraction (2 ^ (3 * P.lg)) x).prob {y | ¬|y - a| ≤ 2 * P.eps} ≤ 2 * exp (-2 / P.eps) := by
  have hε : (0 : ℝ) < P.eps := by exact_mod_cast eps_pos
  have H := (PMF.bernoulliReal x).pr_samples_fraction_far (2 ^ (3 * P.lg)) hε.le
  rw [PMF.pr_bernoulliReal hx] at H
  rw [fraction, PMF.pr_map]
  refine le_trans (PMF.pr_mono _ fun l far => ?_) (H.trans_eq ?_)
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le, Rat.cast_div, Rat.cast_natCast] at far ⊢
    linarith [abs_sub_le (l.count true / (2 ^ (3 * P.lg) : ℕ) : ℝ) x a]
  · rw [eps_real]
    congr 2
    push_cast
    field_simp
    ring

theorem two_mul_exp_le : 2 * exp (-2 / P.eps) ≤ ((P.eps ^ 2 : ℚ) : ℝ) :=
  calc _ ≤ 2 * ((2 / P.eps : ℝ) ^ 2 / Nat.factorial 2)⁻¹ := by
        grw [neg_div, exp_neg, ← pow_div_factorial_le_exp _ (by positivity) 2]
    _ = _ := by
        push_cast
        field_simp
        norm_num

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ]

/-- What the algorithms need of the estimates: (5.1), with `2 e^(-2/ε) ≤ ε²`. -/
@[expose] noncomputable def estTask (P : Par) (O : Oracle P.Query) : Task (estSig 𝕜 P.n) where
  Valid := P.Estimable
  Ok _ a := 0 ≤ a ∧ a ≤ 1
  Good x a := |a - P.accept O x.F (re x.H)| ≤ 2 * P.eps
  eps _ := P.eps ^ 2

end Par

/-! ## Example 4.3, second part, and the hypothesis of Fact 2.2 -/

/-- PAPER. P04 Example 4.3, second part: `k = 1`, `Ω = S_X (A ⊕ Ω♭) S_Xᵀ`, in coordinates. The distribution of
`(y₀, y₁)`, the samples in `a^G(x)` and those in `a^U(x)`. -/
theorem exa_top_one {n q : ℕ} [NeZero q] {Ω : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hΩ : Ω.PosDef) :
    dgauss (Set.range Sum.inr) Ω =
      ((dualLaw Ω.toBlocks₁₁ 0).toMeasure.prod (Common.realGaussian √(schurComplement Ω () ()))).map
      (fun p =>
      Sum.elim (fun a => (p.1 a : ℝ)) fun _ => ((fun a => (p.1 a : ℝ)) ᵥ* regr Ω) () + p.2) ∧
    hybrid 1 q (Fam.cons 0 (1 : Matrix (Fin n) (Fin n) ℤ) ⟨fun _ : Unit => 1, fun _ => 0, fun _ => 0⟩) Ω =
      (dgauss (Set.range Sum.inr) Ω).map
        (fun y => (fun p : Fin 1 × Fin n => ((round (y (.inl p.2)) : ℤ) : ZMod q), (y (.inr ()) : AddCircle (q : ℝ)))) ∧
    topHybrid 1 n q (Ω.toBlocks₂₂ () ()) = (uniformOn Set.univ).prod
      ((Common.realGaussian √(((regr Ω)ᵀ * Ω.toBlocks₁₁ * regr Ω + schurComplement Ω) () ())).map (↑)) := by
  refine ⟨Par.dgauss_last hΩ, ?_, (topHybrid_eq (hΩ.diag_pos (i := .inr ()))).trans ?_⟩
  · refine (hybrid_eq ..).trans (.trans ?_ (Measure.bind_dirac_eq_map _ (.prodMk (.of_eval fun p =>
      (Measurable.of_discrete (f :=
        ((↑) : ℤ → ZMod q))).comp (Real.measurable_round.comp (measurable_pi_apply (Sum.inl p.2))))
        (AddCircle.measurable_mk'.comp (measurable_pi_apply (Sum.inr ()))))))
    congr 1
    · congr 1
      ext (a | a) <;> simp [Fam.cons]
    funext y
    have e : Finset.univ.filter ((Fam.cons 0 (1 : Matrix (Fin n) (Fin n) ℤ)
        ⟨fun _ : Unit => 1, fun _ => 0, fun _ => 0⟩).lev · = 1) = {.inr ()} := by
      ext (a | a) <;> rw [Finset.mem_filter] <;> simp [Fam.cons]
    rw [Fam.given, Fam.last, ite_eq_left ⟨.inr (), rfl⟩, e, Finset.sum_singleton,
      show Fam.blocks 1 q _ y =
      {fun p : Fin 1 × Fin n => ((round (y (.inl p.2)) : ℤ) : ZMod q)} from ?_, ← Measure.dirac_prod_dirac]
    · rw [uniformOn_singleton_eq]
    · ext a
      have h (b r) :
          (Fam.cons 0 (1 : Matrix (Fin n) (Fin n) ℤ) ⟨fun _ : Unit => 1, fun _ => 0, fun _ => 0⟩).u (.inl b) r =
        if b = r then 1 else 0 := rfl
      simp only [Fam.blocks, Set.mem_ofPred_eq, Sum.forall, h]
      simp [Fam.cons, funext_iff, Fin.forall_fin_one]
  have := congrArg toBlocks₂₂ ((ldl hΩ).1.trans (shear_conj ..))
  rw [toBlocks_fromBlocks₂₂] at this
  rw [add_comm, ← this]
  rfl

/-- PAPER. P04 Example 4.3, second part: after re-randomization, the samples in `a^G(x)` are the pairs
`(y₀ mod qK, ⟨X + v, y₀⟩ + noise mod q)` of Section 1.2, with one uniform `v ∈ Λ/qΛ`. The vector `y₀` is given by its
values on the basis of `Λ`, and `v` by its coordinates in `{0, …, q - 1}`. -/
theorem exa_top_rerand {m n q : ℕ} [NeZero q] {Ω : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ} (hΩ : Ω.PosDef) :
    rerand (Measure.pi fun _ : Fin m =>
      hybrid 1 q (Fam.cons 0 (1 : Matrix (Fin n) (Fin n) ℤ) ⟨fun _ : Unit => 1, fun _ => 0, fun _ => 0⟩) Ω) =
    ((Measure.pi fun _ : Fin m =>
      (dualLaw Ω.toBlocks₁₁ 0).toMeasure.prod (Common.realGaussian √(schurComplement Ω () ()))).prod
      (uniformOn (Set.univ : Set (Fin 1 × Fin n → ZMod q)))).map fun x l =>
        (fun p => ((x.1 l).1 p.2 : ZMod q),
          (((fun a => regr Ω a () + (x.2 (0, a)).val) ⬝ᵥ (fun a => ((x.1 l).1 a : ℝ)) + (x.1 l).2 : ℝ) :
            AddCircle (q : ℝ))) := by
  obtain ⟨law, samples, -⟩ := exa_top_one (q := q) hΩ
  let sample (y : (Fin n → ℤ) × ℝ) : Sample 1 n q :=
    (fun p => (y.1 p.2 : ZMod q), (((fun a => (y.1 a : ℝ)) ᵥ* regr Ω) () + y.2 : ℝ))
  have lattice {β : Type} [MeasurableSpace β] (g : (Fin n → ℤ) → β) : Measurable fun y : (Fin n → ℤ) × ℝ => g y.1 :=
    (Measurable.of_discrete (f := g)).comp measurable_fst
  have measurable_sample : Measurable sample := (lattice fun z (p : Fin 1 × Fin n) => (z p.2 : ZMod q)).prodMk
    (AddCircle.measurable_mk'.comp ((lattice fun z => ((fun a => (z a : ℝ)) ᵥ* regr Ω) ()).add measurable_snd))
  have one : hybrid 1 q (Fam.cons 0 (1 : Matrix (Fin n) (Fin n) ℤ) ⟨fun _ : Unit => 1, fun _ => 0, fun _ => 0⟩) Ω =
      ((dualLaw Ω.toBlocks₁₁ 0).toMeasure.prod (Common.realGaussian √(schurComplement Ω () ()))).map sample := by
    rw [samples, law, Measure.map_map]
    · congr 1 with y : 1
      simp [sample]
    · exact .prodMk (.of_eval fun p => (Measurable.of_discrete (f := ((↑) : ℤ → ZMod q))).comp
        (Real.measurable_round.comp (measurable_pi_apply _))) (AddCircle.measurable_mk'.comp (measurable_pi_apply _))
    · exact .of_eval fun
        | .inl a => lattice fun z => (z a : ℝ)
        | .inr _ => (lattice fun z => ((fun a => (z a : ℝ)) ᵥ* regr Ω) ()).add measurable_snd
  have added (z : Fin n → ℤ) (v : Fin 1 × Fin n → ZMod q) : incl ((fun p => (z p.2 : ZMod q)) ⬝ᵥ v) =
      (((fun a => ((v (0, a)).val : ℝ)) ⬝ᵥ fun a => (z a : ℝ) : ℝ) : AddCircle (q : ℝ)) := by
    have := incl_intCast (q := q) ((fun a => ((v (0, a)).val : ℤ)) ⬝ᵥ z)
    simpa [dotProduct, Fintype.sum_prod_type, mul_comm] using this
  rw [one, ← Measure.pi_map_pi fun _ => measurable_sample.aemeasurable, rerand_one,
    Measure.map_map_prod_left _ _ (by fun_prop) (by fun_prop)]
  congr 1 with x l : 2
  refine Prod.ext rfl ?_
  simp only [sample, added, ← AddCircle.coe_add]
  congr 1
  simp [vecMul, dotProduct, add_mul, Finset.sum_add_distrib, mul_comm]
  ring

/-- PAPER. P04, after Definition 5.3: the hypothesis of Fact 2.2 holds for the basis of Lemma 5.2, whose rank is at most
`kn` and whose Gram-Schmidt norms are at most `2^(-n/8)`, because `ln(2kn + 4) ≤ 2^(n/4)`. -/
theorem Par.Ok.log_le {P : Par} (hP : P.Ok) : log (2 * (P.k * P.n) + 4) ≤ 2 ^ (P.n / 4 : ℝ) ∧
    ∀ r ≤ P.k * P.n, (2 : ℝ) ^ (-(P.n : ℝ) / 8) ≤ 1 / √(log (2 * r + 4) / π) := by
  have printed : log (2 * (P.k * P.n) + 4) ≤ 2 ^ (P.n / 4 : ℝ) := by
    have inverse : (2 * (P.k * P.n) + 4 : ℝ) ≤ 2 ^ P.lg := by
      exact_mod_cast le_trans (by nlinarith [@Par.nk_le_M P, Nat.mul_le_mul P.two_le_n P.one_le_k]) hP.M_le
    have rank : (P.n : ℝ) ≤ 2 ^ (P.n / 4 : ℝ) := by logs [hP.pow_le_n, 64 ≤ P.n]
    grw [inverse, ← rank]
    logs [hP.lg_le]
  refine ⟨printed, fun r hr => ?_⟩
  have pos : 0 < log (2 * r + 4) := log_pos (by linarith [r.cast_nonneg (α := ℝ)])
  have mono : log (2 * r + 4) ≤ log (2 * (P.k * P.n) + 4) := by
    gcongr
    exact_mod_cast hr
  logs [mono.trans printed]

end QL.P04
