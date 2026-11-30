/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.Hybrid.Haar
import QL.Prob.Measure.Kernel
public import QLStatement.P04.Model
import QL.Analysis.Measure.Integrable

/-! # Paper 4, Section 3.1: samples and hybrid distributions -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real

variable {k n q : ℕ} {ι κ : Type}

namespace Fam

/-- The vectors `v a`, each placed in its block; the vector of block `k` is `1`. -/
@[expose] def emb {R : Type} [Zero R] [One R] (k : ℕ) (F : Fam n ι) (v : ι → Fin n → R) :
    Matrix ι ((Fin k × Fin n) ⊕ Unit) R :=
  .of fun a => Sum.elim (fun p => if F.lev a = p.1 then v a p.2 else 0) fun _ => if F.lev a = k then 1 else 0

theorem sum_lev {R : Type} [AddCommMonoid R] (l : ℕ) (g : Fin k × Fin n → R) :
    ∑ p : Fin k × Fin n, (if l = p.1 then g p else 0) = if h : l < k then ∑ r, g (⟨l, h⟩, r) else 0 := by
  rw [Fintype.sum_prod_type]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨l, h⟩ (fun i _ hi => Finset.sum_eq_zero fun r _ => ite_eq_right fun e =>
      hi (Fin.ext e.symm))
      (by simp)]
    simp
  · exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ite_eq_right fun e : l = i => h (e ▸ i.2)

theorem emb_mul {R : Type} [CommSemiring R] {F : Fam n ι} (h : ∀ a, F.lev a ≤ k) (v w : ι → Fin n → R) (a b : ι) :
    (F.emb k v * (F.emb k w)ᵀ) a b = if F.lev a = F.lev b then if F.lev a = k then 1 else v a ⬝ᵥ w b else 0 := by
  simp only [mul_apply, emb, transpose_apply, of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ite_mul,
    zero_mul, sum_lev, Finset.univ_unique, Finset.sum_singleton]
  have := h a
  have := h b
  by_cases e : F.lev a = F.lev b
  · by_cases e' : F.lev a = k
    · simp [← e, e']
    · simp [← e, e', show F.lev a < k by omega, dotProduct]
  · have e' := Ne.symm e
    split_ifs <;> first | omega | simp

theorem Valid.emb_mul_eq_one [DecidableEq ι] {F : Fam n ι} (h : F.Valid k) (R : Type) [CommRing R] :
    ∃ w : ι → Fin n → ℤ, F.emb k (fun a r => (F.u a r : R)) * (F.emb k fun a r => (w a r : R))ᵀ = 1 := by
  obtain ⟨w, hw⟩ := h.primitive
  refine ⟨w, ext fun a b => ?_⟩
  rw [emb_mul h.lev_le, one_apply]
  by_cases e : F.lev a = F.lev b
  · by_cases e' : F.lev a = k
    · obtain rfl := h.top a b e' (e ▸ e')
      simp [e']
    · have := congrArg (Int.cast : ℤ → R) (hw b a e.symm (e ▸ (h.lev_le a).lt_of_ne e'))
      simpa [← e, e', dotProduct, mul_comm, eq_comm (a := b)] using this
  · rw [ite_eq_right e, ite_eq_right fun e' => e (by rw [e'])]

private theorem card_le_of_mul_eq_one [Fintype ι] [DecidableEq ι] [Fintype κ] {A : Matrix ι κ ℤ} {B : Matrix κ ι ℤ}
    (h : A * B = 1) : Fintype.card ι ≤ Fintype.card κ := by
  rw [← rank_one (R := ℤ), ← h]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem Valid.card_at [Fintype ι] {F : Fam n ι} (h : F.Valid k) (hn : 1 ≤ n) (i : ℕ) : Fintype.card (F.At i) ≤ n := by
  classical
  by_cases hi : i < k
  · obtain ⟨w, hw⟩ := h.primitive
    refine (card_le_of_mul_eq_one (A := .of fun a : F.At i => w a) (B := (of fun a : F.At i => F.u a)ᵀ) ?_).trans_eq
      (by simp)
    ext a b
    simpa [one_apply, Subtype.ext_iff, mul_apply, dotProduct] using hw a b (a.2.trans b.2.symm) (a.2.symm ▸ hi)
  · refine (Fintype.card_le_one_iff.2 fun a b => Subtype.ext (h.top _ _ ?_ ?_)).trans hn
    · have := h.lev_le a
      omega
    · have := h.lev_le b
      omega

theorem Valid.card_le [Fintype ι] {F : Fam n ι} (h : F.Valid k) : Fintype.card ι ≤ k * n + 1 := by
  classical
  obtain ⟨w, hw⟩ := h.emb_mul_eq_one ℤ
  simpa using card_le_of_mul_eq_one hw

theorem Valid.comap {F : Fam n ι} (h : F.Valid k) {e : κ → ι} (he : e.Injective) : (F.comap e).Valid k where
  lev_le a := h.lev_le (e a)
  top _ _ ha hb := he (h.top _ _ ha hb)
  inj _ _ ha hb := he (h.inj _ _ ha hb)
  primitive := by
    obtain ⟨w, hw⟩ := h.primitive
    exact ⟨w ∘ e, fun a b hab ha => (hw (e a) (e b) hab ha).trans (by by_cases h : a = b <;> simp [h, he.eq_iff])⟩

theorem Valid.posDef_gram [Fintype ι] {F : Fam n ι} (h : F.Valid k) {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) :
    (F.gram k B).PosDef := by
  classical
  obtain ⟨w, hw⟩ := h.emb_mul_eq_one ℝ
  let M := F.emb k fun a => (fun r => (F.u a r : ℝ)) ᵥ* B
  have e : F.gram k B = M * Mᴴ := ext fun a b => by
    rw [conjTranspose_eq_transpose_of_trivial, emb_mul h.lev_le]; rfl
  have e' : M * (F.emb k fun a => B⁻¹ *ᵥ fun r => (w a r : ℝ))ᵀ = 1 := by
    rw [← hw]
    ext a b
    simp only [M, emb_mul h.lev_le, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
  rw [e]
  refine .mul_conjTranspose_self M fun x y hxy => ?_
  simpa [e'] using congrArg (· ᵥ* (F.emb k fun a => B⁻¹ *ᵥ fun r => (w a r : ℝ))ᵀ) hxy

variable {F : Fam n ι}

/-- The vectors `v a`, each placed in its block `i < k`. -/
@[expose] def res {R : Type} [Zero R] (k : ℕ) (F : Fam n ι) (v : ι → Fin n → R) : Matrix ι (Fin k × Fin n) R :=
  .of fun a p => if F.lev a = p.1 then v a p.2 else 0

/-- The matrix that gives the values of the blocks on the basis vectors. -/
abbrev values (k q : ℕ) (F : Fam n ι) : Matrix ι (Fin k × Fin n) (ZMod q) := F.res k fun a r => F.u a r

/-- The blocks with the values `t` on the basis vectors. -/
@[expose] def fiber (k q : ℕ) (F : Fam n ι) (t : ι → ZMod q) : Set (Fin k × Fin n → ZMod q) :=
  {a | ∀ b, F.lev b < k → (F.values k q *ᵥ a) b = t b}

theorem blocks_eq (y : ι → ℝ) : F.blocks k q y = F.fiber k q fun b => (round (y b) : ℤ) := by
  ext a
  simp only [blocks, fiber, Set.mem_ofPred_eq, mulVec, dotProduct, res, of_apply, ite_mul, zero_mul, sum_lev]
  refine ⟨fun h b hb => ?_, fun h i b hb => ?_⟩
  · simpa [hb, mul_comm] using h ⟨_, hb⟩ b rfl
  · obtain ⟨i, hi⟩ := i
    subst hb
    simpa [hi, mul_comm] using h b hi

/-- Every homomorphism `Λ_i → ℤ_q` extends to `Λ`. -/
theorem Valid.exists_dual [Fintype ι] (h : F.Valid k) (q : ℕ) : ∃ w : ι → Fin n → ZMod q, ∀ t b, F.lev b < k →
    (F.values k q *ᵥ (t ᵥ* F.res k w)) b = t b := by
  classical
  obtain ⟨w, hw⟩ := h.emb_mul_eq_one (ZMod q)
  refine ⟨fun a r => w a r, fun t b hb => ?_⟩
  have := congrFun (congrArg (· *ᵥ t) hw) b
  simp only [← mulVec_mulVec, mulVec_transpose, one_mulVec] at this
  rw [← this]
  simp only [mulVec, dotProduct, Fintype.sum_sum_type]
  simp [emb, hb.ne, res, vecMul, dotProduct]

theorem bijOn_add_fiber {d : Fin k × Fin n → ZMod q} {t' : ι → ZMod q} (hd : d ∈ F.fiber k q t') (t : ι → ZMod q) :
    Set.BijOn (· + d) (F.fiber k q t) (F.fiber k q (t + t')) :=
  ⟨fun a ha b hb => by simp [mulVec_add, ha b hb, hd b hb], (add_left_injective d).injOn,
    fun a ha => ⟨a - d, fun b hb => by simp [mulVec_sub, ha b hb, hd b hb], sub_add_cancel _ _⟩⟩

theorem fiber_congr {t t' : ι → ZMod q} (h : ∀ b, F.lev b < k → t b = t' b) : F.fiber k q t = F.fiber k q t' :=
  Set.ext fun _ => forall₂_congr fun b hb => by rw [h b hb]

/-- PAPER. P04 Section 3.1: the homomorphisms `Λ_i → ℤ_q` extend to `Λ`, and the number of extensions does not depend on
them. -/
theorem Valid.ncard_blocks [Fintype ι] (h : F.Valid k) (y y' : ι → ℝ) :
    (F.blocks k q y).Nonempty ∧ (F.blocks k q y).ncard = (F.blocks k q y').ncard := by
  obtain ⟨w, hw⟩ := h.exists_dual q
  have same (t t' : ι → ZMod q) : (F.fiber k q t).ncard = (F.fiber k q t').ncard := by
    simpa using (bijOn_add_fiber (hw (t' - t)) t).ncard_eq
  rw [blocks_eq, blocks_eq]
  exact ⟨⟨_, hw _⟩, same ..⟩

end Fam

/-- If `x` is uniform in an interval of length `l`, and `c l = T`, then `c x` is uniform modulo `T`. -/
theorem map_mul_restrict_Ico {T c l : ℝ} [Fact (0 < T)] (hc : 0 < c) (h : c * l = T) (s : ℝ) :
    (volume.restrict (Set.Ico s (s + l))).map (fun x => ((c * x : ℝ) : AddCircle T)) =
      ENNReal.ofReal l • AddCircle.haarAddCircle := by
  have scale : MeasurePreserving (c * ·) volume (ENNReal.ofReal |c⁻¹| • volume) :=
    ⟨measurable_const_mul c, Real.map_volume_mul_left hc.ne'⟩
  have interval := scale.restrict_preimage (measurableSet_Ico (a := c * s) (b := c * s + T))
  rw [Measure.restrict_smul, Measure.restrict_congr_set (Ico_ae_eq_Ioc (a := c * s)),
    Set.preimage_const_mul_Ico₀ _ _ hc, ← h, ← mul_add, mul_div_cancel_left₀ _ hc.ne', mul_div_cancel_left₀ _ hc.ne',
    mul_add, h] at interval
  have circle := ((AddCircle.measurePreserving_mk T (c * s)).smul_measure _).comp interval
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul, abs_of_pos (inv_pos.2 hc),
    ← ENNReal.ofReal_mul (inv_pos.2 hc).le, show c⁻¹ * T = l by rw [← h, inv_mul_cancel_left₀ hc.ne']] at circle
  exact circle.map_eq

variable [NeZero q]

omit [NeZero q] in
/-- PAPER. P04 Section 3.1: `rd` is induced by the rounding to the nearest integer. -/
theorem rd_coe [NeZero q] (x : ℝ) : rd (q := q) x = (round x : ℤ) := by
  have h : ((AddCircle.equivIco (q : ℝ) 0 x).1 : AddCircle (q : ℝ)) = x :=
    (AddCircle.equivIco (q : ℝ) 0).symm_apply_apply x
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  have : (AddCircle.equivIco (q : ℝ) 0 x).1 = x - (m * q : ℤ) := by
    rw [zsmul_eq_mul] at hm
    push_cast
    linarith
  rw [rd, this, round_sub_intCast]
  simp

omit [NeZero q] in
/-- PAPER. P04 Section 3.1: `rd` commutes with the addition of elements of `ℤ_q`. -/
theorem rd_add_incl [NeZero q] (b : AddCircle (q : ℝ)) (z : ZMod q) : rd (b + incl z) = rd b + z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [incl, ← AddCircle.coe_add, rd_coe, rd_coe, round_add_natCast]
  simp

theorem incl_intCast (z : ℤ) : incl (z : ZMod q) = ((z : ℝ) : AddCircle (q : ℝ)) := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (z : ZMod q).val z q).1 (by simp)
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨m, ?_⟩)
  have := congrArg (Int.cast : ℤ → ℝ) hm
  rw [zsmul_eq_mul]
  push_cast at this
  linarith

theorem incl_add (z z' : ZMod q) : incl (z + z') = incl z + incl z' := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨z', rfl⟩ := ZMod.intCast_surjective z'
  rw [← Int.cast_add, incl_intCast, incl_intCast, incl_intCast, Int.cast_add, AddCircle.coe_add]

@[fun_prop] theorem measurable_rd : Measurable (rd (q := q)) :=
  (Measurable.of_discrete (f := ((↑) : ℤ → ZMod q))).comp (Real.measurable_round.comp
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (q : ℝ) 0).measurable))

variable [Fintype ι]

namespace Fam

variable {F : Fam n ι}

theorem Valid.isProb_fiber (h : F.Valid k) (t : ι → ZMod q) : IsProbabilityMeasure (uniformOn (F.fiber k q t)) := by
  obtain ⟨w, hw⟩ := h.exists_dual q
  exact isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨_, hw t⟩

theorem Valid.last_of_eq (h : F.Valid k) {a : ι} (ha : F.lev a = k) (y : ι → ℝ) : F.last k q y = .dirac (y a) := by
  have one : Finset.univ.filter (F.lev · = k) = {a} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨by simpa using ha, fun b hb => h.top _ _ (by simpa using hb) ha⟩
  rw [last, ite_eq_left ⟨a, ha⟩, one, Finset.sum_singleton]

theorem last_of_ne (h : ∀ a, F.lev a ≠ k) (y : ι → ℝ) : F.last k q y = AddCircle.haarAddCircle :=
  ite_eq_right (not_exists.2 h)

/-- The last entry is unchanged if the basis vector of block `k` is kept. -/
theorem Valid.last_comap [Fintype κ] (h : F.Valid k) {e : κ → ι} (he : e.Injective)
    (top : ∀ a, F.lev a = k → a ∈ Set.range e) (y : ι → ℝ) : (F.comap e).last k q (y ∘ e) = F.last k q y := by
  by_cases ex : ∃ a, F.lev (e a) = k
  · obtain ⟨a, ha⟩ := ex
    exact ((h.comap he).last_of_eq ha _).trans (h.last_of_eq ha y).symm
  · rw [last_of_ne (F := F.comap e) (not_exists.1 ex), last_of_ne fun a ha => (top a ha).elim fun b e => ex ⟨b, e ▸ ha⟩]

instance (y : ι → ℝ) : IsProbabilityMeasure (F.last k q y) := by
  unfold last; split_ifs <;> infer_instance

theorem measurable_last : Measurable (F.last k q) := by
  unfold last
  split_ifs
  · exact Measure.measurable_dirac.comp (AddCircle.measurable_mk'.comp (by fun_prop))
  · exact measurable_const

theorem measurable_given : Measurable (F.given k q) := by
  refine Measure.measurable_measure.2 fun A hA => ?_
  simp only [given, Measure.prod_apply hA, lintegral_fintype, blocks_eq]
  refine Finset.measurable_sum _ fun a _ => .mul
    ((Measure.measurable_coe (measurable_prodMk_left hA)).comp measurable_last) ?_
  exact (Measurable.of_discrete (f := fun z : ι → ℤ => uniformOn (F.fiber k q fun b => z b) {a})).comp
    (.of_eval fun b => Real.measurable_round.comp (measurable_pi_apply b))

theorem Valid.isProb_given (h : F.Valid k) (y : ι → ℝ) : IsProbabilityMeasure (F.given k q y) := by
  have := h.isProb_fiber (q := q) fun b => (round (y b) : ℤ)
  rw [given, blocks_eq]
  infer_instance

end Fam

/-- On `𝒦`, an integer matrix acts on the integer coordinates. -/
theorem round_mulVec {s : Set ι} {y : ι → ℝ} (hy : ∀ a ∉ s, (round (y a) : ℝ) = y a) {T : Matrix ι ι ℤ} {b : ι}
    (hT : ∀ c ∈ s, T b c = 0) : (T.map (↑) *ᵥ y) b = (T *ᵥ fun c => round (y c)) b := by
  refine .trans (Finset.sum_congr rfl fun c _ => ?_) (congrFun (castVec_mulVec (Int.castRingHom ℝ) T _) b).symm
  by_cases hc : c ∈ s
  · simp [hT c hc]
  · simp [hy c hc]

variable [DecidableEq ι]

theorem hybrid_eq (F : Fam n ι) (Ω : Matrix ι ι ℝ) :
    hybrid k q F Ω = (dgauss {a | F.lev a = k} Ω).bind (F.given k q) := rfl

theorem isProb_hybrid {F : Fam n ι} (hF : F.Valid k) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
    IsProbabilityMeasure (hybrid k q F Ω) :=
  have := isProb_dgauss {a | F.lev a = k} hΩ
  ⟨by
    rw [hybrid_eq, Measure.bind_apply .univ Fam.measurable_given.aemeasurable]
    simp [(hF.isProb_given _).measure_univ]⟩

theorem hybrid_univ_le (F : Fam n ι) (Ω : Matrix ι ι ℝ) : hybrid k q F Ω Set.univ ≤ 1 := by
  rw [hybrid_eq, Measure.bind_apply .univ Fam.measurable_given.aemeasurable]
  refine (lintegral_mono (g := fun _ => 1) fun y => ?_).trans ?_
  · simp only [Fam.given, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ, mul_one]
    exact prob_le_one
  · rw [lintegral_one, dgauss]
    exact prob_le_one

theorem measurable_hybrid (F : Fam n ι) : Measurable (hybrid k q F) :=
  (Measure.measurable_bind' Fam.measurable_given).comp (measurable_dgauss _)

theorem hybrid_empty [IsEmpty ι] (F : Fam n ι) (Ω : Matrix ι ι ℝ) : hybrid k q F Ω = uniformSample k n q := by
  have := isProb_dgauss {a | F.lev a = k} (posDef_iff_quad (A := Ω).2
    ⟨Subsingleton.elim _ _, fun x hx => absurd (Subsingleton.elim _ _) hx⟩)
  have e : F.given k q = fun _ => uniformSample k n q := funext fun y => by
    rw [Fam.given, Fam.last_of_ne isEmptyElim, Set.eq_univ_of_forall (s := F.blocks k q y) fun _ _ => isEmptyElim]
    rfl
  rw [hybrid_eq, e, Measure.bind_const, measure_univ, one_smul]

theorem hybrid_reindex [Fintype κ] [DecidableEq κ] (F : Fam n ι) (hF : F.Valid k) (σ : κ ≃ ι) (Ω : Matrix ι ι ℝ) :
    hybrid k q (F.comap σ) (Ω.submatrix σ σ) = hybrid k q F Ω := by
  rw [hybrid_eq, hybrid_eq, show {a | (F.comap σ).lev a = k} = σ ⁻¹' {a | F.lev a = k} from rfl, ← dgauss_reindex,
    Measure.bind_map _ (by fun_prop) Fam.measurable_given]
  congr 1
  ext1 y
  have e : (F.comap σ).blocks k q (y ∘ σ) = F.blocks k q y :=
    Set.ext fun a => forall_congr' fun i => σ.forall_congr_right
      (q := fun b => F.lev b = i → ∑ r, a (i, r) * (F.u b r : ZMod q) = (round (y b) : ℤ))
  rw [Fam.given, Fam.given, e, hF.last_comap σ.injective fun a _ => σ.surjective a]

instance : IsProbabilityMeasure (uniformSample k n q) := by unfold uniformSample; infer_instance

instance : IsProbabilityMeasure (uniformOn (Tri k n q)) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨1, fun _ _ _ => rfl⟩

@[fun_prop] theorem measurable_rdLast : Measurable (rdLast : Sample k n q → _) :=
  measurable_fst.prodMk (measurable_rd.comp measurable_snd)

@[fun_prop]
theorem measurable_act : Measurable fun x : Sample k n q × Matrix _ _ (ZMod q) => act x.1 x.2 := by
  have h : Measurable fun x : Sample k n q × Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q) =>
      (x.1.1, x.2) := by fun_prop
  exact ((Measurable.of_discrete (f := fun p => p.1 ᵥ* toBlocks₁₁ p.2)).comp h).prodMk (measurable_fst.snd.add
    ((Measurable.of_discrete (f := fun p => incl (p.1 ⬝ᵥ fun a => p.2 (.inl a) (.inr ())))).comp h))

theorem topHybrid_eq {Ω : ℝ} (hΩ : 0 < Ω) :
    topHybrid k n q Ω = (uniformOn Set.univ).prod ((Common.realGaussian √Ω).map (↑)) := by
  have scalar : (of fun _ _ : Unit => Ω) = √Ω ^ 2 • 1 := ext fun _ _ => by simp [sq_sqrt hΩ.le]
  have hS : (of fun _ _ : Unit => Ω).PosDef := scalar ▸ PosDef.one.smul (by positivity)
  have e : (normalVec (of fun _ _ : Unit => Ω)).map (· ()) = Common.realGaussian √Ω := by
    rw [scalar, normalVec_smul_one]
    exact (measurePreserving_eval _ ()).map_eq
  let F : Fam n Unit := ⟨fun _ => k, fun _ => 0, fun _ => 0⟩
  have g (y) : F.given k q y = (uniformOn Set.univ).prod (.dirac (y () : AddCircle (q : ℝ))) := by
    rw [Fam.given, Set.eq_univ_of_forall (s := F.blocks k q y) fun _ i _ h => absurd h i.2.ne', Fam.last,
      ite_eq_left ⟨(), rfl⟩]
    simp [F]
  ext A hA
  rw [← e, Measure.map_map AddCircle.measurable_mk' (measurable_pi_apply _), topHybrid, hybrid_eq,
    Measure.bind_apply hA Fam.measurable_given.aemeasurable, Set.eq_univ_of_forall (s := {a | _ = k}) fun _ => rfl,
    dgauss_univ hS, Measure.prod_apply_symm hA,
    lintegral_map (measurable_measure_prodMk_right hA) (AddCircle.measurable_mk'.comp (measurable_pi_apply _))]
  refine lintegral_congr fun y => ?_
  rw [g, Measure.prod_dirac, Measure.map_apply measurable_prodMk_right hA]
  rfl

theorem isProb_topHybrid {Ω : ℝ} (hΩ : 0 < Ω) : IsProbabilityMeasure (topHybrid k n q Ω) := by
  rw [topHybrid_eq hΩ]
  infer_instance

end QL.P04
