/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Explore.Estimate
public import QL.P04.Machine.Gram
import QL.Text.Alg.Law.Chance
import QL.P04.Hybrid.Haar
import QL.Prob.Measure.Kernel
import QL.Prob.Test.Solvers
import QL.Algo.Lattice.Data.Size
import QL.Algo.Draw.Klein.Rules
import QL.P04.Machine.Rational
import QL.Prob.Pmf.Bits
import QL.Gauss.Int.Law
import QL.Gauss.Int.Mass
import QL.Gauss.Int.Floor
import QL.Gauss.Int.Circle
import QL.Lattice.Lwe.Basic
public import QLStatement.Base.Model.Unreadable

/-! # Paper 4, Appendix A.5: the samples; the estimates are accurate

The steps "The samples" and "The total error" of the proof of Proposition A.1: the outcome of a repetition has an
expectation within `ε` of `a_j(𝚲, H)`, so that (5.1) holds for the machine. -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal

attribute [local fun_prop] Real.measurable_round

/-! ## The distribution of a sample in coordinates; rounding of the last entry -/

theorem toMeasure_pair {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Countable α] [Countable β]
    [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] (μ : PMF α)
    (ν : PMF β) : (μ.bind fun a => ν.map (a, ·)).toMeasure = μ.toMeasure.prod ν.toMeasure := by
  simp only [PMF.toMeasure_prod_eq_mix, PMF.toMeasure_map _ _ measurable_prodMk_left, PMF.mix_toMeasure]

private theorem bind_prod_dirac {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (U : Measure α) [SFinite U] (g : Measure γ) [SFinite g] {f : γ → β}
    (hf : Measurable f) : (g.bind fun e => U.prod (.dirac (f e))) = U.prod (g.map f) := by
  simp only [Measure.prod_dirac]
  rw [Measure.bind_map_comm U g (f := fun p => (p.1, f p.2)) (by fun_prop), Measure.prod]
  simp only [Measure.map_map measurable_prodMk_left hf, Function.comp_def]

/-- Given `y'`, the blocks are uniform with the values `y'`, and the entry `y_k` is Gaussian. -/
private theorem hybrid_eq_mix {k n q : ℕ} [NeZero q] {κ : Type} [Fintype κ] [DecidableEq κ] {F : Fam n (κ ⊕ Unit)}
    {Ω : Matrix (κ ⊕ Unit) (κ ⊕ Unit) ℝ} (hF : F.Valid k) (lower : ∀ a, F.lev (.inl a) < k) (top : F.lev (.inr ()) = k)
    (hΩ : Ω.PosDef) : hybrid k q F Ω = (formLaw Ω.toBlocks₁₁⁻¹ 0).mix fun z =>
      (uniformOn (F.fiber k q (Sum.elim (fun a => z a) 0))).prod
        ((Common.realGaussian √(schurComplement Ω () ())).map fun e =>
        ((((fun a => (z a : ℝ)) ᵥ* regr Ω) () + e : ℝ) : AddCircle (q : ℝ))) := by
  have levels : {a | F.lev a = k} = Set.range Sum.inr := by
    ext (a | a)
    · simpa using (lower a).ne
    · simpa using top
  have coords : Measurable fun p : (κ → ℤ) × ℝ =>
      Sum.elim (fun a => (p.1 a : ℝ)) fun _ : Unit => ((fun a => (p.1 a : ℝ)) ᵥ* regr Ω) () + p.2 :=
    measurable_from_prod_countable_right fun z => .of_eval fun | .inl _ | .inr _ => by dsimp only [Sum.elim]; fun_prop
  rw [hybrid_eq, levels, Par.dgauss_last hΩ, Measure.bind_map _ coords Fam.measurable_given,
    Measure.prod_bind _ _ (Fam.measurable_given.fun_comp coords), PMF.toMeasure_bind _ .of_discrete]
  refine PMF.mix_congr fun z _ => .trans (congrArg _ (funext fun e => ?_)) (bind_prod_dirac _ _ (by fun_prop))
  rw [Fam.given, hF.last_of_eq top, Fam.blocks_eq, Fam.fiber_congr (t' := Sum.elim (fun a => z a) 0)]
  · rfl
  · rintro (a | a) ha
    exacts [by simp, absurd top ha.ne]

/-- The noise and the rounding act on the last entry alone; the widths add up in squares. -/
private theorem roundNoisy_prod {k n q : ℕ} [NeZero q] (U : Measure (Fin k × Fin n → ZMod q)) [SFinite U] (c v w : ℝ) :
    roundNoisy w (U.prod ((Common.realGaussian v).map fun e => ((c + e : ℝ) : AddCircle (q : ℝ)))) =
      U.prod ((Common.realGaussian √(v ^ 2 + w ^ 2)).map fun e => ((round (c + e) : ℤ) : ZMod q)) := by
  have rounds : Measurable fun e : ℝ => ((round (c + e) : ℤ) : ZMod q) := Measurable.of_discrete.fun_comp (by fun_prop)
  have shifts : Measurable fun e : ℝ => ((c + e : ℝ) : AddCircle (q : ℝ)) := by fun_prop
  have adds : Measurable fun x : AddCircle (q : ℝ) × ℝ => rd (x.1 + (x.2 : AddCircle (q : ℝ))) := by fun_prop
  have last : (Common.realGaussian √(v ^ 2 + w ^ 2)).map (fun e => ((round (c + e) : ℤ) : ZMod q)) =
      (((Common.realGaussian v).map fun e => ((c + e : ℝ) : AddCircle (q : ℝ))).prod (Common.realGaussian w)).map
        fun x => rd (x.1 + (x.2 : AddCircle (q : ℝ))) := by
    conv_rhs => rw [← Measure.map_id (μ := Common.realGaussian w), Measure.map_prod_map _ _ shifts measurable_id,
      Measure.map_map adds (shifts.prodMap measurable_id)]
    rw [← realGaussian_conv, Measure.conv, Measure.map_map rounds measurable_add]
    congr 1 with x : 1
    simp only [Function.comp, Prod.map, id, ← AddCircle.coe_add, rd_coe, add_assoc]
  conv_rhs => rw [last, ← Measure.map_id (μ := U), Measure.map_prod_map _ _ measurable_id adds,
    ← Measure.prodAssoc_prod, Measure.map_map (measurable_id.prodMap adds) (MeasurableEquiv.measurable _)]
  rfl

/-- For a Gaussian of width `w ≥ 1` the density of its class modulo `ℤ` is at most 2, by (A.2). -/
private theorem densityMod_two {w : ℝ} (hw : 1 ≤ w) : DensityMod (Common.realGaussian w) (↑) 2 :=
  Common.densityMod_realGaussian_of_le (by positivity) fun x => one_add_one_eq_two (R := ℝ) ▸
    (intMass_mem_of_le hw (by linarith [exp_neg_pi_mul_le (one_le_pow₀ (n := 2) hw)]) x).2

/-- `y + ξ` lies within `2^(-ν)` of `ℤ + 1/2` with probability at most `2^(2-ν)`. -/
private theorem near_edge_le (ν : ℕ) {w : ℝ} (hw : 1 ≤ w) (y : ℝ) :
    (Common.realGaussian w).real {ξ | ∃ j : ℤ, |y + ξ - (j - 1 / 2)| ≤ 1 / 2 ^ ν} ≤ 4 / 2 ^ ν := by
  have near := ((densityMod_two hw).const_add y).real_cellEdge_le (N := 1) (η := 1 / 2 ^ ν) (1 / 2) (by positivity)
  simp only [Set.preimage, ← AddCircle.coe_add, Common.coe_mem_cellEdge, Nat.cast_one, div_one] at near
  exact near.trans_eq (by ring)

/-- The error due to the rounding of the Gaussian (proof of Proposition A.1). -/
private theorem tv_round {ν : ℕ} (hν : 1 ≤ ν) {w : ℝ} (hw : 1 ≤ w) (y : ℝ) :
    ((integerGaussian (2 ^ ν * w)).toMeasure.map fun v : ℤ => round (y + v / 2 ^ ν)).totalVariation
      ((Common.realGaussian w).map fun e => round (y + e)) ≤ 1 / 4 ^ ν + 4 / 2 ^ ν := by
  have rounds : Measurable fun e => round (y + e) := by fun_prop
  have discrete : ((integerGaussian (2 ^ ν * w)).toMeasure.map fun v : ℤ => round (y + v / 2 ^ ν)).totalVariation
      ((Common.realGaussian w).map fun e => round (y + roundP ν e)) ≤ 1 / 4 ^ ν := by
    have mapped := (Measure.tv_map_le _ _ rounds).trans (lem_rounded hν hw)
    rwa [Measure.map_map rounds (measurable_roundP ν), Measure.map_map rounds .of_discrete, Measure.tv_comm] at mapped
  have boundary :
      ((Common.realGaussian w).map fun e => round (y + roundP ν e)).totalVariation
        ((Common.realGaussian w).map fun e => round (y + e)) ≤
      4 / 2 ^ ν := by
    refine (Measure.tv_map_map_le _ (by fun_prop) rounds).trans
      ((measureReal_mono fun ξ ne => ?_).trans (near_edge_le ν hw y))
    by_contra far
    have moved : |y + roundP ν ξ - (y + ξ)| ≤ 1 / 2 ^ ν := by
      simpa [roundP] using (abs_round_sub ν ξ).trans (half_le_self (by positivity))
    have same :=
      Common.round_eq_of_notMem_cellEdge (N := 1) (by simpa only [Common.coe_mem_cellEdge, Nat.cast_one, div_one]) moved
    exact ne (by simpa using same)
  exact (Measure.tv_triangle ..).trans (add_le_add discrete boundary)

/-! ## The samples -/

theorem toMeasure_rerandPairs {k n q m : ℕ} [NeZero q] (μ : PMF (Fin m → Pair (Fin k × Fin n) q)) {τ : PMF _}
    (uniform : τ.toMeasure = uniformOn (Tri k n q)) : (μ.bind fun l => τ.map fun E j =>
      ((l j).1 ᵥ* E.toBlocks₁₁, (l j).2 + (l j).1 ⬝ᵥ fun b => E (.inl b) (.inr ()))).toMeasure =
      rerandPairs μ.toMeasure := by
  rw [rerandPairs, ← uniform, ← toMeasure_pair, PMF.toMeasure_map _ _ .of_discrete]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]

variable {P : Par} {a : ℚ} {ν : ℕ} {𝒪 : Common.RandomFunction P.Asked fun _ => Bool} {x : Scale ℚ P.n}

theorem dist_drawInt (sq c : ℚ) : (drawInt sq c).Dist (.one luck) (integerGaussianAt √sq c) := .ask rfl

theorem dist_drawMod (q : ℕ) [NeZero q] : (drawMod q).Dist (.one luck) (.uniformOfFintype (ZMod q)) :=
  ((Alg.Law.ask (L := .one luck) (q := .inl q) rfl).map _).congr (map_uniformBelow_zmod q)

/-- With exact draws, the output of `t` has the distribution `m`, up to the statistical distance `ε`. -/
private def DrawsNear {α : Type} [MeasurableSpace α] (t : Alg luckSig α) (m : Measure α) (ε : ℝ) : Prop :=
  ∃ μ, t.Dist (.one luck) μ ∧ μ.toMeasure.totalVariation m ≤ ε

/-- Some entries are given, the others are uniform. -/
private theorem toMeasure_slots {J : Type} [Fintype J] {q : ℕ} [NeZero q] (o : J → Option (ZMod q)) :
    (PMF.pi fun j => (o j).elim (.uniformOfFintype _) .pure).toMeasure =
      uniformOn {t | ∀ j b, o j = some b → t j = b} := by
  have box : {t | ∀ j b, o j = some b → t j = b} = Set.univ.pi fun j => (o j).elim Set.univ ({·}) :=
    Set.ext fun t => forall_congr' fun j => by cases h : o j <;> simp [h]
  rw [PMF.toMeasure_pi, box, uniformOn_pi]
  congr 1 with j : 1
  cases o j
  exacts [toMeasure_uniform, (PMF.toMeasure_pure _).trans (uniformOn_singleton_eq _).symm]

theorem toMeasure_tri {k n q : ℕ} [NeZero q] :
    ((PMF.pi fun p : ((Fin k × Fin n) ⊕ Unit) × ((Fin k × Fin n) ⊕ Unit) => if blk p.1 < blk p.2 then
      .uniformOfFintype (ZMod q) else .pure (if p.1 = p.2 then 1 else 0)).map Matrix.ofPairs).toMeasure =
      uniformOn (Tri k n q) := by
  let given (p : ((Fin k × Fin n) ⊕ Unit) × ((Fin k × Fin n) ⊕ Unit)) : Option (ZMod q) :=
    if blk p.1 < blk p.2 then none else some (if p.1 = p.2 then 1 else 0)
  have slots (p) : (if blk p.1 < blk p.2 then .uniformOfFintype (ZMod q) else .pure (if p.1 = p.2 then 1 else 0)) =
      (given p).elim (PMF.uniformOfFintype _) .pure := by
    unfold given
    split_ifs <;> rfl
  simp only [slots]
  rw [← PMF.toMeasure_map _ _ .of_discrete, toMeasure_slots]
  refine uniformOn_map_bijOn ⟨fun t ht a b hab => ht (a, b) _ (ite_eq_right hab.not_gt), fun t _ t' _ h =>
    funext fun p => congrFun₂ h p.1 p.2, fun E hE => ⟨vec E, fun p b hb => ?_, rfl⟩⟩
  by_cases above : blk p.1 < blk p.2
  · simp [given, above] at hb
  · obtain rfl := Option.some_inj.1 ((ite_eq_right above).symm.trans hb)
    exact hE _ _ (not_lt.1 above)

private theorem dist_drawTri : ∃ μ, (drawTri P).Dist (.one luck) μ ∧ μ.toMeasure = uniformOn (Tri P.k P.n P.q) :=
  ⟨_, (Alg.Law.tab fun _ => .ite (fun _ => dist_drawMod _) fun _ => .pure _).map_step Matrix.ofPairs, toMeasure_tri⟩

/-- The values on the basis of `Λ_i` are the first entries of `U_i v`. -/
private theorem values_iff {i : ℕ} (full : x.F.CompletesAt x.out i) (y v : _ → ZMod P.q) :
    (∀ b, x.F.lev b = i → ∑ r, v r * (x.F.u b r : ZMod P.q) = y b) ↔
      ∀ (j : Fin P.n) c, (x.F.atList i)[j.1]?.map y = some c → ((x.U i).map (↑) *ᵥ v) j = c := by
  have row {j : Fin P.n} {b} (hb : (x.F.atList i)[j.1]? = some b) :
      ((x.U i).map (↑) *ᵥ v) j = ∑ r, v r * (x.F.u b r : ZMod P.q) := by
    simp [mulVec, dotProduct, Scale.U_apply hb, mul_comm]
  constructor
  · intro values j c hc
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hc
    rw [row hb, values b (Fam.mem_atList.1 (List.mem_of_getElem? hb))]
  · intro entries b hb
    obtain ⟨j, hj⟩ := List.getElem?_of_mem (Fam.mem_atList.2 hb)
    have length_le : (x.F.atList i).length ≤ P.n := (x.F.length_atList i).trans_le (le_self_add.trans full.1.le)
    have lt : j < P.n := (List.getElem?_eq_some_iff.1 hj).1.trans_le length_le
    rw [← row (j := ⟨j, lt⟩) hj, entries ⟨j, lt⟩ (y b) (congrArg _ hj)]

/-- Change (c)(ii): the block is uniform among the homomorphisms with the values `y` on the basis of `Λ_i`. -/
private theorem dist_block (hU : x.F.Completes P.k x.out) (y : Fin x.r → ℤ) (i : Fin P.k) :
    ∃ μ, (block P x (inverses P x) y i).Dist (.one luck) μ ∧
      μ.toMeasure = uniformOn {v | ∀ b, x.F.lev b = i → ∑ r, v r * (x.F.u b r : ZMod P.q) = y b} := by
  let given (j : Fin P.n) : Option (ZMod P.q) := (x.F.atList i)[j.1]?.map fun b => y b
  refine ⟨_, (Alg.Law.tab (κ := fun j => (given j).elim (.uniformOfFintype _) .pure) fun j => ?_).map_step _, ?_⟩
  · unfold given
    cases (x.F.atList i)[j.1]?
    exacts [dist_drawMod _, .pure _]
  rw [← PMF.toMeasure_map _ _ .of_discrete, toMeasure_slots]
  by_cases uniform : x.F.atList i = []
  · have none (b) : x.F.lev b ≠ i := fun hb => List.not_mem_nil (uniform ▸ Fam.mem_atList.2 hb)
    simp [given, inverses, uniform, none, funext one_mulVec]
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ uniform
  have full : x.F.CompletesAt x.out i := Fam.mem_atList.1 hb ▸ hU.full b (Fam.mem_atList.1 hb ▸ i.2)
  have inverse : (x.U i).map ((↑) : ℤ → ZMod P.q) * (x.U i)⁻¹.map (↑) = 1 := by
    refine (Matrix.map_mul (f := Int.castRingHom _)).symm.trans ?_
    rw [mul_nonsing_inv _ (Scale.isUnit_U full), Matrix.map_one _ (map_zero _) (map_one _)]
  simp only [inverses, uniform, ite_false, values_iff full]
  refine uniformOn_map_bijOn ⟨fun t ht => ?_, fun t _ t' _ same => ?_, fun v hv => ⟨_, hv, ?_⟩⟩
  · simpa only [Set.mem_ofPred_eq, mulVec_mulVec, inverse, one_mulVec] using! ht
  · simpa [inverse] using congrArg ((x.U i).map (↑) *ᵥ ·) same
  · simp [mul_eq_one_comm.1 inverse]

private theorem dist_blocks (hU : x.F.Completes P.k x.out) (y : Fin x.r → ℤ) :
    ∃ μ, (Alg.tab (block P x (inverses P x) y)).Dist (.one luck) μ ∧
      (μ.map fun A (p : Fin P.k × Fin P.n) => A p.1 p.2).toMeasure = uniformOn (x.F.fiber P.k P.q fun b => y b) := by
  choose μ dist law using dist_block hU y
  refine ⟨_, .tab dist, ?_⟩
  have fiber : x.F.blocks P.k P.q (fun b => y b) = x.F.fiber P.k P.q fun b => y b := by simp [Fam.blocks_eq]
  rw [← PMF.toMeasure_map _ _ .of_discrete, PMF.toMeasure_pi, ← fiber]
  simp only [law, ← uniformOn_pi]
  refine uniformOn_map_bijOn ⟨fun A hA i => ?_, fun A _ A' _ same => ?_,
    fun v hv => ⟨fun i r => v (i, r), fun i _ => ?_, rfl⟩⟩
  · simpa using hA i trivial
  · exact funext₂ fun i r => congrFun same (i, r)
  · simpa using hv i

/-- PAPER. P04, proof of Proposition A.1, the samples: by (Large rank), `7 r exp(-2^(n/4-1)) ≤ ε²/m_*`. -/
theorem klein_small (hP : P.Ok) {r : ℕ} (hr : r ≤ P.k * P.n + 1) :
    7 * r * exp (-2 ^ (P.n / 4 - 1 : ℝ)) ≤ P.eps ^ 2 / P.ms := by
  have exponent : (P.n : ℝ) ≤ 2 ^ (P.n / 4 - 1 : ℝ) := by logs [hP.pow_le_n, 64 ≤ P.n]
  have rank : r ≤ 2 ^ P.lg := by nlinarith [P.nk_le_M, hP.M_le, P.one_le_k, P.two_le_n]
  calc _ ≤ 8 * exp (-P.n / 2) := by logs [hP.lg_le]
    _ ≤ 8 * (P.eps ^ 2 / (8 * P.ms)) := by grw [hP.exp_le]
    _ = _ := by field_simp

section
variable {Ω : Matrix (Fin x.r) (Fin x.r) ℚ} {t : Fin x.r}

/-- The entries of `y'`, listed in the order of Lemma 5.2, as values on the basis vectors. -/
private def Fam.spread {n r : ℕ} (F : Fam n (Fin r)) (k : ℕ) (y' : Fin (F.order k).length → ℤ) (b : Fin r) : ℤ :=
  if h : (F.order k).idxOf b < (F.order k).length then y' ⟨_, h⟩ else 0

variable (P x Ω t) in
/-- `𝖮_k 𝖮'⁻¹ y'` -/
private noncomputable def lastMean (y' : Fin (x.F.order P.k).length → ℤ) : ℚ :=
  (forms P x Ω t).row ⬝ᵥ fun l => y' l

/-- The sample of Definition 3.5 in the coordinates given by the bases: given `y'`, the entry `y_k` has the mean
`𝖮_k 𝖮'⁻¹ y'` and the squared width `Sch_k(𝖮)`. -/
private theorem roundNoisy_eq_mix (hF : x.F.Valid P.k) (ht : x.F.lev t = P.k) (hΩ : (re Ω).PosDef) (w : ℝ) :
    roundNoisy w (hybrid P.k P.q x.F (re Ω)) = (formLaw (re (lowInv P x Ω)) 0).mix fun z =>
      (uniformOn (x.F.fiber P.k P.q fun b => x.F.spread P.k z b)).prod
        ((Common.realGaussian √(((Ω⁻¹ t t)⁻¹ : ℚ) + w ^ 2)).map fun e : ℝ =>
          ((round (lastMean P x Ω t z + e) : ℤ) : ZMod P.q)) := by
  let σ := Equiv.ofBijective _ (hF.bijective_order ht)
  let Ω' := (re Ω).submatrix σ σ
  have hΩ' : Ω'.PosDef := hΩ.submatrix σ.injective
  have inverse : re (lowInv P x Ω) = Ω'.toBlocks₁₁⁻¹ := re_inv _
  have parameter : schurComplement Ω' () () = ((Ω⁻¹ t t)⁻¹ : ℚ) := (hF.last_given ht hΩ).1.trans (by simp [← re_inv])
  have mean (z : Fin (x.F.order P.k).length → ℤ) : ((fun l => (z l : ℝ)) ᵥ* regr Ω') () = lastMean P x Ω t z :=
    ((hF.last_given ht hΩ).2 _).trans (by
      rw [lastMean, forms, ← dotProduct_mulVec]
      simp [← re_lowInv, mulVec, dotProduct])
  have fiber (z : Fin (x.F.order P.k).length → ℤ) : (x.F.comap σ).fiber P.k P.q (Sum.elim (fun l => z l) 0) =
      x.F.fiber P.k P.q fun b => x.F.spread P.k z b := by
    have value (b) (hb : x.F.lev (σ b) < P.k) :
        Sum.elim (fun l => (z l : ZMod P.q)) 0 b = x.F.spread P.k z (σ b) := by
      rcases b with l | l
      · have index : (x.F.order P.k).idxOf (σ (.inl l)) = l := Fam.nodup_order.idxOf_getElem ..
        simp [Fam.spread, index]
      · exact absurd ht hb.ne
    rw [Fam.fiber_congr value]
    exact Set.ext fun v => σ.forall_congr_right
      (q := fun b => x.F.lev b < P.k → (x.F.values P.k P.q *ᵥ v) b = x.F.spread P.k z b)
  have flat_pos : 0 < schurComplement Ω' () () := (posDef_schurComplement hΩ').diag_pos
  rw [← hybrid_reindex _ hF σ, hybrid_eq_mix (hF.comap σ.injective) (fun l => Fam.mem_order.1 (List.get_mem ..)) ht hΩ',
    roundNoisy, PMF.mix_prod, PMF.map_mix _ _ (by fun_prop), ← inverse]
  refine PMF.mix_congr fun z _ => ?_
  rw [← roundNoisy, roundNoisy_prod, sq_sqrt flat_pos.le, parameter, mean, fiber]

/-- Lemma A.3 for a matrix `𝖮` that is not rejected, where `π / max_l δ_l ≥ 2^(n/4 - 1)`. -/
private theorem exists_dist_klein (hP : P.Ok) (hF : x.F.Valid P.k) (hΩ : (re Ω).PosDef) (h : ¬Rejected P x Ω t) :
    ∃ μ, (klein (forms P x Ω t).U (forms P x Ω t).δ).Dist (.one luck) μ ∧
      μ.totalVariation (formLaw (re (lowInv P x Ω)) 0) ≤ P.eps ^ 2 / P.ms := by
  have definite := lowInv_posDef (P := P) hΩ
  have short (l) : (gsSq (lowInv P x Ω) l : ℚ) ≤ (2 : ℝ) ^ (2 - P.n / 4 : ℝ) := by
    have kept : gsSq (lowInv P x Ω) l ^ 4 ≤ 2 ^ 8 / 2 ^ P.n := not_lt.1 fun e => h (.inr (.inr ⟨l, e⟩))
    logs [gsSq_lowInv hΩ l]
  have small : 7 * (x.F.order P.k).length * exp (-π / ⨆ l, ((gsSq (lowInv P x Ω) l : ℚ) : ℝ)) ≤ P.eps ^ 2 / P.ms := by
    refine le_trans ?_ (klein_small hP hF.length_order_le)
    obtain empty | ⟨⟨l⟩⟩ := isEmpty_or_nonempty (Fin (x.F.order P.k).length)
    · simp [Fin.isEmpty_iff.1 empty]
    have : Nonempty (Fin (x.F.order P.k).length) := ⟨l⟩
    have max_pos : (0 : ℝ) < ⨆ l, ((gsSq (lowInv P x Ω) l : ℚ) : ℝ) :=
      lt_of_lt_of_le (mod_cast gsSq_lowInv hΩ l) (le_ciSup (Set.finite_range _).bddAbove l)
    have rate : (2 : ℝ) ^ (P.n / 4 - 1 : ℝ) ≤ π / ⨆ l, ((gsSq (lowInv P x Ω) l : ℚ) : ℝ) := by
      grw [ciSup_le short]
      logs
    rw [neg_div]
    gcongr
  have le_one : (P.eps ^ 2 / P.ms : ℝ) ≤ 1 := by logs [@Par.eps_le_one P, @Par.ms_pos P]
  obtain ⟨μ, law, near⟩ := lem_klein (K := luck) (fun _ => rfl) definite
    (eq_ldlU definite.isSymm (gsSq_ne_zero definite)) (isLowerUnitriangular_ldlU _).lower.transpose (ldlU_apply_self _)
    (gsSq_lowInv_le hP h) (small.trans le_one)
  exact ⟨μ, law.dist, near.trans small⟩

/-- The samples (proof of Proposition A.1): for a matrix `𝖮` that is not rejected, a sample of the machine differs from
that of Definition 3.5 by at most `ε²/m_* + 4^(-ν) + 2^(2-ν)` in statistical distance. -/
private theorem drawsNear_sampleHat (hP : P.Ok) (ha : (a : ℝ) = P.α ^ 2) (hν : 1 ≤ ν) (hF : x.F.Valid P.k)
    (hU : x.F.Completes P.k x.out) (ht : x.F.lev t = P.k) (hΩ : (re Ω).PosDef)
    (h : ¬Rejected P x Ω t) (c : ℕ) :
    DrawsNear (sampleHat P a ν x (forms P x Ω t) c)
      (roundNoisy (P.α * P.q * √(c / P.cs)) (hybrid P.k P.q x.F (re Ω)))
      (P.eps ^ 2 / P.ms + (1 / 4 ^ ν + 4 / 2 ^ ν)) := by
  choose β dist law using fun y' => dist_blocks hU (x.F.spread P.k y')
  obtain ⟨μ, drawn, near⟩ := exists_dist_klein hP hF hΩ h
  refine ⟨_, (drawn.map_step id).bind fun y' _ => (dist y').bind fun A _ =>
    Alg.Law.step_bind ((dist_drawInt _ _).bind fun _ _ => Alg.Law.step_bind (.step _)), ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = √(((Ω⁻¹ t t)⁻¹ : ℚ) + (P.α * P.q * √(c / P.cs)) ^ 2) := ⟨_, rfl⟩
  have wide : 1 ≤ w := by
    have kept : (1 : ℝ) ≤ ((Ω⁻¹ t t)⁻¹ : ℚ) := mod_cast not_lt.1 fun e => h (.inr (.inl e))
    exact hw ▸ one_le_sqrt.2 (le_add_of_le_of_nonneg kept (sq_nonneg _))
  have width : √((4 ^ ν * ((forms P x Ω t).sch + a * P.q ^ 2 * c / P.cs) : ℚ) : ℝ) = 2 ^ ν * w := by
    rw [forms, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Real.sqrt_four_pow_mul, hw, mul_pow, mul_pow,
      sq_sqrt (by positivity), ← ha]
    push_cast
    ring_nf
  have fibers (z) := hF.isProb_fiber (q := P.q) fun b => x.F.spread P.k z b
  rw [PMF.map_id, roundNoisy_eq_mix hF ht hΩ, ← PMF.mix_toMeasure, ← hw, width, Rat.cast_zero,
    integerGaussianAt_zero]
  refine (Measure.tv_triangle _ ((formLaw (re (lowInv P x Ω)) 0).mix _) _).trans (add_le_add
    ((PMF.tv_mix_le ..).trans near) (PMF.tv_mix_mix_le _ _ _ fun z => ?_))
  have pair : ((β z).bind fun A => (integerGaussian (2 ^ ν * w)).bind fun v : ℤ =>
      .pure ((fun p => A p.1 p.2, (round (lastMean P x Ω t z + v / 2 ^ ν) : ℤ)) : Pair (Fin P.k × Fin P.n) P.q)) =
      ((β z).map fun A (p : Fin P.k × Fin P.n) => A p.1 p.2).bind fun A => ((integerGaussian (2 ^ ν * w)).map
        fun v : ℤ => ((round ((lastMean P x Ω t z : ℝ) + v / 2 ^ ν) : ℤ) : ZMod P.q)).map (A, ·) := by
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, ← Rat.round_cast (α := ℝ)]
    push_cast
    rfl
  have last := (Measure.tv_map_le _ _ (Measurable.of_discrete (f := ((↑) : ℤ → ZMod P.q)))).trans
    (tv_round hν wide (lastMean P x Ω t z))
  rw [Measure.map_map .of_discrete .of_discrete, Measure.map_map .of_discrete (by fun_prop)] at last
  refine (congrArg (PMF.toMeasure · |>.totalVariation _) pair).trans_le ?_
  rw [toMeasure_pair, law, ← PMF.toMeasure_map _ _ .of_discrete]
  exact (Measure.tv_prod_le ..).trans (by simpa using! last)

/-- The query of a call. -/
private theorem drawsNear_queryHat {R : Measure P.Sample} [IsProbabilityMeasure R] {δ : ℝ}
    (h : ∀ c : ℕ, DrawsNear (sampleHat P a ν x (forms P x Ω t) c) (roundNoisy (P.α * P.q * √(c / P.cs)) R) δ) (c) :
    DrawsNear (queryHat P a ν x (forms P x Ω t) c) (P.queries R c) (c.elim 0 fun _ => P.m * δ) := by
  rcases c with _ | c
  · refine ⟨_, .tab fun _ => (Alg.Law.tab fun _ => dist_drawMod _).bind fun A _ => (dist_drawMod _).map_step _, ?_⟩
    rw [PMF.pi_uniform, ← PMF.uniform_prod, PMF.pi_uniform, toMeasure_uniform, Par.queries, Measure.tv_self]
    rfl
  obtain ⟨μ, sample, near⟩ := h c
  obtain ⟨τ, tri, uniform⟩ := dist_drawTri (P := P)
  refine ⟨_, (Alg.Law.tab fun _ => sample).bind fun l _ => tri.map_step _, ?_⟩
  have : IsProbabilityMeasure (roundNoisy (P.α * P.q * √(c / P.cs)) R) := by unfold roundNoisy; infer_instance
  rw [toMeasure_rerandPairs _ uniform, PMF.toMeasure_pi]
  refine (Measure.tv_map_le _ _ .of_discrete).trans ((Measure.tv_prod_le ..).trans ?_)
  rw [Measure.tv_self, add_zero]
  refine (Measure.tv_pi_le ..).trans ?_
  simpa using mul_le_mul_of_nonneg_left near P.m.cast_nonneg

variable (P) in
/-- Whether the oracle accepts a query with the distribution `Q`. -/
@[expose] noncomputable def Par.bit (𝒪 : Common.RandomFunction P.Asked fun _ => Bool) (Q : PMF P.Query) : PMF Bool :=
  Q.bind fun y => (𝒪 (P.write y)).map (· == some true)

theorem Par.bit_eq (Q : PMF P.Query) : P.bit 𝒪 Q = .bernoulliReal (∫ y, (P.oracle 𝒪).pr y ∂Q.toMeasure) := by
  refine PMF.ext_bool ?_
  rw [PMF.pr_bernoulliReal (integral_pr_mem _), bit, PMF.pr_bind, PMF.integral_eq_ex]
  exact PMF.ex_congr fun y _ => (PMF.pr_map ..).trans (congrArg _ (Set.ext fun o => by simp))

variable (𝒪) in
/-- The answers of the oracle to the queries `Q`. -/
@[expose] noncomputable def Par.answers (Q : P.Call → P.Query) : PMF (P.Call → Bool) :=
  .pi fun t => (𝒪 (P.write (Q t))).map (· == some true)

variable (𝒪) in
open Classical in
theorem dist_judge (Q : P.Call → P.Query) :
    (P.judge Q).Dist (.one 𝒪) ((Par.answers 𝒪 Q).map fun β => decide (P.Accepts β)) := by
  have call (y) : (accepted y).Dist (.one 𝒪) ((𝒪 y).map (· == some true)) := (Alg.Law.ask rfl).map _
  unfold Par.judge
  exact (Alg.Law.tab fun c => call (P.write (Q c))).bind fun β _ => Alg.Law.step_bind (.step (decide (P.Accepts β)))

/-- The error for a single sample is multiplied by `m_*`: for a matrix `𝖮` that is not rejected, the probability that
the distinguisher accepts changes by at most `ε² + m_* (4^(-ν) + 2^(2-ν))`. -/
private theorem distinguisher_exact (hP : P.Ok) (ha : (a : ℝ) = P.α ^ 2) (hν : 1 ≤ ν) (hF : x.F.Valid P.k)
    (hU : x.F.Completes P.k x.out) (ht : x.F.lev t = P.k) (hΩ : (re Ω).PosDef) (h : ¬Rejected P x Ω t) :
    ∃ μ, (distinguisher P a ν x (forms P x Ω t)).Dist ((Laws.one luck).add (.one 𝒪)) μ ∧
      |μ.real true - P.acc (P.oracle 𝒪) (hybrid P.k P.q x.F (re Ω))| ≤
        P.eps ^ 2 + P.ms * (1 / 4 ^ ν + 4 / 2 ^ ν) := by
  classical
  have := isProb_hybrid (q := P.q) hF hΩ
  choose Q dist near using drawsNear_queryHat (drawsNear_sampleHat hP ha hν hF hU ht hΩ h)
  refine ⟨(PMF.pi fun c : P.Call => P.bit 𝒪 (Q c.1)).map fun β => decide (P.Accepts β), ?_, ?_⟩
  · refine ((Alg.Law.tab fun c : P.Call => dist c.1).inl.bind fun l _ => (dist_judge 𝒪 l).inr).congr ?_
    simp only [Par.bit, Par.answers]
    rw [PMF.pi_bind _ fun _ y => (𝒪 (P.write y)).map (· == some true), PMF.map_bind]
  have accepts : ((PMF.pi fun c : P.Call => P.bit 𝒪 (Q c.1)).map fun β => decide (P.Accepts β)).real true =
      (PMF.pi fun c : P.Call => P.bit 𝒪 (Q c.1)).prob {β | P.Accepts β} := by
    rw [← PMF.pr_singleton, PMF.pr_map]
    exact congrArg _ (Set.ext fun β => by simp)
  have call (c : P.Call) : (P.bit 𝒪 (Q c.1)).totalVariation
      (.bernoulliReal (∫ y, (P.oracle 𝒪).pr y ∂P.queries (hybrid P.k P.q x.F (re Ω)) c.1)) ≤
      c.1.elim 0 fun _ => (P.m : ℝ) * (P.eps ^ 2 / P.ms + (1 / 4 ^ ν + 4 / 2 ^ ν)) := by
    rw [Par.bit_eq, PMF.tv_bernoulliReal (Par.integral_pr_mem _) (Par.integral_pr_mem _)]
    exact (Measure.abs_integral_sub_le_tv _ _ .of_discrete (P.oracle 𝒪).nonneg (P.oracle 𝒪).le_one).trans (near c.1)
  rw [accepts, Par.acc_eq_queries]
  generalize (1 / 4 ^ ν + 4 / 2 ^ ν : ℝ) = η at call ⊢
  calc _ ≤ ∑ c : P.Call, c.1.elim 0 fun _ => (P.m : ℝ) * (P.eps ^ 2 / P.ms + η) :=
        (PMF.abs_pr_sub_le_tv ..).trans ((PMF.tv_pi_le ..).trans (Finset.sum_le_sum fun c _ => call c))
    _ = P.ms * (P.eps ^ 2 / P.ms + η) := by
        generalize (P.eps ^ 2 / P.ms + η : ℝ) = δ
        simp [Fintype.sum_prod_type, Par.ms, mul_assoc]
    _ = _ := by field_simp

end

/-- The LWE samples, with the coordinates renumbered and the errors rounded. -/
private theorem map_write_lwe : (lwe (Fin P.k × Fin P.n) P.m P.q (P.α * P.q)).map P.write =
    (Common.lweRounded (P.k * P.n) P.m P.q P.α).toMeasure := by
  let χ := Common.floorLaw (P.α * P.q) (1 / 2)
  let renumber (s : Fin P.k × Fin P.n → ZMod P.q) : Fin (P.k * P.n) → ZMod P.q := s ∘ finProdFinEquiv.symm
  have vector : MeasurePreserving renumber (uniformOn Set.univ) (uniformLaw _).toMeasure :=
    ⟨.of_discrete, (uniformOn_map_bijective (finProdFinEquiv.arrowCongr (.refl _)).bijective).trans
      toMeasure_uniform.symm⟩
  have error : MeasurePreserving round (Common.realGaussian (P.α * P.q)) χ.toMeasure :=
    ⟨Real.measurable_round, (Common.toMeasure_floorLaw_half _).symm⟩
  have all := vector.prod (measurePreserving_pi _ _ fun _ : Fin P.m => vector.prod error)
  let form (z : (Fin (P.k * P.n) → ZMod P.q) × (Fin P.m → (Fin (P.k * P.n) → ZMod P.q) × ℤ)) : P.Asked :=
    (.of fun l => (z.2 l).1, fun l => (z.2 l).1 ⬝ᵥ z.1 + (z.2 l).2)
  have formed : (Common.lweRounded (P.k * P.n) P.m P.q P.α).toMeasure = ((uniformLaw _).toMeasure.prod
      (Measure.pi fun _ => (uniformLaw _).toMeasure.prod χ.toMeasure)).map form := by
    simp only [← toMeasure_pair, ← PMF.toMeasure_pi]
    rw [PMF.toMeasure_map _ _ .of_discrete, PMF.map_bind, Common.lweRounded, Common.lweSamples]
    refine congrArg _ (congrArg _ (funext fun s => ?_))
    have rows :=
      PMF.map_pi (fun _ : Fin P.m => (uniformLaw (Fin (P.k * P.n) → ZMod P.q)).bind fun a => χ.map (a, ·))
      fun _ z => (z.1, z.1 ⬝ᵥ s + (z.2 : ZMod P.q))
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at rows
    simp only [Common.lweSamplesAt_errors, Common.iid, Common.lweSample, PMF.map_comp, Function.comp_def]
    rw [← rows, PMF.map_comp]
    rfl
  have samples : Measurable fun
      (z : (Fin P.k × Fin P.n → ZMod P.q) × (Fin P.m → (Fin P.k × Fin P.n → ZMod P.q) × ℝ)) l =>
      (((z.2 l).1, (z.2 l).1 ⬝ᵥ z.1 + (round (z.2 l).2 : ℤ)) : Pair _ P.q) := by
    refine .of_eval fun l => Measurable.fun_comp (f := fun z : _ × (_ → _ × ℝ) => ((z.2 l).1, z.1, round (z.2 l).2))
      (g := fun p => ((p.1, p.1 ⬝ᵥ p.2.1 + p.2.2) : Pair _ P.q)) .of_discrete (by fun_prop)
  rw [formed, ← all.map_eq, Measure.map_map .of_discrete all.measurable, lwe, Measure.map_map .of_discrete samples]
  congr 1 with z : 1
  simp only [Function.comp, Par.write, form, renumber, Prod.map, comp_equiv_dotProduct_comp_equiv]
  rfl

/-- The advantage of the oracle as it is written. -/
theorem adv_oracle : (P.oracle 𝒪).adv (P.α * P.q) =
    |𝒪.signedAdvantage (Common.lweRounded (P.k * P.n) P.m P.q P.α) (uniformLaw _)| := by
  have bijective : P.write.Bijective := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun y l => (fun p => y.1 l (finProdFinEquiv p), y.2 l), fun y => ?_, fun y => ?_⟩
    · simp only [Par.write, of_apply, Equiv.symm_apply_apply]
    · simp only [Par.write, Equiv.apply_symm_apply]
      rfl
  have accepts {μ : Measure P.Query} {τ : PMF P.Asked} (h : μ.map P.write = τ.toMeasure) :
      ∫ y, (P.oracle 𝒪).pr y ∂μ = 𝒪.accepts τ := by
    rw [Common.RandomFunction.accepts_eq_ex, ← PMF.integral_comp_eq_ex .of_discrete h]
    simp only [Par.oracle, PMF.pr_singleton]
  rw [Oracle.adv, accepts map_write_lwe, Common.RandomFunction.signedAdvantage,
    accepts (τ := uniformLaw _) ((uniformOn_map_bijective bijective).trans toMeasure_uniform.symm)]

/-! ## The total error -/

open Classical in
/-- After `𝖮` has been drawn, the repetition ends if `𝖮` is rejected, and runs the distinguisher otherwise. -/
private theorem dist_tested {Ω : Matrix (Fin x.r) (Fin x.r) ℚ} {t : Fin x.r} {L : Laws P.Lucky} {μ}
    (h : (if Rejected P x Ω t then pure false else distinguisher P a ν x (forms P x Ω t)).Dist L μ) :
    (if decide (Ω.det = 0) then pure false else repeatAt P a ν x (inverses P x) Ω t).Dist L μ := by
  by_cases singular : Ω.det = 0
  · simpa [Rejected, singular] using h
  rw [ite_eq_right (by simpa using singular)]
  refine Alg.Law.step_bind (.step_bind (.step_bind (.step_bind ?_)))
  by_cases rejected : Rejected P x Ω t
  · rw [ite_eq_left rejected] at h
    rwa [ite_eq_left (decide_eq_true (rejected.resolve_left singular))]
  · rw [ite_eq_right rejected] at h
    rw [ite_eq_right fun fails => rejected (.inr (of_decide_eq_true fails))]
    exact .step_bind h

/-- With exact draws, the outcome of a repetition has an expectation that differs from `a_j(𝚲, H)` by at most
`2k e^(-n/2) + ε²` and a part of `2^(-ν/16)`. -/
private theorem repeatHat_exact (hP : P.Ok) (ha : (a : ℝ) = P.α ^ 2) (hν : P.Precise ν) (hx : P.Estimable x) :
    ∃ μ, (repeatHat P a ν x (inverses P x) (ldlRoot ν x.H)).Dist ((Laws.one luck).add (.one 𝒪)) μ ∧
      |μ.real true - P.accept (P.oracle 𝒪) x.F (re x.H)| ≤ 2 * P.k * exp (-P.n / 2) + P.eps ^ 2 +
        2 ^ (-(ν : ℝ) / 16) / 2 := by
  classical
  obtain ⟨j, hj, hF⟩ := hx.fam
  have large := hν.le
  have one_le : 1 ≤ ν := by omega
  have small := hν.mul_small_le (c := P.ms) (y := 1 / 4 ^ ν + 4 / 2 ^ ν) (by logs) (by positivity) (by logs)
  obtain ⟨t, found, ht⟩ : ∃ t, x.F.topIdx P.k = some t ∧ x.F.lev t = P.k := by
    obtain ⟨b, hb⟩ := hF.onto _ hj le_rfl
    have some : (x.F.topIdx P.k).isSome := List.find?_isSome.2 ⟨b, List.mem_finRange b, decide_eq_true hb⟩
    obtain ⟨t, found⟩ := Option.isSome_iff_exists.1 some
    exact ⟨t, found, by simpa using List.find?_some found⟩
  have given (Ω) : ∃ μ : PMF Bool, (re Ω).PosSemidef →
      (if Rejected P x Ω t then pure false else distinguisher P a ν x (forms P x Ω t)).Dist
          ((Laws.one luck).add (.one 𝒪)) μ ∧
        |μ.real true - accHat P x (P.oracle 𝒪) t Ω| ≤ P.eps ^ 2 + P.ms * (1 / 4 ^ ν + 4 / 2 ^ ν) := by
    by_cases rejected : Rejected P x Ω t
    · refine ⟨.pure false, fun _ => ⟨(ite_eq_left rejected).symm ▸ .pure _, ?_⟩⟩
      simpa [accHat, rejected, PMF.real] using by positivity
    by_cases hΩ : (re Ω).PosDef
    · obtain ⟨μ, dist, near⟩ := distinguisher_exact (𝒪 := 𝒪) hP ha one_le hF.toValid hx.full ht hΩ rejected
      exact ⟨μ, fun _ => ⟨by rwa [ite_eq_right rejected], by rwa [accHat, ite_eq_left ⟨hΩ, rejected⟩]⟩⟩
    · exact ⟨.pure false, fun psd => (hΩ (posDef_of_not_rejected psd rejected)).elim⟩
  choose κ hκ using given
  have psd (Ω) (h : Ω ∈ (gramLaw P ν x).support) : (re Ω).PosSemidef := by
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact posSemidef_gramOf v
  refine ⟨(gramLaw P ν x).bind κ, ?_, ?_⟩
  · rw [repeatHat, found]
    exact dist_gramHat.inl.bind fun Ω h => .step_bind (dist_tested (hκ Ω (psd Ω h)).1)
  have bounded := accHat_mem (x := x) (P.oracle 𝒪) t
  have samples :
      |((gramLaw P ν x).expectation fun Ω => (κ Ω).real true) -
        (gramLaw P ν x).expectation (accHat P x (P.oracle 𝒪) t)| ≤
      P.eps ^ 2 + P.ms * (1 / 4 ^ ν + 4 / 2 ^ ν) := PMF.abs_ex_sub_ex_le fun Ω h => (hκ Ω (psd Ω h)).2
  have gram := gramLaw_near hP hν hx ht (P.oracle 𝒪)
  have pos : (0 : ℝ) < 2 ^ (-(ν : ℝ) / 16) := by positivity
  rw [PMF.real_bind]
  exact (abs_sub_le ..).trans ((add_le_add samples gram).trans (by linarith))

/-- The draws are made with random bits: each of at most `N` draws has an error of at most `2^(-ν)`. -/
private theorem close_withCoins (hν : 16 ≤ ν) {t : Alg P.Lucky Bool} {N E : ℕ} {μ}
    (draws : t.Meets ⊤ (Sum.elim luckOk ⊤) N E ⊤) (exact : t.Dist ((Laws.one luck).add (.one 𝒪)) μ) :
    Alg.Close (Common.askLaws P.bd 𝒪.spec) (t.subst (withCoins P ν)) μ (N * 2⁻¹ ^ ν) := by
  let O : ∀ q : P.Lucky.Query, PMF (P.Lucky.Answer q) := fun | .inl q => luck q | .inr q => 𝒪 q
  let O' : ∀ q : P.Lucky.Query, PMF (P.Lucky.Answer q) := fun
    | .inl (.inl a) => Draw.unifApx a ν
    | .inl (.inr x) => sampleLaw x.1 x.2 ν
    | .inr q => 𝒪 q
  have laws : (Laws.one luck).add (.one 𝒪) = Laws.one O := funext fun | .inl _ | .inr _ => rfl
  refine draws.close_subst (O' := O') (laws ▸ exact) ?_ (fun _ _ _ => trivial) (by positivity) ?_
  · rintro ((a | x) | q)
    · exact (Draw.dist_unif a ν).inl
    · exact (dist_sampleZ _ _ ν).inl
    · refine .ask ((Set.image_singleton ..).trans (congrArg _ ?_))
      rw [show Common.clip (P.bd q) = id from funext (Common.clip_bool (by simp [Par.bd])), PMF.map_id]
  · rintro ((a | x) | q) hq
    · simpa using! Draw.tv_unifApx hq ν
    · simpa using! tv_sampleLaw hq hν
    · simp [O, O']

/-- `2k e^(-n/2) + ε² + 2^(-ν/16) ≤ ε` -/
private theorem total_le (hP : P.Ok) (hν : P.Precise ν) :
    2 * P.k * exp (-P.n / 2) + P.eps ^ 2 + 2 ^ (-(ν : ℝ) / 16) ≤ P.eps := by
  have enough : 100 * (P.lg + P.ms + P.R) ≤ ν := hν
  have small : (2 : ℝ) ^ (-(ν : ℝ) / 16) ≤ P.eps / 100 := by
    rw [Par.eps_real]
    logs [@Par.ms_pos P, @Par.n_le_R P]
  have half : (P.eps : ℝ) ≤ 1 / 2 := hP.eps_real_le.trans (by logs [@Par.pow_le_M P])
  nlinarith [hP.mul_exp_le, Rat.cast_pos (K := ℝ).2 (@Par.eps_pos P)]

/-- The total error (proof of Proposition A.1). -/
theorem repeatHat_coins (hP : P.Ok) (ha : (a : ℝ) = P.α ^ 2) (hν : P.Precise ν) (hx : P.Estimable x) :
    ∃ μ, ((repeatHat P a ν x (inverses P x) (ldlRoot ν x.H)).subst (withCoins P ν)).Dist
      (Common.askLaws P.bd 𝒪.spec) μ ∧ |μ.real true - P.accept (P.oracle 𝒪) x.F (re x.H)| ≤ P.eps := by
  obtain ⟨j, -, hF⟩ := hx.fam
  have enough : 100 * (P.lg + P.ms + P.R) ≤ ν := hν
  have coins : ((7 * P.ms * P.R ^ 2 : ℕ) : ℝ) * 2⁻¹ ^ ν ≤ 2 ^ (-(ν : ℝ) / 16) / 2 := by logs [hν.le]
  obtain ⟨μ, exact, near⟩ := repeatHat_exact (𝒪 := 𝒪) hP ha hν hx
  have a_nonneg : 0 ≤ a := Rat.cast_nonneg.1 ((sq_nonneg P.α).trans_eq ha.symm)
  obtain ⟨μ', dist, tv⟩ := close_withCoins hν.le (repeatHat_meets hP a_nonneg hF.toValid) exact
  rw [μ'.tv_bool μ] at tv
  refine ⟨μ', dist, ?_⟩
  calc _ ≤ |μ'.real true - μ.real true| + |μ.real true - P.accept (P.oracle 𝒪) x.F (re x.H)| := abs_sub_le ..
    _ ≤ 2 * P.k * exp (-P.n / 2) + P.eps ^ 2 + 2 ^ (-(ν : ℝ) / 16) := by linarith
    _ ≤ P.eps := total_le hP hν

theorem estimateHat_sure (x : Scale ℚ P.n) : (estimateHat P a ν x).Sure ⊤ (P.estAns x) :=
  .step_bind <| .step_bind <| (Alg.Sure.collect (P := fun _ _ => True) fun _ _ _ _ => trivial).bind fun _ h =>
    .step ⟨_, List.count_le_length.trans h.1.le, rfl⟩

theorem estimateHat_event (x : Scale ℚ P.n) : (estimateHat P a ν x).Event := trivial

/-- An estimate of the machine is the fraction of successes in `ε⁻³` repetitions, whose probability of success is
within `ε` of `a_j(𝚲, H)`. -/
theorem estimateHat_dist (hP : P.Ok) (ha : (a : ℝ) = P.α ^ 2) (hν : P.Precise ν) (hx : P.Estimable x) :
    ∃ r ∈ Set.Icc (0 : ℝ) 1, |r - P.accept (P.oracle 𝒪) x.F (re x.H)| ≤ P.eps ∧
      (estimateHat P a ν x).Dist (Common.askLaws P.bd 𝒪.spec) (fraction (2 ^ (3 * P.lg)) r) := by
  obtain ⟨μ, repetition, near⟩ := repeatHat_coins (𝒪 := 𝒪) hP ha hν hx
  refine ⟨_, ⟨μ.real_nonneg _, μ.real_le_one _⟩, near,
    .step_bind (.step_bind ((repetition.samples.map_step _).congr ?_))⟩
  simp [fraction, ← PMF.pr_singleton, PMF.bernoulliReal_pr]

/-- (5.1) holds for the machine. -/
theorem estimateHat_implements (hP : P.Ok) (ha : (a : ℝ) = P.α ^ 2) (hν : P.Precise ν) :
    (P.estTask (P.oracle 𝒪)).Implements ⊤ (Common.askLaws P.bd 𝒪.spec) (estimateHat P a ν) := by
  refine ⟨fun x _ => (estimateHat_sure x).mono fun _ => estAns_mem, fun x hx => ?_⟩
  obtain ⟨r, mem, near, dist⟩ := estimateHat_dist (𝒪 := 𝒪) hP ha hν hx
  rw [dist.prob]
  exact ENNReal.ofReal_le_ofReal ((Par.fraction_near mem near).trans Par.two_mul_exp_le)

end QL.P04
