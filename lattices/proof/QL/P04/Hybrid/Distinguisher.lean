/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Hybrid.Hybrid
public import QL.P04.Prelim.Par
import QL.P04.Hybrid.Haar
import QL.Prob.Measure.Kernel
import QL.Prob.Distance.Measure
import QL.Prob.Tail.Fractions
import QL.Comb.List.Basic
import QL.Num.Field.Grid
import QL.Prob.Laws.Avg
import QL.Prob.Distance.Rules
import QL.Prob.Measure.Bounded
import QL.Analysis.Measure.Integrable
import QL.Prob.Pmf.Bits
public import QL.Num.Nat.Size
import QL.Comb.List.Count
public import PaperDetails.Common.Mixtures

/-! # Paper 4, Sections 3.1 and 3.2: re-randomization and the distinguisher

Lemmas 3.2 and 3.6, the matrix of Lemma 3.3, and the first assertion of (3.2). -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real

variable {k n q m : ℕ} {ι ρ : Type}

/-! ## The group `𝒰` -/

private theorem Tri.mul_mem {E E'} (hE : E ∈ Tri k n q) (hE' : E' ∈ Tri k n q) : E * E' ∈ Tri k n q := by
  intro a b le
  have off_diagonal (c) (hc : c ≠ a) : E a c * E' c b = 0 := by
    rcases le_or_gt (blk c) (blk a) with below | above
    · rw [hE a c below, one_apply_ne hc.symm, zero_mul]
    · have ne : c ≠ b := fun e => (le.trans_lt above).ne (by rw [e])
      rw [hE' c b (le.trans above.le), one_apply_ne ne, mul_zero]
  rw [mul_apply, Fintype.sum_eq_single a off_diagonal, hE a a le_rfl, one_apply_eq, one_mul, hE' a b le]

private theorem Tri.det {E} (hE : E ∈ Tri k n q) : E.det = 1 := by
  have triangular : E.BlockTriangular blk := fun a b lt => by
    rw [hE a b lt.le, one_apply_ne fun e => lt.ne (by rw [e])]
  have diagonal (i) : E.toSquareBlock blk i = 1 := ext fun a b => by
    simpa [toSquareBlock_def, one_apply, Subtype.ext_iff] using hE a b (b.2.trans a.2.symm).le
  simp only [triangular.det, diagonal, det_one, Finset.prod_const_one]

private theorem Tri.last_row {E} (hE : E ∈ Tri k n q) (b) : E (.inr ()) b = if b = .inr () then 1 else 0 := by
  rcases b with b | b
  · simpa using hE (.inr ()) (.inl b) b.1.2.le
  · simpa using hE (.inr ()) (.inr b) le_rfl

/-- The block unitriangular matrices `U₀` of size `kn`. -/
private def Unitri (k n q : ℕ) : Set (Matrix (Fin k × Fin n) (Fin k × Fin n) (ZMod q)) :=
  {U₀ | ∀ a b, b.1 ≤ a.1 → U₀ a b = (1 : Matrix _ _ (ZMod q)) a b}

/-- A matrix `U₀` of size `kn`, bordered by a last column `u`. -/
private def border (x : (Fin k × Fin n → ZMod q) × Matrix (Fin k × Fin n) (Fin k × Fin n) (ZMod q)) :
    Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q) := fromBlocks x.2 (.of fun a _ => x.1 a) 0 1

private theorem border_mem {U₀} (h : U₀ ∈ Unitri k n q) (u) : border (u, U₀) ∈ Tri k n q := by
  rintro (a | a) (b | b) le
  · simpa [border, one_apply] using h a b le
  · exact absurd le a.1.2.not_ge
  · simp [border]
  · simp [border]

private theorem bijOn_border : Set.BijOn border (Set.univ ×ˢ Unitri k n q) (Tri k n q) := by
  refine ⟨fun x hx => border_mem hx.2 x.1, fun x _ y _ h => ?_, fun E hE => ?_⟩
  · obtain ⟨square, column, -⟩ := fromBlocks_inj.1 h
    exact Prod.ext (funext fun a => congrFun₂ column a ()) square
  · refine ⟨(fun a => E (.inl a) (.inr ()), E.toBlocks₁₁), ⟨trivial, fun a b le => ?_⟩, ?_⟩
    · simpa [toBlocks₁₁, one_apply] using hE (.inl a) (.inl b) le
    · ext (a | a) (b | b) <;> simp [border, toBlocks₁₁, Tri.last_row hE]

variable [NeZero q]

private theorem act_mul (ϱ : Sample k n q) {E E'} (hE' : E' ∈ Tri k n q) : act (act ϱ E) E' = act ϱ (E * E') := by
  have square : (E * E').toBlocks₁₁ = E.toBlocks₁₁ * E'.toBlocks₁₁ :=
    ext fun a b => by simp [toBlocks₁₁, mul_apply, Tri.last_row hE']
  have column : (fun a => (E * E') (.inl a) (.inr ())) =
      (fun a => E (.inl a) (.inr ())) + E.toBlocks₁₁ *ᵥ fun a => E' (.inl a) (.inr ()) :=
    funext fun a => by simp [toBlocks₁₁, mul_apply, Tri.last_row hE', mulVec, dotProduct, add_comm]
  simp only [act, square, column, vecMul_vecMul, dotProduct_add, incl_add, dotProduct_mulVec, add_assoc]

private theorem Tri.bijOn_mul {E} (hE : E ∈ Tri k n q) : Set.BijOn (E * ·) (Tri k n q) (Tri k n q) := by
  have maps : Set.MapsTo (E * ·) (Tri k n q) (Tri k n q) := fun _ => Tri.mul_mem hE
  have unit : IsUnit E := (isUnit_iff_isUnit_det E).2 (Tri.det hE ▸ isUnit_one)
  exact ((Set.toFinite _).injOn_iff_bijOn_of_mapsTo maps).1 unit.mul_right_injective.injOn

omit [NeZero q] in
variable (k n q) in
/-- PAPER. P04 Definition 3.1, part (c): `𝒰` is a group. -/
theorem Tri.group [NeZero q] : ∃ G : Subgroup (GL ((Fin k × Fin n) ⊕ Unit) (ZMod q)), Units.val '' G = Tri k n q := by
  have one : 1 ∈ Tri k n q := fun _ _ _ => rfl
  have inverse {E : GL _ (ZMod q)} (hE : E.val ∈ Tri k n q) : E⁻¹.val ∈ Tri k n q := by
    obtain ⟨E', hE', right_inverse⟩ := (Tri.bijOn_mul hE).surjOn one
    rwa [Units.inv_eq_of_mul_eq_one_right right_inverse]
  refine ⟨⟨⟨⟨{E | E.val ∈ Tri k n q}, Tri.mul_mem⟩, one⟩, inverse⟩, Set.Subset.antisymm ?_ fun E hE => ?_⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact hE
  · obtain ⟨U, rfl⟩ := (isUnit_iff_isUnit_det E).2 (Tri.det hE ▸ isUnit_one)
    exact ⟨U, hE, rfl⟩

/-- If `U` is uniformly distributed in the group `𝒰`, so is `E U`. -/
private theorem map_mul_tri {E} (hE : E ∈ Tri k n q) :
    (uniformOn (Tri k n q)).map (E * ·) = uniformOn (Tri k n q) := uniformOn_map_bijOn (Tri.bijOn_mul hE)

/-! ## Lemma 3.2 -/

/-- PAPER. P04 Lemma 3.2, part (a). -/
theorem mi_shear {q : ℕ} [NeZero q] [Countable ρ] (μ : Measure (ρ → Sample k n q)) [IsProbabilityMeasure μ] {E}
    (hE : E ∈ Tri k n q) :
    rerand (μ.map fun ϱ l => act (ϱ l) E) = rerand μ := by
  unfold rerand
  conv_rhs => rw [← map_mul_tri hE, Measure.map_map_prod_right _ _ .of_discrete (by fun_prop)]
  rw [Measure.map_map_prod_left _ _ (by fun_prop) (by fun_prop)]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_mem_uniformOn (Tri k n q))] with x hx
  exact funext fun l => act_mul _ hx

omit [NeZero q] in
/-- PAPER. P04 Section 1.2: the secret of the pairs is, up to sign, the last column of the inverse of the block
triangular matrix, without its last entry. -/
theorem rdLast_act [NeZero q] {E} (hE : E ∈ Tri k n q) (ϱ : Sample k n q) : rdLast (act ϱ E) =
    (ϱ.1 ᵥ* E.toBlocks₁₁, (ϱ.1 ᵥ* E.toBlocks₁₁) ⬝ᵥ (-fun a => E⁻¹ (.inl a) (.inr ())) + rd ϱ.2) := by
  obtain ⟨⟨u, U₀⟩, ⟨-, hU⟩, rfl⟩ := bijOn_border.surjOn hE
  have det : U₀.det = 1 := by simpa [border, det_fromBlocks_zero₂₁] using Tri.det hE
  have cancel : U₀ * U₀⁻¹ = 1 := mul_nonsing_inv _ (det ▸ isUnit_one)
  have inverse : (border (u, U₀))⁻¹ = border (-(U₀⁻¹ *ᵥ u), U₀⁻¹) := by
    refine inv_eq_right_inv ?_
    have column : U₀ * (of fun a (_ : Unit) => (-(U₀⁻¹ *ᵥ u)) a :) = of fun a _ => (U₀ *ᵥ -(U₀⁻¹ *ᵥ u)) a := rfl
    rw [border, border, fromBlocks_multiply, column, mulVec_neg, mulVec_mulVec, cancel, ← fromBlocks_one]
    congr 1 <;> ext <;> simp
  have secret : (-fun a => border (-(U₀⁻¹ *ᵥ u), U₀⁻¹) (.inl a) (.inr ())) = U₀⁻¹ *ᵥ u := neg_neg _
  rw [inverse, secret]
  simp [rdLast, act, border, rd_add_incl, ← dotProduct_mulVec, cancel, add_comm]

omit [NeZero q] in
/-- PAPER. P04, after Definition 3.1: for `k = 1`, re-randomization adds `⟨a, v⟩` to the last entries, with one uniform
vector `v`. -/
theorem rerand_one [NeZero q] (μ : Measure (ρ → Sample 1 n q)) [Countable ρ] [SFinite μ] :
    rerand μ = (μ.prod (uniformOn Set.univ)).map
      fun x l => ((x.1 l).1, (x.1 l).2 + incl ((x.1 l).1 ⬝ᵥ (x.2 : Fin 1 × Fin n → ZMod q))) := by
  have column : Set.BijOn (fun u => border (u, 1)) Set.univ (Tri 1 n q) := by
    refine ⟨fun u _ => border_mem (fun _ _ _ => rfl) u, fun u _ u' _ e => ?_, fun E hE => ?_⟩
    · exact funext fun a => congrFun₂ e (.inl a) (.inr ())
    · obtain ⟨⟨u, U₀⟩, ⟨-, hU⟩, rfl⟩ := bijOn_border.surjOn hE
      obtain rfl : U₀ = 1 := ext fun a b => hU a b (Subsingleton.elim b.1 a.1).le
      exact ⟨u, trivial, rfl⟩
  rw [rerand, ← uniformOn_map_bijOn column, Measure.map_map_prod_right _ _ .of_discrete (by fun_prop)]
  congr 1 with x l : 2
  simp [act, border]

private theorem map_rdLast_rerand (μ : Measure (Fin m → Sample k n q)) :
    (rerand μ).map (fun ϱ l => rdLast (ϱ l)) =
      (μ.prod (uniformOn (Tri k n q))).map fun x l => rdLast (act (x.1 l) x.2) :=
  Measure.map_map (by fun_prop) (by fun_prop)

private theorem preserving_uniform {α : Type} [Finite α] [MeasurableSpace α] [DiscreteMeasurableSpace α] {f : α → α}
    (hf : f.Injective) : MeasurePreserving f (uniformOn Set.univ) (uniformOn Set.univ) :=
  ⟨.of_discrete, uniformOn_map_bijective (Finite.injective_iff_bijective.1 hf)⟩

/-- The pairs `(a, ⟨a, s⟩ + rd b)` that are formed from samples `(a, b)` and a vector `s`. -/
private noncomputable def withSecret (x : (Fin m → Sample k n q) × (Fin k × Fin n → ZMod q)) (l : Fin m) :
    Pair (Fin k × Fin n) q := ((x.1 l).1, (x.1 l).1 ⬝ᵥ x.2 + rd (x.1 l).2)

@[local fun_prop] private theorem measurable_dotProduct [Fintype ι] :
    Measurable fun p : (ι → ZMod q) × (ι → ZMod q) => p.1 ⬝ᵥ p.2 := .of_discrete

private theorem measurable_withSecret : Measurable (withSecret (k := k) (n := n) (q := q) (m := m)) := by
  unfold withSecret
  fun_prop

/-- Samples with uniform blocks become pairs with the uniform secret `U₀⁻¹ u`. -/
private theorem map_rdLast_rerand_pi (β : Measure (AddCircle (q : ℝ))) [IsProbabilityMeasure β] :
    (rerand (Measure.pi fun _ : Fin m => ((uniformOn Set.univ).prod β : Measure (Sample k n q)))).map
      (fun ϱ l => rdLast (ϱ l)) =
    ((Measure.pi fun _ : Fin m => (uniformOn Set.univ).prod β).prod (uniformOn Set.univ)).map withSecret := by
  have : IsProbabilityMeasure (uniformOn (Unitri k n q)) :=
    isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨1, fun _ _ _ => rfl⟩
  have measurable_border : Measurable (border (k := k) (n := n) (q := q)) := .of_discrete
  rw [map_rdLast_rerand, ← uniformOn_map_bijOn bijOn_border, ← uniformOn_prod,
    Measure.map_map_prod_right _ _ measurable_border (by fun_prop), ← Measure.prodAssoc_prod,
    Measure.map_map (by fun_prop) (by fun_prop)]
  refine Measure.map_prod_eq_of_ae _ _ (by fun_prop) ?_
  filter_upwards [ae_mem_uniformOn _] with U₀ hU
  have det : U₀.det = 1 := by simpa [border, det_fromBlocks_zero₂₁] using Tri.det (border_mem hU 0)
  have unit : IsUnit U₀ := (isUnit_iff_isUnit_det _).2 (det ▸ isUnit_one)
  have blocks : MeasurePreserving (· ᵥ* U₀) (uniformOn .univ) (uniformOn .univ) :=
    preserving_uniform (vecMul_injective_of_isUnit unit)
  have secret : MeasurePreserving (U₀⁻¹ *ᵥ ·) (uniformOn .univ) (uniformOn .univ) :=
    preserving_uniform (mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.2 unit))
  have both := (measurePreserving_pi _ _ fun _ : Fin m => blocks.prod (.id β)).prod secret
  conv_rhs => rw [← both.map_eq, Measure.map_map measurable_withSecret both.measurable]
  congr 1 with x l : 2
  simp [withSecret, rdLast, act, border, MeasurableEquiv.prodAssoc, rd_add_incl, ← dotProduct_mulVec,
    mul_nonsing_inv _ (det ▸ isUnit_one), add_comm]

private theorem preserving_rd : MeasurePreserving (rd (q := q)) AddCircle.haarAddCircle (uniformOn Set.univ) := by
  refine ⟨measurable_rd, Measure.eq_uniformOn_univ _ fun a b => ?_⟩
  rw [Measure.map_apply measurable_rd .of_discrete, Measure.map_apply measurable_rd .of_discrete,
    ← measure_preimage_add_right _ (incl (b - a)) (rd ⁻¹' {b})]
  congr 1 with x
  simp [rd_add_incl, ← eq_sub_iff_add_eq]

/-- PAPER. P04 Lemma 3.2, part (b); `lwe` takes the width `α q`, which is `√Ω` for `α = √Ω/q`. -/
theorem mi_lwe {q : ℕ} [NeZero q] (m : ℕ) {Ω : ℝ} (hΩ : 0 < Ω) :
    (rerand (Measure.pi fun _ : Fin m => topHybrid k n q Ω)).map (fun ϱ l => rdLast (ϱ l)) =
      lwe (Fin k × Fin n) m q √Ω ∧
    (rerand (Measure.pi fun _ : Fin m => uniformSample k n q)).map (fun ϱ l => rdLast (ϱ l)) = uniformOn Set.univ := by
  constructor
  · let U : Measure (Fin k × Fin n → ZMod q) := uniformOn Set.univ
    have sample :=
      (MeasurePreserving.id U).prod (AddCircle.measurable_mk' (a := q).measurePreserving (Common.realGaussian √Ω))
    have all := ((measurePreserving_pi _ _ fun _ : Fin m => sample).prod (.id U)).comp Measure.measurePreserving_swap
    rw [topHybrid_eq hΩ, map_rdLast_rerand_pi, ← all.map_eq, Measure.map_map measurable_withSecret all.measurable, lwe]
    congr 1 with x l : 2
    simp [withSecret, rd_coe]
  · rw [uniformSample, map_rdLast_rerand_pi]
    refine Measure.map_prod_eq_of_ae _ _ measurable_withSecret (.of_forall fun s => ?_)
    have shift : Function.Injective fun p : Pair (Fin k × Fin n) q => (p.1, p.1 ⬝ᵥ s + p.2) := fun x y h => by
      obtain ⟨first, second⟩ := Prod.mk.inj h
      exact Prod.ext first (by rwa [first, add_right_inj] at second)
    have rounded :=
      (MeasurePreserving.id (uniformOn (Set.univ : Set (Fin k × Fin n → ZMod q)))).prod (preserving_rd (q := q))
    rw [uniformOn_prod, Set.univ_prod_univ] at rounded
    conv_rhs => rw [← Set.pi_univ (s := Set.univ), uniformOn_pi]
    exact (measurePreserving_pi _ _ fun _ : Fin m => (preserving_uniform shift).comp rounded).map_eq

/-! ## The matrix `E` of Lemma 3.3 -/

section
variable [Fintype ι] [DecidableEq ι] {F : Fam n ι} {l i : ℕ} {Z : Matrix ι ι ℤ} {w : ι → Fin n → ZMod q}

/-- The coefficient of `b`: `1` in block `k`. -/
private def Fam.atTop (k q : ℕ) (F : Fam n ι) (a : ι) : ZMod q := if F.lev a = k then 1 else 0

omit [DecidableEq ι] in
/-- If `z` is added to `y`, the homomorphisms `w` with coefficients `z` are added to the sample. -/
private theorem Fam.Valid.given_add (hF : F.Valid k)
    (hw : ∀ t b, F.lev b < k → (F.values k q *ᵥ (t ᵥ* F.res k w)) b = t b) (y : ι → ℝ) (z : ι → ℤ) :
    F.given k q (y + fun a => (z a : ℝ)) = (F.given k q y).map
      (Prod.map (· + (fun a => (z a : ZMod q)) ᵥ* F.res k w) (· + incl ((fun a => z a) ⬝ᵥ F.atTop k q))) := by
  rw [given, given, blocks_eq, blocks_eq, ← Measure.map_prod_map _ _ .of_discrete (measurable_add_const _),
    uniformOn_map_bijOn (bijOn_add_fiber (hw _) _)]
  congr 1
  · exact congrArg _ (fiber_congr fun b _ => by simp)
  · by_cases top : ∃ a, F.lev a = k
    · obtain ⟨a, ha⟩ := top
      have other (b) (hb : b ≠ a) : (z b : ZMod q) * F.atTop k q b = 0 := by
        rw [atTop, ite_eq_right fun e => hb (hF.top _ _ e ha), mul_zero]
      rw [dotProduct, Fintype.sum_eq_single a other, atTop, ite_eq_left ha, mul_one, incl_intCast,
        hF.last_of_eq ha, hF.last_of_eq ha, Measure.map_dirac, Pi.add_apply, AddCircle.coe_add]
    · rw [last_of_ne (not_exists.1 top), last_of_ne (not_exists.1 top), map_add_right_eq_self]

/-- The map that replaces `a_i` by `a_i + ∑ a_l(w_c) χ̂_c`, and `b` by `b + ∑ a_l(w_c) χ_c`. -/
private def Fam.period (k : ℕ) (F : Fam n ι) (Z : Matrix ι ι ℤ) (w : ι → Fin n → ZMod q) :=
  border ((F.values k q)ᵀ *ᵥ Z.map (↑) *ᵥ F.atTop k q, 1 + (F.values k q)ᵀ * Z.map (↑) * F.res k w)

omit [NeZero q] [DecidableEq ι] in
private theorem period_mem (hl : l < i) (hZ : ∀ a b, Z a b ≠ 0 → F.lev a = l ∧ F.lev b = i) :
    F.period k Z w ∈ Tri k n q := by
  refine border_mem (fun a b le => ?_) _
  have term (d c) : F.values k q c a * Z c d * F.res k w d b = 0 := by
    by_cases zero : Z c d = 0
    · simp [zero]
    · have := hZ c d zero
      simp only [Fam.res, of_apply]
      split_ifs <;> first | omega | simp
  simp [mul_apply, Finset.sum_mul, term]

omit [NeZero q] [DecidableEq ι] in
/-- If the sample has been formed from `y`, then `a_l(w_c) = ⟨y_l, w_c⟩ mod q`. -/
private theorem act_period (low : ∀ a b, ¬F.lev a < k → Z a b = 0) {r : ι → ℤ} {ϱ : Sample k n q}
    (hϱ : ϱ.1 ∈ F.fiber k q fun a => r a) : act ϱ (F.period k Z w) =
      Prod.map (· + (fun a => ((Zᵀ *ᵥ r) a : ZMod q)) ᵥ* F.res k w) (· + incl ((fun a => (Zᵀ *ᵥ r) a) ⬝ᵥ F.atTop k q))
        ϱ := by
  have values : ϱ.1 ᵥ* (F.values k q)ᵀ ᵥ* Z.map (↑) = fun a => ((Zᵀ *ᵥ r) a : ZMod q) := by
    refine .trans ?_ (castVec_mulVec (Int.castRingHom (ZMod q)) Zᵀ r).symm
    rw [transpose_map, mulVec_transpose]
    refine funext fun b => Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : F.lev c < k
    · rw [vecMul_transpose, hϱ c hc]; rfl
    · simp [low c b hc]
  simp only [act, Fam.period, border, toBlocks_fromBlocks₁₁, fromBlocks_apply₁₂, of_apply, vecMul_add, vecMul_one,
    ← vecMul_vecMul, dotProduct_mulVec, values, Prod.map]

/-- The steps of the proof of Lemma 3.3, on bases of the lattices `Λ_i`: for `z = ∑ Z a b • (b_a ⊗ b_b^*)`, the shear
`S_z` acts on the values of `y` on the bases as the matrix `T = 1 + Zᵀ`. It maps `𝒦` onto itself, and its action on `y`
is the action of an element of `𝒰` on the sample. -/
theorem hybrid_map_act {F : Fam n ι} (hF : F.Valid k) {l i : ℕ} (hl : l < i) (Z : Matrix ι ι ℤ)
    (hZ : ∀ a b, Z a b ≠ 0 → F.lev a = l ∧ F.lev b = i) {T : Matrix ι ι ℝ} (eT : T = 1 + (Z.map (↑))ᵀ) {s}
    (es : s = {a | F.lev a = k}) : IsUnit T.det ∧
    (∀ y : ι → ℝ, (∀ a ∉ s, (round (y a) : ℝ) = y a) ↔ ∀ a ∉ s, (round ((T *ᵥ y) a) : ℝ) = (T *ᵥ y) a) ∧
    ∃ E ∈ Tri k n q, ∀ Ω Ω', (dgauss s Ω).map (T *ᵥ ·) = dgauss s Ω' →
      (hybrid k q F Ω).map (act · E) = hybrid k q F Ω' := by
  subst es
  have low (a b) (ha : ¬F.lev a < k) : Z a b = 0 := by
    by_contra h
    have := hZ a b h
    have := hF.lev_le b
    omega
  have sq_zero : Z * Z = 0 := ext fun a b => Finset.sum_eq_zero fun c _ => by
    by_contra h
    have := hZ a c (left_ne_zero_of_mul h)
    have := hZ c b (right_ne_zero_of_mul h)
    omega
  have inverse : (1 + ((-Z).map (↑))ᵀ) * T = 1 := by
    have cast : Z.map (↑) * Z.map (↑) = (0 : Matrix ι ι ℝ) := by
      simpa [sq_zero] using (Matrix.map_mul (L := Z) (M := Z) (f := Int.castRingHom ℝ)).symm
    simp [eT, add_mul, mul_add, Matrix.map_neg, ← transpose_mul, cast]
  have into {X : Matrix ι ι ℤ} (low : ∀ a b, ¬F.lev a < k → X a b = 0) {y : ι → ℝ}
      (hy : ∀ a ∉ {a | F.lev a = k}, (round (y a) : ℝ) = y a) (a) (ha : a ∉ {a | F.lev a = k}) :
      (round (((1 + (X.map (↑))ᵀ) *ᵥ y) a) : ℝ) = ((1 + (X.map (↑))ᵀ) *ᵥ y) a := by
    rw [add_mulVec, one_mulVec, Pi.add_apply, ← transpose_map, round_mulVec hy fun c hc => low c a (Eq.not_lt hc),
      round_add_intCast, Int.cast_add, hy a ha]
  obtain ⟨w, hw⟩ := hF.exists_dual q
  refine ⟨isUnit_det_of_left_inverse inverse, fun y => ⟨fun hy => eT ▸ into low hy, fun hy => ?_⟩,
    F.period k Z w, period_mem hl hZ, fun Ω Ω' image => ?_⟩
  · simpa only [mulVec_mulVec, inverse, one_mulVec] using into (X := -Z) (fun a b ha => neg_eq_zero.2 (low a b ha)) hy
  rw [hybrid_eq, hybrid_eq, ← image, Measure.bind_map _ (by fun_prop) Fam.measurable_given,
    Measure.map_bind _ Fam.measurable_given (by fun_prop)]
  refine Measure.bind_congr_right ?_
  filter_upwards [ae_dgauss_int _ Ω] with y hy
  have shear : T *ᵥ y = y + fun b => ((Zᵀ *ᵥ fun c => round (y c)) b : ℝ) := by
    ext b
    rw [eT, add_mulVec, one_mulVec, Pi.add_apply, ← transpose_map,
      round_mulVec hy fun c hc => low c b (Eq.not_lt hc), Pi.add_apply]
  rw [shear, hF.given_add hw]
  refine Measure.map_congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_mem_uniformOn (F.blocks k q y))] with ϱ hϱ
  exact act_period low (F.blocks_eq y ▸ hϱ)

end

/-! ## Section 3.2: the addition of noise -/

/-- A Gaussian of width `w` is added to the last entry. -/
private noncomputable def noisy (w : ℝ) (R : Measure (Sample k n q)) : Measure (Sample k n q) :=
  (R.prod (Common.realGaussian w)).map fun x => (x.1.1, x.1.2 + (x.2 : ℝ))

private instance (w : ℝ) (R : Measure (Sample k n q)) [IsProbabilityMeasure R] : IsProbabilityMeasure (noisy w R) := by
  unfold noisy
  infer_instance

/-- P04, after Definition 3.5: adding noise to the last entry commutes with the multiplication by an element of `𝒰`. -/
private theorem noisy_act (w : ℝ) (R : Measure (Sample k n q)) [IsProbabilityMeasure R] (E) :
    noisy w (R.map (act · E)) = (noisy w R).map (act · E) := by
  rw [noisy, noisy, Measure.map_map_prod_left _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1 with x : 1
  simp [act, add_right_comm]

private theorem noisy_prod (w : ℝ) (ν : Measure (AddCircle (q : ℝ))) [IsProbabilityMeasure ν] :
    noisy w (((uniformOn Set.univ).prod ν : Measure (Sample k n q))) =
      (uniformOn Set.univ).prod ((ν.prod (Common.realGaussian w)).map fun x => x.1 + (x.2 : AddCircle (q : ℝ))) := by
  have add : Measurable fun x : AddCircle (q : ℝ) × ℝ => x.1 + (x.2 : AddCircle (q : ℝ)) := by fun_prop
  have : SFinite ν := inferInstance
  have : SFinite (Common.realGaussian w) := inferInstance
  exact (((MeasurePreserving.id _).prod (add.measurePreserving _)).comp (measurePreserving_prodAssoc ..)).map_eq

private theorem noisy_uniform (w : ℝ) : noisy w (uniformSample k n q) = uniformSample k n q := by
  rw [uniformSample, noisy_prod]
  refine congrArg _ (Measure.map_prod_eq_of_ae _ _ (by fun_prop) (.of_forall fun e => ?_))
  exact map_add_right_eq_self AddCircle.haarAddCircle (e : AddCircle (q : ℝ))

private theorem noisy_top {Ω : ℝ} (hΩ : 0 < Ω) (w : ℝ) : noisy w (topHybrid k n q Ω) = topHybrid k n q (Ω + w ^ 2) := by
  rw [topHybrid_eq hΩ, topHybrid_eq (by positivity), noisy_prod,
    Measure.map_map_prod_left _ _ AddCircle.measurable_mk' (by fun_prop)]
  conv_rhs => rw [← sq_sqrt hΩ.le, ← realGaussian_conv, Measure.conv,
    Measure.map_map AddCircle.measurable_mk' measurable_add]
  rfl

/-- A Gaussian of width `w` is added to the last entry, and `rd` is applied. -/
@[expose] noncomputable def roundNoisy (w : ℝ) (R : Measure (Sample k n q)) : Measure (Pair (Fin k × Fin n) q) :=
  (R.prod (Common.realGaussian w)).map fun x => (x.1.1, rd (x.1.2 + (x.2 : ℝ)))

/-- Lists of `m` samples whose last entries lie in `ℤ_q` are re-randomized. -/
@[expose] noncomputable def rerandPairs (μ : Measure (Fin m → Pair (Fin k × Fin n) q)) :
    Measure (Fin m → Pair (Fin k × Fin n) q) :=
  (μ.prod (uniformOn (Tri k n q))).map fun x j =>
    ((x.1 j).1 ᵥ* x.2.toBlocks₁₁, (x.1 j).2 + (x.1 j).1 ⬝ᵥ fun b => x.2 (.inl b) (.inr ()))

/-- `rd` may be applied before the re-randomization. -/
private theorem map_rdLast_rerand_comm (μ : Measure (Fin m → Sample k n q)) [SFinite μ] :
    (rerand μ).map (fun ϱ j => rdLast (ϱ j)) = rerandPairs (μ.map fun ϱ j => rdLast (ϱ j)) := by
  rw [map_rdLast_rerand, rerandPairs, Measure.map_map_prod_left _ _ (by fun_prop) .of_discrete]
  congr 1 with x j : 2
  simp [rdLast, act, rd_add_incl]

private theorem rerandPairs_roundNoisy (w : ℝ) (R : Measure (Sample k n q)) [IsProbabilityMeasure R] :
    rerandPairs (.pi fun _ : Fin m => roundNoisy w R) =
      (rerand (Measure.pi fun _ => noisy w R)).map fun ϱ j => rdLast (ϱ j) := by
  have rounded : roundNoisy w R = (noisy w R).map rdLast := by
    rw [noisy, Measure.map_map measurable_rdLast (by fun_prop)]
    rfl
  rw [map_rdLast_rerand_comm, Measure.pi_map_pi fun _ => measurable_rdLast.aemeasurable, rounded]

/-- LWE samples with errors of the widths `w' ≤ w`. -/
private theorem tv_lwe [Fintype ι] {w w' : ℝ} (h₀ : 0 < w') (h : w' ≤ w) :
    (lwe ι m q w').totalVariation (lwe ι m q w) ≤ 1 - (w' / w) ^ m := by
  have := measurable_round
  refine (Measure.tv_map_le _ _ (by fun_prop)).trans ((tv_le_of_smul_le (c := (w' / w).toNNReal ^ m) ?_).trans_eq ?_)
  · rw [← Measure.prod_smul_right]
    exact Measure.prod_mono le_rfl (smul_pi_gaussW_le _ h₀ h m)
  · rw [NNReal.coe_pow, coe_toNNReal _ (div_pos h₀ (h₀.trans_le h)).le]

/-! ## The distinguisher -/

private theorem meas_bernoulliReal {X : Type} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) :
    PMF.Meas fun x => PMF.bernoulliReal (f x) := by
  rintro (_ | _) <;> simp only [PMF.bernoulliReal, PMF.ofFintype_apply, Bool.cond_true, Bool.cond_false] <;> fun_prop

namespace Par

variable {P : Par} {O : Oracle P.Query} [Fintype ι] [DecidableEq ι]

/-- `rd` may be applied before the re-randomization. -/
theorem queryLaw_eq_pairs (c : ℕ) (l : Fin P.m → P.Sample) : P.queryLaw c l = rerandPairs (.pi fun j =>
    (Common.realGaussian (P.α * P.q * √(c / P.cs))).map fun g : ℝ =>
      ((l j).1, rd ((l j).2 + (g : AddCircle (P.q : ℝ))))) := by
  rw [queryLaw, map_rdLast_rerand_comm, Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.pi_map_pi fun j => by fun_prop]
  rfl

private theorem queryLaw_eq (c : ℕ) (l : Fin P.m → P.Sample) : P.queryLaw c l =
    ((Measure.pi fun _ => Common.realGaussian (P.α * P.q * √(c / P.cs))).prod (uniformOn (Tri P.k P.n P.q))).map
      fun x j =>
      rdLast (act ((l j).1, (l j).2 + (x.1 j : ℝ)) x.2) := by
  rw [queryLaw, map_rdLast_rerand, Measure.map_map_prod_left _ _ (by fun_prop) (by fun_prop)]

instance (c : ℕ) (l : Fin P.m → P.Sample) : IsProbabilityMeasure (P.queryLaw c l) := by
  rw [queryLaw_eq]
  infer_instance

private theorem measurable_queryLaw (c : ℕ) : Measurable (P.queryLaw c) := by
  rw [funext (queryLaw_eq c)]
  exact Measure.measurable_map_right _ (by fun_prop)

private theorem measurable_integral_queryLaw (c : ℕ) : Measurable fun l => ∫ x, O.pr x ∂P.queryLaw c l :=
  Measure.measurable_integral_left (measurable_queryLaw c) .of_discrete

theorem integral_pr_mem (μ : Measure P.Query) [IsProbabilityMeasure μ] : ∫ x, O.pr x ∂μ ∈ Set.Icc (0 : ℝ) 1 :=
  Measure.integral_mem_Icc _ fun x => ⟨O.nonneg x, O.le_one x⟩

private theorem measurable_callPr : ∀ t, Measurable (P.callPr O · t)
  | (some c, _) => (measurable_integral_queryLaw c).comp (by fun_prop)
  | (none, _) => measurable_const

private theorem meas_answers : PMF.Meas fun ϱ => PMF.pi fun t => PMF.bernoulliReal (P.callPr O ϱ t) :=
  .pi fun t => meas_bernoulliReal (measurable_callPr t)

theorem measurable_distinguish : Measurable (P.distinguish O) := meas_answers.pr _

theorem distinguish_mem (ϱ) : P.distinguish O ϱ ∈ Set.Icc (0 : ℝ) 1 :=
  PMF.pr_mem_Icc ..

theorem acc_mem {R : Measure P.Sample} (h : R Set.univ ≤ 1) : P.acc O R ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsFiniteMeasure R := ⟨h.trans_lt ENNReal.one_lt_top⟩
  have mass : (Measure.pi fun _ : P.Place => R) Set.univ ≤ 1 :=
    (Measure.pi_univ _).trans_le (Finset.prod_le_one fun _ _ => h)
  refine ⟨integral_nonneg fun ϱ => (distinguish_mem ϱ).1, le_trans ?_ (ENNReal.toReal_mono ENNReal.one_ne_top mass)⟩
  simpa [acc, Measure.real] using integral_mono_of_nonneg (.of_forall fun ϱ => (distinguish_mem ϱ).1)
    (integrable_const 1) (.of_forall fun ϱ => (distinguish_mem ϱ).2)

theorem acc_hybrid_mem (F : Fam P.n ι) (Ω : Matrix ι ι ℝ) : P.acc O (hybrid P.k P.q F Ω) ∈ Set.Icc (0 : ℝ) 1 :=
  acc_mem (hybrid_univ_le F Ω)

theorem measurable_acc_hybrid (F : Fam P.n ι) : Measurable fun Ω => P.acc O (hybrid P.k P.q F Ω) :=
  have (Ω : Matrix ι ι ℝ) : IsFiniteMeasure (hybrid P.k P.q F Ω) := ⟨(hybrid_univ_le F Ω).trans_lt ENNReal.one_lt_top⟩
  Measure.measurable_integral_left (measurable_measure_pi fun _ => measurable_hybrid F) measurable_distinguish

variable (P) in
/-- The distribution of the query of a call, for samples with distribution `R`. -/
@[expose] noncomputable def queries (R : Measure P.Sample) : Option (Fin (P.cs + 1)) → Measure P.Query
  | some c => rerandPairs (.pi fun _ => roundNoisy (P.α * P.q * √(c / P.cs)) R)
  | none => uniformOn Set.univ

variable (R : Measure P.Sample) [IsProbabilityMeasure R]

instance : ∀ c, IsProbabilityMeasure (P.queries R c)
  | some _ => by
    unfold queries rerandPairs roundNoisy
    infer_instance
  | none => inferInstanceAs (IsProbabilityMeasure (uniformOn Set.univ))

private theorem bind_queryLaw (c : Fin (P.cs + 1)) :
    (Measure.pi fun _ => R).bind (P.queryLaw c) = P.queries R (some c) := by
  let w := P.α * P.q * √(c / P.cs)
  have sample : MeasurePreserving (fun x : P.Sample × ℝ => (x.1.1, x.1.2 + (x.2 : ℝ))) (R.prod (Common.realGaussian w))
      (noisy w R) := ⟨by fun_prop, rfl⟩
  have list := (measurePreserving_pi _ _ fun _ : Fin P.m => sample).comp (measurePreserving_zip _ _)
  have all := (list.prod (.id (uniformOn (Tri P.k P.n P.q)))).comp (measurePreserving_prodAssoc ..).symm
  rw [queries, rerandPairs_roundNoisy, map_rdLast_rerand, ← all.map_eq, Measure.map_map (by fun_prop) all.measurable,
    Measure.map_prod_eq_bind _ _ (.comp (by fun_prop) all.measurable), funext (queryLaw_eq c)]
  rfl

private theorem avg_answer (c : Fin (P.cs + 1)) :
    (PMF.avg (Measure.pi fun _ => R) fun l => .bernoulliReal (∫ x, O.pr x ∂P.queryLaw c l)) =
      .bernoulliReal (∫ x, O.pr x ∂P.queries R (some c)) := by
  refine PMF.ext_bool ?_
  simp only [PMF.pr_avg _ (meas_bernoulliReal (measurable_integral_queryLaw c)),
    PMF.pr_bernoulliReal (integral_pr_mem _)]
  rw [← bind_queryLaw, (Measure.integral_bind_eq (measurable_queryLaw c) (bind_queryLaw R c ▸ .of_finite)).2]

/-- The answers to `m_*` independent samples are independent. -/
theorem acc_eq_queries : P.acc O R =
    (PMF.pi fun t : P.Call => PMF.bernoulliReal (∫ x, O.pr x ∂P.queries R t.1)).prob {β | P.Accepts β} := by
  refine (PMF.pr_avg _ meas_answers _).symm.trans (congrArg (PMF.prob · _) (PMF.ext fun β => ?_))
  let answer (t : Fin (P.cs + 1) × Fin P.rs) (l : Fin P.m → P.Sample) :=
    PMF.bernoulliReal (∫ x, O.pr x ∂P.queryLaw t.1 l) (β (some t.1, t.2))
  have measurable (t) : Measurable (answer t) := meas_bernoulliReal (measurable_integral_queryLaw _) _
  have product : Measurable fun L : _ → _ => ∏ t, answer t (L t) :=
    Finset.measurable_prod _ fun t _ => (measurable t).comp (measurable_pi_apply t)
  have lists := ((map_pi_curry R).lintegral_comp product).trans (lintegral_pi_prod _ measurable)
  rw [PMF.avg_apply _ meas_answers]
  simp only [PMF.pi_apply, Fintype.prod_prod_type, Fintype.prod_option, callPr, ← avg_answer,
    PMF.avg_apply _ (meas_bernoulliReal (measurable_integral_queryLaw _))]
  simp only [← Fintype.prod_prod_type']
  exact (lintegral_const_mul _ (product.comp (map_pi_curry R).measurable)).trans (congrArg _ lists)

/-- PAPER. P04 (3.2), first assertion, for all distributions of samples. -/
theorem acc_close {R : Measure P.Sample} [IsProbabilityMeasure R] {R' : Measure P.Sample} [IsProbabilityMeasure R']
    {ε : ℝ} (h : R.totalVariation R' ≤ ε) :
    |P.acc O R - P.acc O R'| ≤ P.ms * ε :=
  calc _ ≤ (Measure.pi fun _ : P.Place => R).totalVariation (Measure.pi fun _ => R') :=
    Measure.abs_integral_sub_le_tv _ _
        measurable_distinguish (fun ϱ => (distinguish_mem ϱ).1) fun ϱ => (distinguish_mem ϱ).2
    _ ≤ ∑ _ : P.Place, R.totalVariation R' := Measure.tv_pi_le ..
    _ = P.ms * R.totalVariation R' := by simp [ms, mul_assoc]
    _ ≤ P.ms * ε := mul_le_mul_of_nonneg_left h P.ms.cast_nonneg

theorem acc_act {E} (hE : E ∈ Tri P.k P.n P.q) : P.acc O (R.map (act · E)) = P.acc O R := by
  have : IsProbabilityMeasure (R.map (act · E)) := inferInstance
  have same : P.queries (R.map (act · E)) = P.queries R := by
    ext1 (_ | c)
    · rfl
    · rw [queries, queries, rerandPairs_roundNoisy, rerandPairs_roundNoisy, noisy_act,
        ← Measure.pi_map_pi fun _ => by fun_prop, mi_shear _ hE]
  rw [acc_eq_queries, acc_eq_queries, same]

/-! ## Lemma 3.6 -/

/-- An event that holds only if one of the `c_* + 2` fractions deviates from its expectation by at least `1/(8p)` has
probability at most `1/8`. -/
private theorem pr_le_of_deviates {μ : Option (Fin (P.cs + 1)) → ℝ} (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1)
    {A : Set (P.Call → Bool)} (h : ∀ β, (∀ c, |P.frac β c - μ c| < 1 / (8 * P.p : ℝ)) → β ∉ A) :
    (PMF.pi fun t : P.Call => PMF.bernoulliReal (μ t.1)).prob A ≤ 1 / 8 := by
  have group (c) : (PMF.pi fun t : P.Call => PMF.bernoulliReal (μ t.1)).map (fun β => List.ofFn fun r => β (c, r)) =
      (PMF.bernoulliReal (μ c)).samples P.rs := by
    rw [PMF.samples, ← PMF.map_pi_injective (fun t : P.Call => PMF.bernoulliReal (μ t.1)) (Prod.mk_right_injective c),
      PMF.map_comp]
    rfl
  have hoeffding : -2 * (1 / (8 * P.p) : ℝ) ^ 2 * P.rs = -P.rs / (32 * P.p ^ 2) := by field
  have exponent : -P.rs / (32 * P.p ^ 2 : ℝ) = -Nat.clog 2 (16 * (P.cs + 2)) := by
    simp only [rs]
    push_cast
    field
  have each : 2 * exp (-P.rs / (32 * P.p ^ 2)) ≤ 1 / (8 * (P.cs + 2)) := by
    grw [exponent, (exp_neg_le_half_pow le_rfl).trans_eq (half_pow_eq _), ← Nat.cast_le_two_pow_clog]
    exact le_of_eq (by push_cast; field_simp; norm_num)
  refine (PMF.pr_le_of_fractions (s := .univ) (t := 1 / (8 * P.p)) (fun c _ => group c) (by positivity) fun β near =>
    h β (by simpa [frac, List.count, List.countP_ofFn, PMF.pr_bernoulliReal (hμ _)] using near)).trans ?_
  grw [hoeffding, each, Finset.card_univ, Fintype.card_option, Fintype.card_fin]
  exact le_of_eq (by push_cast; field_simp; ring)

private theorem accepts_iff {β} : P.Accepts β ↔ ∃ c, 1 / (2 * P.p : ℝ) ≤ |(P.frac β (some c) : ℝ) - P.frac β none| :=
  exists_congr fun c => by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    rfl

@[sign] private theorem one_le_cs : 1 ≤ P.cs := Nat.mul_pos (Nat.mul_pos four_pos P.one_le_m) P.one_le_p

/-- The number `c` with `Ω + w² c / c_* ∈ (w² (1 - 1/c_*), w²]`. -/
private theorem exists_window {Ω w : ℝ} (hw : 0 < w) (h₀ : 0 < Ω) (h : Ω ≤ w ^ 2) : ∃ c : Fin (P.cs + 1),
    w ^ 2 * (1 - 1 / P.cs) < Ω + (w * √(c / P.cs)) ^ 2 ∧ Ω + (w * √(c / P.cs)) ^ 2 ≤ w ^ 2 := by
  have steps : P.cs * (w ^ 2 / P.cs) = w ^ 2 := by field_simp
  have step_pos : 0 < w ^ 2 / P.cs := by positivity
  obtain ⟨c, hc, below, above⟩ := exists_mul_le_lt (N := P.cs) step_pos (sub_nonneg.2 h) (by linarith)
  refine ⟨⟨c, Nat.lt_succ_of_le hc⟩, ?_⟩
  rw [mul_pow, sq_sqrt (by positivity), mul_sub, mul_one_div, mul_div_left_comm]
  constructor <;> linarith

/-- Rounded noise of width `√Ω'` in place of `w` changes `m` LWE samples by at most `m/c_* = 1/(4p)`. -/
private theorem tv_lwe_window {Ω' w : ℝ} (hw : 0 < w) (h₀ : 0 < Ω') (lower : w ^ 2 * (1 - 1 / P.cs) < Ω')
    (upper : Ω' ≤ w ^ 2) :
    (lwe (Fin P.k × Fin P.n) P.m P.q √Ω').totalVariation (lwe (Fin P.k × Fin P.n) P.m P.q w) ≤ 1 / (4 * P.p) := by
  have small : 1 / (P.cs : ℝ) ≤ 1 := by num
  have base : 0 ≤ 1 - 1 / (P.cs : ℝ) := sub_nonneg.2 small
  have ratio : √(1 - 1 / P.cs) ≤ √Ω' / w := by
    rw [le_div_iff₀ hw, ← sqrt_sq hw.le, ← sqrt_mul base, mul_comm]
    exact sqrt_le_sqrt lower.le
  calc _ ≤ 1 - (√Ω' / w) ^ P.m := tv_lwe (sqrt_pos.2 h₀) (sqrt_le_iff.2 ⟨hw.le, upper⟩)
    _ ≤ 1 - √(1 - 1 / P.cs) ^ P.m := by gcongr
    _ = 1 - (1 - 1 / P.cs : ℝ) ^ (P.m / 2 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_mul_natCast base, one_div_mul_eq_div]
    _ ≤ 1 - (1 + -(1 / P.cs)) ^ P.m := by
      rw [← sub_eq_add_neg, ← rpow_natCast]
      gcongr 1 - ?_
      exact rpow_le_rpow_of_exponent_ge' base (sub_le_self _ (by positivity)) (by positivity)
        (half_le_self (by positivity))
    _ ≤ 1 - (1 + P.m * -(1 / P.cs)) := sub_le_sub_left (one_add_mul_le_pow (by linarith) P.m) 1
    _ = P.m / P.cs := by ring
    _ = 1 / (4 * P.p) := by
      simp only [cs]
      push_cast
      field

/-- For some `c`, the expectations of `μ̂_c` and `μ̂_u` differ by at least `3/(4p)`. -/
private theorem exists_means_differ (hO : P.Good O) {Ω : ℝ} (h₀ : 0 < Ω) (hΩ : Ω ≤ P.α ^ 2 * P.q ^ 2) :
    ∃ c, 3 / (4 * P.p : ℝ) ≤ |∫ x, O.pr x ∂P.queries (topHybrid P.k P.n P.q Ω) (some c) -
      ∫ x, O.pr x ∂P.queries (topHybrid P.k P.n P.q Ω) none| := by
  have hw : 0 < P.α * P.q := mul_pos P.α_pos q_pos
  have : IsProbabilityMeasure (topHybrid P.k P.n P.q Ω) := isProb_topHybrid h₀
  have lwe_prob (w) : IsProbabilityMeasure (lwe (Fin P.k × Fin P.n) P.m P.q w) := by unfold lwe; infer_instance
  obtain ⟨c, lower, upper⟩ := exists_window (P := P) hw h₀ (by rwa [mul_pow])
  have pos : 0 < Ω + (P.α * P.q * √(c / P.cs)) ^ 2 := by positivity
  have near := (Measure.abs_integral_sub_le_tv _ _ .of_discrete O.nonneg O.le_one).trans
    (tv_lwe_window hw pos lower upper)
  refine ⟨c, ?_⟩
  rw [queries, queries, rerandPairs_roundNoisy, noisy_top h₀, (mi_lwe P.m pos).1]
  have quarters : 3 / (4 * P.p : ℝ) = 1 / P.p - 1 / (4 * P.p) := by ring
  have triangle := abs_sub_le (∫ x, O.pr x ∂lwe _ P.m P.q (P.α * P.q))
    (∫ x, O.pr x ∂lwe _ P.m P.q √(Ω + (P.α * P.q * √(c / P.cs)) ^ 2)) (∫ x, O.pr x ∂uniformOn Set.univ)
  rw [abs_sub_comm] at near
  linarith [show 1 / (P.p : ℝ) ≤ |_ - _| from hO]

/-- PAPER. P04 Lemma 3.6. -/
theorem lem_window : P.acc O (uniformSample P.k P.n P.q) ≤ 1 / 8 ∧
    (P.Good O → ∀ Ω : ℝ, 0 < Ω → Ω ≤ P.α ^ 2 * P.q ^ 2 → 7 / 8 ≤ P.acc O (topHybrid P.k P.n P.q Ω)) := by
  constructor
  · have same (c) : P.queries (uniformSample P.k P.n P.q) (some c) = P.queries (uniformSample P.k P.n P.q) none := by
      rw [queries, rerandPairs_roundNoisy, noisy_uniform, (mi_lwe P.m one_pos).2, queries]
    rw [acc_eq_queries]
    refine pr_le_of_deviates (fun c => integral_pr_mem _) fun β near accepts => ?_
    obtain ⟨c, far⟩ := accepts_iff.1 accepts
    refine far.not_gt ?_
    calc |(P.frac β (some c) : ℝ) - P.frac β none| < 1 / (8 * P.p) + 1 / (8 * P.p) :=
          (abs_sub_le ..).trans_lt (add_lt_add (same c ▸ near (some c)) ((abs_sub_comm ..).trans_lt (near none)))
      _ = 1 / (4 * P.p) := by ring
      _ ≤ 1 / (2 * P.p) := by gcongr; norm_num
  · intro hO Ω h₀ hΩ
    have : IsProbabilityMeasure (topHybrid P.k P.n P.q Ω) := isProb_topHybrid h₀
    let μ (c) := ∫ x, O.pr x ∂P.queries (topHybrid P.k P.n P.q Ω) c
    obtain ⟨c, far⟩ := exists_means_differ hO h₀ hΩ
    rw [acc_eq_queries, ← compl_compl {β | P.Accepts β}, PMF.pr_compl, le_sub_comm]
    refine (pr_le_of_deviates (fun c => integral_pr_mem _) fun β near rejects => ?_).trans (by norm_num)
    refine rejects (accepts_iff.2 ⟨c, ?_⟩)
    calc 1 / (2 * P.p : ℝ) = 3 / (4 * P.p) - 1 / (8 * P.p) - 1 / (8 * P.p) := by ring
      _ ≤ |(P.frac β (some c) : ℝ) - P.frac β none| := by
        have listed := abs_sub_le (μ (some c)) (P.frac β (some c)) (μ none)
        have uniform := abs_sub_le (P.frac β (some c) : ℝ) (P.frac β none) (μ none)
        linarith [abs_sub_comm (μ (some c)) (P.frac β (some c)), near (some c), near none]

end Par

end QL.P04
