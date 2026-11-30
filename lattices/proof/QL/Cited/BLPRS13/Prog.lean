/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.BLPRS13.Cells
public import QL.Cited.BLPRS13.Switch
public import QL.Cited.BLPRS13.Main
public import QL.Data.Index.Strings
import QL.Prob.Measure.Kernel
import QL.Prob.Pmf.Indep
import QL.Prob.Measure.Interval
import QL.Data.ZModule.Vectors

/-! # BLPRS13: the random maps of Corollary 3.2 and Theorem 4.1 as programs over real numbers

For each map: the program, the proof that it carries out the map, the widths of its discrete Gaussians, and the rule
that it is written in polynomial time. Squares of widths are given as rational numbers. -/

public section

namespace QL.BLPRS

open MeasureTheory Matrix Common Real

variable {k m n q t : ℕ}

private theorem sqrt_sq_mul (a : ℕ) (ρ : ℚ) : √((a ^ 2 * ρ : ℚ) : ℝ) = a * √ρ := by
  push_cast
  rw [sqrt_mul (sq_nonneg _), sqrt_sq a.cast_nonneg]

private theorem floor_eq_of_eq {a : ℝ} (b : ℤ) (h : a = b) : ⌊a⌋ = b := h ▸ Int.floor_intCast b

/-! ## Corollary 3.2 -/

derive_poly switchProg given unary m, unary n

theorem wide_switchProg {q' : ℕ} {ρ B₂ : ℚ} {w : ℝ} (h : w ≤ q' ^ 2 * ρ) : (switchProg m n q q' ρ B₂).Above w := by
  simp [switchProg, h]

theorem impl_switchProg [NeZero q] (q' : ℕ) [NeZero q'] {ρ : ℚ} (hρ : 0 < ρ) (B₂ : ℚ) :
    Impl (switchProg m n q q' ρ B₂) get get (switchAll (q := q) (m := m) (n := n) q' √ρ √B₂) := by
  refine impl_after_reduce fun x => ?_
  rw [map_ofSlots_cells, switchAll, switchEach]
  congr 1 with i : 1
  have center (j : Fin n) : ev (Pi.single (i, j.succ) (q' / q : ℚ)) (toSlots x) + (0 : ℚ) =
      q' * (((x i).1 j).val / q : ℝ) := by
    simp [-ZMod.natCast_val, div_mul_eq_mul_div, mul_div_assoc]
  rw [residues_disc, law_gauss, map_coe_add, funext center, sqrt_sq_mul, Rat.cast_mul,
    sqrt_mul (Rat.cast_nonneg.2 hρ.le), switch, map_snd_choices_one (sqrt_pos.2 (Rat.cast_pos.2 hρ)),
    PMF.toMeasure_map _ _ (measurable_of_countable _)]
  simpa [Prod.map_def] using Measure.map_prod_map _ (realGaussian (√ρ * √B₂)) measurable_id (measurable_add_coe (x i).2)

/-! ## Lemma 4.3 -/

theorem impl_firstProg [NeZero q] (h : n ≤ m) (c : FirstCoins k n q) :
    Impl (firstProg h (complete c.vec) c) get get fun x => .dirac (first h c x) := by
  refine impl_after_reduce fun x => ?_
  rw [map_ofSlots_cells, ← Measure.pi_dirac]
  congr 1 with i : 1
  let entry (j : Fin (k + 1)) : ℤ := if i.1 = 0 then (c.vec j).val else
    ∑ l : Fin k, (complete c.vec j l.succ).val * ((x (i.castLE h)).1 l).val + (complete c.vec j 0 * c.fresh i).val
  rw [residues_keep (w := entry) fun j => by by_cases hi : i.1 = 0 <;> simp [entry, hi, -ZMod.natCast_val], law_keep,
    Measure.map_dirac' AddCircle.measurable_mk', Measure.dirac_prod_dirac]
  congr 1
  refine Prod.ext (funext fun j => ?_) ?_ <;> by_cases hi : i.1 = 0
  · simp [first, entry, hi]
  · simp [first, enlarge, entry, hi, mulVec, dotProduct, Fin.sum_univ_succ, add_comm]
  · simp [first, hi, ZMod.toAddCircle_apply, -ZMod.natCast_val]
  · simp [first, enlarge, hi, ZMod.toAddCircle_apply, -ZMod.natCast_val]

@[simp] theorem wide_firstProg (h : n ≤ m) (U) (c : FirstCoins k n q) {w : ℝ} : (firstProg h U c).Above w := by
  simp [firstProg]

section
variable {Γ : Ctx} {k q : Γ.ι → ℕ}

derive_poly Primitive

@[poly] theorem poly_complete {a : ∀ i, Fin (k i + 1) → ZMod (q i)} (hq : Poly Γ q) (ha : Poly Γ a) :
    Poly Γ fun i => complete (a i) := by
  poly [complete, completeZ, bordered, linearIndependent_bordered]

end

derive_poly firstProg given unary k, unary m, unary n, q

/-! ## The tuples of extended LWE in registers -/

/-- A tuple from integers. -/
@[expose] def ofInts (w : ExtSlot k n t → ℤ) : Ext k n q t :=
  (fun j l => w (.inl (j, l)), fun i j => w (.inr (.inl (i, j))), fun i => w (.inr (.inr i)))

/-- The tuple that the registers hold. -/
@[expose] noncomputable def getExt (s : ℕ → ℝ) : Ext k n q t := ofInts (ints (ExtSlot k n t) s)

section
variable {I : Type} [Fintype I] (r : ExtSlot k n t → I → ℚ) (v : ExtSlot k n t → ℚ)

variable (q) in
/-- The tuple that the registers hold after a layer of affine forms. -/
private noncomputable def affineExt (u : I → ℝ) : Ext k n q t := ofInts fun a => ⌊ev (r a) u + v a⌋

private theorem measurable_affineExt : Measurable (affineExt q r v) :=
  (measurable_of_countable ofInts).comp (.of_eval fun _ => by fun_prop)

private theorem impl_affineExt [Enumeration I] :
    Impl (lay fun a => (r a, v a, .keep)) (regs I) getExt fun u => .dirac (affineExt q r v u) := by
  have floors : Measurable fun y : ExtSlot k n t → ℝ => (ofInts fun a => ⌊y a⌋ : Ext k n q t) :=
    (measurable_of_countable ofInts).comp (by fun_prop)
  refine ((impl_lay _).out floors).congr fun u => ?_
  rw [layLaw_keep, Measure.map_dirac' floors]
  rfl

end

/-- New registers, then the registers of a tuple. -/
private theorem impl_more_affineExt {I J : Type} [Enumeration I] [Enumeration J] [Fintype I] [Fintype J] [DecidableEq I]
    (c : J → Cell I) (r : ExtSlot k n t → I ⊕ J → ℚ) (v : ExtSlot k n t → ℚ) :
    Impl (lay (more c) ++ lay fun a => (r a, v a, .keep)) (regs I) getExt
      fun x => (layLaw c x).map (affineExt q r v ∘ Sum.elim x) := by
  refine ((impl_lay _).append (impl_affineExt r v)).congr fun x => ?_
  rw [Measure.bind_dirac_eq_map _ (measurable_affineExt r v), layLaw_more,
    Measure.map_map (measurable_affineExt r v) (measurable_sum_elim x)]

/-- After taking integer parts, the program `P` carries out `K`. -/
private theorem impl_after_floor [NeZero q] {Y : Type} [MeasurableSpace Y] {P : RProg} {c : (ℕ → ℝ) → Y}
    {F : (ExtSlot k n t → ℝ) → Measure Y} {K : Ext k n q t → Measure Y} (hP : Impl P (regs _) c F)
    (h : ∀ w : ExtSlot k n t → ℤ, F (fun i => w i) = K (ofInts w)) : Impl (floorProg (ExtSlot k n t) ++ P) getExt c K :=
  (impl_floorProg.pre hP).input (measurable_of_countable _) fun _ => h _

/-! ## Lemma 4.7 -/

section
variable [NeZero n]

/-- The matrix of `(g, g') ↦ V g + g'`, where `V` holds the absolute values of the entries of `U'`. -/
private noncomputable def hintMatrix (z : Fin n → Bool) : Matrix (Fin n) (Fin n ⊕ Fin n) ℝ :=
  fromCols ((binV (binU z)).map (↑)) 1

/-- `V g + g'` has the law of `f`. -/
private theorem map_hintMatrix (z : Fin n → Bool) {α₂ : ℚ} (hα : 0 < α₂) :
    (Measure.pi fun l => realGaussian √(hintWidth (binV (binU z)) α₂ l)).map (hintMatrix z *ᵥ ·) =
      normalVec (√α₂ ^ 2 • slack 2 (binU z)) := by
  have nonneg (l) : (0 : ℝ) ≤ hintWidth (binV (binU z)) α₂ l := by
    cases l with
    | inl _ => exact Rat.cast_nonneg.2 hα.le
    | inr i => exact Rat.cast_nonneg.2 (mul_nonneg hα.le (Int.cast_nonneg (binD_nonneg z i)))
  have blocks : (diagonal fun l => (hintWidth (binV (binU z)) α₂ l : ℝ)) =
      (α₂ : ℝ) • fromBlocks 1 0 0 (diagonal fun i => (binD (binV (binU z)) i : ℝ)) := by
    ext (l | l) (l' | l') <;> simp [hintWidth, diagonal_apply, one_apply]
  rw [← normalVec_diagonal, normalVec_map (posSemidef_diagonal_iff.2 fun _ => sq_nonneg _)]
  simp only [sq_sqrt (nonneg _), sq_sqrt (Rat.cast_nonneg.2 hα.le), blocks]
  simp [hintMatrix, slack_binU, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]

section
variable (z : Fin n → Bool) (x : Fin n → Pair k q) (g : Fin n ⊕ Fin n → ℝ)

private theorem ev_hintCenter (j : Fin n) :
    ev (hintCenter k q (binU z) (binV (binU z)) j) (Sum.elim (toSlots x) g) + (0 : ℚ) =
      ((q : ℝ) • ((binU z).map (↑) *ᵥ (fun j => (x j).2.rep) + hintMatrix z *ᵥ g)) j := by
  simp [hintCenter, hintMatrix, mulVec, dotProduct, mul_add, Finset.mul_sum, mul_assoc, add_assoc]

private theorem affineExt_hintRow [NeZero q] (y : Fin n → ℤ) :
    affineExt q (hintRow k q z (binU z)) (fun _ => 0) (Sum.elim (Sum.elim (toSlots x) g) fun j => y j) =
      (fun j => ∑ l, (binU z j l : ZMod q) • (x l).1, fun _ j => (y j : ZMod q), fun _ =>
        ⌊(fun j => (binVec z j : ℝ)) ⬝ᵥ ((fun j => (y j : ℝ)) - (q : ℝ) • (binU z).map (↑) *ᵥ fun j =>
          (x j).2.rep)⌋) := by
  refine Prod.ext (funext₂ fun j l => ?_) (Prod.ext (funext₂ fun i j => ?_) (funext fun i => ?_))
  · simp only [affineExt, ofInts, hintRow, Sum.elim_inl]
    rw [floor_eq_of_eq (∑ l', binU z j l' * ((x l').1 l).val) (by simp [-ZMod.natCast_val])]
    simp
  · simp [affineExt, ofInts, hintRow]
  · simp only [affineExt, ofInts, hintRow, Sum.elim_inr]
    congr 1
    simp [binVec, dotProduct, mulVec, Fintype.sum_prod_type, Finset.mul_sum, sub_eq_add_neg, mul_add,
      Finset.sum_add_distrib, mul_assoc, mul_left_comm]

end

theorem impl_hintProg [NeZero q] (z : Fin n → Bool) {α₂ : ℚ} (hα : 0 < α₂) :
    Impl (hintProg k q z (binU z) (binV (binU z)) α₂) get getExt
      (hint (k := k) (q := q) (binVec z) (binU z) 2 √α₂ √α₂) := by
  have round := impl_more_affineExt (q := q)
    (fun j : Fin n => (hintCenter k q (binU z) (binV (binU z)) j, 0, .disc (q ^ 2 * α₂))) (hintRow k q z (binU z))
    fun _ => 0
  refine (impl_reduceProg.pre ((impl_lay _).append round)).congr fun x => ?_
  have linear : Measurable (hintMatrix z *ᵥ ·) := by fun_prop
  have discrete : Measurable fun f : Fin n → ℝ =>
      (zGauss (q * √α₂) ((q : ℝ) • ((binU z).map (↑) *ᵥ (fun j => (x j).2.rep) + f))).toMeasure :=
    (isRandom_zGauss _).measurable.comp (by fun_prop)
  have widths : layLaw (fun l => ((0, 0, .gauss (hintWidth (binV (binU z)) α₂ l)) : Cell (Slot n k))) (toSlots x) =
      .pi fun l => realGaussian √(hintWidth (binV (binU z)) α₂ l) := by simp [layLaw]
  rw [layLaw_more, widths, Measure.bind_map _ (measurable_sum_elim _) round.measurable, hint, ← map_hintMatrix z hα,
    Measure.bind_map _ linear discrete, Measure.map_bind _ (discrete.fun_comp linear) (measurable_of_countable _)]
  congr 1 with g : 1
  rw [layLaw_disc (hintCenter k q (binU z) (binV (binU z))) fun _ => 0, sqrt_sq_mul, funext (ev_hintCenter z x g),
    Measure.map_map ((measurable_affineExt ..).comp (measurable_sum_elim _)) (measurable_of_countable _)]
  exact congrArg (Measure.map · _) (funext (affineExt_hintRow z x g))

omit [NeZero n] in
theorem wide_hintProg (z : Fin n → Bool) {U V} {α₂ : ℚ} {w : ℝ} (h : w ≤ q ^ 2 * α₂) :
    (hintProg k q z U V α₂).Above w := by
  simp [hintProg, h]

derive_poly bidiagonal onesFirst weight given unary n
derive_poly binV [dropCol] given unary n
derive_poly binD hintWidth given unary n
derive_poly hintCenter hintRow given unary k, unary n

end

/-- The tables of widths and of linear forms are formed once. -/
@[poly] theorem poly_hintProg {Γ : Ctx} {k n q : Γ.ι → ℕ} {z : ∀ i, Fin (n i) → Bool}
    {U V : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} {α₂ : Γ.ι → ℚ} (hk : PolyU Γ k) (hn : PolyU Γ n) (hq : Poly Γ q)
    (hz : Poly Γ z) (hU : Poly Γ U) (hV : Poly Γ V) (hα : Poly Γ α₂) :
    Poly Γ fun i => hintProg (k i) (q i) (z i) (U i) (V i) (α₂ i) := by
  have widths : Poly Γ fun i => hintWidth (V i) (α₂ i) := by poly
  have rows : Poly Γ fun i => hintRow (k i) (q i) (z i) (U i) := by poly
  poly [hintProg]

/-- The coordinates are sorted once. -/
@[poly] theorem poly_binU {Γ : Ctx} {n : Γ.ι → ℕ} [∀ i, NeZero (n i)] {z : ∀ i, Fin (n i) → Bool} (hn : PolyU Γ n)
    (hz : Poly Γ z) : Poly Γ fun i => binU (z i) := by
  have sorted : Poly Γ fun i => onesFirst (z i) := by poly
  have matrix : Poly Γ fun i => bidiagonal (n i) (weight (z i)) := by poly
  poly [binU, place]

/-! ## Lemma 4.8 -/

private theorem affineExt_spreadRow [NeZero q] (z : Fin n → ℤ) (c : SpreadCoins k n q t) (w : ExtSlot k n 1 → ℤ)
    (e : Fin t × Fin n → ℤ) :
    let x : Ext k n q 1 := ofInts w
    affineExt q (spreadRow z c) (spreadConst c) (Sum.elim (fun a => w a) fun p => e p) =
      (x.1, fun i => if i < c.place then noisy x.1 (c.secrets i) (e.curry i) else if i = c.place then x.2.1 0
        else c.masks i, fun i => if i = c.place then x.2.2 0 else e.curry i ⬝ᵥ z) := by
  refine Prod.ext (funext₂ fun j l => ?_) (Prod.ext (funext₂ fun i j => ?_) (funext fun i => ?_))
  · simp [affineExt, ofInts, spreadRow, spreadConst]
  · simp only [affineExt, ofInts, spreadRow, spreadConst, Sum.elim_inr, Sum.elim_inl]
    rcases lt_trichotomy i c.place with lt | eq | gt
    · simp only [lt, lt.not_gt, ite_true, ite_false]
      rw [floor_eq_of_eq (∑ l, (c.secrets i l).val * w (.inl (j, l)) + e (i, j)) (by simp [-ZMod.natCast_val])]
      simp [noisy, dotProduct, mul_comm]
    · simp [eq]
    · simp [gt, gt.not_gt, gt.ne', -ZMod.natCast_val, ZMod.natCast_zmod_val]
  · simp only [affineExt, ofInts, spreadRow, spreadConst, Sum.elim_inr]
    split_ifs
    · simp
    · exact floor_eq_of_eq _ (by simp [dotProduct, mul_comm])

theorem impl_spreadProg [NeZero q] (z : Fin n → ℤ) (c : SpreadCoins k n q t) (β₂ : ℚ) :
    Impl (spreadProg z c β₂) getExt getExt fun x => (spread (zGauss (q * √β₂) 0) z c x).toMeasure := by
  refine impl_after_floor (impl_more_affineExt _ _ _) fun w => ?_
  have errors : (PMF.pi fun _ : Fin t => zGauss (ι := Fin n) (q * √β₂) 0).toMeasure =
      (zGauss (ι := Fin t × Fin n) (q * √β₂) 0).toMeasure.map Function.curry := by
    simp only [zGauss, PMF.toMeasure_pi]
    exact (pi_map_curry fun _ _ => (integerGaussianAt (q * √β₂) 0).toMeasure).symm
  have drawn : layLaw (fun p : Fin t × Fin n => ((0, 0, if p.1 = c.place then .keep else .disc (q ^ 2 * β₂)) :
      Cell (ExtSlot k n 1))) (fun a => w a) = (zGauss (q * √β₂) 0).toMeasure.map fun e p =>
        ((if p.1 = c.place then 0 else e p : ℤ) : ℝ) := by
    rw [layLaw, zGauss, PMF.toMeasure_pi, Measure.pi_map_pi (f := fun (p : Fin t × Fin n) (e : ℤ) =>
      ((if p.1 = c.place then 0 else e : ℤ) : ℝ)) fun _ => measurable_from_top.aemeasurable]
    congr 1 with p : 1
    split_ifs
    · simp [-PMF.toMeasure_map, Measure.map_const]
    · simp
  rw [drawn, spread, ← PMF.toMeasure_map _ _ (measurable_of_countable _), errors,
    Measure.map_map ((measurable_affineExt ..).comp (measurable_sum_elim _)) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  refine congrArg (Measure.map · _) (funext fun e => (affineExt_spreadRow z c w _).trans ?_)
  have row {i} (ne : i ≠ c.place) : Function.curry (fun p => if p.1 = c.place then 0 else e p) i = e.curry i :=
    funext fun _ => ite_eq_right ne
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> by_cases same : i = c.place <;>
    simp [same, row]

theorem wide_spreadProg (z : Fin n → ℤ) (c : SpreadCoins k n q t) {β₂ : ℚ} {w : ℝ} (h : w ≤ q ^ 2 * β₂) :
    (spreadProg z c β₂).Above w := by
  simp [spreadProg, apply_ite (WideOp w), h]

derive_poly spreadRow spreadConst given unary k, unary n, unary t, q

/-- The tables of linear forms and of constants are formed once. -/
@[poly] theorem poly_spreadProg {Γ : Ctx} {k n q t : Γ.ι → ℕ} {z : ∀ i, Fin (n i) → ℤ}
    {c : ∀ i, SpreadCoins (k i) (n i) (q i) (t i)} {β₂ : Γ.ι → ℚ} (hk : PolyU Γ k) (hn : PolyU Γ n) (ht : PolyU Γ t)
    (hq : Poly Γ q) (hz : Poly Γ z) (hc : Poly Γ c) (hβ : Poly Γ β₂) :
    Poly Γ fun i => spreadProg (z i) (c i) (β₂ i) := by
  have rows : Poly Γ fun i => spreadRow (z i) (c i) := by poly
  have constants : Poly Γ fun i => spreadConst (c i) := by poly
  poly [spreadProg]

/-! ## Lemma 4.9 -/

theorem impl_toBinProg [NeZero q] (z : Fin n → ℤ) (γ₂ : ℚ) :
    Impl (toBinProg k m q z γ₂) getExt get (toBin (k := k) (m := m) (q := q) z √γ₂) := by
  refine impl_after_floor (impl_cells _ _) fun w => ?_
  rw [map_ofSlots_cells, toBin]
  congr 1 with i : 1
  let a (j : Fin n) : ℤ := w (.inr (.inl (i, j)))
  let y : ℤ := w (.inr (.inr i))
  have center : ev (form (fun j => .inr (.inl (i, j))) (fun j => z j / q) + Pi.single (.inr (.inr i)) (-1 / q : ℚ))
      (fun s => (w s : ℝ)) + (0 : ℚ) = (a ⬝ᵥ z - y : ℤ) / q := by
    simp [a, y, dotProduct, sub_eq_add_neg, add_div, Finset.sum_div, div_mul_eq_mul_div, mul_comm]
  rw [residues_keep (w := a) fun j => by simp [a], law_gauss, map_coe_add, dirac_prod_map _ _ (measurable_add_coe _),
    center, ← ZMod.toAddCircle_intCast]
  simp [ofInts, a, y, dotProduct]

theorem impl_widenProg [NeZero q] (C : Fin n → Fin k → ZMod q) {β₂ : ℚ} (hβ : 0 < β₂) :
    Impl (widenProg m C β₂) get get fun x => .pi fun i : Fin m => widen C √β₂ (x i) := by
  refine impl_after_reduce fun x => ?_
  rw [map_ofSlots_cells]
  congr 1 with i : 1
  have width_pos : (0 : ℝ) < q * √β₂ := by num
  let v (j : Fin n) : ℤ := ∑ l, (C j l).val * ((x i).1 l).val
  have center : (fun j => ev (form (fun l : Fin k => (i, l.succ)) fun l => ((C j l).val : ℚ)) (toSlots x) + (0 : ℚ)) =
      0 + fun j => (v j : ℝ) := by
    funext j
    simp [v, -ZMod.natCast_val]
  rw [residues_disc, center, sqrt_sq_mul, zGauss_add width_pos, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    law_keep, Measure.map_dirac' AddCircle.measurable_mk', Measure.prod_dirac, widen]
  simp only [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1 with e : 1
  simp [funext_iff, noisy, dotProduct, add_comm, v]

theorem wide_widenProg (C : Fin n → Fin k → ZMod q) {β₂ : ℚ} {w : ℝ} (h : w ≤ q ^ 2 * β₂) :
    (widenProg m C β₂).Above w := by
  simp [widenProg, h]

theorem impl_toUnifProg [NeZero q] :
    Impl (toUnifProg k n m) getExt get (toUnif (k := k) (n := n) (m := m) (q := q)) := by
  refine impl_after_floor (impl_cells _ _) fun w => ?_
  rw [map_ofSlots_cells, toUnif]
  congr 1 with i : 1
  have uniform : (volume.restrict (Set.Ico (0 : ℝ) 1)).map ((↑) : ℝ → UnitAddCircle) = volume := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa using (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [residues_keep (w := fun j => w (.inr (.inl (i, j)))) fun j => by simp, law_unif, Measure.dirac_prod]
  simp [uniform, ofInts]

derive_poly toBinProg widenProg toUnifProg given unary k, unary m, unary n, q

/-! ## The trivial reduction -/

theorem impl_padProg [NeZero q] (s₀ : ZMod q) (a₀ : Fin m → ZMod q) (w₂ : ℚ) :
    Impl (padProg k s₀ a₀ w₂) get get fun x => .pi fun i => pad (k := k) s₀ (a₀ i) √w₂ (x i) := by
  refine impl_after_reduce fun x => ?_
  rw [map_ofSlots_cells]
  congr 1 with i : 1
  let entry : Fin (k + 1) → ℤ := Fin.cons (a₀ i).val fun j => ((x i).1 j).val
  have residues : (fun j => (entry j : ZMod q)) = Fin.cons (a₀ i) (x i).1 := by
    funext j
    cases j using Fin.cases <;> simp [entry]
  rw [residues_keep (w := entry) fun j => by cases j using Fin.cases <;> simp [entry, -ZMod.natCast_val], residues,
    law_gauss, map_coe_add, dirac_prod_map _ _ (measurable_add_coe _), pad]
  simp [ZMod.toAddCircle_apply, -ZMod.natCast_val]

derive_poly padProg given unary k, unary m, q

end QL.BLPRS
