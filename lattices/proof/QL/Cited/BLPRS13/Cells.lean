/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.BLPRS13.Basic
public import QL.Algo.Draw.Gaussian.Real.Model
import QL.Data.Matrix.Basic
import QL.Comb.List.Blocks
import QL.Prob.Pmf.Indep
import QL.Prob.Measure.Interval

/-! # Programs over real numbers that carry out random maps between samples

A layer is given by a family of cells over named registers; `Impl` ties a program to its random map. -/

public section

namespace QL.BLPRS

open MeasureTheory Common
export Common.RProg (Impl)

variable {X Y I J A : Type}

/-! ## Cells over named registers -/

/-- The value of a linear form. -/
@[expose] noncomputable def ev [Fintype I] (r : I → ℚ) (x : I → ℝ) : ℝ := ∑ i, r i * x i

section
variable [Fintype I] (r r' : I → ℚ) (v ρ : ℚ) (x : I → ℝ)

@[simp] theorem ev_zero : ev 0 x = 0 := by simp [ev]

@[simp] theorem ev_add : ev (r + r') x = ev r x + ev r' x := by simp [ev, add_mul, Finset.sum_add_distrib]

@[simp] theorem ev_single [DecidableEq I] (i : I) : ev (Pi.single i v) x = v * x i := by
  simp [ev, Pi.single_apply, apply_ite ((↑) : ℚ → ℝ)]

@[simp] theorem ev_form [Fintype A] [DecidableEq I] (e : A → I) (c : A → ℚ) :
    ev (form e c) x = ∑ l, c l * x (e l) := by
  simp only [ev, form, Rat.cast_sum, Finset.sum_mul, apply_ite ((↑) : ℚ → ℝ), Rat.cast_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

@[fun_prop] theorem measurable_ev : Measurable (ev r) := by
  unfold ev
  fun_prop

/-- The law of the value of a cell. -/
@[expose] noncomputable def Cell.law (c : Cell I) (x : I → ℝ) : Measure ℝ := c.2.2.law (ev c.1 x + c.2.1)

instance (c : Cell I) : IsProbabilityMeasure (c.law x) := by
  unfold Cell.law
  infer_instance

@[simp] theorem law_keep : Cell.law (r, v, .keep) x = .dirac (ev r x + v) := rfl

@[simp] theorem law_floor : Cell.law (r, v, .floor) x = .dirac (⌊ev r x + v⌋ : ℤ) := rfl

@[simp] theorem law_gauss : Cell.law (r, v, .gauss ρ) x = (realGaussian √ρ).map (ev r x + v + ·) := rfl

@[simp] theorem law_unif : Cell.law (r, v, .unif) x = (volume.restrict (.Ico 0 1)).map (ev r x + v + ·) := rfl

@[simp] theorem law_disc : Cell.law (r, v, .disc ρ) x = (integerGaussianAt √ρ (ev r x + v)).toMeasure.map (↑) := rfl

end

/-! ## Layers -/

section
variable [Fintype I] [Fintype J]

/-- The law of the values of a family of cells. -/
@[expose] noncomputable def layLaw (c : J → Cell I) (x : I → ℝ) : Measure (J → ℝ) := .pi fun j => (c j).law x

instance (c : J → Cell I) (x) : IsProbabilityMeasure (layLaw c x) := by
  unfold layLaw
  infer_instance

theorem layLaw_of_dirac {c : J → Cell I} {x y} (h : ∀ j, (c j).law x = .dirac (y j)) : layLaw c x = .dirac y := by
  simp [layLaw, h, Measure.pi_dirac]

theorem layLaw_keep (r : J → I → ℚ) (v : J → ℚ) (x) :
    layLaw (fun j => (r j, v j, .keep)) x = .dirac fun j => ev (r j) x + v j :=
  layLaw_of_dirac fun _ => rfl

theorem layLaw_disc (r : J → I → ℚ) (v : J → ℚ) (ρ : ℚ) (x) : layLaw (fun j => (r j, v j, .disc ρ)) x =
    (zGauss √ρ fun j => ev (r j) x + v j).toMeasure.map fun y j => (y j : ℝ) := by
  simp only [layLaw, law_disc, zGauss, PMF.toMeasure_pi]
  exact (Measure.pi_map_pi fun _ => measurable_from_top.aemeasurable).symm

end

theorem measurable_sum_elim [MeasurableSpace X] (x : I → X) : Measurable (Sum.elim x : (J → X) → I ⊕ J → X) :=
  .of_eval fun
    | .inl _ => measurable_const
    | .inr j => measurable_pi_apply j

theorem layLaw_more [Fintype I] [Fintype J] [DecidableEq I] (c : J → Cell I) (x) :
    layLaw (more c) x = (layLaw c x).map (Sum.elim x) := by
  rw [layLaw, layLaw, ← pi_sum_dirac]
  congr 1 with i : 1
  cases i <;> simp [more]

section
variable [Enumeration I] [Enumeration J]

theorem impl_lay [Fintype I] [Fintype J] (c : J → Cell I) : Impl (lay c) (regs I) (regs J) (layLaw c) :=
  .layer (.of fun j => (c j).1) (fun j => (c j).2.1) fun j => (c j).2.2

/-- The integer parts of the registers. -/
@[expose] noncomputable def ints (I : Type) [Enumeration I] (s : ℕ → ℝ) : I → ℤ := fun i => ⌊regs I s i⌋

theorem impl_floorProg [Fintype I] [DecidableEq I] :
    Impl (floorProg I) (ints I) (regs I) fun w => .dirac fun i => (w i : ℝ) :=
  (impl_lay _).input (measurable_of_countable _) fun _ => layLaw_of_dirac fun _ => by simp [ints]

end

/-! ## Samples in registers -/

variable {m n q : ℕ}

/-- One sample from its registers. -/
@[expose] noncomputable def ofRow (y : Fin (n + 1) → ℝ) : Pair n q := (fun j => (⌊y j.succ⌋ : ℤ), y 0)

/-- Samples from their registers. -/
@[expose] noncomputable def ofSlots (y : Slot m n → ℝ) : Fin m → Pair n q := fun i => ofRow (y.curry i)

/-- The registers of samples. -/
@[expose] noncomputable def toSlots (x : Fin m → Pair n q) : Slot m n → ℝ := fun p =>
  (Fin.cons (x p.1).2.rep fun j => ((x p.1).1 j).val : Fin (n + 1) → ℝ) p.2

@[simp] theorem toSlots_zero (x : Fin m → Pair n q) (i) : toSlots x (i, 0) = (x i).2.rep := rfl

@[simp] theorem toSlots_succ (x : Fin m → Pair n q) (i) (j : Fin n) : toSlots x (i, j.succ) = ((x i).1 j).val := rfl

theorem ofSlots_toSlots [NeZero q] (x : Fin m → Pair n q) : ofSlots (toSlots x) = x := by
  funext i
  simp [ofSlots, ofRow, -ZMod.natCast_val, ZMod.natCast_zmod_val]

theorem measurable_residues : Measurable fun (a : I → ℝ) j => ((⌊a j⌋ : ℤ) : ZMod q) :=
  .of_eval fun j => measurable_from_top.comp (measurable_pi_apply j).floor

private theorem measurable_ofRow : Measurable (ofRow : _ → Pair n q) :=
  (measurable_residues.comp (.of_eval fun _ => measurable_pi_apply _)).prodMk
    (AddCircle.measurable_mk'.comp (measurable_pi_apply 0))

theorem measurable_ofSlots : Measurable (ofSlots : (Slot m n → ℝ) → Fin m → Pair n q) :=
  .of_eval fun i => measurable_ofRow.comp (.of_eval fun j => measurable_pi_apply (i, j))

theorem measurable_toSlots [NeZero q] : Measurable (toSlots : (Fin m → Pair n q) → _) := .of_eval fun (i, j) => by
  cases j using Fin.cases with
  | zero => exact measurable_rep.comp (measurable_pi_apply i).snd
  | succ j => exact (measurable_of_countable fun a : Fin n → ZMod q => ((a j).val : ℝ)).comp (measurable_pi_apply i).fst

private theorem getElem?_product {α β : Type} (l : List α) (l' : List β) {i j : ℕ} (hi : i < l.length)
    (hj : j < l'.length) : (l ×ˢ l')[i * l'.length + j]? = some (l[i], l'[j]) := by
  simpa [hi, hj] using! List.getElem?_flatMap_of_forall (l := l) (f := fun a => l'.map (a, ·)) (by simp) hj i

/-- The registers are numbered row by row. -/
theorem equiv_symm_prod {a b : ℕ} (p : Fin a × Fin b) :
    ((Enumeration.equiv (Fin a × Fin b)).symm p : ℕ) = p.1 * b + p.2 := by
  have entry : (List.finRange a ×ˢ List.finRange b)[p.1 * b + p.2]? = some p := by
    simpa using getElem?_product (List.finRange a) (List.finRange b) (i := p.1) (j := p.2) (by simp) (by simp)
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 entry
  have number : Enumeration.equiv (Fin a × Fin b) ⟨p.1 * b + p.2, lt⟩ = p := e
  rw [(Equiv.symm_apply_eq _).2 number.symm]

theorem get_eq : (get : (ℕ → ℝ) → Fin m → Pair n q) = ofSlots ∘ regs (Slot m n) := by
  funext s i
  simp [get, ofSlots, ofRow, regs, equiv_symm_prod]

theorem regs_put (x : Fin m → Pair n q) : regs (Slot m n) (put x) = toSlots x := by
  funext p
  have row : (p.1 * (n + 1) + p.2) / (n + 1) = p.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ n.succ_pos, Nat.div_eq_of_lt p.2.2, zero_add]
  have col : Fin.ofNat (n + 1) (p.1 * (n + 1) + p.2) = p.2 := Fin.ext (by simp [Nat.mod_eq_of_lt p.2.2])
  simp only [regs, equiv_symm_prod, put, row, p.1.2, dite_true, col, Fin.eta]
  rfl

theorem get_put [NeZero q] (x : Fin m → Pair n q) : get (put x) = x := by
  rw [get_eq, Function.comp, regs_put, ofSlots_toSlots]

@[fun_prop] theorem measurable_get : Measurable (get : (ℕ → ℝ) → Fin m → Pair n q) :=
  get_eq ▸ measurable_ofSlots.comp measurable_regs

theorem measurable_put [NeZero q] : Measurable (put : (Fin m → Pair n q) → ℕ → ℝ) := .of_eval fun r => by
  unfold put
  split
  · exact (measurable_pi_apply (⟨_, ‹_›⟩, Fin.ofNat (n + 1) r)).comp (measurable_toSlots (m := m) (n := n) (q := q))
  · exact measurable_const

/-- On the registers that hold `x`, the program carries out `K x`. -/
theorem run_put_of_impl [NeZero q] [MeasurableSpace Y] {P : RProg} {b : (ℕ → ℝ) → Y}
    {K : (Fin m → Pair n q) → Measure Y} (h : Impl P get b K) (x) : (P.run (put x)).map b = K x := by
  rw [h.law, get_put]

/-! ## Layers that write samples -/

section
variable [Fintype I] (b : Fin m → Cell I) (a : Fin m → Fin n → Cell I)

theorem map_ofSlots_cells (x) : (layLaw (cells b a) x).map (ofSlots (q := q)) = .pi fun i =>
    ((layLaw (a i) x).map fun y j => ((⌊y j⌋ : ℤ) : ZMod q)).prod (((b i).law x).map ((↑) : ℝ → UnitAddCircle)) := by
  have curry : Measurable (Function.curry : (Slot m n → ℝ) → _) := (MeasurableEquiv.curry _ _ ℝ).measurable
  have rows : Measurable fun (y : Fin m → Fin (n + 1) → ℝ) i => (ofRow (y i) : Pair n q) :=
    .of_eval fun i => measurable_ofRow.comp (measurable_pi_apply i)
  refine (Measure.map_map rows curry).symm.trans ?_
  rw [layLaw, pi_map_curry fun i j => (cells b a (i, j)).law x,
    Measure.pi_map_pi fun _ => measurable_ofRow.aemeasurable]
  congr 1 with i : 1
  have cons := measurePreserving_cons fun j => (cells b a (i, j)).law x
  rw [← cons.map_eq, Measure.map_map measurable_ofRow cons.measurable, eq_comm, ← Measure.prod_swap,
    Measure.map_prod_map _ _ AddCircle.measurable_mk' measurable_residues,
    Measure.map_map measurable_swap (AddCircle.measurable_mk'.prodMap measurable_residues)]
  rfl

theorem impl_cells [Enumeration I] :
    Impl (lay (cells b a)) (regs I) get fun x => (layLaw (cells b a) x).map (ofSlots (q := q)) :=
  get_eq ▸ (impl_lay _).out measurable_ofSlots

end

section
variable [Fintype I] (r : Fin n → I → ℚ) (v : Fin n → ℚ) (x : I → ℝ)

variable {r v x} in
theorem residues_keep {w : Fin n → ℤ} (h : ∀ j, ev (r j) x + v j = w j) :
    (layLaw (fun j => (r j, v j, .keep)) x).map (fun y j => ((⌊y j⌋ : ℤ) : ZMod q)) =
      .dirac fun j => (w j : ZMod q) := by
  rw [layLaw_keep, Measure.map_dirac' measurable_residues]
  simp [h]

theorem residues_disc (ρ : ℚ) : (layLaw (fun j => (r j, v j, .disc ρ)) x).map (fun y j => ((⌊y j⌋ : ℤ) : ZMod q)) =
    (zGauss √ρ fun j => ev (r j) x + v j).toMeasure.map fun y j => (y j : ZMod q) := by
  rw [layLaw_disc, Measure.map_map measurable_residues (measurable_of_countable _)]
  simp [Function.comp_def]

end

theorem measurable_add_coe (b : UnitAddCircle) : Measurable fun e : ℝ => b + (e : UnitAddCircle) :=
  AddCircle.measurable_mk'.const_add b

theorem map_coe_add (μ : Measure ℝ) (b : ℝ) :
    (μ.map (b + ·)).map ((↑) : ℝ → UnitAddCircle) = μ.map fun e : ℝ => (b : UnitAddCircle) + (e : UnitAddCircle) :=
  Measure.map_map AddCircle.measurable_mk' (measurable_const_add b)

theorem dirac_prod_map (a : Fin n → ZMod q) (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → UnitAddCircle}
    (hg : Measurable g) : (Measure.dirac a).prod (μ.map g) = μ.map fun e => (a, g e) := by
  rw [Measure.dirac_prod, Measure.map_map measurable_prodMk_left hg]
  rfl

/-! ## Reduction of the registers -/

theorem impl_reduceProg [NeZero q] :
    Impl (reduceProg m n q) get (regs (Slot m n)) fun x : Fin m → Pair n q => .dirac (toSlots x) := by
  refine ((impl_lay _).append (impl_lay _)).input (Measure.measurable_dirac.comp measurable_toSlots) fun s => ?_
  set x := regs (Slot m n) s
  let floors : Slot m n ⊕ Slot m n → ℝ := Sum.elim (fun p => (⌊x p⌋ : ℤ)) fun p => (⌊x p / q⌋ : ℤ)
  have val_intCast (z : ℤ) : ((z : ZMod q).val : ℝ) = z - q * (z / q : ℤ) := by
    rw [← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    push_cast
    rfl
  rw [layLaw_more, layLaw_of_dirac (y := floors) (by rintro (p | p) <;> simp [floors, div_eq_inv_mul]),
    Measure.map_dirac' (measurable_sum_elim _), Measure.dirac_bind (impl_lay _).measurable]
  refine layLaw_of_dirac fun (i, j) => ?_
  cases j using Fin.cases with
  | zero => simp [cells, floors, get_eq, ofSlots, ofRow, rep_coe, Int.fract, sub_eq_add_neg, x]
  | succ j =>
    simp [cells, floors, get_eq, ofSlots, ofRow, -ZMod.natCast_val, val_intCast, Int.floor_div_natCast, x,
      sub_eq_add_neg]

/-- After the reduction of the registers, the cells `a`, `b` carry out `K`. -/
theorem impl_after_reduce [NeZero q] {n' m' q' : ℕ} {b : Fin m' → Cell (Slot m n)}
    {a : Fin m' → Fin n' → Cell (Slot m n)} {K : (Fin m → Pair n q) → Measure (Fin m' → Pair n' q')}
    (h : ∀ x, (layLaw (cells b a) (toSlots x)).map ofSlots = K x) :
    Impl (reduceProg m n q ++ lay (cells b a)) get get K :=
  (impl_reduceProg.pre (impl_cells b a)).congr h

/-! ## The widths of the discrete Gaussians -/

/-- If the operation draws a discrete Gaussian, its width is at least `√w`. -/
@[expose] def WideOp (w : ℝ) (o : ROp) : Prop := ∀ ρ, o = .disc ρ → w ≤ ρ

variable {w : ℝ}

@[simp] theorem wideOp_keep : WideOp w .keep := nofun

@[simp] theorem wideOp_floor : WideOp w .floor := nofun

@[simp] theorem wideOp_gauss (ρ : ℚ) : WideOp w (.gauss ρ) := nofun

@[simp] theorem wideOp_unif : WideOp w .unif := nofun

@[simp] theorem wideOp_disc (ρ : ℚ) : WideOp w (.disc ρ) ↔ w ≤ ρ := ⟨fun h => h ρ rfl, fun h _ e => ROp.disc.inj e ▸ h⟩

@[simp] theorem wide_append {P Q : RProg} : RProg.Above (P ++ Q) w ↔ P.Above w ∧ Q.Above w :=
  List.forall_mem_append

variable [Enumeration I] [Enumeration J]

@[simp] theorem wide_lay {c : J → Cell I} : (lay c).Above w ↔ ∀ j, WideOp w (c j).2.2 := by
  simp only [lay, layer, RProg.Above, List.forall_mem_singleton, List.forall_mem_map, Enumeration.complete,
    forall_const, WideOp]

@[simp high] theorem wide_more [DecidableEq I] {c : J → Cell I} : (lay (more c)).Above w ↔ (lay c).Above w := by
  simp only [wide_lay, Sum.forall, more, Sum.elim_inl, Sum.elim_inr, wideOp_keep, implies_true, true_and]

@[simp high] theorem wide_cells {b : Fin m → Cell I} {a : Fin m → Fin n → Cell I} :
    (lay (cells b a)).Above w ↔ ∀ i, WideOp w (b i).2.2 ∧ ∀ j, WideOp w (a i j).2.2 := by
  simp only [wide_lay, Prod.forall, Fin.forall_fin_succ, cells, Fin.cons_zero, Fin.cons_succ]

@[simp] theorem wide_floorProg [DecidableEq I] : (floorProg I).Above w := by simp [floorProg]

@[simp] theorem wide_reduceProg : (reduceProg m n q).Above w := by simp [reduceProg]

/-! ## Polynomial time -/

derive_poly lay [layer] given enum I
derive_poly floorProg given enum I

section
variable {Γ : Ctx} {I J : Γ.ι → Type} [∀ i, Enumeration (I i)] [∀ i, Enc (I i)]

derive_poly form

@[poly] theorem poly_more [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, DecidableEq (I i)] [∀ i, Enc.Injective (I i)]
    {c : ∀ i, J i → Cell (I i)} (hI : PolyEnum Γ I) (hc : Poly Γ c) : Poly Γ fun i => more (c i) := by
  poly [more]

derive_poly cells

end

derive_poly reduceProg given unary m, unary n

end QL.BLPRS
