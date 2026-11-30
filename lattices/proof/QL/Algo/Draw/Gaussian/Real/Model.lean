/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Real
public import QL.Prob.Measure.PiMix
public import QL.Run.Texts.Compose
import Mathlib.MeasureTheory.Function.Floor
import QL.Algo.Draw.Gaussian.Cont
import QL.Prob.Measure.Kernel
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import QL.Data.Matrix.Basic
import QL.Prob.Pmf.Indep
import QL.Gauss.Int.Law
import QL.Prob.Measure.Interval

/-! # Programs over real numbers: rules for their laws, the oracle, uniform draws -/

public section

namespace QL.Common

open MeasureTheory ProbabilityTheory Matrix Common Real
open scoped ENNReal

variable {I J : Type} [Enumeration I] [Enumeration J]

@[fun_prop] theorem measurable_floor {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) :
    Measurable fun x => ⌊f x⌋ := hf.floor

@[fun_prop] theorem measurable_intCast {X : Type*} [MeasurableSpace X] {f : X → ℤ} (hf : Measurable f) :
    Measurable fun x => (f x : ℝ) := (measurable_of_countable _).comp hf

instance (o : ROp) (x : ℝ) : IsProbabilityMeasure (o.law x) := by
  cases o <;> unfold ROp.law <;> infer_instance

theorem ROp.code_injective : code.Injective := fun a b same => by cases a <;> cases b <;> simp_all [code]

instance : Enc.Injective ROp := ⟨fun _ _ h => ROp.code_injective (Enc.Injective.inj h)⟩

instance : Countable ROp := ROp.code_injective.countable

@[fun_prop] theorem ROp.measurable_law (o : ROp) : Measurable o.law := by
  cases o
  · exact Measure.measurable_dirac
  · exact Measure.measurable_dirac.comp (by fun_prop)
  · exact Measure.measurable_map₂ measurable_const measurable_add
  · exact Measure.measurable_map₂ measurable_const measurable_add
  · exact (Measure.measurable_map _ (measurable_of_countable _)).comp (measurable_integerGaussianAt _)

instance (c : RCell) (s) : IsProbabilityMeasure (c.law s) := by
  unfold RCell.law
  infer_instance

@[fun_prop] theorem RCell.measurable_law (c : RCell) : Measurable c.law := c.2.2.measurable_law.comp (by fun_prop)

theorem measurable_extend (n : ℕ) : Measurable fun (y : Fin n → ℝ) (j : ℕ) => if h : j < n then y ⟨j, h⟩ else 0 :=
  .of_eval fun j => by split <;> fun_prop

@[fun_prop] theorem measurable_layerLaw (l : List RCell) : Measurable (layerLaw l) :=
  (Measure.measurable_map _ (measurable_extend _)).comp (measurable_measure_pi fun i => l[i].measurable_law)

instance (l : List RCell) (s) : IsProbabilityMeasure (layerLaw l s) := by
  unfold layerLaw
  infer_instance

@[fun_prop] theorem RProg.measurable_run (P : RProg) : Measurable P.run := by
  induction P with
  | nil => exact Measure.measurable_dirac
  | cons l P ih => exact (Measure.measurable_bind' ih).comp (measurable_layerLaw l)

instance RProg.isProbabilityMeasure_run : ∀ (P : RProg) (s), IsProbabilityMeasure (P.run s)
  | [], s => inferInstanceAs (IsProbabilityMeasure (.dirac s))
  | _ :: P, _ => isProbabilityMeasure_bind (RProg.measurable_run P).aemeasurable
    (.of_forall (RProg.isProbabilityMeasure_run P))

theorem RProg.run_append (P Q : RProg) (s) : RProg.run (P ++ Q) s = (P.run s).bind Q.run := by
  induction P generalizing s with
  | nil => exact (Measure.dirac_bind Q.measurable_run s).symm
  | cons l P ih =>
    rw [List.cons_append, run, run,
      Measure.bind_bind (RProg.measurable_run P).aemeasurable Q.measurable_run.aemeasurable, funext ih]

theorem RProg.run_singleton (l : List RCell) (s) : RProg.run [l] s = layerLaw l s := Measure.bind_dirac

namespace ROp
@[simp] theorem law_keep (x : ℝ) : keep.law x = .dirac x := rfl
@[simp] theorem law_unif (x : ℝ) : unif.law x = (volume.restrict (.Ico 0 1)).map (x + ·) := rfl
end ROp

/-! ## Programs that carry out random maps -/

/-- The registers, read as a family over `I`. -/
@[expose] noncomputable def regs (I : Type) [Enumeration I] (s : ℕ → ℝ) :
    I → ℝ := fun i => s ((Enumeration.equiv I).symm i)

@[fun_prop] theorem measurable_regs : Measurable (regs I) := .of_eval fun _ => measurable_pi_apply _

@[simp] theorem regs_equiv (s : ℕ → ℝ) (j) : regs I s (Enumeration.equiv I j) = s j := by simp [regs]

@[simp] theorem length_layer (M : Matrix J I ℚ) (v : J → ℚ) (o : J → ROp) : (layer M v o).length = Enumeration.card J :=
  List.length_map ..

omit [Enumeration J] in
/-- The law of the cell with the index `j`. -/
private theorem law_cell [Fintype I] (M : Matrix J I ℚ) (v : J → ℚ) (o : J → ROp) (s : ℕ → ℝ) (j : J) :
    RCell.law ((Enumeration.list : List I).map (M j), v j, o j) s = (o j).law (∑ a, M j a * regs I s a + v j) := by
  rw [RCell.law, RCell.affine]
  congr 2
  refine Fintype.sum_equiv ((finCongr (List.length_map ..)).trans (Enumeration.equiv I)) _ _ fun a => ?_
  exact congrArg₂ (· * ·) (congrArg _ (List.getElem_map ..)) (regs_equiv s (Fin.cast (List.length_map ..) a)).symm

/-- The registers after a layer: those beyond `J` are zero. -/
theorem layerLaw_layer [Fintype I] [Fintype J] (M : Matrix J I ℚ) (v : J → ℚ) (o : J → ROp) (s : ℕ → ℝ) :
    layerLaw (layer M v o) s =
    (Measure.pi fun j => (o j).law (∑ i, M j i * regs I s i + v j)).map
      fun y r => if h : r < Enumeration.card J then y (Enumeration.equiv J ⟨r, h⟩) else 0 := by
  let e : Fin (layer M v o).length ≃ J := (finCongr (length_layer M v o)).trans (Enumeration.equiv J)
  have cell (i : Fin (layer M v o).length) :
      (layer M v o)[i].law s = (o (e i)).law (∑ a, M (e i) a * regs I s a + v (e i)) :=
    (congrArg (RCell.law · s) (List.getElem_map ..)).trans (law_cell M v o s (e i))
  have reindex_meas : Measurable fun (y : J → ℝ) i => y (e i) := by fun_prop
  have reindex : (Measure.pi fun j => (o j).law (∑ i, M j i * regs I s i + v j)).map (fun y i => y (e i)) =
      Measure.pi fun i => (o (e i)).law (∑ a, M (e i) a * regs I s a + v (e i)) :=
    (measurePreserving_piCongrLeft (fun j => (o j).law (∑ i, M j i * regs I s i + v j)) e).symm.map_eq
  simp only [layerLaw, cell]
  rw [← reindex, Measure.map_map (measurable_extend _) reindex_meas]
  congr 1
  funext y r
  simp [e]

namespace RProg

variable {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- With the input read by `a` and the output read by `b`, the program `P` carries out `F`. -/
structure Impl (P : RProg) (a : (ℕ → ℝ) → X) (b : (ℕ → ℝ) → Y) (F : X → Measure Y) : Prop where
  measurable_out : Measurable b
  measurable : Measurable F
  law : ∀ s, (P.run s).map b = F (a s)

namespace Impl

variable {P Q : RProg} {a : (ℕ → ℝ) → X} {b : (ℕ → ℝ) → Y} {c : (ℕ → ℝ) → Z} {F : X → Measure Y} {F' : Y → Measure Z}

theorem append (h : Impl P a b F) (h' : Impl Q b c F') : Impl (P ++ Q) a c fun x => (F x).bind F' where
  measurable_out := h'.measurable_out
  measurable := (Measure.measurable_bind' h'.measurable).comp h.measurable
  law s := by
    rw [RProg.run_append, Measure.map_bind _ Q.measurable_run h'.measurable_out, ← h.law,
      Measure.bind_map _ h.measurable_out h'.measurable]
    simp only [h'.law]

theorem congr (h : Impl P a b F) {F₁ : X → Measure Y} (e : ∀ x, F x = F₁ x) : Impl P a b F₁ := funext e ▸ h

/-- The first program draws no sample. -/
theorem pre {f : X → Y} (h : Impl P a b fun x => .dirac (f x)) (h' : Impl Q b c F') :
    Impl (P ++ Q) a c fun x => F' (f x) :=
  (h.append h').congr fun _ => Measure.dirac_bind h'.measurable _

/-- The output is read through `g`. -/
theorem out (h : Impl P a b F) {g : Y → Z} (hg : Measurable g) : Impl P a (g ∘ b) fun x => (F x).map g where
  measurable_out := hg.comp h.measurable_out
  measurable := (Measure.measurable_map _ hg).comp h.measurable
  law s := by rw [← Measure.map_map hg h.measurable_out, h.law]

/-- The input is read in another way. -/
theorem input (h : Impl P a b F) {a' : (ℕ → ℝ) → Z} {F₁ : Z → Measure Y} (hK : Measurable F₁)
    (e : ∀ s, F (a s) = F₁ (a' s)) : Impl P a' b F₁ :=
  ⟨h.measurable_out, hK, fun s => (h.law s).trans (e s)⟩

protected theorem layer [Fintype I] [Fintype J] (M : Matrix J I ℚ) (v : J → ℚ) (o : J → ROp) :
    Impl [layer M v o] (regs I) (regs J) fun x => Measure.pi fun j => (o j).law (∑ i, M j i * x i + v j) where
  measurable_out := measurable_regs
  measurable := measurable_measure_pi fun j => (o j).measurable_law.comp (by fun_prop)
  law s := by
    rw [RProg.run_singleton, layerLaw_layer,
      Measure.map_map measurable_regs (.of_eval fun r => by split <;> fun_prop)]
    convert Measure.map_id
    funext y j
    simp [regs]

/-- A layer without samples. -/
theorem affine [Fintype I] [Fintype J] (M : Matrix J I ℚ) (v : J → ℚ) :
    Impl [layer M v fun _ => .keep] (regs I) (regs J) fun x => .dirac fun j => ∑ i, M j i * x i + v j :=
  (Impl.layer M v _).congr fun _ => by simp [Measure.pi_dirac]

end Impl

end RProg

/-! ## The oracle -/

/-- The oracle of the model. -/
@[expose] noncomputable def realOrc : RandomFunction (RProg × ℕ) RAns := fun q =>
  ((q.1.run 0).map fun s (i : Fin q.2) => ⌊s i⌋).toPMF.map some

theorem realOrc_some (q : RProg × ℕ) (y : RAns q) :
    realOrc q (some y) = q.1.run 0 {s | ∀ i : Fin q.2, ⌊s i⌋ = y i} := by
  rw [realOrc, PMF.map_apply, tsum_eq_single y fun z hz => by simp [hz.symm], ite_eq_left rfl, Measure.toPMF_apply,
    Measure.map_apply (by fun_prop) (measurableSet_singleton y)]
  exact congrArg _ (Set.ext fun s => funext_iff)

theorem realSpec_eq : realSpec = realOrc.spec := by
  funext q
  exact Set.eq_singleton_iff_unique_mem.2
    ⟨realOrc_some q, fun μ hμ => PMF.ext_some fun y => (hμ y).trans (realOrc_some q y).symm⟩

theorem RProg.Above.mono {P : RProg} {w w' : ℝ} (h : P.Above w) (le : w' ≤ w) : P.Above w' :=
  fun l hl c hc ρ disc => le.trans (h l hl c hc ρ disc)

/-! ## Queries to the oracle -/

/-- The number of registers that are read is at most the size of the program. -/
@[expose] def RFits (x : RProg × ℕ) : Prop := x.2 ≤ leafCount x.1

theorem leafCount_le_realBd {x : RProg × ℕ} (h : RFits x) {y : RAns x} (hy : ∀ i, |y i| ≤ 2 ^ leafCount x.1) :
    leafCount y ≤ realBd x := by
  have values := leafCount_fun_le y fun i => leafCount_int_le_of_le (hy i)
  have indices :
      leafCount (Enumeration.list : List (Fin x.2)) ≤
        (Enumeration.list : List (Fin x.2)).length * (2 * leafCount x.1 + 1) + 1 :=
    leafCount_le_mul fun i _ => leafCount_nat_le_of_lt (n := i.1) ((i.2.trans_le h).trans Nat.lt_two_pow_self)
  rw [show (Enumeration.list : List (Fin x.2)).length = x.2 from Enumeration.card_fin _] at indices
  rw [Enumeration.card_fin] at values
  unfold realBd RFits at *
  nlinarith

theorem dist_askReal [Fintype J] {P : RProg} {μ : PMF (J → ℤ)}
    (e : ((P.run 0).map (regs J)).map (fun y j => ⌊y j⌋) = μ.toMeasure) (fits : Enumeration.card J ≤ leafCount P)
    (small : ∀ y ∈ μ.support, ∀ j, |y j| ≤ 2 ^ leafCount P) {bd : RProg × ℕ → ℕ} (hbd : ∀ x, realBd x ≤ bd x) :
    (askReal J P).Dist (askLaws bd realSpec) μ := by
  have answer : realOrc (P, Enumeration.card J) = (μ.map fun y i => y (Enumeration.equiv J i)).map some := by
    refine congrArg _ (PMF.toMeasure_injective ?_)
    rw [Measure.toPMF_toMeasure, ← PMF.toMeasure_map _ _ (measurable_of_countable _), ← e,
      Measure.map_map (by fun_prop) measurable_regs, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext s i
    simp
  have short (y) (hy : realOrc (P, Enumeration.card J) (some y) ≠ 0) : leafCount y ≤ bd (P, Enumeration.card J) := by
    rw [answer, PMF.map_comp] at hy
    obtain ⟨z, hz, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 ((PMF.mem_support_iff ..).2 hy)
    exact (leafCount_le_realBd (x := (P, Enumeration.card J)) fits fun i => small z hz _).trans (hbd _)
  rw [realSpec_eq]
  refine ((dist_query _).map _).congr ?_
  rw [RandomFunction.clip_eq short, answer, PMF.map_comp, PMF.map_comp]
  convert PMF.map_id μ
  funext y j
  simp

theorem asks_askReal {P : RProg} (fits : Enumeration.card J ≤ leafCount P) (ans : AllowedAnswers RAsk) :
    (askReal J P).Asks ans (Sum.elim ⊥ RFits) := .bind (.ask fits) fun _ _ => .pure

theorem events_askReal (P : RProg) (L : Laws RAsk) : (askReal J P).events L ≤ 1 := Alg.events_ask ..

/-! ## Uniform draws -/

theorem map_floor_unitIco (q : ℕ) [NeZero q] : (volume.restrict (.Ico (0 : ℝ) 1)).map (fun u => ⌊(q : ℝ) * u⌋) =
    ((uniformLaw (ZMod q)).map fun a => (a.val : ℤ)).toMeasure := by
  have floor := Draw.measurePreserving_floor (N := q) NeZero.one_le
  have residues : (uniformLaw (ZMod q)).map (fun a => (a.val : ℤ)) = (uniformBelow q).map (↑) := by
    rw [← map_uniformBelow_zmod, uniformBelow_eq, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun a => congrArg Nat.cast (ZMod.val_cast_of_lt a.2))
  rw [residues, ← PMF.toMeasure_map _ _ .of_discrete, ← floor.map_eq, Measure.map_map .of_discrete floor.measurable]
  refine Measure.map_congr ((ae_restrict_mem measurableSet_Ico).mono fun u hu => ?_)
  exact (congrArg _ (mul_comm ..)).trans (Int.natCast_floor_eq_floor (mul_nonneg hu.1 q.cast_nonneg)).symm

theorem impl_unifProg [Fintype I] [DecidableEq I] (q : ℕ) : (unifProg I q).Impl (regs Empty) (regs I) fun _ =>
    (Measure.pi fun _ : I => volume.restrict (.Ico (0 : ℝ) 1)).map fun u i => q * u i := by
  have scale : Measurable fun (u : I → ℝ) i => q * u i := by fun_prop
  refine ((RProg.Impl.layer _ _ _).append (.affine _ _)).congr fun _ => ?_
  simp [diagonal_apply, apply_ite, ite_mul, Measure.bind_dirac_eq_map _ scale]

theorem card_le_unifProg [DecidableEq I] (q : ℕ) : Enumeration.card I ≤ leafCount (unifProg I q) :=
  (length_layer ..).ge.trans
    ((length_lt_leafCount _).le.trans (leafCount_le_of_mem (l := unifProg I q) List.mem_cons_self))

private theorem le_unifProg [DecidableEq I] (q : ℕ) (i : I) : (q : ℤ) ≤ 2 ^ leafCount (unifProg I q) := by
  let row := (Enumeration.list : List I).map (diagonal (fun _ : I => (q : ℚ)) i)
  have entry : leafCount (q : ℚ) ≤ leafCount row :=
    leafCount_le_of_mem (List.mem_map.2 ⟨i, Enumeration.complete i, diagonal_apply_eq ..⟩)
  have cell : leafCount (row, (0 : ℚ), ROp.keep) ≤ leafCount (layer (diagonal fun _ : I => (q : ℚ)) 0 fun _ => .keep) :=
    leafCount_le_of_mem (List.mem_map.2 ⟨i, Enumeration.complete i, rfl⟩)
  have last := leafCount_le_of_mem (l := unifProg I q) (List.mem_cons_of_mem _ List.mem_cons_self)
  have written : leafCount (q : ℚ) ≤ leafCount (unifProg I q) :=
    entry.trans ((Nat.le_add_right _ _).trans (cell.trans last))
  have num_le := num_le_of_leafCount written
  simp only [Rat.num_natCast, Int.natAbs_natCast] at num_le
  exact_mod_cast num_le

theorem dist_drawMod [Fintype I] [DecidableEq I] (q : ℕ) [NeZero q] :
    (drawMod I q).Dist (askLaws realBd realSpec) (uniformLaw (I → ZMod q)) := by
  let _ := Classical.decEq I
  let μ : PMF (I → ℤ) := .pi fun _ => (uniformLaw (ZMod q)).map fun a => (a.val : ℤ)
  have floors : ((Measure.pi fun _ : I => volume.restrict (.Ico (0 : ℝ) 1)).map fun u i => (q : ℝ) * u i).map
      (fun y j => ⌊y j⌋) = μ.toMeasure := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), PMF.toMeasure_pi]
    simp only [← map_floor_unitIco]
    exact Measure.pi_map_pi (f := fun _ (u : ℝ) => ⌊q * u⌋) fun _ => by fun_prop
  have small (y) (hy : y ∈ μ.support) (j) : |y j| ≤ 2 ^ leafCount (unifProg I q) := by
    obtain ⟨a, -, e⟩ := (PMF.mem_support_map_iff ..).1 (PMF.mem_support_pi.1 hy j)
    rw [← e, Nat.abs_cast]
    exact le_trans (mod_cast a.val_lt.le) (le_unifProg q j)
  have back : (fun z : ℤ => (z : ZMod q)) ∘ (fun a : ZMod q => (a.val : ℤ)) = id := by
    funext a
    simp
  refine ((dist_askReal ((impl_unifProg (I := I) q).law 0 ▸ floors) (card_le_unifProg q) small
    fun _ => le_rfl).map fun y i => (y i : ZMod q)).congr ?_
  rw [PMF.map_pi _ fun _ (z : ℤ) => (z : ZMod q)]
  simp only [PMF.map_comp, back, PMF.map_id]
  convert PMF.pi_uniform (ι := I) (α := ZMod q)

theorem asks_drawMod (q : ℕ) (ans : AllowedAnswers RAsk) : (drawMod I q).Asks ans (Sum.elim ⊥ RFits) := by
  classical exact .bind (asks_askReal (card_le_unifProg q) ans) fun _ _ => .pure

theorem events_drawMod (q : ℕ) (L : Laws RAsk) : (drawMod I q).events L ≤ 1 := Alg.events_ask ..

theorem wide_drawMod (I : Type) [Enumeration I] (q : ℕ) (ans) {w : ℝ} :
    (drawMod I q).Asks ans (Sum.elim ⊤ (·.1.Above w)) := by
  refine .bind (.bind (.ask ?_) fun _ _ => .pure) fun _ _ => .pure
  refine List.forall_mem_append.2 ⟨List.forall_mem_singleton.2 ?_, List.forall_mem_singleton.2 ?_⟩
  · exact List.forall_mem_map.2 fun _ _ => nofun
  · exact List.forall_mem_map.2 fun _ _ => nofun

/-! ## Polynomial time -/

variable {Γ : Ctx} {I J : Γ.ι → Type} [∀ i, Enumeration (I i)] [∀ i, Enumeration (J i)] [∀ i, Enc (I i)]
  [∀ i, Enc (J i)] [∀ i, Enc.Injective (I i)] [∀ i, Enc.Injective (J i)] {bd : Γ.ι → RProg × ℕ → ℕ}

@[poly] theorem poly_code {o : Γ.ι → ROp} (h : Poly Γ o) : Poly Γ fun i => (o i).code := h
@[poly] theorem poly_gauss {ρ : Γ.ι → ℚ} (h : Poly Γ ρ) : Poly Γ fun i => ROp.gauss (ρ i) := (Poly.const 2).mk h
@[poly] theorem poly_disc {ρ : Γ.ι → ℚ} (h : Poly Γ ρ) : Poly Γ fun i => ROp.disc (ρ i) := (Poly.const 4).mk h

derive_poly layer given enum I
derive_poly unary realBd

derive_poly askReal as Brisk (askAns bd) given bd (bd (P, Enumeration.card J))
derive_poly unifProg

@[poly] theorem brisk_drawMod {q : Γ.ι → ℕ} (hI : PolyEnum Γ I) (hq : Poly Γ q) :
    Brisk Γ (fun _ => askAns (O := RAns) realBd) fun i => drawMod (I i) (q i) := by
  classical
  have hP := unifProg.poly hq hI
  refine .bind (askReal.brisk hP (realBd.polyU (hP.mk hI.enumCard.toPoly)).bd hI) (.pure ?_)
  poly

@[poly] theorem feas_drawMod {q : Γ.ι → ℕ} (hI : PolyEnum Γ I) (hq : Poly Γ q) :
    Feas Γ (fun _ => askAns (O := RAns) realBd) fun i => drawMod (I i) (q i) := (brisk_drawMod hI hq).feas

end QL.Common
