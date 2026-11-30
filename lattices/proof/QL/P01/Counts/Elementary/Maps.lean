/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Elementary.Pieces
public import QL.P01.Data.Input.ZGiven
public import QL.P01.Data.RankTwoEnc
public import QL.Algo.Lattice.Given.Enc
import QL.Data.Sizes.Rules
import QL.P01.Square.Theorem
import QL.P01.Maps.Under
import QL.P01.Maps.Root
import QL.Data.Sets.Closure
import QL.P01.Shape.Poly
public import QL.P01.Data.Poly.Relative
public import QL.P01.Shape.Basic
public import QL.P01.Weyl.Product

/-! # Lemma D.1: in any situation in which `(1 + l)^(δ²)` is polynomially bounded -/

public section

namespace QL

open Matrix Shape Square Maps

/-! ## The data of the square-root step on `L_ν` in polynomial time -/

section Root

variable {Γ : Ctx} {k δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))}
  {α : ∀ i, Path (ν i) (ν i)}

/-- Proof of D.1, Step 1, last sentence: the `ε_α²` by Lemma 20.12 (b) and (20.2). -/
@[poly] theorem Poly.epsRootSq (hν : Poly Γ ν) (hα : Poly Γ α) : Poly Γ fun i => epsRootSq (α i) := by
  have ranks := And.intro (Poly.rat_dimV (.path_shape hν hα)) (Poly.rat_dimV hν)
  have norm := Poly.pathNorm hν (Path.poly_tab hα)
  poly [Square.epsRootSq, ranks.1, ranks.2]

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} (hν : Poly Γ ν)
include hν

section
variable (hX : PBd Γ fun i => room (δ i) (2 * (ν i).cols))
include hX

omit hν hX in
private theorem cols_le_of_mem {δ : ℕ} {ν : Shape δ} (l : Approx.rootShapes ν) : l.1.cols ≤ 2 * ν.cols := by
  obtain ⟨α, -, e⟩ := Finset.mem_image.1 l.2
  exact e ▸ cols_shape_le α

/-- The set of the shapes `λ(α)`, from their list. -/
private theorem rootIndex (shapes : Poly Γ fun i (α : Path (ν i) (ν i)) => α.shape) :
    Idx Γ (fun i => Approx.rootShapes (ν i)) ∧ Flags (Γ.all fun i => Approx.rootShapes (ν i)) fun p => p.2.1.1 := by
  have family := Family.path hν hX
  have set : Poly Γ fun i => Approx.rootShapes (ν i) :=
    shapes.values.finset_of_list fun _ _ => by simp [Approx.rootShapes, Enumeration.complete]
  have le i : Enumeration.card (Approx.rootShapes (ν i)) ≤ Enumeration.card (Path (ν i) (ν i)) := by
    rw [Enumeration.card_eq, Enumeration.card_eq, Fintype.card_coe]
    exact Finset.card_image_le
  have small := Small.shape_of_bd family.base.bd_rank ((PBd.const 2).mul family.base.bd_cols)
  have member : Poly (Γ.all fun i => Approx.rootShapes (ν i)) fun p => p.2.1.1 :=
    Poly.resize_small (Γ := Γ.all _) (P := fun p l => l.cols ≤ 2 * (ν p.1).cols) Poly.var.val small.weaken
      fun p => cols_le_of_mem p.2.1
  exact ⟨.of_small (.coe_finset set) (family.idx.card.of_le le)
      (family.idx.sq.of_le fun i => Nat.mul_le_mul (le i) (le i))
      (small.of_leafCount_le fun _ l _ => ⟨l.1, cols_le_of_mem l, le_rfl⟩),
    .of_room member hX.weaken fun p => cols_le_of_mem p.2.1⟩

/-- D.1 (a): the paths, their shapes and the bases of flag vectors. -/
private theorem Computed.shapesText : Computed Γ ans (fun i => shapesText (ν i))
    fun i => (Path.shape, Weyl.flag (ν i), fun l => Weyl.flag l.1) := by
  have family := Family.path hν hX
  have base := family.base.unit
  refine ⟨?_, fun _ => plain_shapesText⟩
  kept paths := columnText .unit base.pathSegments fun o => (base.le o).pathList
  kept shapes := step ((family.base.paths_of (paths.app (.const ()))).enum.lam family.shape.shape)
  kept F := flagText .unit family.base.unit
  kept set := (rootIndex hν hX shapes).1.enum
  obtain ⟨index, flags⟩ := rootIndex hν hX shapes
  refine Computed.keep (flagText (μ := fun _ l => l.1) { index with enum := set } flags) fun o G => ?_
  along o
  clear o
  exact .pure (shapes.mk ((F.app (.const ())).mk G))

variable (b : Poly Γ fun i => ((Path.shape, Weyl.flag (ν i), fun l => Weyl.flag l.1) :
  (Path (ν i) (ν i) → Shape (δ i)) × Weyl.Flag (ν i) × ∀ l : Approx.rootShapes (ν i), Weyl.Flag l.1))

include b in
/-- D.1 (a), Steps 1 and 2, from the bases of flag vectors. -/
private theorem Computed.pathsOn :
    Computed Γ ans (fun i => pathsOn (Weyl.flag (ν i)) fun l => Weyl.flag l.1) fun _ => found Path.R := by
  have family := (Family.path hν hX).listed b.fst
  obtain ⟨index, flags⟩ := rootIndex hν hX b.fst
  have F := family.base.known b.snd.fst
  have G := flags.read b.snd.snd
  have shape := family.shape.shape
  have G' : Flagged (Γ.all fun i => Path (ν i) (ν i)) fun p => p.2.1.shape := G.le (.atShape shape)
  replace family := family.relist family.idx F.toFlags G'.toFlags
  refine ⟨?_, fun _ => plain_pathsOn⟩
  kept R := pathText family.idx (index.indexing b.snd.snd) F G shape
  exact (foundText (family.read R) (fun _ => decompHyp_path ..) F G').feas

/-- Lemma D.1 (a), Steps 1 and 2, as a text. -/
theorem Computed.pathsText : Computed Γ ans (fun i => pathsText (ν i)) fun _ => found Path.R := by
  refine ⟨?_, fun _ => plain_pathsText⟩
  kept b := shapesText hν hX
  exact (pathsOn hν hX b).feas

end

omit hν in
/-- The lattice `L_λ(α)` is read off the table of the `L_λ`. -/
private theorem atPaths (paths : Idx Γ fun i => Path (ν i) (ν i))
    (shapes : Poly Γ fun i (α : Path (ν i) (ν i)) => α.shape)
    (lattices : Poly Γ fun i (l : Approx.rootShapes (ν i)) => (U i).weyl l.1) :
    Poly Γ fun i (α : Path (ν i) (ν i)) => (U i).weyl α.shape :=
  have lattice : Poly (Γ.all fun i => Path (ν i) (ν i)) fun p => (U p.1).weyl p.2.1.shape :=
    lattices.member.le (.atShape shapes.member)
  paths.lam lattice

/-- D.1 (a) and the second part of (c), as they are used in 21.14. -/
theorem Computed.rootText (hk : PolyU Γ fun i => 2 ^ k i) (hX : PBd Γ fun i => room (δ i) (2 * (ν i).cols))
    (hU : Poly Γ U) : Computed Γ ans (fun i => rootText (U i) (ν i))
      fun i => (rootFiltered (U i) (varpi Path.R (EN (k i))), ssForm (ν i) (U i).T) := by
  refine ⟨?_, fun _ => plain_rootText _⟩
  kept b := shapesText hν hX
  kept d := pathsOn hν hX b
  replace d := (Family.path hν hX).known (fun _ => decompHyp_path ..) d
  kept over := step (d.over hk d.proj (e := fun _ => id) d.idx .refl)
  kept f := step (d.maps_all hk d.proj over)
  obtain ⟨index, flags⟩ := rootIndex hν hX b.fst
  have bases := flags.read b.snd.snd
  refine Computed.keep (weylText (μ := fun _ l => l.1) (index.indexing b.snd.snd) bases hk d.base.fin hU) fun o L => ?_
  along o
  clear o
  simp only [LatData.weylN_withData]
  kept 𝒮 := step (d.filteredAll_of (ε := fun _ => epsRoot) hk d.comp f (atPaths d.idx b.fst L))
  kept T := restrictText .unit d.F.weaken (.self (.en_one hk) d.base.fin d.base.fin hU.tl)
  exact .pure (𝒮.mk (T.app (.const ())))

end Root

/-! ## The parts of Lemma D.1 -/

section
variable {k δ g : ℕ} (U : LatData (EN k) (Fin δ))

/-- What (a) lists. -/
noncomputable abbrev Maps.pathEntries (ν : Shape δ) (α : Path ν ν) : Entry (EN k) ν α.shape :=
  let 𝒮 := rootFiltered U (varpi (Path.R (ν := ν) (ν' := ν)) (EN k))
  ⟨α.shape, epsRootSq α, ssMap α.R, compMat α.R, varpiZ Path.R α, 𝒮.lift α, 𝒮.theta α⟩

/-- What (b) (i) and (ii) list for every `m`, with the filtered spaces of Lemma 21.9 (a) and of Convention 21.12. -/
noncomputable abbrev Maps.powerEntries (hg : g ∈ Set.Ioo 0 δ) (m : ℕ) :=
  let 𝒮 := filteredAll U Alpha.R (varpi Alpha.R (EN k)) fun α : Alpha hg m => epsNear δ g m α.sh
  let 𝒮' := pieces U hg m (varpi Alpha.R (EN k)) fun α => epsNear δ g m α
  (fun α : Alpha hg m => Entry.mk α.nu (epsNear δ g m α.sh ^ 2) (ssMap α.R) (compMat α.R) (varpiZ Alpha.R α)
      (𝒮.lift α, 𝒮.theta α), fun α : Alpha hg m => epsNear δ g m α.sh,
    fun α => Piece.mk (𝒮'.lift α) (𝒮'.theta α) (𝒮'.compMat α), projLowMat hg m)

end

open Weyl
open Poly

variable {Γ : Ctx} {k δ g m j : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {ν : ∀ i, Shape (δ i)}
  {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}

/-- A lattice with a shape `ν ≠ 0` has positive rank and shows the degree of its field. -/
theorem Poly.degree_of_shape (hU : Poly Γ U) (h0 : ∀ i, ν i ≠ 0) : PolyU Γ fun i => 2 ^ k i :=
  hU.lat_degree fun i => rank_pos (h0 i)

private theorem le_pow_sq {δ : ℕ} (h : 0 < δ) (l : ℕ) : l ≤ (1 + l) ^ δ ^ 2 :=
  (Nat.le_add_left _ 1).trans (Nat.le_self_pow (pow_pos h 2).ne' _)

/-- The exponent `m` can be written in unary. -/
theorem PolyU.of_room (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (hm : Poly Γ m)
    (hX : PBd Γ fun i => (1 + m i) ^ δ i ^ 2) : PolyU Γ m :=
  .of_bd hm (hX.of_le fun i => le_pow_sq ((hg i).1.trans (hg i).2) _)

section Entries

variable {lam : ∀ i, Shape (δ i)}

variable {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, LinearOrder (J i)]
  {μ : ∀ i, J i → Shape (δ i)} {R : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℚ} (d : Kept Γ R)
include d

/-- The entries, from the matrices that are at hand, the numbers `ε_α²` and the maps. -/
private theorem Maps.Kept.entries [∀ i, Enc.Injective (J i)] {e : ∀ i, J i → ℚ}
    (he : Poly (Γ.all J) fun p => e p.1 p.2.1)
    {f : ∀ i α, ToForms (EN (k i)) (ν i) (μ i α) × ToForms (EN (k i)) (ν i) (μ i α)} (hf : Poly Γ f) :
    Poly Γ fun i α => Entry.mk (μ i α) (e i α) (ssMap (R i α)) (compMat (R i α)) (varpiZ (R i) α) (f i α) :=
  d.idx.lam (PolyT.cons (d.shape.shape.mk he) (PolyT.cons (d.map.poly.mk (d.comp.poly.mk d.proj.poly)) hf.member))

end Entries

section
variable (hν : Poly Γ ν) (h0 : ∀ i, ν i ≠ 0) (hX : PBd Γ fun i => (1 + (ν i).cols) ^ δ i ^ 2)
include hν h0 hX

/-- Lemma D.1 (a). -/
theorem Computed.partA (hU : Poly Γ U) :
    Computed Γ ans (fun i => partA (k i) (ν i)) fun i => pathEntries (U i) (ν i) := by
  have hr := hX.room_two_mul fun i => cols_pos.2 (h0 i)
  have hk := hU.degree_of_shape h0
  refine ⟨?_, fun _ => .bind plain_pathsText (.step_bind (.step_bind (.step_bind .pure)))⟩
  kept d := pathsText hν hr
  replace d := (Family.path hν hr).known (fun _ => decompHyp_path ..) d
  kept e := step (a := fun _ => epsRootSq) (d.idx.lam (by poly))
  kept over := step (d.over hk d.proj (e := fun _ => id) d.idx .refl)
  kept f := step (d.maps_all hk d.proj over)
  exact .pure (d.entries e.member f)

/-- Lemma D.1 (c), second part. -/
theorem Computed.powersText {H : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (EN (k i))} (hH : Poly Γ H) :
    Computed Γ ans (fun i => powersText (ν i) (H i)) fun i => ssForm (ν i) (H i) := by
  have h := Flags.of_printed hν h0 hX
  have form := PolyMat.self (.en_one (hH.matrix_degree fun i => rank_pos (h0 i))) h.fin h.fin hH
  refine ⟨?_, fun _ => .bind plain_flagText (.bind (plain_restrictText _) .pure)⟩
  kept F := flagText .unit h.unit
  kept T := restrictText .unit (h.unit.read F) form
  exact .pure (T.app (const ()))

end

/-- The part of a table that belongs to `𝒜_m⁺`. -/
private theorem evenPart {β : ∀ i, Alpha (hg i) (m i) → Type} [∀ i α, Enc (β i α)] {f : ∀ i α, β i α}
    (even : Idx Γ fun i => AlphaEven (hg i) (m i)) (hf : Poly Γ f) :
    Poly Γ fun i (α : AlphaEven (hg i) (m i)) => f i α.1 := even.lam (hf.member.le .even)

private theorem squares {e : ∀ i, Alpha (hg i) (m i) → ℚ} (index : Idx Γ fun i => Alpha (hg i) (m i)) (he : Poly Γ e) :
    Poly Γ fun i α => e i α ^ 2 := index.lam (he.member.rat_pow (un_const 2))

section
variable (hU : Poly Γ U) (hg' : Poly Γ g) (hm : Poly Γ m) (h1 : ∀ i, 1 ≤ m i)
  (hX : PBd Γ fun i => (1 + m i) ^ δ i ^ 2)
include hU hg' hm h1 hX

/-- Lemma D.1 (b) (i), and (ii) without `ι_0`. -/
theorem Computed.partB :
    Computed Γ ans (fun i => partB (k i) (hg i) (m i)) fun i => powerEntries (U i) (hg i) (m i) := by
  have hk := hU.lat_degree fun i => (hg i).1.trans (hg i).2
  have hδ := hU.lat_rank
  have hm := PolyU.of_room hg hm hX
  have hr := hX.room_two_mul h1
  refine ⟨?_, fun i => .bind (plain_alphaText (hg i) _)
    (.step_bind (.step_bind (.bind (plain_piecesText _) (.step_bind .pure))))⟩
  kept d := alphaText hδ hg' hm hr
  replace d := (Family.alpha hδ hg' hm hr).known (fun _ => decompHyp (hg _) _) d
  kept over := step (d.over hk d.proj (e := fun _ => id) d.idx .refl)
  kept f := step (d.maps_all hk d.proj over)
  have part := evenPart d.idx.evenPart over
  kept part := part
  kept p := piecesText hk hδ hg' hm h1 d part
  kept e := step (squares d.idx p.fst)
  exact .pure (.mk (d.entries e.member f) p)

end

section
variable (hU : Poly Γ U) (hg' : Poly Γ g) (hj : Poly Γ j) (h1 : ∀ i, 1 ≤ j i)
  (hX : PBd Γ fun i => (1 + 2 * j i) ^ δ i ^ 2)
include hU hg' hj h1 hX

/-- Lemma D.1 (b) for `m = 2 j`: `ι_0` of (ii), and (iii). -/
theorem Computed.partEven : Computed Γ ans (fun i => partEven (U i) (hg i) (j i))
    fun i => (iota0 (EN (k i)) (δ i) (g i) (j i), (Square.calculus (U i) (hg i) (j i)).psi₀) := by
  have hk := hU.lat_degree fun i => (hg i).1.trans (hg i).2
  have hX' : PBd Γ fun i => (1 + j i) ^ δ i ^ 2 := hX.of_le fun _ => Nat.pow_le_pow_left (by omega) _
  have hr := hX.room_two_mul fun i => Nat.mul_pos two_pos (h1 i)
  have hδ := hU.lat_rank
  have full := Flags.power hδ hg' ((const 2).nat_mul hj) hr fun _ => by omega
  have half := Flags.power hδ hg' hj hr fun _ => by omega
  replace hj := PolyU.of_room hg hj hX'
  refine ⟨?_, fun i => .bind plain_flagText (.bind plain_flagText (plain_evenText _ (hg i)))⟩
  kept F := flagText .unit full.unit
  replace F := full.readOne F
  kept F' := flagText .unit half.unit
  replace F' := half.readOne F'
  exact (evenText hk hδ hg' hj hr hU F F').feas

end

section
variable {F : ∀ i, List (ShapeForm (δ i) (EN (k i)))} (hU : Poly Γ U) (hF : Poly Γ F)
  (h0 : ∀ i, ((F i).map (·.1)).sum ≠ 0) (hX : PBd Γ fun i => (1 + Shape.cols ((F i).map (·.1)).sum) ^ δ i ^ 2)
include hU hF h0 hX

/-- Lemma D.1 (c), first part. -/
theorem Computed.factorsText : Computed Γ ans (fun i => factorsText (F i)) fun i => formProd (F i) := by
  have sum (i) : ((F i).map (·.1)).sum = ∑ j, ((F i).get j).1 := (Fin.sum_univ_fun_getElem ..).symm
  have factor : Poly (Γ.all fun i => Fin (F i).length) fun p => (F p.1).get p.2.1 := hF.weaken.list_get_apply var
  have hν : Poly Γ fun i => ((F i).map (·.1)).sum :=
    (finset_sum_pi (f := fun i j => (((F i).get j).1 : Fin (δ i) → ℕ)) (.fin hU.lat_rank)
      (finset_univ hF.list_get.enum_of_fun) factor.sigma_fst.ofAll var.nat_list_sum).of_enc fun _ => by
      rw [← coe_sum, sum]; rfl
  have h := Flags.of_printed hν h0 hX
  have forms : Poly Γ fun i j => ((F i).get j).2 := by poly
  have total : PBd Γ fun i => ∑ j, leafCount ((F i).get j).2 :=
    forms.leafCount.of_le fun i => by rw [leafCount_fun, Enumeration.sum_map_list]; exact Nat.le_add_left ..
  have h1 := en_one (hU.degree_of_shape h0)
  refine ⟨?_, fun i => .bind plain_flagText (.bind (plain_formText fun _ x y => ssVal_formProd x y (F i)) .pure)⟩
  kept G := flagText .unit h.unit
  have flags := h.unit.read G
  have values := flags.values h1.weaken forms.weaken total.weaken
  refine (formText .unit flags (values.congr fun _ => ?_) fun _ _ x y => ssVal_formProd x y _).keep
    fun _ Φ => .pure (Φ.app (const ()))
  simp only [← Fin.prod_univ_fun_getElem]
  rfl

end

variable {W : ∀ i, (U i).lat.Saturated} {y : ∀ i, SST (m i • ω (δ i) (g i)) → EN (k i)} (hU : Poly Γ U)
  (hy : Poly Γ y) (h : ∀ i, 0 < g i ∧ 1 ≤ m i) (hW : ∀ i, moduleRank (W i).1 = g i)
  (h0 : ∀ i, y i ≠ 0) (hs : ∀ i, yM _ _ *ᵥ y i ∈ Submodule.span (EN (k i))
    (flagLine (m i • ω (δ i) (g i)) fun _ => W i : Set (Tab (m i • ω (δ i) (g i)) → EN (k i))))
  (hX : PBd Γ fun i => (1 + m i) ^ δ i ^ 2)

include hW in
private theorem le_rank (i) : g i ≤ δ i := hW i ▸ (moduleRank_le_card _).trans_eq (Fintype.card_fin _)

include hU hy h hX in
/-- The space `W_E`; the index set of `y` shows `g` and `m`. -/
private theorem computed_under :
    Computed Γ ans (fun i => underText (le_rank hW i) (y i)) fun i => Maps.under (le_rank hW i) (y i) := by
  have le := le_rank hW
  have cols (i) : (m i • ω (δ i) (g i)).cols = m i := by rw [cols_smul, cols_ω (h i).1 (le i), mul_one]
  have tableau := (hy.enum_of_fun.list_head (h := fun _ => List.ne_nil_of_mem (Enumeration.complete (QL.ssTop _)))).val
  have hm : Poly Γ m := tableau.enum_of_fun.card.toPoly.congr fun i => (Fintype.card_fin _).trans (cols i)
  have hg : Poly Γ g :=
    (tableau.app (j := fun i => ⟨0, (cols i).symm ▸ (h i).2⟩) (const (0 : ℕ))).val.finset_card_nat.congr
      fun i => (IndexSubset.card _).trans (len_smul_ω (le i) _)
  have hk := hU.lat_degree fun i => (h i).1.trans_le (le i)
  have flags := Flags.power hU.lat_rank hg hm (hX.room_two_mul fun i => (h i).2) fun _ => by omega
  exact .underText hk hm hg flags hy

include hU hy h hW h0 hs hX

/-- Lemma D.1 (d). -/
theorem Computed.submoduleText {le : ∀ i, g i ≤ δ i} : Computed Γ ans (fun i => submoduleText (U i) (le i) (y i))
    fun i => List.ofFn fun a => List.ofFn (LatData.relHNF (W i) a) := by
  have hk := hU.lat_degree fun i => (h i).1.trans_le (le i)
  have under := computed_under (ans := ans) hU hy h hW hX
  refine ⟨under.keep fun o V => .step _ ?_, fun i => .bind (under.plain i) (Alg.Plain.step.congr ?_)⟩
  · exact data_written (hk.le o) (LatData.poly_T (hU.le o)).enum_of_matrix (hU.le o) V
  · rw [← cutSat_under (hW i) (h i).1 (le i) (h i).2 (h0 i) (hs i)]
    rfl

end QL
