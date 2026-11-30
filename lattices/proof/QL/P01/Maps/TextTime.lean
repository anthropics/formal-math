/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Maps.Along
public import QL.P01.Maps.Time
import QL.P01.Data.PseudoText
import QL.P01.Maps.Proj
import QL.P01.Shape.Poly
public import QL.Run.Short.Basic

/-! # The texts of Lemmas C.8 and D.1 are carried out in polynomial time

Every line is computed from the values of the lines before it, which the program keeps. -/

public section

namespace QL

open Matrix Shape Square Maps Weyl Poly

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}
  {k δ g : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)} {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
  {μ : ∀ i, J i → Shape (δ i)}

/-- An index set with the bounds that its list gives. -/
theorem Idx.of_enum (h : PolyEnum Γ J) : Idx Γ J := ⟨h, h.enumCard.bd, by poly, h.small⟩

/-- The member of a family. -/
theorem Poly.member [∀ i, Enc.Injective (J i)] {β : ∀ i, J i → Type} [∀ i j, Enc (β i j)] {f : ∀ i j, β i j}
    (h : Poly Γ f) :
    Poly (Γ.all J) fun p => f p.1 p.2.1 := h.weaken.app var

section Keep

variable {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {t : ∀ i, Alg (S i) (α i)} {a : ∀ i, α i}
  {f : ∀ i, α i → Alg (S i) (β i)}

/-- The text `t`, which has no call and no loop, is carried out in polynomial time, and its value is `a`. -/
structure Computed (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α : Γ.ι → Type} [∀ i, Enc (α i)]
    [pace : Pace]
    (ans : ∀ i, AllowedAnswers (S i)) (t : ∀ i, Alg (S i) (α i)) (a : ∀ i, α i) : Prop where
  feas : Feas Γ ans t
  plain i : (t i).Plain (a i)

/-- What follows reads the value, which is kept. -/
theorem Computed.keep (h : Computed Γ ans t a) (hf : ∀ {Δ : Ctx} {π} (_ : Δ.Le Γ π), (Poly Δ fun p => a (π p)) →
    Feas Δ (fun p => ans (π p)) fun p => f (π p) (a (π p))) : Feas Γ ans fun i => (t i).bind (f i) :=
  have value (p : (Γ.ext α fun i => (t i).Out (ans i)).ι) : p.2.1 = a p.1 := ((h.plain _).out ..).1 p.2.2
  h.feas.bind ((hf Ctx.Le.refl.ext (var.congr value)).congr fun p => by rw [value])

/-- An object that is used several times is computed once and kept. -/
theorem Poly.keep {u : ∀ i, Alg (S i) (β i)} (h : Poly Γ a) (hu : ∀ {Δ : Ctx} {π} (_ : Δ.Le Γ π),
    (Poly Δ fun p => a (π p)) → Feas Δ (fun p => ans (π p)) fun p => u (π p)) : Feas Γ ans u :=
  .share h (hu Ctx.Le.refl.ext)

/-- A marked line whose value `b` equals `a`. -/
theorem Computed.step {l} {b : ∀ i, α i} (h : Poly Γ a) (e : ∀ i, b i = a i := by exact fun _ => rfl) :
    Computed Γ ans (fun i => .step l (b i)) a :=
  (funext e : b = a).symm ▸ ⟨.step l h, fun _ => .step⟩

/-- The value of a text without calls. -/
theorem Computed.poly {t : ∀ i, Alg noInterface (α i)}
    (h : Computed Γ (pace := .free) (fun _ => ⊤) t a) : Poly Γ a :=
  .of_plain h.feas h.plain

end Keep

/-- The matrices `γ_k` and `𝖸⁻¹` are at hand. -/
theorem Flags.known (h : Flags Γ ν) (known : Poly Γ fun i => Weyl.flag (ν i)) : Flagged Γ ν :=
  have γ : Poly Γ fun i => gam (ν i) ℚ := PolyT.hd known
  have listed := h.indexing γ
  ⟨listed, γ, { listed.flagY.inv with poly := PolyT.tl known }⟩

section Read
variable [∀ i, Enc.Injective (J i)]

/-- A family of matrices that has been kept; the bounds are those of `h`. -/
theorem PolyMat.read {L L' R : (Γ.all J).ι → Type} [∀ p, Enumeration (L p)] [∀ p, Enc (L p)] [∀ p, Enumeration (L' p)]
    [∀ p, Enc (L' p)] [∀ p, CommRing (R p)] [∀ p, Enc (R p)] [PRing R] [∀ p, Height (R p)]
    {A : ∀ p, Matrix (L p) (L' p) (R p)} (h : PolyMat (Γ.all J) A) (known : Poly Γ fun i j => A ⟨i, j, trivial⟩) :
    PolyMat (Γ.all J) A :=
  { h with poly := known.member }

/-- The same for subspaces. -/
theorem PolySub.read {L : (Γ.all J).ι → Type} [∀ p, Fintype (L p)] [∀ p, Enumeration (L p)] [∀ p, Enc (L p)]
    {W : ∀ p, Submodule ℚ (L p → ℚ)} (h : PolySub (Γ.all J) W) (kept : Poly Γ fun i j => W ⟨i, j, trivial⟩) :
    PolySub (Γ.all J) W :=
  { h with poly := kept.member.projOf }

/-- The matrices `γ_k` and `𝖸⁻¹` that have been kept. -/
theorem Flags.read {δ : (Γ.all J).ι → ℕ} {μ : ∀ p, Shape (δ p)} (h : Flags (Γ.all J) μ)
    (known : Poly Γ fun i j => Weyl.flag (μ ⟨i, j, trivial⟩)) : Flagged (Γ.all J) μ :=
  h.known known.member

/-- The shapes that have been kept. -/
theorem Flags.reading (h : Flags (Γ.all J) fun p => μ p.1 p.2.1) (known : Poly Γ μ) :
    Flags (Γ.all J) fun p => μ p.1 p.2.1 :=
  { h with shape := known.member.resize h.shape.leafCount }

variable [∀ i, LinearOrder (J i)] {R : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℚ} (h : Family Γ R)
include h

/-- The indices and the shapes that have been kept. -/
theorem Maps.Family.listed (known : Poly Γ μ) : Family Γ R :=
  { h with idx := h.idx.indexing known, shape := .ofShape known.member h.shape.work }

/-- The maps `R_α` that have been kept. -/
theorem Maps.Family.read (known : Poly Γ fun i α => ssMap (R i α)) : Family Γ R := { h with map := h.map.read known }

omit [∀ i, Enc.Injective (J i)] in
/-- The lists of indices and of tableaux are those that have been kept. -/
theorem Maps.Family.relist (idx : Idx Γ J) (base : Flags Γ ν) (shape : Flags (Γ.all J) fun p => μ p.1 p.2.1) :
    Family Γ R :=
  { h with idx, base, shape, map := { h.map with rows := shape.sst, cols := (base.sst.prod base.sst).weaken } }

end Read

/-- The matrices of the `1 + ε_ab` on `V_ν ⊗ V_ν`, from those on `V_ν`. -/
private theorem Flags.squares (h : Flags Γ ν)
    (a : Poly Γ fun i (p : Off (δ i)) => QL.ssMat (ν i) (Matrix.transvection p.1.1 p.1.2 (1 : ℚ))) :
    Poly Γ fun i (p : Off (δ i)) => kroneckerMap (· * ·) (QL.ssMat (ν i) (Matrix.transvection p.1.1 p.1.2 (1 : ℚ)))
      (QL.ssMat (ν i) (Matrix.transvection p.1.1 p.1.2 (1 : ℚ))) :=
  have factor := (h.weaken.ssMat h.transvection).read a
  h.off.lam (factor.kron factor).poly

/-- The family with one member. -/
theorem Flags.unit (h : Flags Γ ν) : Flags (Γ.all fun _ => Unit) fun p => ν p.1 := h.weaken

/-- The only member of a family. -/
theorem Ctx.Le.single : Γ.Le (Γ.all fun _ => Unit) fun i => ⟨i, (), trivial⟩ :=
  Ctx.Le.refl.cut (const ()) fun _ => trivial

/-- What is known for the shapes is known for the shape of a path. -/
theorem Ctx.Le.atShape (shape : Poly (Γ.all fun i => Path (ν i) (ν i)) fun p => p.2.1.shape) :
    (Γ.all fun i => Path (ν i) (ν i)).Le (Γ.all fun i => Approx.rootShapes (ν i))
      fun p => ⟨p.1, p.2.1.member, trivial⟩ :=
  Ctx.Le.refl.ext.cut shape.subtypeMk fun _ => trivial

/-- The matrices `γ_k` and `𝖸⁻¹` that have been kept, for one shape. -/
theorem Flags.readOne (h : Flags Γ ν) (known : Poly Γ fun i (_ : Unit) => Weyl.flag (ν i)) : Flagged Γ ν :=
  (h.unit.read known).le .single

section Factors

variable {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, CharZero (K i)] [∀ i, Enc (K i)] [PField K] [∀ i, Height (K i)]
  {c : ∀ i, List (Σ ν : Shape (δ i), MForm (K i) (SST ν))} (h : Flagged Γ ν) (h1 : Poly Γ fun i => (1 : K i))
  (hc : Poly Γ c)
include hc

omit [∀ i, Field (K i)] [∀ i, CharZero (K i)] [PField K] [∀ i, Height (K i)] in
/-- The forms and the metrics in a list, and their bits. -/
private theorem Poly.factor_parts :
    ((Poly Γ fun i j => ((c i).get j).2.φ) ∧ PBd Γ fun i => ∑ j, QL.leafCount ((c i).get j).2.φ) ∧
      (Poly Γ fun i j => ((c i).get j).2.G) ∧ PBd Γ fun i => ∑ j, QL.leafCount ((c i).get j).2.G := by
  have index := hc.list_get.enum_of_fun
  have factor := PolyT.tl (hc.weaken.list_get_apply (var (α := fun i => Fin (c i).length) (P := fun _ _ => True)))
  have total {n : ∀ i, Fin (c i).length → ℕ} (le : ∀ i j, n i j ≤ QL.leafCount ((c i).get j)) :
      PBd Γ fun i => ∑ j, n i j :=
    hc.leafCount.of_le fun i => (Finset.sum_le_sum fun j _ => le i j).trans
      ((Fin.sum_univ_fun_getElem ..).trans_le ((Nat.le_succ _).trans_eq (leafCount_list _).symm))
  exact ⟨⟨by poly, total fun _ _ => le_add_left (Nat.le_add_right ..)⟩, by poly,
    total fun _ _ => le_add_left (le_add_left (Nat.le_add_right ..))⟩

include h h1

/-- The vectors `γ_k 𝗉_μ` for the shapes `μ` in a list. -/
theorem Flagged.factorVectors :
    Poly Γ fun i (Q : SST (ν i)) j => ssVal ((c i).get j).1 (Weyl.gam (ν i) (K i) Q) :=
  have ⟨⟨forms, total⟩, _⟩ := hc.factor_parts
  h.vectors h1 forms total

/-- The values at the `(w_k, w_k')` of the products of the forms and of the metrics in a list. -/
theorem Flagged.factors (vectors : Poly Γ fun i (Q : SST (ν i)) j => ssVal ((c i).get j).1 (Weyl.gam (ν i) (K i) Q)) :
    (PolyMat Γ fun i => of fun Q Q' => ((c i).map fun x =>
      ssVal x.1 (Weyl.gam (ν i) _ Q) ⬝ᵥ x.2.φ *ᵥ ssVal x.1 (Weyl.gam (ν i) _ Q')).prod) ∧
    PolyMat Γ fun i => of fun Q Q' => ((c i).map fun x =>
      ssVal x.1 (Weyl.gam (ν i) _ Q) ⬝ᵥ x.2.G *ᵥ ssVal x.1 (Weyl.gam (ν i) _ Q')).prod := by
  obtain ⟨⟨forms, total⟩, metrics, total'⟩ := hc.factor_parts
  have φ := h.values_of h1 forms total vectors
  have G := h.values_of h1 metrics total' vectors
  refine ⟨φ.congr fun _ => ?_, G.congr fun _ => ?_⟩ <;> simp only [← Fin.prod_univ_fun_getElem] <;> rfl

end Factors

/-- The product of the bounds. -/
theorem Poly.factor_bounds {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, Enc (K i)]
    {c : ∀ i, List (Σ ν : Shape (δ i), MForm (K i) (SST ν))} (hc : Poly Γ c) :
    Poly Γ fun i => ((c i).map (·.2.s)).prod := by poly

namespace Computed

variable [∀ i, Enc.Injective (J i)] (hJ : Idx Γ J)
include hJ

/-- The lists of sequences are kept, and the finished lists are read off them. -/
theorem columnText {line} {P : ∀ i j, Tab (μ i j) → Prop}
    (all : Poly (Γ.all J) fun p => segments (μ p.1 p.2.1) (P p.1 p.2.1))
    (last : ∀ {Δ : Ctx} {π}, Δ.Le (Γ.all J) π → (Poly Δ fun p => segments (μ (π p).1 (π p).2.1) (P _ (π p).2.1)) →
      Poly Δ fun p => (segments (μ (π p).1 (π p).2.1) (P _ (π p).2.1)).getLastD []) :
    Computed Γ ans (fun i => columnText line (P i)) fun i j => (segments (μ i j) (P i j)).getLastD [] :=
  ⟨(step (hJ.lam all)).keep fun o known => .step _ ((hJ.le o).lam (last o.all known.member)),
    fun _ => plain_columnText⟩

/-- Lemma C.8 (a), second to fourth paragraph of the proof: the `γ_k`, `𝖸⁻¹` and `𝖸`. -/
theorem basisText (h : Flags (Γ.all J) fun p => μ p.1 p.2.1) :
    Computed Γ ans (fun i => basisText (μ i)) fun i => (fun j => Weyl.flag (μ i j), fun j => flagY (μ i j)) := by
  refine ⟨?_, fun _ => plain_basisText⟩
  have listed : Poly Γ fun i j => (Enumeration.list : List (Pts (pos (μ i j)) (μ i j).cols)) := hJ.lam h.pts.enum
  kept tableaux := columnText hJ h.sstSegments fun o => (h.le o).sstList
  replace h := Flags.mk h.toShaped (h.sst_of tableaux.member).enum
  kept grid := listed
  have all := { h.pts with enum := grid.member.resize h.pts.enum.leafCount }
  kept coords := hJ.lam (h.coords all)
    (f := fun _ j => of fun u : Pts (pos (μ _ j)) (μ _ j).cols => ssVal (μ _ j) (ptMat ℚ u))
  replace coords := coords.member.resize (h.coords all).leafCount
  kept points := step (hJ.lam (Flags.first all coords))
  kept numbered := hJ.lam (h.numbered all points.member) (f := fun _ j Q => (num (μ _ j) Q).1)
  kept γ := step (hJ.lam (h.gam_rat numbered.member)) fun _ => funext fun _ => funext (point_eq _)
  have Y := h.flagY_read coords numbered.member
  kept keptY := step (hJ.lam Y.poly)
  kept inv := step (hJ.lam (Y.read keptY).inv.poly)
  exact .pure ((hJ.lam (γ.member.mk inv.member)).mk keptY)

theorem flagText (h : Flags (Γ.all J) fun p => μ p.1 p.2.1) :
    Computed Γ ans (fun i => flagText (μ i)) fun i j => Weyl.flag (μ i j) :=
  ⟨(basisText hJ h).keep fun _ known => .pure known.fst, fun _ => plain_flagText⟩

variable (h : Flagged (Γ.all J) fun p => μ p.1 p.2.1)
include h

section
variable {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, CharZero (K i)] [∀ i, Enc (K i)] [PField K] [∀ i, Height (K i)]

/-- Forms from their values at the `(w_k, w_k')`. -/
theorem formText {V : ∀ i, J i → Matrix (Fin (δ i)) (Fin (δ i)) (K i) → Matrix (Fin (δ i)) (Fin (δ i)) (K i) → K i}
    {Φ : ∀ i j, Matrix (SST (μ i j)) (SST (μ i j)) (K i)}
    (hV : PolyMat (Γ.all J) fun p => of fun Q Q' =>
      V p.1 p.2.1 (gam (μ p.1 p.2.1) _ Q) (gam (μ p.1 p.2.1) _ Q'))
    (e : ∀ i j x y, ssVal (μ i j) x ⬝ᵥ Φ i j *ᵥ ssVal (μ i j) y = V i j x y) :
    Computed Γ ans (fun i => formText (fun j => Weyl.flag (μ i j)) (V i)) Φ := by
  refine ⟨?_, fun i => plain_formText (e i)⟩
  kept values := step (a := fun i j => of fun Q Q' => V i j (gam (μ i j) _ Q) (gam (μ i j) _ Q')) (hJ.lam hV.poly)
    fun _ => by simp only [flag_map]
  have inv := h.flagInv hV.unit
  refine .step _ (hJ.lam (.share inv.poly fun known => ?_))
  replace inv := { inv.weaken with poly := known }
  exact ((inv.transpose.mul (hV.read values).weaken).mul inv).poly

/-- Lemma D.1 (c), second part. -/
theorem restrictText {H : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (K i)} (hH : PolyMat Γ H) :
    Computed Γ ans (fun i => restrictText (fun j => Weyl.flag (μ i j)) (H i)) fun i j => ssForm (μ i j) (H i) :=
  formText hJ h ((h.gram hH.weaken).congr fun _ => by simp only [flagVal, form_eq_prod, factor_eq_det])
    fun _ _ _ _ => (flagVal_eq ..).symm

end

/-- D.1, before Step 1. -/
theorem actText : Computed Γ ans (fun i => actText fun j => Weyl.flag (μ i j))
    fun i j p => ssMat (μ i j) (transvection p.1.1 p.1.2 1) := by
  have moved : Poly Γ fun i j (p : Off (δ i)) =>
      of fun Q k => ssVal (μ i j) (transvection p.1.1 p.1.2 1 * gam (μ i j) ℚ k) Q :=
    hJ.lam (h.off.lam (h.weaken.moved h.transvection).poly)
  refine ⟨?_, fun _ => plain_actText⟩
  kept vectors := step moved fun _ => by simp only [Weyl.flag]
  have values := (h.weaken.moved h.transvection).read vectors.member
  exact .step _ (hJ.lam (h.off.lam (values.mul h.inv.weaken).poly))

omit [∀ i, Enc.Injective (J i)] in
/-- Proof of C.8 (a), last sentence: the partial products, once for each weight. -/
private theorem productTable {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} (hk : PolyU Γ fun i => 2 ^ k i)
    (hδ : Idx Γ fun i => Fin (δ i)) (hU : Poly Γ U) :
    Poly Γ fun i => (weights (μ i)).map fun σ => (σ, partials (U i).ideal σ) := by
  obtain ⟨l, hl, le⟩ := h.bd_cols.of_ext hJ.label
  have lists : Poly Γ fun i j => Enumeration.list.map fun Q : SST (μ i j) => Q.1.wt :=
    hJ.lam (h.sst.lam (word_wt h.rank.weaken var.val)).values
  have all : Poly Γ fun i => weights (μ i) := lists.values.list_flatten.list_dedup
  refine all.list_map (var.mk (poly_partials hk.weaken hδ.weaken hU.weaken hl.weaken (fun p a => ?_) var))
  obtain ⟨j, Q, e⟩ := mem_weights.1 p.2.2
  exact e ▸ (wt_le Q.1 a).trans (le _ j trivial)

omit [∀ i, Enc.Injective (J i)] hJ in
/-- The partial products for a tableau are looked up at its weight. -/
private theorem productRead {U : ∀ i, LatData (EN (k i)) (Fin (δ i))}
    (table : Poly Γ fun i => (weights (μ i)).map fun σ => (σ, partials (U i).ideal σ)) :
    Poly ((Γ.all J).all fun p => SST (μ p.1 p.2.1)) fun p => partials (U p.1.1).ideal p.2.1.1.wt :=
  have weight : Poly ((Γ.all J).all fun p => SST (μ p.1 p.2.1)) fun p => p.2.1.1.wt := word_wt h.rank.weaken var.val
  ((weight.list_lookup table.weaken.weaken).option_getD nil).congr fun _ => by
    rw [lookup_weights, Option.getD_some]

/-- C.8 (a): the lattices, from the Gram matrices and the ideals. -/
theorem weylText {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} (hk : PolyU Γ fun i => 2 ^ k i)
    (hδ : Idx Γ fun i => Fin (δ i)) (hU : Poly Γ U) :
    Computed Γ ans (fun i => weylText (fun j => Weyl.flag (μ i j)) (U i)) fun i j => (U i).weyl (μ i j) := by
  refine ⟨?_, fun _ => plain_weylText _⟩
  kept T := restrictText hJ h (H := fun i => (U i).T) (.self (en_one hk) hδ hδ hU.tl)
  kept P := step (productTable hJ h hk hδ hU)
  kept I := step (hJ.lam (h.toFlags.ideals hk.weaken hU.weaken (productRead h P)))
    fun _ => funext fun _ => funext fun _ => lookup_partials ..
  refine .pure (hJ.lam (congr (a := fun p => LatData.weyl _ _) ?_ fun _ => (LatData.withData_self _).symm))
  exact I.member.mk T.member

/-- D.1, Step 1: the spaces `𝓜_λ`. -/
theorem homText (hν : Flagged Γ ν) :
    Computed Γ ans (fun i => homText (Weyl.flag (ν i)) fun α => Weyl.flag (μ i α))
      fun i α => ssHom (ν i) (ν i) (μ i α) := by
  have base := hν.toFlags.weaken (α := J) (P := fun _ _ => True)
  refine ⟨?_, fun _ => plain_homText⟩
  kept a := actText .unit hν.weaken
  kept b := actText hJ h
  kept square := hν.toFlags.squares (a.app (const ()))
  have left := base.weaken.ssMat base.transvection
  have right := (h.toFlags.weaken.ssMat base.transvection).read b.member
  exact .step _ (hJ.lam (base.ssHom_of base h.toFlags ((left.kron left).read square.weaken) right).poly)

/-- Lemma D.1 (b) (i), Step 3: the maps that are fixed by one coordinate. -/
theorem chartText {sh : ∀ i, J i → Shape (δ i)} {R : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℚ}
    (hν : Flagged Γ ν) (hg : Poly Γ g) (le : ∀ i, g i ≤ δ i) (hs : Poly (Γ.all J) fun p => sh p.1 p.2.1)
    (cols : PBd (Γ.all J) fun p => (sh p.1 p.2.1).cols) (chart : ∀ i α, IsChart (g i) (sh i α) (R i α)) :
    Computed Γ ans (fun i => chartText (g i) (sh i) (Weyl.flag (ν i)) fun α => Weyl.flag (μ i α))
      fun i α => ssMap (R i α) := by
  have values : Poly Γ fun i α => Dsh (sh i α) (anti (δ i - g i) (g i)) := by poly [Flags.chartVal]
  refine ⟨?_, fun i => plain_chartText (chart i)⟩
  kept M := homText hJ h hν
  have hom := (hν.toFlags.weaken.ssHom hν.toFlags.weaken h.toFlags).read M
  kept x := step (hν.chartVec hg)
  kept d := step values
  have maps := hν.toFlags.weaken.chart h.toFlags hom x.weaken d.member fun p => chart _ _
  exact (step (hJ.lam maps.poly) fun _ => funext fun α => (chart _ α).onLine).feas

omit h in
/-- Lemma C.8 (a), first item: the encodings of the lattices. -/
theorem latText {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} (h : Flags (Γ.all J) fun p => μ p.1 p.2.1)
    (hk : PolyU Γ fun i => 2 ^ k i) (hδ : Idx Γ fun i => Fin (δ i)) (hU : Poly Γ U) :
    Computed Γ ans (fun i => latText (μ i) (U i)) fun i j => (U i).weyl (μ i j) := by
  refine ⟨?_, fun _ => plain_latText _⟩
  have listed : Poly Γ μ := hJ.lam h.shape
  kept shapes := listed
  replace hJ := hJ.indexing shapes
  replace h := h.reading shapes
  kept F := flagText hJ h
  exact (weylText hJ (h.read F) hk hδ hU).feas

section
variable {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, CharZero (K i)] [∀ i, Enc (K i)] [PField K] [∀ i, Height (K i)]
  {c : ∀ i, J i → List (Σ ν : Shape (δ i), MForm (K i) (SST ν))} {x : ∀ i j, MForm (K i) (SST (μ i j))}

/-- The products, from the vectors `γ_k 𝗉_μ` for the shapes of the factors. -/
private theorem productFrom (h1 : Poly Γ fun i => (1 : K i)) (hc : Poly (Γ.all J) fun p => c p.1 p.2.1)
    (vectors : Poly Γ fun i j (Q : SST (μ i j)) a => ssVal ((c i j).get a).1 (gam (μ i j) (K i) Q))
    (prod : ∀ i j, IsProduct (c i j) (x i j)) : Feas Γ ans fun i => productOn (fun j => Weyl.flag (μ i j)) (c i) := by
  obtain ⟨forms, metrics⟩ := h.factors h1.weaken hc vectors.member
  kept φ := formText hJ h forms fun _ j => (prod _ j).φ
  kept G := formText hJ h metrics fun _ j => (prod _ j).G
  exact .step _ (hJ.lam ((φ.member.mk (G.member.mk (factor_bounds hc))).of_enc fun _ => rfl))

/-- The vectors `γ_k 𝗉_μ` serve the forms and the metrics. -/
private theorem productOf (h1 : Poly Γ fun i => (1 : K i)) (hc : Poly (Γ.all J) fun p => c p.1 p.2.1)
    (prod : ∀ i j, IsProduct (c i j) (x i j)) : Feas Γ ans fun i => productOn (fun j => Weyl.flag (μ i j)) (c i) :=
  have vectors : Poly Γ fun i j (Q : SST (μ i j)) a => ssVal ((c i j).get a).1 (gam (μ i j) (K i) Q) :=
    hJ.lam (h.factorVectors h1.weaken hc)
  vectors.keep fun {_ π} o vectors => productFrom (μ := fun p => μ (π p)) (c := fun p => c (π p)) (hJ.le o)
    (h.le o.all) (h1.le o) (hc.le o.all) vectors fun _ => prod _

/-- The products, from the basis of flag vectors. -/
theorem productOn (h1 : Poly Γ fun i => (1 : K i)) (hc : Poly (Γ.all J) fun p => c p.1 p.2.1)
    (prod : ∀ i j, IsProduct (c i j) (x i j)) :
    Computed Γ ans (fun i => productOn (fun j => Weyl.flag (μ i j)) (c i)) x :=
  have lists : Poly Γ c := hJ.lam hc
  ⟨lists.keep fun {_ π} o lists => productOf (μ := fun p => μ (π p)) (c := fun p => c (π p)) (hJ.le o)
    (h.le o.all) (h1.le o) (lists.member.resize (hc.le o.all).leafCount) fun _ => prod _,
    fun i => plain_productOn (prod i)⟩

omit h in
/-- Lemma D.1 (c), first part. -/
theorem productText (h : Flags (Γ.all J) fun p => μ p.1 p.2.1) (h1 : Poly Γ fun i => (1 : K i))
    (hc : Poly (Γ.all J) fun p => c p.1 p.2.1) (prod : ∀ i j, IsProduct (c i j) (x i j)) :
    Computed Γ ans (fun i => productText (μ i) (c i)) x := by
  refine ⟨?_, fun i => plain_productText (prod i)⟩
  have listed : Poly Γ μ := hJ.lam h.shape
  kept shapes := listed
  replace hJ := hJ.indexing shapes
  replace h := h.reading shapes
  kept F := flagText hJ h
  exact (productOn hJ (h.read F) h1 hc prod).feas

end

end Computed

namespace Computed

/-- Lemma D.1 (a) (ii), Step 1: the maps `R_α`, `α ∈ 𝒜(ν,ν)`. -/
theorem pathText (hJ : Idx Γ fun i => Path (ν i) (ν i)) (hL : Idx Γ fun i => Approx.rootShapes (ν i))
    (hν : Flagged Γ ν) (G : Flagged (Γ.all fun i => Approx.rootShapes (ν i)) fun p => p.2.1.1)
    (shape : Poly (Γ.all fun i => Path (ν i) (ν i)) fun p => p.2.1.shape) :
    Computed Γ ans (fun i => pathText (Weyl.flag (ν i)) fun l => Weyl.flag l.1) fun _ α => ssMap α.R := by
  have h : Flagged (Γ.all fun i => Path (ν i) (ν i)) fun p => p.2.1.shape := G.le (.atShape shape)
  have over := hν.toFlags.weaken (α := fun i => Approx.rootShapes (ν i)) (P := fun _ _ => True)
  have base := hν.toFlags.weaken (α := fun i => Path (ν i) (ν i)) (P := fun _ _ => True)
  have one := PolyMat.one (const (1 : ℚ)) hν.fin
  refine ⟨?_, fun _ => plain_pathText⟩
  refine Computed.keep (homText (μ := fun i (l : Approx.rootShapes (ν i)) => l.1) hL G hν) fun o M => ?_
  along o
  clear o
  have hom := PolyMat.le ((over.ssHom over G.toFlags).read M) (.atShape shape)
  have below := base.below base h.toFlags var hom
  kept B := step (hJ.lam (f := fun _ α => α.ssBelow) below.poly)
  replace below := PolySub.read below B
  kept T := restrictText .unit hν.weaken one
  replace T := ((hν.toFlags.unit.ssForm_one.read T).le .single).inv
  kept inv := T.poly
  replace T := { T with poly := inv }
  replace T := T.kron T
  kept both := T.poly
  replace T := { T with poly := both }
  refine Computed.keep (restrictText (μ := fun _ l => l.1) hL G one) fun o T' => ?_
  along o
  clear o
  have metric := (G.toFlags.ssForm_one.read T').le (.atShape shape)
  have line := base.line base h.toFlags var hom below T.weaken metric
  kept L := step (hJ.lam (f := fun _ α => α.ssLine) line.poly)
  have maps := base.pathR_of base h.toFlags var (.read line L)
  exact (step (hJ.lam maps.poly) fun _ => funext onLine_path).feas

section
variable {m : Γ.ι → ℕ} {le : ∀ i, g i ≤ δ i} (hk : PolyU Γ fun i => 2 ^ k i) (hm : Poly Γ m) (hg : Poly Γ g)
include hk hm hg

/-- D.1 (d), from the coordinates of `y` on. -/
private theorem underRest {y : ∀ i, SST (m i • ω (δ i) (g i)) → EN (k i)}
    (h : Flagged Γ fun i => m i • ω (δ i) (g i)) (b : Poly Γ fun i => flagInv _ (EN (k i)) *ᵥ y i) :
    Feas Γ ans fun i => (Alg.step [104, 1, 4, 5] (firstCol (le i) (yM _ _ *ᵥ y i))).bind fun S₀ =>
      (Alg.step [104, 1, 4, 6] (ratios (m i) S₀ (yM _ _ *ᵥ y i))).bind fun ξ => .step [104, 1, 4, 7] (wedgeKer ξ) := by
  have h1 := en_one hk
  kept S₀ := step (h.firstCol (le := le) h1 hm hg b) fun _ => by with_reducible_and_instances rfl
  have column := h.ratios h1 hm hg b S₀
  refine Feas.step_share (.share column.poly fun known =>
    Poly.lam column.rows.enum.weaken (known.weaken.mapp var (const ()))) fun ξ => ?_
  exact .step _ (h.toFlags.weaken.wedgeKer h1.weaken hg.weaken
    { column.weaken with poly := matrix_ext column.rows.enum.weaken .const (ξ.weaken.app var₁) })

/-- Lemma D.1 (d), Step 4. -/
theorem underText {y : ∀ i, SST (m i • ω (δ i) (g i)) → EN (k i)} (h : Flags Γ fun i => m i • ω (δ i) (g i))
    (hy : Poly Γ y) : Computed Γ ans (fun i => underText (le i) (y i)) fun i => Maps.under (le i) (y i) := by
  have h1 := en_one hk
  refine ⟨?_, fun _ => plain_underText ..⟩
  kept F := flagText .unit h.unit
  have flags := h.readOne F
  kept b := step (mulVec h1 (flags.flagInv h1).poly hy)
  exact (underRest hk hm hg flags b).congr fun _ => by rw [← coords_flag]; rfl

end

variable [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)] [∀ i, Enc.Injective (J i)]
  {R : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℚ} (h : Family Γ R)
include h

/-- Lemma D.1 (a) (ii), (b) (i), Step 1, last sentence: the maps `F ↦ [F]_α`. -/
theorem compText {π : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℤ}
    (dec : ∀ i, DecompHyp (ν i) (ν i) (μ i) (R i) (π i)) :
    Computed Γ ans (fun i => compText fun α => ssMap (R i α)) fun i α => compMat (R i α) := by
  refine ⟨?_, fun i => plain_compText (dec i)⟩
  kept A := step (h.inverse dec) fun i => pinv_allR (dec i)
  exact .pure (h.idx.lam (h.compAt_of dec A).poly)

omit [∀ i, Fintype (J i)] in
/-- Lemma D.1 (a) (iii), (b) (i), Step 2: the projections `ϖ_α`. -/
theorem projText : Computed Γ ans (fun i => projText fun α => ssMap (R i α)) fun i => varpiZ (R i) := by
  refine ⟨?_, fun _ => plain_projText⟩
  kept X := step h.spaces
  kept table := h.weightTable
  kept W := step table.weightList
  kept b := step (h.bases W table X)
  kept n := step (h.segments W table X)
  simp only [getD_weights]
  exact .step _ (h.idx.lam (h.varpiZ_of W b n).poly)

/-- D.1 (a), (b): the other matrices, from those of the `R_α`. -/
theorem foundText {π : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℤ}
    (dec : ∀ i, DecompHyp (ν i) (ν i) (μ i) (R i) (π i)) (F : Flagged Γ ν)
    (G : Flagged (Γ.all J) fun p => μ p.1 p.2.1) :
    Computed Γ ans (fun i => foundText (fun α => ssMap (R i α)) (Weyl.flag (ν i)) fun α => Weyl.flag (μ i α))
      fun i => found (R i) := by
  have bases : Poly Γ fun i => (Weyl.flag (ν i), fun α => Weyl.flag (μ i α)) :=
    (F.γ.mk F.inv.poly).mk (h.idx.lam (G.γ.mk G.inv.poly))
  have maps : Poly Γ fun i α => ssMap (R i α) := h.idx.lam h.map.poly
  refine ⟨?_, fun i => plain_foundText (dec i)⟩
  kept C := compText h dec
  kept ϖ := projText h
  exact .pure (bases.fst.mk (bases.snd.mk (maps.mk (C.mk ϖ))))

end Computed

private theorem Poly.found_parts {d : ∀ i, Found (ν i) (μ i)} (h : Poly Γ d) :
    Poly Γ fun i => ((d i).F, (d i).G, (d i).R, (d i).C, (d i).ϖ) := h

section Kept

variable [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)] [∀ i, Enc.Injective (J i)]
  {R : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℚ}

variable (Γ R) in
/-- The bases and the matrices for the maps `R_α` are at hand. -/
structure Maps.Kept : Prop extends Family Γ R where
  F : Flagged Γ ν
  G : Flagged (Γ.all J) fun p => μ p.1 p.2.1
  comp : PolyMat (Γ.all J) fun p => compMat (R p.1 p.2.1)
  proj : PolyMat (Γ.all J) fun p => varpiZ (R p.1) p.2.1

local_rules [le] Maps.Kept

/-- They are read off the value of the text, which has been kept. -/
theorem Maps.Family.known {P : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℤ} (h : Family Γ R)
    (dec : ∀ i, DecompHyp (ν i) (ν i) (μ i) (R i) (P i)) (d : Poly Γ fun i => found (R i)) : Kept Γ R := by
  have bases := d.found_parts.snd.fst
  have matrices := d.found_parts.snd.snd
  have F := h.base.known d.found_parts.fst
  have G := h.shape.read bases
  have family := (h.read matrices.fst).relist (h.idx.indexing bases) F.toFlags G.toFlags
  exact ⟨family, F, G, (family.compAt dec).read matrices.snd.fst, family.varpiZAt.read matrices.snd.snd⟩

end Kept

end QL
