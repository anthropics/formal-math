/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Maps.Text
public import QL.P01.Data.WeylTime
import QL.P01.Shape.Poly
import QL.P01.Weyl.Product
import QL.P01.Maps.Proj
import QL.Poly.Tactic.Reuse.Keep
import QL.LinAlg.Tensor.Shuffle
public import QL.Text.Alg.Loops.Tab

/-! # The procedures of the proof of Lemma D.1 run in time polynomial in `work` of the shapes

The counts that the proof prints are `card_index_le`, `card_segment_le`; powers of `work` bound the same numbers. -/

public section

namespace QL

open Matrix Shape Square Maps Poly

variable {Γ : Ctx} {δ g m : Γ.ι → ℕ} {ν ν' lam : ∀ i, Shape (δ i)}
  {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, Enc (K i)] [PField K]

/-! ## Step 1 -/

/-- The solution of homogeneous linear equations and one further equation, if it is unique. -/
private theorem poly_solution {J : Γ.ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Enumeration (J i)]
    [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] {L : ∀ i, Submodule ℚ (J i → ℚ)} {φ x : ∀ i, J i → ℚ} {c : Γ.ι → ℚ}
    (hL : PolySub Γ L) (hφ : Poly (Γ.all J) fun p => φ p.1 p.2.1) (hc : Poly Γ c)
    (h : ∀ i y, y = x i ↔ y ∈ L i ∧ φ i ⬝ᵥ y = c i) : PolyMat Γ fun i => Matrix.replicateCol Unit (x i) := by
  have column : PolyMat Γ fun i => Matrix.replicateCol Unit (φ i) :=
    .ext (const 1) hL.rows .unit (hφ.atExt (f := φ) var₁ fun _ => trivial)
  have scaled {Δ : Ctx} {π} (o : Δ.Le Γ π) (column : PolyMat Δ fun p => Matrix.replicateCol Unit (φ (π p)))
      (proj : PolyMat Δ fun p => projOf (L (π p)) * Matrix.replicateCol Unit (φ (π p))) :
      PolyMat Δ fun p => Matrix.replicateCol Unit (x (π p)) :=
    have value := (column.transpose.mul proj).poly.mapp (const ()) (const ())
    (proj.smul ((hc.le o).rat_div value)).congr fun p => Matrix.ext fun j _ => congrFun (onLine_eq (h _)) j
  refine { scaled .refl column (PolyMat.mul hL column) with poly := column.poly.share fun kept => ?_ }
  have column := { column.weaken with poly := kept }
  have proj := PolyMat.mul (hL.le Ctx.Le.refl.ext) column
  exact proj.poly.share fun kept => (scaled Ctx.Le.refl.ext.ext column.weaken { proj.weaken with poly := kept }).poly

private theorem poly_single {J : Γ.ι → Type} [∀ i, DecidableEq (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
    {j k : ∀ i, J i} (hj : Poly Γ j) (hk : Poly Γ k) : Poly Γ fun i => (Pi.single (k i) 1 : J i → ℚ) (j i) :=
  (ite' (hj.eq hk) (const 1) (const 0)).congr fun _ => (Pi.single_apply ..).symm

private theorem enc_paths {δ : ℕ} {ν ν' : Shape δ} :
    enc (Enumeration.list : List {P : Tab ν' // Word.Dominant ν P}) = enc (Enumeration.list : List (Path ν ν')) := by
  rw [enc_enum_subtype]
  change _ = enc (List.filterMap _ (List.filterMap _ _))
  induction (Enumeration.list : List (Tab ν')) with
  | nil => rfl
  | cons a l ih =>
    by_cases h : Word.Dominant ν a
    · simp [h, h.1, ih]
      rfl
    · by_cases h' : Word.Semistandard a <;> simp [h, h', ih]

private theorem ht_transvection {δ : ℕ} (a b : Fin δ) : Ht 1 (transvection a b (1 : ℚ)) :=
  Ht.one.add (m' := 0) (HtOn.one.or_one_or_zero.ht fun j k => ⟨1, rfl, .inr (by rw [single_apply]; split <;> simp)⟩)

/-- The equations `A γ = γ A` for all matrices `γ = 1 + ε_ab`, `a ≠ b`. -/
private noncomputable def homRows {δ : ℕ} (ν ν' lam : Shape δ) :=
  of fun p : {p : Fin δ × Fin δ // p.1 ≠ p.2} × SST lam × SST ν × SST ν' =>
    homEq ν ν' lam (transvection p.1.1.1 p.1.1.2 1) p.2

private theorem ker_homRows {δ : ℕ} (ν ν' lam : Shape δ) :
    LinearMap.ker (homRows ν ν' lam).mulVecLin = ssHom ν ν' lam := by
  ext
  simp only [ssHom, Submodule.mem_iInf, LinearMap.mem_ker, funext_iff]
  exact ⟨fun e p q => e (p, q), fun e p => e p.1 p.2⟩

open Classical in
/-- The conditions `τ_A(y_Q) = 0` for the `Q` of the weight of `α` in a set. -/
private noncomputable def tauRows {δ : ℕ} {ν ν' : Shape δ} (α : Path ν ν') (p : SST ν' → Prop) :=
  of fun (Q : SST ν') q => if Q.1.wt = α.tab.wt ∧ p Q ∧ q = (ssTop α.shape, ssTop ν, Q) then (1 : ℚ) else 0

private theorem ker_tauRows {δ : ℕ} {ν ν' : Shape δ} (α : Path ν ν') (p : SST ν' → Prop) :
    LinearMap.ker (tauRows α p).mulVecLin = α.tauZero p :=
  congrArg (LinearMap.ker <| mulVecLin ·) (Matrix.ext fun _ _ => congrArg (@ite _ _ · 1 0) (Subsingleton.elim ..))

namespace Flags

private theorem dominant_top (i) : Word.Dominant (ν i) (QL.top (ν i)) :=
  dominant_extend (Nat.zero_le _) (A := fun j => j.elim0) ⟨fun j => j.elim0, fun n hn => by
    obtain rfl := Nat.le_zero.1 hn
    simpa using (ν i).antitone⟩

private theorem card_dominant (i) : Nat.card {P : Tab (ν i) // Word.Dominant (ν i) P} ≤ dimV (ν i) :=
  Nat.card_eq_fintype_card.trans_le (card_segment_le le_rfl)

variable (h : Flags Γ ν)
include h

/-- Proof of D.1, Step 1, first paragraph: the initial segments of dominant tableaux. -/
theorem pathSegments : Poly Γ fun i => Weyl.segments (ν i) (Word.Dominant (ν i)) :=
  h.segments dominant_top card_dominant (word_dominant h.shape.weaken (h.weaken.tab var))

/-- The list of the dominant tableaux, from the lists of segments. -/
theorem pathList (kept : Poly Γ fun i => Weyl.segments (ν i) (Word.Dominant (ν i))) :
    Poly Γ fun i => (Weyl.segments (ν i) (Word.Dominant (ν i))).getLastD [] :=
  h.finished dominant_top card_dominant (fun _ _ hP _ => dominant_extend _ (dominant_segment _ hP)) kept

/-- `𝒜(ν,ν)` as an index set, from the list of the dominant tableaux. -/
theorem paths_of (list : Poly Γ fun i => (Weyl.segments (ν i) (Word.Dominant (ν i))).getLastD []) :
    Idx Γ fun i => Path (ν i) (ν i) := by
  have dominant : Idx Γ fun i => {P : Tab (ν i) // Word.Dominant (ν i) P} :=
    h.tableaux dominant_top card_dominant (fun _ _ hP _ => dominant_extend _ (dominant_segment _ hP)) list
  have card i : Enumeration.card (Path (ν i) (ν i)) = Enumeration.card {P : Tab (ν i) // Word.Dominant (ν i) P} := by
    rw [Enumeration.card_eq, Enumeration.card_eq, Fintype.card_congr (Path.equivSubtype _ _)]
  exact ⟨dominant.enum.of_enc fun _ => enc_paths, by poly,
    dominant.sq.of_le fun i => by rw [card], dominant.label.of_leafCount_le fun _ α _ =>
      ⟨⟨α.tab, α.dominant⟩, trivial, le_rfl⟩⟩

/-- Proof of D.1, Step 1, first paragraph: the elements of `𝒜(ν,ν)` are enumerated column by column. -/
theorem paths : Idx Γ fun i => Path (ν i) (ν i) := h.paths_of (h.pathList h.pathSegments)

theorem path : PolyEnum Γ fun i => Path (ν i) (ν i) := h.paths.enum

/-- The pairs `a ≠ b`. -/
theorem off : Idx Γ fun i => Weyl.Off (δ i) := (h.fin.prod h.fin).subtype (var₁.ne var₂)

/-- The matrices `1 + ε_ab`. -/
theorem transvection : PolyMat (Γ.all fun i => Weyl.Off (δ i)) fun p => transvection p.2.1.1.1 p.2.1.1.2 (1 : ℚ) :=
  have entry := var (Γ := Γ) (α := fun i => Weyl.Off (δ i)) (P := fun _ _ => True)
  .of (const 1) h.fin.weaken h.fin.weaken ⟨_, .const 1, fun _ => ht_transvection ..⟩
    ((PolyMat.one (const (1 : ℚ)) h.fin).poly.weaken.matrix_add
      (matrix_single h.fin.enum.weaken h.fin.enum.weaken entry.val.fst entry.val.snd (const 1) (const 0)))

variable (h' : Flags Γ ν')
include h'

section

variable (hl : Flags Γ lam)
include hl

private theorem triple : Idx Γ fun i => SST (lam i) × SST (ν i) × SST (ν' i) := hl.sst.prod (h.sst.prod h'.sst)

/-- Proof of D.1, Step 1: the space `𝓜_λ`, from the matrices of the `1 + ε_ab` on `V_ν ⊗ V_ν'` and on `V_λ`. -/
theorem ssHom_of
    (a : PolyMat (Γ.all fun i => Weyl.Off (δ i)) fun p =>
      kroneckerMap (· * ·) (QL.ssMat (ν p.1) (Matrix.transvection p.2.1.1.1 p.2.1.1.2 (1 : ℚ)))
        (QL.ssMat (ν' p.1) (Matrix.transvection p.2.1.1.1 p.2.1.1.2 (1 : ℚ))))
    (b : PolyMat (Γ.all fun i => Weyl.Off (δ i)) fun p =>
      QL.ssMat (lam p.1) (Matrix.transvection p.2.1.1.1 p.2.1.1.2 (1 : ℚ))) :
    PolySub Γ fun i => ssHom (ν i) (ν' i) (lam i) := by
  classical
  have rows : PolyMat Γ fun i => homRows (ν i) (ν' i) (lam i) := PolyMat.stack
    (A := fun i (p : Weyl.Off (δ i)) => Maps.homEq (ν i) (ν' i) (lam i) (Matrix.transvection p.1.1 p.1.2 1))
    (const 1) h.off (h.triple h' hl) (h.triple h' hl) (((PolyMat.one (const 1) hl.sst.weaken).kron
      a.transpose).sub (b.kron (.one (const 1) (h.sst.prod h'.sst).weaken)))
  exact rows.ker.congr fun _ => congrArg QL.projOf (ker_homRows ..)

theorem ssHom : PolySub Γ fun i => ssHom (ν i) (ν' i) (lam i) :=
  h.ssHom_of h' hl ((h.weaken.ssMat h.transvection).kron (h'.weaken.ssMat h.transvection))
    (hl.weaken.ssMat h.transvection)

private theorem of_ssVec {A : ∀ i, Matrix (Tab (lam i)) (Tab (ν i) × Tab (ν' i)) ℚ}
    (hA : PolyMat Γ fun i => Matrix.replicateCol Unit (ssVec (A i))) : PolyMat Γ fun i => ssMap (A i) :=
  have ⟨_, hm, ht⟩ := hA.height
  have pairs := h.sst.prod h'.sst
  .of (const 1) hl.sst pairs ⟨_, hm, fun i => (ht i).sub fun j k => ⟨(j, k), (), rfl⟩⟩
    (hA.poly.share fun kept => matrix_ext hl.enum.weaken pairs.enum.weaken (kept.weaken.mapp var (const ())))

end

variable {α : ∀ i, Path (ν i) (ν' i)} (hl : Flags Γ fun i => (α i).shape) (hα : Poly Γ α)
include hl hα

private theorem tauRows {P : ∀ i, SST (ν' i) → Prop} (hP : Poly (Γ.all fun i => SST (ν' i)) fun p => P p.1 p.2.1) :
    PolyMat Γ fun i => tauRows (α i) (P i) := by
  classical
  have hJ := h.triple h' hl
  refine .of (const 1) h'.sst hJ ⟨_, .const 0, fun _ => HtOn.one.or_one_or_zero.ht fun _ _ => ⟨1, rfl, ?_⟩⟩ ?_
  · dsimp only [QL.tauRows, of_apply]
    split <;> simp
  have indicator {Δ : Ctx} {π} (o : Δ.Le Γ π)
      (fixed : Poly Δ fun p => ((α (π p)).tab.wt, ssTop (α (π p)).shape, ssTop (ν (π p)))) :
      Poly Δ fun p => QL.tauRows (α (π p)) (P (π p)) := by
    let Δ' := Δ.all fun p => SST (ν' (π p)) × SST (α (π p)).shape × SST (ν (π p)) × SST (ν' (π p))
    have weight : Poly Δ' fun p => p.2.1.1.1.wt = (α (π p.1)).tab.wt :=
      (word_wt (h.le o).rank.weaken var₁.val).eq fixed.fst.weaken
    have chosen : Poly Δ' fun p => P (π p.1) p.2.1.1 := hP.feed (f := P) o.ext var₁ fun _ => trivial
    have entry : Poly Δ' fun p => p.2.1.2 = (ssTop _, ssTop _, p.2.1.1) :=
      var₂.eq (fixed.snd.fst.weaken.mk (fixed.snd.snd.weaken.mk var₁))
    exact matrix_ext (h'.le o).enum (hJ.le o).enum
      ((ite' (weight.and' (chosen.and' entry)) (const (1 : ℚ)) (const 0)).congr fun _ =>
        congrArg (@ite _ _ · 1 0) (Subsingleton.elim ..))
  exact ((word_wt h.rank (Path.poly_tab hα)).mk (hl.top.mk h.top)).share (indicator Ctx.Le.refl.ext)

variable (hom : PolySub Γ fun i => Maps.ssHom (ν i) (ν' i) (α i).shape)

include hom in
/-- Proof of D.1, Step 1: the space `𝓜_(⊏ α)`. -/
theorem below : PolySub Γ fun i => (α i).ssBelow := by
  classical
  have before := h.tauRows (P := fun i Q => (α i).tab.key ≤ Q.1.key) h' hl hα (by poly [Shaped.rank])
  exact ((((PolyMat.one (const 1) hom.rows).sub hom).fromRows before).ker).congr
    fun _ => by simp only [Matrix.ker_fromRows, ker_one_sub_projOf, ker_tauRows, Path.ssBelow]

include hom in
/-- Proof of D.1, Step 1: the solutions of the homogeneous equations for `R_α`; `Tr(A A'*)` is determined by the Gram
matrices (`homInner_eq`). -/
theorem line (below : PolySub Γ fun i => (α i).ssBelow) (inv : PolyMat Γ fun i =>
      kroneckerMap (· * ·) (QL.ssForm (ν i) (1 : Matrix _ _ ℚ))⁻¹ (QL.ssForm (ν' i) (1 : Matrix _ _ ℚ))⁻¹)
    (T'' : PolyMat Γ fun i => QL.ssForm (α i).shape (1 : Matrix _ _ ℚ)) : PolySub Γ fun i => (α i).ssLine := by
  classical
  have gram : PolyMat Γ fun i => homGram (ν i) (ν' i) (α i).shape := T''.kron inv
  have upTo := h.tauRows (P := fun i Q => (α i).tab.key < Q.1.key) h' hl hα (by poly [Shaped.rank])
  exact ((((PolyMat.one (const 1) hom.rows).sub hom).fromRows (PolyMat.mul below gram)).fromRows upTo).ker.congr
    fun _ => by simp only [Matrix.ker_fromRows, ker_one_sub_projOf, ker_tauRows, Path.ssBelow, Path.ssLine]

/-- Proof of D.1, Step 1: `R_α` is the solution of a system of linear equations. -/
theorem pathR_of (line : PolySub Γ fun i => (α i).ssLine) : PolyMat Γ fun i => ssMap (α i).R := by
  classical
  have place := hl.top.mk (h.top.mk (show Poly Γ fun i => (α i).sst from hα))
  have solved {Δ : Ctx} {π} (o : Δ.Le Γ π)
      (place : Poly Δ fun p => (ssTop (α (π p)).shape, ssTop (ν (π p)), (α (π p)).sst)) :
      PolyMat Δ fun p => ssMap (α (π p)).R :=
    (h.le o).of_ssVec (h'.le o) (hl.le o) (poly_solution (φ := fun p => Pi.single (ssTop _, ssTop _, (α (π p)).sst) 1)
      (line.le o) (poly_single var place.weaken) (const 1) fun p y => by
        rw [single_one_dotProduct, Path.eq_ssVec_R_iff])
  exact { solved .refl place with poly := place.share fun kept => (solved Ctx.Le.refl.ext kept).poly }

theorem pathR : PolyMat Γ fun i => ssMap (α i).R :=
  have hom := h.ssHom h' hl
  h.pathR_of h' hl hα (h.line h' hl hα hom (h.below h' hl hα hom) (h.ssForm_one.inv.kron h'.ssForm_one.inv)
    hl.ssForm_one)

end Flags

section Family

variable {𝒜 : Γ.ι → Type} [∀ i, LinearOrder (𝒜 i)] [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)]
  {μ : ∀ i, 𝒜 i → Shape (δ i)} {R : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℚ}

/-- The maps `R_α : V_ν ⊗ V_ν → V_μ(α)` are computed, with their ordered index set. -/
structure Maps.Family (Γ : Ctx) {δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)} {𝒜 : Γ.ι → Type} [∀ i, LE (𝒜 i)]
    [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)] {μ : ∀ i, 𝒜 i → Shape (δ i)}
    (R : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℚ) : Prop where
  /-- the shape `ν` -/
  base : Flags Γ ν
  /-- the set of the `α` -/
  idx : Idx Γ 𝒜
  /-- the test `α ≤ β` -/
  order : Poly (Γ.all fun i => 𝒜 i × 𝒜 i) fun p => p.2.1.1 ≤ p.2.1.2
  /-- the shapes `μ(α)` -/
  shape : Flags (Γ.all 𝒜) fun p => μ p.1 p.2.1
  /-- the matrices of the `R_α` in the coordinates `x_Q` -/
  map : PolyMat (Γ.all 𝒜) fun p => ssMap (R p.1 p.2.1)

local_rules [le] Maps.Family

theorem Maps.Family.index (h : Family Γ R) : PolyEnum Γ 𝒜 := h.idx.enum

theorem Maps.Family.maps (h : Family Γ R) : Poly Γ fun i α => ssMap (R i α) := h.idx.lam h.map.poly

private theorem Maps.Family.rows (h : Family Γ R) : PolyEnum Γ fun i => Σ α, SST (μ i α) := h.index.sigma h.shape.enum

section All
variable [∀ i, Fintype (𝒜 i)] (h : Family Γ R)
include h

private theorem Maps.Family.ht_all : ∃ m, PBd Γ m ∧ ∀ i, Ht (m i) (allR (R i)) :=
  have ⟨m, hm, ht⟩ := PolyMat.lowOn (L := fun i α => SST (μ i α)) (A := fun i α => ssMap (R i α)) h.idx h.map
  ⟨m, hm, fun i => (ht i).ht fun q p => ⟨q.1, q.2, p, of_apply ..⟩⟩

private theorem Maps.Family.low_all : Low Γ fun i => allR (R i) :=
  have ⟨_, hm, ht⟩ := h.ht_all
  ⟨_, hm, ht⟩

variable [∀ i, Enc.Injective (𝒜 i)]

/-- The matrix of all `R_α` consists of their rows. -/
private theorem Maps.Family.all : Poly Γ fun i => allR (R i) := by
  have maps := h.maps
  have fst : Poly (Γ.all fun i => Σ α, SST (μ i α)) fun p => p.2.1.1 := PolyT.hd var
  have snd : Poly (Γ.all fun i => Σ α, SST (μ i α)) fun p => p.2.1.2 := PolyT.tl var
  refine (matrix_of (Poly.lam h.rows ((maps.weaken.app fst).matrix_app snd))).resize
    ((h.rows.leafCount.add maps.leafCount).of_le fun i => (leafCount_fun _).trans_le (Nat.add_le_add_left ?_ _))
  rw [leafCount_fun, Enumeration.sum_map_list, Enumeration.sum_map_list, Fintype.sum_sigma]
  refine le_add_left (Finset.sum_le_sum fun α _ => ?_)
  rw [← Enumeration.sum_map_list]
  exact sum_leafCount_le (ssMap (R i α)).row

variable {π : ∀ i α, Matrix (Tab (μ i α)) (Tab (ν i) × Tab (ν i)) ℤ}
  (dec : ∀ i, DecompHyp (ν i) (ν i) (μ i) (R i) (π i))
include dec

/-- The inverse of `x ↦ (R_α x)_α`. -/
theorem Maps.Family.inverse : Poly Γ fun i => allComp (R i) :=
  (Poly.pinv (const 1) (h.base.sst.prod h.base.sst).enum h.all h.rows h.low_all).congr fun i => pinv_allR (dec i)

private theorem Maps.Family.low_inverse : Low Γ fun i => allComp (R i) := by
  have low := h.low_all
  have hJ := (h.base.sst.prod h.base.sst).card_bd
  have kernel i : LinearMap.ker (allR (R i)).mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 (injective_allR (dec i))
  simpa only [← fun i => pinv_allR (dec i), QL.pinv, kernel, projOf_bot, add_zero] using
    ((low.transpose.mul low h.rows.card_bd).inv hJ).mul low.transpose hJ

/-- Lemma D.1 (a) (ii), (b) (i), by the last sentence of Step 1: the map `F ↦ [F]_α`, with its height. -/
theorem Maps.Family.compAt_of (inverse : Poly Γ fun i => allComp (R i)) :
    PolyMat (Γ.all 𝒜) fun p => compMat (R p.1 p.2.1) := by
  have hJ := h.base.sst.prod h.base.sst
  have pair : Poly ((Γ.all 𝒜).all fun p => SST (μ p.1 p.2.1)) fun p =>
      (⟨p.1.2.1, p.2.1⟩ : Σ α, SST (μ p.1.1 α)) := by poly
  have block : Poly (Γ.all 𝒜) fun p => (allComp (R p.1)).submatrix id (Sigma.mk p.2.1) :=
    Poly.submatrix hJ.enum.weaken h.shape.enum inverse.weaken var pair
  have low : Low (Γ.all 𝒜) fun p => (allComp (R p.1)).submatrix id (Sigma.mk p.2.1) :=
    ((h.low_inverse dec).le Ctx.Le.refl.ext).submatrix
  exact .of (const 1) hJ.weaken h.shape.sst low block

theorem Maps.Family.compAt : PolyMat (Γ.all 𝒜) fun p => compMat (R p.1 p.2.1) := h.compAt_of dec (h.inverse dec)

end All

/-! ## Step 2 -/

section Heights

open Submodule Module

variable {J : Type} [Enumeration J] {a m : ℕ} {Λ : Submodule ℤ (J → ℚ)} {Y Y' : Submodule ℚ (J → ℚ)}

/-- The bits of `∑ z_j c_j`, for a solution `z` of a system of height `m` and vectors `c_j` of height `a`. -/
private def combBits (d m a : ℕ) : ℕ := d + (d + 1 + 2 * relBits (d + 1) d m + a)

/-- The bits of the basis of `Λ ∩ Y'`, for a span `Λ` of vectors of height 0 and a projector of height `m`. -/
private def cutBits (d m : ℕ) : ℕ := basisBits d (relBits d d (m + 1 + basisBits d 0 + d) + basisBits d 0 + d)

/-- The bits of the systems that are solved for the vectors of a piece. -/
private def systemBits (d m : ℕ) : ℕ := basisBits d (m + 1 + cutBits d m + d) + (m + 1 + cutBits d m + d)

/-- The bits of the vectors of a piece. -/
private def pieceBits (d m : ℕ) : ℕ := combBits d (systemBits d m) (cutBits d m)

private theorem relBits_le {n d : ℕ} (h : n ≤ d) (e : ℕ) : relBits n e m ≤ relBits d e m := by
  unfold relBits
  gcongr

private theorem abs_comb_le {n : ℕ} (hn : n ≤ QCoord.dim (J → ℚ)) {c g : Fin n → J → ℚ} {b : J → ℚ}
    {z : Fin n → ℤ} (hc : CoordHt a (Set.range c)) (hg : CoordHt m (Set.range (Fin.cons (-b) g : Fin (n + 1) → _)))
    (hz : ∀ j, |z j| ≤ |intSolve g b j|) (p) : |qcoord (latticePoint c z) p| ≤ 2 ^ combBits (QCoord.dim (J → ℚ)) m a :=
    by
  refine (hc.combinations.abs_le _ ⟨z, fun j => (hz j).trans (hg.abs_intSolve_le j), rfl⟩ p).trans
    (pow_le_pow_right₀ one_le_two ?_)
  have := relBits_le (m := m) (Nat.add_le_add_right hn 1) (QCoord.dim (J → ℚ))
  unfold combBits
  omega

private theorem card_le_dim [Fintype J] : Fintype.card J ≤ 2 ^ QCoord.dim (J → ℚ) :=
  ((Enumeration.card_eq J).symm.trans (mul_one _).symm).trans_le Nat.lt_two_pow_self.le

private theorem coordHt_units [DecidableEq J] {P : J → Prop} :
    CoordHt 0 (Set.range fun k : {k // P k} => (Pi.single k.1 1 : J → ℚ)) := by
  refine coordHt_vec.2 (HtOn.one.or_one_or_zero.mono ?_)
  rintro _ ⟨_, ⟨k, rfl⟩, l, rfl⟩
  exact ⟨1, rfl, .inr (by simp only [Pi.single_apply]; split <;> simp)⟩

variable (fg : Λ.FG) {s : Set (J → ℚ)} (gen : span ℤ s = Λ) (unit : CoordHt 0 s)
include fg gen unit

private theorem zDen_le_one : zDen Λ ≤ 2 ^ 0 := gen ▸ unit.zDen_le (gen ▸ fg)

/-- The vectors of `Λ` are integral. -/
private theorem coordHt_short : CoordHt m {x | x ∈ Λ ∧ ∀ p, |qcoord x p| ≤ 2 ^ m} :=
  ⟨_, zDen_pos fg, (zDen_le_one fg gen unit).trans Nat.one_le_two_pow,
    fun _ ⟨_, hx, p, e⟩ => e ▸ tame_rat.2 ⟨(zDen_spec fg).2 _ hx.1 p, mod_cast hx.2 p⟩⟩

variable [Fintype J] [DecidableEq J]

omit fg gen unit in
private theorem coordHt_compl {n : ℕ} {c : Fin n → J → ℚ} (hY : Ht m (projOf Y)) (h : CoordHt a (Set.range c)) :
    CoordHt (m + 1 + a + QCoord.dim (J → ℚ)) (Set.range fun j => (1 - projOf Y) *ᵥ c j) := by
  refine coordHt_vec.2 ((HtOn.dot hY.one_sub (coordHt_vec.1 h) card_le_dim).mono ?_)
  rintro _ ⟨_, ⟨l, rfl⟩, j, rfl⟩
  exact ⟨_, c l, fun k => ⟨j, k, rfl⟩, fun k => ⟨_, ⟨l, rfl⟩, k, rfl⟩, rfl⟩

private theorem coordHt_cut (hY' : Ht m (projOf Y')) :
    CoordHt (cutBits (QCoord.dim (J → ℚ)) m) (Set.range (zBasis (Λ ⊓ Y'.restrictScalars ℤ))) := by
  have basis := unit.basis fg gen
  have rank := finrank_le_qdim Λ
  refine HtOn.of_le (ker_compl (Y := Y') ▸ basis.inf_ker (coordHt_compl hY' basis) fg) ?_
  unfold cutBits basisBits
  gcongr <;> exact relBits_le rank _

/-- The system whose solution gives the `l`-th vector of a piece. -/
private theorem coordHt_system (hY : Ht m (projOf Y)) (hY' : Ht m (projOf Y')) (l) :
    CoordHt (systemBits (QCoord.dim (J → ℚ)) m) (Set.range (Fin.cons
      (-zBasis ((Λ ⊓ Y'.restrictScalars ℤ).map ((1 - projOf Y).mulVecLin.restrictScalars ℤ)) l)
      (fun j => (1 - projOf Y) *ᵥ zBasis (Λ ⊓ Y'.restrictScalars ℤ) j) : Fin (_ + 1) → _)) := by
  have values := coordHt_compl hY (coordHt_cut fg gen unit hY')
  have image := values.basis ((fg.of_le inf_le_left).map _) (map_eq_span_zgen (X := Λ ⊓ Y'.restrictScalars ℤ)
    (fg.of_le inf_le_left) ((1 - projOf Y).mulVecLin.restrictScalars ℤ)).symm
  obtain ⟨d, pos, le, tame⟩ := HtOn.union image values
  refine ⟨d, pos, le, ?_⟩
  rw [Fin.range_cons]
  rintro _ ⟨x, rfl | hx, p, rfl⟩
  · rw [map_neg]
    exact (tame _ (.inl ⟨_, ⟨l, rfl⟩, p, rfl⟩)).neg
  · exact tame _ (.inr ⟨x, hx, p, rfl⟩)

private theorem abs_piece_le (hY : Ht m (projOf Y)) (hY' : Ht m (projOf Y')) :
    ∀ x ∈ Maps.piece Λ Y Y', x ∈ Λ ∧ ∀ p, |qcoord x p| ≤ 2 ^ pieceBits (QCoord.dim (J → ℚ)) m :=
  List.forall_mem_ofFn_iff.2 fun l => ⟨(zLift_mem (fg.of_le inf_le_left) _ l).1, abs_comb_le (finrank_le_qdim _)
    (coordHt_cut fg gen unit hY') (coordHt_system fg gen unit hY hY' l) fun _ => le_rfl⟩

variable {𝒜 : Type} [LinearOrder 𝒜] [Enumeration 𝒜] {X : 𝒜 → Submodule ℚ (J → ℚ)}

omit fg gen unit [Enumeration J] in
private theorem ht_chain (hX : ∀ α, Ht m (projOf (X α))) :
    ∀ Y ∈ ⊥ :: (((Enumeration.list : List 𝒜).insertionSort (· ≤ ·)).map X ++ [⊤]), Ht m (projOf Y) := by
  have zero : Ht m (0 : Matrix J J ℚ) := ht_iff.2 ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => .zero⟩
  simp [projOf_bot, projOf_top, zero, Ht.one.mono m.zero_le, or_imp, forall_and, hX]

private theorem abs_flagList_le (hX : ∀ α, Ht m (projOf (X α))) :
    ∀ x ∈ Maps.flagList Λ X, x ∈ Λ ∧ ∀ p, |qcoord x p| ≤ 2 ^ pieceBits (QCoord.dim (J → ℚ)) m := by
  have chain := ht_chain hX
  intro x hx
  obtain ⟨l, hl, hx⟩ := List.mem_flatten.1 hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  rw [List.getElem_zipWith] at hx
  exact abs_piece_le fg gen unit (chain _ (List.getElem_mem _))
    (chain _ (List.mem_cons_of_mem _ (List.getElem_mem _))) x hx

omit fg gen unit

/-- The bits of the entries of `ϖ_α`, in dimension `d` and for projectors of height `m`. -/
private def projBits (d m : ℕ) : ℕ := combBits d (pieceBits d m) (pieceBits d m)

variable {σ : Type} (wt : J → σ) (hX : ∀ α, Ht m (projOf (X α)))
include hX

/-- The system whose solution gives the coordinates of a unit vector in the basis of its weight space. -/
private theorem coordHt_target (j) : CoordHt (pieceBits (QCoord.dim (J → ℚ)) m) (Set.range
    (Fin.cons (-Pi.single j 1) (flagList (wtLat wt (wt j)) X).get : Fin (_ + 1) → _)) := by
  have unit := coordHt_units (P := fun k => wt k = wt j)
  refine (coordHt_short (fg_wtLat _) basis_wtLat.2 unit).mono ?_
  rw [Fin.range_cons]
  rintro _ (rfl | ⟨l, rfl⟩)
  · refine ⟨neg_mem (single_mem_wtLat j), fun p => ?_⟩
    rw [map_neg, Pi.neg_apply, abs_neg]
    exact (unit.abs_le _ ⟨⟨j, rfl⟩, rfl⟩ p).trans (pow_le_pow_right₀ one_le_two (Nat.zero_le _))
  · exact abs_flagList_le (fg_wtLat _) basis_wtLat.2 unit hX _ (List.get_mem ..)

private theorem abs_projZ_le (mono : Monotone X) (α i j) :
    |projZ wt X α i j| ≤ 2 ^ projBits (QCoord.dim (J → ℚ)) m := by
  have basis := (flagList_spec mono (fg_wtLat (wt := wt) (wt j))).1
  have target := coordHt_target wt hX j
  let x := cutAfter (flagList (wtLat wt (wt j)) X) (finrank ℤ ↥(wtLat wt (wt j) ⊓ (X α).restrictScalars ℤ))
    (Pi.single j 1)
  have mem : x ∈ wtLat wt (wt j) := basis.mem_iff.2 ⟨_, rfl⟩
  have le p : |qcoord x p| ≤ 2 ^ projBits (QCoord.dim (J → ℚ)) m :=
    abs_comb_le (basis.latticeRank_eq.symm.trans_le (finrank_le_qdim _))
      (target.mono fun _ ⟨l, hy⟩ => ⟨l.succ, hy⟩) target (fun l => by split <;> simp) p
  obtain ⟨z, hz⟩ := mem.1 i
  obtain ⟨d, -, -, tame⟩ := coordHt_vec.1 (coordHt_short (fg_wtLat (wt := wt) (wt j)) basis_wtLat.2 coordHt_units)
  have entry := (tame_rat.1 (tame _ ⟨x, ⟨mem, le⟩, i, rfl⟩)).2
  rw [projZ, of_apply, show cutAfter _ _ _ i = z from hz, Rat.num_intCast]
  exact_mod_cast hz ▸ entry

end Heights

section Proj

open Submodule Module

variable {J σ : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] {wt : ∀ i, J i → σ i}
  {X : ∀ i, 𝒜 i → Submodule ℚ (J i → ℚ)} {α : ∀ i, 𝒜 i} {Λ : ∀ i, Submodule ℤ (J i → ℚ)}

@[poly]
private theorem pbd_cutBits {d : Γ.ι → ℕ} (hd : PBd Γ d) (hm : PBd Γ m) : PBd Γ fun i => cutBits (d i) (m i) := by
  poly [cutBits]

@[poly]
private theorem pbd_systemBits {d : Γ.ι → ℕ} (hd : PBd Γ d) (hm : PBd Γ m) : PBd Γ fun i => systemBits (d i) (m i) := by
  poly [systemBits]

private derive_poly bd combBits

private theorem pbd_pieceBits {d : Γ.ι → ℕ} (hd : PBd Γ d) (hm : PBd Γ m) : PBd Γ fun i => pieceBits (d i) (m i) := by
  poly [pieceBits]

variable [∀ i, Enc (σ i)] [∀ i, Enc.Injective (σ i)] (hJ : Idx Γ J)
include hJ

private theorem poly_zero : Poly Γ fun i => (0 : J i → ℚ) := by poly

private theorem pbd_dim : PBd Γ fun i => QCoord.dim (J i → ℚ) := hJ.card.of_le fun _ => (mul_one _).le

variable [∀ i, Enc.Injective (J i)]

private theorem enum_dim : PolyEnum Γ fun i => Fin (QCoord.dim (J i → ℚ)) :=
  .fin ((poly_zero hJ).enum_dim.un.resize (pbd_dim hJ).leafCount_un)

private theorem poly_cutAfter {b : ∀ i, List (J i → ℚ)} {k : Γ.ι → ℕ} {x : ∀ i, J i → ℚ} (hb : Poly Γ b)
    (count : PBd Γ fun i => (b i).length) (hk : Poly Γ k) (hx : Poly Γ x) (hm : PBd Γ m)
    (ht : ∀ i, CoordHt (m i) (Set.range (Fin.cons (-x i) (b i).get : Fin (_ + 1) → _))) :
    Poly Γ fun i => cutAfter (b i) (k i) (x i) := by
  have h0 := poly_zero hJ
  have hn := PolyEnum.fin (hb.un_length.resize count.leafCount_un)
  have basis : Poly Γ fun i => (b i).get := Poly.lam hn (hb.weaken.list_get_apply var)
  exact latPoint_fin h0 basis ((intSolve_of_ht h0 (pbd_dim hJ) (hn.un.resize count.leafCount_un) basis (hx.z_neg h0)
    hm ht (enum_dim hJ)).share fun solution =>
      Poly.lam hn.weaken (ite' (var.fin_val.nat_lt hk.weaken⁺) (solution.weaken.app var) (const 0)))

variable [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

/-- The components orthogonal to `Y`. -/
private theorem poly_compl {Δ : Ctx} {φ : Δ.ι → Γ.ι} {Y : ∀ i, Submodule ℚ (J i → ℚ)} {x : ∀ j, J (φ j) → ℚ}
    (hY : Poly Γ Y) (hφ : Δ.Le Γ φ) (hx : Poly Δ x) : Poly Δ fun j => (1 - QL.projOf (Y (φ j))) *ᵥ x j :=
  mulVec (const 1) (((PolyMat.one (const 1) hJ).poly.matrix_sub hY.projOf).le hφ) hx (hJ.enum.le hφ)

section
variable (hΛ : Poly Γ Λ) (fg : ∀ i, (Λ i).FG) {s : ∀ i, Set (J i → ℚ)} (gen : ∀ i, span ℤ (s i) = Λ i)
  (unit : ∀ i, CoordHt 0 (s i)) (hm : PBd Γ m)
include hΛ fg gen unit hm

private theorem poly_cut {Y : ∀ i, Submodule ℚ (J i → ℚ)} (hY : Poly Γ Y) (ht : ∀ i, Ht (m i) (QL.projOf (Y i))) :
    Poly Γ fun i => Λ i ⊓ (Y i).restrictScalars ℤ :=
  have h0 := poly_zero hJ
  have hd := pbd_dim hJ
  have bits := hd.basisBits (.const 0)
  have basis i := (unit i).basis (fg i) (gen i)
  have cut := zinf_ker_of_ht (f := fun i => (1 - QL.projOf (Y i)).mulVecLin.restrictScalars ℤ) h0 hd h0 hd hΛ fg
    (.lam (hΛ.enum_zrank h0) (poly_compl hJ hY Ctx.Le.refl.ext (hΛ.zBasis.weaken.app var))) bits
    (((hm.add (.const 1)).add bits).add hd) basis (fun i => coordHt_compl (ht i) (basis i)) (enum_dim hJ)
    (enum_dim hJ)
  (cut.congr fun i => congrArg _ ker_compl).resize_small (.basis h0 hd (pbd_cutBits hd hm))
    fun i => ⟨(fg i).of_le inf_le_left, coordHt_cut (fg i) (gen i) (unit i) (ht i)⟩

private theorem poly_piece {Y Y' : ∀ i, Submodule ℚ (J i → ℚ)} (hY : Poly Γ Y) (hY' : Poly Γ Y')
    (ht : ∀ i, Ht (m i) (QL.projOf (Y i))) (ht' : ∀ i, Ht (m i) (QL.projOf (Y' i))) :
    Poly Γ fun i => Maps.piece (Λ i) (Y i) (Y' i) := by
  have h0 := poly_zero hJ
  have hd := pbd_dim hJ
  have cut := poly_cut hJ hΛ fg gen unit hm hY' ht'
  have basis := cut.zBasis
  have rank := cut.enum_zrank h0
  have values : Poly Γ fun i j => (1 - QL.projOf (Y i)) *ᵥ QL.zBasis (Λ i ⊓ (Y' i).restrictScalars ℤ) j :=
    Poly.lam rank (poly_compl hJ hY Ctx.Le.refl.ext (basis.weaken.app var))
  have image : Poly Γ fun i =>
      (Λ i ⊓ (Y' i).restrictScalars ℤ).map ((1 - QL.projOf (Y i)).mulVecLin.restrictScalars ℤ) :=
    (zspan_range_of_ht h0 hd values (hd.of_le fun _ => finrank_le_qdim _)
      (((hm.add (.const 1)).add (pbd_cutBits hd hm)).add hd)
      (fun i => coordHt_compl (ht i) (coordHt_cut (fg i) (gen i) (unit i) (ht' i))) (enum_dim hJ)).congr
      fun i => (map_eq_span_zgen ((fg i).of_le inf_le_left) ((1 - QL.projOf (Y i)).mulVecLin.restrictScalars ℤ)).symm
  have lift : Poly Γ fun i => QL.zLift (Λ i ⊓ (Y' i).restrictScalars ℤ)
      ((1 - QL.projOf (Y i)).mulVecLin.restrictScalars ℤ) :=
    Poly.lam (image.enum_zrank h0) (latPoint_fin h0.weaken basis.weaken
      (intSolve_of_ht h0.weaken hd.weaken (cut.un_zrank.resize (PBd.zrank h0).leafCount_un).weaken values.weaken
        ((image.zBasis.weaken.app var).z_neg h0.weaken) (pbd_systemBits hd hm).weaken
        (fun p => coordHt_system (fg _) (gen _) (unit _) (ht _) (ht' _) p.2.1) (enum_dim hJ).weaken))
  exact lift.ofFn_fun

omit [∀ i, Enc (𝒜 i)] in
private theorem poly_flagList (mono : ∀ i, Monotone (X i)) (ht : ∀ i α, Ht (m i) (QL.projOf (X i α)))
    (hL : Poly Γ fun i => ((Enumeration.list : List (𝒜 i)).insertionSort (· ≤ ·)).map (X i)) :
    Poly Γ fun i => flagList (Λ i) (X i) := by
  have hd := pbd_dim hJ
  have bits := pbd_pieceBits hd hm
  have chain := hL.list_append ((sub_top (const (1 : ℚ)) hJ.enum).cons nil)
  have pieces := ((sub_bot (const (1 : ℚ)) hJ.enum).cons chain).list_zipWith (f := fun i => Maps.piece (Λ i)) chain
    (poly_piece hJ.weaken hΛ.weaken (fun _ => fg _) (fun _ => gen _) (fun _ => unit _) hm.weaken var.fst var.snd
      (fun p => ht_chain (ht p.1) _ (List.of_mem_zip p.2.2).1)
      fun p => ht_chain (ht p.1) _ (List.mem_cons_of_mem _ (List.of_mem_zip p.2.2).2))
  refine pieces.list_flatten.resize_small ((Small.coords (poly_zero hJ) hd bits bits).list hd) fun i => ⟨?_, ?_⟩
  · exact (flagList_spec (mono i) (fg i)).1.latticeRank_eq.symm.trans_le (finrank_le_qdim _)
  · intro x hx p
    have short := abs_flagList_le (fg i) (gen i) (unit i) (ht i) x hx
    exact ⟨(coordHt_short (fg i) (gen i) (unit i)).den_le x short p, short.2 p⟩

end

private theorem poly_wtLat {s : ∀ i, σ i} (hwt : Poly Γ wt) (hs : Poly Γ s) : Poly Γ fun i => wtLat (wt i) (s i) := by
  have index : Idx Γ fun i => {j // wt i j = s i} := by
    classical exact hJ.subtype (by poly)
  have units : Poly Γ fun i (j : {j // wt i j = s i}) => (Pi.single j.1 1 : J i → ℚ) :=
    Poly.lam index.enum (update (poly_zero hJ).weaken var.val (const 1))
  exact ((zspan_range (poly_zero hJ) units index.enum).congr fun _ => basis_wtLat.2).resize_small
    (.basis (poly_zero hJ) (pbd_dim hJ) ((pbd_dim hJ).basisBits (.const 0)))
    fun _ => ⟨fg_wtLat _, coordHt_units.basis (fg_wtLat _) basis_wtLat.2⟩

variable [∀ i, Enc.Injective (𝒜 i)] {W : ∀ i, List (σ i)} (hwt : Poly Γ wt) (hW : Poly Γ W) (hX : Poly Γ X)

section
variable (hm : PBd Γ m) (ht : ∀ i α, Ht (m i) (QL.projOf (X i α)))
include hwt hW hX hm ht

omit [∀ i, LinearOrder (𝒜 i)] in
private theorem poly_segments (hA : Idx Γ 𝒜) :
    Poly Γ fun i α => (W i).map fun s => finrank ℤ ↥(wtLat (wt i) s ⊓ (X i α).restrictScalars ℤ) :=
  hA.lam (hW.weaken.list_map (poly_cut hJ.weaken.weaken (poly_wtLat hJ.weaken.weaken hwt.weaken.weaken var)
    (fun _ => fg_wtLat _) (fun _ => basis_wtLat.2) (fun _ => coordHt_units) hm.weaken.weaken
    (hX.weaken.app var).weaken fun _ => ht ..).un_zrank.toPoly)

private theorem poly_bases (mono : ∀ i, Monotone (X i)) (hA : PolyEnum Γ 𝒜)
    (hle : Poly (Γ.all fun i => 𝒜 i × 𝒜 i) fun p => p.2.1.1 ≤ p.2.1.2) :
    Poly Γ fun i => (W i).map fun s => flagList (wtLat (wt i) s) (X i) := by
  have chain : Poly Γ fun i => ((Enumeration.list : List (𝒜 i)).insertionSort (· ≤ ·)).map (X i) :=
    (list_insertionSort hA (hle.extMono₂ (f := fun _ => (· ≤ ·)) fun _ _ _ => trivial)).list_map (hX.weaken.app var)
  exact hW.list_map (poly_flagList hJ.weaken (poly_wtLat hJ.weaken hwt.weaken var) (fun _ => fg_wtLat _)
    (fun _ => basis_wtLat.2) (fun _ => coordHt_units) hm.weaken (fun _ => mono _) (fun _ => ht _) chain.weaken)

end

omit [∀ i, Enc (𝒜 i)] [∀ i, Enc.Injective (𝒜 i)] [∀ i, Enc (σ i)] [∀ i, Enc.Injective (σ i)] in
/-- Proof of D.1, Step 2: the projection, from the bases and the lengths of the segments. -/
private theorem poly_projZ (mono : ∀ i, Monotone (X i)) (hm : PBd Γ m) (ht : ∀ i α, Ht (m i) (QL.projOf (X i α)))
    (basis : Poly (Γ.all J) fun p => flagList (wtLat (wt p.1) (wt p.1 p.2.1)) (X p.1))
    (segment : Poly (Γ.all J) fun p =>
      finrank ℤ ↥(wtLat (wt p.1) (wt p.1 p.2.1) ⊓ (X p.1 (α p.1)).restrictScalars ℤ)) :
    PolyMat Γ fun i => projZ (wt i) (X i) (α i) := by
  have bits := pbd_pieceBits (pbd_dim hJ) hm
  have columns : Poly Γ fun i => of fun j : J i => cutAfter (flagList (wtLat (wt i) (wt i j)) (X i))
      (finrank ℤ ↥(wtLat (wt i) (wt i j) ⊓ (X i (α i)).restrictScalars ℤ)) (Pi.single j 1) :=
    Poly.lam hJ.enum (poly_cutAfter hJ.weaken basis ((pbd_dim hJ).weaken.of_le fun p =>
      (flagList_spec (mono p.1) (fg_wtLat _)).1.latticeRank_eq.symm.trans_le (finrank_le_qdim _))
      segment (update (poly_zero hJ).weaken var (const 1)) bits.weaken fun p => coordHt_target _ (ht p.1) _)
  exact .of (const 1) hJ hJ ⟨_, combBits.bd (pbd_dim hJ) bits bits,
    fun i => ht_int.2 (abs_projZ_le _ (ht i) (mono i) _)⟩
    (matrix_map (φ := fun _ => Rat.num) columns.transpose_sq var.rat_num)

end Proj

/-- The weight of a pair of tableaux. -/
private theorem Flags.pairWt (h : Flags Γ ν) {p : ∀ i, SST (ν i) × SST (ν i)} (hp : Poly Γ p) :
    Poly Γ fun i => pairWt (p i) := (word_wt h.rank hp.fst.val).pi_add (word_wt h.rank hp.snd.val) (var₁.nat_add var₂)

namespace Maps.Family

variable (h : Family Γ R)
include h

/-- The table of the order. -/
theorem table : Poly Γ fun i (α β : 𝒜 i) => α ≤ β := matrix_ext (A := fun _ => of (· ≤ ·)) h.index h.index h.order

/-- The weights of the `y_Q ⊗ y_Q'`. -/
theorem weightTable : Poly Γ fun i => (pairWt : SST (ν i) × SST (ν i) → _) :=
  Poly.lam (h.base.sst.prod h.base.sst).enum (h.base.weaken.pairWt var)

omit h in
/-- Proof of D.1, Step 2: the list of the weights. -/
theorem _root_.QL.Poly.weightList (table : Poly Γ fun i => (pairWt : SST (ν i) × SST (ν i) → _)) :
    Poly Γ fun i => (Enumeration.list.map (pairWt (ν := ν i))).dedup := table.values.list_dedup

variable [∀ i, Enc.Injective (𝒜 i)]

private theorem all_of_enum : Poly Γ fun i => allR (R i) :=
  have : ∀ i, Fintype (𝒜 i) := fun _ => .ofList Enumeration.list Enumeration.complete
  h.all

/-- The spaces `X_(≤ α)`, as the common kernels of the `R_β`, `β > α`. -/
private theorem ssFil (all : Poly Γ fun i => allR (R i)) : PolySub (Γ.all 𝒜) fun p => ssFil ℚ (R p.1) p.2.1 := by
  have : ∀ i, Fintype (𝒜 i) := fun _ => .ofList Enumeration.list Enumeration.complete
  classical
  have hJ := h.base.sst.prod h.base.sst
  let Δ := (Γ.all 𝒜).all fun p => Σ β, SST (μ p.1 β)
  have index : Poly Δ fun p => p.2.1.1 := PolyT.hd var
  have lt : Poly Δ fun p => p.1.2.1 < p.2.1.1 :=
    (h.order.feed₂ (f := fun _ => (· ≤ ·)) Ctx.Le.refl.ext⁺ index var.weaken fun _ => trivial).not.congr_iff
      fun _ => not_le
  have rows : PolyEnum (Γ.all 𝒜) fun p => {q : Σ β, SST (μ p.1 β) // p.2.1 < q.1} := .subtype h.rows.weaken lt
  have later : Poly (Γ.all 𝒜) fun p => (allR (R p.1)).submatrix (Subtype.val : {q // p.2.1 < q.1} → _) id :=
    all.rows.weaken.restrict rows
  obtain ⟨_, hm, ht⟩ := h.ht_all
  refine (hJ.weaken.ker rows ⟨_, hm.weaken, fun p => (ht p.1).sub fun _ _ => ⟨_, _, rfl⟩⟩
    later).congr fun p => congrArg projOf (Submodule.ext fun x => ?_)
  simp only [mem_ssFil, Square.ssR, map_ratCast_self, funext_iff, LinearMap.mem_ker]
  exact ⟨fun e β lt Q => e ⟨⟨β, Q⟩, lt⟩, fun e q => e _ q.2 _⟩

/-- The list of the `X_(≤ α)`. -/
theorem spaces : Poly Γ fun i => Square.ssFil ℚ (R i) := by
  have all := h.all_of_enum
  exact h.idx.lam (h.ssFil all).sub

private theorem ht_spaces : ∃ m, PBd Γ m ∧ ∀ i α, Ht (m i) (projOf (Square.ssFil ℚ (R i) α)) :=
  have ⟨_, hm, ht⟩ := (h.ssFil h.all_of_enum).height
  have ⟨_, hm, le⟩ := hm.of_ext h.idx.label
  ⟨_, hm, fun i β => (ht ⟨i, β, trivial⟩).mono (le ..)⟩

section
variable (weights : Poly Γ fun i => (Enumeration.list.map (pairWt (ν := ν i))).dedup)
include weights

/-- Proof of D.1, Step 2: the bases of the weight spaces. -/
theorem bases (table : Poly Γ fun i => (pairWt : SST (ν i) × SST (ν i) → _))
    (spaces : Poly Γ fun i => Square.ssFil ℚ (R i)) : Poly Γ fun i =>
    (Enumeration.list.map (pairWt (ν := ν i))).dedup.map fun σ => flagList (wtLat pairWt σ) (Square.ssFil ℚ (R i)) :=
  have ⟨_, hm, ht⟩ := h.ht_spaces
  poly_bases (h.base.sst.prod h.base.sst) table weights spaces hm ht (fun _ => monotone_ssFil) h.index h.order

/-- Proof of D.1, Step 2: the lengths of the initial segments. -/
theorem segments (table : Poly Γ fun i => (pairWt : SST (ν i) × SST (ν i) → _))
    (spaces : Poly Γ fun i => Square.ssFil ℚ (R i)) : Poly Γ fun i α =>
    (Enumeration.list.map (pairWt (ν := ν i))).dedup.map fun σ =>
      Module.finrank ℤ ↥(wtLat pairWt σ ⊓ (Square.ssFil ℚ (R i) α).restrictScalars ℤ) :=
  have ⟨_, hm, ht⟩ := h.ht_spaces
  poly_segments (h.base.sst.prod h.base.sst) table weights spaces hm ht h.idx

/-- Proof of D.1, Step 2: the projections; a pair reads the basis and the length at the place of its weight. -/
theorem varpiZ_of (bases : Poly Γ fun i =>
      (Enumeration.list.map (pairWt (ν := ν i))).dedup.map fun σ => flagList (wtLat pairWt σ) (Square.ssFil ℚ (R i)))
    (segments : Poly Γ fun i α => (Enumeration.list.map (pairWt (ν := ν i))).dedup.map fun σ =>
      Module.finrank ℤ ↥(wtLat pairWt σ ⊓ (Square.ssFil ℚ (R i) α).restrictScalars ℤ)) :
    PolyMat (Γ.all 𝒜) fun p => Maps.varpiZ (R p.1) p.2.1 :=
  have ⟨_, hm, ht⟩ := h.ht_spaces
  have lengths := segments.weaken.app (var (Γ := Γ) (α := 𝒜) (P := fun _ _ => True))
  have place := list_idxOf (h.base.weaken.weaken.pairWt var) weights.weaken⁺
  poly_projZ (X := fun p : (Γ.all 𝒜).ι => Square.ssFil ℚ (R p.1)) (α := fun p => p.2.1)
    (h.base.sst.prod h.base.sst).weaken (fun _ => monotone_ssFil) hm.weaken (fun p => ht p.1)
    ((bases.weaken.weaken.list_getD place nil).congr fun _ => getD_weights ..)
    ((lengths.weaken.list_getD place (const 0)).congr fun _ => getD_weights ..)

end

/-- Lemma D.1 (a) (iii), (b) (i), by Step 2: `ϖ_α` is computed from the `R_α`, with its height. -/
theorem varpiZAt : PolyMat (Γ.all 𝒜) fun p => Maps.varpiZ (R p.1) p.2.1 :=
  have weights := h.weightTable.weightList
  h.varpiZ_of weights (h.bases weights h.weightTable h.spaces) (h.segments weights h.weightTable h.spaces)

end Maps.Family

end Family

/-! ## Step 3 -/

private theorem poly_ext0_of_entries {n a : Γ.ι → ℕ} {x : ∀ i, Fin (n i) → ℚ} (hn : Poly Γ n) (ha : Poly Γ a)
    (hx : Poly (Γ.all fun i => Fin (n i)) fun p => x p.1 p.2.1) : Poly Γ fun i => extendByZero (x i) (a i) := by
  poly [extendByZero]

/-- At most `g` minors of order at most `g` of a matrix of zeros and ones, each to a power at most `λ_1`. -/
private theorem tame_Dsh {δ l g : ℕ} (lam : Shape δ) : Tame 1 (2 ^ (g * g * lam.cols * g)) (Dsh lam (anti l g)) := by
  have entry (c) (i j : Fin c) : Tame 1 (2 ^ 0) (extendByZero (fun r => extendByZero (anti l g r) (g - c + j)) i) := by
    refine Tame.one.of_or one_pos (.inr ?_)
    simp only [extendByZero, anti, of_apply]
    split_ifs <;> simp
  have factor (c) (hc : c ∈ Finset.Icc 1 (min g l)) :
      Tame 1 (2 ^ (g * g * lam.cols)) (D c (anti l g) ^ lam.mult c) := by
    have order : c ≤ g := (Finset.mem_Icc.1 hc).2.trans (min_le_left ..)
    have power : lam.mult c ≤ lam.cols := (Nat.sub_le ..).trans (Shape.row_le_cols ..)
    refine ((Tame.det_two_pow (entry c)).pow _).mono (by simp) ?_
    rw [← pow_mul, Fintype.card_fin, zero_add]
    exact Nat.pow_le_pow_right two_pos (by gcongr)
  refine (Tame.prod factor).mono (by simp) ?_
  rw [Finset.prod_const, ← pow_mul]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by simp))

private theorem poly_Dsh {l : Γ.ι → ℕ} {u : ∀ i, Matrix (Fin (l i)) (Fin (g i)) ℚ} (hg : PolyU Γ g) (hl : Poly Γ l)
    (hu : Poly Γ u) (hs : Poly Γ lam) (hc : PBd Γ fun i => (lam i).cols) : Poly Γ fun i => Dsh (lam i) (u i) := by
  let Δ := Γ.ext (fun _ => ℕ) fun i c => c ∈ Finset.Icc 1 (min (g i) (l i))
  have order : PolyEnum Δ fun p => Fin p.2.1 :=
    .fin (.of_bd var (hg.bd.weaken.of_le fun p => (Finset.mem_Icc.1 p.2.2).2.trans (min_le_left ..)))
  have start : Poly Δ fun p => g p.1 - p.2.1 := hg.toPoly.weaken.nat_sub var
  have minor : Poly Δ fun p => D p.2.1 (u p.1) := by
    refine Poly.det (const 1) (matrix_of (matrix_ext order order ?_))
    exact poly_ext0_of_entries hl.weaken⁺ var₁.fin_val (poly_ext0_of_entries hg.toPoly.weaken⁺
      (start.weaken.weaken.nat_add (fin_val (weaken var₂)))
      (hu.weaken.weaken.weaken.weaken.mapp var.weaken var))
  have power : PolyU Δ fun p => (lam p.1).mult p.2.1 :=
    .of_bd (mult.poly hs.weaken var) (hc.weaken.of_le fun p => (Nat.sub_le ..).trans (Shape.row_le_cols ..))
  exact finset_prod (const 1)
    (finset_Icc (const 1) (.of_bd (hg.toPoly.nat_min hl) (hg.bd.of_le fun _ => min_le_left ..)))
    (ring_pow minor power)

private theorem poly_anti {l : Γ.ι → ℕ} (hl : PolyU Γ l) (hg : PolyU Γ g) : Poly Γ fun i => anti (l i) (g i) := by
  poly [anti]

private theorem poly_antiGam (hδ : Idx Γ fun i => Fin (δ i)) (hg : Poly Γ g) : Poly Γ fun i => antiGam (δ i) (g i) :=
  (PolyMat.ext (const 1) hδ hδ (by poly [antiGam])).poly

/-- The coordinates `x_Q` of a flag vector are products of minors. -/
private theorem poly_ssVal {x : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (K i)} (hS : PolyEnum Γ fun i => SST (ν i))
    (h1 : Poly Γ fun i => (1 : K i)) (hx : Poly Γ x) : Poly Γ fun i => ssVal (ν i) (x i) := by
  poly [ssVal]

/-- Proof of D.1, Step 3: the coordinates `x_Q` of `e_[g]^m ⊗ ξ(u)^m`. -/
theorem Flags.chartVec (h : Flags Γ ν) (hg : Poly Γ g) :
    Poly Γ fun i => tensorOfTwo (ssVal (ν i) (1 : Matrix _ _ ℚ)) (ssVal (ν i) (antiGam (δ i) (g i))) := by
  have one := (PolyMat.one (const (1 : ℚ)) h.fin).poly
  have chart := poly_antiGam h.fin hg
  exact (h.sst.prod h.sst).lam ((h.weaken.wordVal (const 1) one.weaken var₁.val).rat_mul
    (h.weaken.wordVal (const 1) chart.weaken var₂.val))

/-- Proof of D.1, Step 3: the number `D_λ(u)`. -/
theorem Flags.chartVal (h : Flags Γ ν) (hg : Poly Γ g) (le : ∀ i, g i ≤ δ i) (hl : Poly Γ lam)
    (cols : PBd Γ fun i => (lam i).cols) : Poly Γ fun i => Dsh (lam i) (anti (δ i - g i) (g i)) :=
  have ug : PolyU Γ g := .of_bd hg (h.bd_rank.of_le le)
  have ul : PolyU Γ fun i => δ i - g i := .of_bd (h.rank.toPoly.nat_sub hg) (h.bd_rank.of_le fun _ => Nat.sub_le ..)
  have square := h.bd_rank_sq.of_le fun i => Nat.mul_le_mul (le i) (le i)
  resize_htOn (const 1) ((square.mul cols).mul ug.bd)
    (fun _ => .of_tame (tame_Dsh _) one_pos Nat.one_le_two_pow le_rfl) (poly_Dsh ug ul.toPoly (poly_anti ul ug) hl cols)

/-- Proof of D.1, Step 3: the solution of the equations `A γ = γ A` with the given coordinate `D_λ(u)`. -/
theorem Flags.chart {sh : ∀ i, Shape (δ i)} {A : ∀ i, Matrix (Tab (lam i)) (Tab (ν i) × Tab (ν i)) ℚ} (h : Flags Γ ν)
    (hl : Flags Γ lam) (hom : PolySub Γ fun i => Maps.ssHom (ν i) (ν i) (lam i))
    (x : Poly Γ fun i => tensorOfTwo (ssVal (ν i) (1 : Matrix _ _ ℚ)) (ssVal (ν i) (antiGam (δ i) (g i))))
    (d : Poly Γ fun i => Dsh (sh i) (anti (δ i - g i) (g i))) (chart : ∀ i, IsChart (g i) (sh i) (A i)) :
    PolyMat Γ fun i => ssMap (A i) := by
  classical
  have solved {Δ : Ctx} {π} (o : Δ.Le Γ π)
      (x : Poly Δ fun p => tensorOfTwo (ssVal (ν (π p)) (1 : Matrix _ _ ℚ)) (ssVal (ν (π p)) (antiGam _ (g (π p))))) :
      PolyMat Δ fun p => ssMap (A (π p)) :=
    have top : Poly (Δ.all fun p => SST (lam (π p)) × SST (ν (π p)) × SST (ν (π p))) fun p =>
        topFun (g (π p.1)) _ _ p.2.1 := (poly_single var₁ (hl.le o).top.weaken).rat_mul (x.weaken.app var₂)
    (h.le o).of_ssVec (h.le o) (hl.le o) (poly_solution (hom.le o) (by exact top) (d.le o) fun p => chart (π p))
  exact { solved .refl x with poly := x.share fun kept => (solved Ctx.Le.refl.ext kept).poly }

/-- Proof of D.1, Step 3: the map `R_α`. -/
theorem Flags.alphaR {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)} {α : ∀ i, Alpha (hg i) (m i)}
    (h : Flags Γ fun i => m i • ω (δ i) (g i)) (hl : Flags Γ fun i => (α i).nu) (hg' : Poly Γ g) (hm : PBd Γ m)
    (hα : Poly Γ α) : PolyMat Γ fun i => ssMap (α i).R :=
  h.chart hl (h.ssHom h hl) (h.chartVec hg')
    (h.chartVal hg' (fun i => (hg i).2.le) hα.alpha_sh (hm.of_le fun i => (α i).cols_le))
    fun i _ => eq_ssVec_R_iff (α i)

/-! ## Step 4 -/

/-- The values of a product of forms at flag vectors of matrices of height `a`. A form on `V_μ` has more bits than
`μ` has columns. -/
private theorem htOn_values {K J : Type} [CommRing K] [Enc K] [Height K] [Fintype J] [Enumeration J] [Enc J] {δ a : ℕ}
    {μ : J → Shape δ} {S : K → Prop} (h : HtOn a S) (φ : ∀ j, Matrix (SST (μ j)) (SST (μ j)) K) :
    HtOn ((2 * (δ * (a + δ)) + 3) * ∑ j, leafCount (φ j)) fun z => ∃ x y : Matrix (Fin δ) (Fin δ) K,
      (∀ r s, S (x r s)) ∧ (∀ r s, S (y r s)) ∧ z = ∏ j, ssVal (μ j) x ⬝ᵥ φ j *ᵥ ssVal (μ j) y := by
  have few j : Fintype.card (SST (μ j)) ≤ 2 ^ leafCount (φ j) := card_le_two_pow_leafCount (φ j).row
  have cols j : (μ j).cols ≤ leafCount (φ j) :=
    ((Enumeration.card_fin _).ge.trans (card_lt_leafCount (ssTop (μ j)).1).le).trans
    ((leafCount_le_of_mem (Enumeration.complete (ssTop (μ j)))).trans (leafCount_enum_le (φ j).row))
  have factor j := (h.wordVal (μ j)).dot ((Ht.of_leafCount (φ j)).dot (h.wordVal (μ j)) (few j)) (few j)
  refine ((HtOn.fintype_prod factor).of_le ?_).mono ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [Nat.mul_le_mul_right (δ * (a + δ)) (cols j)]
  · rintro _ ⟨x, y, hx, hy, rfl⟩
    exact ⟨_, fun j => ⟨_, _, fun Q => ⟨x, Q.1, hx, rfl⟩,
      fun Q => ⟨_, _, fun Q' => ⟨Q, Q', rfl⟩, fun Q' => ⟨y, Q'.1, hy, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private theorem abs_shuffle_le {δ : ℕ} (S T W : Finset (Fin δ)) : |shuffle S T W| ≤ 1 := by
  by_cases h : shuffle S T W = 0
  · simp [h]
  · obtain ⟨disjoint, union⟩ := shuffle_ne_zero_iff.1 h
    exact (Int.isUnit_iff_abs_eq.1 (.of_mul_eq_one _ (shuffle_mul_self disjoint union))).le

/-- The products `∏_j u_(Q,j) · w_(Q',j)`, from the table of the vectors. -/
private theorem poly_pairing {I J : Γ.ι → Type} [∀ i, Enumeration (I i)] [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)]
    [∀ i, Fintype (J i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] {L : ∀ i, J i → Type}
    [∀ i j, Fintype (L i j)] [∀ i j, Enumeration (L i j)] [∀ i j, Enc (L i j)] {u w : ∀ i, I i → ∀ j, L i j → K i}
    (h1 : Poly Γ fun i => (1 : K i)) (hI : PolyEnum Γ I) (hJ : PolyEnum Γ J)
    (table : Poly Γ fun i Q j => (u i Q j, w i Q j)) : Poly Γ fun i => of fun Q Q' => ∏ j, u i Q j ⬝ᵥ w i Q' j := by
  let Δ := (Γ.all fun i => I i × I i).all fun p => J p.1
  have left : Poly Δ fun p => u p.1.1 p.1.2.1.1 p.2.1 := ((table.weaken.app var₁).weaken.app var).fst
  have right : Poly Δ fun p => w p.1.1 p.1.2.1.2 p.2.1 := ((table.weaken.app var₂).weaken.app var).snd
  have value := dotProduct h1.weaken⁺ left right
  exact matrix_ext hI hI (finset_prod h1.weaken (finset_univ hJ.weaken) value.ofAll)

section Values

variable {J : Γ.ι → Type} [∀ i, Fintype (J i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
  {μ : ∀ i, J i → Shape (δ i)} {φ : ∀ i j, Matrix (SST (μ i j)) (SST (μ i j)) (K i)} (h1 : Poly Γ fun i => (1 : K i))
  (hφ : Poly Γ φ) [∀ i, CharZero (K i)] [∀ i, Height (K i)] (h : Flagged Γ ν)
  (total : PBd Γ fun i => ∑ j, leafCount (φ i j))
include hφ total

omit [∀ i, Field (K i)] [PField K] [∀ i, CharZero (K i)] [∀ i, Height (K i)] in
/-- The bits of a factor are bounded apart from those of the indices, for the exponents. -/
private theorem poly_factor {j : ∀ i, J i} (hj : Poly Γ j) : Poly Γ fun i => φ i (j i) :=
  (hφ.app hj).resize (total.of_le fun i =>
    Finset.single_le_sum (f := fun j => leafCount (φ i j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))

include h1 h

private theorem Flagged.vector {Q : ∀ i, SST (ν i)} {j : ∀ i, J i} (hQ : Poly Γ Q) (hj : Poly Γ j) :
    Poly Γ fun i => ssVal (μ i (j i)) (Weyl.gam (ν i) (K i) (Q i)) :=
  poly_ssVal (poly_factor hφ total hj).enum_of_matrix h1 (h.gam h1 hQ).poly

/-- Proof of D.1, Step 4: the vectors `γ_k 𝗉_(μ_j)`; the indices are read off the forms `φ_j`. -/
theorem Flagged.vectors : Poly Γ fun i (Q : SST (ν i)) j => ssVal (μ i j) (Weyl.gam (ν i) (K i) Q) :=
  h.sst.lam (lam hφ.enum_of_fun.weaken
    (h.weaken.weaken.vector h1.weaken⁺ hφ.weaken⁺ total.weaken.weaken var.weaken var))

/-- Proof of D.1, Step 4: the products of the values of the factors at `(γ_k 𝗉_(μ_j), γ_k' 𝗉_(μ_j))`. -/
theorem Flagged.values_of (vectors : Poly Γ fun i (Q : SST (ν i)) j => ssVal (μ i j) (Weyl.gam (ν i) (K i) Q)) :
    PolyMat Γ fun i => of fun Q Q' =>
      ∏ j, ssVal (μ i j) (Weyl.gam (ν i) (K i) Q) ⬝ᵥ φ i j *ᵥ ssVal (μ i j) (Weyl.gam (ν i) (K i) Q') := by
  let Δ := (Γ.all fun i => SST (ν i)).all fun p => J p.1
  have one : Poly Δ fun p => (1 : K p.1.1) := h1.weaken⁺
  have factor : Poly Δ fun p => φ p.1.1 p.2.1 := poly_factor hφ.weaken⁺ total.weaken.weaken var
  have tableau : Poly Δ fun p => p.1.2.1 := var.weaken
  have vector : Poly Δ fun p => ssVal (μ p.1.1 p.2.1) (Weyl.gam (ν p.1.1) (K p.1.1) p.1.2.1) :=
    ((vectors.weaken.weaken.app tableau).app var).resize
      (h.weaken.weaken.vector one hφ.weaken⁺ total.weaken.weaken tableau var).leafCount
  have images : Poly Γ fun i Q j =>
      (ssVal (μ i j) (Weyl.gam (ν i) (K i) Q), φ i j *ᵥ ssVal (μ i j) (Weyl.gam (ν i) (K i) Q)) :=
    Poly.lam h.enum (Poly.lam hφ.enum_of_fun.weaken (vector.mk (mulVec one factor vector)))
  have products := poly_pairing h1 h.enum hφ.enum_of_fun images
  have bits := (((PBd.const 2).mul (h.bd_rank_digits.add h.bd_rank_sq)).add (.const 3)).mul total
  refine .of h1 h.sst h.sst ⟨_, bits.of_le fun _ => by rw [mul_add (δ _)],
    fun i => (htOn_values (Flags.htOn_gam i) (φ i)).ht fun Q Q' => ?_⟩ products
  exact ⟨_, _, fun a b => ⟨Q, a, b, rfl⟩, fun a b => ⟨Q', a, b, rfl⟩, rfl⟩

/-- The same, with the vectors computed first. -/
theorem Flagged.values : PolyMat Γ fun i => of fun Q Q' =>
    ∏ j, ssVal (μ i j) (Weyl.gam (ν i) (K i) Q) ⬝ᵥ φ i j *ᵥ ssVal (μ i j) (Weyl.gam (ν i) (K i) Q') :=
  have bounds := h.values_of h1 hφ total (h.vectors h1 hφ total)
  have computed := hφ.share fun forms => (h.weaken.vectors h1.weaken forms total.weaken).share fun vectors =>
    (h.weaken.weaken.values_of h1.weaken⁺ forms.weaken total.weaken.weaken vectors).poly
  { bounds with poly := computed.resize bounds.poly.leafCount }

end Values

namespace Flagged

variable [∀ i, CharZero (K i)] [∀ i, Height (K i)] {le : ∀ i, g i ≤ δ i} (h : Flagged Γ fun i => m i • ω (δ i) (g i))
  (h1 : Poly Γ fun i => (1 : K i)) (hm : Poly Γ m) (hg : Poly Γ g) {y : ∀ i, SST (m i • ω (δ i) (g i)) → K i}
  (hb : Poly Γ fun i => Weyl.flagInv _ (K i) *ᵥ y i)
include h h1 hm hb

/-- The coordinate of `y = ∑ b_k w_k` at `(S₀, …, S₀, S)`, by the third item of C.8 (a). -/
private theorem lastCoord {S₀ S : ∀ i, IndexSubset (δ i) (g i)} (h₀ : Poly Γ S₀) (hS : Poly Γ S) :
    Poly Γ fun i => (yM _ (K i) *ᵥ y i) (lastTab (m i) (S₀ i) (S i)) := by
  have tableau : Poly Γ fun i => lastTab (m i) (S₀ i) (S i) := Poly.lam h.top.val.enum_of_fun
    (by poly [lastTab])
  have word := h.tab tableau
  have coords : Poly Γ fun i k => QL.wordVal _ (Weyl.gam _ (K i) k) (lastTab (m i) (S₀ i) (S i)) := Poly.lam h.enum
    (h.weaken.wordVal h1.weaken (h.weaken.gam h1.weaken var).poly word.weaken)
  exact (dotProduct h1 hb coords).congr fun _ => (Weyl.coord_eq_flagInv ..).symm

include hg

/-- The set `S₀`. -/
theorem firstCol : Poly Γ fun i => firstCol (le i) (yM _ (K i) *ᵥ y i) := by
  classical
  have := PRing.inj (R := K)
  exact (list_find? (h.col hg).enum
    ((h.weaken.lastCoord h1.weaken hm.weaken hb.weaken var var).ne h1.ring_zero.weaken).decide).option_getD
    (col_head h.rank hg)

/-- The ratios of the coordinates. -/
theorem ratios {S₀ : ∀ i, IndexSubset (δ i) (g i)} (h₀ : Poly Γ S₀) :
    PolyMat Γ fun i => Matrix.replicateCol Unit (ratios (m i) (S₀ i) (yM _ (K i) *ᵥ y i)) :=
  have coords : PolyMat Γ fun i => Matrix.replicateCol Unit fun S => (yM _ (K i) *ᵥ y i) (lastTab (m i) (S₀ i) S) :=
    .ext h1 (h.col hg) .unit (h.weaken.lastCoord h1.weaken hm.weaken hb.weaken h₀.weaken var₁)
  (coords.smul (field_inv (h.lastCoord h1 hm hb h₀ h₀))).congr
    fun _ => Matrix.ext fun _ _ => (div_eq_inv_mul ..).symm

end Flagged

namespace Flags

variable (h : Flags Γ fun i => m i • ω (δ i) (g i)) (h1 : Poly Γ fun i => (1 : K i))
include h h1

/-- The space `{x | x ∧ ξ = 0}`. -/
theorem wedgeKer [∀ i, Height (K i)] [∀ i, IsFormallyReal (K i)] {ξ : ∀ i, IndexSubset (δ i) (g i) → K i}
    (hg : Poly Γ g) (hξ : PolyMat Γ fun i => Matrix.replicateCol Unit (ξ i)) : Poly Γ fun i => wedgeKer (ξ i) := by
  have rows := (h.col hg.nat_succ).prod h.fin
  have sign : Poly (Γ.all fun i => (IndexSubset (δ i) (g i + 1) × Fin (δ i)) × IndexSubset (δ i) (g i)) fun p =>
      QL.shuffle {p.2.1.1.2} p.2.1.2.1 p.2.1.1.1.1 :=
    Poly.shuffle (finset_singleton var₁.snd) var₂.val var₁.fst.val
  have signs : PolyMat Γ fun i => (of fun (p : IndexSubset (δ i) (g i + 1) × Fin (δ i)) (S : IndexSubset (δ i) (g i)) =>
      QL.shuffle {p.2} S.1 p.1.1).map (Int.cast : ℤ → K i) :=
    .of h1 rows hξ.rows ⟨_, .const 0, fun _ => .intCast fun _ _ => abs_shuffle_le ..⟩
      (matrix_ext rows.enum hξ.rows.enum (h1.weaken.ring_intCast sign))
  obtain ⟨_, bits, ht⟩ := (signs.mul hξ).height
  have equations : PolyMat Γ fun i => of fun (T : IndexSubset (δ i) (g i + 1)) a => ∑ S : IndexSubset (δ i) (g i),
      (QL.shuffle {a} S.1 T.1 : K i) * ξ i S :=
    .of h1 (h.col hg.nat_succ) h.fin ⟨_, bits, fun i => (ht i).sub fun T a => ⟨(T, a), (), rfl⟩⟩
      ((signs.mul hξ).poly.share fun product => matrix_ext (h.col hg.nat_succ).enum.weaken h.fin.enum.weaken
        (product.weaken.mapp var (const ())))
  exact .ker_mulVecLin equations.unit equations.cols.enum equations.poly equations.rows.enum equations.height

end Flags

end QL
