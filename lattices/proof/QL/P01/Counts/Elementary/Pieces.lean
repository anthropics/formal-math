/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Elementary.Rules
public import QL.P01.Maps.TextTime
import QL.P01.Square.Root
import QL.P01.Counts.Elementary.Numbers
import QL.P01.Counts.Elementary.Digits
import QL.LinAlg.Tensor.Exterior
import QL.P01.Square.Theorem
import QL.P01.Data.Low

/-! # The objects of Convention 21.12 in polynomial time -/

public section

namespace QL

open Matrix Shape Square Maps

/-! ## The maps `R_α` for `𝒜(ν,ν)` and `𝒜_m`, and the filtered spaces of Lemma 21.9, in polynomial time -/

/-- The number `(1 + l)^(δ²)` of the proofs of C.8 and D.1 at `l + 1`, so that `l = 0` is no exception. -/
@[expose] def room (δ l : ℕ) : ℕ := (l + 2) ^ δ ^ 2

theorem room_mono (δ : ℕ) {l l' : ℕ} (h : l ≤ l') : room δ l ≤ room δ l' := Nat.pow_le_pow_left (by omega) _

section
variable {Γ : Ctx} {k δ l g m : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}

theorem PBd.room_two_mul (hX : PBd Γ fun i => (1 + l i) ^ δ i ^ 2) (hl : ∀ i, 1 ≤ l i) :
    PBd Γ fun i => room (δ i) (2 * l i) := (hX.pow 2).of_le fun i => by
  rw [room, pow_right_comm]
  exact Nat.pow_le_pow_left (by nlinarith [hl i]) _

/-- The printed bound. -/
theorem Flags.of_printed (hν : Poly Γ ν) (h0 : ∀ i, ν i ≠ 0) (hX : PBd Γ fun i => (1 + (ν i).cols) ^ δ i ^ 2) :
    Flags Γ ν := .ofShape hν (hX.of_le fun i => work_le_pow le_rfl (cols_pos.2 (h0 i)))

/-- Shapes with at most `l` columns. -/
theorem Flags.of_room (hν : Poly Γ ν) (h : PBd Γ fun i => room (δ i) (l i)) (e : ∀ i, (ν i).cols ≤ l i) : Flags Γ ν :=
  .ofShape hν <| h.of_le fun i => (work_le_pow ((e i).trans (Nat.le_succ _)) (Nat.le_add_left ..)).trans_eq
    (by rw [room, add_comm 1])

/-- The shapes `m ω_g` with `m ≤ l`. -/
theorem Flags.power (hδ : PolyU Γ δ) (hg : Poly Γ g) (hm : Poly Γ m) (h : PBd Γ fun i => room (δ i) (l i))
    (e : ∀ i, m i ≤ l i) : Flags Γ fun i => m i • ω (δ i) (g i) :=
  .of_room (hm.shape_smul (.shape_ω hδ hg)) h fun i => by grw [cols_smul, cols_ω_le, mul_one, e i]

/-- Lemma D.1 (a) (i), (ii), by Step 1: the set `𝒜(ν,ν)`, the shapes `λ(α)` and the maps `R_α`. -/
theorem Maps.Family.path (hν : Poly Γ ν) (hX : PBd Γ fun i => room (δ i) (2 * (ν i).cols)) :
    Family Γ fun i => Path.R (ν := ν i) (ν' := ν i) :=
  have base : Flags Γ ν := .of_room hν hX fun _ => by omega
  have shape : Flags (Γ.all fun i => Path (ν i) (ν i)) fun p => p.2.1.shape :=
    .of_room (.path_shape hν.weaken .var) hX.weaken fun p => cols_shape_le p.2.1
  { base, shape
    idx := base.paths
    order := .path_le hν.weaken .var₁ .var₂
    map := base.weaken.pathR base.weaken shape .var }

section Alpha
variable {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)} (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hm : PolyU Γ m)
  (hX : PBd Γ fun i => room (δ i) (2 * m i))
include hδ hg' hm hX

/-- Proof of D.1, Step 3: the at most `(1 + m)^δ₀ ≤ 𝗋` elements of `𝒜_m` are listed. -/
theorem Idx.alpha : Idx Γ fun i => Alpha (hg i) (m i) := by
  have list : PolyEnum Γ fun i => Alpha (hg i) (m i) := PolyEnum.Aset hδ hg' hm (hX.of_le fun i =>
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow two_ne_zero _)))
  have card i : Enumeration.card (Alpha (hg i) (m i)) ≤ room (δ i) (2 * m i) :=
    (Enumeration.card_eq _).trans_le ((card_alpha_le _).trans (pow_delta0_le.trans (Nat.pow_le_pow_left (by omega) _)))
  exact .of_small list (hX.of_le card) ((hX.of_le card).mul (hX.of_le card))
    ((Small.shape hδ.bd hm.toPoly).of_leafCount_le fun _ α _ => ⟨α.sh, α.cols_le, le_rfl⟩)

omit hδ hg' hm hX in
/-- `𝒜_m⁺`, from the list of `𝒜_m`. -/
theorem Idx.evenPart (h : Idx Γ fun i => Alpha (hg i) (m i)) : Idx Γ fun i => AlphaEven (hg i) (m i) :=
  h.subtype Poly.var.alpha_size.nat_even

theorem Idx.alphaEven : Idx Γ fun i => AlphaEven (hg i) (m i) := (Idx.alpha hδ hg' hm hX).evenPart

theorem PolyEnum.alphaEven : PolyEnum Γ fun i => AlphaEven (hg i) (m i) := (Idx.alphaEven hδ hg' hm hX).enum

theorem PolyLe.alphaEven : PolyLe Γ fun i => AlphaEven (hg i) (m i) :=
  have h := PolyEnum.alphaEven (hg := hg) hδ hg' hm hX
  .lam h (.lam h.weaken (.alpha_le hg'.weaken⁺ hm.weaken⁺ Poly.var.weaken.val Poly.var.val))

omit hδ in
/-- The shapes `ν(α)`, with at most `2 m` columns. -/
theorem Flags.nu {α : ∀ i, Alpha (hg i) (m i)} (hα : Poly Γ α) : Flags Γ fun i => (α i).nu :=
  .of_room (.alpha_nu hg' hm hα) hX fun i => cols_nuOf_le (hg i).1 (hg i).2 (α i).mem

/-- Lemma D.1 (b) (i), by Step 3: the set `𝒜_m`, the shapes `ν(α)` and the maps `R_α`. -/
theorem Maps.Family.alpha : Family Γ fun i => Alpha.R (hg := hg i) (m := m i) :=
  have base := Flags.power hδ hg' hm.toPoly hX fun _ => by omega
  have shape : Flags (Γ.all fun i => Alpha (hg i) (m i)) fun p => p.2.1.nu := .nu hg'.weaken hm.weaken hX.weaken .var
  { base, shape
    idx := .alpha hδ hg' hm hX
    order := .alpha_le hg'.weaken hm.weaken .var₁ .var₂
    map := base.weaken.alphaR shape hg'.weaken hm.bd.weaken .var }

/-- Step 3 of the proof of D.1: `R'_∅` is `R_∅` with `j` in the place of `m`. -/
theorem Poly.ssMap_projSq (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) : Poly Γ fun i => ssMap (projSq (δ i) (g i) (m i)) :=
  have half := Flags.power hδ hg' hm.toPoly hX fun _ => by omega
  have full := Flags.power hδ hg' ((const 2).nat_mul hm.toPoly) hX fun _ => le_rfl
  (half.chart full (half.ssHom half full) (half.chartVec hg') (half.chartVal hg' (fun i => (hg i).2.le) (shape_zero hδ)
    (by poly [cols_zero])) fun i => isChart_projSq (hg i) _).poly

end Alpha

@[poly] theorem Poly.matMap_add {ι κ : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enumeration (κ i)]
    [∀ i, Enc (κ i)] [∀ i, DecidableEq (κ i)] {f f' : ∀ i, (κ i → EN (k i)) →ₗ[EN (k i)] Matrix (ι i) (ι i) (EN (k i))}
    (hf : Poly Γ f) (hf' : Poly Γ f') : Poly Γ fun i => f i + f' i :=
  pi_add (f := fun i j => f i (Pi.single j 1)) (g := fun i j => f' i (Pi.single j 1)) hf hf'
    (var.fst.matrix_add var.snd)

/-- The map `u ↦ (u A)`, read as a form: its values at the unit vectors are the rows of `A`. -/
theorem PolyMat.formOf {ι κ : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
    {A : ∀ i, Matrix (κ i) (ι i × ι i) (EN (k i))} (h : PolyMat Γ A) (hι : Idx Γ ι) : Poly Γ fun i => formOf (A i) := by
  obtain ⟨m, hm, ht⟩ := h.height
  have rows : Poly Γ fun i j => ofPairs (A i j) := h.poly.share fun hA =>
    .lam h.rows.enum.weaken (.ofPairs hι.enum.weaken⁺ hι.enum.weaken⁺ (hA.weaken.matrix_app .var))
  have short := rows.resize_small (h.rows.small_pi (hι.small_matrix hι (.htOn h.unit hm ht)))
    fun i j a b => ⟨j, (a, b), rfl⟩
  exact short.of_enc fun i => congrArg enc (funext fun j => congrArg ofPairs (single_one_vecMul j (A i)).symm)

section
variable {lam : ∀ i, Shape (δ i)} {A : ∀ i, Matrix (SST (lam i)) (SST (ν i) × SST (ν i)) (EN (k i))} (h : PolyMat Γ A)
  (hν : Idx Γ fun i => SST (ν i))
include h hν

/-- The maps `ϑ_α` of 21.9 (a), from the `R_α ∘ ϖ_α`. -/
theorem PolyMat.theta : Poly Γ fun i => Maps.theta (A i) :=
  .share (h.formOf hν) fun half => (half.matMap_add half).congr fun p => (two_smul (EN (k p.1)) _).symm

/-- The maps `ϑ_α` of 21.9 (b). -/
theorem PolyMat.thetaSym : Poly Γ fun i => Maps.thetaSym (A i) :=
  have swapped := h.submatrix (e := fun _ => id) (e' := fun _ => Prod.swap) h.rows h.cols .var Poly.var.swap
  (h.formOf hν).matMap_add (swapped.formOf hν)

end

/-- The matrices `γ_k` and `𝖸⁻¹` are the value of the text of C.8 (a), which is run once. -/
theorem Flags.byText {α : Γ.ι → Type} [∀ i, Enc (α i)] {a : ∀ i, α i} (h : Flags Γ ν)
    (use : Flagged (Γ.ext _ fun i x => x = fun _ : Unit => Weyl.flag (ν i)) (fun p => ν p.1) →
      Poly (Γ.ext _ fun i x => x = fun _ : Unit => Weyl.flag (ν i)) fun p => a p.1) : Poly Γ a :=
  (Computed.poly (.flagText (μ := fun i (_ : Unit) => ν i) .unit h.unit)).share fun known =>
    use (h.weaken.readOne known)

variable {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} (hk : PolyU Γ fun i => 2 ^ k i)
include hk

/-- C.8 (a): the lattice `L_ν(U)` is the value of the text. -/
theorem Flags.weylByText (h : Flags Γ ν) (hU : Poly Γ U) : Poly Γ fun i => (U i).weyl (ν i) :=
  (Computed.poly (.latText (μ := fun i (_ : Unit) => ν i) .unit h.unit hk h.fin hU)).app (.const ())

theorem Flags.weylN (h : Flags Γ ν) (hU : Poly Γ U) : Poly Γ fun i => (U i).weylN (ν i) := h.weylByText hk hU

namespace Maps.Family

open Poly

variable {𝒜 : Γ.ι → Type} [∀ i, LinearOrder (𝒜 i)] [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)]
  {lam : ∀ i, 𝒜 i → Shape (δ i)} {R : ∀ i α, Matrix (Tab (lam i α)) (Tab (ν i) × Tab (ν i)) ℚ} {ε : ∀ i, 𝒜 i → ℝ}
  (h : Family Γ R)
include h

/-- The maps `ι_α`, from the `R_α`. -/
theorem lift : Poly (Γ.all 𝒜) fun p => (found (R p.1)).lift (EN (k p.1)) p.2.1 :=
  (h.map.ratCast (en_one hk).weaken).formOf h.base.sst.weaken

variable (proj : PolyMat (Γ.all 𝒜) fun p => Maps.varpiZ (R p.1) p.2.1)
include proj

/-- The matrices of the `R_α ∘ ϖ_α`. -/
theorem cut : PolyMat (Γ.all 𝒜) fun p => (found (R p.1)).cut (EN (k p.1)) p.2.1 :=
  (h.map.ratCast (en_one hk).weaken).mul (proj.intCast (en_one hk).weaken)

/-- Lemma D.1 (a) (iv), (b): the `ι_α` and the `R_α ∘ ϖ_α` for `α = e j`. -/
theorem over {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] {e : ∀ i, J i → 𝒜 i} (hJ : Idx Γ J)
    (member : (Γ.all J).Le (Γ.all 𝒜) fun p => ⟨p.1, e p.1 p.2.1, trivial⟩) :
    Poly Γ fun i j => ((found (R i)).lift (EN (k i)) (e i j), (found (R i)).cut (EN (k i)) (e i j)) :=
  hJ.lam (((h.lift hk).mk (h.cut hk proj).poly).le member)

variable [∀ i, Enc.Injective (𝒜 i)]

/-- Lemma D.1 (a) (iv), (b) (i): the maps `ι_α` and `ϑ_α` of 21.9 (a). -/
theorem maps_all (over : Poly Γ fun i α => ((found (R i)).lift (EN (k i)) α, (found (R i)).cut (EN (k i)) α)) :
    Poly Γ fun i α => ((found (R i)).lift (EN (k i)) α, theta ((found (R i)).cut (EN (k i)) α)) :=
  have cut := { h.cut hk proj with poly := over.member.snd }
  h.idx.lam (over.member.fst.mk (cut.theta h.base.sst.weaken))

variable (comp : PolyMat (Γ.all 𝒜) fun p => Square.compMat (R p.1 p.2.1))
include comp

/-- Lemma D.1 (b) (ii): the maps `ι_α`, `ϑ_α` and `F ↦ [F]_α` of 21.9 (b). -/
theorem pieces {P : ∀ i, 𝒜 i → Prop} (hP : Idx Γ fun i => {α // P i α})
    (over : Poly Γ fun i (α : {α // P i α}) => ((found (R i)).lift (EN (k i)) α.1, (found (R i)).cut (EN (k i)) α.1)) :
    Poly Γ fun i (α : {α // P i α}) => Piece.mk ((found (R i)).lift (EN (k i)) α.1)
      (thetaSym ((found (R i)).cut (EN (k i)) α.1)) ((compMat (R i α.1)).map Rat.cast) :=
  have hα : Poly (Γ.all fun i => {α // P i α}) fun p => p.2.1.1 := var
  have member : (Γ.all fun i => {α // P i α}).Le (Γ.all 𝒜) fun p => ⟨p.1, p.2.1.1, trivial⟩ :=
    Ctx.Le.refl.ext.cut hα fun _ => trivial
  have cut := { (h.cut hk proj).le member with poly := over.member.snd }
  have comp := (comp.ratCast (en_one hk).weaken).poly.le member
  hP.lam (over.member.fst.mk ((cut.thetaSym h.base.sst.weaken).mk comp))

omit proj

/-- The data of 21.9 (a), from the `L_λ(α)` and the maps. -/
theorem filteredAll_of
    (maps : Poly Γ fun i α => ((found (R i)).lift (EN (k i)) α, theta ((found (R i)).cut (EN (k i)) α)))
    (lattices : Poly Γ fun i α => (U i).weyl (lam i α)) :
    Poly Γ fun i => filteredAll (U i) (R i) (Maps.varpi (R i) (EN (k i))) (ε i) :=
  have normed : Poly Γ fun i α => (U i).weylN (lam i α) :=
    lattices.share fun table => h.idx.weaken.lam (table.weaken.app var)
  Filtered.poly_of normed (h.idx.lam maps.member.fst) (h.idx.lam maps.member.snd)
    (h.idx.lam (comp.ratCast (en_one hk).weaken).poly)

omit h hk comp in
/-- The same for 21.9 (b). -/
theorem _root_.QL.Poly.filteredSym_of {P : ∀ i, 𝒜 i → Prop} (hP : Idx Γ fun i => {α // P i α})
    (pieces : Poly Γ fun i (α : {α // P i α}) => Piece.mk ((found (R i)).lift (EN (k i)) α.1)
      (thetaSym ((found (R i)).cut (EN (k i)) α.1)) ((compMat (R i α.1)).map Rat.cast))
    (lattices : Poly Γ fun i (α : {α // P i α}) => (U i).weyl (lam i α)) :
    Poly Γ fun i => filteredSym (U i) (R i) (Maps.varpi (R i) (EN (k i))) (ε i) (P i) := by
  let Δ := Γ.all fun i => {α // P i α}
  have normed : Poly Δ fun p => (U p.1).weylN (lam p.1 p.2.1) := lattices.weaken.app var
  have parts : Poly Δ fun p => ((found (R p.1)).lift (EN (k p.1)) p.2.1.1,
      thetaSym ((found (R p.1)).cut (EN (k p.1)) p.2.1.1),
      (compMat (R p.1 p.2.1.1)).map (Rat.cast : ℚ → EN (k p.1))) := pieces.member
  exact Filtered.poly_of (hP.lam normed) (hP.lam parts.fst) (hP.lam parts.snd.fst) (hP.lam parts.snd.snd)

end Maps.Family

end

/-! ## The objects -/

variable {Γ : Ctx} {k δ g j m : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))}
  {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}

derive_poly QL.eStar

namespace Poly

derive_poly cLow

variable {α : ∀ i, Shape (δ i)} (hg' : Poly Γ g) (hm : Poly Γ m) (hα : Poly Γ α) (h : PBd Γ fun i => (α i).cols)
include hg' hm hα h

@[poly] theorem epsSq : Poly Γ fun i => epsSq (δ i) (g i) (m i) (α i) := by
  have rank := PolyU.shape_rank hα
  have size : PolyU Γ fun i => (α i).size := .of_bd hα.shape_size ((rank.bd.mul h).of_le fun i => by
    simpa [Shape.size] using Finset.sum_le_card_nsmul .univ (α i) _ fun a _ => (α i).le_cols a)
  poly [Square.epsSq, bE]

@[poly] theorem epsNear : Poly Γ fun i => epsNear (δ i) (g i) (m i) (α i) := nearSqrt.poly (epsSq hg' hm hα h)

end Poly

open Weyl in
/-- Lemma D.1 (b) (iii), by Step 3: `ψ_0(ξ^(2j)) = (∧^g h)(ξ, ξ)^j` (`psi₀_ssVal`) at the `w_k`. -/
theorem Poly.psi₀ (h : Flagged Γ fun i => (2 * j i) • ω (δ i) (g i)) (h1 : Poly Γ fun i => (1 : EN (k i)))
    (hg' : Poly Γ g) (hj : PolyU Γ j) (hT : Poly Γ fun i => (U i).T) :
    Poly Γ fun i => (Square.calculus (U i) (hg i) (j i)).psi₀ := by
  have rank := h.bd_rank.of_le fun i => (hg i).2.le
  have order : Idx Γ fun i => Fin (g i) :=
    .fin (.of_bd hg' rank) rank (h.bd_rank_sq.of_le fun i => Nat.mul_le_mul (hg i).2.le (hg i).2.le)
  let Δ := Γ.all fun i => SST ((2 * j i) • ω (δ i) (g i))
  have hγ : PolyMat Δ fun p => gam _ (EN (k p.1)) p.2.1 := h.weaken.gam h1.weaken var
  have form : PolyMat Δ fun p => (U p.1).T := (PolyMat.self h1 h.fin h.fin hT).weaken
  have gram : PolyMat Δ fun p => (gam _ (EN (k p.1)) p.2.1)ᵀ * (U p.1).T * gam _ (EN (k p.1)) p.2.1 :=
    { (hγ.transpose.mul form).mul hγ with
      poly := hγ.poly.share fun kept =>
        have hγ := { hγ.weaken with poly := kept }
        ((hγ.transpose.mul form.weaken).mul hγ).poly }
  have block : PolyMat Δ fun p => ((gam _ (EN (k p.1)) p.2.1)ᵀ * (U p.1).T * gam _ (EN (k p.1)) p.2.1).submatrix
      (Fin.castLE (hg p.1).2.le) (Fin.castLE (hg p.1).2.le) :=
    gram.submatrix order.weaken order.weaken var.fin_castLE var.fin_castLE
  refine h.functional h1 ((block.det_pow hj.weaken).congr fun p => ?_)
  rw [psi₀_ssVal, wedge_col_castLE, factor_eq_det]

/-- The sum of some members of a family of matrices. -/
private theorem PolyMat.finset_sum {I J : Γ.ι → Type} [∀ i, Fintype (I i)] [∀ i, Enumeration (I i)] [∀ i, Enc (I i)]
    [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] {s : ∀ i, Finset (I i)}
    {A : ∀ i, I i → Matrix (J i) (J i) ℚ} (hI : Idx Γ I) (hJ : Idx Γ J) (hs : Poly Γ s)
    (h : PolyMat (Γ.all I) fun p => A p.1 p.2.1) : PolyMat Γ fun i => ∑ α ∈ s i, A i α := by
  obtain ⟨_, bound, height⟩ := LowOn.sum (PolyMat.lowOn (L := fun i _ => J i) (A := A) hI h) hI.card_bd
  exact .of (.const 1) hJ hJ ⟨_, bound,
    fun i => (height i).mono fun _ ⟨a, b, e⟩ => ⟨_, _, fun α _ => ⟨α, a, b, rfl⟩, e.trans (Matrix.sum_apply ..)⟩⟩
    (.matrix_sum (.const 1) hJ.enum hJ.enum hs h.poly.ofAll)

/-- `𝒜_m⁺` is a part of `𝒜_m`. -/
theorem Ctx.Le.even : (Γ.all fun i => AlphaEven (hg i) (m i)).Le (Γ.all fun i => Alpha (hg i) (m i))
    fun p => ⟨p.1, p.2.1.1, trivial⟩ :=
  Ctx.Le.refl.ext.cut (Poly.var (α := fun i => AlphaEven (hg i) (m i))).val fun _ => trivial

open Poly in
/-- Lemma D.1 (b) (ii): the matrix of `pr_*`, from those of the `R_α` and of the `F ↦ [F]_α`. -/
theorem Maps.Family.projLowMat (family : Family Γ fun i => Alpha.R (hg := hg i) (m := m i)) (hδ : PolyU Γ δ)
    (hg' : Poly Γ g) (even : Idx Γ fun i => AlphaEven (hg i) (m i))
    (comp : PolyMat (Γ.all fun i => Alpha (hg i) (m i)) fun p => compMat p.2.1.R) :
    PolyMat Γ fun i => projLowMat (hg i) (m i) := by
  let Δ := Γ.all fun i => AlphaEven (hg i) (m i)
  have hα : Poly Δ fun p => p.2.1.1 := var
  have term := (comp.le .even).mul (family.map.le .even)
  have small : Poly Δ fun p => p.2.1.1.size < eStar (QL.tg (δ p.1) (g p.1)) :=
    hα.alpha_size.nat_lt (by poly)
  have low := finset_filter (P := fun i (α : AlphaEven (hg i) (m i)) => α.1.size < eStar (QL.tg (δ i) (g i)))
    (finset_univ even.enum) small.ofAll
  exact .finset_sum (A := fun i (α : AlphaEven (hg i) (m i)) => compMat α.1.R * ssMap α.1.R) even
    (family.base.sst.prod family.base.sst) low (term.congr fun _ => rfl)

open Poly in
/-- Lemma D.1 (b) (i), Step 3, as a text. -/
theorem Computed.alphaText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hm : PolyU Γ m) (hX : PBd Γ fun i => room (δ i) (2 * m i)) :
    Computed Γ ans (fun i => alphaText (hg i) (m i)) fun _ => found Alpha.R := by
  have family := Family.alpha (hg := hg) hδ hg' hm hX
  refine ⟨?_, fun i => plain_alphaText (hg i) _⟩
  kept shapes := step (family.idx.lam family.shape.shape)
  replace family := family.listed shapes
  kept F := flagText .unit family.base.unit
  replace F := family.base.readOne F
  kept G := flagText family.idx family.shape
  replace G := family.shape.read G
  replace family := family.relist family.idx F.toFlags G.toFlags
  kept R := chartText family.idx G F hg' (fun _ => (hg _).2.le) var.alpha_sh
    (hm.bd.weaken.of_le fun p => p.2.1.cols_le) fun _ α _ => eq_ssVec_R_iff α
  exact (foundText (family.read R) (fun _ => decompHyp (hg _) _) F G).feas

/-- The numbers `ε_α`, `α ∈ 𝒜_m`. -/
private theorem Poly.eps_all (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hm : PolyU Γ m) (pos : ∀ i, 1 ≤ m i)
    (index : Idx Γ fun i => Alpha (hg i) (m i)) :
    Poly Γ fun i (α : Alpha (hg i) (m i)) => Square.epsNear (δ i) (g i) (m i) α.sh :=
  have hα : Poly (Γ.all fun i => Alpha (hg i) (m i)) fun p => p.2.1 := var
  index.lam ((epsNear hg'.weaken hm.toPoly.weaken hα.alpha_sh (hm.bd.weaken.of_le fun p => p.2.1.cols_le)).resize_small
    (.near (by poly [PBdR.log_epsBound, Alpha.mem])) fun p => isEps_epsNear
      (by have := (hg p.1).1; have := (hg p.1).2; omega) (pos p.1) _ p.2.1.mem)

open Poly in
/-- Lemma D.1 (b): the `ε_α`, and (ii) without `ι_0`, as a text. -/
theorem Computed.piecesText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    (hk : PolyU Γ fun i => 2 ^ k i) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hm : PolyU Γ m) (pos : ∀ i, 1 ≤ m i)
    (d : Kept Γ fun i => Alpha.R (hg := hg i) (m := m i))
    (over : Poly Γ fun i (α : AlphaEven (hg i) (m i)) =>
      ((found Alpha.R).lift (EN (k i)) α.1, (found Alpha.R).cut (EN (k i)) α.1)) :
    Computed Γ ans (fun i => (found (Alpha.R (hg := hg i) (m := m i))).piecesText fun α =>
      ((found Alpha.R).lift (EN (k i)) α.1, (found Alpha.R).cut (EN (k i)) α.1)) fun i =>
      (fun α => Square.epsNear (δ i) (g i) (m i) α.sh, fun α => .mk ((found Alpha.R).lift (EN (k i)) α.1)
        (thetaSym ((found Alpha.R).cut (EN (k i)) α.1)) ((compMat α.1.R).map Rat.cast), projLowMat (hg i) (m i)) := by
  have even := d.idx.evenPart.indexing over
  refine ⟨?_, fun i => plain_piecesText _⟩
  kept ε := step (eps_all hδ hg' hm pos d.idx)
  kept f := step (d.pieces hk d.proj d.comp even over)
  kept π := step (d.projLowMat hδ hg' even d.comp).poly
  exact .pure (ε.mk (f.mk π))

variable (hk : PolyU Γ fun i => 2 ^ k i) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
  (hX : PBd Γ fun i => room (δ i) (2 * (2 * j i)))
include hk hδ hg' hj hX

/-- The map `ι_0`, from the matrix of `R'_∅`. -/
theorem Poly.iota0 (full : Flags Γ fun i => (2 * j i) • ω (δ i) (g i)) (half : Flags Γ fun i => j i • ω (δ i) (g i))
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)) (map : Poly Γ fun i => ssMap (projSq (δ i) (g i) (j i))) :
    Poly Γ fun i => iota0 (EN (k i)) (δ i) (g i) (j i) :=
  have bound := PolyMat.self (const 1) full.sst (half.sst.prod half.sst)
    (ssMap_projSq hδ hg' hj (hX.of_le fun _ => room_mono _ (by omega)) hg)
  have map : PolyMat Γ fun i => ssMap (projSq (δ i) (g i) (j i)) := { bound with poly := map }
  (map.ratCast (en_one hk)).formOf half.sst

/-- The objects of 21.12 for `m = 2 j` from the maps, numbers and lattices of D.1 (b). -/
private theorem Poly.calculus_of (family : Family Γ fun i => Alpha.R (hg := hg i) (m := 2 * j i))
    (maps : Poly Γ fun i (α : AlphaEven (hg i) (2 * j i)) => Piece.mk ((found Alpha.R).lift (EN (k i)) α.1)
      (thetaSym ((found Alpha.R).cut (EN (k i)) α.1)) ((compMat α.1.R).map Rat.cast))
    (low : PolyMat Γ fun i => projLowMat (hg i) (2 * j i))
    (eps : Poly Γ fun i (α : Alpha (hg i) (2 * j i)) => Square.epsNear (δ i) (g i) (2 * j i) α.sh)
    (lift : Poly Γ fun i => Square.iota0 (EN (k i)) (δ i) (g i) (j i))
    (points : Poly Γ fun i => of fun p q => ssVal (j i • ω (δ i) (g i)) (Weyl.gam ((2 * j i) • ω (δ i) (g i)) ℚ q) p)
    (inv : Poly Γ fun i => (Weyl.flagY ((2 * j i) • ω (δ i) (g i)))⁻¹)
    (psi : Poly Γ fun i => (calculus (U i) (hg i) (j i)).psi₀)
    (full : Poly Γ fun i => (U i).weyl ((2 * j i) • ω (δ i) (g i)))
    (half : Poly Γ fun i => (U i).weyl (j i • ω (δ i) (g i)))
    (pieces : Poly Γ fun i (α : AlphaEven (hg i) (2 * j i)) => (U i).weyl α.1.nu) :
    Poly Γ fun i => calculus (U i) (hg i) (j i) := by
  have h1 := en_one hk
  have even := (Idx.alphaEven (hg := hg) hδ hg' (un_mul (const _) hj) hX).indexing maps
  have hα : Poly (Γ.all fun i => AlphaEven (hg i) (2 * j i)) fun p => p.2.1.1 := var
  exact Descent.Calculus.poly_of full half (filteredSym_of even maps pieces)
    (even.lam hα.alpha_size) (even.lam (eps.weaken.app hα))
    (even.lam ((family.map.le .even).ratCast h1.weaken).poly)
    ((points.matrix_map (φ := fun _ => Rat.cast) (h1.weaken.field_ratCast var)).congr fun _ => by
      simp only [calculus, Weyl.point_eq])
    ((inv.matrix_map (φ := fun _ => Rat.cast) (h1.weaken.field_ratCast var)).congr fun _ => by
      simp only [calculus, Weyl.point_eq]; rfl)
    lift (tg.poly hδ.toPoly hg') (cLow.poly hδ) psi (low.ratCast h1).poly

open Poly in
/-- Proof of D.1, Step 3, last sentence: `ι_0` and `ψ_0`. -/
theorem Computed.evenText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    (hU : Poly Γ U) (F : Flagged Γ fun i => (2 * j i) • ω (δ i) (g i)) (F' : Flagged Γ fun i => j i • ω (δ i) (g i)) :
    Computed Γ ans (fun i => evenText (U i) (hg i) (Weyl.flag _) (Weyl.flag _))
      fun i => (Square.iota0 (EN (k i)) (δ i) (g i) (j i), (calculus (U i) (hg i) (j i)).psi₀) := by
  refine ⟨?_, fun i => plain_evenText _ (hg i)⟩
  kept R₀ := chartText .unit F.weaken F' hg' (fun _ => (hg _).2.le) (shape_zero hδ.weaken)
    ((PBd.const 0).of_le fun _ => cols_zero.le) fun _ _ => isChart_projSq (hg _) _
  kept ι₀ := step (iota0 hk hδ hg' hj hX F.toFlags F'.toFlags hg (R₀.app (const ())))
  kept ψ := step (psi₀ F (en_one hk) hg' hj hU.tl) fun _ => psi₀_flag (hg _) _
  exact .pure (ι₀.mk ψ)

open Poly in
/-- Lemma D.1 (b) (ii), (iii) for `m = 2 j`, as a text. -/
theorem Computed.calculusText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    (hU : Poly Γ U) (pos : ∀ i, 0 < j i) :
    Computed Γ ans (fun i => calculusText (U i) (hg i) (j i)) fun i => calculus (U i) (hg i) (j i) := by
  have hm : PolyU Γ fun i => 2 * j i := un_mul (const _) hj
  have half : Flags Γ fun i => j i • ω (δ i) (g i) := .power hδ hg' hj.toPoly hX fun _ => by omega
  refine ⟨?_, fun i => plain_calculusText _ (hg i)⟩
  kept d := alphaText hδ hg' hm hX
  replace d := (Family.alpha hδ hg' hm hX).known (fun _ => decompHyp (hg _) _) d
  kept over := step (d.over hk d.proj d.idx.evenPart .even)
  kept p := piecesText hk hδ hg' hm (fun i => Nat.mul_pos two_pos (pos i)) d over
  have even := d.idx.evenPart.indexing p.snd.fst
  have low := { d.projLowMat hδ hg' even d.comp with poly := p.snd.snd }
  kept F' := flagText .unit half.unit
  replace F' := half.readOne F'
  -- `ι_0` and `ψ_0`; the vectors `γ_k 𝗉_(j ω_g)`
  kept e := evenText hk hδ hg' hj hX hU d.F F'
  kept x := step (d.F.points F'.toFlags).poly
  -- the lattices
  kept L := weylText .unit d.F.weaken hk half.fin hU
  kept L' := weylText .unit F'.weaken hk half.fin hU
  kept M := weylText even (d.G.le .even) hk half.fin hU
  simp only [LatData.weylN_withData]
  exact (step (calculus_of hk hδ hg' hj hX d.toFamily p.snd.fst low p.fst e.fst x d.F.inv.poly e.snd
    (L.app (const ())) (L'.app (const ())) M) fun _ => by simp only [calculus, Weyl.point_eq]; rfl).feas

end QL
