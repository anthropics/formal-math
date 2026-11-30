/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.ZModule.Size
import QL.P01.Data.PseudoText
import QL.P01.Data.Input.Place
import QL.P01.Data.Low
public import QL.P01.Data.Input.ZGiven
public import QL.P01.Data.Input.Euclid
import QL.Poly.Tactic.Enc.Derive
import QL.Poly.Tactic.Reuse.Keep
import QL.P01.Data.Poly.Form
public import QL.Text.Alg.Course.Plain
import QL.P01.Data.Input.Entries

/-! # Polynomial time: the pseudo-basis of a lattice that is given by a `ℤ`-basis (Lemma C.3 (b), Lemma 15.7) -/

public section

namespace QL

open NumberField Matrix Module

attribute [fields] instEncZGiven

/-- `C_j(T)` is a block of `B^j + B^(-j)` for the companion matrix `B` of `y² - T y + 1`. -/
private theorem aeval_eq_toBlocks {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℚ) (j : ℕ) :
    Polynomial.aeval T (Polynomial.Chebyshev.C ℤ j) =
      toBlocks₁₁ (fromBlocks T (-1) 1 0 ^ j + fromBlocks 0 1 (-1) T ^ j : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ) := by
  rw [← aeval_chebyshevC (R := ℤ) (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]), fromBlocks_add]
  simp only [Polynomial.aeval_eq_sum_range, add_zero, zero_add, neg_add_cancel, add_neg_cancel, fromBlocks_diagonal_pow]
  ext a b
  simp [toBlocks₁₁, Matrix.sum_apply, -zsmul_eq_mul]

theorem ZGiven.Valid.plain_text {r k δ : ℕ} {q : ZGiven r} (h : q.Valid k) (rank : r / 2 ^ k = δ) {S : Interface} :
    (q.text k rank : Alg S _).Plain (h.encoded rank) := by
  subst rank
  exact .step_bind <| .step_bind <| .step_bind <| (plain_dataText h.lat h.over).bind .pure

theorem Given.Valid.plain_overText {r n k : ℕ} {q : Given r} (h : q.Valid n k) {S : Interface} :
    (q.overText n : Alg S _).Plain (h.overO, (q.toZ n).coordMat (halfLog n), q.overBasis n) :=
  .step_bind (h.toZ.plain_text rfl)

namespace Poly

section

variable {Γ : Ctx} {k r : Γ.ι → ℕ} {q : ∀ i, ZGiven (r i)}

@[poly] theorem zgiven_mk {G T : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hG : Poly Γ G) (hT : Poly Γ T) :
    Poly Γ fun i => ZGiven.mk (G i) (T i) := hG.mk hT

private theorem thetaMat {j : Γ.ι → ℕ} (hr : PolyEnum Γ fun i => Fin (r i)) (hq : Poly Γ q) (hj : PolyU Γ j) :
    Poly Γ fun i => (q i).thetaMat (j i) := by
  have hT := ZGiven.poly_T hq
  have h1 := matrix_one (R := fun _ => ℚ) (const 1) hr
  have h0 := matrix_zero (α := fun _ => ℚ) hr hr (const 0)
  exact ite' (hj.toPoly.eq (const 0))
    h1 ((toBlocks₁₁ hr hr ((matrix_pow (const 1) (fromBlocks hT h1.matrix_neg h1 h0) hj).matrix_add
    (matrix_pow (const 1) (fromBlocks h0 h1 h1.matrix_neg hT) hj))).congr fun i => (aeval_eq_toBlocks (q i).T _).symm)

/-- For a lattice of positive rank, `N` is computed from the matrix of `θ_1`. -/
theorem un_of_zgiven (hq : Poly Γ q) (e : ∀ i, (q i).Valid (k i)) (hr : ∀ i, 0 < r i) : PolyU Γ fun i => 2 ^ k i :=
  have h i : Nat.find ⟨_, ((e i).isLeast_degree (hr i)).1⟩ = 2 ^ k i :=
    (Nat.isLeast_find _).unique ((e i).isLeast_degree (hr i))
  have hR := (ZGiven.poly_T hq).enum_of_matrix
  (un_natFind (T := fun i j => (q i).thetaMat j = 0) (hR.un.bd.of_le fun i => (h i).trans_le <| by
      by_contra hN
      exact absurd (e i).le_mul (by simp [Nat.div_eq_of_lt (not_le.1 hN), (hr i).ne']))
    ((thetaMat hR.weaken hq.weaken var).eq (matrix_zero (α := fun _ => ℚ) hR hR (const 0)).weaken)).congr fun i =>
      congrArg UnaryNumber.mk (h i)

/-- The indices of a pseudo-basis, for the rank `r` over `ℤ`. -/
theorem enum_div {Γ : Ctx} {k r : Γ.ι → ℕ} (hk : PolyU Γ fun i => 2 ^ k i)
    (hr : PolyEnum Γ fun i => Fin (r i)) : PolyEnum Γ fun i => Fin (r i / 2 ^ k i) :=
  (PolyEnum.fin (hr.un.un_div hk.toPoly)).resize (hr.leafCount.of_le fun _ =>
    leafCount_finRange_mono (Nat.div_le_self ..))

/-- The data of a lattice, with bounds of their own for the ranks and for the height of the matrix of `θ_1`. -/
structure ZFrame (Γ : Ctx) (k : Γ.ι → ℕ) {r : Γ.ι → ℕ} (q : ∀ i, ZGiven (r i)) : Prop where
  degree : PolyU Γ fun i => 2 ^ k i
  rank : PolyEnum Γ fun i => Fin (r i)
  overRank : PolyEnum Γ fun i => Fin (r i / 2 ^ k i)
  data : Poly Γ q
  height : Low Γ fun i => (q i).T
  valid : ∀ i, (q i).Valid (k i)

namespace ZFrame

theorem of_poly (hk : PolyU Γ fun i => 2 ^ k i) (hq : Poly Γ q) (e : ∀ i, (q i).Valid (k i)) : ZFrame Γ k q :=
  have hr := (ZGiven.poly_T hq).enum_of_matrix
  ⟨hk, hr, enum_div hk hr, hq, .of_poly (ZGiven.poly_T hq), e⟩

variable (h : ZFrame Γ k q)
include h

local_rules [weaken] ZFrame

/-- The matrices of `θ_0, …, θ_N` have a common height: for `j ≠ 0` an entry is the sum of an entry of `B^j` and one of
`B^(-j)`, for the companion matrix `B` (`aeval_eq_toBlocks`). -/
private theorem exists_ht : ∃ m, PBd Γ m ∧ ∀ i, HtOn (m i) fun x => ∃ j ≤ 2 ^ k i, ∃ a b, x = (q i).thetaMat j a b := by
  have neg : Low Γ fun i => (-1 : Matrix (Fin (r i)) (Fin (r i)) ℚ) := ⟨_, .const 0, fun _ => Ht.one.neg⟩
  obtain ⟨_, _, up⟩ := h.height.fromBlocks neg .one .zero
  obtain ⟨_, _, down⟩ := Low.zero.fromBlocks .one neg h.height
  have order : PBd Γ fun i => Fintype.card (Fin (r i) ⊕ Fin (r i)) := (h.rank.un.bd.add h.rank.un.bd).of_le (by simp)
  have powers {i m} {B : Matrix (Fin (r i) ⊕ Fin (r i)) _ ℚ} (hB : Ht m B) :
      HtOn _ fun x => ∃ j ≤ 2 ^ k i, ∃ u v, x = (B ^ j) u v := (hB.matrix_prod (2 ^ k i)).mono fun _ ⟨j, hj, u, v, e⟩ =>
    ⟨.replicate j B, by simpa, fun _ hA a b => ⟨a, b, by rw [List.eq_of_mem_replicate hA]⟩, u, v, by simpa using e⟩
  refine ⟨_, by poly, fun i => (((powers (up i)).union (powers (down i))).sum 1).or_one_or_zero.mono ?_⟩
  rintro _ ⟨j, hj, a, b, rfl⟩
  let entry (B : Matrix (Fin (r i) ⊕ Fin (r i)) (Fin (r i) ⊕ Fin (r i)) ℚ) := (B ^ j) (.inl a) (.inl b)
  have sum : Polynomial.aeval (q i).T (Polynomial.Chebyshev.C ℤ j) a b =
      [entry (.fromBlocks (q i).T (-1) 1 0), entry (.fromBlocks 0 1 (-1) (q i).T)].sum := by
    simp [aeval_eq_toBlocks, Matrix.toBlocks₁₁, entry]
  refine ⟨_, ⟨_, le_rfl, List.forall_mem_cons.2 ⟨.inl ⟨j, hj, _, _, rfl⟩,
    List.forall_mem_singleton.2 (.inr ⟨j, hj, _, _, rfl⟩)⟩, sum⟩, ?_⟩
  rw [ZGiven.thetaMat]
  split
  exacts [.inr (by rw [one_apply]; split <;> simp), .inl rfl]

private theorem theta {j : ∀ i, Fin (2 ^ k i)} (hj : Poly Γ j) : Poly Γ fun i => (q i).thetaMat (j i) :=
  have ⟨_, hm, height⟩ := h.exists_ht
  resize_ht (const 1) h.rank h.rank hm (fun i => (height i).ht fun a b => ⟨_, (j i).2.le, a, b, rfl⟩)
    (by poly [thetaMat])

private theorem thetas : Poly Γ fun i (j : Fin (2 ^ k i)) => (q i).thetaMat j :=
  h.data.share fun data => lam (.fin h.degree.weaken) (theta (weaken { h.weaken with data }) var)

private theorem columns : PolyEnum Γ fun i => Fin (r i / 2 ^ k i) × Fin (2 ^ k i) := by poly

private theorem kept (thetas : Poly Γ fun i (j : Fin (2 ^ k i)) => (q i).thetaMat j) :
    Poly Γ fun i => (q i).kept (k i) := by
  have hr := h.rank
  have pairs := (PolyEnum.fin h.degree).prod hr
  have hv : Poly (Γ.all fun i => Fin (r i)) fun x (p : Fin (2 ^ k x.1) × Fin (r x.1)) =>
      if p.2 < x.2.1 then ((q x.1).thetaMat p.1).col p.2 else 0 :=
    lam pairs.weaken (ite' (var.snd.fin_lt var.weaken) ((thetas.weaken.weaken.app var.fst).col var.snd)
      (pi_zero hr.weaken⁺ (const 0)))
  refine finset_of_mem hr ((sub_mem (const 1) (pi_single hr.weaken var (const 1) (const 0))
    (span_range (const 1) hr.weaken hv)).not.congr fun _ => ?_)
  simp [ZGiven.kept]

private theorem keptIdx (thetas : Poly Γ fun i (j : Fin (2 ^ k i)) => (q i).thetaMat j) :
    Poly Γ fun i => (q i).keptIdx (k i) :=
  have sorted : Poly Γ fun i => ((q i).kept (k i)).sort (· ≤ ·) :=
    (h.kept thetas).finset_sort (var.fst.fin_le var.snd)
  have chosen : Poly Γ fun i => (q i).keptIdx (k i) := sorted.share fun sorted =>
    lam h.overRank.weaken (sorted.weaken.list_getD var.fin_val var.fin_castLE)
  chosen.resize_small (.pi h.overRank h.rank.small) fun _ _ => trivial

private theorem low_coordMat : Low Γ fun i => (q i).coordMat (k i) :=
  h.exists_ht.imp fun _ h => ⟨h.1, fun i => (h.2 i).ht fun a p => ⟨_, p.2.2.le, a, _, rfl⟩⟩

private theorem coordMat : Poly Γ fun i => (q i).coordMat (k i) :=
  have ⟨_, hm, height⟩ := h.low_coordMat
  resize_ht (const 1) h.rank h.columns hm height <| h.thetas.share fun thetas =>
    (h.weaken.keptIdx thetas).share fun chosen => matrix_ext h.rank.weaken⁺ h.columns.weaken⁺
      ((thetas.weaken.weaken.app var.snd.snd).mapp var.fst (chosen.weaken.app var.snd.fst))

private theorem low_pinv : Low Γ fun i => QL.pinv ((q i).coordMat (k i)) := by
  have rows := h.rank.card_bd
  have cols : PBd Γ fun i => Fintype.card (Fin (r i / 2 ^ k i) × Fin (2 ^ k i)) :=
    h.rank.un.bd.of_le fun i => by simpa using Nat.div_mul_le_self ..
  have C := h.low_coordMat
  have kernel i : LinearMap.ker ((q i).coordMat (k i)).mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot.2 (h.valid i).coordMat_injective
  simpa only [QL.pinv, kernel, projOf_bot, add_zero] using ((C.transpose.mul C rows).inv cols).mul C.transpose cols

/-- The coordinates of the images of the unit vectors are the entries of the inverse of the matrix of coordinates. -/
private theorem exists_ht_units :
    ∃ m, PBd Γ m ∧ ∀ i, Ht (m i) (of fun j => (q i).toE (k i) (Pi.single j 1)) := by
  obtain ⟨m, hm, height⟩ := h.low_pinv
  have coords i : CoordHt (m i) {x : EN (k i) | ∃ j a, x = (q i).toE (k i) (Pi.single j 1) a} :=
    HtOn.mono (height i) fun _ ⟨_, ⟨j, a, e⟩, l, e'⟩ => ⟨(a, l), j, by simp [e', e, CoordMat.toE, qcoord_eq_coord]⟩
  exact ⟨_, h.degree.bd.add hm, fun i => (coords i).htOn⟩

private theorem toE (inverse : Poly Γ fun i => QL.pinv ((q i).coordMat (k i))) {w : ∀ i, Fin (r i) → ℚ}
    (hw : Poly Γ w) : Poly Γ fun i => (q i).toE (k i) (w i) :=
  (mulVec (.const 1) inverse hw).share fun image => lam h.overRank.weaken
    (en_ofCoord (lam (.fin h.degree.weaken⁺) (image.weaken.weaken.app (var.weaken.mk var))))

section

variable (hC : Poly Γ fun i => (q i).coordMat (k i))
include hC

private theorem units : Poly Γ fun i j => (q i).toE (k i) (Pi.single j 1) :=
  have ⟨_, hm, height⟩ := h.exists_ht_units
  have ⟨_, hm', low⟩ := h.low_pinv
  have inverse := resize_ht (const 1) h.columns h.rank hm' low (pinv (const 1) h.columns hC)
  resize_ht (.en_one h.degree) h.rank h.overRank hm height <| inverse.share fun inverse =>
    lam h.rank.weaken (h.weaken.weaken.toE inverse.weaken (by poly))

private theorem mod : Poly Γ fun i => (q i).mod (k i) :=
  have ⟨_, hm, height⟩ := h.exists_ht_units
  mod_span_of_ht h.degree h.overRank (h.units hC) h.rank.enumCard.bd hm height

private theorem traces : Poly Γ fun i => ((q i).coordMat (k i))ᵀ * (q i).G :=
  have hG := ZGiven.poly_G h.data
  have ⟨_, hm, height⟩ := h.low_coordMat.transpose.mul (.of_poly hG) h.rank.card_bd
  resize_ht (const 1) h.columns h.rank hm height (matrix_mul (.const 1) h.rank (transpose h.columns hC) hG)

private theorem entry (traces : Poly Γ fun i => ((q i).coordMat (k i))ᵀ * (q i).G)
    {u v : ∀ i, Fin (r i / 2 ^ k i) × Fin (2 ^ k i)} (hu : Poly Γ u) (hv : Poly Γ v) :
    Poly Γ fun i => (((q i).coordMat (k i))ᵀ * (q i).G * (q i).coordMat (k i)) (u i) (v i) :=
  have C := h.low_coordMat
  have rows := h.rank.card_bd
  have ⟨_, hm, height⟩ := (C.transpose.mul (by poly) rows).mul C rows
  resize_htOn (const 1) hm (fun i => HtOn.mono (height i) fun _ e => ⟨_, _, e⟩)
    (dotProduct (const 1) (traces.matrix_app hu) (hC.col hv))

private theorem gram : Poly Γ fun i => (q i).gram (k i) :=
  hC.share fun hC => (h.weaken.traces hC).share fun traces => matrix_ext h.overRank.weaken⁺ h.overRank.weaken⁺
    (en_ofCoord (lam (.fin h.degree.weaken⁺) (rat_div (h.weaken.weaken.weaken.weaken.entry hC.weaken.weaken.weaken
      traces.weaken.weaken (var₁.weaken.mk var) (var₂.weaken.mk fin_zero)) var.fin_val.thetaSq.rat_natCast)))

end

private theorem lattice : Poly Γ fun i => (h.valid i).data :=
  lat_data (M := fun i => (h.valid i).lat) h.degree h.overRank (h.mod h.coordMat) (h.gram h.coordMat)

/-- Lemma C.3 (b), for the text. -/
theorem text {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}
    {δ : Γ.ι → ℕ} (rank : ∀ i, r i / 2 ^ k i = δ i) : Feas Γ (pace := pace) ans fun i => (q i).text (k i) (rank i) := by
  obtain rfl := funext rank
  refine .step_share h.coordMat fun coords => .step_share (h.weaken.mod coords) fun module =>
    .step_share (h.weaken.weaken.gram coords.weaken) fun gram => .bind ?_ ?_
  · exact .dataText h.degree.weaken.weaken.weaken h.overRank.weaken.weaken.weaken (M := fun p => (h.valid p.1.1.1).lat)
      (fun p => (h.valid p.1.1.1).over) module.weaken gram
  · exact .pure (var.fst.mk (coords.weaken.weaken.weaken.mk var.snd))

end ZFrame

end

/-! ## A lattice that is given by a `ℤ`-basis of vectors over `E` -/

section

variable {Γ : Ctx} {k l r δ : Γ.ι → ℕ} {ι : Γ.ι → Type}
  [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {b : ∀ i, Fin (r i) → ι i → EN (k i)}
  (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ ι) (hr : PolyEnum Γ fun i => Fin (r i)) (hb : Poly Γ b)
include hk hι hr hb

private theorem flatCols : Poly Γ fun i => flatCols (b i) :=
  hb.share fun hb => matrix_ext (hι.prod (.fin hk)).weaken hr.weaken
    (((hb.weaken.app var₂).app var₁.fst).en_coord.app var₁.snd)

/-- The data of Lemma C.3 (b); the height of the matrix of `θ` is linear in the size of the basis. -/
theorem zframe_ofBasis [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {G : ∀ i, Matrix (ι i) (ι i) (EN (k i))}
    {θ : ∀ i, EN (k i)} (hl : PolyU Γ fun i => 2 ^ l i) (hδ : PolyEnum Γ fun i => Fin (δ i))
    (rank : ∀ i, r i / 2 ^ l i = δ i) (hG : Poly Γ G) (hθ : Poly Γ θ) (indep : ∀ i, LinearIndependent ℤ (b i))
    (valid : ∀ i, (ZGiven.ofBasis (b i) (G i) (θ i)).Valid (l i)) :
    ZFrame Γ l fun i => .ofBasis (b i) (G i) (θ i) := by
  obtain rfl := funext rank
  have rows := hι.prod (.fin hk)
  have basis := flatCols hk hι hr hb
  have images := flatCols hk hι hr (b := fun i j => θ i • b i j) (hθ.share fun hθ => lam hr.weaken
    (smul_vec hθ.weaken (hb.weaken.weaken.app var)))
  have injective i := ZGiven.flatCols_injective (indep i)
  have kernel i : LinearMap.ker (QL.flatCols (b i)).mulVecLin = ⊥ := LinearMap.ker_eq_bot.2 (injective i)
  have le i : Enumeration.card (Fin (r i)) ≤ Enumeration.card (ι i × Fin (2 ^ k i)) := by
    simpa [Enumeration.card_eq] using
      LinearMap.finrank_le_finrank_of_injective (f := (QL.flatCols (b i)).mulVecLin) (injective i)
  have inverse : Low Γ fun i => QL.pinv (QL.flatCols (b i)) := by
    simpa only [QL.pinv, kernel, projOf_bot, add_zero] using
      (Low.colGram_inv basis).mul (Low.of_poly basis).transpose hr.card_bd
  have height := inverse.mul (.of_poly images) rows.card_bd
  have ⟨_, hm, low⟩ := inverse
  have ⟨_, hm', low'⟩ := height
  have product := matrix_mul (.const 1) hr (resize_ht (const 1) hr rows hm low (pinv (const 1) hr basis)) images
  exact ⟨hl, hr, hδ, zgiven_mk (trGram hk hι hr hG hb) (resize_ht (const 1) hr hr hm' low' product), height, valid⟩

theorem pseudoCols {p : ∀ i, ZEncoded (r i) (δ i) (l i)} (hl : PolyU Γ fun i => 2 ^ l i)
    (hδ : PolyEnum Γ fun i => Fin (δ i)) (hp : Poly Γ p) : Poly Γ fun i => pseudoCols (p i) (b i) := by
  have column : Poly (Γ.all fun i => Fin (δ i)) fun x => (p x.1).2.2.col x.2.1 := hp.snd.snd.weaken.col var
  have flattened : Poly (Γ.all fun i => Fin (δ i)) fun x => flat ((p x.1).2.2.col x.2.1) := by poly [flat]
  have coordinates : Poly Γ fun i => of fun a => (p i).2.1 *ᵥ flat ((p i).2.2.col a) :=
    lam hδ (mulVec (.const 1) hp.snd.fst.weaken flattened)
  have cast := coordinates.matrix_map (φ := fun i => (Rat.cast : ℚ → EN (k i))) (en_ratCast hk.weaken var)
  refine (transpose hι (matrix_mul (.en_one hk) hι cast hb.matrix_of)).congr fun _ => ?_
  ext
  simp [QL.pseudoCols, CoordMat.fromE, mul_apply, Rat.smul_def]

end

section

variable {Γ : Ctx} {k δ : Γ.ι → ℕ} {M : ∀ i, HermitianLattice (EN (k i)) (Fin (δ i))} [∀ i, (M i).Full]
  {G : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (EN (k i))} (hk : PolyU Γ fun i => 2 ^ k i)
  (hδ : PolyEnum Γ fun i => Fin (δ i))
include hk hδ

omit hk hδ in
theorem hnfFamily (hM : Poly Γ fun i => (M i).carrierModule) : Poly Γ fun i => (M i).hnfFamily :=
  have renumbered {α : Type} [Enc α] {n m : ℕ} (e : n = m) (f : Fin m → α) : enc f = enc (f ∘ finCongr e) := by
    subst e
    rfl
  (zb hM).of_enc fun i => (renumbered (M i).zrk_full.symm _).trans
    (congrArg enc (funext fun _ => (rankBasis_of_lt _).symm))

/-- The data of a lattice of full rank in its HNF basis. -/
theorem zframe_hnf (over : ∀ i, (M i).metric.Over (G i)) (hb : Poly Γ fun i => (M i).hnfFamily) (hG : Poly Γ G) :
    ZFrame Γ k fun i => .ofBasis (M i).hnfFamily (G i) (theta (k i) 1) :=
  zframe_ofBasis hk hδ (.fin (hδ.un.un_mul hk)) hb hk hδ (fun _ => Nat.mul_div_cancel _ (Nat.two_pow_pos _)) hG
    (en_theta hk (const 1)) (fun i => ((M i).gives (over i)).indep) fun i => ((M i).gives (over i)).valid

end

variable {Γ : Ctx} {r n m : Γ.ι → ℕ} {q : ∀ i, Given (r i)} (hn : PolyU Γ n)
include hn

@[poly] theorem un_two_pow_halfLog : PolyU Γ fun i => 2 ^ halfLog (n i) :=
  .of_le (by poly [halfLog]) hn.un_succ fun _ =>
    (Nat.pow_le_pow_right two_pos (Nat.sub_le ..)).trans (Nat.pow_log_le_add_one ..)

variable (hq : Poly Γ q)
include hq

private theorem frame_toZ (e : ∀ i, (q i).Valid (n i) (m i)) :
    ZFrame Γ (fun i => halfLog (n i)) fun i => (q i).toZ (n i) := by
  have hZ := Given.poly_Z hq
  have hr := hZ.enum_of_matrix
  have height : Low Γ fun i => ((q i).toZ (n i)).T := by
    refine ((Low.of_poly hZ).add (.inv_of_poly hZ)).imp fun i _ low => ?_
    simp only [Given.toZ]
    split
    exacts [low, ht_iff.2 ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => .zero⟩]
  have ⟨_, hm, low⟩ := height
  refine ⟨hn.un_two_pow_halfLog, hr, by poly [enum_div],
    zgiven_mk (Given.poly_G hq) (resize_ht (const 1) hr hr hm low ?_), height, fun i => (e i).toZ⟩
  exact ite' ((const 2).nat_le hn.toPoly) (hZ.matrix_add (matrix_inv hZ)) (matrix_zero hr hr (const 0))

/-- The closed form of the encoding, for bounds on its size. -/
theorem overO {e : ∀ i, (q i).Valid (n i) (m i)} : Poly Γ fun i => (e i).overO := (frame_toZ hn hq e).lattice

/-- Lemma 15.7, last sentence, for the text. -/
theorem _root_.QL.Feas.overText (e : ∀ i, (q i).Valid (n i) (m i)) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} : Feas Γ (pace := pace) ans fun i => (q i).overText (n i) :=
  have h := frame_toZ hn hq e
  .step_share h.data fun data => ZFrame.text { h.weaken with data } fun _ => rfl

/-- What serves all sublattices: the inverse of the pseudo-basis and the coordinates over `E` of the basis of `Λ`. -/
theorem underData {e : ∀ i, (q i).Valid (n i) (m i)} (hC : Poly Γ fun i => ((q i).toZ (n i)).coordMat (halfLog (n i)))
    (hB : Poly Γ fun i => (q i).overBasis (n i)) : Poly Γ fun i =>
      (((q i).overBasis (n i))⁻¹, fun j => ((q i).toZ (n i)).toE (halfLog (n i)) (Pi.single j 1)) := by
  have h := frame_toZ hn hq e
  have hk := h.degree
  have hδ := h.overRank
  obtain ⟨_, basisBits, basis⟩ := Low.pbMat (M := fun i => (h.valid i).lat) hk hδ (h.mod hC).leafCount
  have inverse i := (basis i).en_inv le_rfl
  exact (resize_ht (en_one hk) hδ hδ (by poly) inverse (matrix_inv hB)).mk (h.units hC)

/-- The sublattice is computed from these data and `S`. -/
theorem under {e : ∀ i, (q i).Valid (n i) (m i)} (data : Poly Γ fun i =>
      (((q i).overBasis (n i))⁻¹, fun j => ((q i).toZ (n i)).toE (halfLog (n i)) (Pi.single j 1)))
    {S : ∀ i, Submodule (EN (halfLog (n i))) (Fin (Given.overRank (r i) (n i)) → EN (halfLog (n i)))} (hS : Poly Γ S) :
    Poly Γ fun i => (e i).under (S i) := by
  have h := frame_toZ hn hq e
  have hk := h.degree
  have hδ := h.overRank
  have h1 := en_one hk
  let A i := (1 - QL.projOf (S i)) * ((q i).overBasis (n i))⁻¹
  let g i j := A i *ᵥ ((q i).toZ (n i)).toE (halfLog (n i)) (Pi.single j 1)
  obtain ⟨_, basisBits, basis⟩ := Low.pbMat (M := fun i => (h.valid i).lat) hk hδ (h.mod h.coordMat).leafCount
  have inverse i := (basis i).en_inv le_rfl
  have product i : Ht _ (A i) := (Ht.of_leafCount (QL.projOf (S i))).one_sub.mul (inverse i)
  have hA : Poly Γ A := matrix_mul h1 hδ ((matrix_one h1 hδ).matrix_sub hS.projOf)
    (resize_ht h1 hδ hδ (by poly) inverse data.fst)
  have images : Poly Γ g := hA.share fun hA =>
    lam h.rank.weaken (mulVec h1.weaken⁺ hA.weaken (data.snd.weaken.weaken.app var))
  obtain ⟨_, digits, units⟩ := h.exists_ht_units
  have height i := (product i).coordHt_mulVec (units i)
  refine (vec_relations hk hδ h.rank h.rank.un.bd images (by poly) height).congr fun i => Submodule.ext fun z => ?_
  rw [(e i).mem_under, ← ker_one_sub_projOf (S i), LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    mulVec_mulVec, ZGiven.toE_ratV, mulVec_sum, latticePoint_apply]
  simp only [g, A, mulVec_smul]

end Poly

end QL
