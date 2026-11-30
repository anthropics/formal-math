/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Hermitian.Product.Two
import QL.P01.Data.Poly.Mod
public import QL.P01.Data.Input.Input
public import QL.P01.Data.Input.Checks
import QL.Run.Texts.Sampling
import QL.P01.Data.Input.Place
import QL.Algo.Lattice.Given.Sizes

/-! # Polynomial time: tests on forms, `τ₀`, integrality, sampling instances (Lemmas C.4 (a), (b) and C.6 (a)) -/

public section

namespace QL

open Matrix Module
open scoped MatrixOrder

private theorem lcm_univ_eq {ι : Type} [Fintype ι] [Enumeration ι] (f : ι → ℕ) :
    ((Enumeration.list : List ι).map f).foldr Nat.lcm 1 = Finset.univ.lcm f := by
  have e (l : List ι) (n : ℕ) : (l.map f).foldr Nat.lcm 1 ∣ n ↔ ∀ j ∈ l, f j ∣ n := by
    induction l <;> simp [*, Nat.lcm_dvd_iff]
  exact Nat.dvd_antisymm ((e _ _).2 fun j _ => Finset.dvd_lcm (Finset.mem_univ j))
    (Finset.lcm_dvd fun j _ => (e _ _).1 dvd_rfl j (Enumeration.complete j))

theorem ht_trGram {k m : ℕ} {ι κ : Type} [Fintype ι] [Enumeration ι] [Enc ι] (F : Matrix ι ι (EN k))
    {e : κ → ι → EN k} (he : Ht m (of e)) : Ht (m + (leafCount F + m + leafCount F) + leafCount F + 1) (trGram F e) :=
  have card := card_le_two_pow_leafCount F.row
  (HtOn.tr (he.mul_of_le ((Ht.of_leafCount F).mul_of_le he.transpose card) card)).ht fun a b => ⟨_, ⟨a, b, rfl⟩, rfl⟩

private theorem ht_trMat {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]
    (F : Matrix ι ι (EN k)) :
    Ht (1 + (leafCount F + 1 + leafCount F) + leafCount F + 1) (trMat F) :=
  ht_trGram F (htOn_theta.or_one_or_zero.ht fun p a =>
    ⟨_, ⟨p.2, rfl⟩, by rw [of_apply, thetaUnit, Pi.single_apply]; split <;> simp⟩)

/-- The functional with given values on the family `e` is a combination of `e`, by the inverse of the Gram matrix. -/
private theorem htOn_ofCoordsOn {k D : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]
    (e : Fin D → ι → EN k) (z : Fin D → ℤ) :
    HtOn (D * (2 * (2 * leafCount e + 3 * leafCount (1 : Matrix ι ι (EN k)) + 1) + D) + leafCount z + D +
      leafCount e + D)
      fun x => ∃ a, x = ofCoordsOn e z a := by
  have card : Fintype.card (Fin D) ≤ 2 ^ D := (Fintype.card_fin D).trans_le Nat.lt_two_pow_self.le
  have gram : Ht (2 * leafCount e + 3 * leafCount (1 : Matrix ι ι (EN k)) + 1) (trGram 1 e) :=
    (ht_trGram 1 (.of_leafCount (of e))).mono
      (le_of_eq (by change leafCount e + (_ + leafCount e + _) + _ + 1 = _; ring))
  have values : Ht (leafCount z) ((of fun l (_ : Unit) => z l).map ((↑) : ℤ → ℚ)) :=
    .intCast fun l _ => abs_le_of_leafCount (leafCount_apply_le z l)
  have coefficients := (Fintype.card_fin D ▸ gram.inv :).dot values card
  refine (coefficients.ratCast'.dot (Ht.of_leafCount (of e)) card).mono ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨fun j => ((trGram 1 e)⁻¹ *ᵥ fun l => (z l : ℚ)) j, (e · a),
    fun j => ⟨_, ⟨_, _, fun l => ⟨j, l, rfl⟩, fun l => ⟨l, (), rfl⟩, rfl⟩, rfl⟩, fun j => ⟨j, a, rfl⟩, ?_⟩
  simp [ofCoordsOn, dotProduct, Rat.smul_def]

namespace Poly

variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι κ : Γ.ι → Type}
  [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
  {M : ∀ i, HermitianLattice (EN (k i)) (ι i)} {U : ∀ i, LatData (EN (k i)) (ι i)}
  {F G T : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {c : ∀ i, ι i → EN (k i)} {e : ∀ i, κ i → ι i → EN (k i)}
  (hk : PolyU Γ fun i => 2 ^ k i)
include hk

/-! ## Values of a form on a family of vectors -/

section Family
variable (hι : PolyEnum Γ ι) (hκ : PolyEnum Γ κ)
include hι hκ

omit [∀ i, Enc.Injective (ι i)] in
theorem gramAt (hF : Poly Γ F) (he : Poly Γ e) : Poly Γ fun i => gramOn (F i).bilin (e i) := by
  have images : Poly Γ fun i j => F i *ᵥ e i j :=
    lam hκ (mulVec (.en_one hk.weaken) hF.weaken (he.weaken.app var))
  exact matrix_ext hκ hκ ((dotProduct (.en_one hk.weaken) (he.weaken.app var₁) (images.weaken.app var₂)).congr
    fun _ => rfl)

omit [∀ i, Enc.Injective (ι i)] in
@[poly] theorem trGram (hF : Poly Γ F) (he : Poly Γ e) : Poly Γ fun i => trGram (F i) (e i) :=
  resize_ht (const 1) hκ hκ (by poly) (fun i => ht_trGram (F i) (.of_leafCount (of (e i))))
    (((gramAt hk hι hκ hF he).matrix_map (φ := fun _ => tr) var.en_tr).congr fun _ => by rw [gramOn]; rfl)

end Family

/-- The sums `∑_j z_j θ_j / tr(θ_j²)`. -/
theorem traceDual {w : ∀ i, κ i → Fin (2 ^ k i) → ℤ} (hκ : PolyEnum Γ κ) (hw : Poly Γ w) :
    Poly Γ fun i m => ofCoord fun j => w i m j / QL.thetaSq j := by
  exact lam hκ (en_ofCoord (lam (.fin hk.weaken)
    (rat_div (rat_intCast ((hw.weaken.weaken.app var.weaken).app var)) var.fin_val.thetaSq.rat_natCast)))

variable [∀ i, DecidableEq (ι i)] (hι : PolyEnum Γ ι)
include hι

/-! ## Definiteness and `τ₀` -/

@[poly] theorem trMat (hF : Poly Γ F) : Poly Γ fun i => trMat (F i) := by
  have thetas : Poly Γ fun i (j : Fin (2 ^ k i)) => theta (k i) j := lam (.fin hk) (en_theta hk.weaken var.fin_val)
  have hp := hι.prod (.fin hk)
  exact resize_ht (const 1) hp hp (by poly) (fun i => ht_trMat (F i)) <|
    matrix_ext hp hp ((ring_mul (thetas.weaken.app var₁.snd) (ring_mul
      (hF.weaken.mapp var₁.fst var₂.fst) (thetas.weaken.app var₂.snd))).en_tr.congr fun _ => by
      simp [QL.trMat, QL.trGram, thetaUnit, mul_comm, mul_left_comm, mul_assoc])

/-- Lemma C.1 (b): the bound for the least eigenvalue of the matrix of `tr ∘ T`; `hT` bounds the sizes only. -/
theorem eigenBound (hT : Poly Γ T) (hQ : Poly Γ fun i => QL.trMat (T i)) : Poly Γ fun i =>
    (QL.trMat (T i)).det / (QL.trMat (T i)).trace ^ (Fintype.card (ι i × Fin (2 ^ k i)) - 1) :=
  have hp := hι.prod (.fin hk)
  have order : PBd Γ fun i => Fintype.card (ι i × Fin (2 ^ k i)) := (hι.card_bd.mul hk.bd).of_le fun _ => by simp
  have det := resize_htOn (const 1) (by poly) (fun i => HtOn.mono (ht_trMat (T i)).det fun _ e => ⟨(), (), e⟩)
    (det (const 1) hQ)
  have tr := resize_htOn (const 1) (by poly) (fun i => (ht_trMat (T i)).trace) (trace (const 1) hQ)
  field_div det (tr.rat_pow ((PolyU.of_bd hp.card.toPoly order).un_sub (const (UnaryNumber.mk 1))))

omit hk hι in
/-- The largest power of two that is at most `x / 2`. -/
theorem halfPow {x : Γ.ι → ℚ} (hx : Poly Γ x) : Poly Γ fun i => (2 : ℚ) ^ Int.log 2 (x i / 2) :=
  have half := field_div hx (const 2)
  rat_zpow (const 2) (rat_log (const 2) half) (.rat_log half)

@[poly] theorem tau0 (hT : Poly Γ T) : Poly Γ fun i => tau0 (T i) :=
  (trMat hk hι hT).share fun form => (eigenBound hk.weaken hι.weaken hT.weaken form).halfPow

/-! ## Sampling instances of a lattice that is given by its module -/

omit hι in
/-- The least common multiple of the denominators of the coordinates of the entries of a matrix. -/
theorem commonDen [∀ i, Fintype (κ i)] {V : ∀ i, Matrix (κ i) (κ i) (EN (k i))} (hκ : PolyEnum Γ κ) (hV : Poly Γ V) :
    Poly Γ fun i => Finset.univ.lcm fun p : (κ i × κ i) × Fin (2 ^ k i) => (coord (V i p.1.1 p.1.2) p.2).den := by
  exact (lam ((hκ.prod hκ).prod (.fin hk))
    ((hV.weaken.mapp var₁.fst var₁.snd).en_coord.app var₂).rat_den).values.nat_list_lcm.congr fun _ => lcm_univ_eq _

@[poly] theorem denScale (h : Poly Γ fun i => (M i).carrierModule) (hG : Poly Γ G) :
    Poly Γ fun i => (M i).denScale (G i) := by
  have hκ := enum_zrk hk hι h
  refine (commonDen hk hκ (gramAt hk hι hκ hG (zb h))).congr fun i => ?_
  rw [gramOn]
  exact ((isZBasis_zb (M i).finitelyGenerated).denScale_eq_lcm _).symm

section Functional

variable (hB : Poly Γ fun i => (M i).sharpBasis)
  {z : ∀ i, Fin (finrank ℤ ((QL.sharpMod (M i).carrierModule).restrictScalars ℤ)) → ℤ} (hz : Poly Γ z)
include hB hz

section
omit [∀ i, Enc.Injective (ι i)]

omit hz in
/-- The number of basis vectors. -/
theorem un_sharpRank : PolyU Γ fun i => QL.zrk (QL.sharpMod (M i).carrierModule) :=
  hB.enum_of_fun.un.resize_small (.un (PBd.zrk (X := fun i => QL.sharpMod (M i).carrierModule) hk hι)) fun _ => le_rfl

omit hz in
/-- The matrix of the trace of a form on the basis. -/
theorem trGram_basis (hF : Poly Γ F) : Poly Γ fun i => QL.trGram (F i) (M i).sharpBasis :=
  have rank := PBd.zrk (X := fun i => QL.sharpMod (M i).carrierModule) hk hι
  (trGram hk hι (.fin (un_sharpRank hk hι hB)) hF hB).resize_ratHt rank rank (by poly)
    fun i => ht_trGram (F i) (.of_leafCount (of (M i).sharpBasis))

omit hz in
/-- The sampling instance, from the basis. -/
theorem lat_inst {b : Γ.ι → Bool} (hF : Poly Γ F) (hG : Poly Γ G) (hc : Poly Γ c) (hb : Poly Γ b) :
    Poly Γ fun i => (M i).inst (F i) (G i) (c i) (b i) := by
  exact samplingInstance
    ((trGram_basis hk hι hB hF).matrix_map (φ := fun _ (q : ℚ) => (4 * q).num) ((const 4).rat_mul var).rat_num)
    (trGram_basis hk hι hB hG) (lam (.fin (un_sharpRank hk hι hB))
      (dotProduct (.en_one hk.weaken) hc.weaken (hB.weaken.app var)).en_tr) hb

end

omit hz in
/-- The coordinates of the vectors `θ_j x` in the basis of `𝓞^♯ M`, for the vectors `x` of this basis. -/
theorem sharpAction (short : PBd Γ fun i => QL.leafCount (QL.sharpMod (M i).carrierModule)) :
    Poly Γ fun i m (j : Fin (2 ^ k i)) => QL.intSolve (M i).sharpBasis (theta (k i) j • (M i).sharpBasis m) := by
  have digits := short.add ((PBd.const 1).add short)
  have signed i : HtOn 1 fun x : EN (k i) => ∃ j : Fin (2 ^ k i), x = -theta (k i) j :=
    htOn_theta.imp fun _ ⟨pos, le, tame⟩ => ⟨pos, le, fun _ ⟨j, e⟩ => e ▸ (tame _ ⟨j, rfl⟩).neg⟩
  have height i :=
    (htOn_zb (QL.sharpMod (M i).carrierModule)).union ((signed i).mul (htOn_zb (QL.sharpMod (M i).carrierModule)))
  have count := un_sharpRank hk hι hB
  have system i m (j : Fin (2 ^ k i)) : CoordHt _ (Set.range (Fin.cons (-(theta (k i) j • (M i).sharpBasis m))
      (M i).sharpBasis : Fin (_ + 1) → ι i → EN (k i))) := (height i).coordHt_vec (Set.forall_mem_range.2 (Fin.cases
    (fun a => .inr ⟨_, _, ⟨j, rfl⟩, ⟨m, a, rfl⟩, (neg_mul ..).symm⟩) fun l a => .inl ⟨l, a, rfl⟩))
  let Δ := (Γ.all fun i => Fin (QL.zrk (QL.sharpMod (M i).carrierModule))).all fun p => Fin (2 ^ k p.1)
  have product : Poly Δ fun p => -(theta (k p.1.1) p.2.1 • (M p.1.1).sharpBasis p.1.2.1) :=
    (smul_vec (en_theta hk.weaken.weaken var.fin_val).ring_neg (hB.weaken.weaken.app var.weaken)).congr
      fun _ => neg_smul ..
  exact lam (.fin count) (lam (.fin hk.weaken) (intSolve_of_ht (vec_zero hk hι).weaken.weaken
    (PBd.vec_dim hk hι).weaken.weaken count.weaken.weaken hB.weaken.weaken product (digits.add (.const 1)).weaken.weaken
    (fun p => system p.1.1 p.1.2.1 p.2.1) (enum_vec_dim hk hι).weaken.weaken))

omit hB hι [∀ i, Fintype (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enc (ι i)] in
/-- The integers `y(θ_j x)` for the vectors `x` of the basis of `𝓞^♯ M`. -/
theorem sharpValues (index : PolyEnum Γ fun i => Fin (QL.zrk (QL.sharpMod (M i).carrierModule)))
    (action : Poly Γ fun i m (j : Fin (2 ^ k i)) =>
      QL.intSolve (M i).sharpBasis (theta (k i) j • (M i).sharpBasis m)) :
    Poly Γ fun i m (j : Fin (2 ^ k i)) =>
      QL.intSolve (M i).sharpBasis (theta (k i) j • (M i).sharpBasis m) ⬝ᵥ z i :=
  lam index (lam (.fin hk.weaken) (by
    exact dotProduct (const 1) (by exact (action.weaken.weaken.app var.weaken).app var) (by exact hz.weaken.weaken)))

omit hz in
/-- The left inverse of the matrix of the basis of `𝓞^♯ M`. -/
theorem sharpInverse : Poly Γ fun i => QL.pinv (of (M i).sharpBasis) :=
  pinv (.en_one hk) hι hB.matrix_of (.fin (un_sharpRank hk hι hB))

omit hB in
/-- The functional `χ` from its values on the basis of `𝓞^♯ M`. -/
theorem ofCoords_of_values [∀ i, (M i).Full] (short : PBd Γ fun i => QL.leafCount (M i).sharpBasis)
    (inverse : Poly Γ fun i => QL.pinv (of (M i).sharpBasis))
    (values : Poly Γ fun i m => ofCoord fun j : Fin (2 ^ k i) =>
      (QL.intSolve (M i).sharpBasis (theta (k i) j • (M i).sharpBasis m) ⬝ᵥ z i : ℤ) / QL.thetaSq j) :
    Poly Γ fun i => (M i).ofCoords (z i) := by
  have rank := PBd.zrk (X := fun i => QL.sharpMod (M i).carrierModule) hk hι
  have one := (matrix_one (.en_one hk) hι).leafCount
  refine resize_htVec (.en_one hk) hι ?_
    (fun i => (M i).ofCoords_eq (z i) ▸ htOn_ofCoordsOn (M i).sharpBasis (z i))
    (mulVec (.en_one hk) inverse values)
  poly

end Functional

/-! ## Integrality for a lattice that is given by a pseudo-basis -/

/-- The symmetric members of a module of forms. -/
theorem inf_symmetric {X : ∀ i, Submodule (ON (k i)) (ι i × ι i → EN (k i))} [∀ i, IsFG (X i)] (hX : Poly Γ X) :
    Poly Γ fun i => X i ⊓ (LinearMap.ker (.id - .funLeft (EN (k i)) (EN (k i)) Prod.swap :
      (ι i × ι i → EN (k i)) →ₗ[EN (k i)] ι i × ι i → EN (k i))).restrictScalars (ON (k i)) := by
  have hp := hι.prod hι
  have h1 := en_one hk
  have hA := (matrix_one h1 hp).matrix_sub (submatrix (e := fun _ => Prod.swap) (e' := fun _ => id) hp hp
    (matrix_one h1 hp) var.swap var)
  refine (mod_inf_subspace hk hX (ker_mulVecLin h1 hp hA)).congr fun i => ?_
  congr 3
  ext x p
  simp [Matrix.one_apply, LinearMap.funLeft_apply, Pi.single_apply]

variable (hU : Poly Γ U)
include hU

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
theorem inv_ideal (dual : Poly Γ fun i => FractionalIdeal.dual ℤ ℚ (1 : FractionalIdealOf (EN (k i)))) :
    Poly Γ fun i j => ((U i).ideal j)⁻¹ := by
  exact lam hι (Poly.ideal_inv_of hk.weaken dual.weaken
    ((LatData.poly_ideal hU).weaken.app var))

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
theorem inv_mul_ideal (dual : Poly Γ fun i => FractionalIdeal.dual ℤ ℚ (1 : FractionalIdealOf (EN (k i)))) :
    Poly Γ fun i (p : ι i × ι i) => ((U i).ideal p.1 * (U i).ideal p.2)⁻¹ := by
  have h := LatData.poly_ideal hU
  exact lam (hι.prod hι) (Poly.ideal_inv_of hk.weaken dual.weaken
    (Poly.ideal_mul hk.weaken (h.weaken.app var₁) (h.weaken.app var₂)))

/-- Lemma C.6 (a): whether a functional is integral. -/
@[poly high] theorem data_mem_dual (hc : Poly Γ c) : Poly Γ fun i => c i ∈ dualModule (U i).lat.carrierModule :=
  have test : Poly Γ fun i => ∀ j, c i j ∈ ((U i).ideal j)⁻¹ :=
    (inv_ideal hk hι hU (Poly.codifferent hk)).share fun inverses =>
      forall_enum hι.weaken (NumberFields.poly_mem_ideal (Poly.en_one hk).weaken⁺ (hc.weaken.weaken.app var)
        (inverses.weaken.app var))
  test.congr_iff fun i => ((U i).mem_dualMod_iff.trans (by simp)).symm

/-- Lemma C.6 (a): whether a form is `𝓞`-valued; the ideal `𝓞^*` is at hand. -/
theorem data_oValued_of (dual : Poly Γ fun i => FractionalIdeal.dual ℤ ℚ (1 : FractionalIdealOf (EN (k i))))
    (hF : Poly Γ F) : Poly Γ fun i => (U i).lat.HasIntegralValues (F i) :=
  have test : Poly Γ fun i => ∀ p : ι i × ι i, F i p.1 p.2 ∈ ((U i).ideal p.1 * (U i).ideal p.2)⁻¹ :=
    (inv_mul_ideal hk hι hU dual).share fun inverses => forall_enum (hι.prod hι).weaken
      (NumberFields.poly_mem_ideal (Poly.en_one hk).weaken⁺ (hF.weaken.weaken.mapp var₁ var₂) (inverses.weaken.app var))
  test.congr_iff fun i => Prod.forall.trans (U i).oValued_iff.symm

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
theorem sharp_mul_ideal (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Poly Γ fun i j => QL.sharp (EN (k i)) * (U i).ideal j := by
  exact lam hι (Poly.ideal_mul hk.weaken sharp.weaken
    ((LatData.poly_ideal hU).weaken.app var))

/-- Lemma C.6 (a): the module `𝓞^♯ M`; the ideal `𝓞^♯` is at hand. -/
theorem data_sharp (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Poly Γ fun i => QL.sharpMod (U i).lat.carrierModule :=
  (idealPi_of_near hk hι hι.enumCard.bd (sharp_mul_ideal hk hι hU sharp)
    ((PBd.const 1).add (LatData.poly_ideal hU).bits_bd) fun i =>
    (near_sharp.pi sharp_ne_zero).mul (piNear_bits (U i).ne)).congr
      fun i => (U i).sharpMod_lat.symm

/-- Lemma C.6 (a): generators of `M^∨`. -/
@[poly] theorem data_dual : Poly Γ fun i => dualModule (U i).lat.carrierModule :=
  (idealPi_of_near hk hι hι.enumCard.bd (inv_ideal hk hι hU (Poly.codifferent hk))
    (LatData.poly_ideal hU).bits_bd fun i => (piNear_bits (U i).ne).inv).congr fun i =>
    (dualModule_directSumOfIdeals (U i).ne).symm

/-- Lemma C.6 (a): generators of the group of `𝓞`-valued bilinear forms. -/
theorem data_forms : Poly Γ fun i => dualModule (tensorSpan (U i).lat.carrierModule (U i).lat.carrierModule) :=
  have digits := (LatData.poly_ideal hU).bits_bd
  (idealPi_of_near hk (hι.prod hι) (hι.prod hι).enumCard.bd (inv_mul_ideal hk hι hU
    (Poly.codifferent hk))
    (digits.add digits) fun i =>
    (((piNear_bits (U i).ne).comp Prod.fst).mul ((piNear_bits (U i).ne).comp Prod.snd)).inv).congr
      fun i => (U i).forms_lat.symm

end Poly

/-- Lemma C.4 (b): `τ₀ = 2^(-poly β)`, by the bound of Lemma C.1 (b) for the rational matrix of `tr ∘ T`. The list `hι`
of the indices follows from `hT` (`enum_of_matrix`); it is named apart from the size of `T`. -/
theorem exists_le_tau0 {Γ : Ctx} {k : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {T : ∀ i, Matrix (ι i) (ι i) (EN (k i))}
    (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ ι) (hT : Poly Γ T) :
    ∃ m, PBd Γ m ∧ ∀ i, TotPos (T i) → (2 ^ m i)⁻¹ ≤ tau0 (T i) := by
  have order : PBd Γ fun i => Fintype.card (ι i × Fin (2 ^ k i)) := (hι.card_bd.mul hk.bd).of_le fun _ => by simp
  have height : PBd Γ fun i => 1 + (leafCount (T i) + 1 + leafCount (T i)) + leafCount (T i) + 1 := by poly
  refine ⟨_, ((PBd.const 2).mul (order.mul (height.add order))).add (.const 2), fun i hT => ?_⟩
  have least := (ht_trMat (T i)).le_det_div (totPos_iff_trMat.1 hT)
  have power := Int.lt_zpow_succ_log_self (b := 2) one_lt_two
    ((trMat (T i)).det / (trMat (T i)).trace ^ (Fintype.card (ι i × Fin (2 ^ k i)) - 1) / 2)
  rw [zpow_add_one₀ (by norm_num)] at power
  rw [tau0_eq, pow_add, mul_inv]
  push_cast at power
  linarith

/-! ## The lemmas for inputs that are given as in Definition C.2 -/

/-- Lemma C.4 (b): what `τ₀` is. -/
theorem exists_tau0_bounds :
    ∃ C : ℕ, ∀ k r (F : Matrix (Fin r) (Fin r) (EN k)) β, 0 < r → TotPos F → bitLength F ≤ β → IsPow2 (tau0 F) ∧
      (2 ^ β ^ C)⁻¹ ≤ tau0 F ∧ ∀ v : Place (EN k), (tau0 F : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ F.map v := by
  let Γ := Ctx.ofBits fun p : {p : Σ k r, Matrix (Fin r) (Fin r) (EN k) // 0 < p.2.1} => p.1.2.2
  have hF : Poly Γ fun p => p.1.2.2 := Ctx.Has.self.poly
  obtain ⟨m, hm, le⟩ := exists_le_tau0 (hF.matrix_degree fun p => p.2) hF.enum_of_matrix hF
  obtain ⟨C, hC⟩ := hm.exists_le_pow fun p => (le_bits_of_pos p.2 p.1.2.2).2.2
  refine ⟨C, fun k r F β hr pos short => ⟨isPow2_tau0 F, le_trans ?_ (le ⟨⟨k, r, F⟩, hr⟩ pos), tau0_le pos⟩⟩
  gcongr
  exacts [one_le_two, (hC _).trans (Nat.pow_le_pow_left ((le_max_right ..).trans short) C)]

end QL
