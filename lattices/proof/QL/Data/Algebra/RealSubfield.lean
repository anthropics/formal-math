/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Algebra.House
import QL.Data.Ring.Sum
public import QL.NumberField.RealSubfield.Formulas
public import QL.Data.Read.Decode

/-! # Arithmetic in `E_N` takes polynomial time (after P01 Definition C.2) -/

public section

namespace QL

open NumberField Matrix NumberFields TableAlg

instance {k : ℕ} : Enc.Injective (EN k) := ⟨fun _ _ h => coord_injective (Enc.Injective.inj h)⟩

theorem qcoord_eq_coord {k : ℕ} (x : EN k) : qcoord x = coord x := rfl

/-! ### Heights -/

section Sizes
variable {k : ℕ}

/-- The algebraic integers, with the largest absolute value at a place; an element shows nothing but its coordinates. -/
noncomputable instance : TableAlg (EN k) (thetaBasis k) where
  head := 0
  leafCount_eq _ := (zero_add _).symm
  inj := inferInstance
  order := (integralClosure ℤ (EN k)).toSubring
  mem_order _ := isIntegral_iff_coord
  reduced := inferInstance
  sum_house_basis_le := private by
    have each (j : Fin (2 ^ k)) : house (EN k) (thetaBasis k j) ≤ 2 :=
      house_le_iff_place.2 fun v => thetaBasis_apply k j ▸ abs_theta_le v j
    grw [Finset.sum_le_card_nsmul _ _ _ fun j _ => each j, Finset.card_fin, nsmul_eq_mul, add_zero]
    exact_mod_cast (pow_succ ..).ge.trans (Nat.pow_le_pow_right two_pos k.lt_two_pow_self)
  slack := 1
  slack_le := private by omega
  abs_coord_le x j := private (QL.abs_coord_le (house_le_iff_place.1 le_rfl) j).trans_eq (by rw [pow_one])

instance : Maximal (EN k) := ⟨.rfl⟩

theorem tame_theta (j : ℕ) : Tame 1 2 (theta k j) :=
  tame_iff.2 ⟨by simpa using isIntegral_theta k j, house_le_iff_place.2 fun v => mod_cast abs_theta_le v j⟩

/-- The height of an inverse. -/
theorem HtOn.en_inv {m : ℕ} {x : EN k} (h : HtOn m (· = x)) : HtOn (2 ^ k * (2 * m) + m) (· = x⁻¹) := by
  simpa only [finrank_EN] using h.field_inv

/-- The length of a coordinate of an element of height `m`. -/
private theorem leafCount_coord_le_of_htOn {m : ℕ} {x : EN k} (h : HtOn m (· = x)) (j) :
    leafCount (coord x j) ≤ 6 * m + 14 := by
  have coords : Ht (m + 1) (of fun _ : Unit => coord x) := h.coord_slack.ht fun _ j => ⟨x, j, rfl, rfl⟩
  exact (leafCount_rat_le_of_le (coords.den_le () j) (coords.abs_le () j)).trans_eq (by ring)

end Sizes

/-! ### The rules -/

variable {Γ : Ctx} {k : Γ.ι → ℕ} {x : ∀ i, EN (k i)}

namespace Poly

@[poly] theorem en_coord (hx : Poly Γ x) : Poly Γ fun i => coord (x i) := hx

@[poly] theorem en_ofCoord {c : ∀ i, Fin (2 ^ k i) → ℚ} (hc : Poly Γ c) : Poly Γ fun i => ofCoord (c i) :=
  hc.of_enc fun i => congrArg QL.enc (coord_ofCoord (c i)).symm

@[poly] theorem en_coord_apply {j : ∀ i, Fin (2 ^ k i)} (hx : Poly Γ x) (hj : Poly Γ j) :
    Poly Γ fun i => coord (x i) (j i) := hx.en_coord.app hj

/-- An element shows the degree of its field. -/
@[poly_fwd] theorem en_degree (hx : Poly Γ x) : PolyU Γ fun i => 2 ^ k i :=
  (PolyEnum.enumCard hx.en_coord.enum_of_fun).congr fun _ => congrArg UnaryNumber.mk (Enumeration.card_fin _)

@[poly_fwd] theorem en_level (hx : Poly Γ x) : PolyU Γ k := hx.en_degree.of_two_pow

/-- An element is computed by its coordinates. -/
theorem en_ext (hk : PolyU Γ fun i => 2 ^ k i) (h : Poly (Γ.all fun i => Fin (2 ^ k i)) fun p => coord (x p.1) p.2.1) :
    Poly Γ x := lam (f := fun i => coord (x i)) (.fin hk) h

@[poly] theorem thetaSq {j : Γ.ι → ℕ} (hj : Poly Γ j) : Poly Γ fun i => thetaSq (j i) :=
  hj.nat_eq_zero.ite (const 1) (const 2)

@[poly] theorem trCheb {N : Γ.ι → ℕ} {j : Γ.ι → ℤ} (hN : Poly Γ N) (hj : Poly Γ j) :
    Poly Γ fun i => trCheb (N i) (j i) := by
  poly [QL.trCheb]

theorem en_coord_cheb {j : Γ.ι → ℤ} {l : ∀ i, Fin (2 ^ k i)} (hN : Poly Γ fun i => 2 ^ k i) (hj : Poly Γ j)
    (hl : Poly Γ l) : Poly Γ fun i => coord (cheb (k i) (j i)) (l i) := by
  simp only [coord_cheb]
  poly

attribute [local poly high] en_coord_cheb

theorem en_coord_theta {j : Γ.ι → ℕ} {l : ∀ i, Fin (2 ^ k i)} (hN : Poly Γ fun i => 2 ^ k i) (hj : Poly Γ j)
    (hl : Poly Γ l) : Poly Γ fun i => coord (theta (k i) (j i)) (l i) := by
  refine resize ?_ ((PBd.const 20).of_le fun _ =>
    leafCount_coord_le_of_htOn (m := 1) (.of_tame (tame_theta _) one_pos one_le_two le_rfl) _)
  simp only [theta_eq_smul, coord_smul, Pi.smul_apply, smul_eq_mul]
  poly

@[poly] theorem en_theta {j : Γ.ι → ℕ} (hk : PolyU Γ fun i => 2 ^ k i) (hj : Poly Γ j) :
    Poly Γ fun i => theta (k i) (j i) :=
  en_ext hk (en_coord_theta hk.toPoly.weaken hj.weaken var)

@[poly] theorem en_one (hk : PolyU Γ fun i => 2 ^ k i) : Poly Γ fun i => (1 : EN (k i)) :=
  (en_theta hk (const 0)).congr fun _ => theta_zero _

@[poly] theorem en_tr (hx : Poly Γ x) : Poly Γ fun i => tr (x i) := by
  simp only [tr_eq_coord]
  exact hx.en_coord_apply (fin_mk (const 0))

@[poly] theorem en_roundInt (hx : Poly Γ x) : Poly Γ fun i => roundInt (x i) := by
  refine resize₂ 3 hx hx (fun i => leafCount_lt_of_coords (c := 3) fun j => ?_)
    (en_ofCoord (hx.en_coord.fun_map (φ := fun _ q => (round q : ℚ)) var.rat_round.rat_intCast))
  have round_lt := leafCount_round_lt (coord (x i) j)
  have large := size_add_size_le (coord (x i) j)
  change QL.leafCount (coord _ j) ≤ 3 * (QL.leafCount (coord _ j) + QL.leafCount (coord _ j))
  rw [QL.roundInt, coord_ofCoord, leafCount_intCast]
  omega

end Poly

section Family
variable {ι : Type} {k : ι → ℕ}

instance : PTableAlg (fun i => EN (k i)) fun i => thetaBasis (k i) where
  coord := (Poly.famVar (β := fun i => EN (k i))).en_coord
  symm := Poly.var.of_enc fun p =>
    congrArg (enc : (Fin (2 ^ k p.1.1) → ℚ) → _) (LinearEquiv.apply_symm_apply (thetaBasis _).equivFun p.2.1).symm
  entry := by
    have degree := (Poly.famVar (β := fun i => EN (k i))).en_degree.toPoly
    refine Poly.congr (.resize ?_ ((PBd.const 26).of_le fun p => ?_)) fun p =>
      (coord_theta_mul p.2.1.1 p.2.1.2.1 p.2.1.2.2).symm.trans (by simp [coord])
    · poly [Poly.en_coord_cheb]
    · exact coord_theta_mul .. ▸ leafCount_coord_le_of_htOn (m := 2)
        (.of_tame ((tame_theta _).mul (tame_theta _)) one_pos (by decide) le_rfl) _
  coord_one :=
    have places := (Poly.famVar (β := fun i => EN (k i))).en_coord.enum_of_fun
    (Poly.lam places (Poly.en_coord_theta places.un.toPoly.weaken (.const 0) .var)).congr
      fun _ => congrArg coord (theta_zero _)
  dim_pow _ j _ one := (one.pow j).of_le fun _ => Nat.pow_le_pow_left (TableAlg.dim_le_leafCount 1) j

/-- After P01 Definition C.2: arithmetic over `E` takes polynomial time, since elements act by rational matrices. -/
instance : PField fun i => EN (k i) := pField

instance : PCoord fun i => EN (k i) := pCoord

end Family

theorem Poly.two_pow_mul (hk : PolyU Γ fun i => 2 ^ k i) (a : ℕ) : Poly Γ fun i => (2 ^ a * 2 ^ k i : EN (k i)) :=
  ((en_one hk).ring_natCast ((const (2 ^ a)).nat_mul hk.toPoly)).congr fun _ => by push_cast; rfl

@[poly] theorem Poly.en_algebraMap (hx : Poly Γ x) :
    Poly Γ fun i => algebraMap (EN (k i)) (EN (k i + 1)) (x i) := by
  have degree : PolyU Γ fun i => 2 ^ (k i + 1) :=
    (hx.en_degree.un_add hx.en_degree).congr fun _ => congrArg UnaryNumber.mk (by ring)
  have height i : HtOn (QL.leafCount (x i)) (· = algebraMap (EN (k i)) (EN (k i + 1)) (x i)) :=
    (HtOn.elem (x i)).imp fun _ h => ⟨h.1, h.2.1, fun _ e => e ▸ (h.2.2 _ rfl).map _⟩
  refine en_ext degree (resize ?_ (.of_le (by poly) fun p => leafCount_coord_le_of_htOn (height p.1) _))
  simp only [algebraMap_eq_sum, coord_sum_smul]
  exact finset_sum (R := fun _ => ℚ) (const 1) (finset_univ hx.weaken.en_coord.enum_of_fun)
    ((hx.weaken.weaken.en_coord_apply var).rat_mul
      (en_coord_theta degree.toPoly.weaken⁺ ((const 2).nat_mul var.fin_val) var.weaken))

noncomputable instance {k : ℕ} : Dec (EN k) := ⟨fun v => ofCoord (dec v), fun x => by
  rw [show enc x = enc (coord x) from rfl, dec_enc, ofCoord_coord]⟩

theorem PolyDec.en (hk : PolyU Γ fun i => 2 ^ k i) : PolyDec Γ fun i => EN (k i) :=
  (pi (.fin hk) rat).en_ofCoord

end QL
