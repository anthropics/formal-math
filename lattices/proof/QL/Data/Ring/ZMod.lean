/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.Basic
public import Mathlib.Algebra.Field.ZMod
import QL.Num.ZMod.Basic
public import PaperDetails.Common.ResidueVectors

/-! # Polynomial time: residue classes -/

public section

namespace QL

variable {Γ : Ctx} {q n : Γ.ι → ℕ} {a b : ∀ i, ZMod (q i)} {z : Γ.ι → ℤ}

/-! ## Sizes -/

theorem Small.zmod [∀ i, NeZero (q i)] (hq : Poly Γ q) : Small Γ (fun i => ZMod (q i)) fun _ _ => True :=
  .of_le (m := fun i => 3 * leafCount (q i) + 2) (by poly) fun _ x _ => leafCount_zmod_le x

theorem Small.residue {w : Γ.ι → ℕ} (hw : PBd Γ w) : Small Γ (fun i => ZMod (2 ^ w i)) fun _ _ => True := by
  refine .of_le (m := fun i => 6 * w i + 11) (by poly) fun i x _ => ?_
  have := leafCount_zmod_le x
  have := leafCount_nat_le_of_le (n := 2 ^ w i) le_rfl
  omega

namespace Poly

/-! ## Representatives -/

/-- A residue class shows its modulus. -/
@[poly_fwd] theorem zmod_modulus (ha : Poly Γ a) : Poly Γ q := fst (p := fun i => (q i, ((a i).cast : ℤ))) ha

@[poly] theorem zmod_cast (ha : Poly Γ a) : Poly Γ fun i => ((a i).cast : ℤ) :=
  snd (p := fun i => (q i, ((a i).cast : ℤ))) ha

@[poly] theorem zmod_val (ha : Poly Γ a) : Poly Γ fun i => (a i).val :=
  ha.zmod_cast.int_natAbs.congr fun _ => ZMod.natAbs_cast _

@[poly] theorem zmod_valMinAbs (ha : Poly Γ a) : Poly Γ fun i => (a i).valMinAbs := by
  have hq := ha.zmod_modulus
  have lower_half := hq.nat_eq_zero.or (ha.zmod_val.nat_le (hq.nat_div (const 2)))
  exact (ite' lower_half ha.zmod_cast (ha.zmod_cast.int_sub hq.int_natCast)).congr fun _ => (ZMod.valMinAbs_eq _).symm

@[poly] theorem zmod_intCast (hq : Poly Γ q) (hz : Poly Γ z) : Poly Γ fun i => (z i : ZMod (q i)) :=
  hq.mk ((hz.int_mod hq.int_natCast).congr fun _ => (ZMod.coe_intCast _).symm)

@[poly] theorem red {J : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enumeration (J i)] {k : ∀ i, J i → ℤ} (hq : Poly Γ q)
    (hk : Poly Γ k) : Poly Γ fun i => Lwe.residueOf (q i) (k i) :=
  hk.fun_map (φ := fun _ => Int.cast) (hq.weaken.zmod_intCast .var)

@[poly] theorem zmod_natCast (hq : Poly Γ q) (hn : Poly Γ n) : Poly Γ fun i => (n i : ZMod (q i)) :=
  (hq.zmod_intCast hn.int_natCast).congr fun _ => Int.cast_natCast _

@[poly] theorem zmod_zero (hq : Poly Γ q) : Poly Γ fun i => (0 : ZMod (q i)) :=
  (hq.zmod_natCast (const 0)).congr fun _ => Nat.cast_zero

@[poly] theorem zmod_one (hq : Poly Γ q) : Poly Γ fun i => (1 : ZMod (q i)) :=
  (hq.zmod_natCast (const 1)).congr fun _ => Nat.cast_one

/-! ## Arithmetic: on the representatives, then reduced -/

@[poly] theorem zmod_add (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i + b i :=
  (ha.zmod_modulus.zmod_intCast (ha.zmod_cast.int_add hb.zmod_cast)).congr fun _ => by simp

@[poly] theorem zmod_neg (ha : Poly Γ a) : Poly Γ fun i => -a i :=
  (ha.zmod_modulus.zmod_intCast ha.zmod_cast.int_neg).congr fun _ => by simp

@[poly] theorem zmod_sub (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i - b i :=
  (ha.zmod_modulus.zmod_intCast (ha.zmod_cast.int_sub hb.zmod_cast)).congr fun _ => by simp

@[poly] theorem zmod_mul (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i * b i :=
  (ha.zmod_modulus.zmod_intCast (ha.zmod_cast.int_mul hb.zmod_cast)).congr fun _ => by simp

@[poly] theorem zmod_pow (ha : Poly Γ a) (hn : PolyU Γ n) : Poly Γ fun i => a i ^ n i :=
  (ha.zmod_modulus.zmod_intCast (ha.zmod_cast.int_pow hn)).congr fun _ => by simp

/-- The exponent is in binary. -/
@[poly low] theorem zmod_pow' [∀ i, NeZero (q i)] (ha : Poly Γ a) (hn : Poly Γ n) : Poly Γ fun i => a i ^ n i :=
  have hq := ha.zmod_modulus
  (hq.zmod_natCast (ha.zmod_val.nat_pow_mod hn hq fun _ => NeZero.ne _)).congr fun _ => by simp

@[poly] theorem zmod_inv (ha : Poly Γ a) : Poly Γ fun i => (a i)⁻¹ := by
  have hq := ha.zmod_modulus
  have representative := ite' hq.nat_eq_zero ha.zmod_cast.int_sign (ha.zmod_val.nat_gcdA hq)
  exact (hq.zmod_intCast representative).congr fun _ => (ZMod.inv_eq_cast _).symm

@[poly] theorem zmod_isUnit (ha : Poly Γ a) : Poly Γ fun i => IsUnit (a i) :=
  (ha.zmod_val.nat_coprime ha.zmod_modulus).congr_iff fun _ => ZMod.coprime_iff_isUnit _

/-- The inverse of a unit modulo `q`, and zero for a non-unit. -/
theorem zmod_inverse {z : ∀ i, ZMod (q i)} (hz : Poly Γ z) : Poly Γ fun i => Ring.inverse (z i) := by
  classical
  refine (ite' hz.zmod_isUnit hz.zmod_inv hz.zmod_modulus.zmod_zero).congr fun i => ?_
  split_ifs with h
  exacts [(ZMod.inv_eq_of_mul_eq_one _ _ _ (Ring.mul_inverse_cancel _ h)), (Ring.inverse_non_unit _ h).symm]

end Poly

/-! ## Residue classes as a ring with heights -/

/-- The absolute value on `ZMod 0 = ℤ`, and zero otherwise. -/
noncomputable def zmodNorm : ∀ q : ℕ, RingSeminorm (ZMod q)
  | 0 => Height.nrm (A := ℤ)
  | _ + 1 => 0

private theorem leafCount_zmod_le_of_norm {q M : ℕ} {x : ZMod q} (h : zmodNorm q x ≤ M) (y : ZMod q) :
    leafCount x ≤ 3 * (leafCount y + M.size + 2) := by
  cases q with
  | zero =>
    change ℤ at x
    have abs_le : |(x : ℝ)| ≤ M := h
    have digits_le : x.natAbs.size ≤ M.size := Nat.size_le_size (by zify; exact_mod_cast abs_le)
    have int_le := leafCount_int_le_size x
    change 1 + leafCount x ≤ _
    omega
  | succ q => exact (leafCount_zmod_le_mul x y).trans (by omega)

/-- All residue classes are integral. -/
noncomputable instance (q : ℕ) : Height (ZMod q) where
  int := ⊤
  nrm := zmodNorm q
  nrm_one := by
    cases q
    exacts [Height.nrm_one (A := ℤ), zero_le_one]
  exists_den _ := ⟨1, one_pos, Nat.one_le_two_pow, trivial⟩
  nrm_le x := by
    cases q
    · exact (Height.nrm_le (A := ℤ) x).trans (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))
    · exact (pow_pos two_pos _).le
  nrm_le_mul x d h := by
    cases q
    exacts [Height.nrm_le_mul (A := ℤ) x d h, le_rfl]
  bits_le := fun x y d M _ _ h => by
    have linear := leafCount_zmod_le_of_norm h y
    have one_le : 1 ≤ leafCount y := BinaryTree.size_pos _
    have digits_le := Nat.mul_le_mul_right (d.size + M.size) one_le
    rw [mul_assoc, mul_add_one]
    omega

instance {ι : Type} {q : ι → ℕ} : PRing fun i => ZMod (q i) where
  height _ := ⟨inferInstance⟩
  inj _ := inferInstance
  add := Poly.zmod_add (Γ := .ring (fun i => ZMod (q i)) fun i => ZMod (q i) × ZMod (q i))
    (.fst .ringVar) (.snd .ringVar)
  mul := Poly.zmod_mul (Γ := .ring (fun i => ZMod (q i)) fun i => ZMod (q i) × ZMod (q i))
    (.fst .ringVar) (.snd .ringVar)
  neg := Poly.zmod_neg (Γ := .ring (fun i => ZMod (q i)) fun i => ZMod (q i)) .ringVar
  one := Poly.zmod_one (Poly.zmod_modulus (Γ := .fam fun i => ZMod (q i)) (a := fun p => p.2) ⟨.inp, .sz⟩)

instance {ι : Type} {q : ι → ℕ} [∀ i, Fact (q i).Prime] : PField fun i => ZMod (q i) where
  inv := Poly.zmod_inv (Γ := .ring (fun i => ZMod (q i)) fun i => ZMod (q i)) .ringVar

attribute [local instance] enumZMod in
@[poly] theorem polyEnum_zmod [∀ i, NeZero (q i)] (hq : PolyU Γ q) : PolyEnum Γ fun i => ZMod (q i) :=
  Poly.congr (a := fun i => (List.finRange (q i)).map fun j => (j.1 : ZMod (q i))) (by poly) fun _ =>
    List.map_congr_left fun j _ => (ZMod.finEquiv_apply j).symm

end QL
