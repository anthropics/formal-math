/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Height.Basic
public import QL.Poly.Sizes.Two

/-! # Families of rings with polynomial-time arithmetic

The sizes of the results are bounded through heights. -/

public section

namespace QL

variable {ι : Type}

/-- An object of one of the types `β i` is given; the size of the unit of the ring `R i`, which shows the dimension of
the ring, counts apart. -/
@[expose, reducible] def Ctx.ring (R β : ι → Type) [∀ i, One (R i)] [∀ i, Enc (R i)] [∀ i, Enc (β i)] : Ctx :=
  .two (Σ i, β i) (fun p => enc p.2) (fun p => leafCount p.2) fun p => leafCount (1 : R p.1)

section
variable {R β γ : ι → Type} [∀ i, One (R i)] [∀ i, Enc (R i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]

theorem Poly.ringVar : Poly (.ring R β) fun p => p.2 := ⟨.inp, .one_of_two⟩

theorem PBd.ringOne : PBd (.ring R β) fun p => leafCount (1 : R p.1) := .two_of_two

theorem Poly.callRing {f : ∀ i, β i → γ i} (hf : Poly (.ring R β) fun p => f p.1 p.2) {Γ : Ctx} {π : Γ.ι → ι}
    {x : ∀ i, β (π i)} (hx : Poly Γ x) (one : PBd Γ fun i => QL.leafCount (1 : R (π i))) :
    Poly Γ fun i => f (π i) (x i) := PolyT.le hf (φ := fun i => ⟨π i, x i⟩) (.of_two hx.1 hx.2 one)

theorem Poly.comapRing {δ : (Ctx.ring R β).ι → Type} [∀ p, Enc (δ p)] {f : ∀ p, δ p} (hf : Poly (.ring R β) f)
    {κ : Type} (π : κ → ι) : Poly (.ring (fun k => R (π k)) fun k => β (π k)) fun p => f ⟨π p.1, p.2⟩ :=
  PolyT.same (Γ := .ring (fun k => R (π k)) fun k => β (π k)) hf (fun p => ⟨π p.1, p.2⟩) (fun _ => rfl) fun _ => rfl

end

/-- One program for each ring operation, for all rings of the family. -/
@[poly_role ring]
class PRing (R : ι → Type) [∀ i, CommRing (R i)] [∀ i, Enc (R i)] : Prop where
  height : ∀ i, Nonempty (Height (R i))
  inj : ∀ i, Enc.Injective (R i)
  add : Poly (.ring R fun i => R i × R i) fun p => p.2.1 + p.2.2
  mul : Poly (.ring R fun i => R i × R i) fun p => p.2.1 * p.2.2
  neg : Poly (.ring R R) fun p => -p.2
  one : Poly (.fam R) fun p => (1 : R p.1)

/-- … and for the inverse. -/
@[poly_role field]
class PField (K : ι → Type) [∀ i, Field (K i)] [∀ i, Enc (K i)] : Prop extends PRing K where
  inv : Poly (.ring K K) fun p => p.2⁻¹

section Comap
variable {κ : Type} (π : κ → ι)

instance (priority := low) PRing.comap {R : ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [h : PRing R] :
    PRing fun k => R (π k) where
  height _ := h.height _
  inj _ := h.inj _
  add := (h.add.comapRing π :)
  mul := (h.mul.comapRing π :)
  neg := (h.neg.comapRing π :)
  one := (h.one.comapFam π :)

instance (priority := low) PField.comap {K : ι → Type} [∀ i, Field (K i)] [∀ i, Enc (K i)] [h : PField K] :
    PField fun k => K (π k) where
  toPRing := PRing.comap (R := K) π
  inv := (h.inv.comapRing π :)

end Comap

/-! The instances are stated for families over any index type, so that they are found in every situation. -/

instance : PRing fun _ : ι => ℤ where
  height _ := ⟨inferInstance⟩
  inj _ := inferInstance
  add := Poly.ringVar.fst.int_add Poly.ringVar.snd
  mul := Poly.ringVar.fst.int_mul Poly.ringVar.snd
  neg := Poly.ringVar.int_neg
  one := .const _

instance : PField fun _ : ι => ℚ where
  height _ := ⟨inferInstance⟩
  inj _ := inferInstance
  add := Poly.ringVar.fst.rat_add Poly.ringVar.snd
  mul := Poly.ringVar.fst.rat_mul Poly.ringVar.snd
  neg := Poly.ringVar.rat_neg
  one := .const _
  inv := Poly.ringVar.rat_inv

namespace PRing

/-- The height of a ring of the family, for proofs about all families. -/
noncomputable instance (priority := low) ht {R : ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [PRing R]
    (i : ι) : Height (R i) := (height i).some

end PRing

section Rules
variable {Γ : Ctx} {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] {a b : ∀ i, R i}

section
variable [∀ i, Height (R i)] {m : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : R i)) (hm : PBd Γ m)
include h1 hm

/-- Sets of polynomial height have small elements. -/
theorem Small.htOn {S : ∀ i, R i → Prop} (h : ∀ i, HtOn (m i) (S i)) : Small Γ R S :=
  .of_le (by poly) fun i _ hx => (h i).leafCount_le hx

theorem Small.elt : Small Γ R fun i x => HtOn (m i) (· = x) := .of_le (by poly) fun _ _ h => h.leafCount_le rfl

theorem Small.tame : Small Γ R fun i x => ∃ d M, 0 < d ∧ d ≤ 2 ^ m i ∧ M ≤ 2 ^ m i ∧ Tame d M x :=
  .of_le (by poly) fun _ _ ⟨_, _, h₀, hd, hM, h⟩ => h.leafCount_le h₀ hd hM

end

/-- The size of the result is also bounded through its height. -/
@[extract_inline]
theorem Poly.resize_htOn [∀ i, Height (R i)] {m : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : R i)) (hm : PBd Γ m)
    (h : ∀ i, HtOn (m i) (· = a i)) (ha : Poly Γ a) : Poly Γ a := resize_min (.htOn h1 hm h) (fun _ => rfl) ha

variable [PRing R]

open scoped PRing

namespace Poly

/-- An element shows its ring. -/
@[poly_fwd]
theorem ring_one_of (ha : Poly Γ a) : Poly Γ fun i => (1 : R i) := PRing.one.callFam (f := fun _ _ => 1) (π := id) ha

/-! The size of a result depends on the size of the unit, which is taken from the context if it is known there. -/

theorem ring_add (ha : Poly Γ a) (hb : Poly Γ b) (h1 : Known ha.ring_one_of := by poly) : Poly Γ fun i => a i + b i :=
  resize_htOn h1 ((ha.leafCount.add hb.leafCount).add (.const 1)) (fun _ => .add_elem ..)
    (PRing.add.callRing (f := fun i (p : R i × R i) => p.1 + p.2) (π := id) (ha.mk hb) (Poly.leafCount h1))

@[extract_inline]
theorem ring_mul (ha : Poly Γ a) (hb : Poly Γ b) (h1 : Known ha.ring_one_of := by poly) : Poly Γ fun i => a i * b i :=
  resize_htOn h1 (ha.leafCount.add hb.leafCount) (fun _ => (HtOn.elem _).mul_elem _)
    (PRing.mul.callRing (f := fun i (p : R i × R i) => p.1 * p.2) (π := id) (ha.mk hb) (Poly.leafCount h1))

theorem ring_neg (ha : Poly Γ a) (h1 : Known ha.ring_one_of := by poly) : Poly Γ fun i => -a i :=
  resize_htOn h1 ha.leafCount (fun i => (HtOn.elem (a i)).neg.mono fun _ e => ⟨_, rfl, e⟩)
    (PRing.neg.callRing (f := fun _ p => -p) (π := id) ha (Poly.leafCount h1))

theorem ring_sub (ha : Poly Γ a) (hb : Poly Γ b) (h1 : Known ha.ring_one_of := by poly) : Poly Γ fun i => a i - b i :=
  (ha.ring_add (hb.ring_neg h1) h1).congr fun _ => (sub_eq_add_neg ..).symm

theorem ring_zero (h1 : Poly Γ fun i => (1 : R i)) : Poly Γ fun i => (0 : R i) :=
  (h1.ring_sub h1 h1).congr fun _ => sub_self _

theorem ring_natCast {n : Γ.ι → ℕ} (h1 : Poly Γ fun i => (1 : R i)) (hn : Poly Γ n) : Poly Γ fun i => (n i : R i) := by
  refine nat_halve (fun i m => (m : R i)) (fun i m x => if Even m then x + x else x + x + 1) hn
    (h1.ring_zero.congr (by simp)) (fun i m _ _ => ?_)
    (.htOn h1 hn.leafCount fun _ => .natCast (lt_two_pow_leafCount _).le) ?_
  · split
    next even => exact_mod_cast congrArg (Nat.cast : ℕ → R i) (show m = m / 2 + m / 2 by grind)
    next odd => exact_mod_cast congrArg (Nat.cast : ℕ → R i) (show m = m / 2 + m / 2 + 1 by grind)
  · have double := ring_add (Γ := Γ.ext (fun i => ℕ × R i) fun i p => p.1 ≤ n i ∧ p.2 = ↑(p.1 / 2))
      var.snd var.snd
    exact var.fst.nat_even.ite double.weakenSub (ring_add double h1.weaken).weakenSub

theorem ring_ofNat {n : ℕ} [n.AtLeastTwo] (h1 : Poly Γ fun i => (1 : R i)) : Poly Γ fun i => (ofNat(n) : R i) :=
  h1.ring_natCast (const n)

theorem ring_intCast {n : Γ.ι → ℤ} (h1 : Poly Γ fun i => (1 : R i)) (hn : Poly Γ n) : Poly Γ fun i => (n i : R i) :=
  (ring_sub (h1.ring_natCast hn.int_toNat) (h1.ring_natCast hn.int_neg.int_toNat)).congr fun i => by
    rw [← Int.cast_natCast, ← Int.cast_natCast (-n i).toNat, ← Int.cast_sub, Int.toNat_sub_toNat_neg]

theorem ring_pow {n : Γ.ι → ℕ} (ha : Poly Γ a) (hn : PolyU Γ n) (h1 : Known ha.ring_one_of := by poly) :
    Poly Γ fun i => a i ^ n i := by
  refine seq (fun i j => a i ^ j) (fun i _ x => x * a i) hn (Poly.congr h1 (by simp)) (fun _ _ _ => pow_succ ..)
    (var.snd.ring_mul ha.weaken) (.htOn h1 (hn.bd.mul ha.leafCount) fun i => ?_)
  refine ((HtOn.elem (a i)).prod _).mono fun _ ⟨j, hj, e⟩ => ⟨.replicate j (a i), by simpa, ?_, by simpa⟩
  exact fun _ => List.eq_of_mem_replicate

theorem ring_eq (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i = b i := have := PRing.inj (R := R); ha.eq hb

theorem ring_nsmul {n : Γ.ι → ℕ} (hn : Poly Γ n) (ha : Poly Γ a) (h1 : Known ha.ring_one_of := by poly) :
    Poly Γ fun i => n i • a i := by
  simp only [nsmul_eq_mul]
  refine resize_htOn h1 (hn.leafCount.add ha.leafCount) (fun i => ?_)
    ((Poly.ring_natCast h1 hn).ring_mul ha h1)
  exact ((HtOn.natCast (lt_two_pow_leafCount _).le).mono fun _ e => ⟨_, le_rfl, e⟩).mul_elem _

variable {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, Enc (K i)] [PField K] {a b : ∀ i, K i}

theorem field_inv (ha : Poly Γ a) (h1 : Known ha.ring_one_of := by poly) : Poly Γ fun i => (a i)⁻¹ :=
  PField.inv.callRing (f := fun _ p => p⁻¹) (π := id) ha (Poly.leafCount h1)

theorem field_div (ha : Poly Γ a) (hb : Poly Γ b) (h1 : Known ha.ring_one_of := by poly) : Poly Γ fun i => a i / b i :=
  (ha.ring_mul (hb.field_inv h1) h1).congr fun _ => (div_eq_mul_inv ..).symm

theorem field_ratCast {q : Γ.ι → ℚ} (h1 : Poly Γ fun i => (1 : K i)) (hq : Poly Γ q) : Poly Γ fun i => (q i : K i) := by
  have parts : Poly Γ fun i => ((q i).num, (q i).den) := hq
  refine resize_htOn h1 hq.leafCount (fun _ => .ratCast _) (congr ?_ fun _ => (Rat.cast_def _).symm)
  exact field_div (h1.ring_intCast parts.fst) (h1.ring_natCast parts.snd)

theorem field_qsmul {q : Γ.ι → ℚ} (hq : Poly Γ q) (ha : Poly Γ a) (h1 : Known ha.ring_one_of := by poly) :
    Poly Γ fun i => q i • a i := by
  simp only [Rat.smul_def]
  exact resize_htOn h1 (hq.leafCount.add ha.leafCount) (fun i => (HtOn.ratCast _).mul_elem _)
    ((Poly.field_ratCast h1 hq).ring_mul ha h1)

attribute [poly low] ring_add ring_mul ring_neg ring_sub ring_zero ring_natCast ring_ofNat ring_intCast ring_pow
  ring_nsmul field_inv field_div field_ratCast field_qsmul

end Poly

end Rules

/-- The programs of `K` compute in a ring whose elements are written as elements of `K`. -/
theorem PRing.of_written {ι : Type} {A K : ι → Type} [∀ i, CommRing (A i)] [∀ i, Enc (A i)] [∀ i, Height (A i)]
    [∀ i, Enc.Injective (A i)] [∀ i, CommRing (K i)] [∀ i, Enc (K i)] [h : PRing K] (f : ∀ i, A i →+* K i)
    (written : ∀ i a, enc a = enc (f i a)) : PRing A where
  height _ := ⟨inferInstance⟩
  inj _ := inferInstance
  add :=
    have h := Poly.ringVar (R := A) (β := fun i => A i × A i)
    ((h.fst.of_enc fun _ => written ..).ring_add (h.snd.of_enc fun _ => written ..)).of_enc fun _ => by
      rw [written, map_add]
  mul :=
    have h := Poly.ringVar (R := A) (β := fun i => A i × A i)
    ((h.fst.of_enc fun _ => written ..).ring_mul (h.snd.of_enc fun _ => written ..)).of_enc fun _ => by
      rw [written, map_mul]
  neg := ((Poly.ringVar (R := A) (β := A)).of_enc fun _ => written ..).ring_neg.of_enc fun _ => by rw [written, map_neg]
  one := ((Poly.famVar (β := A)).of_enc fun _ => written ..).ring_one_of.of_enc fun _ => by rw [written, map_one]

end QL
