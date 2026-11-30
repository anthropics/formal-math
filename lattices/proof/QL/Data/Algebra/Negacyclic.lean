/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Read.Decode
import QL.Data.Matrix.Det
public import QL.Data.Matrix.Low
public import QL.Algebra.Negacyclic.Product
import QL.Algebra.Negacyclic.Norm
public import QL.Algebra.Negacyclic.Mod

/-! # The rings `S[X]/(X^N + 1)`: encoding by coefficients, arithmetic in polynomial time, sizes -/

public section

namespace QL

open Negacyclic

section
variable {S : Type} [CommRing S] [Enc S] {N : ℕ} [NeZero N]

instance [Enc.Injective S] : Enc.Injective (Negacyclic S N) := .of_comp coefficients_injective fun _ => rfl

/-- Integral coefficients, and the sum of the absolute values of the coefficients. -/
theorem Negacyclic.nonempty_height [H : Height S] : Nonempty (Height (Negacyclic S N)) := by
  have one (j) : coefficients (1 : Negacyclic S N) j = 1 ∨ coefficients (1 : Negacyclic S N) j = 0 := by
    rw [coefficients_one, Pi.single_apply]; split_ifs <;> simp
  have le (a : Negacyclic S N) (j) : H.nrm (coefficients a j) ≤ ∑ j, H.nrm (coefficients a j) :=
    Finset.single_le_sum (f := fun j => H.nrm (coefficients a j)) (fun _ _ => apply_nonneg _ _) (Finset.mem_univ j)
  refine ⟨{
    int := { carrier := {a | ∀ j, coefficients a j ∈ H.int}
             mul_mem' := fun {a b} ha hb j => coefficients_mul a b j ▸ sum_mem fun i _ => by
               split_ifs; exacts [mul_mem (ha _) (hb _), neg_mem (mul_mem (ha _) (hb _))]
             one_mem' := fun j => by rcases one j with e | e <;> simp [e]
             add_mem' := fun {a b} ha hb j => map_add coefficients a b ▸ add_mem (ha j) (hb j)
             zero_mem' := fun j => by simp
             neg_mem' := fun {a} ha j => map_neg coefficients a ▸ neg_mem (ha j) }
    nrm := { toFun a := ∑ j, H.nrm (coefficients a j)
             map_zero' := by simp
             add_le' := fun a b => by
               simpa [← Finset.sum_add_distrib] using Finset.sum_le_sum fun j _ => map_add_le_add H.nrm _ _
             neg' := by simp
             mul_le' := fun a b => ?_ }
    nrm_one := ?_, exists_den := fun a => ?_, nrm_le := fun a => ?_, bits_le := fun a y d M hd ha hM => ?_
    nrm_le_mul :=
      fun a d hd => show ∑ j, H.nrm (coefficients a j) ≤ ∑ j, H.nrm (coefficients ((d : Negacyclic S N) * a) j) from
      Finset.sum_le_sum fun j _ => coefficients_natCast_mul d a j ▸ H.nrm_le_mul _ d hd }⟩
  · refine (Finset.sum_le_sum (g := fun j => ∑ i, H.nrm (coefficients a i) * H.nrm (coefficients b (j - i))) fun j _ =>
      ?_).trans_eq ?_
    · rw [coefficients_mul]
      refine (Finset.le_sum_of_subadditive H.nrm (map_zero _).le (map_add_le_add _) _ _).trans
        (Finset.sum_le_sum fun i _ => ?_)
      split_ifs <;> simpa using map_mul_le_mul H.nrm _ _
    · rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← Finset.mul_sum, ← (Equiv.subRight i).sum_comp fun j => H.nrm (coefficients b j)]; rfl
  · change ∑ j, H.nrm (coefficients (1 : Negacyclic S N) j) ≤ 1
    simpa [coefficients_one, Pi.single_apply, apply_ite H.nrm] using H.nrm_one
  · obtain ⟨d, h0, hd, e⟩ := HtOn.values a.coefficients
    exact ⟨d, h0, hd, fun j => coefficients_natCast_mul d a j ▸ (e _ ⟨j, rfl⟩).den⟩
  · change ∑ j, H.nrm (coefficients a j) ≤ 2 ^ leafCount a.coefficients
    rw [leafCount_fun, Enumeration.sum_map_list, pow_add]
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => (H.nrm_le _).trans (pow_le_pow_right₀ one_le_two
      (Finset.single_le_sum (f := fun j => leafCount (coefficients a j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)))).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact_mod_cast ((Enumeration.card_eq _).ge.trans (length_lt_leafCount _).le).trans Nat.lt_two_pow_self.le
  · change leafCount a.coefficients ≤ 12 * leafCount y.coefficients * _
    rw [leafCount_fun, leafCount_fun, Enumeration.sum_map_list, Enumeration.sum_map_list, mul_add 12, add_mul,
      Finset.mul_sum,
      Finset.sum_mul]
    refine add_le_add (by nlinarith [Nat.zero_le d.size, Nat.zero_le M.size]) (Finset.sum_le_sum fun j _ => ?_)
    exact H.bits_le _ _ d M hd (coefficients_natCast_mul d a j ▸ ha j) ((le a j).trans hM)

noncomputable instance [Height S] : Height (Negacyclic S N) := Negacyclic.nonempty_height.some

/-! ## Sizes -/

end

variable {Γ : Ctx} {S T : Γ.ι → Type} [∀ i, CommRing (S i)] [∀ i, Enc (S i)] [∀ i, CommRing (T i)] [∀ i, Enc (T i)]
  {N q : Γ.ι → ℕ} [∀ i, NeZero (N i)]

theorem Small.cyc {P : ∀ i, S i → Prop} (hN : PolyU Γ N) (h : Small Γ S P) :
    Small Γ (fun i => Negacyclic (S i) (N i)) fun i a => ∀ j, P i (coefficients a j) :=
  have ⟨_, hm, h⟩ := Small.pi (.fin hN) h; .of_le hm fun i a => h i a.coefficients

theorem Small.cyc_zmod [∀ i, NeZero (q i)] (hN : PolyU Γ N) (hq : Poly Γ q) :
    Small Γ (fun i => NegacyclicMod (N i) (q i)) fun _ _ => True :=
  (Small.cyc hN (.zmod hq)).mono fun _ _ _ _ => trivial

/-- The entries of the matrix of the multiplication by `a` are coefficients of `a`, up to sign. -/
@[poly] theorem Low.cyc_rot [∀ i, Height (S i)] {a : ∀ i, Negacyclic (S i) (N i)} (ha : Poly Γ a) :
    Low Γ fun i => rot (a i) :=
  ⟨_, ha.leafCount, fun i => (HtOn.values (a i).coefficients).imp fun _ h => ⟨h.1, h.2.1, fun _ ⟨j, l, e⟩ => by
    have entry := h.2.2 _ ⟨j - l, rfl⟩
    rw [e.trans (rot_apply ..)]
    split_ifs
    exacts [entry, entry.neg]⟩⟩

namespace Poly

variable {a b : ∀ i, Negacyclic (S i) (N i)} {s : ∀ i, S i}

@[poly] theorem cyc_coef (ha : Poly Γ a) : Poly Γ fun i => (a i).coefficients := ha

theorem of_cyc_coef (ha : Poly Γ fun i => (a i).coefficients) : Poly Γ a := ha

@[poly] theorem cyc_coef_apply {j : ∀ i, Fin (N i)} (ha : Poly Γ a) (hj : Poly Γ j) :
    Poly Γ fun i => (a i).coefficients (j i) :=
  ha.cyc_coef.app hj

@[poly] theorem cyc_ofCoef {v : ∀ i, Fin (N i) → S i} (hv : Poly Γ v) : Poly Γ fun i => ofCoefficients (v i) :=
  of_cyc_coef (hv.congr fun _ => (coefficients_ofCoefficients _).symm)

/-- An element shows `N`. -/
@[poly_fwd] theorem cyc_degree (ha : Poly Γ a) : PolyU Γ N := ha.cyc_coef.enum_of_fun.enumCard.of_enc fun _ => by simp

@[poly] theorem cyc_map {f : ∀ i, S i →+* T i} (ha : Poly Γ a) (hf : Poly (Γ.all S) fun p => f p.1 p.2.1) :
    Poly Γ fun i => Negacyclic.map (f i) (a i) :=
  of_cyc_coef ((ha.cyc_coef.fun_map (φ := fun i => f i) hf).congr fun _ => funext fun _ => (coefficients_map ..).symm)

@[poly high] theorem cyc_red {a : ∀ i, Negacyclic ℤ (N i)} (hq : Poly Γ q) (ha : Poly Γ a) :
    Poly Γ fun i => Negacyclic.reduceCoefficients (q i) (a i) :=
  ha.cyc_map (hq.weaken.zmod_intCast var)

@[poly high] theorem cyc_intCast_rat {a : ∀ i, Negacyclic ℤ (N i)} (ha : Poly Γ a) :
    Poly Γ fun i => Negacyclic.map (Int.castRingHom ℚ) (a i) := ha.cyc_map var.rat_intCast

@[poly] theorem cyc_lift {a : ∀ i, NegacyclicMod (N i) (q i)} (ha : Poly Γ a) : Poly Γ fun i => lift (a i) :=
  cyc_ofCoef (ha.cyc_coef.fun_map (φ := fun _ => ZMod.valMinAbs) var.zmod_valMinAbs)

/-- An element of `R_q` shows `q`. -/
@[poly_fwd] theorem cyc_modulus {a : ∀ i, NegacyclicMod (N i) (q i)} (ha : Poly Γ a) : Poly Γ q :=
  (ha.cyc_coef_apply fin_zero).zmod_modulus

variable [PRing S]

/-- An element shows the ring of its coefficients. -/
@[poly_fwd] theorem cyc_one_of (ha : Poly Γ a) : Poly Γ fun i => (1 : S i) := (ha.cyc_coef_apply fin_zero).ring_one_of

@[poly] theorem cyc_of (hN : PolyU Γ N) (hs : Poly Γ s) :
    Poly Γ fun i => (AdjoinRoot.of _ (s i) : Negacyclic (S i) (N i)) :=
  of_cyc_coef
    ((pi_single (.fin hN) fin_zero hs hs.ring_one_of.ring_zero).congr fun _ => (coefficients_of _).symm)

@[poly] theorem cyc_one (hN : PolyU Γ N) (h1 : Poly Γ fun i => (1 : S i)) :
    Poly Γ fun i => (1 : Negacyclic (S i) (N i)) :=
  (cyc_of hN h1).congr fun _ => map_one _

@[poly] theorem cyc_rot (ha : Poly Γ a) : Poly Γ fun i => rot (a i) := have he := ha.cyc_coef.enum_of_fun
  have hc := ha.weaken.cyc_coef_apply (fin_sub ha.cyc_degree.toPoly.weaken var₁ var₂)
  matrix_ext he he ((ite' (fin_le var₂ var₁) hc hc.ring_neg).congr fun _ => (rot_apply ..).symm)

@[poly] theorem cyc_expand {J K : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
    [∀ i, Enumeration (K i)] [∀ i, Enc (K i)] [∀ i, Enc.Injective (K i)]
    {M : ∀ i, Matrix (J i) (K i) (Negacyclic (S i) (N i))} (hN : PolyU Γ N)
    (hK : PolyEnum Γ K) (hM : Poly Γ M) : Poly Γ fun i => expand (M i) := by
  exact matrix_ext (by poly) (.prod hK (.fin hN))
    (((hM.weaken.mapp var₁.fst var₂.fst).cyc_rot.mapp var₁.snd var₂.snd).congr fun _ => (expand_apply ..).symm)

variable {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]

omit [PRing S] in
@[poly] theorem cyc_ofRows {s : ∀ i, Matrix (J i) (Fin (N i)) (S i)} (hs : Poly Γ s) : Poly Γ fun i => ofRows (s i) :=
  fun_map (φ := fun _ => ofCoefficients) hs var.cyc_ofCoef

omit [PRing S] in
@[poly] theorem cyc_coefVec [∀ i, Enc.Injective (J i)] {v : ∀ i, J i → Negacyclic (S i) (N i)} (hN : PolyU Γ N)
    (hv : Poly Γ v) :
    Poly Γ fun i => rowsEquiv (v i) :=
  lam (.prod hv.enum_of_fun (.fin hN)) ((hv.weaken.app var.fst).cyc_coef_apply var.snd)

omit [PRing S] in
@[poly] theorem cyc_coefVec_symm [∀ i, Enc.Injective (J i)] {x : ∀ i, J i × Fin (N i) → S i} (hJ : PolyEnum Γ J)
    (hN : PolyU Γ N) (hx : Poly Γ x) : Poly Γ fun i => rowsEquiv.symm (x i) :=
  lam hJ (cyc_ofCoef (lam (PolyEnum.fin hN).weaken (hx.weaken.weaken.app (var.weaken.mk var))))

theorem cyc_mul (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i * b i :=
  of_cyc_coef ((mulVec ha.cyc_one_of ha.cyc_rot hb.cyc_coef).congr fun _ => rot_mulVec ..)

theorem cyc_add (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i + b i :=
  of_cyc_coef ((pi_add ha.cyc_coef hb.cyc_coef (var.fst.ring_add var.snd)).congr fun _ => (map_add ..).symm)

theorem cyc_neg (ha : Poly Γ a) : Poly Γ fun i => -a i :=
  of_cyc_coef ((pi_neg ha.cyc_coef var.ring_neg).congr fun _ => (map_neg ..).symm)

/-- Multiplication by `X`. -/
@[poly] theorem cyc_zeta_mul (ha : Poly Γ a) : Poly Γ fun i => zeta (S i) (N i) * a i := by
  refine of_cyc_coef (lam ha.cyc_coef.enum_of_fun ?_)
  have hN := ha.cyc_degree.toPoly
  refine .congr ?_ fun _ => (coefficients_zeta_mul ..).symm
  exact have hc := ha.weaken.cyc_coef_apply (fin_sub hN.weaken var (fin_ofNat hN.weaken (const 1)))
    ite' (var.eq fin_zero) hc.ring_neg hc

@[poly] theorem cyc_zeta (hN : PolyU Γ N) (h1 : Poly Γ fun i => (1 : S i)) : Poly Γ fun i => zeta (S i) (N i) :=
  (cyc_one hN h1).cyc_zeta_mul.congr fun _ => mul_one _

/-- The inverse (zero for a non-unit), from that of the ring of coefficients. -/
theorem cyc_inverse_of (ha : Poly Γ a) (h : Poly (Γ.all S) fun p => Ring.inverse p.2.1) :
    Poly Γ fun i => Ring.inverse (a i) := by
  have table := ha.cyc_rot
  have h1 := ha.cyc_one_of
  exact of_cyc_coef ((mulVec h1 (table.matrix_inv_of (h.cut (det h1 table) fun _ => trivial))
    (pi_single ha.cyc_coef.enum_of_fun fin_zero h1 h1.ring_zero)).congr fun _ => (coefficients_inverse _).symm)

end Poly

instance {ι : Type} {S : ι → Type} [∀ i, CommRing (S i)] [∀ i, Enc (S i)] [PRing S] [∀ i, Height (S i)] {N : ι → ℕ}
  [∀ i, NeZero (N i)] : PRing fun i => Negacyclic (S i) (N i) where
  height _ := nonempty_height
  inj i := have := PRing.inj (R := S) i; inferInstance
  add := Poly.cyc_add Poly.ringVar.fst Poly.ringVar.snd
  mul := Poly.cyc_mul Poly.ringVar.fst Poly.ringVar.snd
  neg := Poly.cyc_neg Poly.ringVar
  one := Poly.cyc_one (Γ := .fam fun i => Negacyclic (S i) (N i)) Poly.famVar.cyc_degree Poly.famVar.cyc_one_of

namespace Poly

section
variable {a : ∀ i, NegacyclicMod (N i) (q i)} {b : ∀ i, Negacyclic ℚ (N i)}

@[poly] theorem cyc_zmod_inverse (ha : Poly Γ a) : Poly Γ fun i => Ring.inverse (a i) :=
  ha.cyc_inverse_of var.zmod_inverse
@[poly] theorem cyc_rat_inverse (hb : Poly Γ b) : Poly Γ fun i => Ring.inverse (b i) :=
  hb.cyc_inverse_of (var.rat_inv.congr fun _ => (Ring.inverse_eq_inv _).symm)

variable {J : Γ.ι → Type} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
  [∀ i, Enc.Injective (J i)] [∀ i, NeZero (q i)] {A : ∀ i, Matrix (J i) (J i) (NegacyclicMod (N i) (q i))}
  (hN : PolyU Γ N) (hq : Poly Γ q) (hA : Poly Γ A)
include hN hq hA

private theorem cyc_det : Poly Γ fun i => (A i).det :=
  (det (cyc_one hN hq.zmod_one) hA).resize_small (.cyc_zmod hN hq) fun _ => trivial

/-- The inverse of a matrix over `R_q` (zero if there is none). -/
@[poly] theorem cyc_matrix_inv : Poly Γ fun i => (A i)⁻¹ := by
  have inverse := (cyc_det hN hq hA).cyc_zmod_inverse.resize_small (.cyc_zmod hN hq) fun _ => trivial
  exact (hA.matrix_inv_of inverse (cyc_one hN hq.zmod_one).weaken).resize_shape hA (.cyc_zmod hN hq) fun _ _ _ =>
    trivial

end

end Poly

end QL
