/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Angle
import QL.Ket.Operator.Fourier
import QL.Data.Ring.Sum
import QL.Data.Matrix.Low
import QL.Quantum.Stages.Rules.Forms
import QL.Ket.Method.Erase
import QL.Num.ZMod.Basic
public import PaperDetails.Common.Fourier

/-! # The quantum Fourier transform over `(ℤ/2^l)^m` (P01 Construction B.1, operation 4) -/

public section

namespace QL

open Crypto Matrix Ket Real Complex
open scoped Kronecker

variable {J : Type} {l : ℕ}

/-- The binary digits of all coordinates: `x a i` is the digit `a` of the coordinate `i`. -/
@[expose] def digits (l : ℕ) (J : Type) : (J → ZMod (2 ^ l)) ≃ (Fin l → J → ZMod 2) where
  toFun k a i := Bits.ofNat l (k i).val a
  invFun x i := (Bits.val fun a => x a i : ℕ)
  left_inv k := funext fun i => by simp [Bits.val_ofNat]
  right_inv x := funext₂ fun a i => by simp only [ZMod.val_cast_of_lt (Bits.val_lt _), Bits.ofNat_val]

variable [Fintype J] [DecidableEq J]

/-- The angle of the phase shift after the Hadamard gates on the digits `a`. -/
@[expose] def twiddle (a : Fin l) (x : Fin l → J → ZMod 2) : ℚ :=
  -(∑ i, (x a i).val * (Bits.val (fun b => x b i) % 2 ^ (a : ℕ)) : ℕ) / 2 ^ (a + 1 : ℕ)

namespace ByBits

/-- The phase of the digit `a` of the coordinate `i` is shifted by `-2π k / 2^(a + 1)`, where `k` has the lower digits:
one controlled phase shift for each of the `a + 1` bits in which `k` is written. -/
@[expose] noncomputable def twiddleAt (e : ℕ) (a : Fin l) (i : J) :
    Apx (Fin l → J → ZMod 2) (Fin l → J → ZMod 2) Spare :=
  (shiftReg e (a + 1) (fun x => .ofNat _ (Bits.val (fun b => x b i) % 2 ^ (a : ℕ))) fun x => x a i = 1).adj

theorem mat_shiftByLower [Enumeration J] [Enc J] (e : ℕ) (a : Fin l) (i : J) :
    (shiftByLower e a i).mat = (twiddleAt e a i).op := by
  simp only [shiftByLower, Staged.mat_tidy, Staged.mat_onSnd, Staged.mat_adj, Staged.mat_given,
    ← ctl_conjTranspose, mat_shiftBy]
  rfl

variable [Enumeration J] {N : Type} [Fintype N] [DecidableEq N]
  (T : Fin l → J → Apx (Fin l → J → ZMod 2) (Fin l → J → ZMod 2) N)

/-- Hadamard gates on the digits `a`, then the phase shifts `T a i`, coordinate by coordinate. -/
@[expose] noncomputable def fourierRound (a : Fin l) : Apx (Fin l → J → ZMod 2) (Fin l → J → ZMod 2) N :=
  (Apx.prod fun t => T a (Enumeration.equiv J t)).mul
    ((Apx.exact ((piKron fun _ => had) ⊗ₖ 1)).conj (Equiv.funSplitAt a _))

/-- The rounds from the highest digit to the lowest; then the order of the digits is reversed. -/
@[expose] noncomputable def fourierOf : Apx (J → ZMod (2 ^ l)) (J → ZMod (2 ^ l)) N :=
  ((Apx.exact (funMatrix fun x => x ∘ Fin.rev)).mul (Apx.prod fun s => fourierRound T s.rev)).conj (QL.digits l J)

/-- The transform with the phase shifts of Fact A.10 (b), with the total error `2^(-q)` for each digit. -/
@[expose] noncomputable def fourier (q l : ℕ) (J : Type) [Fintype J] [DecidableEq J] [Enumeration J] :
    Apx (J → ZMod (2 ^ l)) (J → ZMod (2 ^ l)) Spare :=
  fourierOf (twiddleAt (q + Nat.clog 2 (Enumeration.card J)))

/-- `T a i` is meant to shift the phase by `-2π k / 2^(a + 1)` if the digit is one, where `k` has the lower digits. -/
@[expose] def Twiddles : Prop := ∀ a i, (T a i).ideal = diagonal fun x =>
  cexp (2 * π * I * (-((x a i).val * (Bits.val (fun b => x b i) % 2 ^ (a : ℕ)) : ℕ) / 2 ^ (a + 1 : ℕ)))

/-! ### The texts apply these operators -/

section
variable {T} {shift : Fin l → J → Staged ((Fin l → J → ZMod 2) × N) ((Fin l → J → ZMod 2) × N)}
  (h : ∀ a i, (shift a i).mat = (T a i).op)
include h

private theorem mat_fourierDigit (a : Fin l) : (fourierDigit shift a).mat = (fourierRound T a).op := by
  have others (x y : Fin l → J → ZMod 2) :
      Function.update y a 0 = Function.update x a 0 ↔ (fun b : {b // b ≠ a} => y b) = fun b => x b.1 := by
    simp only [funext_iff (α := Fin l), funext_iff (α := {b // b ≠ a}), Function.update_apply, Subtype.forall]
    grind
  simp only [fourierDigit, Staged.mat_seq, Staged.mat_rounds, h]
  refine congrArg (_ * ·) ?_
  ext ⟨y, s⟩ ⟨x, s'⟩
  simp [Apx.conj, Apx.exact, Ket.ctl, piKron, one_apply, others]

theorem mat_fourierBy : (fourierBy shift).mat = (fourierOf T).op := by
  have reverse : funMatrix (fun x : (Fin l → J → ZMod 2) × N => (x.1 ∘ Fin.rev, x.2)) =
      funMatrix (· ∘ Fin.rev) ⊗ₖ 1 := (funMatrix_kronecker_one fun x : Fin l → J → ZMod 2 => x ∘ Fin.rev).symm
  simp only [fourierBy, Staged.mat_through, Staged.mat_seq, Staged.mat_rounds, Staged.mat_map, mat_fourierDigit h,
    reverse]
  rfl

end

theorem mat_fourierTransform [Enc J] (q : ℕ) : (fourierTransform q l J).mat = (fourier q l J).op :=
  mat_fourierBy (mat_shiftByLower _)

end ByBits

open ByBits

private theorem had_apply (u v : ZMod 2) :
    had u v = (√2 : ℂ)⁻¹ * cexp (2 * π * I * (-(u.val * v.val) / 2)) := by
  have : cexp (2 * π * I * (-1 / 2)) = -1 := Eq.trans (congrArg _ (by ring)) exp_neg_pi_mul_I
  obtain rfl | rfl := ZMod.two_cases u <;> obtain rfl | rfl := ZMod.two_cases v <;> simp [had, ZMod.val_one, this]

/-- The state of the digits `b` after `s` rounds on `|x⟩`. -/
private noncomputable def plane (s : ℕ) (x : Fin l → J → ZMod 2) (b : Fin l) : (J → ZMod 2) → ℂ :=
  if b + s < l then ket (x b) else tensorOfFamily fun i t =>
    (√2 : ℂ)⁻¹ * cexp (2 * π * I * (-(Bits.val (fun a => x a i) * t.val) / 2 ^ (b + 1 : ℕ)))

private theorem twiddles_twiddleAt (e : ℕ) : Twiddles (l := l) (J := J) (twiddleAt e) := fun a i => by
  rw [twiddleAt, Apx.adj, ideal_shiftReg, diagonal_conjTranspose]
  refine congrArg diagonal (funext fun x => ?_)
  have low : Bits.val (fun b => x b i) % 2 ^ (a : ℕ) < 2 ^ (a + 1 : ℕ) :=
    (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
  rw [Pi.star_apply, Bits.val_ofNat, Nat.mod_eq_of_lt low]
  obtain u | u := ZMod.two_cases (x a i)
  · simp [u]
  · simp only [u, ite_true, ZMod.val_one, one_mul, star_def, ← exp_conj, map_mul, conj_ofReal, conj_I]
    congr 1
    push_cast
    ring

variable [Enumeration J] {N : Type} [Fintype N] [DecidableEq N]
  {T : Fin l → J → Apx (Fin l → J → ZMod 2) (Fin l → J → ZMod 2) N}

section
variable (hT : Twiddles T)
include hT

private theorem ideal_twiddles (c : Fin l) :
    (Apx.prod fun t => T c (Enumeration.equiv J t)).ideal = diagonal fun z => cexp (2 * π * I * twiddle c z) := by
  simp only [Apx.prod, hT _ _, prodRev_diagonal, ← Complex.exp_sum, ← Finset.mul_sum]
  refine congrArg diagonal (funext fun z => ?_)
  rw [(Enumeration.equiv J).sum_comp fun i =>
    (-((z c i).val * (Bits.val (fun b => z b i) % 2 ^ (c : ℕ)) : ℕ) / 2 ^ (c + 1 : ℕ) : ℂ)]
  simp [twiddle, Finset.sum_div, neg_div, -ZMod.natCast_val]

private theorem ideal_fourierRound (c : Fin l) : (fourierRound T c).ideal =
    (diagonal fun z => cexp (2 * π * I * twiddle (J := J) c z)) * piKron fun b => if b = c then piKron fun _ => had
      else 1 := by
  refine congrArg₂ (· * ·) (ideal_twiddles hT c) ?_
  ext y x
  refine .trans ?_ (Fintype.prod_eq_mul_prod_subtype_ne _ c).symm
  have (b : {b // b ≠ c}) : b.1 = c ↔ False := iff_false_intro b.2
  simp [Apx.conj, Apx.exact, one_apply, funext_iff (α := {b // b ≠ c}), this, Finset.prod_boole]

private theorem fourierRound_mulVec {s : ℕ} {c : Fin l} (h : c + s + 1 = l) (x : Fin l → J → ZMod 2) :
    (fourierRound T c).ideal *ᵥ tensorOfFamily (plane s x) = tensorOfFamily (plane (s + 1) x) := by
  funext z
  have rest : ∏ b ∈ .erase .univ c, ((if b = c then piKron fun _ => had else 1) *ᵥ plane s x b) (z b) =
      ∏ b ∈ .erase .univ c, plane (s + 1) x b (z b) := Finset.prod_congr rfl fun b hb => by
    have := Finset.ne_of_mem_erase hb
    simp only [ite_eq_right this, one_mulVec, plane, show b + s < l ↔ b + (s + 1) < l by omega]
  rw [ideal_fourierRound hT, ← mulVec_mulVec, mulVec_diagonal, piKron_mulVec_tensorOfFamily, tensorOfFamily_apply,
    tensorOfFamily_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ c), ← Finset.mul_prod_erase _ _ (Finset.mem_univ c), rest, ← mul_assoc]
  by_cases e : ∀ b < c, z b = x b
  · rw [plane, plane, ite_eq_left rfl, ite_eq_left (by omega), ite_eq_right (by omega), mulVec_single_one, twiddle]
    simp only [Nat.cast_sum, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Rat.cast_sum, Finset.mul_sum,
      Complex.exp_sum, col_apply, piKron, of_apply, ← Finset.prod_mul_distrib]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    have := congrArg (Nat.cast (R := ℂ)) (Nat.mod_pow_succ ▸ (Bits.val fun a => x a i).mod_add_div (2 ^ (c + 1 : ℕ)))
    beta_reduce
    rw [Bits.val_mod_congr (y := fun a => x a i) fun b hb => congrFun (e b hb) i, had_apply, mul_left_comm,
      ← Complex.exp_add, ← this, ← Bits.val_apply]
    generalize (Bits.val fun a => x a i) / 2 ^ (c + 1 : ℕ) = k
    refine congrArg _ (exp_eq_exp_iff_exists_int.2 ⟨(k * (z c i).val : ℕ), ?_⟩)
    push_cast
    field
  · obtain ⟨b, hb, e⟩ : ∃ b < c, z b ≠ x b := by simpa using e
    rw [Finset.prod_eq_zero (i := b) (by simpa using hb.ne) (by simp [plane, show b + (s + 1) < l by omega, e]),
      mul_zero, mul_zero]

private theorem rounds_mulVec {s : ℕ} (h : s ≤ l) (x : Fin l → J → ZMod 2) :
    (prodRev fun t : Fin s => (fourierRound T (t.castLE h).rev).ideal) *ᵥ ket x = tensorOfFamily (plane s x) := by
  induction s with
  | zero => rw [prodRev_zero, one_mulVec, ket, ← tensorOfFamily_single]; exact congrArg _ (funext fun b =>
      (ite_eq_left b.2).symm)
  | succ s ih =>
    rw [prodRev_succ_last, ← mulVec_mulVec,
      ← fourierRound_mulVec hT (c := (Fin.last s).castLE h |>.rev) (by simp; omega)]
    exact congrArg _ (ih (by omega))

theorem ByBits.ideal_fourierOf : (fourierOf T).ideal = fourierMatrix (2 ^ l) J := by
  ext j k
  have := congrFun (rounds_mulVec hT le_rfl (QL.digits l J k)) (QL.digits l J j ∘ Fin.rev)
  rw [mulVec_single_one] at this
  refine ((congrFun (funMatrix_mulVec (g := (· ∘ Fin.rev)) (fun _ => by ext; simp) (fun _ => by ext; simp) _) _).trans
    this).trans ?_
  simp only [tensorOfFamily_apply, plane, Nat.not_lt.2 (Nat.le_add_left ..), ite_false, fourierMatrix_eq_piKron]
  refine Finset.prod_comm.trans (Finset.prod_congr rfl fun i _ => ?_)
  have e : -(k i * j i) = (-((k i).val * (j i).val) : ℤ) := by simp
  have v (k : J → ZMod (2 ^ l)) : (k i).val = Bits.val fun a => QL.digits l J k a i :=
    ((Bits.val_ofNat ..).trans (Nat.mod_eq_of_lt (ZMod.val_lt _))).symm
  simp only [dft₁, of_apply, Finset.prod_mul_distrib, ← Complex.exp_sum]
  rw [e, ZMod.stdAddChar_coe, ← v, v j, Bits.val, ← Equiv.sum_comp Fin.revPerm fun b => ((_ * _ : ℕ))]
  congr 1
  · rw [Nat.cast_pow, show ((2 : ℕ) ^ l : ℝ) = (√2 ^ l) ^ 2 by rw [pow_right_comm]; simp, Real.sqrt_sq (by positivity)]
    simp
  · simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Int.cast_sum, Finset.sum_div, mul_div_assoc]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
    have : (2 ^ l : ℂ) = 2 ^ (b.rev : ℕ) * 2 ^ (b + 1 : ℕ) := by
      rw [← pow_add, Fin.val_rev]
      congr 1
      omega
    push_cast [Function.comp_apply, Fin.revPerm_apply, this]
    field_simp

end

theorem ByBits.ideal_fourier (n : ℕ) : (fourier n l J).ideal = fourierMatrix (2 ^ l) J :=
  ideal_fourierOf (twiddles_twiddleAt _)

/-- The errors of the phase shifts add up. -/
theorem ByBits.good_fourierOf [Zero N] {ε : Fin l → ℝ} (h : ∀ a i, (T a i).Good (ε a)) :
    (fourierOf T).Good (Enumeration.card J * ∑ a, ε a) := by
  have round (a : Fin l) : (fourierRound T a).Good (Enumeration.card J * ε a) :=
    ((Apx.Good.prod fun t => h a (Enumeration.equiv J t)).mul
      ((Apx.Good.exact ((isUnitary_piKron fun _ => isUnitary_had).kronecker .one)).conj _)).mono (add_zero _).le
  refine (((Apx.Good.exact (funMatrix_isometry Fin.rev_surjective.injective_comp_right)).mul
    (.prod_sum fun s : Fin l => round s.rev)).conj _).mono (le_of_eq ?_)
  rw [zero_add, ← Finset.mul_sum]
  exact congrArg _ (Equiv.sum_comp Fin.revPerm ε)

theorem ByBits.good_fourier (n : ℕ) : (fourier n l J).Good (l * (16 / 2 ^ n)) := by
  refine (good_fourierOf fun _ _ => (good_shiftReg ..).adj).mono ?_
  rw [Fin.sum_const, nsmul_eq_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ l.cast_nonneg
  grw [mul_half_pow_le (c := n) (Nat.cast_le_two_pow_clog _) (add_comm ..).le, inv_pow, inv_eq_one_div]
  gcongr; norm_num

section
variable {Γ : Ctx} {l : Γ.ι → ℕ} {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
  {x : ∀ i, Fin (l i) → J i → ZMod 2}

private theorem Small.plane (hJ : PolyEnum Γ J) : Small Γ (fun i => J i → ZMod 2) fun _ _ => True :=
  (Small.lam (P := fun _ _ _ => True) hJ (.zmod (.const 2))).mono fun _ _ _ _ => trivial

private theorem Poly.lam_small {α : Γ.ι → Type} [∀ i, Enc (α i)] {f : ∀ i, J i → α i} {n : Γ.ι → ℕ} (hJ : PolyEnum Γ J)
    (hn : PBd Γ n) (e : ∀ i, Enumeration.card (J i) ≤ n i) (hs : Small Γ J fun _ _ => True)
    (hf : Poly (Γ.all J) fun p => f p.1 p.2.1) : Poly Γ f :=
  pairs.1 (hJ.list_map_small (f := fun i j => (j, f i j)) (hn.of_le e) (hs.mono fun _ _ _ => trivial) (var.mk hf).ofAll)

private theorem Poly.map_small {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {f : ∀ i, J i → α i}
    {φ : ∀ i, α i → β i} {n : Γ.ι → ℕ} (hf : Poly Γ f) (hn : PBd Γ n) (e : ∀ i, Enumeration.card (J i) ≤ n i)
    (hJ : Small Γ J fun _ _ => True) (hα : Small Γ α fun _ _ => True) (hφ : Poly (Γ.all α) fun p => φ p.1 p.2.1) :
    Poly Γ fun i j => φ i (f i j) :=
  pairs.1 <| ((pairs.2 hf).list_map_small (f := fun i p => (p.1, φ i p.2))
    (hn.of_le fun i => (List.length_map _).trans_le (e i))
    ((hJ.prod hα).mono fun _ _ _ => ⟨trivial, trivial⟩)
    (var.fst.mk (hφ.atExt var.snd fun _ => trivial))).congr fun _ => List.map_map

private theorem Poly.digit {k : ∀ i, J i → ZMod (2 ^ l i)} {a : ∀ i, Fin (l i)} (hl : PolyU Γ l) (hJ : PolyEnum Γ J)
    (hk : Poly Γ k) (ha : Poly Γ a) : Poly Γ fun i j => Bits.ofNat (l i) (k i j).val (a i) :=
  map_small (φ := fun i (z : ZMod (2 ^ l i)) => Bits.ofNat (l i) z.val (a i)) hk hJ.enumCard.bd (fun _ => le_rfl)
    hJ.small
    (.zmod ((const 2).nat_pow hl)) ((((var.zmod_val.nat_bits.list_getElem?_un
      (ha.un_fin_val hl.bd).weaken).option_getD (const false)).eq_true.ite' (const 1) (const 0)).congr fun _ => by
        simp [Bits.ofNat, Nat.testBit_eq_inth, List.getI, List.getD_eq_getElem?_getD])

private theorem Poly.column [∀ i, Enc.Injective (J i)] {k : ∀ i, J i} (hl : PBd Γ l) (hJ : PolyEnum Γ J) (hx : Poly Γ x)
    (hk : Poly Γ k) : Poly Γ fun i => Bits.val fun a => x i a (k i) :=
  have h : Poly (Γ.all fun i => J i → ZMod 2) fun p => p.2.1 (k p.1) := hk.var_app
  have h' : Poly Γ fun i a => x i a (k i) := map_small (φ := fun i (y : J i → ZMod 2) => y (k i)) hx hl (by simp)
    (.fin hl) (.plane hJ) (h.resize_small (Small.zmod (q := fun _ => 2) (const 2)) fun _ => trivial)
  h'.bits_val.resize_small (.nat_le_two_pow hl) fun _ => (Bits.val_lt _).le

private theorem Poly.digits {k : ∀ i, J i → ZMod (2 ^ l i)} (hl : PolyU Γ l) (hJ : PolyEnum Γ J) (hk : Poly Γ k) :
    Poly Γ fun i => digits (l i) (J i) (k i) :=
  lam_small (.fin hl) hl.bd (by simp) (.fin hl.bd) (digit hl.weaken hJ.weaken hk.weaken var)

private theorem Poly.digits_symm [∀ i, Enc.Injective (J i)] (hl : PolyU Γ l) (hJ : PolyEnum Γ J) (hx : Poly Γ x) :
    Poly Γ fun i => (QL.digits (l i) (J i)).symm (x i) :=
  lam_small hJ hJ.enumCard.bd (fun _ => le_rfl) hJ.small
    (((const 2).nat_pow hl).weaken.zmod_natCast (by poly [column]))

end

variable [Extra]

namespace ByBits

variable {Q : QCtx} {rev : Prop} {e q l : Q.par.ι → ℕ} {J : Q.par.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
  [∀ i, Enc.Injective (J i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (hQ : Q.Ok)
include hQ

section
variable (hl : PolyU Q.par l) (hJ : PolyEnum Q.par J)
include hl hJ

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] hl [Extra] in
/-- One digit of one coordinate is read off the register. -/
theorem poly_digit {a : ∀ i, Fin (l i)} (ha : Poly Q.par a) {k : ∀ i, J i} (hk : Poly Q.par k) :
    Poly (Q.on fun j => Fin (l (Q.π j)) → J (Q.π j) → ZMod 2) fun p => p.2.1 (a (Q.π p.1)) (k (Q.π p.1)) :=
  have hx : Poly (Q.on fun j => Fin (l (Q.π j)) → J (Q.π j) → ZMod 2) fun p => p.2.1 := .var
  ((hx.app (hQ.poly ha).weaken).resize_small (Small.plane (hQ.poly hJ)).weaken fun _ => trivial).app
    (hQ.poly hk).weaken

omit [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
private theorem stg_shiftByLower {a : ∀ i, Fin (l i)} (ha : Poly Q.par a) (he : PolyU Q.par e) {k : ∀ i, J i}
    (hk : Poly Q.par k) : QStg Q rev ⊤ ⊤ fun j => shiftByLower (e (Q.π j)) (a (Q.π j)) (k (Q.π j)) := by
  have hJ' : PolyEnum Q.all fun j => J (Q.π j) := hQ.poly hJ
  have place : PolyU Q.par fun i => (a i : ℕ) := ha.un_fin_val hl.bd
  have hx : Poly (Q.on fun j => Fin (l (Q.π j)) → J (Q.π j) → ZMod 2) fun p => p.2.1 := .var
  have lower := Poly.bits_ofNat (hQ.poly place.un_succ).weaken
    ((Poly.column (hQ.pbd hl.bd).weaken hJ'.weaken hx (hQ.poly hk).weaken).nat_mod
      ((Poly.const 2).nat_pow (hQ.poly place).weaken))
  have digit := poly_digit hQ hJ ha hk
  staged [shiftByLower, stg_shiftBy]

variable [Phase] {N : Q.all.ι → Type} [∀ j, Enc (N j)] [∀ j, Enc.Injective (N j)] (hN : Q.Reg N)
  {shift : ∀ j, Fin (l (Q.π j)) → J (Q.π j) → Staged ((Fin (l (Q.π j)) → J (Q.π j) → ZMod 2) × N j)
    ((Fin (l (Q.π j)) → J (Q.π j) → ZMod 2) × N j)}
include hN

omit [∀ i, Enc.Injective (J i)] in
private theorem stg_fourierDigit {a : ∀ i, Fin (l i)} (ha : Poly Q.par a)
    (shifts : QStg (Q.round fun i => Enumeration.card (J i)) rev ⊤ ⊤
      fun p => shift p.1 (a (Q.π p.1)) (Enumeration.equiv _ ⟨p.2.1.n, p.2.2⟩)) :
    QStg Q rev ⊤ ⊤ fun j => fourierDigit (shift j) (a (Q.π j)) := by
  have ha' : Poly Q.all fun j => a (Q.π j) := hQ.poly ha
  have hJ' : PolyEnum Q.all fun j => J (Q.π j) := hQ.poly hJ
  have plane : Q.Reg fun j => J (Q.π j) → ZMod 2 := .plane hJ'
  have rest : Q.Occ (fun j => Fin (l (Q.π j)) → J (Q.π j) → ZMod 2) fun j x => x (a (Q.π j)) = 0 := by staged
  have gates : QStg Q rev ⊤ ⊤ fun j => .step (piKron fun _ : J (Q.π j) => had) :=
    .unitary (.kron_had hJ hQ) fun _ => mul_eq_one_comm.1 (isUnitary_piKron fun _ => isUnitary_had)
  have hx : Poly (Q.on fun j => Fin (l (Q.π j)) → J (Q.π j) → ZMod 2) fun p => p.2.1 := .var
  have apart : QStg Q True ⊤ (fun j x => x.1 (a (Q.π j)) = 0 ∧ True) fun j =>
      .map fun x : Fin (l (Q.π j)) → J (Q.π j) → ZMod 2 => (Function.update x (a (Q.π j)) 0, x (a (Q.π j))) :=
    .map hQ (by staged) (by staged) (fun j x => Function.update x.1 (a (Q.π j)) x.2)
      ((hx.update ha'.weaken (.pi_zero hJ'.weaken (.const _))).mk
        ((hx.app ha'.weaken).resize_small plane.weaken fun _ => trivial))
      (by poly) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
      fun _ j x ⟨zero, _⟩ => ⟨Function.update x.1 (a (Q.π j)) x.2, trivial,
        fun y => ⟨by rintro rfl; simp, by rintro rfl; simp [← zero]⟩⟩
  exact .seq (.before_all (apart.through (gates.second rest)) hN) (by staged)

/-- The circuit of the Fourier transform, from the circuits of the phase shifts; the digit and the coordinate are
further parameters of these. -/
theorem stg_fourierBy (shifts : QStg (Q.extPar (fun i => Fin (l i) × J i) ⊤) rev ⊤ ⊤
      fun p => shift p.1 p.2.1.1 p.2.1.2) : QStg Q rev ⊤ ⊤ fun j => fourierBy (shift j) := by
  have hl' : PolyU Q.all fun j => l (Q.π j) := hQ.poly hl
  have hJ' : PolyEnum Q.all fun j => J (Q.π j) := hQ.poly hJ
  have twice (j) (x : (Fin (l (Q.π j)) → J (Q.π j) → ZMod 2) × N j) : ((x.1 ∘ Fin.rev) ∘ Fin.rev, x.2) = x := by
    ext <;> simp
  staged [fourierBy, stg_fourierDigit]
  · exact .bijection (f := fun j x => (QL.digits _ _ x.1, x.2)) (fun j y => ((QL.digits _ _).symm y.1, y.2))
      (fun _ _ => by simp) (fun _ _ => by simp) (by poly [Poly.digits])
      (by poly [Poly.digits_symm])
  · exact .involution hQ (by staged) (by poly) twice

end

variable (hq : PolyU Q.par q) (hl : PolyU Q.par l) (hJ : PolyEnum Q.par J)
include hq hl hJ

/-- P01 Construction B.1, operation 4: the circuit of the Fourier transform. -/
theorem stg_fourierTransform : QStg Q rev ⊤ ⊤ fun j => fourierTransform (q (Q.π j)) (l (Q.π j)) (J (Q.π j)) := by
  staged [fourierTransform, stg_fourierBy, stg_shiftByLower]

end ByBits

end QL
