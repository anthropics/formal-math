/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Bits.Basic
import QL.LinAlg.Form.Rational
public import QL.P01.Sieve.Group.Signs
public import QLStatement.P01.Lemmas.Groups.SignGroup

/-! # The group `Γ` (Section 2.2)

`Gamma G k` is the paper's `Γ` for `κ = k + 1`. It is written multiplicatively, so its neutral element, the matrix `0`,
is `1`. -/

public section

namespace QL.Sieve

open F2 Matrix Pair

variable {r : ℕ}

/-- `J^♯ / 2^κ J`, in the coordinates of the dual basis: `ℤ^r / 2^κ G ℤ^r`. -/
abbrev Cls (G : Matrix (Fin r) (Fin r) ℤ) (κ : ℕ) : Type := Classes G κ

namespace Gamma

variable {G : Matrix (Fin r) (Fin r) ℤ} {k i : ℕ}

@[simp] theorem one_mat : (1 : Gamma G k).mat = 0 := rfl

theorem two_pow_smul (A : Matrix (Fin r) (Fin r) (ZMod (2 ^ k))) : (2 ^ k : ℕ) • A = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod (2 ^ k)), ZMod.natCast_self, zero_smul]

instance : Fintype (Gamma G k) := .ofEquiv _ ⟨mk, mat, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem ofInt_lift (x : Gamma G k) : ofInt G k x.lift = x := by
  ext a b
  simp [ofInt, lift]

theorem ofInt_mul (x y : Matrix (Fin r) (Fin r) ℤ) :
    ofInt G k x * ofInt G k y = ofInt G k (x + y + 2 • (x * G * y)) := by
  have h (z) : (ofInt G k z).mat = (Int.castRingHom _).mapMatrix z := rfl
  ext1
  rw [mul_mat, h, h, h, map_add, map_add, map_nsmul, map_mul, map_mul]
  rfl

@[simp] theorem ofInt_zero : ofInt G k 0 = 1 := by
  ext a b
  simp [ofInt]

theorem ofInt_eq_iff {x y : Matrix (Fin r) (Fin r) ℤ} :
    ofInt G k x = ofInt G k y ↔ ∃ e, y = x + (2 : ℤ) ^ k • e := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' (a b) : ((2 ^ k : ℕ) : ℤ) ∣ y a b - x a b :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun₂ (congrArg mat h) a b)
    choose e he using h'
    exact ⟨of e, by ext a b; simpa [sub_eq_iff_eq_add'] using he a b⟩
  · rintro ⟨e, rfl⟩
    ext a b
    have : (2 : ZMod (2 ^ k)) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ k)
    simp [ofInt, -zsmul_eq_mul, this]

/-! ## The action on `J^♯ / 2^κ J` (proof of 2.5 (b)) -/

variable {κ : ℕ}

/-- Proof of 2.5 (b): as `X (2^κ J) ⊆ 2^κ J`, the map `X` with the matrix `x` acts on `J^♯ / 2^κ J`, and so does
`1 + 2X`. In the dual basis `X` is `G * x`. -/
@[expose] def onCls (G : Matrix (Fin r) (Fin r) ℤ) (κ : ℕ) : Matrix (Fin r) (Fin r) ℤ →+ Module.End ℤ (Cls G κ) :=
  .mk' (fun x => Submodule.mapQ _ _ (G * x).mulVecLin <| by
      rintro _ ⟨a, rfl⟩
      refine ⟨(x * G) *ᵥ a, ?_⟩
      simp only [mulVecLin_apply, mulVec_mulVec, mul_smul_comm, smul_mul_assoc, mul_assoc])
    fun x y => Submodule.linearMap_qext _ (by ext; simp [mul_add])

theorem onCls_mk (x : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) :
    onCls G κ x (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((G * x) *ᵥ y) := rfl

private theorem ext_mk {A B : Module.End ℤ (Cls G κ)}
    (h : ∀ y, A (Submodule.Quotient.mk y) = B (Submodule.Quotient.mk y)) : A = B :=
  LinearMap.ext (by rintro ⟨y⟩; exact h y)

/-- A map of `J^♯` into `2^κ J` lies in `2^κ 𝔫`. -/
private theorem exists_of_mulVec_mem {A : Matrix (Fin r) (Fin r) ℤ}
    (h : ∀ y, A *ᵥ y ∈ LinearMap.range ((2 : ℤ) ^ κ • G).mulVecLin) : ∃ e, A = (2 : ℤ) ^ κ • (G * e) := by
  choose e he using fun j => h (Pi.single j 1)
  exact ⟨(of e)ᵀ, ext_of_mulVec_single fun j => by
    rw [← he, ← smul_mul_assoc, ← mulVec_mulVec, mulVec_single_one]; rfl⟩

/-- By (a), `x G y` is the matrix of `X Y`. -/
private theorem onCls_mul (x y) : onCls G κ (x * G * y) = onCls G κ x * onCls G κ y :=
  ext_mk fun v => by
    rw [Module.End.mul_apply, onCls_mk, onCls_mk, onCls_mk, ← mulVec_mulVec, matrix_comp]
    simp only [← mulVec_mulVec]

/-- Proof of 2.5 (b): `1 + 2X` and `1 + 2X'` act in the same way if and only if `2 (X - X') J^♯ ⊆ 2^κ J`, … -/
theorem one_add_eq_iff_mem {x x' : Matrix (Fin r) (Fin r) ℤ} : 1 + 2 • onCls G κ x = 1 + 2 • onCls G κ x' ↔
    ∀ y, (2 • (G * x - G * x')) *ᵥ y ∈ LinearMap.range ((2 : ℤ) ^ κ • G).mulVecLin := by
  have e (y) : (2 • onCls G κ x) (Submodule.Quotient.mk y) = (2 • onCls G κ x') (Submodule.Quotient.mk y) ↔
      (2 • (G * x - G * x')) *ᵥ y ∈ LinearMap.range ((2 : ℤ) ^ κ • G).mulVecLin := by
    simp only [LinearMap.smul_apply, onCls_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, smul_sub,
      sub_mulVec, smul_mulVec]
  rw [add_right_inj]
  exact ⟨fun h y => (e y).1 (by rw [h]), fun h => ext_mk fun y => (e y).2 (h y)⟩

private theorem one_add_eq_of_ofInt_eq {x x' : Matrix (Fin r) (Fin r) ℤ} (h : ofInt G k x = ofInt G k x') :
    1 + 2 • onCls G (k + 1) x = 1 + 2 • onCls G (k + 1) x' := by
  obtain ⟨e, rfl⟩ := ofInt_eq_iff.1 h.symm
  refine one_add_eq_iff_mem.2 fun y => ⟨e *ᵥ y, ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec]
  congr 1
  simp only [mul_add, mul_smul_comm, smul_mul_assoc]
  module

/-- … that is, `x ≡ x'` modulo `2^(κ-1)`. -/
theorem one_add_eq_iff (hG : Matrix.PosDef G) {x x' : Matrix (Fin r) (Fin r) ℤ} :
    1 + 2 • onCls G (k + 1) x = 1 + 2 • onCls G (k + 1) x' ↔ ofInt G k x = ofInt G k x' := by
  refine ⟨fun h => ?_, one_add_eq_of_ofInt_eq⟩
  obtain ⟨e, he⟩ := exists_of_mulVec_mem (one_add_eq_iff_mem.1 h)
  refine (ofInt_eq_iff.2 ⟨e, (isRegular hG).left (smul_right_injective _ (two_ne_zero' ℤ) ?_)⟩).symm
  simp only [mul_add, mul_smul_comm]
  linear_combination (norm := module) he

/-- Proof of 2.5 (b): `(1 + 2X)(1 + 2Y) = 1 + 2 (X + Y + 2XY)`, and the matrix of `X + Y + 2XY` is `x * y`. -/
theorem one_add_mul_one_add (x y : Matrix (Fin r) (Fin r) ℤ) :
    (1 + 2 • onCls G κ x) * (1 + 2 • onCls G κ y) = 1 + 2 • onCls G κ (x + y + 2 • (x * G * y)) := by
  rw [map_add, map_add, map_nsmul, onCls_mul]
  noncomm_ring

/-- Proof of 2.5 (b): `(2X)^κ J^♯ ⊆ 2^κ J` for `κ ≥ 1`. -/
theorem two_smul_pow (x : Matrix (Fin r) (Fin r) ℤ) : (2 • onCls G (k + 1) x) ^ (k + 1) = 0 := by
  have e (n : ℕ) (y) :
      (onCls G (k + 1) x ^ n) (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((G * x) ^ n *ᵥ y) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' (onCls G _ x), Module.End.mul_apply, ih, onCls_mk, mulVec_mulVec, ← pow_succ']
  refine ext_mk fun y => ?_
  rw [_root_.smul_pow, LinearMap.smul_apply, e, ← Submodule.Quotient.mk_smul, LinearMap.zero_apply,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨(x * (G * x) ^ k) *ᵥ y, ?_⟩
  rw [mulVecLin_apply, mulVec_mulVec, smul_mul_assoc, ← Matrix.mul_assoc, ← pow_succ', smul_mulVec,
    ← Nat.cast_smul_eq_nsmul ℤ]
  simp

/-- Proof of 2.5 (b): the inverse of `1 + 2X` on `J^♯ / 2^κ J` is `∑ i < κ, (-2X)^i`, … -/
theorem sum_mul_one_add (x : Matrix (Fin r) (Fin r) ℤ) :
    (∑ i ∈ Finset.range (k + 1), (-(2 • onCls G (k + 1) x)) ^ i) * (1 + 2 • onCls G (k + 1) x) = 1 ∧
    (1 + 2 • onCls G (k + 1) x) * ∑ i ∈ Finset.range (k + 1), (-(2 • onCls G (k + 1) x)) ^ i = 1 := by
  have h := geom_sum_mul_neg (-(2 • onCls G (k + 1) x)) (k + 1)
  have h' := mul_neg_geom_sum (-(2 • onCls G (k + 1) x)) (k + 1)
  rw [neg_pow, two_smul_pow, mul_zero, sub_zero, sub_neg_eq_add] at h h'
  exact ⟨h, h'⟩

/-- … which is of the same form. -/
theorem sum_eq_one_add (x : Matrix (Fin r) (Fin r) ℤ) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (-(2 • onCls G κ x)) ^ i =
    1 + 2 • onCls G κ (-((∑ i ∈ Finset.range n, (-(2 • (x * G))) ^ i) * x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [geom_sum_succ, ih, geom_sum_succ]
    generalize ∑ i ∈ Finset.range n, (-(2 • (x * G))) ^ i = s
    have step : -((-(2 • (x * G)) * s + 1) * x) = -x + -(x * G * -(s * x) + x * G * -(s * x)) := by noncomm_ring
    rw [step, map_add, map_neg _ x, map_neg _ (_ + _), map_add, onCls_mul]
    noncomm_ring

/-- The action of an element of `Γ`. -/
@[expose] def act (x : Gamma G k) : Module.End ℤ (Cls G (k + 1)) := 1 + 2 • onCls G (k + 1) x.lift

theorem act_ofInt (x) : act (ofInt G k x) = 1 + 2 • onCls G (k + 1) x := one_add_eq_of_ofInt_eq (ofInt_lift _)

theorem act_injective (hG : Matrix.PosDef G) : (act (G := G) (k := k)).Injective := fun x x' e => by
  rw [← ofInt_lift x, ← ofInt_lift x']
  exact (one_add_eq_iff hG).1 e

theorem act_mul (x y : Gamma G k) : act (x * y) = act x * act y := by
  rw [act.eq_1 x, act.eq_1 y, one_add_mul_one_add, ← act_ofInt, ← ofInt_mul, ofInt_lift, ofInt_lift]

theorem act_one : act (1 : Gamma G k) = 1 := by
  rw [← ofInt_zero, act_ofInt, map_zero, smul_zero, add_zero]

theorem act_inv (x : Gamma G k) :
    act x⁻¹ = ∑ i ∈ Finset.range (k + 1), (-(2 • onCls G (k + 1) x.lift)) ^ i := by
  have cast (z) : (ofInt G k z).mat = (Int.castRingHom _).mapMatrix z := rfl
  have lift : (Int.castRingHom _).mapMatrix x.lift = x.mat := congrArg mat x.ofInt_lift
  rw [sum_eq_one_add, ← act_ofInt]
  congr 1
  ext1
  simp only [cast, map_neg, map_mul, map_sum, map_pow, map_nsmul, lift]
  rfl

/-- PAPER. Lemma 2.5 (b): `Γ` is a group with neutral element `0`, as `x ↦ 1 + 2X` maps it injectively, and compatibly
with products, onto a set of maps that contains the identity and the inverses of its members. -/
theorem isGroup (hG : Matrix.PosDef G) : (∀ x y z : Gamma G k, x * y * z = x * (y * z)) ∧
    (∀ x : Gamma G k, ⟨0⟩ * x = x) ∧ ∀ x : Gamma G k, x⁻¹ * x = ⟨0⟩ :=
  ⟨fun x y z => act_injective hG (by rw [act_mul, act_mul, act_mul, act_mul, mul_assoc]),
    fun x => act_injective hG ((act_mul 1 x).trans (by rw [act_one, one_mul])),
    fun x => act_injective hG ((act_mul ..).trans ((act_inv x ▸ (sum_mul_one_add x.lift).1).trans act_one.symm))⟩

section
instance : DistribMulAction (Gamma G k) (Cls G (k + 1)) where
  smul x := act x
  one_smul := LinearMap.congr_fun act_one
  mul_smul x y := LinearMap.congr_fun (act_mul x y)
  smul_zero x := map_zero (act x)
  smul_add x := map_add (act x)

/-- Lemma 2.5 (b): the class of `x` acts as `1 + 2X`; in the dual basis `X` is `G * x`. -/
theorem ofInt_smul_mk (x : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) :
    ofInt G k x • (Submodule.Quotient.mk y : Cls G (k + 1)) = Submodule.Quotient.mk ((1 + 2 • (G * x)) *ᵥ y) := by
  change act (ofInt G k x) _ = _
  rw [act_ofInt, add_mulVec, one_mulVec, smul_mulVec, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
  rfl

/-- Lemma 2.5 (b): the action is faithful. -/
theorem faithful (hG : Matrix.PosDef G) : FaithfulSMul (Gamma G k) (Cls G (k + 1)) :=
  ⟨fun h => act_injective hG (LinearMap.ext h)⟩

end

/-! ## The layers (proof of 2.5 (c)) -/

/-- `x * z = x + (1 + 2xG) z` -/
private theorem mul_mat_left (x z : Gamma G k) :
    (x * z).mat = x.mat + (1 + 2 • (x.mat * G.map Int.cast)) * z.mat := by
  rw [mul_mat]; noncomm_ring

/-- `z * x = x + z (1 + 2Gx)` -/
private theorem mul_mat_right (x z : Gamma G k) :
    (z * x).mat = x.mat + z.mat * (1 + 2 • (G.map Int.cast * x.mat)) := by
  rw [mul_mat]; noncomm_ring

/-- The matrices `1 + 2xG` and `1 + 2Gx` are invertible modulo `2^(κ-1)`. -/
private theorem isUnit_one_add (A : Matrix (Fin r) (Fin r) (ZMod (2 ^ k))) : IsUnit (1 + 2 • A) :=
  IsNilpotent.isUnit_one_add ⟨k, by rw [_root_.smul_pow, two_pow_smul]⟩

/-- So `x * Γ_i = x + Γ_i` … -/
private theorem exists_mul_left {x y : Gamma G k} :
    (∃ z : Gamma G k, (∃ e, z.mat = 2 ^ i • e) ∧ x * z = y) ↔ ∃ e, y.mat = x.mat + 2 ^ i • e := by
  obtain ⟨U, hU⟩ := isUnit_one_add (x.mat * G.map Int.cast)
  refine ⟨?_, fun ⟨e, he⟩ => ⟨⟨2 ^ i • (↑U⁻¹ * e)⟩, ⟨_, rfl⟩, Gamma.ext ?_⟩⟩
  · rintro ⟨z, ⟨e, he⟩, rfl⟩
    exact ⟨_, by rw [mul_mat_left, he, mul_smul_comm]⟩
  · rw [mul_mat_left, ← hU, mul_smul_comm, Units.mul_inv_cancel_left, he]

/-- … `= Γ_i * x`. -/
private theorem exists_mul_right {x y : Gamma G k} :
    (∃ z : Gamma G k, (∃ e, z.mat = 2 ^ i • e) ∧ z * x = y) ↔ ∃ e, y.mat = x.mat + 2 ^ i • e := by
  obtain ⟨U, hU⟩ := isUnit_one_add (G.map Int.cast * x.mat)
  refine ⟨?_, fun ⟨e, he⟩ => ⟨⟨2 ^ i • (e * ↑U⁻¹)⟩, ⟨_, rfl⟩, Gamma.ext ?_⟩⟩
  · rintro ⟨z, ⟨e, he⟩, rfl⟩
    exact ⟨_, by rw [mul_mat_right, he, smul_mul_assoc]⟩
  · rw [mul_mat_right, ← hU, smul_mul_assoc, Units.inv_mul_cancel_right, he]

/-- For `x ∈ Γ_i` this shows that `Γ_i` is closed under products. -/
private theorem mul_mem_of_dvd {x z : Gamma G k} (hx : ∃ e, x.mat = 2 ^ i • e) (hz : ∃ e, z.mat = 2 ^ i • e) :
    ∃ e, (x * z).mat = 2 ^ i • e :=
  let ⟨e, he⟩ := hx
  let ⟨e', he'⟩ := (exists_mul_left (x := x)).1 ⟨z, hz, rfl⟩
  ⟨e + e', by rw [he', he, smul_add]⟩

@[simp] theorem digit_zero : digit G k i 0 = 1 := by
  ext a b
  simp [digit]

/-- Hence the finite set `Γ_i` is a subgroup. -/
private theorem inv_mem_of_dvd {x : Gamma G k} (hx : ∃ e, x.mat = 2 ^ i • e) : ∃ e, x⁻¹.mat = 2 ^ i • e :=
  let M : Submonoid (Gamma G k) := ⟨⟨{x | ∃ e, x.mat = 2 ^ i • e}, mul_mem_of_dvd⟩, 0, by simp⟩
  (Submonoid.powers_le (P := M)).2 hx (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers x)))

/-- `Γ_i` as a subgroup. -/
@[expose] def layer (G : Matrix (Fin r) (Fin r) ℤ) (k i : ℕ) : Subgroup (Gamma G k) where
  carrier := multiples G k i
  mul_mem' := by exact mul_mem_of_dvd
  one_mem' := ⟨0, by simp⟩
  inv_mem' := by exact inv_mem_of_dvd

theorem mem_layer {x : Gamma G k} : x ∈ layer G k i ↔ ∃ e, x.mat = 2 ^ i • e := Iff.rfl

theorem layer_zero : layer G k 0 = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun x => ⟨x.mat, by simp⟩

theorem layer_self : layer G k k = ⊥ :=
  (Subgroup.eq_bot_iff_forall _).2 fun _ ⟨_, he⟩ => Gamma.ext (he.trans (two_pow_smul _))

theorem layer_anti : Antitone (layer G k) := fun i j hij _ ⟨e, he⟩ =>
  ⟨2 ^ (j - i) • e, by rw [he, smul_smul, ← pow_add, Nat.add_sub_cancel' hij]⟩

/-- Lemma 2.5 (c): `x * Γ_i = x + Γ_i`. -/
theorem inv_mul_mem_layer {x y : Gamma G k} : x⁻¹ * y ∈ layer G k i ↔ ∃ e, y.mat = x.mat + 2 ^ i • e :=
  .trans ⟨fun h => ⟨_, h, mul_inv_cancel_left x y⟩, by rintro ⟨z, hz, rfl⟩; rwa [inv_mul_cancel_left]⟩ exists_mul_left

/-- Lemma 2.5 (c): `Γ_i * x = x + Γ_i`. -/
theorem mul_inv_mem_layer {x y : Gamma G k} : y * x⁻¹ ∈ layer G k i ↔ ∃ e, y.mat = x.mat + 2 ^ i • e :=
  .trans ⟨fun h => ⟨_, h, inv_mul_cancel_right y x⟩, by rintro ⟨z, hz, rfl⟩; rwa [mul_inv_cancel_right]⟩
    exists_mul_right

/-- Lemma 2.5 (c): `Γ_i` is normal, as `x * Γ_i = Γ_i * x`. -/
instance normal_layer : (layer G k i).Normal :=
  ⟨fun z hz x => mul_inv_mem_layer.2 (inv_mul_mem_layer.1 (by rwa [inv_mul_cancel_left]))⟩

/-- If `z ∈ Γ_i`, then `x * z` and `z * x` both lie in `x + z + Γ_(i+1)`. -/
private theorem mul_mat_of_mem_layer {z : Gamma G k} (hz : z ∈ layer G k i) (x : Gamma G k) :
    (∃ e, (x * z).mat = x.mat + z.mat + 2 ^ (i + 1) • e) ∧ ∃ e, (z * x).mat = x.mat + z.mat + 2 ^ (i + 1) • e := by
  obtain ⟨e, he⟩ := hz
  refine ⟨⟨x.mat * G.map Int.cast * e, ?_⟩, e * G.map Int.cast * x.mat, ?_⟩
  · rw [mul_mat, he, mul_smul_comm, smul_smul, pow_succ']
  · rw [mul_mat, he, smul_mul_assoc, smul_mul_assoc, smul_smul, pow_succ', add_comm x.mat]

theorem digit_mem_layer (z : V (r * r)) : digit G k i z ∈ layer G k i := ⟨_, rfl⟩

/-- Lemma 2.5 (c): `z ↦ 2^i z` induces a homomorphism of `𝔽₂^(r × r)` to `Γ_i / Γ_(i+1)`, … -/
theorem digit_add (z z' : V (r * r)) :
    (digit G k i (z + z'))⁻¹ * (digit G k i z * digit G k i z') ∈ layer G k (i + 1) := by
  let m (z : V (r * r)) : Matrix (Fin r) (Fin r) (ZMod (2 ^ k)) := of fun a b => (z (finProdFinEquiv (a, b))).val
  have hm : m z + m z' = m (z + z') + 2 • m (z * z') := by
    have h : ∀ a b : ZMod 2, a.val + b.val = (a + b).val + 2 • (a * b).val := by decide
    ext a b
    simpa [m, -nsmul_eq_mul, two_smul, two_mul] using congrArg (Nat.cast : ℕ → ZMod (2 ^ k)) (h (z _) (z' _))
  obtain ⟨e, he⟩ := (mul_mat_of_mem_layer (digit_mem_layer (G := G) (k := k) (i := i) z') (digit G k i z)).1
  refine inv_mul_mem_layer.2 ⟨m (z * z') + e, he.trans ?_⟩
  change 2 ^ i • m z + 2 ^ i • m z' + _ = 2 ^ i • m (z + z') + _
  linear_combination (norm := module) 2 ^ i • hm

/-- Lemma 2.5 (c): … which is onto … -/
theorem exists_digit {x : Gamma G k} (hx : x ∈ layer G k i) : ∃ z, (digit G k i z)⁻¹ * x ∈ layer G k (i + 1) := by
  obtain ⟨e, he⟩ := hx
  refine ⟨fun c => ((e (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2).val : ZMod 2),
    inv_mul_mem_layer.2 ⟨of fun a b => ((e a b).val / 2 : ℕ), ?_⟩⟩
  rw [he, digit, pow_succ, mul_smul, ← smul_add]
  congr 1
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, of_apply, Equiv.symm_apply_apply, ZMod.val_natCast]
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

/-- Lemma 2.5 (c): … and, for `i ≤ κ - 2`, injective. -/
theorem digit_inj (hi : i < k) {z z' : V (r * r)} :
    (digit G k i z)⁻¹ * digit G k i z' ∈ layer G k (i + 1) ↔ z = z' := by
  refine ⟨fun h => funext fun c => ?_, fun h => by simp [h]⟩
  obtain ⟨e, he⟩ := inv_mul_mem_layer.1 h
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective c
  have h := congrFun₂ he a b
  simp only [digit, Matrix.add_apply, Matrix.smul_apply, of_apply] at h
  generalize z _ = u, z' _ = u' at h ⊢
  rw [← ZMod.natCast_zmod_val (e a b)] at h
  simp only [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_add] at h
  have h := ((ZMod.natCast_eq_natCast_iff ..).1 h).of_dvd (pow_dvd_pow 2 hi)
  rw [Nat.succ_eq_add_one, Nat.modEq_add_modulus_mul_iff, pow_succ,
    Nat.ModEq.mul_left_cancel_iff' (by positivity)] at h
  simpa using ((ZMod.natCast_eq_natCast_iff ..).2 h).symm

/-- Lemma 2.5 (c): `Γ_i / Γ_(i+1)` lies in the center of `Γ / Γ_(i+1)`. -/
theorem commutator_mem_layer {z : Gamma G k} (hz : z ∈ layer G k i) (x : Gamma G k) :
    (x * z)⁻¹ * (z * x) ∈ layer G k (i + 1) := by
  obtain ⟨⟨e, he⟩, e', he'⟩ := mul_mat_of_mem_layer hz x
  exact inv_mul_mem_layer.2 ⟨e' - e, by rw [he, he', smul_sub, add_add_sub_cancel]⟩

/-! ## The subgroup `H` (proof of 2.5 (d)) -/

private theorem ofInt_mul_self (hG : Matrix.PosDef G) {x : Matrix (Fin r) (Fin r) ℤ} (hx : -(x * G) ∈ BB G) :
    ofInt G k x * ofInt G k x = 1 := by
  have h : x * G * x = -x := (isRegular hG).right (by simpa [mul_assoc] using hx.1)
  rw [ofInt_mul, h, two_smul, add_add_add_comm, add_neg_cancel, add_zero, ofInt_zero]

/-- `H` as a subgroup. -/
@[expose] def hidden (k : ℕ) (hG : Matrix.PosDef G) : Subgroup (Gamma G k) where
  carrier := signs G k
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨_, neg_star_mul hG x y ▸ (signs_boolean hG).symmDiff hx hy, ofInt_mul x y⟩
  one_mem' := ⟨0, by simpa using (signs_boolean hG).zero, ofInt_zero.symm⟩
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, inv_eq_of_mul_eq_one_right (ofInt_mul_self hG hx)⟩

variable (hG : Matrix.PosDef G)

include hG in
/-- 2.3 (b) for the map with the matrix `x`. -/
private theorem neg_mem_BB_iff {x : Matrix (Fin r) (Fin r) ℤ} : -(x * G) ∈ BB G ↔ 1 + 2 • (x * G) ∈ Orth G := by
  refine ⟨fun hx => by simpa using ((bijOn_one_sub hG).mapsTo hx).1, fun hx => ?_⟩
  obtain ⟨p, hp, e⟩ := (bijOn_one_sub hG).surjOn ⟨hx, x * G, (mem_nn hG).2 ⟨x, rfl⟩, add_sub_cancel_left ..⟩
  have double : (2 : ℤ) • p = (2 : ℤ) • -(x * G) := by linear_combination (norm := module) -e
  rwa [← smul_right_injective _ two_ne_zero double]

include hG in
/-- Proof of 2.5 (d): if the class of the matrix `x` of `-p` lies in `Γ_1`, then `p ∈ 2𝔫` and `1 - 2p ∈ 1 + 4𝔫`; so
`p = 0` by 2.3 (a). -/
private theorem eq_zero_of_mem_layer (hk : 1 ≤ k) {x : Matrix (Fin r) (Fin r) ℤ} (hx : -(x * G) ∈ BB G)
    (h : ofInt G k x ∈ layer G k 1) : x = 0 := by
  obtain ⟨e, he⟩ := h
  obtain ⟨c, hc⟩ := (ofInt_eq_iff (G := G) (k := k) (x := 2 • (mk e : Gamma G k).lift) (y := x)).1 <| by
    ext a b
    rw [he]
    simp [ofInt, lift, -nsmul_eq_mul, two_smul]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨y, even⟩ : ∃ y, x = 2 • y := ⟨(mk e : Gamma G _).lift + (2 : ℤ) ^ k • c, by rw [hc]; module⟩
  have four : 1 + 2 • (x * G) - 1 = 4 • (y * G) := by
    rw [even, smul_mul_assoc, smul_smul, add_sub_cancel_left]
    rfl
  have trivial := eq_one_of_four hG ((neg_mem_BB_iff hG).1 hx) ⟨_, (mem_nn hG).2 ⟨y, rfl⟩, four⟩
  exact one_add_injective hG (trivial.trans (by simp))

/-- Lemma 2.5 (d): `H` has exponent at most two, … -/
theorem mul_self_of_mem_hidden {g : Gamma G k} (hg : g ∈ hidden k hG) : g * g = 1 := by
  obtain ⟨x, hx, rfl⟩ := hg
  exact ofInt_mul_self hG hx

/-- Lemma 2.5 (d): … so it is an elementary abelian `2`-group. -/
theorem commute_of_mem_hidden {g g' : Gamma G k} (hg : g ∈ hidden k hG) (hg' : g' ∈ hidden k hG) : Commute g g' := by
  have h {a} (ha : a ∈ hidden k hG) : a⁻¹ = a := inv_eq_of_mul_eq_one_right (mul_self_of_mem_hidden hG ha)
  rw [Commute, SemiconjBy, ← h (mul_mem hg hg'), _root_.mul_inv_rev, h hg, h hg']

/-- `H` is isomorphic to the group of the isometries `1 + 2X`; the map is multiplicative by `ofInt_mul`. -/
theorem bijOn_ofInt (hk : 1 ≤ k) :
    Set.BijOn (ofInt G k) {x | 1 + 2 • (x * G) ∈ Orth G} (hidden k hG) := by
  refine ⟨fun x hx => ⟨x, (neg_mem_BB_iff hG).2 hx, rfl⟩, fun x hx y hy e => ?_,
    fun _ ⟨x, hx, e⟩ => ⟨x, (neg_mem_BB_iff hG).1 hx, e.symm⟩⟩
  have hx := (neg_mem_BB_iff hG).2 hx
  have hy := (neg_mem_BB_iff hG).2 hy
  have kernel : x + y + 2 • (x * G * y) = 0 :=
    eq_zero_of_mem_layer hG hk (neg_star_mul hG x y ▸ (signs_boolean hG).symmDiff hx hy)
      (by rw [← ofInt_mul, ← e, ofInt_mul_self hG hx]; exact one_mem _)
  have product : (1 - 2 • -(x * G)) * (1 - 2 • -(y * G)) = 1 := by
    rw [(signs_boolean hG).one_sub_mul hx hy, ← neg_star_mul hG, kernel, zero_mul, neg_zero, smul_zero, sub_zero]
  have same := right_inv_eq_right_inv (one_sub_mul_self hx.1) product
  exact one_add_injective hG (by simpa only [smul_neg, sub_neg_eq_add] using same)

/-- Lemma 2.5 (d): `H` is generated by at most `r` elements, the classes for the atoms (2.3 (c)). -/
theorem exists_closure_eq_hidden : ∃ s : Finset (Gamma G k), s.card ≤ r ∧ Subgroup.closure s = hidden k hG := by
  have hx (p) : ∃ x, p ∈ atoms G → -(x * G) = p := by
    by_cases hp : p ∈ atoms G
    · obtain ⟨x, rfl⟩ := (mem_nn hG).1 hp.1.2.2
      exact ⟨-x, fun _ => by simp⟩
    · exact ⟨0, (hp · |>.elim)⟩
  choose φ hφ using hx
  have hB := signs_boolean hG
  have fin := hB.finite_atoms
  refine ⟨fin.toFinset.image fun p => ofInt G k (φ p), Finset.card_image_le.trans ?_, le_antisymm ?_ ?_⟩
  · simpa [Set.ncard_eq_toFinset_card _ fin] using hB.ncard_atoms_le
  · simp only [Subgroup.closure_le, Finset.coe_image, Set.Finite.coe_toFinset]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, by rw [hφ p hp]; exact hp.1, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, e⟩ : ∃ t : Finset _, ↑t ⊆ atoms G ∧ ∑ a ∈ t, a = -(x * G) :=
      ⟨(fin.sep _).toFinset, by simp, (finsum_mem_eq_finite_toFinset_sum ..).symm.trans (hB.eq_sum_atoms hx).symm⟩
    let Generated p := ∃ y, -(y * G) = p ∧
      ofInt G k y ∈ Subgroup.closure (fin.toFinset.image fun p => ofInt G k (φ p) : Set _)
    have zero : Generated 0 := ⟨0, by simp, by simp⟩
    have atom a (ha : a ∈ atoms G) : Generated a :=
      ⟨_, hφ a ha, Subgroup.subset_closure (by simpa using ⟨a, ha, rfl⟩)⟩
    have product {p q} : Generated p → Generated q → Generated (p + q - 2 • (p * q)) := by
      rintro ⟨y, rfl, hy⟩ ⟨z, rfl, hz⟩
      exact ⟨_, neg_star_mul hG y z, ofInt_mul y z ▸ mul_mem hy hz⟩
    obtain ⟨y, same, mem⟩ := hB.sum_atoms_induction zero atom product ht
    rwa [← (isRegular hG).right (neg_injective (same.trans e))]

/-- Lemma 2.5 (d): `H ∩ Γ_1 = {0}`. -/
theorem hidden_inf_layer_one (hk : 1 ≤ k) : hidden k hG ⊓ layer G k 1 = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 ?_
  rintro _ ⟨⟨x, hx, rfl⟩, h⟩
  rw [eq_zero_of_mem_layer hG hk hx h, ofInt_zero]

end Gamma

/-! ## Lemma 2.5 for maps of `J_ℚ` and for quotient groups -/

open Gamma

variable {k κ : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G)

include hG

/-- `Cls G κ` is `J^♯ / 2^κ J`: two elements of `J^♯` have the same class if and only if they differ by one of
`2^κ J`. -/
theorem mk_eq_mk_iff {n n' : Fin r → ℤ} : (Submodule.Quotient.mk n : Cls G κ) = Submodule.Quotient.mk n' ↔
    ∃ u : Fin r → ℤ, ofDual G n - ofDual G n' = 2 ^ κ • ratV u := by
  refine (Submodule.Quotient.eq _).trans (exists_congr fun u => ?_)
  have e : ofDual G (n - n') = ofDual G n - ofDual G n' := by
    rw [ofDual, ofDual, ofDual, ← mulVec_sub]
    congr 1
    ext
    simp [ratV]
  have e' : ofDual G (((2 : ℤ) ^ κ • G) *ᵥ u) = 2 ^ κ • ratV u := by
    rw [smul_mulVec, ← mulVec_smul, ofDual_mulVec hG]
    ext
    simp [ratV]
  rw [← e, ← e', (ofDual_injective hG).eq_iff, eq_comm, mulVecLin_apply]

/-- A map `h` of `J_ℚ` in the basis `(e_i)` is `h'` in the dual basis. -/
private theorem mulVec_ofDual {h h' : Matrix (Fin r) (Fin r) ℤ} (e : h' * G = G * h) (n : Fin r → ℤ) :
    ratM h *ᵥ ofDual G n = ofDual G (h' *ᵥ n) := by
  have unit : IsUnit (ratM G).det := hG.map_intCast.isUnit_det
  have cast : ratM h' * ratM G = ratM G * ratM h := by simp only [← Matrix.map_mul, e]
  rw [ofDual, ofDual, castVec_mulVec, mulVec_mulVec, mulVec_mulVec,
    ← nonsing_inv_mul_cancel_left _ (ratM h) unit, ← cast, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ unit]

/-- Lemma 2.5 (b): `ofInt_smul_mk` for the map `1 + 2X` of `J_ℚ`. -/
theorem ofInt_smul_of_eq {x n n'} (e : ofDual G n' = ratM (1 + 2 • (toMap hG x).1) *ᵥ ofDual G n) :
    ofInt G k x • (Submodule.Quotient.mk n : Cls G (k + 1)) = Submodule.Quotient.mk n' := by
  rw [mulVec_ofDual hG (h' := 1 + 2 • (G * x)) (by rw [coe_toMap]; noncomm_ring), (ofDual_injective hG).eq_iff] at e
  rw [ofInt_smul_mk, e]

omit hG in
/-- Lemma 2.5 (c): `digit_add`, `exists_digit` and `digit_inj` as an isomorphism of groups. -/
theorem exists_layer_equiv {i : ℕ} (hi : i < k) :
    ∃ φ : Multiplicative (V (r * r)) ≃* layer G k i ⧸ (layer G k (i + 1)).subgroupOf (layer G k i),
      ∀ z, φ (.ofAdd z) = QuotientGroup.mk ⟨digit G k i z, digit_mem_layer z⟩ := by
  let φ : Multiplicative (V (r * r)) →* layer G k i ⧸ (layer G k (i + 1)).subgroupOf (layer G k i) :=
    .mk' (fun z => QuotientGroup.mk ⟨digit G k i z.toAdd, digit_mem_layer _⟩) fun z z' =>
      QuotientGroup.eq.2 (digit_add z.toAdd z'.toAdd)
  refine ⟨.ofBijective φ ⟨fun z z' e => ?_, ?_⟩, fun _ => rfl⟩
  · have same : (QuotientGroup.mk ⟨_, digit_mem_layer z.toAdd⟩ : layer G k i ⧸ (layer G k (i + 1)).subgroupOf _) =
      QuotientGroup.mk ⟨_, digit_mem_layer z'.toAdd⟩ := e
    exact (digit_inj (G := G) hi).1 (QuotientGroup.eq.1 same :)
  · rintro ⟨x, hx⟩
    exact (exists_digit hx).imp fun z hz => QuotientGroup.eq.2 hz

/-- Lemma 2.5 (d): `H` is isomorphic to the group of the isometries that act trivially on `J^♯ / 2J`. -/
theorem exists_fixing_equiv (hk : 1 ≤ k) : ∃ φ : fixing hG ≃* hidden k hG,
    ∀ h x, h.1.1 = 1 + 2 • (toMap hG x).1 → φ h = ofInt G k x := by
  have inj := one_add_injective hG
  have ex (h : fixing hG) : ∃ x, h.1.1 = 1 + 2 • (x * G) := by
    obtain ⟨X, hX, e⟩ := fixesModTwo_iff.1 h.2.2
    obtain ⟨x, rfl⟩ := (mem_nn hG).1 hX
    exact ⟨x, sub_eq_iff_eq_add'.1 e⟩
  choose x hx using ex
  have b := bijOn_ofInt hG hk
  have mem (h) : 1 + 2 • (x h * G) ∈ Orth G := hx h ▸ h.2.1
  let φ : fixing hG →* hidden k hG := .mk' (fun h => ⟨_, b.mapsTo (mem h)⟩) fun h h' => Subtype.ext <| by
    refine (congrArg _ (inj ((hx _).symm.trans ?_))).trans (ofInt_mul _ _).symm
    rw [Subgroup.coe_mul, Units.val_mul, hx, hx]
    noncomm_ring
  refine ⟨.ofBijective φ ⟨fun h h' e => Subtype.ext (Units.ext ?_), fun g => ?_⟩,
    fun h y e => congrArg (ofInt G k) (inj ((hx h).symm.trans e))⟩
  · rw [hx, hx, b.injOn (mem h) (mem h') (congrArg Subtype.val e)]
  · obtain ⟨y, hy, e⟩ := b.surjOn g.2
    obtain ⟨u, hu⟩ := (isUnit_iff_isUnit_det _).2 (isUnit_det_of_mem_Orth hG hy)
    refine ⟨⟨u, hu ▸ hy, fixesModTwo_iff.2 ⟨_, (mem_nn hG).2 ⟨y, rfl⟩, by simp [hu]⟩⟩, Subtype.ext ?_⟩
    exact (congrArg _ (inj ((hx _).symm.trans hu))).trans e

/-- Lemma 2.5 (d): `H` consists of the elements whose action is induced by an isometry `h` of `J`. If `h`, which is
`(hᵀ)⁻¹` in the dual basis, induces the action of `1 + 2X`, then `(h - 1 - 2X) J^♯ ⊆ 2^κ J`, so `h - 1 ∈ 2𝔫`, and 2.3
(b) applies. -/
theorem mem_hidden_iff_ofDual {g : Gamma G k} :
    g ∈ hidden k hG ↔ ∃ h ∈ Orth G, ∀ n n', ofDual G n' = ratM h *ᵥ ofDual G n →
      g • (Submodule.Quotient.mk n : Cls G (k + 1)) = Submodule.Quotient.mk n' := by
  refine ⟨?_, fun ⟨h, hh, H⟩ => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (neg_mem_BB_iff hG).1 hx, fun _ _ => ofInt_smul_of_eq hG⟩
  have dual : hᵀ⁻¹ * G = G * h := by
    rw [← mem_Orth.1 hh, Matrix.mul_assoc hᵀ, nonsing_inv_mul_cancel_left _ _
      (det_transpose h ▸ isUnit_det_of_mem_Orth hG hh), ← Matrix.mul_assoc, mem_Orth.1 hh]
  rw [← ofInt_lift g] at H ⊢
  obtain ⟨c, hc⟩ := exists_of_mulVec_mem fun y => (sub_mulVec _ _ y).symm ▸ ((Submodule.Quotient.eq _).1
    ((ofInt_smul_mk _ y).symm.trans (H _ _ (mulVec_ofDual hG dual y).symm)) :)
  have inverse : hᵀ⁻¹ = 1 + 2 • (G * (g.lift - (2 : ℤ) ^ k • c)) := by
    rw [mul_sub, mul_smul_comm]
    linear_combination (norm := module) -hc
  have sub_one_mem : h = 1 + 2 • ((g.lift - (2 : ℤ) ^ k • c) * G) := (isRegular hG).left <| by
    simp only [← dual, inverse]
    noncomm_ring
  exact ⟨g.lift - (2 : ℤ) ^ k • c, (neg_mem_BB_iff hG).2 (sub_one_mem ▸ hh), (ofInt_eq_iff.2 ⟨c, by simp⟩).symm⟩

omit hG

theorem card_gamma : Nat.card (Gamma G k) = 2 ^ (r ^ 2 * k) := by
  rw [Nat.card_congr (⟨mat, mk, fun _ => rfl, fun _ => rfl⟩ : Gamma G k ≃ (Fin r → Fin r → ZMod (2 ^ k)))]
  simp only [Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul]
  ring

theorem Gamma.bits_injective : (bits (G := G) (k := k)).Injective := by
  intro x y same
  ext a b
  refine ZMod.ext_of_testBit le_rfl fun l low => ?_
  have parts {m n : ℕ} (p : Fin m × Fin n) : (finProdFinEquiv p).divNat = p.1 ∧ (finProdFinEquiv p).modNat = p.2 :=
    Prod.mk.inj (finProdFinEquiv.symm_apply_apply p)
  simpa only [bits, parts] using congrFun same (finProdFinEquiv (finProdFinEquiv (a, b), ⟨l, low⟩))

/-- After Lemma 2.5: the elements of `Γ` are in bijection with the bit strings of length `r² (κ - 1)`. -/
theorem Gamma.bits_bijective : (bits (G := G) (k := k)).Bijective :=
  (Nat.bijective_iff_injective_and_card _).2 ⟨bits_injective, by rw [card_gamma, sq]; simp⟩

end QL.Sieve
