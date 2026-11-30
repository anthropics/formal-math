/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Two.Keys
public import QL.P01.MLWE.Lattice
import QL.Comb.Digits
import QL.Num.Special.Exp
import Mathlib.Algebra.QuadraticAlgebra.Defs
import QL.P01.MLWE.Data
import QL.Algebra.Negacyclic.Embed

/-! The NTTs of ML-KEM and ML-DSA are isomorphisms of `R_q`; keys are instances of Module-LWE (Section 12.5). -/

public section

namespace QL.KEM

open Finset

variable {n q k l : ℕ} [NeZero n]

@[simp] theorem rows_polys (s : Fin k → Fin n → ℤ) : rows (polys s) = s :=
    funext fun _ => Negacyclic.coefficients_ofCoefficients _

@[simp] theorem polys_rows (s : Fin k → Negacyclic ℤ n) : polys (rows s) = s :=
    funext fun _ => Negacyclic.ofCoefficients_coefficients _

@[simp] theorem coef_polys (t : Fin k → Arr n q) (i) : (polys t i).coefficients = t i :=
    Negacyclic.coefficients_ofCoefficients _

theorem polys_injective : Function.Injective (polys : (Fin k → Arr n q) → _) :=
    Negacyclic.ofCoefficients_bijective.1.comp_left

omit [NeZero n] in
theorem polys_add (t u : Fin k → Arr n q) : polys (t + u) = polys t + polys u :=
  funext fun _ => map_add ..

theorem polys_sub (t u : Fin k → Arr n q) : polys (t - u) = polys t - polys u :=
  funext fun _ => Negacyclic.ext (by simp)

theorem polys_red (s : Fin k → Fin n → ℤ) : polys (DSA.red q s) = reduceVector q (polys s) :=
  funext fun _ => Negacyclic.coefficients_injective (funext fun _ => by simp [DSA.red, polys])

/-- `hat` carries the product of `R_q` to `mul`, and `inv` undoes it. -/
structure IsNTT (hat inv : Arr n q → Arr n q) (mul : Arr n q → Arr n q → Arr n q) : Prop where
  ne_zero : q ≠ 0
  inv_add : ∀ f g, inv (f + g) = inv f + inv g
  inv_hat : ∀ f, inv (hat f) = f
  hat_mul : ∀ x y : NegacyclicMod n q, hat (x * y).coefficients = mul (hat x.coefficients) (hat y.coefficients)

namespace IsNTT

variable {hat inv : Arr n q → Arr n q} {mul : Arr n q → Arr n q → Arr n q} (h : IsNTT hat inv mul)
include h

theorem hat_inv (f : Arr n q) : hat (inv f) = f :=
  have := NeZero.mk h.ne_zero
  Function.LeftInverse.rightInverse_of_surjective h.inv_hat
    (Finite.injective_iff_surjective.1 (Function.LeftInverse.injective h.inv_hat)) f

theorem bijective_inv : Function.Bijective inv := Function.bijective_iff_has_inverse.2 ⟨_, h.hat_inv, h.inv_hat⟩

theorem bijective_matOf : Function.Bijective (matOf inv : (Fin k → Fin l → Arr n q) → _) :=
  (Negacyclic.ofCoefficients_bijective.comp h.bijective_inv).comp_left.comp_left

theorem inv_mul (f g : Arr n q) : inv (mul (hat f) (hat g)) = (ofCoefficients f * ofCoefficients g).coefficients := by
  rw [← h.inv_hat (Negacyclic.coefficients _), h.hat_mul, Negacyclic.coefficients_ofCoefficients,
    Negacyclic.coefficients_ofCoefficients]

/-- `A s` is computed by `NTT⁻¹ (Â ∘ ŝ)`. -/
theorem matOf_mulVec (A : Fin k → Fin l → Arr n q) (s : Fin l → Arr n q) :
    (matOf inv A).mulVec (polys s) = polys fun i => inv (∑ j, mul (A i j) (hat (s j))) := by
  refine funext fun i => Negacyclic.coefficients_injective ?_
  rw [coef_polys, Matrix.mulVec, dotProduct, map_sum]
  refine .symm ((map_sum (AddMonoidHom.mk' inv h.inv_add) ..).trans (sum_congr rfl fun j _ => ?_))
  exact (congrArg (inv <| mul · _) (h.hat_inv _).symm).trans (h.inv_mul ..)

end IsNTT

private theorem ntt_at (ζ : ZMod q) (f : Arr n q) {j c : ℕ} (hj : j < n / 2) (hc : c < 2) :
    (ntt ζ f).at (2 * j + c) = ∑ l ∈ range (n / 2), f.at (2 * l + c) * gamma n ζ j ^ l := by
  have h : (2 * j + c) % n = 2 * j + c := Nat.mod_eq_of_lt (by omega)
  simp only [Arr.at, ntt, Fin.val_ofNat, h, show (2 * j + c) % 2 = c by omega, show (2 * j + c) / 2 = j by omega]

/-- Reversing the bits permutes the numbers below `2^w`. -/
private theorem sum_reverse {M : Type} [AddCommMonoid M] (F : ℕ → M) (w : ℕ) :
    ∑ j ∈ Finset.range (2 ^ w), F (BitVec.ofNat w j).reverse.toNat = ∑ j ∈ Finset.range (2 ^ w), F j := by
  have h (j : ℕ) (hj : j ∈ Finset.range (2 ^ w)) :
      (BitVec.ofNat w (BitVec.ofNat w j).reverse.toNat).reverse.toNat = j := by
    simpa using Nat.mod_eq_of_lt (Finset.mem_range.1 hj)
  exact Finset.sum_nbij' (fun j => (BitVec.ofNat w j).reverse.toNat) (fun j => (BitVec.ofNat w j).reverse.toNat)
    (fun _ _ => Finset.mem_range.2 (BitVec.isLt _)) (fun _ _ => Finset.mem_range.2 (BitVec.isLt _)) h h fun _ _ => rfl

end QL.KEM

namespace QL.DSA

open KEM Finset

/-- `q` is a prime and `ζ` a primitive `2n`-th root of unity modulo `q`, `n = 2^a`. -/
structure IsRoot (a : ℕ) {q : ℕ} (ζ : ZMod q) : Prop where
  prime : q.Prime
  primitive : IsPrimitiveRoot ζ (2 * 2 ^ a)

namespace IsRoot

variable {a q k l : ℕ} {ζ : ZMod q} (h : IsRoot a ζ)
include h

private theorem gamma_pow (i : ℕ) : gamma (2 * 2 ^ a) ζ i ^ 2 ^ a = -1 :=
  have := Fact.mk h.prime
  h.primitive.odd_pow_pow (by positivity) _

/-- The orthogonality relations. -/
private theorem sum_gamma {l t : ℕ} (hl : l < 2 ^ a) (ht : t < 2 ^ a) :
    ∑ j ∈ range (2 ^ a), gamma (2 * 2 ^ a) ζ j ^ l * (gamma (2 * 2 ^ a) ζ j)⁻¹ ^ t =
      if l = t then ((2 ^ a : ℕ) : ZMod q) else 0 := by
  have := Fact.mk h.prime
  rw [← h.primitive.sum_odd_pow hl ht, ← sum_reverse fun j => (ζ ^ (2 * j + 1)) ^ l * _]
  unfold gamma
  rw [← pow_succ' 2 a, Nat.log2_two_pow, Nat.add_sub_cancel]

/-- Interpolation at the roots of `X^n + 1`. -/
private theorem inversion (g : ℕ → ZMod q) {t : ℕ} (ht : t < 2 ^ a) : ((2 ^ a : ℕ) : ZMod q)⁻¹ * ∑ j ∈ range (2 ^ a),
    (∑ l ∈ range (2 ^ a), g l * gamma (2 * 2 ^ a) ζ j ^ l) * (gamma (2 * 2 ^ a) ζ j)⁻¹ ^ t = g t := by
  have := Fact.mk h.prime
  have h0 : ((2 ^ a : ℕ) : ZMod q) ≠ 0 := fun h' => h.primitive.neZero'.out (by rw [Nat.cast_mul, h', mul_zero])
  simp only [sum_mul, mul_assoc]
  rw [sum_comm, sum_congr rfl fun l hl => by rw [← mul_sum, h.sum_gamma (mem_range.1 hl) ht]]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, ht, ite_true]
  field_simp

theorem isNTT : IsNTT (n := 2 ^ a) (ntt ζ) (nttInv ζ) (· * ·) where
  ne_zero := h.prime.ne_zero
  inv_add f g := funext fun j => by simp [nttInv, add_mul, mul_add, sum_add_distrib]
  inv_hat f := funext fun i => by
    simpa only [ntt, nttInv, sum_range, Arr.at, Fin.ofNat_val_eq_self] using h.inversion f.at i.2
  hat_mul x y := funext fun i => by
    simpa only [Negacyclic.eval_eq, ntt, Pi.mul_apply, smul_eq_mul] using
      map_mul (Negacyclic.eval (ZMod q) (h.gamma_pow i)) x y

theorem polys_mulVec (A : Fin k → Fin l → Arr (2 ^ a) q) (s : Fin l → Arr (2 ^ a) q) :
    polys (mulVec ζ A s) = (matOf (nttInv ζ) A).mulVec (polys s) := (h.isNTT.matOf_mulVec A s).symm

theorem polys_scale (c : Fin (2 ^ a) → ℤ) (s : Fin k → Arr (2 ^ a) q) :
    polys (scale ζ (fun j => c j) s) = Negacyclic.reduceCoefficients q (ofCoefficients c) • polys s :=
  funext fun _ => Negacyclic.coefficients_injective <| (coef_polys ..).trans <| (h.isNTT.inv_mul ..).trans <|
    congrArg (Negacyclic.coefficients <| · * _) (congrFun (polys_red fun _ : Fin 1 => c) 0)

end IsRoot

end QL.DSA

namespace QL.KEM

open MLWE Euclid Finset

/-- `q` is a prime and `ζ` a primitive `n`-th root of unity modulo `q`, `n = 2^a ≥ 2`. -/
structure IsRoot (a : ℕ) {q : ℕ} (ζ : ZMod q) : Prop where
  one_le : 1 ≤ a
  prime : q.Prime
  primitive : IsPrimitiveRoot ζ (2 ^ a)

namespace IsRoot

variable {a q k : ℕ} {ζ : ZMod q} (h : IsRoot a ζ)
include h

private theorem half : ∃ w, DSA.IsRoot w ζ ∧ 2 * 2 ^ w = 2 ^ a ∧ 2 ^ w = 2 ^ a / 2 := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' h.one_le
  exact ⟨w, ⟨h.prime, pow_succ' 2 w ▸ h.primitive⟩, by omega, by omega⟩

/-- The reduction of an element of `R_q` modulo `X² - γᵢ`. -/
private theorem exists_residue {i : ℕ} (hi : i < 2 ^ a / 2) :
    ∃ φ : NegacyclicMod (2 ^ a) q →ₐ[ZMod q] QuadraticAlgebra (ZMod q) (gamma (2 ^ a) ζ i) 0, ∀ x,
      φ x = ⟨(ntt ζ x.coefficients).at (2 * i + 0), (ntt ζ x.coefficients).at (2 * i + 1)⟩ := by
  obtain ⟨w, hw, h2, e⟩ := h.half
  have hγ := hw.gamma_pow i
  simp only [ntt_at ζ _ hi two_pos, ntt_at ζ _ hi one_lt_two, h2, ← e] at hγ ⊢
  generalize gamma (2 ^ a) ζ i = γ at *
  let ω : QuadraticAlgebra (ZMod q) γ 0 := ⟨0, 1⟩
  have hω (j : ℕ) : ω ^ (2 * j) = ⟨γ ^ j, 0⟩ := by
    rw [pow_mul, show ω ^ 2 = algebraMap (ZMod q) _ γ by ext <;> simp [ω, sq], ← map_pow]
    rfl
  have root : ω ^ 2 ^ a = -1 := by
    rw [← h2, hω, hγ]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  refine ⟨Negacyclic.eval _ root, fun x => ?_⟩
  have e := sum_range (n := 2 ^ a) fun j => x.coefficients (.ofNat _ j) • ω ^ j
  simp only [Fin.ofNat_val_eq_self] at e
  rw [Negacyclic.eval_eq, ← e, congrArg range h2.symm, Finset.sum_range_two_mul]
  ext
  · refine (map_sum (QuadraticAlgebra.reₗ γ 0) _ _).trans (sum_congr rfl fun j _ => ?_)
    simp [pow_succ, hω, ω, Arr.at]
  · refine (map_sum (QuadraticAlgebra.imₗ γ 0) _ _).trans (sum_congr rfl fun j _ => ?_)
    simp [pow_succ, hω, ω, Arr.at]

theorem isNTT : IsNTT (n := 2 ^ a) (ntt ζ) (nttInv ζ) (multiplyNTTs ζ) where
  ne_zero := h.prime.ne_zero
  inv_add f g := funext fun i => by simp [nttInv, Arr.at, add_mul, mul_add, sum_add_distrib]
  inv_hat f := funext fun i => by
    obtain ⟨w, hw, h2, e⟩ := h.half
    have := hw.inversion (fun l => f.at (2 * l + i % 2)) (t := i / 2) (by omega)
    rw [h2, e, Nat.div_add_mod, Arr.at, Fin.ofNat_val_eq_self] at this
    rwa [nttInv, sum_congr rfl fun j hj => by rw [ntt_at ζ f (mem_range.1 hj) (Nat.mod_lt _ two_pos)]]
  hat_mul x y := funext fun i => by
    obtain ⟨w, -, h2, -⟩ := h.half
    obtain ⟨φ, hφ⟩ := h.exists_residue (i := i / 2) (by omega)
    have e := map_mul φ x y
    simp only [hφ, QuadraticAlgebra.mk_mul_mk, QuadraticAlgebra.mk.injEq, add_zero] at e
    have hi (c : ℕ) (hc : 2 * (i / 2) + c = i) (g : Arr (2 ^ a) q) : g i = g.at (2 * (i / 2) + c) := by
      rw [hc, Arr.at, Fin.ofNat_val_eq_self]
    simp only [multiplyNTTs, baseCaseMultiply]
    split_ifs with hp
    · rw [hi 0 (by omega) (ntt ζ _), add_zero, e.1]
      ring
    · rw [hi 1 (by omega) (ntt ζ _), e.2]
      ring

theorem polys_nttVec (s : Fin k → Fin (2 ^ a) → ℤ) : polys (nttInv ζ ∘ nttVec ζ s) = reduceVector q (polys s) :=
  (congrArg polys (funext fun _ => h.isNTT.inv_hat _)).trans (polys_red s)

theorem polys_mulVecNTT (A : Fin k → Fin k → Arr (2 ^ a) q) (s : Fin k → Fin (2 ^ a) → ℤ) :
    polys (nttInv ζ ∘ mulVecNTT ζ A (nttVec ζ s)) = (matOf (nttInv ζ) A).mulVec (reduceVector q (polys s)) := by
  rw [← polys_red, h.isNTT.matOf_mulVec]
  rfl

end IsRoot

end QL.KEM
