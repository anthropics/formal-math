/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Ring
public import QL.Tactic.Num.Sign
import QL.Algebra.Basis.Table

/-! # The rings `S[X]/(X^N + 1)`: coefficients, the basis of powers, evaluation at a root -/

public section

namespace QL.Negacyclic

open Polynomial Matrix Module

variable {S T A ι : Type} [CommRing S] [CommRing T] [Ring A] [Algebra S A] {N : ℕ} {z : A}

noncomputable instance : Algebra (Negacyclic ℤ N) (Negacyclic ℚ N) := toRat.toAlgebra

@[simp] theorem map_zeta (f : S →+* T) : map f (zeta S N) = zeta T N := by simp [map]

@[simp] theorem map_of (f : S →+* T) (s : S) : map (N := N) f (AdjoinRoot.of _ s) = AdjoinRoot.of _ (f s) := by
  simp [map]

theorem ofCoefficients_eq_sum (v : Fin N → S) : ofCoefficients v = ∑ j, v j • zeta S N ^ (j : ℕ) := rfl

theorem map_ofCoefficients (f : S →+* T) (v : Fin N → S) :
    map f (ofCoefficients v) = ofCoefficients fun j => f (v j) := by
  simp [ofCoefficients_eq_sum, Algebra.smul_def]

theorem ofCoefficients_eq_mk [DecidableEq S] (v : Fin N → S) : ofCoefficients v = AdjoinRoot.mk _ (ofFn N v) := by
  simp [ofCoefficients_eq_sum, ofFn_eq_sum_monomial, Algebra.smul_def, ← C_mul_X_pow_eq_monomial, ← AdjoinRoot.mk_C,
    ← AdjoinRoot.mk_X]

@[simp] theorem eval_zeta (hz : z ^ N = -1) : eval S hz (zeta S N) = z := aeval_X (R := S) z

theorem eval_ofCoefficients (hz : z ^ N = -1) (v : Fin N → S) :
    eval S hz (ofCoefficients v) = ∑ j, v j • z ^ (j : ℕ) := by
  simp [ofCoefficients_eq_sum]

variable [NeZero N]

theorem coefficients_mk {p : S[X]} (hp : p.degree < N) (j : Fin N) :
    coefficients (AdjoinRoot.mk _ p) j = p.coeff j := by
  nontriviality S
  refine congrArg (coeff · j) ((modByMonic_eq_self_iff (monic S N)).2 ?_)
  rwa [← C_1, degree_X_pow_add_C (NeZero.pos N)]

@[simp] theorem coefficients_ofCoefficients (v : Fin N → S) : coefficients (ofCoefficients v) = v := by
  classical
  funext j
  rw [ofCoefficients_eq_mk, coefficients_mk (ofFn_degree_lt v), ofFn_coeff_eq_val_of_lt v j.2]

@[simp] theorem ofCoefficients_coefficients (a : Negacyclic S N) : ofCoefficients (coefficients a) = a :=
  coefficients_injective (coefficients_ofCoefficients _)

/-- The coefficients as a linear isomorphism. -/
@[expose] noncomputable def coefficientsEquiv (S : Type) [CommRing S] (N : ℕ) [NeZero N] :
    Negacyclic S N ≃ₗ[S] (Fin N → S) where
  __ := coefficients
  invFun := ofCoefficients
  left_inv := ofCoefficients_coefficients
  right_inv := coefficients_ofCoefficients

theorem ofCoefficients_bijective : Function.Bijective (ofCoefficients : (Fin N → S) → Negacyclic S N) :=
  (coefficientsEquiv S N).symm.bijective

@[simp] theorem ofCoefficients_eq_zero {v : Fin N → S} : ofCoefficients v = 0 ↔ v = 0 :=
  (coefficientsEquiv S N).symm.map_eq_zero_iff

@[ext] theorem ext {a b : Negacyclic S N} (h : ∀ j, coefficients a j = coefficients b j) : a = b :=
  coefficients_injective (funext h)

@[simp] theorem coefficients_eq_zero {a : Negacyclic S N} : coefficients a = 0 ↔ a = 0 :=
  (coefficientsEquiv S N).map_eq_zero_iff

@[simp] theorem coefficients_map (f : S →+* T) (a : Negacyclic S N) (j : Fin N) :
    coefficients (map f a) j = f (coefficients a j) := by
  conv_lhs => rw [← ofCoefficients_coefficients a, map_ofCoefficients, coefficients_ofCoefficients]

theorem map_injective {f : S →+* T} (hf : Function.Injective f) : Function.Injective (map (N := N) f) :=
  fun a b h => ext fun j => hf (by simpa using congrArg (coefficients · j) h)

theorem eq_sum (a : Negacyclic S N) : a = ∑ l, coefficients a l • zeta S N ^ (l : ℕ) := by
  rw [← ofCoefficients_eq_sum, ofCoefficients_coefficients]

/-- A subgroup of an `R`-module that is closed under `ζ` is closed under `R`. -/
theorem smul_mem_of_zeta {G : Type} [AddCommGroup G] [Module (Negacyclic ℤ N) G] {L : Submodule ℤ G}
    (h : ∀ x ∈ L, zeta ℤ N • x ∈ L) (r : Negacyclic ℤ N) {x : G} (hx : x ∈ L) : r • x ∈ L := by
  have hp (j : ℕ) : zeta ℤ N ^ j • x ∈ L := by
    induction j with
    | zero => simpa using hx
    | succ j ih => simpa [pow_succ', mul_smul] using h _ ih
  rw [eq_sum r, Finset.sum_smul]
  exact sum_mem fun j _ => by rw [smul_assoc]; exact L.smul_mem _ (hp j)

theorem eval_eq (hz : z ^ N = -1) (a : Negacyclic S N) : eval S hz a = ∑ j, coefficients a j • z ^ (j : ℕ) := by
  rw [← eval_ofCoefficients, ofCoefficients_coefficients]

theorem coefficients_zeta_pow (j : Fin N) : coefficients (zeta S N ^ (j : ℕ)) = Pi.single j 1 := by
  rw [← coefficients_ofCoefficients (Pi.single j 1)]
  simp [ofCoefficients_eq_sum, Pi.single_apply]

theorem coefficients_one : coefficients (1 : Negacyclic S N) = Pi.single 0 1 := by
  simpa using coefficients_zeta_pow (S := S) (0 : Fin N)

theorem coefficients_intCast_zero (z : ℤ) : coefficients (z : Negacyclic S N) 0 = z := by
  simp [← zsmul_one, map_zsmul, coefficients_one, -zsmul_eq_mul]

theorem coefficients_of (s : S) : coefficients (AdjoinRoot.of _ s : Negacyclic S N) = Pi.single 0 s := by
  rw [← AdjoinRoot.algebraMap_eq, Algebra.algebraMap_eq_smul_one, map_smul, coefficients_one,
    ← Pi.single_smul, smul_eq_mul, mul_one]

/-- The basis `1, ζ, …, ζ^(N-1)`. -/
@[expose] noncomputable def basis (S : Type) [CommRing S] (N : ℕ) [NeZero N] : Basis (Fin N) S (Negacyclic S N) :=
  .ofEquivFun (coefficientsEquiv S N)

@[simp] theorem basis_repr (a : Negacyclic S N) (j : Fin N) : (basis S N).repr a j = coefficients a j := rfl

theorem basis_apply (j : Fin N) : basis S N j = zeta S N ^ (j : ℕ) :=
  ext fun i => by rw [← basis_repr, Basis.repr_self_apply, coefficients_zeta_pow, Pi.single_apply,
    if_congr eq_comm rfl rfl]

theorem coefficients_natCast_mul (d : ℕ) (a : Negacyclic S N) (j : Fin N) :
    coefficients ((d : Negacyclic S N) * a) j = d * coefficients a j := equivFun_natCast_mul (basis S N) d a j

instance : Module.Free S (Negacyclic S N) := .of_basis (basis S N)
instance : Module.Finite S (Negacyclic S N) := .of_basis (basis S N)
instance [Countable S] : Countable (Negacyclic S N) := coefficients_injective.countable
instance [Infinite S] : Infinite (Negacyclic S N) := .of_injective _ ofCoefficients_bijective.1

theorem finrank_eq [Nontrivial S] : finrank S (Negacyclic S N) = N := by simpa using finrank_eq_card_basis (basis S N)

theorem natCard_eq : Nat.card (Negacyclic S N) = Nat.card S ^ N := by
  rw [Nat.card_congr (coefficientsEquiv S N).toEquiv, Nat.card_fun, Nat.card_fin]

/-! ## Vectors -/

@[simp] theorem coefficients_ofRows (s : Matrix ι (Fin N) S) (i : ι) : coefficients (ofRows s i) = s i :=
  coefficients_ofCoefficients _

theorem ofRows_injective : Function.Injective (ofRows : Matrix ι (Fin N) S → _) := ofCoefficients_bijective.1.comp_left

/-- All the coefficients of a vector. -/
@[expose] noncomputable def rowsEquiv : (ι → Negacyclic S N) ≃ₗ[S] (ι × Fin N → S) where
  toFun v p := coefficients (v p.1) p.2
  invFun x i := ofCoefficients fun j => x (i, j)
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp
  left_inv v := by ext; simp
  right_inv x := by ext; simp

@[simp] theorem rowsEquiv_apply (v : ι → Negacyclic S N) (p : ι × Fin N) :
    rowsEquiv v p = coefficients (v p.1) p.2 := rfl
@[simp] theorem rowsEquiv_symm_apply (x : ι × Fin N → S) (i : ι) :
    rowsEquiv.symm x i = ofCoefficients fun j => x (i, j) := rfl

/-! ## Rings with a basis `1, z, …, z^(N-1)`, `z^N = -1` -/

section
omit [NeZero N]
variable {B : Type} [Ring B] {b : Basis (Fin N) S A}

/-- The coefficient of `X^j` in `X^e` modulo `X^N + 1`. -/
@[expose] def powCoef (e : ℕ) (j : Fin N) : ℤ := if e % N = j.1 then if e / N % 2 = 0 then 1 else -1 else 0

theorem powCoef_of_lt {e : ℕ} (j : Fin N) (he : e < 2 * N) :
    powCoef e j = if e = j then 1 else if e = j + N then -1 else 0 := by
  have := j.2
  obtain small | large := lt_or_ge e N
  · simp [powCoef, Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small, show e ≠ j + N by omega]
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' large
    simp [powCoef, Nat.mod_eq_of_lt (show c < N by omega), Nat.div_eq_of_lt (show c < N by omega), j.pos,
      show c + N ≠ j by omega]

/-- The coordinates of a power of `z`; the powers may be read in a larger ring `B`. -/
theorem repr_eq_powCoef {f : A →+* B} (inj : Function.Injective f) {z : B} (hz : z ^ N = -1)
    (hb : ∀ k, f (b k) = z ^ (k : ℕ)) {x : A} {e : ℕ} (hx : f x = z ^ e) (j : Fin N) : b.repr x j = powCoef e j := by
  have power : x = (-1) ^ (e / N) * b ⟨e % N, Nat.mod_lt _ j.pos⟩ := inj <| by
    rw [hx, map_mul, map_pow, map_neg, map_one, hb, ← hz, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rcases Nat.even_or_odd (e / N) with even | odd
  · simp [power, powCoef, even.neg_one_pow, Nat.even_iff.1 even, Finsupp.single_apply, Fin.ext_iff]
  · simp [power, powCoef, odd.neg_one_pow, Nat.odd_iff.1 odd, Finsupp.single_apply, Fin.ext_iff, neg_ite]

end

theorem coefficients_pow (e : ℕ) (j : Fin N) : coefficients (zeta S N ^ e) j = powCoef e j :=
  repr_eq_powCoef (f := .id _) Function.injective_id zeta_pow_card basis_apply rfl j

variable {b : Basis (Fin N) S A} (hz : z ^ N = -1) (hb : ∀ k, b k = z ^ (k : ℕ))
include hb

theorem equivFun_eval (a : Negacyclic S N) : b.equivFun (eval S hz a) = coefficients a := by
  simp [eval_eq, ← hb, funext_iff, Finsupp.single_apply]

theorem bijective_eval_of_basis : Function.Bijective (eval S hz) :=
  (b.equivFun.bijective.of_comp_iff' _).1
    ((funext (equivFun_eval hz hb) : _ ∘ _ = _) ▸ (coefficientsEquiv S N).bijective)

end Negacyclic

export Negacyclic (zeta zeta_pow_card reduceVector)

end QL
