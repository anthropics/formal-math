/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Ideal.Basic
public import QL.Prob.Distance.Fibers
public import QL.Lattice.Euclid.Basic
public import QL.NumberField.Dedekind.Primes
public import QL.Data.Algebra.Described
public import QL.Data.Algebra.House
public import QL.Host.Device.Formats
public import QLStatement.Base.Number.Conjugations
import QL.Data.Matrix.Basic

/-! # Computing in a number field that is given by its multiplication table

The field is `Described`. The hypothesis `h1 : Poly Γ fun i => (1 : K i)` says that the field is known. -/

public section

namespace QL.NumberFields

open NumberField Module Matrix TableAlg Described

section One

variable (K : Type) [Field K] [NumberField K] [Based K]

variable {K}

@[simp] theorem basisQ_apply (i) : basisQ K i = (given (K := K)).o i := by simp [basisQ]

@[simp] theorem coordQ_elt (x : Fin (finrank ℚ K) → ℚ) : coordQ (element (given (K := K)).o x) = x := by
  rw [element_eq]; exact LinearEquiv.apply_symm_apply ..

@[simp] theorem elt_coordQ (x : K) : element (given (K := K)).o (coordQ x) = x := by
  exact (element_eq ..).trans (LinearEquiv.symm_apply_apply ..)

theorem coordQ_coe (x : 𝓞 K) (i) : coordQ (x : K) i = (given (K := K)).o.repr x i := by
  simp [basisQ, Basis.localizationLocalization_repr_algebraMap]

theorem isIntegral_iff_coordQ {x : K} : IsIntegral ℤ x ↔ ∀ i, ∃ z : ℤ, coordQ x i = z := by
  refine ⟨fun h i => ⟨_, coordQ_coe ⟨x, h⟩ i⟩, fun h => ?_⟩
  choose z hz using h
  rw [← elt_coordQ x, element]
  exact IsIntegral.sum _ fun i _ => by
    rw [hz, Int.cast_smul_eq_zsmul]
    exact ((given (K := K)).o i).isIntegral_coe.zsmul _

theorem coordQ_basis_mul (i j l) : coordQ (basisQ K i * basisQ K j) l = mulTable (given (K := K)).o i j l := by
  rw [basisQ_apply, basisQ_apply]
  exact coordQ_coe ((given (K := K)).o i * (given (K := K)).o j) l

/-- The order is the ring of integers. -/
noncomputable scoped instance : Described K (basisQ K) where
  data := enc (given (K := K)).data
  enc_eq _ := rfl
  reduced := inferInstance
  order := (integralClosure ℤ K).toSubring
  mem_order _ := isIntegral_iff_coordQ
  abs_table_le i j l := private by
    rw [← coordQ, coordQ_basis_mul]
    exact_mod_cast (abs_lt_two_pow_leafCount _).le.trans (pow_le_pow_right₀ one_le_two
      ((leafCount_apply_le ..).trans
        ((leafCount_apply_le ..).trans ((leafCount_apply_le ..).trans (Nat.le_add_right ..)))))
  cube_le := private
    (by ring : finrank ℚ K ^ 3 = _).trans_le
      ((mul_mul_le_leafCount fun i => of (mulTable (given (K := K)).o i)).trans (Nat.le_add_right ..))

scoped instance : Maximal K := ⟨.rfl⟩

variable (K) in
/-- For inequalities between polynomials in the degree and the length of the unit. -/
theorem exists_degree_eq_succ : ∃ a b, finrank ℚ K = a + 1 ∧ leafCount (1 : K) = b + 1 :=
  ⟨_, _, (Nat.sub_add_cancel finrank_pos).symm, (Nat.sub_add_cancel (BinaryTree.size_pos _)).symm⟩

/-- Matrices with at most `n` rows and columns. -/
theorem _root_.QL.Ht.leafCount_le_of_degree {a b m : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : Ht (finrank ℚ K ^ 2 * m) A)
    (ha : a ≤ finrank ℚ K) (hb : b ≤ finrank ℚ K) : leafCount A ≤ leafCount (1 : K) * (m + 2) := by
  obtain ⟨n, -, hn, -⟩ := exists_degree_eq_succ K
  have size := leafCount_fin_fun_le (f := A.row) fun i => leafCount_fin_fun_le fun j =>
    leafCount_rat_le_of_le (h.den_le i j) (h.abs_le i j)
  refine size.trans ?_
  grw [ha, hb, ← dim_pow_four_le (1 : K), hn]
  ring_nf
  omega

/-- Families of at most `n` elements, by their coordinates. -/
theorem leafCount_family_le {a m : ℕ} {e : Fin a → K} (ha : a ≤ finrank ℚ K)
    (h : ∀ i j, (coordQ (e i) j).den ≤ 2 ^ (finrank ℚ K ^ 2 * m) ∧ |coordQ (e i) j| ≤ 2 ^ (finrank ℚ K ^ 2 * m)) :
    leafCount e ≤ leafCount (1 : K) * (m + finrank ℚ K + 2) := by
  obtain ⟨n, -, hn, -⟩ := exists_degree_eq_succ K
  have size := leafCount_fin_fun_le fun i =>
    leafCount_le_of_coord (fun j => leafCount_rat_le_of_le (h i j).1 (h i j).2) 1
  have rest : finrank ℚ K * (2 * finrank ℚ K + 1 + finrank ℚ K * (6 * (finrank ℚ K ^ 2 * m) + 8)) + 1 ≤
      leafCount (1 : K) * (m + 2) := by
    grw [← dim_pow_four_le (1 : K), hn]
    ring_nf
    omega
  grw [size, ha]
  linarith

theorem _root_.QL.HtOn.leafCount_family_le {a m : ℕ} {e : Fin a → K} (ha : a ≤ finrank ℚ K)
    (h : HtOn (finrank ℚ K ^ 2 * m) fun x => ∃ i, x = e i) :
    leafCount e ≤ leafCount (1 : K) * (m + 2 * leafCount (1 : K)) := by
  have coords : Ht (finrank ℚ K ^ 2 * (m + leafCount (1 : K))) (of fun i => coordQ (e i)) :=
    ((h.coord 1).ht fun i j => ⟨_, j, ⟨i, rfl⟩, rfl⟩).mono (by
      nlinarith [Nat.pow_pos (finrank_pos (R := ℚ) (M := K)) (n := 2)])
  have := dim_pow_four_le (1 : K)
  have := Nat.le_self_pow four_ne_zero (finrank ℚ K)
  have := finrank_pos (R := ℚ) (M := K)
  exact (NumberFields.leafCount_family_le ha fun i j => ⟨coords.den_le i j, coords.abs_le i j⟩).trans
    (Nat.mul_le_mul_left _ (by omega))

end One

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)] {x : ∀ i, K i}

theorem poly_data (hx : Poly Γ x) : Poly Γ fun i => (given (K := K i)).data := Described.poly_data hx

section Table

variable (h : Poly Γ fun i => mulTable (given (K := K i)).o)
include h

private theorem poly_ratTable : Poly Γ fun i j => ratM (mulTable (given (K := K i)).o j) :=
  h.fun_map (φ := fun _ => ratM) (.matrix_intCast .var)

theorem poly_traceMatrix_inv : Poly Γ fun i => (Algebra.traceMatrix ℚ (basisQ (K i)))⁻¹ :=
  Described.poly_traceMatrix_inv (poly_ratTable h) fun _ _ _ => funext (coordQ_basis_mul _ _)

end Table

/-- The field is known from its description. -/
theorem poly_one_of_data (h : Poly Γ fun i => (given (K := K i)).data) : Poly Γ fun i => (1 : K i) :=
  poly_one_of_table h (poly_ratTable h.fst) fun _ _ _ => funext (coordQ_basis_mul _ _)

section Family

variable {ι : Type} {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)]

scoped instance : PTableAlg K fun i => basisQ (K i) := pTableAlg <| by
  have : Poly (.fam K) fun p => mulTable (given (K := K p.1)).o := (poly_data .famVar).fst
  simp only [coordQ_basis_mul]
  poly

scoped instance : PField K := pField

scoped instance : PCoord K := pCoord

end Family

@[poly_fwd] theorem enum_degree (hx : Poly Γ x) : PolyEnum Γ fun i => Fin (finrank ℚ (K i)) := enum_dim hx

@[poly_fwd] theorem un_degree (hx : Poly Γ x) : PolyU Γ fun i => finrank ℚ (K i) := (enum_degree hx).un

section
variable (h1 : Poly Γ fun i => (1 : K i))
include h1

@[poly] theorem poly_elt {c : ∀ i, Fin (finrank ℚ (K i)) → ℚ} (hc : Poly Γ c) :
    Poly Γ fun i => element (given (K := K i)).o (c i) :=
  poly_of_coord h1 (hc.congr fun _ => (coordQ_elt _).symm)

end

end QL.NumberFields
