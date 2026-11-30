/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Exact.Modification
public import QL.LinAlg.Finite.FullRank
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import QL.P01.Exact.Subspaces
import QL.P01.Exact.Prime
import QL.LinAlg.Finite.Subspaces
import QL.Num.Field.PowProducts
import QL.Num.Series.EulerFunction
import QL.NumberField.RealSubfield.PrimeTwo
public import QL.LinAlg.Echelon.Reduced

/-! # The number of subspaces of a finite vector space (the text after Theorem 24.5) -/

public section

namespace QL

open Module Finset NumberField

section Count

variable (F V : Type*) [Field F] [Finite F] [AddCommGroup V] [Module F V] [Module.Finite F V]

/-- A subspace of dimension `g` has `∏ (q^g - q^i)` bases, and there are `q^(δ g)` families of `g` vectors. -/
private theorem card_mul_le (g : ℕ) : Nat.card {S : Submodule F V // finrank F S = g} *
    ∏ i : Fin g, (Nat.card F ^ g - Nat.card F ^ i.1) ≤ Nat.card F ^ (finrank F V * g) := by
  have := Module.finite_of_finite F (M := V)
  rw [Submodule.card_subspaces_mul]
  refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_eq ?_
  rw [Nat.card_fun, natCard_eq_pow_finrank (K := F), Nat.card_fin, pow_mul]

/-- The text after Theorem 24.5: the number of subspaces of dimension `g` of a space of dimension `δ` over a
field with `q` elements is at most `q^(g(δ-g)) ∏_{i ≥ 1} (1 - q^(-i))⁻¹`. -/
theorem card_subspaces_le (g : ℕ) : (Nat.card {S : Submodule F V // finrank F S = g} : ℝ) ≤
    Nat.card F ^ (g * (finrank F V - g)) * ∏' i : ℕ, (1 - ((Nat.card F : ℝ) ^ (i + 1))⁻¹)⁻¹ := by
  have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have hq : (2 : ℝ) ≤ Nat.card F := mod_cast h2
  have h := Nat.cast_le (α := ℝ).2 ((card_mul_le F V g).trans (Nat.pow_le_pow_right (by omega)
    (show finrank F V * g ≤ g * (finrank F V - g) + g * g by rw [← mul_add, mul_comm]; gcongr; omega)))
  have pos : 0 < ∏ i ∈ range g, (1 - ((Nat.card F : ℝ) ^ (i + 1))⁻¹) :=
    prod_pos fun i _ => Real.one_sub_inv_pow_pos hq i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.prod_inv_one_sub_le_tprod hq (range g))
    (by positivity))
  rw [prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ pos]
  rw [Nat.cast_mul, Nat.cast_prod_pow_sub (by omega) le_rfl, prod_pow_sub_pow (by positivity) le_rfl,
    Nat.sub_self] at h
  simp only [zero_add] at h
  push_cast at h
  rw [pow_add, mul_left_comm, mul_comm] at h
  exact le_of_mul_le_mul_right h (by positivity)

/-- … and so less than `4 q^(g(δ-g))`. -/
theorem card_subspaces_lt (g : ℕ) :
    Nat.card {S : Submodule F V // finrank F S = g} < 4 * Nat.card F ^ (g * (finrank F V - g)) := by
  have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have := (card_subspaces_le F V g).trans_lt
    (mul_lt_mul_of_pos_left (Real.tprod_inv_one_sub_lt (mod_cast h2)) (by positivity))
  rw [mul_comm] at this
  exact_mod_cast this

/-- The text after Theorem 24.5: the number of subspaces `0 ≠ S ⊊ V`, with the exponent rounded down. -/
theorem card_proper_lt_floor (hδ : 1 ≤ finrank F V) : Nat.card {S : Submodule F V // S ≠ ⊥ ∧ S ≠ ⊤} <
    4 * finrank F V * Nat.card F ^ (finrank F V ^ 2 / 4) := by
  have := Module.finite_of_finite F (M := V)
  have inj : Function.Injective fun S : {S : Submodule F V // S ≠ ⊥ ∧ S ≠ ⊤} =>
      (⟨⟨finrank F S.1, Submodule.finrank_lt S.2.2⟩, S.1, rfl⟩ :
        Σ g : Fin (finrank F V), {S : Submodule F V // finrank F S = g}) :=
    fun S T e => Subtype.ext (congrArg (·.2.1) e)
  refine (Nat.card_le_card_of_injective _ inj).trans_lt ?_
  have : Nonempty (Fin (finrank F V)) := ⟨⟨0, hδ⟩⟩
  rw [Nat.card_sigma]
  refine (sum_lt_sum_of_nonempty (g := fun _ : Fin (finrank F V) => 4 * Nat.card F ^ (finrank F V ^ 2 / 4))
    univ_nonempty
    fun g _ => (card_subspaces_lt F V g).trans_le ?_).trans_eq (by simp; ring)
  gcongr
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le g.2.le
  rw [Nat.le_div_iff_mul_le four_pos, show finrank F V - g = j by omega, congrArg (· ^ 2) hj]
  nlinarith [sq_nonneg ((g : ℤ) - j)]

/-- The text after Theorem 24.5: there are fewer than `4 δ q^(δ²/4)` subspaces `0 ≠ S ⊊ V`. -/
theorem card_proper_lt (hδ : 1 ≤ finrank F V) : (Nat.card {S : Submodule F V // S ≠ ⊥ ∧ S ≠ ⊤} : ℝ) <
    4 * finrank F V * (Nat.card F : ℝ) ^ ((finrank F V : ℝ) ^ 2 / 4) := by
  have h2 : 1 ≤ Nat.card F := Nat.card_pos
  refine (Nat.cast_lt.2 (card_proper_lt_floor F V hδ)).trans_le ?_
  push_cast
  rw [← Real.rpow_natCast]
  gcongr
  · exact_mod_cast h2
  · exact Nat.cast_div_le.trans_eq (by push_cast; rfl)

/-- PAPER. The text after Theorem 24.5, first sentence, for `𝔽^δ`. -/
theorem card_subspaces_pi (δ g : ℕ) :
    (Nat.card {S : Submodule F (Fin δ → F) // finrank F S = g} : ℝ) ≤
        Nat.card F ^ (g * (δ - g)) * ∏' i : ℕ, (1 - ((Nat.card F : ℝ) ^ (i + 1))⁻¹)⁻¹ ∧
      Nat.card F ^ (g * (δ - g)) * ∏' i : ℕ, (1 - ((Nat.card F : ℝ) ^ (i + 1))⁻¹)⁻¹ <
        4 * (Nat.card F : ℝ) ^ (g * (δ - g)) ∧
      (1 ≤ δ → (Nat.card {S : Submodule F (Fin δ → F) // S ≠ ⊥ ∧ S ≠ ⊤} : ℝ) <
        4 * δ * (Nat.card F : ℝ) ^ ((δ : ℝ) ^ 2 / 4)) := by
  have h2 : 2 ≤ Nat.card F := Finite.one_lt_card
  refine ⟨by simpa using card_subspaces_le F (Fin δ → F) g, ?_, by simpa using card_proper_lt F (Fin δ → F)⟩
  rw [mul_comm 4]
  exact mul_lt_mul_of_pos_left (Real.tprod_inv_one_sub_lt (mod_cast h2)) (by positivity)

end Count

/-- PAPER. The text after Theorem 24.5, first sentence: there are fewer than `4 δ q^(δ²/4)` subspaces `0 ≠ S ⊊ U/𝔭U`. -/
theorem HermitianLattice.card_residue_lt {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜]
    (U : HermitianLattice E ι 𝕜) (p : Ideal (𝓞 E)) [p.IsMaximal] (hδ : 1 ≤ U.rank) :
    Finite {S : Submodule (𝓞 E ⧸ p) (U.Residue p) // S ≠ ⊥ ∧ S ≠ ⊤} ∧
    (Nat.card {S : Submodule (𝓞 E ⧸ p) (U.Residue p) // S ≠ ⊥ ∧ S ≠ ⊤} : ℝ) <
      4 * U.rank * (Nat.card (𝓞 E ⧸ p) : ℝ) ^ ((U.rank : ℝ) ^ 2 / 4) := by
  let := Ideal.Quotient.field p
  have := Ideal.finiteQuotientOfFreeOfNeBot p ne_bot_of_isMaximal
  have := Residue.finite (q := p) U.finitelyGenerated
  have e : finrank (𝓞 E ⧸ p) (U.Residue p) = U.rank :=
    (Residue.finrank_eq U.finitelyGenerated).trans (finrank_eq_rk U.carrierModule)
  have := Module.finite_of_finite (𝓞 E ⧸ p) (M := U.Residue p)
  exact ⟨inferInstance, e ▸ card_proper_lt (𝓞 E ⧸ p) (U.Residue p) (e ▸ hδ)⟩

theorem card_quotient_prime2 {k : ℕ} : Nat.card (ON k ⧸ prime2 k) = 2 :=
  (nonempty_quotient_prime2 k).elim fun e => (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 2)

theorem varpi_prime2 {k : ℕ} : varpi (prime2 k) = 1 / 2 ^ k * Real.log 2 := by
  rw [varpi, card_quotient_prime2, finrank_EN]
  push_cast
  ring

/-- PAPER. The text after Theorem 24.5, last sentence: over `𝒪_N` we have `ϖ = (1/N) log 2`, and there are fewer than
`4 δ 2^(δ²/4)` lattices `U_S`, `0 ≠ S ⊊ U/𝔭U`. -/
theorem HermitianLattice.ncard_modif_lt {k : ℕ} {ι : Type} [Fintype ι] (U : HermitianLattice (EN k) ι)
    (hδ : 1 ≤ U.rank) :
    varpi (prime2 k) = 1 / 2 ^ k * Real.log 2 ∧ (U.modif (prime2 k) '' {S | S ≠ ⊥ ∧ S ≠ ⊤}).Finite ∧
      ((U.modif (prime2 k) '' {S | S ≠ ⊥ ∧ S ≠ ⊤}).ncard : ℝ) < 4 * U.rank * (2 : ℝ) ^ ((U.rank : ℝ) ^ 2 / 4) := by
  obtain ⟨fin, lt⟩ := U.card_residue_lt (prime2 k) hδ
  have fin : {S : Submodule _ (U.Residue (prime2 k)) | S ≠ ⊥ ∧ S ≠ ⊤}.Finite := fin
  rw [card_quotient_prime2] at lt
  exact ⟨varpi_prime2, fin.image _, (Nat.cast_le.2 (Set.ncard_image_le fin)).trans_lt lt⟩

namespace Echelon

variable {δ : ℕ}

/-- The list `proper δ` has one member for every subspace `0 ≠ S ⊊ 𝔽₂^δ`. -/
theorem length_proper_eq :
    (proper δ).length = Nat.card {S : Submodule (ZMod 2) (Fin δ → ZMod 2) // S ≠ ⊥ ∧ S ≠ ⊤} := by
  have h0 : Submodule.span (ZMod 2) (Set.range (0 : Mat δ)) = ⊥ :=
    Submodule.span_eq_bot.2 (Set.forall_mem_range.2 fun _ => rfl)
  have h1 : Submodule.span (ZMod 2) (Set.range (1 : Mat δ)) = ⊤ := by
    rw [← (Pi.basisFun (ZMod 2) (Fin δ)).span_eq]
    exact congrArg (Submodule.span _ <| Set.range ·) (funext fun i => funext fun j => by
      simp [Matrix.one_apply, Pi.single_apply, eq_comm])
  have inj {A B : Mat δ} (hA : A.IsReducedRowEchelon) (hB : B.IsReducedRowEchelon)
      (e : Submodule.span (ZMod 2) (Set.range A) = Submodule.span (ZMod 2) (Set.range B)) : A = B :=
    (Submodule.existsUnique_isReducedRowEchelon _).unique ⟨hA, e⟩ ⟨hB, rfl⟩
  rw [← List.toFinset_card_of_nodup (l := proper δ) (nodup_after 0), ← Nat.card_eq_finsetCard]
  refine Nat.card_eq_of_bijective (fun A => have h := mem_proper.1 (List.mem_toFinset.1 A.2)
    ⟨Submodule.span (ZMod 2) (Set.range A.1), fun e => h.2.1 (inj h.1 isReducedRowEchelon_zero (e.trans h0.symm)),
      fun e => h.2.2 (inj h.1 isReducedRowEchelon_one (e.trans h1.symm))⟩)
    ⟨fun A B e => Subtype.ext (inj (mem_proper.1 (List.mem_toFinset.1 A.2)).1 (mem_proper.1 (List.mem_toFinset.1 B.2)).1
      (congrArg Subtype.val e)), fun ⟨S, a, b⟩ => ?_⟩
  obtain ⟨A, ⟨hA, rfl⟩, -⟩ := Submodule.existsUnique_isReducedRowEchelon S
  exact ⟨⟨A, List.mem_toFinset.2 (mem_proper.2 ⟨hA, fun e => a (e ▸ h0), fun e => b (e ▸ h1)⟩)⟩, rfl⟩

/-- Proof of Theorem A, Steps 2 and 3: Verify and Find go through fewer than `4 δ 2^(δ²/4)` subspaces, by the count that
gives `ncard_modif_lt`. -/
theorem length_proper_lt (hδ : 1 ≤ δ) : ((proper δ).length : ℝ) < 4 * δ * 2 ^ ((δ : ℝ) ^ 2 / 4) := by
  simpa [length_proper_eq] using (card_subspaces_pi (ZMod 2) δ 0).2.2 hδ

theorem proper_one : proper 1 = [] := List.eq_nil_iff_forall_not_mem.2 fun A hA => by
  obtain ⟨-, h₀, h₁⟩ := mem_proper.1 hA
  exact (by decide : ∀ A : Mat 1, A = 0 ∨ A = 1) A |>.elim h₀ h₁

/-- There are at most `2^δ²` of them, as `4 δ 2^(δ²/4) ≤ 2^δ²` for `δ ≥ 2` (proof of Theorem A, Steps 2 and 3). -/
theorem length_proper_le : (proper δ).length ≤ 2 ^ (δ * δ) := by
  match δ with
  | 0 => exact (List.length_eq_zero_iff.2 (List.eq_nil_iff_forall_not_mem.2 fun _ h =>
      (mem_proper.1 h).2.1 (Subsingleton.elim ..))).trans_le (Nat.zero_le _)
  | 1 => simp [proper_one]
  | j + 2 =>
    have factor : 4 * (j + 2) ≤ 2 ^ (j + 3) := by
      have := Nat.lt_two_pow_self (n := j)
      rw [pow_add]
      omega
    refine (Nat.cast_le (α := ℝ)).1 ((length_proper_lt (by omega)).le.trans ?_)
    calc _ ≤ (2 : ℝ) ^ ((j + 3 : ℕ) : ℝ) * 2 ^ (((j + 2 : ℕ) : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right (mod_cast factor) (by positivity)
      _ ≤ 2 ^ (((j + 2) * (j + 2) : ℕ) : ℝ) := by
          rw [← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast
          nlinarith [j.cast_nonneg (α := ℝ)]
      _ = _ := mod_cast rfl

end Echelon

end QL
