/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Field.Rank
public import QLStatement.P01.Applications
import QL.LinAlg.Field.Perp
import QL.LinAlg.Finite.Subspaces

/-! # Uniformly distributed subspaces of `𝔽_p^m`, and the hull (Corollary 42.6 (b), Step 1)

The probabilities that a uniformly distributed subspace contains a vector or lies in a hyperplane, and the bound `3/p`
on the probability of a nontrivial hull. -/

public section

namespace QL.Codes

open Module Finset

/-- The subspaces of dimension `j` of a vector space over `𝔽_p`. -/
abbrev Subspaces (p : ℕ) [Fact p.Prime] (V : Type) [AddCommGroup V] [Module (ZMod p) V] (j : ℕ) : Type :=
  {C : Submodule (ZMod p) V // finrank (ZMod p) C = j}

/-- The subspaces of dimension `k` of `𝔽_p^m`. -/
abbrev Grass (p m k : ℕ) [Fact p.Prime] : Type := Subspaces p (Fin m → ZMod p) k

variable {p m k : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

/-- The probability of `P` for a uniformly distributed subspace. -/
@[expose]
noncomputable def Grass.pr (P : Subspaces p V k → Prop) : ℝ := Nat.card {C // P C} / Nat.card (Subspaces p V k)

/-- The subspace as a code. -/
@[expose] def Grass.code (C : Grass p m k) : Code p m := C.1.toAddSubgroup

/-! ## Linear algebra -/

section LinearAlgebra

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {x : V}

/-- A subspace lies in a hyperplane if and only if its annihilator contains the form that defines the hyperplane. -/
private theorem exists_dual_hyperplane {H : Submodule K V} (hH : finrank K H + 1 = finrank K V) :
    ∃ f : Dual K V, f ≠ 0 ∧ ∀ D : Submodule K V, D ≤ H ↔ f ∈ D.dualAnnihilator := by
  have line : finrank K H.dualAnnihilator = 1 :=
    Nat.add_left_cancel ((Subspace.finrank_add_finrank_dualAnnihilator_eq H).trans hH.symm)
  have ne_bot : H.dualAnnihilator ≠ ⊥ := fun eq_bot => zero_ne_one ((finrank_bot K _).symm.trans (eq_bot ▸ line))
  obtain ⟨f, f_mem, f_ne⟩ := H.dualAnnihilator.exists_mem_ne_zero_of_ne_bot ne_bot
  refine ⟨f, f_ne, fun D => ?_⟩
  rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff, eq_span_singleton_of_mem_of_finrank_eq_one line f_mem f_ne,
    Submodule.span_singleton_le_iff_mem]

private theorem finrank_quotient_line (hx : x ≠ 0) : finrank K (V ⧸ K ∙ x) + 1 = finrank K V := by
  rw [← (K ∙ x).finrank_quotient_add_finrank, finrank_span_singleton hx]

private theorem finrank_map_mkQ (hx : x ≠ 0) {C : Submodule K V} (h : x ∈ C) :
    finrank K (C.map (K ∙ x).mkQ) + 1 = finrank K C := by
  have same_quotient : finrank K ((V ⧸ K ∙ x) ⧸ C.map (K ∙ x).mkQ) = finrank K (V ⧸ C) :=
    (Submodule.quotientQuotientEquivQuotient _ C ((Submodule.span_singleton_le_iff_mem x C).2 h)).finrank_eq
  have in_quotient : finrank K ((V ⧸ K ∙ x) ⧸ C.map (K ∙ x).mkQ) + finrank K (C.map (K ∙ x).mkQ) =
      finrank K (V ⧸ K ∙ x) := Submodule.finrank_quotient_add_finrank _
  have in_space : finrank K (V ⧸ C) + finrank K C = finrank K V := C.finrank_quotient_add_finrank
  have quotient_line : finrank K (V ⧸ K ∙ x) + 1 = finrank K V := finrank_quotient_line hx
  omega

end LinearAlgebra

private theorem comap_map_mkQ_line {x : V} {C : Submodule (ZMod p) V} (h : x ∈ C) :
    (C.map (ZMod p ∙ x).mkQ).comap (ZMod p ∙ x).mkQ = C := by
  rw [Submodule.comap_map_mkQ, sup_eq_right.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h)]

private theorem card_ne_zero_mem [Fintype V] [DecidableEq V] (W : Submodule (ZMod p) V) [DecidablePred (· ∈ W)] :
    #{y | y ≠ 0 ∧ y ∈ W} = p ^ finrank (ZMod p) W - 1 := by
  have card_mem : #{y | y ∈ W} = p ^ finrank (ZMod p) W := by
    simpa [← Fintype.card_subtype] using card_eq_pow_finrank (K := ZMod p) (V := W)
  have eq_erase : ({y | y ≠ 0 ∧ y ∈ W} : Finset _) = erase {y | y ∈ W} 0 := by ext; simp
  rw [eq_erase, card_erase_of_mem (by simp), card_mem]

private theorem pow_sub_one_pos {n : ℕ} (h : n ≠ 0) : (0 : ℝ) < p ^ n - 1 :=
  sub_pos.2 (one_lt_pow₀ (mod_cast (Fact.out : p.Prime).one_lt) h)

/-! ## Uniformly distributed subspaces -/

section Uniform

variable [Finite V] {i j n : ℕ} {x : V}

private theorem card_subspaces_pos (h : j ≤ finrank (ZMod p) V) : 0 < Nat.card (Subspaces p V j) := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  have : Nonempty (Subspaces p V j) := ⟨⟨_, by simpa using finrank_span_eq_card hf⟩⟩
  exact Nat.card_pos

/-- The union bound. -/
theorem Grass.pr_le_sum {ι : Type} (S : Finset ι) {P : Subspaces p V j → Prop} (Q : ι → Subspaces p V j → Prop)
    (h : ∀ C, P C → ∃ i ∈ S, Q i C) : Grass.pr P ≤ ∑ i ∈ S, Grass.pr (Q i) := by
  classical
  have := Fintype.ofFinite (Subspaces p V j)
  have subset : ({C | P C} : Finset _) ⊆ S.biUnion fun i => {C | Q i C} := fun C hC => by
    simpa using h C (by simpa using hC)
  simp only [Grass.pr, ← sum_div, Nat.card_eq_fintype_card, Fintype.card_subtype]
  gcongr
  exact_mod_cast (card_le_card subset).trans card_biUnion_le

/-- `C ↦ C/𝔽_p x`, from the subspaces that contain `x` onto the subspaces of `V/𝔽_p x` of one dimension less. -/
private def quotientEquiv (hx : x ≠ 0) : {C : Subspaces p V (j + 1) // x ∈ C.1} ≃ Subspaces p (V ⧸ ZMod p ∙ x) j where
  toFun C := ⟨C.1.1.map (ZMod p ∙ x).mkQ, Nat.succ_injective ((finrank_map_mkQ hx C.2).trans C.1.2)⟩
  invFun D :=
    have mem : x ∈ D.1.comap (ZMod p ∙ x).mkQ := (ZMod p ∙ x).le_comap_mkQ D.1 (Submodule.mem_span_singleton_self x)
    ⟨⟨D.1.comap (ZMod p ∙ x).mkQ, by
      rw [← finrank_map_mkQ hx mem, Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _), D.2]⟩, mem⟩
  left_inv C := Subtype.ext (Subtype.ext (comap_map_mkQ_line C.2))
  right_inv D := Subtype.ext (Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _) _)

/-- In a space of dimension `n`, a vector `x ≠ 0` lies in `C` with probability `(p^j - 1)/(p^n - 1)`: the subspaces
that contain `x` are counted in `V/𝔽_p x`. -/
private theorem pr_mem_of_finrank (hn : finrank (ZMod p) V = n) (h : j ≤ n) (hx : x ≠ 0) :
    Grass.pr (fun C : Subspaces p V j => x ∈ C.1) = (p ^ j - 1) / (p ^ n - 1) := by
  subst hn
  rcases j with _ | j
  · have : IsEmpty {C : Subspaces p V 0 // x ∈ C.1} := ⟨fun C => hx ((Submodule.finrank_eq_zero.1 C.1.2).le C.2)⟩
    simp [Grass.pr]
  have : Finite (V ⧸ ZMod p ∙ x) := Module.finite_of_finite (ZMod p)
  have card_pos : (0 : ℝ) < Nat.card (Subspaces p V (j + 1)) := mod_cast card_subspaces_pos h
  have count := Submodule.card_subspaces_mul_sub (finrank_quotient_line (K := ZMod p) hx) j
  rw [Nat.card_zmod] at count
  rw [Grass.pr, Nat.card_congr (quotientEquiv hx), div_eq_div_iff card_pos.ne' (pow_sub_one_pos (by omega)).ne']
  exact_mod_cast count

/-- The annihilator of a uniform subspace of dimension `j` is uniform of dimension `i = n - j`. -/
private theorem pr_le_hyperplane (hn : finrank (ZMod p) V = n) (h : i + j = n)
    {H : Submodule (ZMod p) V} (hH : finrank (ZMod p) H + 1 = n) :
    Grass.pr (fun D : Subspaces p V j => D.1 ≤ H) = (p ^ i - 1) / (p ^ n - 1) := by
  have : Finite (Dual (ZMod p) V) := Module.finite_of_finite (ZMod p)
  obtain ⟨f, f_ne, le_iff⟩ := exists_dual_hyperplane (hH.trans hn.symm)
  have finrank_iff (D : Submodule (ZMod p) V) : finrank (ZMod p) D = j ↔ finrank (ZMod p) D.dualAnnihilator = i := by
    have sum_eq : finrank (ZMod p) D + finrank (ZMod p) D.dualAnnihilator = finrank (ZMod p) V :=
      Subspace.finrank_add_finrank_dualAnnihilator_eq D
    omega
  let annihilator : Subspaces p V j ≃ Subspaces p (Dual (ZMod p) V) i :=
    (Subspace.orderIsoFiniteDimensional.toEquiv.trans OrderDual.ofDual).subtypeEquiv finrank_iff
  have restricted : {D : Subspaces p V j // D.1 ≤ H} ≃ {A : Subspaces p (Dual (ZMod p) V) i // f ∈ A.1} :=
    annihilator.subtypeEquiv fun D => le_iff D.1
  rw [← pr_mem_of_finrank (Subspace.dual_finrank_eq.trans hn) (by omega) f_ne, Grass.pr, Grass.pr,
    Nat.card_congr annihilator, Nat.card_congr restricted]

/-- Conditionally on `x ∈ C`, the subspace `C/𝔽_p x` is uniformly distributed. -/
private theorem pr_mem_le (hx : x ≠ 0) (h : j + 1 ≤ finrank (ZMod p) V) {W : Submodule (ZMod p) V} (hW : x ∈ W) :
    Grass.pr (fun C : Subspaces p V (j + 1) => x ∈ C.1 ∧ C.1 ≤ W) =
      Grass.pr (fun C : Subspaces p V (j + 1) => x ∈ C.1) *
        Grass.pr fun D : Subspaces p (V ⧸ ZMod p ∙ x) j => D.1 ≤ W.map (ZMod p ∙ x).mkQ := by
  have : Finite (V ⧸ ZMod p ∙ x) := Module.finite_of_finite (ZMod p)
  have quotient_line : finrank (ZMod p) (V ⧸ ZMod p ∙ x) + 1 = finrank (ZMod p) V := finrank_quotient_line hx
  have card_pos : (0 : ℝ) < Nat.card (Subspaces p (V ⧸ ZMod p ∙ x) j) := mod_cast card_subspaces_pos (by omega)
  have le_iff (C : Submodule (ZMod p) V) : C ≤ W ↔ C.map (ZMod p ∙ x).mkQ ≤ W.map (ZMod p ∙ x).mkQ := by
    rw [Submodule.map_le_iff_le_comap, comap_map_mkQ_line hW]
  have restricted : {C : Subspaces p V (j + 1) // x ∈ C.1 ∧ C.1 ≤ W} ≃
      {D : Subspaces p (V ⧸ ZMod p ∙ x) j // D.1 ≤ W.map (ZMod p ∙ x).mkQ} :=
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun C : Subspaces p V (j + 1) => C.1 ≤ W).symm.trans <|
      (quotientEquiv hx).subtypeEquiv fun C => le_iff C.1.1
  rw [Grass.pr, Grass.pr, Grass.pr, Nat.card_congr restricted, Nat.card_congr (quotientEquiv hx)]
  field_simp

end Uniform

theorem Grass.card_pos (h : k ≤ m) : 0 < Nat.card (Grass p m k) := card_subspaces_pos (by simpa)

/-- A vector `x ≠ 0` lies in `C` with probability `(p^k - 1)/(p^m - 1)`. -/
theorem pr_mem (h : k ≤ m) {x : Fin m → ZMod p} (hx : x ≠ 0) :
    Grass.pr (fun C : Grass p m k => x ∈ C.1) = (p ^ k - 1) / (p ^ m - 1) :=
  pr_mem_of_finrank (by simp) h hx

/-! ## The dual code and the hull -/

open Submodule (perp perp_perp finrank_perp mem_perp_span le_perp_comm)

/-- For `m = 2k` the dual code has the same distribution. -/
theorem pr_dualCode (h : m = 2 * k) (P : Code p m → Prop) :
    Grass.pr (fun C : Grass p m k => P (dualCode C.code)) = Grass.pr fun C : Grass p m k => P C.code := by
  have finrank_eq (C : Grass p m k) : finrank (ZMod p) (perp C.1) = k := by
    rw [finrank_perp, C.2, Fintype.card_fin]
    omega
  have involutive : Function.Involutive fun C : Grass p m k => (⟨perp C.1, finrank_eq C⟩ : Grass p m k) :=
    fun C => Subtype.ext (perp_perp C.1)
  have restricted : {C : Grass p m k // P (dualCode C.code)} ≃ {C : Grass p m k // P C.code} :=
    involutive.toPerm.subtypeEquiv fun _ => .rfl
  rw [Grass.pr, Grass.pr, Nat.card_congr restricted]

/-- The equation `∑ x_i² = 0` has at most `2 p^(m-1)` solutions: the last `m - 1` entries fix `± x₀`. -/
private theorem card_isotropic : #{x : Fin (m + 1) → ZMod p | x ⬝ᵥ x = 0} ≤ 2 * p ^ m := by
  have head_sq {x : Fin (m + 1) → ZMod p} (hx : x ⬝ᵥ x = 0) : x 0 * x 0 = -(Fin.tail x ⬝ᵥ Fin.tail x) := by
    simpa [dotProduct, Fin.sum_univ_succ, Fin.tail, add_eq_zero_iff_eq_neg] using hx
  refine (card_le_mul_card_image_of_maps_to (f := Fin.tail) (t := univ) (by simp) 2 fun b _ => ?_).trans (by simp)
  obtain empty | ⟨a, ha⟩ :=
    eq_empty_or_nonempty {a ∈ ({x : Fin (m + 1) → ZMod p | x ⬝ᵥ x = 0} : Finset _) | Fin.tail a = b}
  · simp [empty]
  refine (card_le_card fun x hx => ?_).trans (card_le_two (a := Fin.cons (a 0) b) (b := Fin.cons (-a 0) b))
  simp only [mem_filter, mem_univ, true_and] at ha hx
  have same_sq : x 0 * x 0 = a 0 * a 0 := by rw [head_sq hx.1, head_sq ha.1, hx.2, ha.2]
  rw [mem_insert, mem_singleton, ← Fin.cons_self_tail x, hx.2]
  exact (mul_self_eq_mul_self_iff.1 same_sq).imp (by rw [·]) (by rw [·])

/-- The one-dimensional subspaces that are spanned by a solution `x ≠ 0` of `∑ x_i² = 0`. -/
private noncomputable def isotropicLines (p m : ℕ) [Fact p.Prime] : Finset (Submodule (ZMod p) (Fin m → ZMod p)) :=
  ({x | x ≠ 0 ∧ x ⬝ᵥ x = 0} : Finset (Fin m → ZMod p)).image (ZMod p ∙ ·)

private theorem mem_isotropicLines {l : Submodule (ZMod p) (Fin m → ZMod p)} :
    l ∈ isotropicLines p m ↔ ∃ x, (x ≠ 0 ∧ x ⬝ᵥ x = 0) ∧ (ZMod p ∙ x) = l := by
  simp [isotropicLines]

/-- Proof of 42.6 (b), Step 1: the nonzero solutions lie in at most `2 p^(m-1)/(p-1)` lines. -/
private theorem card_isotropicLines : (#(isotropicLines p (m + 1)) : ℝ) ≤ 2 * p ^ m / (p - 1) := by
  classical
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let solutions : Finset (Fin (m + 1) → ZMod p) := {x | x ≠ 0 ∧ x ⬝ᵥ x = 0}
  have per_line (l) (hl : l ∈ isotropicLines p (m + 1)) : p - 1 ≤ #{y ∈ solutions | (ZMod p ∙ y) = l} := by
    obtain ⟨x, ⟨x_ne, isotropic⟩, rfl⟩ := mem_isotropicLines.1 hl
    have card_line : #{y | y ≠ 0 ∧ y ∈ (ZMod p ∙ x)} = p - 1 := by
      rw [card_ne_zero_mem, finrank_span_singleton x_ne, pow_one]
    refine card_line.ge.trans (card_le_card fun y hy => ?_)
    obtain ⟨y_ne, a, rfl⟩ : y ≠ 0 ∧ ∃ a : ZMod p, a • x = y := by simpa [Submodule.mem_span_singleton] using hy
    have same_line : (ZMod p ∙ a • x) = ZMod p ∙ x :=
      Submodule.span_singleton_smul_eq (.mk0 a (left_ne_zero_of_smul y_ne)) x
    simp [solutions, y_ne, isotropic, same_line]
  have count : (p - 1) * #(isotropicLines p (m + 1)) ≤ 2 * p ^ m :=
    calc (p - 1) * #(isotropicLines p (m + 1)) ≤ #solutions :=
          mul_card_image_le_card_of_maps_to (fun x hx => mem_isotropicLines.2 ⟨x, (mem_filter.1 hx).2, rfl⟩) _ per_line
      _ ≤ #{x : Fin (m + 1) → ZMod p | x ⬝ᵥ x = 0} := card_le_card (monotone_filter_right _ fun _ _ h => h.2)
      _ ≤ 2 * p ^ m := card_isotropic
  rw [le_div_iff₀' (sub_pos.2 (mod_cast hp)), ← Nat.cast_pred hp.le]
  exact_mod_cast count

/-- Proof of 42.6 (b), Step 1: `x ∈ C`, and then `C/𝔽_p x` lies in the hyperplane `x^⊥/𝔽_p x`. -/
private theorem pr_mem_le_perp (hk : 1 ≤ k) (h : m + 1 = 2 * k) {x : Fin (m + 1) → ZMod p} (hx : x ≠ 0)
    (isotropic : x ⬝ᵥ x = 0) : Grass.pr (fun C : Grass p (m + 1) k => x ∈ C.1 ∧ C.1 ≤ perp (ZMod p ∙ x)) =
      (p ^ k - 1) / (p ^ (m + 1) - 1) * ((p ^ k - 1) / (p ^ m - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have : Finite ((Fin (m + 1) → ZMod p) ⧸ ZMod p ∙ x) := Module.finite_of_finite (ZMod p)
  have mem_perp : x ∈ perp (ZMod p ∙ x) := mem_perp_span.2 (Set.forall_mem_singleton.2 isotropic)
  have finrank_quotient : finrank (ZMod p) ((Fin (m + 1) → ZMod p) ⧸ ZMod p ∙ x) = m := by
    simpa using finrank_quotient_line (K := ZMod p) hx
  have hyperplane : finrank (ZMod p) ((perp (ZMod p ∙ x)).map (ZMod p ∙ x).mkQ) + 1 = m := by
    rw [finrank_map_mkQ hx mem_perp, finrank_perp, finrank_span_singleton hx]
    simp
  rw [pr_mem_le hx (by simp; omega) mem_perp, pr_mem (by omega) hx,
    pr_le_hyperplane (i := j + 1) finrank_quotient (by omega) hyperplane]

/-- Proof of 42.6 (b), Step 1: the product of the two probabilities is less than `1/(p^(m-1) - 1)`. -/
private theorem prod_lt (hk : 1 ≤ k) (h : m + 1 = 2 * k) :
    ((p ^ k - 1) / (p ^ (m + 1) - 1) * ((p ^ k - 1) / (p ^ m - 1)) : ℝ) < 1 / (p ^ m - 1) := by
  have pos : (0 : ℝ) < p ^ k - 1 := pow_sub_one_pos (by omega)
  have sq_lt : ((p ^ k - 1) * (p ^ k - 1) : ℝ) < p ^ (m + 1) - 1 :=
    calc ((p ^ k - 1) * (p ^ k - 1) : ℝ) < (p ^ k - 1) * (p ^ k + 1) := by gcongr; linarith
      _ = p ^ (m + 1) - 1 := by rw [h]; ring
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (pow_sub_one_pos (by omega)), div_mul_eq_mul_div,
    div_lt_one (pow_sub_one_pos (by omega))]
  exact sq_lt

/-- Proof of 42.6 (b), Step 1: a vector `x ≠ 0` of the hull satisfies `∑ x_i² = 0` and `x ∈ C ⊆ x^⊥`. -/
private theorem exists_line_of_hull_ne {C : Grass p m k} (hC : hull C.code ≠ ⊥) :
    ∃ l ∈ isotropicLines p m, l ≤ C.1 ∧ C.1 ≤ perp l := by
  obtain ⟨x, ⟨mem, mem_dual⟩, x_ne⟩ := (hull C.code).bot_or_exists_ne_zero.resolve_left hC
  refine ⟨ZMod p ∙ x, mem_isotropicLines.2 ⟨x, ⟨x_ne, mem_dual x mem⟩, rfl⟩, ?_, ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 mem
  · exact le_perp_comm.1 ((Submodule.span_singleton_le_iff_mem _ _).2 mem_dual)

/-- The hull is not trivial with probability at most `3/p`. -/
theorem pr_hull_ne (hk : 1 ≤ k) (h : m = 2 * k) (hp : 71 ≤ p) :
    Grass.pr (fun C : Grass p m k => hull C.code ≠ ⊥) ≤ 3 / p := by
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have large : (71 : ℝ) ≤ p := mod_cast hp
  have pred_pos : (0 : ℝ) < p - 1 := by linarith
  have pow_pred_pos : (0 : ℝ) < p ^ m - 1 := pow_sub_one_pos (by omega)
  have le_pow : (p : ℝ) ≤ p ^ m := le_self_pow₀ (by linarith) (by omega)
  have per_line (l) (hl : l ∈ isotropicLines p (m + 1)) :
      Grass.pr (fun C : Grass p (m + 1) k => l ≤ C.1 ∧ C.1 ≤ perp l) ≤ 1 / (p ^ m - 1) := by
    obtain ⟨x, ⟨x_ne, isotropic⟩, rfl⟩ := mem_isotropicLines.1 hl
    simp only [Submodule.span_singleton_le_iff_mem, pr_mem_le_perp hk h x_ne isotropic]
    exact (prod_lt hk h).le
  have ratio_le : (p ^ m / (p ^ m - 1) : ℝ) ≤ p / (p - 1) := by
    rw [div_le_div_iff₀ pow_pred_pos pred_pos]
    linarith
  calc Grass.pr (fun C : Grass p (m + 1) k => hull C.code ≠ ⊥)
      ≤ ∑ l ∈ isotropicLines p (m + 1), Grass.pr fun C : Grass p (m + 1) k => l ≤ C.1 ∧ C.1 ≤ perp l :=
        Grass.pr_le_sum _ _ fun _ => exists_line_of_hull_ne
    _ ≤ #(isotropicLines p (m + 1)) • (1 / (p ^ m - 1) : ℝ) := sum_le_card_nsmul _ _ _ per_line
    _ ≤ 2 * p ^ m / (p - 1) * (1 / (p ^ m - 1) : ℝ) := by
        rw [nsmul_eq_mul]
        gcongr
        exact card_isotropicLines
    _ = 2 / (p - 1) * (p ^ m / (p ^ m - 1)) := by ring
    _ ≤ 2 / (p - 1) * (p / (p - 1)) := by gcongr
    _ = 2 * p / (p - 1) ^ 2 := by field_simp
    _ ≤ 3 / p := by
        rw [div_le_div_iff₀ (pow_pos pred_pos 2) (by linarith)]
        nlinarith

end QL.Codes
