/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Maps
import QL.P01.Weyl.Dim
import QL.P01.Data.Input.Bits
import Mathlib.Combinatorics.Nullstellensatz
import QL.LinAlg.Det.Entries
import QL.P01.Shape.Basic
import QL.P01.Weyl.Irreducible
import QL.P01.Weyl.Standard
import QL.LinAlg.Tensor.Exterior
import QL.P01.Weyl.Full
public import QLStatement.P01.Lemmas.Three.Filtration
public import QLStatement.P01.Lemmas.AppendixC.Bits
public import QL.Comb.Enum
import QL.P01.Weyl.Tab
import QL.Num.Logs.Basic

/-! # The proof of Lemma C.8: the matrices `γ_k`, the basis `w_k = γ_k 𝗉_ν`, the matrix `𝖸`, and the numbers

The bit lengths of the ideals `𝔞^σ` and the running time are in `WeylTime`. -/

public section

namespace QL

namespace Weyl

open Matrix Finset Shape

variable {δ l g m : ℕ} {ν : Shape δ} {R R' : Type*} [CommRing R] [CommRing R'] {F : Type*} [Field F]

/-! ## The partial products of `𝔞^σ` -/

theorem count_factorList (σ : Fin δ → ℕ) (a : Fin δ) : (factorList σ).count a = σ a := by
  simp [factorList, List.count_flatMap, Function.comp_def, List.count_replicate, ← Fin.sum_univ_def]

theorem foldl_mul_eq {E : Type} [Field E] (𝔞 : Fin δ → FractionalIdealOf E) (u : List (Fin δ)) :
    u.foldl (fun x a => x * 𝔞 a) 1 = idealPow 𝔞 u.count := by
  rw [← List.foldl_map, ← List.prod_eq_foldl, idealPow, prod_list_map_count]
  exact prod_subset (subset_univ _) fun a _ ha => by simp [List.count_eq_zero.2 (mt List.mem_toFinset.2 ha)]

theorem getLastD_partials {E : Type} [Field E] (𝔞 : Fin δ → FractionalIdealOf E) (σ : Fin δ → ℕ) :
    (partials 𝔞 σ).getLastD 1 = idealPow 𝔞 σ := by
  rw [partials, List.getLastD_eq_getLast?, List.getLast?_scanl, Option.getD_some, foldl_mul_eq,
    funext (count_factorList σ)]

section
variable {J : Type} [Enumeration J] {μ : J → Shape δ}

theorem mem_weights {σ : Fin δ → ℕ} : σ ∈ weights μ ↔ ∃ (j : J) (Q : SST (μ j)), Q.1.wt = σ := by
  simp [weights, Enumeration.complete]

/-- The entry of a table of the weights at the weight of a tableau. -/
theorem lookup_weights {β : Type} (f : (Fin δ → ℕ) → β) {j : J} (Q : SST (μ j)) :
    ((weights μ).map fun σ => (σ, f σ)).lookup Q.1.wt = some (f Q.1.wt) := by
  have mem : Q.1.wt ∈ weights μ := mem_weights.2 ⟨j, Q, rfl⟩
  generalize weights μ = L at mem
  induction L <;> grind

theorem lookup_partials {E : Type} [Field E] (𝔞 : Fin δ → FractionalIdealOf E) {j : J} (Q : SST (μ j)) :
    ((((weights μ).map fun σ => (σ, partials 𝔞 σ)).lookup Q.1.wt).getD []).getLastD 1 = idealPow 𝔞 Q.1.wt := by
  rw [lookup_weights, Option.getD_some, getLastD_partials]

end

/-! ## Matrices `1 + ∑ u_ba ε_ba` -/

variable {P : Finset (Fin δ × Fin δ)}

theorem units_apply (u : P → R) (b a : Fin δ) :
    units P u b a = (if b = a then 1 else 0) + if h : (b, a) ∈ P then u ⟨_, h⟩ else 0 := by
  rw [units, Matrix.add_apply, one_apply, Matrix.sum_apply]
  congr 1
  split_ifs with h
  · rw [Fintype.sum_eq_single (⟨_, h⟩ : P) fun p hp => single_apply_of_ne _ _ _ _ _ fun e => hp (by ext <;> simp [e])]
    simp
  · exact sum_eq_zero fun p _ => single_apply_of_ne _ _ _ _ _ fun e => h (e.1 ▸ e.2 ▸ p.2)

theorem units_map (f : R →+* R') (u : P → R) : (units P u).map f = units P (f ∘ u) := by
  ext b a
  simp only [map_apply, units_apply, map_add]
  split_ifs <;> simp

theorem ptMat_map (f : R →+* R') (u : Pts P l) : (ptMat R u).map f = ptMat R' u :=
  (units_map ..).trans (congrArg _ (funext fun _ => map_natCast ..))

theorem lowerUni_units (h : P ⊆ below δ) (u : P → R) : LowerUni (units P u) :=
  ⟨fun a => by have := mt (@h (a, a)) (by simp); simp [units_apply, this],
    fun a b e => by have := mt (@h (a, b)) (by simpa using e.le); simp [units_apply, this, e.ne]⟩

theorem units_below {γ : Matrix (Fin δ) (Fin δ) R} (h : LowerUni γ) : units (below δ) (fun p => γ p.1.1 p.1.2) = γ := by
  ext b a
  rcases lt_trichotomy a b with e | rfl | e
  · simp [units_apply, e, e.ne']
  · simp [units_apply, h.1]
  · simp [units_apply, e.ne, e.not_gt, h.2 b a e]

theorem block_subset : block δ g ⊆ below δ := fun p => by
  simp only [mem_filter, mem_univ, true_and, Fin.lt_def]
  omega

/-- PAPER. Proof of Lemma C.8 (a): the exponent of `{0, …, l}^(δ(δ-1)/2)` is the number of positions below the
diagonal. -/
theorem card_below (δ : ℕ) : #(below δ) = δ * (δ - 1) / 2 := by
  rw [card_filter, Fintype.sum_prod_type, ← sum_range_id, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun b _ => by rw [← card_filter, filter_gt_eq_Iio, Fin.card_Iio]

theorem card_block (hg : g ≤ δ) : #(block δ g) = tg δ g := by
  have columns : #{a : Fin δ | a.1 < g} = g := by simp [Fin.card_filter_val_lt, hg]
  have rows : #{b : Fin δ | g ≤ b.1} = δ - g := by
    have := card_filter_add_card_filter_not (s := univ) fun a : Fin δ => a.1 < g
    simp only [columns, not_lt, Finset.card_fin] at this
    omega
  refine (congrArg card ?_).trans ((card_product _ _).trans ((congrArg₂ _ rows columns).trans (mul_comm _ _)))
  ext p
  simp [and_comm]

theorem card_pts : Fintype.card (Pts P l) = (1 + l) ^ #P := by simp [add_comm]

/-! ## Part (a), first paragraph: the number `𝗋 = (1 + l)^(δ²)`, which also opens the proof of D.1 -/

/-- `𝗋` bounds `2^δ`. -/
theorem two_pow_le_pow (hl : 1 ≤ l) : 2 ^ δ ≤ (1 + l) ^ δ ^ 2 :=
  (Nat.pow_le_pow_left (by omega) δ).trans (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow two_ne_zero δ))

/-- `𝗋` bounds `δ²`. -/
theorem sq_le_pow (hl : 1 ≤ l) : δ ^ 2 ≤ (1 + l) ^ δ ^ 2 := (Nat.lt_pow_self (by omega)).le

private theorem sq_pow_le : ((1 + l) ^ (δ * (δ - 1) / 2)) ^ 2 ≤ (1 + l) ^ δ ^ 2 := by
  logs [2 * (δ * (δ - 1) / 2) ≤ δ ^ 2]

/-- `𝗋` bounds `(dim V_ν)²`, by (Dimension) of Fact 20.2. -/
theorem dimV_sq_le_pow (ν : Shape δ) : dimV ν ^ 2 ≤ (1 + ν.cols) ^ δ ^ 2 :=
  (Nat.pow_le_pow_left (dimV_le ν) 2).trans sq_pow_le

/-- `𝗋` bounds `dim V_λ` for the shapes with at most `2 l` columns. -/
theorem dimV_le_pow {lam : Shape δ} (h : lam.cols ≤ 2 * l) : dimV lam ≤ (1 + l) ^ δ ^ 2 := by
  refine (dimV_le lam).trans (le_trans ?_ sq_pow_le)
  rw [← pow_mul, mul_comm _ 2, pow_mul]
  exact Nat.pow_le_pow_left (by nlinarith) _

/-- `𝗋` bounds the number of the points, which list the matrices that are tried. -/
theorem card_pts_le : Fintype.card (Pts P l) ≤ (1 + l) ^ δ ^ 2 := by
  rw [card_pts]
  exact Nat.pow_le_pow_right (by omega) ((card_le_univ _).trans_eq (by simp [sq]))

/-- The lower unitriangular matrices of order `δ` with entries in `{0, …, l}`. -/
@[expose] def fullGrid (δ l : ℕ) : Set (Matrix (Fin δ) (Fin δ) ℤ) := {γ | LowerUni γ ∧ ∀ b a, γ b a ∈ Set.Icc (0 : ℤ) l}

theorem ptMat_mem (h : P ⊆ below δ) (hl : 1 ≤ l) (u : Pts P l) : ptMat ℤ u ∈ fullGrid δ l := by
  refine ⟨lowerUni_units h _, fun b a => ?_⟩
  rw [ptMat, units_apply, Set.mem_Icc]
  split_ifs with e e' e'
  · exact absurd (h e') (by simp [e])
  · omega
  · have := (u ⟨_, e'⟩).2
    omega
  · omega

theorem range_ptMat (hl : 1 ≤ l) : Set.range (ptMat ℤ : Pts (below δ) l → _) = fullGrid δ l := by
  refine (Set.range_subset_iff.2 (ptMat_mem subset_rfl hl)).antisymm fun γ h => ?_
  refine ⟨fun p => ⟨(γ p.1.1 p.1.2).toNat, by have := (h.2 p.1.1 p.1.2).2; omega⟩, .trans ?_ (units_below h.1)⟩
  exact congrArg _ (funext fun p => Int.toNat_of_nonneg (h.2 ..).1)

/-- PAPER. Proof of Lemma C.8 (a), first paragraph: the number of lower unitriangular matrices with entries in
`{0, …, l}`. -/
theorem encard_fullGrid_le {δ l : ℕ} (hl : 1 ≤ l) : Set.encard
    {γ : Matrix (Fin δ) (Fin δ) ℤ | LowerUni γ ∧ ∀ b a, γ b a ∈ Set.Icc (0 : ℤ) l} ≤ (1 + l) ^ δ ^ 2 := by
  rw [← fullGrid, ← range_ptMat hl, ← Set.image_univ]
  refine (Set.encard_image_le ..).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  exact_mod_cast card_pts_le

/-! ## Part (a), second paragraph: the tableaux, column by column -/

/-- The sequences `(A_1, …, A_i)` of sets with `c_1, …, c_i` elements: the tableaux of the shape with these columns. -/
abbrev Segment (ν : Shape δ) {i : ℕ} (h : i ≤ ν.cols) : Type := Word δ fun j : Fin i => ν.len (j.castLE h)

/-- The sequence `(A_1, …, A_i)`, extended by `A_j = [c_j]` for `j > i`. -/
@[expose] def extendTop {i : ℕ} (h : i ≤ ν.cols) (A : Segment ν h) : Tab ν :=
  fun j => if e : j.1 < i then A ⟨j, e⟩ else top ν j

/-- The first `n` columns of a tableau, extended. -/
theorem extendTop_take (A : Tab ν) (n : ℕ) :
    extendTop (min_le_right n ν.cols) (fun j => A (j.castLE (min_le_right ..))) = fun j => if j.1 < n then A j
      else top ν j := by
  ext j : 1
  simp [extendTop]

/-- Proof of C.8 (a), second paragraph: every sequence with `A_(j+1) ≤ A_j` extends to a semistandard tableau. -/
theorem semistandard_extend {i : ℕ} (h : i ≤ ν.cols) {A : Segment ν h} (hA : A.Semistandard) :
    Word.Semistandard (extendTop h A) := (Word.semistandard_iff_colLE ν.monotone_len).2 fun a b e => by
  have top := (Word.semistandard_iff_colLE ν.monotone_len).1 (semistandard_top ν) a b e
  unfold extendTop
  split_ifs with hb ha ha
  exacts [hA.colLE (fun _ _ le => ν.monotone_len le) (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) (a.1.le_succ.trans_eq e), by omega,
    top.trans (colLE_iff_psum.2 (dom_eps_head (A ⟨a, ha⟩)).1), top]

/-- Proof of C.8 (a), second paragraph: hence there are at most `dim V_ν` such sequences. A sequence is written as its
extension, a tableau with the property `P`, and there are `dim V_ν` semistandard ones by (Characters) of Fact 20.8. -/
theorem length_le_dimV {P : Tab ν → Prop} (card : Nat.card {A // P A} ≤ dimV ν) {L : List (Tab ν)} (nodup : L.Nodup)
    (members : ∀ A ∈ L, P A) : L.length ≤ dimV ν := by
  have count := Nat.card_le_card_of_injective
    (fun k : Fin L.length => (⟨L.get k, members _ (L.get_mem k)⟩ : {A // P A})) fun k k' e =>
      List.nodup_iff_injective_get.1 nodup (congrArg Subtype.val e)
  exact le_trans (by simpa using count) card

/-- Proof of C.8 (a), second paragraph: there are at most `2^δ` possibilities for the next column. -/
theorem card_col_le (c : ℕ) : Fintype.card (IndexSubset δ c) ≤ 2 ^ δ :=
  (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq (by simp)

/-! ## Part (a), third paragraph: coordinates -/

/-- Proof of Lemma C.8 (a), third paragraph: the coordinate of `γ 𝗉_ν` at `A` is the product of the minors of `γ` on the
rows `A_i` and the columns `[c_i]`. -/
theorem coord_eq_prod (γ : Matrix (Fin δ) (Fin δ) R) (A : Tab ν) : (wordMat ν.len γ *ᵥ hw ν R) A =
    ∏ i, (γ.submatrix (A i).increasingList (Fin.castLE (ν.len_le i))).det := by
  rw [← wordVal_eq_mulVec_hw]
  exact prod_congr rfl fun _ _ => det_transpose _

/-- Proof of C.8 (a), third paragraph: the size of the coordinate if the entries of `γ` lie in `{0, …, l}`. -/
theorem abs_coord_le {γ : Matrix (Fin δ) (Fin δ) ℤ} (h : ∀ b a, γ b a ∈ Set.Icc (0 : ℤ) ν.cols) (A : Tab ν) :
    |wordVal ν.len γ A| ≤ (δ * ν.cols) ^ (δ * ν.cols) := by
  rw [wordVal_eq_mulVec_hw, coord_eq_prod, abs_prod, pow_mul]
  refine (prod_le_prod₀ (g := fun _ => ((δ : ℤ) * ν.cols) ^ δ) (fun _ _ => abs_nonneg _) fun i _ => ?_).trans_eq
    (by simp)
  have hc := ν.len_le i
  have hl : (1 : ℤ) ≤ ν.cols := by exact_mod_cast i.pos
  have hδ : (1 : ℤ) ≤ δ := by exact_mod_cast (ν.len_pos i).trans_le hc
  refine (abs_det_le_pow (x := (ν.cols : ℤ)) fun r s => (abs_of_nonneg (h ..).1).trans_le (h ..).2).trans ?_
  rw [Fintype.card_fin]
  calc _ ≤ ((δ : ℤ) * ν.cols) ^ ν.len i := by gcongr
    _ ≤ _ := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hδ hl) hc

/-- Proof of C.8 (a), third paragraph: the coordinate has at most `C l δ log (2 δ l)` bits, with `C = 3`. -/
theorem bits_coord_le (h0 : ν ≠ 0) {γ : Matrix (Fin δ) (Fin δ) ℤ} (h : ∀ b a, γ b a ∈ Set.Icc (0 : ℤ) ν.cols)
    (A : Tab ν) : (bits (wordVal ν.len γ A) : ℝ) ≤ 3 * ν.cols * δ * Real.log (2 * δ * ν.cols) := by
  have hl := Shape.cols_pos.2 h0
  have hD : 1 ≤ δ * ν.cols := Nat.mul_pos ((ν.len_pos ⟨0, hl⟩).trans_le (ν.len_le _)) hl
  have size : (wordVal ν.len γ A).natAbs ≤ (δ * ν.cols) ^ (δ * ν.cols) := by
    exact_mod_cast (Int.natCast_natAbs _).trans_le (abs_coord_le h A)
  rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (ν.cols : ℝ), mul_comm (ν.cols : ℝ), ← Nat.cast_mul, bits_int]
  generalize δ * ν.cols = D at *
  obtain ⟨s, hs⟩ : ∃ s, max 1 (wordVal ν.len γ A).natAbs.size = s + 1 := ⟨_, (Nat.sub_add_cancel (le_max_left ..)).symm⟩
  have digits : 2 ^ s ≤ D ^ D := by
    cases s with
    | zero => exact Nat.one_le_pow _ _ hD
    | succ s => exact (Nat.lt_size.1 (by omega)).trans size
  rw [hs]
  logs

/-! ## Part (a), third paragraph: the tensors span -/

open MvPolynomial in
/-- The polynomial that gives the values of the functional `φ` at the tensors `γ 𝗉_ν`. -/
@[expose] noncomputable def valPoly (P : Finset (Fin δ × Fin δ)) (φ : Module.Dual F (Tab ν → F)) : MvPolynomial P F :=
  ∑ A, C (φ (Pi.single A 1)) * wordVal ν.len (units P X) A

/-- Proof of C.8 (a), third paragraph: the values of a functional at the `γ 𝗉_ν` are given by a polynomial in the
entries of `γ`. -/
theorem eval_valPoly (φ : Module.Dual F (Tab ν → F)) (z : P → F) :
    MvPolynomial.eval z (valPoly P φ) = φ (wordVal ν.len (units P z)) := by
  have : (units P MvPolynomial.X).map (MvPolynomial.eval z) = units P z :=
    (units_map ..).trans (congrArg _ (funext fun _ => MvPolynomial.eval_X _))
  simp only [valPoly, map_sum, map_mul, MvPolynomial.eval_C, ← wordVal_map, this]
  conv_rhs => rw [pi_eq_sum_univ' (wordVal ν.len (units P z)), map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul, smul_eq_mul, mul_comm]

open MvPolynomial in
/-- Proof of C.8 (a), third paragraph: the polynomial has degree at most `l` in each entry. -/
theorem degreeOf_valPoly (h : P ⊆ below δ) (φ : Module.Dual F (Tab ν → F)) (p : P) :
    (valPoly P φ).degreeOf p ≤ ν.cols := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun A _ => (degreeOf_C_mul_le _ _ _).trans ?_)
  refine (degreeOf_prod_le _ _ _).trans ((sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
  rw [wedge_col_castLE, col_apply, compound_apply, increasingList_head, det_apply']
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun σ _ => ?_)
  rw [← map_intCast (C : F →+* _)]
  refine (degreeOf_C_mul_le _ _ _).trans ?_
  refine (degreeOf_prod_le _ _ _).trans
    ((sum_le_sum (g := fun s => if s.1 = p.1.2.1 then 1 else 0) fun s _ => ?_).trans ?_)
  · simp only [submatrix_apply, Fin.castLEOrderEmb_apply, units_apply]
    split_ifs with e e' e''
    any_goals exact absurd (h e') (by simp [e])
    all_goals simp [degreeOf_X]
    all_goals grind
  · rw [← card_filter]
    exact card_le_one.2 (by grind)

/-- Proof of C.8 (a), third paragraph: a functional that vanishes at the points of `{0, …, l}^P` vanishes at all
matrices `1 + ∑ u_ba ε_ba`. -/
theorem eq_zero_of_pts [CharZero F] (h : P ⊆ below δ) {φ : Module.Dual F (Tab ν → F)}
    (hφ : ∀ u : Pts P ν.cols, φ (wordVal ν.len (ptMat F u)) = 0) (z : P → F) : φ (wordVal ν.len (units P z)) = 0 := by
  classical
  rw [← eval_valPoly, MvPolynomial.eq_zero_of_eval_zero_at_prod_finset (valPoly P φ)
    (fun _ => (range (ν.cols + 1)).image Nat.cast) (fun p => ?_) fun x hx => ?_, map_zero]
  · rw [card_image_of_injective _ Nat.cast_injective, card_range, Nat.lt_succ_iff]
    exact degreeOf_valPoly h φ p
  · simp only [mem_image, mem_range] at hx
    choose u hu hx using hx
    rw [eval_valPoly, ← hφ fun p => ⟨u p, hu p⟩, ← funext hx]
    rfl

/-- The tensors `γ 𝗉_ν` at the points of `{0, …, l}^P` span `V_ν`. -/
@[expose] def Spans (P : Finset (Fin δ × Fin δ)) (ν : Shape δ) (F : Type*) [Field F] : Prop :=
  Submodule.span F (Set.range fun u : Pts P ν.cols => wordVal ν.len (ptMat F u)) = V ν F

/-- "The argument above": the functional is zero by (Irreducibility) of Fact 20.2. -/
private theorem spans_of [CharZero F] (h : P ⊆ below δ)
    (e : ∀ γ, LowerUni γ → ∃ z : P → F, wordVal ν.len γ = wordVal ν.len (units P z)) : Spans P ν F := by
  have : Infinite F := .of_injective _ Nat.cast_injective
  refine le_antisymm (Submodule.span_le.2 (Set.forall_mem_range.2 fun n => wordVal_mem_VW _)) ?_
  rw [← span_wordVal_lowerUni, Submodule.span_le]
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨z, e⟩ := e γ hγ
  exact e ▸ (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => eq_zero_of_pts h
    (fun u => (Submodule.mem_dualAnnihilator φ).1 hφ _ (Submodule.subset_span ⟨u, rfl⟩)) z

/-- Proof of C.8 (a), third paragraph: for the lower unitriangular `γ` with entries in `{0, …, l}` (`range_ptMat`) the
`γ 𝗉_ν` span `V_ν`. -/
theorem spans_below [CharZero F] : Spans (below δ) ν F := spans_of subset_rfl fun _ h => ⟨_, by rw [units_below h]⟩

/-! ## Part (b), first paragraph: fewer tensors span for `ν = m ω_g` -/

/-- Proof of C.8 (b), first paragraph: column operations reduce the block in the first `g` rows and columns to the
identity matrix without changing the exterior product of the first `g` columns (the case of one factor). -/
theorem exists_block {ι : Type} [Fintype ι] {d : ι → ℕ} (hd : ∀ i, d i = g) (hg : g ≤ δ)
    {γ : Matrix (Fin δ) (Fin δ) F} (h : LowerUni γ) :
    ∃ u : block δ g → F, wordVal d γ = wordVal d (units (block δ g) u) := by
  let t : Matrix (Fin δ) (Fin δ) F := of fun b a => if b.1 < g ↔ a.1 < g then γ b a else 0
  have ht : LowerUni t := ⟨fun a => by simp [t, h.1], fun a b e => by simp [t, h.2 a b e]⟩
  have hu : IsUnit t.det := by
    rw [det_of_isLowerTriangular t fun a b hab => ht.2 a b hab]
    simp [ht.1]
  have := invertibleOfIsUnitDet t hu
  have hi := blockTriangular_inv_of_blockTriangular (M := t) (b := Shape.ω δ g) fun a b hab => ite_eq_right <| by
    simp only [Shape.ω_apply] at hab
    split_ifs at hab <;> omega
  have e : units (block δ g) (fun p => (γ * t⁻¹) p.1.1 p.1.2) = γ * t⁻¹ := by
    ext b a
    rw [units_apply]
    by_cases hp : (b, a) ∈ block δ g
    · rw [dite_eq_left hp, ite_eq_right (by rintro rfl; simp at hp; omega), zero_add]
    rw [dite_eq_right hp, add_zero, ← one_apply, ← mul_nonsing_inv t hu]
    refine (mul_apply ..).trans ((sum_congr rfl fun c _ => ?_).trans (mul_apply ..).symm)
    simp only [mem_filter, mem_univ, true_and] at hp
    by_cases hc : b.1 < g ↔ c.1 < g
    · simp [t, hc]
    by_cases hb : b.1 < g
    · simp [t, hc, h.2 b c (Fin.lt_def.2 (by omega))]
    · simp [hi (i := c) (j := a) (by simp only [Shape.ω_apply]; split_ifs <;> omega)]
  have e' : wordVal d t (headWord fun i => (hd i).trans_le hg) = 1 := prod_eq_one fun i _ => by
    rw [wedge_col_castLE, col_apply, compound_apply, headWord, increasingList_head]
    refine (det_of_isLowerTriangular _ fun a b hab => ?_).trans (prod_eq_one fun a _ => ht.1 _)
    exact ht.2 (a.castLE ((hd i).trans_le hg)) (b.castLE ((hd i).trans_le hg)) hab
  refine ⟨fun p => (γ * t⁻¹) p.1.1 p.1.2, ?_⟩
  rw [e, ← one_smul F (wordVal d (γ * t⁻¹)), ← e', ← wordVal_mul_block _ _ (t := t) fun i a b ha hb => ite_eq_right ?_,
    nonsing_inv_mul_cancel_right _ _ hu]
  rw [hd] at ha hb
  omega

/-- Proof of C.8 (b), first paragraph: `γ 𝗉_ν = γ' 𝗉_ν` for a matrix `γ' = 1 + ∑_(a ≤ g < b) u_ba ε_ba`. -/
theorem exists_block_power (hg : g ≤ δ) {γ : Matrix (Fin δ) (Fin δ) F} (h : LowerUni γ) : ∃ u : block δ g → F,
    wordVal (m • Shape.ω δ g).len γ = wordVal (m • Shape.ω δ g).len (units (block δ g) u) :=
  exists_block (Shape.len_smul_ω hg) hg h

/-- Proof of C.8 (b), first paragraph: the tensors `γ' 𝗉_ν` with all `u_ba ∈ {0, …, m}` span `V_{m,g}`. -/
theorem spans_block [CharZero F] (hg : g ≤ δ) : Spans (block δ g) (m • Shape.ω δ g) F :=
  spans_of block_subset fun _ => exists_block_power hg

/-- Proof of C.8 (b), first paragraph: there are `(1 + m)^t` of these tensors. -/
theorem card_pts_block (h0 : 0 < g) (hg : g ≤ δ) :
    Fintype.card (Pts (block δ g) (m • Shape.ω δ g).cols) = (1 + m) ^ tg δ g := by
  rw [card_pts, card_block hg, Shape.cols_smul, Shape.cols_ω h0 hg, mul_one]

/-! ## The tensors that the algorithm tries, and the first basis `(w_k)` among them -/

variable (ν)

theorem pos_subset : pos ν ⊆ below δ := by
  unfold pos
  split
  exacts [block_subset, subset_rfl]

/-- Proof of C.8, (a) third paragraph and (b) first paragraph: the tensors that the algorithm tries span `V_ν(ℚ)`. -/
theorem spans_pos : Spans (pos ν) ν ℚ := by
  unfold pos
  split_ifs with h
  · have := spans_block (F := ℚ) (m := ν.cols) h.1.2.le
    rwa [← h.2.2] at this
  · exact spans_below

variable {ν}

theorem pos_power (h0 : 0 < g) (hg : g < δ) (hm : δ ^ 2 ≤ m) : pos (m • ω δ g) = block δ g := by
  have e : (m • ω δ g).colLen 0 = g := by
    rw [colLen_smul_ω hg.le, ite_eq_left ((pow_pos (h0.trans hg) 2).trans_le hm)]
  have e' : (m • ω δ g).cols = m := by rw [cols_smul, cols_ω h0 hg.le, mul_one]
  rw [pos, ite_eq_left, e]
  rw [IsPower, e, e']
  exact ⟨⟨h0, hg⟩, hm, rfl⟩

/-- The vectors chosen greedily form the lexicographically first basis: every other independent family lacks one of them
before its first additional member. -/
private theorem indepRows_first {K W κ : Type} [Field K] [AddCommGroup W] [Module K W] [DecidableEq κ] [Enumeration κ]
    {v : κ → W} {s : Set κ} (hs : LinearIndepOn K v s) {j : κ} (hj : j ∈ s) (hj' : j ∉ indepRows K v) :
    ∃ k ∈ indepRows K v, k ∉ s ∧ (Enumeration.list : List κ).idxOf k < (Enumeration.list : List κ).idxOf j := by
  by_contra! h
  have key (n) : ∀ k, (Enumeration.list : List κ).idxOf k = n → n < (Enumeration.list : List κ).idxOf j →
      v k ∈ Submodule.span K (v '' (s \ {j})) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro k rfl hk
      by_cases e : k ∈ indepRows K v
      · exact Submodule.subset_span ⟨k, ⟨by_contra fun e' => (h k e e').not_gt hk, fun e' => hk.ne (e' ▸ rfl)⟩, rfl⟩
      · refine Submodule.span_le.2 ?_ (not_not.1 ((mem_indepRows v).not.1 e))
        rintro _ ⟨i, hi, rfl⟩
        exact ih _ hi i rfl (hi.trans hk)
  refine hs.notMem_span hj (Submodule.span_le.2 ?_ (not_not.1 ((mem_indepRows v).not.1 hj')))
  rintro _ ⟨i, hi, rfl⟩
  exact key _ i rfl hi

private theorem pairwise_lt_pi {ι κ : Type} [DecidableEq ι] [LT κ] {values : List κ} (sorted : values.Pairwise (· < ·))
    {l : List ι} (nodup : l.Nodup) : (List.pi l fun _ => values).Pairwise fun f g =>
      l.pmap f (fun _ => id) < l.pmap g fun _ => id := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨new, rest⟩ := List.nodup_cons.1 nodup
    have entries (b : κ) (f : ∀ j ∈ l, κ) :
        (i :: l).pmap (List.Pi.cons i l b f) (fun _ => id) = b :: l.pmap f fun _ => id := by
      rw [List.pmap_cons, List.Pi.cons_def]
      exact congrArg₂ _ (dite_eq_left rfl)
        (List.pmap_congr_left _ fun j mem _ _ => dite_eq_right fun e : j = i => new (e ▸ mem))
    simp only [List.pi_cons, List.pairwise_flatMap, List.pairwise_map, List.forall_mem_map, entries]
    exact ⟨fun _ _ => (ih rest).imp .cons, sorted.imp fun lt _ _ _ _ => .rel lt⟩

/-- The points are listed in the lexicographic order of their entries. -/
theorem pairwise_lt_pts :
    (Enumeration.list : List (Pts P l)).Pairwise fun u u' => Enumeration.list.map u < Enumeration.list.map u' := by
  have sorted := @pairwise_lt_pi P _ (Classical.decEq _) _ _ (List.pairwise_lt_finRange (l + 1)) _ Enumeration.nodup
  refine List.pairwise_map.2 (sorted.imp fun lt => ?_)
  simpa only [← List.pmap_eq_map (p := (· ∈ Enumeration.list)) (H := fun _ => id)] using lt

variable (ν)

private theorem indep_iff {s : Set (Pts P ν.cols)} : LinearIndepOn ℚ (fun u => wordVal ν.len (ptMat ℚ u)) s ↔
    LinearIndepOn ℚ (fun u => ssVal ν (ptMat ℚ u)) s := by
  simp only [← yM_mulVec_ssVal]
  exact (yM ν ℚ).mulVecLin.linearIndependent_iff (LinearMap.ker_eq_bot.2 yMat_injective)

/-- Proof of C.8 (a), end of the third paragraph: the tensors `w_k` form a basis of `V_ν(ℚ)`, and it is the
lexicographically first one among the bases that consist of such tensors. -/
theorem first_spec : LinearIndepOn ℚ (fun u : Pts (pos ν) ν.cols => wordVal ν.len (ptMat ℚ u)) (first ν) ∧
    Submodule.span ℚ ((fun u : Pts (pos ν) ν.cols => wordVal ν.len (ptMat ℚ u)) '' first ν) = V ν ℚ ∧
    ∀ s : Set (Pts (pos ν) ν.cols), LinearIndepOn ℚ (fun u => wordVal ν.len (ptMat ℚ u)) s → ∀ j ∈ s, j ∉ first ν →
      ∃ k ∈ first ν, k ∉ s ∧ Enumeration.list.map k < Enumeration.list.map j := by
  refine ⟨(indep_iff ν).2 (linearIndepOn_indepRows _), ?_, fun s hs j mem new => ?_⟩
  swap
  · obtain ⟨k, chosen, missing, earlier⟩ := indepRows_first ((indep_iff ν).1 hs) mem new
    have place (u : Pts (pos ν) ν.cols) := List.idxOf_lt_length_iff.2 (Enumeration.complete u)
    have lex := List.pairwise_iff_getElem.1 pairwise_lt_pts _ _ (place k) (place j) earlier
    exact ⟨k, chosen, missing, by simpa using lex⟩
  have e := congrArg (Submodule.map (yM ν ℚ).mulVecLin)
    (span_indepRows (K := ℚ) fun u : Pts (pos ν) ν.cols => ssVal ν (ptMat ℚ u))
  simp only [Submodule.map_span, ← Set.range_comp', Set.image_image, mulVecLin_apply, yM_mulVec_ssVal] at e
  exact e.trans (spans_pos ν)

theorem card_first : Fintype.card (SST ν) = Fintype.card (first ν) := by
  rw [← dimV_eq_card, dimV, ← (first_spec ν).2.1, Set.image_eq_range]
  exact finrank_span_eq_card (first_spec ν).1

/-- The `k`-th point of the first basis gets the `k`-th semistandard tableau as its number. -/
@[expose] noncomputable def num : SST ν ≃ first ν := (Enumeration.equiv _).symm.trans
  ((finCongr ((Enumeration.card_eq _).trans ((card_first ν).trans (Enumeration.card_eq _).symm))).trans
    (Enumeration.equiv _))

/-- The matrices `γ_k`; as there are `dim V_ν` of them, they are numbered by the semistandard tableaux. -/
@[expose] noncomputable def gam (R : Type*) [CommRing R] (k : SST ν) : Matrix (Fin δ) (Fin δ) R := ptMat R (num ν k).1

theorem point_eq (k : SST ν) : point ν k = gam ν ℚ k := by
  have members : (Enumeration.list : List (first ν)).map Subtype.val = Enumeration.list.filter (· ∈ first ν) := by
    change (List.filterMap _ _).map _ = _
    induction (Enumeration.list : List (Pts (pos ν) ν.cols)) with
    | nil => rfl
    | cons u l ih => by_cases h : u ∈ first ν <;> simp [h, ih]
  have lt : (Enumeration.equiv _).symm k < (Enumeration.list : List (first ν)).length :=
    ((Enumeration.equiv _).symm.trans
      (finCongr ((Enumeration.card_eq _).trans ((card_first ν).trans (Enumeration.card_eq _).symm))) k).2
  rw [point, ← members, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using lt), Option.getD_some,
    List.getElem_map]
  rfl

/-- The tensors `w_k = γ_k 𝗉_ν`. -/
@[expose] noncomputable def vec (k : SST ν) : Tab ν → ℚ := wordVal ν.len (gam ν ℚ k)

/-- The matrix `𝖸` of the coordinates `x_Q` of the `w_k`, as columns. -/
@[expose] noncomputable def flagY : Matrix (SST ν) (SST ν) ℚ := of fun Q k => ssVal ν (gam ν ℚ k) Q

theorem gam_map (f : R →+* R') (k : SST ν) : (gam ν R k).map f = gam ν R' k := ptMat_map ..

/-- Lemma C.8 (a), second item: the `γ_k` are lower unitriangular with entries in `{0, …, l}`, and the `w_k = γ_k 𝗉_ν`
form a basis of `V_ν(ℚ)`. -/
theorem gam_spec {ν : Shape δ} (h : ν ≠ 0) : (∀ k, gam ν ℤ k ∈ fullGrid δ ν.cols ∧
      vec ν k = wordMat ν.len ((gam ν ℤ k).map Int.cast) *ᵥ hw ν ℚ) ∧
    LinearIndependent ℚ (vec ν) ∧ Submodule.span ℚ (Set.range (vec ν)) = V ν ℚ := by
  refine ⟨fun k => ⟨ptMat_mem (pos_subset ν) (cols_pos.2 h) _, ?_⟩, (first_spec ν).1.comp _ (Equiv.injective _), ?_⟩
  · rw [← wordVal_eq_mulVec_hw, vec, ← gam_map ν (Int.castRingHom ℚ)]
    rfl
  · rw [← (first_spec ν).2.1, Set.image_eq_range, ← (num ν).surjective.range_comp]
    rfl

/-! ## Part (a), fourth paragraph: Gram matrices and functionals -/

/-- Proof of C.8 (a), fourth paragraph: the matrix `𝖸` has an inverse. -/
theorem isUnit_flagY : IsUnit (flagY ν) :=
  linearIndependent_cols_iff_isUnit.1 (((indep_iff ν).1 (first_spec ν).1).comp _ (Equiv.injective _))

variable {ν}

/-- Proof of C.8 (a), fourth paragraph: `T(γ 𝗉_ν, γ' 𝗉_ν) = ∏_i (∧^(c_i) h)(γ e_[c_i], γ' e_[c_i])`; for `H = 1` this is
the standard inner product. -/
theorem form_eq_prod (H γ γ' : Matrix (Fin δ) (Fin δ) R) : wordVal ν.len γ ⬝ᵥ wordMat ν.len H *ᵥ wordVal ν.len γ' =
    ∏ i, (compound _ γ).col (head (ν.len_le i)) ⬝ᵥ compound _ H *ᵥ (compound _ γ').col (head (ν.len_le i)) := by
  rw [wordVal_dotProduct ν.len_le, wordVal_apply ν.len_le, wordMat, of_apply]
  refine prod_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc, compound_mul, compound_mul, compound_transpose]
  rfl

/-- Proof of C.8 (a), fourth paragraph: each factor is a determinant of order `c_i ≤ δ`. -/
theorem factor_eq_det {c : ℕ} (hc : c ≤ δ) (H γ γ' : Matrix (Fin δ) (Fin δ) R) :
    (compound c γ).col (head hc) ⬝ᵥ compound c H *ᵥ (compound c γ').col (head hc) =
      ((γᵀ * H * γ').submatrix (Fin.castLE hc) (Fin.castLE hc)).det := by
  refine .trans ?_ ((compound_apply _ (head hc) (head hc)).trans (by rw [increasingList_head]; rfl))
  rw [Matrix.mul_assoc, compound_mul, compound_mul, compound_transpose]
  rfl

section Inverse

variable [Algebra ℚ R] {κ : Type*}

variable (ν R) in
/-- The matrix `𝖸⁻¹` over `R`. -/
noncomputable abbrev flagInv : Matrix (SST ν) (SST ν) R := (flagY ν)⁻¹.map (algebraMap ℚ R)

/-- A matrix on `V_ν` is found from its values at the `w_k` by means of `𝖸⁻¹`. -/
theorem eq_mul_flagInv (M : Matrix κ (SST ν) R) :
    M = (of fun a k => (M *ᵥ ssVal ν (gam ν R k)) a) * flagInv ν R := by
  have e : (of fun a k => (M *ᵥ ssVal ν (gam ν R k)) a) = M * (flagY ν).map (algebraMap ℚ R) := by
    ext a k
    rw [of_apply, ← gam_map ν (algebraMap ℚ R), ssVal_map]
    rfl
  rw [e, Matrix.mul_assoc, ← Matrix.map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (isUnit_flagY ν)),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

/-- Proof of C.8 (a), fourth paragraph, and of D.1, Step 4: `𝖸⁻¹` transforms the matrix of the values of a form at the
`(w_k, w_k')` into its matrix in the basis `(y_Q)`. -/
theorem eq_conj_flagInv (M : Matrix (SST ν) (SST ν) R) : M = (flagInv ν R)ᵀ *
    (of fun k k' => ssVal ν (gam ν R k) ⬝ᵥ M *ᵥ ssVal ν (gam ν R k')) * flagInv ν R := by
  let Y : Matrix (SST ν) (SST ν) R := (of fun Q k => ssVal ν (gam ν R k) Q)ᵀ
  have e : (flagInv ν R)ᵀ * Y = 1 := by
    simpa using congrArg transpose (eq_mul_flagInv (1 : Matrix (SST ν) (SST ν) R)).symm
  conv_lhs => rw [← Matrix.one_mul M, ← e, Matrix.mul_assoc, eq_mul_flagInv (Y * M), ← Matrix.mul_assoc]
  simp only [← mulVec_mulVec]
  rfl

/-- Proof of C.8 (a), fourth paragraph: `x_A = ∑_k b_k (w_k)_A` for `x = ∑_k b_k w_k`; for the vector `x` with the
coordinates `z` the `b_k` are found with the inverse matrix. -/
theorem coord_eq_flagInv (z : SST ν → R) (A : Tab ν) :
    (yM ν R *ᵥ z) A = ∑ k, (flagInv ν R *ᵥ z) k * wordVal ν.len (gam ν R k) A := by
  conv_lhs => rw [eq_mul_flagInv (yM ν R), ← mulVec_mulVec]
  simp only [yM_mulVec_ssVal]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Inverse

/-! ## Part (b), second paragraph -/

section Numbers

variable (h0 : 0 < g) (hg : g < δ)
include h0 hg

private theorem one_le_pred : (1 : ℚ) ≤ δ - 1 := by
  have : (2 : ℚ) ≤ δ := by exact_mod_cast (by omega : 2 ≤ δ)
  linarith

/-- Proof of C.8 (b), second paragraph: `rk L_{m,g} ≥ (1 + m / (δ - 1))^t`, by (20.2); `rk L_{m,g} = dim V_{m,g}` by
`rk_weylLattice`, and `t ≥ δ - 1` is `pred_le_tg`. -/
theorem pow_le_dimV : (1 + m / (δ - 1) : ℚ) ^ tg δ g ≤ dimV (m • Shape.ω δ g) := by
  have := one_le_pred h0 hg
  rw [dimV_smul_ω, prod_comm, ← prod_product', ← card_block hg.le, ← prod_const,
    show block δ g = ({b | g ≤ b.1} : Finset (Fin δ)) ×ˢ ({a | a.1 < g} : Finset (Fin δ)) by ext; simp [and_comm]]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  simp only [mem_product, mem_filter, mem_univ, true_and] at hp
  have below : (p.2 : ℚ) < p.1 := by exact_mod_cast hp.2.trans_le hp.1
  have inside : (p.1 : ℚ) + 1 ≤ δ := by exact_mod_cast p.1.2
  exact add_le_add_right (div_le_div_of_nonneg_left m.cast_nonneg (by linarith)
    (by linarith [p.2.1.cast_nonneg (α := ℚ)])) 1

private theorem pow_pred_le : (1 + m / (δ - 1) : ℚ) ^ (δ - 1) ≤ dimV (m • Shape.ω δ g) :=
  have := one_le_pred h0 hg
  (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (pred_le_tg h0 hg)).trans (pow_le_dimV h0 hg)

variable (hm : δ ^ 2 ≤ m)
include hm

/-- Proof of C.8 (b), second paragraph: `1 + m / (δ - 1) ≥ δ + 2`. -/
theorem add_two_le : (δ + 2 : ℚ) ≤ 1 + m / (δ - 1) := by logs [one_le_pred h0 hg]

/-- Proof of C.8 (b), second paragraph: `(1 + m / (δ - 1))² ≥ 1 + m`. -/
theorem one_add_le_sq : (1 + m : ℚ) ≤ (1 + m / (δ - 1)) ^ 2 := by
  have pos : (0 : ℚ) < δ - 1 := one_pos.trans_le (one_le_pred h0 hg)
  have large : (δ - 1 : ℚ) ≤ m / (δ - 1) := by linarith [add_two_le h0 hg hm]
  calc (1 + m : ℚ) = 1 + m / (δ - 1) * (δ - 1) := by rw [div_mul_cancel₀ _ pos.ne']
    _ ≤ 1 + m / (δ - 1) * (m / (δ - 1)) := by gcongr
    _ ≤ _ := by nlinarith

/-- Proof of C.8 (b), second paragraph: `(1 + m)^t ≤ (rk L_{m,g})²`. -/
theorem pow_le_dimV_sq : (1 + m) ^ tg δ g ≤ dimV (m • Shape.ω δ g) ^ 2 := by
  have := one_le_pred h0 hg
  refine (Nat.cast_le (α := ℚ)).1 ?_
  push_cast
  calc _ ≤ ((1 + m / (δ - 1) : ℚ) ^ 2) ^ tg δ g := by gcongr; exact one_add_le_sq h0 hg hm
    _ = ((1 + m / (δ - 1) : ℚ) ^ tg δ g) ^ 2 := pow_right_comm ..
    _ ≤ _ := by gcongr; exact pow_le_dimV h0 hg

/-- Proof of C.8 (b), second paragraph: `2^δ ≤ (δ + 2)^(δ - 1) ≤ rk L_{m,g}`. -/
theorem two_pow_le_dimV : 2 ^ δ ≤ (δ + 2) ^ (δ - 1) ∧ (δ + 2) ^ (δ - 1) ≤ dimV (m • Shape.ω δ g) := by
  refine ⟨?_, by exact_mod_cast
    (pow_le_pow_left₀ (by positivity) (add_two_le h0 hg hm) _).trans (pow_pred_le h0 hg)⟩
  logs [4 ≤ δ + 2]

/-- Proof of C.8 (b), last sentence: `m` and `δ` are at most `rk L_{m,g}`. -/
theorem le_dimV : m ≤ dimV (m • Shape.ω δ g) ∧ δ ≤ dimV (m • Shape.ω δ g) :=
  have h := two_pow_le_dimV h0 hg hm
  ⟨(Nat.le_add_left ..).trans (one_add_le_dimV h0 hg m), Nat.lt_two_pow_self.le.trans (h.1.trans h.2)⟩

end Numbers

end Weyl

open Weyl Shape

variable {δ l g m : ℕ} {ν : Shape δ}

/-- The numbers that bound the time in the proof of C.8: `2^δ`, `(dim V_ν)²`, the number of the matrices `γ`, `l`,
`δ`. -/
@[expose] noncomputable def work (ν : Shape δ) : ℕ :=
  max (max (2 ^ δ) (max (dimV ν ^ 2) (Fintype.card (Pts (pos ν) ν.cols)))) (max ν.cols δ)

theorem two_pow_le_work (ν : Shape δ) : 2 ^ δ ≤ work ν := by
  unfold work
  omega

theorem dimV_sq_le_work (ν : Shape δ) : dimV ν ^ 2 ≤ work ν := by
  unfold work
  omega

theorem card_pts_le_work (ν : Shape δ) : Fintype.card (Pts (pos ν) ν.cols) ≤ work ν := by
  unfold work
  omega

theorem cols_le_work (ν : Shape δ) : ν.cols ≤ work ν := by
  unfold work
  omega

theorem rank_le_work (ν : Shape δ) : δ ≤ work ν := δ.lt_two_pow_self.le.trans (two_pow_le_work ν)

theorem work_pos (ν : Shape δ) : 0 < work ν := δ.two_pow_pos.trans_le (two_pow_le_work ν)

/-- Lemma C.8 (a), first paragraph of the proof: these numbers are at most `(1 + l)^(δ²)`. -/
theorem work_le_pow (h : ν.cols ≤ l) (hl : 1 ≤ l) : work ν ≤ (1 + l) ^ δ ^ 2 := by
  have mono : (1 + ν.cols) ^ δ ^ 2 ≤ (1 + l) ^ δ ^ 2 := by gcongr
  have rank : δ ≤ (1 + l) ^ δ ^ 2 := Nat.lt_two_pow_self.le.trans (two_pow_le_pow hl)
  have cols : ν.cols ≤ (1 + l) ^ δ ^ 2 := by
    obtain rfl | hδ := δ.eq_zero_or_pos
    · simp [Shape.cols, row, extendByZero]
    · exact (h.trans (Nat.le_add_left ..)).trans (Nat.le_self_pow (by positivity) _)
  exact max_le (max_le (two_pow_le_pow hl) (max_le ((dimV_sq_le_pow ν).trans mono) (card_pts_le.trans mono)))
    (max_le cols rank)

/-- Lemma C.8 (b), second paragraph: for `ν = m ω_g`, `m ≥ δ²`, they are at most `(rk L_{m,g})²`. -/
theorem work_smul_ω_le (h0 : 0 < g) (hg : g < δ) (hm : δ ^ 2 ≤ m) : work (m • ω δ g) ≤ dimV (m • ω δ g) ^ 2 := by
  have sq := Nat.le_self_pow two_ne_zero (dimV (m • ω δ g))
  have two := (two_pow_le_dimV h0 hg hm).1.trans (two_pow_le_dimV h0 hg hm).2
  have ⟨cols, rank⟩ := le_dimV h0 hg hm
  rw [work, pos_power h0 hg hm, card_pts_block h0 hg.le, cols_smul, cols_ω h0 hg.le, mul_one]
  exact max_le (max_le (two.trans sq) (max_le le_rfl (pow_le_dimV_sq h0 hg hm)))
    (max_le (cols.trans sq) (rank.trans sq))

end QL
