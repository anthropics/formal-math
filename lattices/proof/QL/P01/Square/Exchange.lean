/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Tensor.Two
import QL.Comb.Fun
import QL.P01.Weyl.Rep
public import QLStatement.P01.Lemmas.Descent.Chart
import QL.LinAlg.Tensor.Shuffle

/-! # One pair of factors: the maps `π_c`, the affine chart, minors -/

public section

/-! ## The maps `π_c` (Definition 21.1) and the affine chart (Definition 21.3), on one pair of factors

Here `δ = g + l` wherever the chart occurs, and `u` has `l` rows and `g` columns. -/

namespace QL.Square

open Matrix Set.powersetCard
open scoped Kronecker

variable {R R' : Type*} [CommRing R] [CommRing R'] {δ n g l c a b N : ℕ}

/-- Given `S` and `W`, only the term of `T₀ = W \ S` remains in `∑ T, shuffle S T W * f T`. -/
theorem sum_shuffle_right {S W : Finset (Fin δ)} (T₀ : IndexSubset δ b) (hT₀ : T₀.1 = W \ S) (f : IndexSubset δ b → R) :
    ∑ T : IndexSubset δ b, (shuffle S T.1 W : R) * f T = (shuffle S T₀.1 W : R) * f T₀ := by
  refine Finset.sum_eq_single T₀ (fun T _ hT => ?_) (by simp)
  rw [shuffle, ite_eq_right fun e => hT (Subtype.ext ?_), Int.cast_zero, zero_mul]
  rw [hT₀, ← e.2, Finset.union_sdiff_cancel_left e.1]

/-- Given `S` and `T`, only the term of `W₀ = S ∪ T` remains in `∑ W, shuffle S T W * f W`. -/
theorem sum_shuffle_union {S T : Finset (Fin δ)} (W₀ : IndexSubset δ N) (hW₀ : S ∪ T = W₀.1) (f : IndexSubset δ N → R) :
    ∑ W : IndexSubset δ N, (shuffle S T W.1 : R) * f W = (shuffle S T W₀.1 : R) * f W₀ := by
  refine Finset.sum_eq_single W₀ (fun W _ hW => ?_) (by simp)
  rw [shuffle, ite_eq_right fun e => hW (Subtype.ext (e.2.symm.trans hW₀)), Int.cast_zero, zero_mul]

/-- PAPER. Definition 21.1: `π_0` is the identity. -/
theorem piC_zero :
    (piC δ g 0 : Matrix (IndexSubset δ g × IndexSubset δ g) (IndexSubset δ g × IndexSubset δ g) ℤ) = 1 := by
  ext ⟨P, Q⟩ ⟨S, S'⟩
  rw [piC, of_apply, Finset.sum_eq_single (⟨∅, rfl⟩ : IndexSubset δ 0)
    (fun C _ hC => absurd (Subtype.ext (Finset.card_eq_zero.1 C.2)) hC) (by simp), one_apply]
  simp only [shuffle_empty_left, shuffle_empty_right, Subtype.val_inj, Prod.mk.injEq, zero_mul, pow_zero,
    mul_ite, mul_one, mul_zero, ← ite_and]
  exact if_congr (by rw [and_comm, eq_comm (a := S')]) rfl rfl

/-- `π_c` commutes with the maps that a matrix induces on exterior powers. -/
theorem piC_mul_kronecker (γ : Matrix (Fin δ) (Fin n) R) :
    (piC δ g c).map (Int.cast : ℤ → R) * (compound g γ ⊗ₖ compound g γ) =
      (compound (g - c) γ ⊗ₖ compound (g + c) γ) * (piC n g c).map (Int.cast : ℤ → R) := by
  have cast (k : ℕ) : (piC k g c).map (Int.cast : ℤ → R) = (-1 : R) ^ (c * (g - c)) •
      ((1 : Matrix (IndexSubset k (g - c)) _ R) ⊗ₖ (wedgeMat k c g (g + c)).map Int.cast *
        (((wedgeMat k (g - c) c g).map Int.cast)ᵀ ⊗ₖ (1 : Matrix (IndexSubset k g) _ R)).submatrix
          (Equiv.prodAssoc ..).symm
          id) := by
    ext q p
    simp [piC, mul_apply, Fintype.sum_prod_type, one_apply, wedgeMat, mul_comm]
  have comul := congrArg transpose (wedgeMat_mul_kronecker (a := g - c) (b := c) (c := g) γᵀ)
  simp only [transpose_mul, ← kroneckerMap_transpose, compound_transpose, transpose_transpose] at comul
  have assoc : ((compound (g - c) γ ⊗ₖ compound c γ) ⊗ₖ compound g γ).submatrix (Equiv.prodAssoc ..).symm
      (Equiv.prodAssoc ..).symm = compound (g - c) γ ⊗ₖ (compound c γ ⊗ₖ compound g γ) :=
    Matrix.ext fun _ _ => mul_assoc ..
  rw [cast, cast, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (_ ⊗ₖ compound _ γ),
    ← mul_kronecker_mul, ← wedgeMat_mul_kronecker, Matrix.mul_one, ← Matrix.one_mul (compound (g - c) γ),
    mul_kronecker_mul, Matrix.mul_assoc, ← assoc, submatrix_mul_equiv, ← mul_kronecker_mul, comul, Matrix.mul_one]
  conv_rhs => rw [← Matrix.one_mul (compound g γ), ← Matrix.mul_assoc, Matrix.mul_one, mul_kronecker_mul]
  rfl

/-- The tensor `π_c* (e_[g-c] ⊗ e_[g+c])` of the proof of Lemma 21.4 (a), as a matrix. -/
@[expose] def tauC (h : g + c ≤ δ) : Matrix (IndexSubset δ g) (IndexSubset δ g) ℤ :=
  of fun S S' => piC δ g c (head (by omega), head h) (S, S')

/-- For `c ≥ 1` the map `π_c` vanishes at `ξ ⊗ ξ` if `ξ` is decomposable. -/
theorem piC_mulVec_wedge (hc : 0 < c) (x : Fin g → Fin δ → R) :
    (piC δ g c).map (Int.cast : ℤ → R) *ᵥ tensorOfTwo (wedge x) (wedge x) = 0 := by
  have : IsEmpty (IndexSubset g (g + c)) := ⟨fun S => by have := S.le; omega⟩
  ext q
  have h := congrFun (congrFun (piC_mul_kronecker (g := g) (c := c) (of x)ᵀ) q) (head le_rfl, head le_rfl)
  rw [mul_apply, mul_apply, Finset.univ_eq_empty (α := IndexSubset g (g - c) × IndexSubset g (g + c)),
    Finset.sum_empty] at h
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h
  rw [kroneckerMap_apply, ← wedge_col, ← wedge_col, increasingList_head]
  rfl

theorem gam_zero : gam (0 : Matrix (Fin l) (Fin g) R) = 1 := by
  simp [gam]

/-- PAPER. After Definition 21.3: `γ_u γ_w = γ_(u+w)`. -/
theorem gam_add (u w : Matrix (Fin l) (Fin g) R) : gam (u + w) = gam u * gam w := by
  simp [gam, fromBlocks_multiply, add_comm]

theorem gam_map (f : R →+* R') (u : Matrix (Fin l) (Fin g) R) : gam (u.map f) = (gam u).map f := by
  rw [gam, gam, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_one _ f.map_zero f.map_one,
    Matrix.map_one _ f.map_zero f.map_one, Matrix.map_zero _ f.map_zero]

theorem xi_map (f : R →+* R') (u : Matrix (Fin l) (Fin g) R) (S : IndexSubset (g + l) g) :
    xi (u.map f) S = f (xi u S) := by
  rw [xi, gam_map, compound_map]
  rfl

/-- `⟨ξ(u), ξ(w)⟩ = det (1 + wᵀ u)` for the bilinear pairing. -/
theorem xi_dotProduct (u w : Matrix (Fin l) (Fin g) R) : xi w ⬝ᵥ xi u = (1 + wᵀ * u).det := by
  have e (u : Matrix (Fin l) (Fin g) R) :
      xi u = wedge fun s => (gam u).col ((head (Nat.le_add_right g l)).increasingList s) :=
    funext fun _ => (wedge_col ..).symm
  rw [e, e, wedge_dotProduct]
  refine congrArg det ?_
  ext r s
  have hc (j : Fin g) : Fin.castLEOrderEmb (Nat.le_add_right g l) j = Fin.castAdd l j := rfl
  simp [increasingList_head, hc, dotProduct, Fin.sum_univ_add, gam, mul_apply, one_apply, eq_comm (a := s)]

/-- PAPER. Definition 21.3: `D_0 = 1`. -/
@[simp] theorem D_zero (u : Matrix (Fin l) (Fin g) R) : D 0 u = 1 := det_isEmpty

theorem D_smul (z : R) (u : Matrix (Fin l) (Fin g) R) : D c (z • u) = z ^ c * D c u := by
  have e := det_smul (of fun i j : Fin c => extendByZero (fun r => extendByZero (u r) (g - c + j)) i) z
  rw [Fintype.card_fin] at e
  rw [D, D, ← e]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, of_apply, extendByZero]
  split_ifs <;> simp

/-- PAPER. After Definition 21.3: `D_α = ∏_{i ≤ m} D_(c_i)`. -/
theorem Dsh_eq_prod {lam : Shape δ} (h : lam.row (min g l) = 0) {m : ℕ} (hm : lam.cols ≤ m)
    (u : Matrix (Fin l) (Fin g) R) : Dsh lam u = ∏ i : Fin m, D (lam.colLen i) u := by
  rw [Fin.prod_univ_eq_prod_range (fun i => D (lam.colLen i) u), ← Finset.prod_fiberwise_of_maps_to
    (t := Finset.Icc 0 (min g l)) (g := lam.colLen) fun i _ => by simp [lam.colLen_le_iff, h],
    ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _), Finset.prod_insert (by simp),
    Finset.prod_eq_one fun i hi => by rw [(Finset.mem_filter.1 hi).2, D_zero], one_mul]
  refine Finset.prod_congr rfl fun c hc => ?_
  rw [← lam.card_colLen_eq hm (Finset.mem_Icc.1 hc).1, ← Finset.prod_const]
  exact Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

/-- After Definition 21.3: `D_λ` is homogeneous of degree `|λ|`, for its values (for the polynomial:
`isHomogeneous_Dsh`). -/
theorem Dsh_smul {lam : Shape δ} (h : lam.row (min g l) = 0) (z : R) (u : Matrix (Fin l) (Fin g) R) :
    Dsh lam (z • u) = z ^ lam.size * Dsh lam u := by
  simp only [Dsh_eq_prod h le_rfl, D_smul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    lam.size_eq_sum_colLen le_rfl, Finset.sum_range]

/-- PAPER. Definition 21.3: `D_c(u)` is the minor on the first `c` rows and the last `c` columns. -/
theorem D_eq (hg : c ≤ g) (hl : c ≤ l) (u : Matrix (Fin l) (Fin g) R) :
    D c u = (u.submatrix (Fin.castLE hl) fun j : Fin c => (⟨g - c + j, by omega⟩ : Fin g)).det := by
  rw [D]
  congr 1
  ext i j
  rw [of_apply, extendByZero_of_lt _ (i.2.trans_le hl), extendByZero_of_lt _ (by omega)]
  rfl

/-- At the matrix with ones in the positions `(g + i, g + 1 - i)` every `D_c` is `±1`. -/
theorem D_anti (hc : c ≤ min g l) :
    D c (of fun (b : Fin l) (a : Fin g) => if b.1 + a.1 + 1 = g then (1 : R) else 0) ^ 2 = 1 := by
  obtain ⟨hg, hl⟩ := le_min_iff.1 hc
  have e : D c (of fun (b : Fin l) (a : Fin g) => if b.1 + a.1 + 1 = g then (1 : R) else 0) =
      ((1 : Matrix (Fin c) (Fin c) R).submatrix Fin.revPerm id).det := by
    rw [D_eq hg hl]
    congr 1
    ext i j
    simp only [submatrix_apply, of_apply, one_apply, Fin.revPerm_apply, id, Fin.ext_iff, Fin.val_rev, Fin.val_castLE]
    exact if_congr (by omega) rfl rfl
  rw [e, det_permute, det_one, mul_one, ← Int.cast_pow, ← Units.val_pow_eq_pow_val, Int.units_sq]
  simp

theorem gam_apply_self (u : Matrix (Fin l) (Fin g) R) (i : Fin (g + l)) : gam u i i = 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [gam]

theorem gam_apply_of_lt (u : Matrix (Fin l) (Fin g) R) {i j : Fin (g + l)} (h : i < j) : gam u i j = 0 := by
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simpa [gam] using one_apply_ne (α := R) (show i ≠ j from fun e => (e ▸ h).false)
    | right j => simp [gam]
  | right i =>
    induction j using Fin.addCases with
    | left j => exact absurd h (Nat.lt_add_right i.1 j.2).le.not_gt
    | right j => simpa [gam] using one_apply_ne (α := R) (show i ≠ j from fun e => (e ▸ h).false)

/-- The row of `∧^c (gam u)` at the initial segment is the unit vector there. -/
theorem compound_gam_head (u : Matrix (Fin l) (Fin g) R) (h : c ≤ g + l) (T : IndexSubset (g + l) c) :
    compound c (gam u) (head h) T = if T = head h then 1 else 0 := by
  have e := congrFun (compound_mulVec_head (g := (gam u)ᵀ) (fun i j hij => gam_apply_of_lt u hij) h) T
  simpa [mulVec_single_one, compound_transpose, gam_apply_self, Pi.single_apply] using e

theorem xi_zero : xi (0 : Matrix (Fin l) (Fin g) R) = Pi.single (head (Nat.le_add_right g l)) 1 := by
  ext S
  rw [xi, gam_zero, compound_one, one_apply, Pi.single_apply]

theorem xi_add (u w : Matrix (Fin l) (Fin g) R) : xi (u + w) = compound g (gam u) *ᵥ xi w := by
  ext S
  rw [xi, gam_add, compound_mul, mul_apply]
  rfl

/-! ## The determinant of a sum; minors as coordinates of `ξ(u)` (proof of Proposition 21.7, Step 2) -/

namespace Sig

open Finset

variable {k : ℕ}

/-- The minors of a matrix with `n` rows and `k` columns: a set of rows and a set of as many columns. -/
abbrev Pos (n k : ℕ) : Type := {p : Finset (Fin n) × Finset (Fin k) // #p.1 = #p.2}

/-- A set of indices, with a number that is its cardinality. -/
@[expose] def colOf (S : Finset (Fin n)) (h : #S = a) : IndexSubset n a := ⟨S, mem_iff.2 h⟩

/-- The value of a minor. -/
@[expose]
def minor (A : Matrix (Fin n) (Fin k) R) (p : Pos n k) : R := compound #p.1.1 A (colOf p.1.1 rfl) (colOf p.1.2 p.2.symm)

/-- The complementary minor, for square matrices. -/
@[expose] def Pos.compl (p : Pos c c) : Pos c c := ⟨(p.1.1ᶜ, p.1.2ᶜ), by simp [card_compl, p.2]⟩

/-- A minor of the submatrix on the rows `f` and the columns `h`, as a minor of the matrix. -/
@[expose] def Pos.map (f : Fin a ↪o Fin n) (h : Fin b ↪o Fin k) (p : Pos a b) : Pos n k :=
  ⟨(p.1.1.map f.toEmbedding, p.1.2.map h.toEmbedding), by simp [p.2]⟩

theorem Pos.compl_injective : Function.Injective (Pos.compl : Pos c c → _) := fun _ _ e =>
  Subtype.ext (Prod.ext (_root_.compl_injective (congrArg (·.1.1) e)) (_root_.compl_injective (congrArg (·.1.2) e)))

theorem Pos.map_injective (f : Fin a ↪o Fin n) (h : Fin b ↪o Fin k) : Function.Injective (Pos.map f h) := fun _ _ e =>
  Subtype.ext (Prod.ext (Finset.map_injective _ (congrArg (·.1.1) e)) (Finset.map_injective _ (congrArg (·.1.2) e)))

private theorem minor_eq (A : Matrix (Fin n) (Fin k) R) {p : Pos n k} (S : IndexSubset n a) (T : IndexSubset k a)
    (hS : p.1.1 = S.1) (hT : p.1.2 = T.1) : minor A p = compound a A S T := by
  obtain rfl : #p.1.1 = a := hS ▸ S.card
  rw [minor, show colOf p.1.1 rfl = S from Subtype.ext hS, show colOf p.1.2 p.2.symm = T from Subtype.ext hT]

theorem minor_submatrix (f : Fin a ↪o Fin n) (h : Fin b ↪o Fin k) (A : Matrix (Fin n) (Fin k) R) (p : Pos a b) :
    minor (A.submatrix f h) p = minor A (p.map f h) := by
  rw [minor_eq A (IndexSubset.map f (colOf p.1.1 rfl)) (IndexSubset.map h (colOf p.1.2 p.2.symm)) rfl rfl,
    compound_apply, IndexSubset.emb_map, IndexSubset.emb_map]
  rfl

theorem minor_neg (A : Matrix (Fin n) (Fin k) R) (p : Pos n k) : minor (-A) p = (-1) ^ #p.1.1 * minor A p := by
  rw [minor, minor, compound_apply, compound_apply, submatrix_neg, Pi.neg_apply, Pi.neg_apply, det_neg,
    Fintype.card_fin]

/-- The Laplace expansion of the minor on the rows `W = I ∪ I'` along the rows `I`. -/
private theorem laplace (M : Matrix (Fin n) (Fin c) R) (I : IndexSubset n a) (I' : IndexSubset n b)
    (W : IndexSubset n c) (hd : Disjoint I.1 I'.1) (hW : I.1 ∪ I'.1 = W.1) :
    compound c M W (head le_rfl) = (shuffle I.1 I'.1 W.1 : R) * ∑ S : IndexSubset c a, ∑ T : IndexSubset c b,
      (shuffle S.1 T.1 univ : R) * (compound a M I S * compound b M I' T) := by
  have h := sum_shuffle_mul_compound Mᵀ I I' (head (le_refl c))
  simp only [compound_transpose, transpose_apply, (head (le_refl c)).coe_eq_univ] at h
  rw [h, sum_congr rfl fun _ _ => mul_comm .., sum_shuffle_union W hW, ← mul_assoc, ← Int.cast_mul,
    shuffle_mul_self hd hW, Int.cast_one, one_mul]

private theorem shuffle_compl_sq (S : Finset (Fin c)) : shuffle S Sᶜ univ ^ 2 = 1 :=
  (sq _).trans (shuffle_mul_self disjoint_compl_right (union_compl S))

/-- The sign of a term in the expansion of the determinant of a sum. -/
@[expose] def sumSign (p : Pos c c) : ℤ := shuffle p.1.1 p.1.1ᶜ univ * shuffle p.1.2 p.1.2ᶜ univ

theorem sumSign_sq (p : Pos c c) : sumSign p ^ 2 = 1 := by
  rw [sumSign, mul_pow, shuffle_compl_sq, shuffle_compl_sq, mul_one]

/-- The expansion of the determinant of a sum over the pairs of complementary minors. -/
theorem det_add_eq_sum (A B : Matrix (Fin c) (Fin c) R) :
    (A + B).det = ∑ p : Pos c c, (sumSign p : R) * (minor A p * minor B p.compl) := by
  let e : (Σ I : Finset (Fin c), IndexSubset c #I) ≃ Pos c c :=
    ⟨fun x => ⟨(x.1, x.2.1), x.2.2.symm⟩, fun p => ⟨p.1.1, p.1.2, p.2.symm⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← e.sum_comp, Fintype.sum_sigma]
  refine (detRowAlternating.toMultilinearMap.map_add_univ A B).trans (sum_congr rfl fun I _ => ?_)
  have h := laplace (of (I.piecewise A B)) (colOf I rfl) (colOf Iᶜ rfl) (head le_rfl) disjoint_compl_right
    ((union_compl I).trans (IndexSubset.coe_eq_univ _).symm)
  rw [compound_apply, increasingList_head, (head (le_refl c)).coe_eq_univ] at h
  refine Eq.trans h ?_
  rw [mul_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [sum_shuffle_right (b := #Iᶜ) (colOf J.1ᶜ (e ⟨I, J⟩).compl.2.symm) (compl_eq_univ_sdiff _), ← mul_assoc,
    ← Int.cast_mul]
  congr 2 <;> refine congrArg det (Matrix.ext fun r s => ?_)
  · exact congrFun (piecewise_eq_of_mem I A B (IndexSubset.increasingList_mem (colOf I rfl) r)) (J.increasingList s)
  · exact congrFun (piecewise_eq_of_notMem I A B (mem_compl.1 (IndexSubset.increasingList_mem (colOf Iᶜ rfl) r)))
      ((colOf J.1ᶜ (e ⟨I, J⟩).compl.2.symm).increasingList s)

private theorem disjoint_blocks (S : Finset (Fin g)) (T : Finset (Fin l)) :
    Disjoint (S.map (Fin.castAddEmb l)) (T.map (Fin.natAddEmb g)) := by
  simp only [disjoint_left, mem_map]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
  exact Fin.castAdd_ne_natAdd x y e.symm

/-- The set `S` at which `ξ(u)` has, up to sign, the coordinate `minor u p`: the indices in `[g]` that are not columns
of the minor, and its rows. -/
@[expose] def coord (p : Pos l g) : IndexSubset (g + l) g :=
  ⟨p.1.2ᶜ.map (Fin.castAddEmb l) ∪ p.1.1.map (Fin.natAddEmb g), by
    have := card_le_univ p.1.2
    rw [Set.powersetCard.mem_iff, card_union_of_disjoint (disjoint_blocks _ _), card_map, card_map, card_compl, p.2]
    simp only [Fintype.card_fin] at this ⊢
    omega⟩

/-- Proof of 21.7, Step 2: distinct minors belong to distinct `e_S`. -/
theorem coord_injective : Function.Injective (coord : Pos l g → _) := fun p q e => by
  have h (x) : x ∈ (coord p).1 ↔ x ∈ (coord q).1 := by rw [e]
  refine Subtype.ext (Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_))
  · simpa [coord, Fin.castAdd_ne_natAdd] using h (Fin.natAdd g x)
  · simpa [coord, (Fin.castAdd_ne_natAdd _ _).symm, not_iff_not] using h (Fin.castAdd l x)

/-- The sign by which a minor of `u` differs from the coordinate of `ξ(u)`. -/
@[expose] def coordSign (p : Pos l g) : ℤ :=
  shuffle (p.1.2ᶜ.map (Fin.castAddEmb l)) (p.1.1.map (Fin.natAddEmb g)) (coord p).1 * shuffle p.1.2ᶜ p.1.2 univ

theorem coordSign_sq (p : Pos l g) : coordSign p ^ 2 = 1 := by
  rw [coordSign, mul_pow, sq, sq, shuffle_mul_self disjoint_compl_left (by rw [union_comm, union_compl]), mul_one]
  exact shuffle_mul_self (disjoint_blocks _ _) rfl

/-- Proof of 21.7, Step 2: a minor of `u` is, up to sign, a coordinate of `ξ(u)`. -/
theorem minor_eq_xi (u : Matrix (Fin l) (Fin g) R) (p : Pos l g) : minor u p = coordSign p * xi u (coord p) := by
  have h := laplace ((gam u).submatrix id (Fin.castAdd l)) (IndexSubset.map (Fin.castAddOrderEmb l) (colOf p.1.2ᶜ rfl))
    (IndexSubset.map (Fin.natAddOrderEmb g) (colOf p.1.1 rfl)) (coord p) (disjoint_blocks _ _) rfl
  have e₁ (S : IndexSubset g #p.1.2ᶜ) : compound _ ((gam u).submatrix id (Fin.castAdd l))
      (IndexSubset.map (Fin.castAddOrderEmb l) (colOf p.1.2ᶜ rfl)) S = compound _ 1 (colOf p.1.2ᶜ rfl) S := by
    rw [compound_apply, IndexSubset.emb_map]
    exact congrArg det (Matrix.ext fun r s => by simp [gam])
  have e₂ (T : IndexSubset g #p.1.1) : compound _ ((gam u).submatrix id (Fin.castAdd l))
      (IndexSubset.map (Fin.natAddOrderEmb g) (colOf p.1.1 rfl)) T = compound _ u (colOf p.1.1 rfl) T := by
    rw [compound_apply, IndexSubset.emb_map]
    exact congrArg det (Matrix.ext fun r s => by simp [gam])
  simp only [e₁, e₂, compound_one] at h
  rw [sum_eq_single (colOf p.1.2ᶜ rfl) (fun S _ hS => by simp [one_apply_ne hS.symm]) (by simp),
    sum_shuffle_right (colOf p.1.2 p.2.symm) (by simp [colOf]), one_apply_eq, one_mul, ← mul_assoc,
    ← Int.cast_mul] at h
  have e₃ : xi u (coord p) = compound g ((gam u).submatrix id (Fin.castAdd l)) (coord p) (head le_rfl) := by
    rw [xi, compound_apply, compound_apply, increasingList_head, increasingList_head]
    rfl
  rw [show xi u (coord p) = coordSign p * minor u p from e₃.trans h, ← mul_assoc, ← Int.cast_mul, ← sq, coordSign_sq,
    Int.cast_one, one_mul]

/-- The columns `g - c + 1, …, g` of `D_c`. -/
@[expose] def lastCols (hg : c ≤ g) : Fin c ↪o Fin g :=
  OrderEmbedding.ofStrictMono (fun j => ⟨g - c + j, by omega⟩) fun _ _ h => Nat.add_lt_add_left h _

/-- A minor of the submatrix on the rows and columns of `D_c`, as a minor of `u`. -/
@[expose] def sub (hg : c ≤ g) (hl : c ≤ l) : Pos c c → Pos l g := Pos.map (Fin.castLEOrderEmb hl) (lastCols hg)

/-- Proof of 21.7, Step 2: `D_c(u' - u) = ∑ ± D(u) D'(u')` over the minors `D` of the submatrix on the rows and columns
of `D_c`, with the complementary minors `D'`. -/
theorem D_sub_eq_sum (hg : c ≤ g) (hl : c ≤ l) (u u' : Matrix (Fin l) (Fin g) R) : D c (u' - u) =
    ∑ p : Pos c c, ((sumSign p * (-1) ^ #p.1.1 : ℤ) : R) * (minor u (sub hg hl p) * minor u' (sub hg hl p.compl)) := by
  rw [D_eq hg hl, sub_eq_neg_add]
  refine (det_add_eq_sum (-u.submatrix (Fin.castLEOrderEmb hl) (lastCols hg))
    (u'.submatrix (Fin.castLEOrderEmb hl) (lastCols hg))).trans (sum_congr rfl fun p _ => ?_)
  rw [minor_neg, minor_submatrix, minor_submatrix, sub]
  push_cast
  ring

end Sig

/-! ## One factor of Lemma 21.4 (a) -/

open Sig

variable {p : ℕ}

/-- At the initial segments `π_c(xi u ⊗ xi u')` equals `π_c(xi 0 ⊗ xi (u' - u))`. -/
private theorem piC_pairing_reduce (u u' : Matrix (Fin l) (Fin g) R) (h₁ : g - c ≤ g + l) (h₂ : g + c ≤ g + l) :
    ((piC (g + l) g c).map (Int.cast : ℤ → R) *ᵥ tensorOfTwo (xi u) (xi u')) (head h₁, head h₂) =
      ((piC (g + l) g c).map (Int.cast : ℤ → R) *ᵥ tensorOfTwo (xi 0) (xi (u' - u))) (head h₁, head h₂) := by
  have e : tensorOfTwo (xi u) (xi u') =
      (compound g (gam u) ⊗ₖ compound g (gam u)) *ᵥ tensorOfTwo (xi 0) (xi (u' - u)) := by
    rw [kronecker_mulVec_tensorOfTwo, ← xi_add, ← xi_add, add_zero, add_sub_cancel]
  rw [e, mulVec_mulVec, piC_mul_kronecker, ← mulVec_mulVec]
  simp only [mulVec, dotProduct, kroneckerMap_apply, compound_gam_head, mul_ite, mul_one, mul_zero, map_apply,
    Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem shuffle_eq_one {S T W : Finset (Fin δ)} (lt : ∀ s ∈ S, ∀ t ∈ T, s < t) (hW : S ∪ T = W) :
    shuffle S T W = 1 :=
  (ite_eq_left ⟨Finset.disjoint_left.2 fun x hx hx' => (lt x hx x hx').false, hW⟩).trans
    (Finset.prod_eq_one fun s hs => Finset.prod_eq_one fun t ht => ite_eq_left (lt s hs t ht))

/-- The set `{p, …, p + c - 1}`. -/
private def mid (p c l : ℕ) : IndexSubset (p + c + l) c :=
  ofFinEmbEquiv ((Fin.natAddOrderEmb p).trans (Fin.castAddOrderEmb l))

private theorem mem_mid {x : Fin (p + c + l)} : x ∈ (mid p c l).1 ↔ p ≤ x.1 ∧ x.1 < p + c := by
  rw [mem_coe_iff, mid, mem_ofFinEmbEquiv_iff_mem_range]
  refine ⟨fun ⟨i, hi⟩ => hi ▸ ⟨Nat.le_add_right p i.1, Nat.add_lt_add_left i.2 p⟩, fun hx =>
    ⟨⟨x.1 - p, by omega⟩, Fin.ext ?_⟩⟩
  show p + (x.1 - p) = x.1
  omega

/-- The rows and columns of `D_c`. -/
private def pos (p : ℕ) (hl : c ≤ l) : Pos l (p + c) := Sig.sub (Nat.le_add_left c p) hl ⟨(.univ, .univ), rfl⟩

private theorem mem_rows {hl : c ≤ l} {x : Fin l} : x ∈ (pos p hl).1.1 ↔ x.1 < c := by
  simp only [pos, Sig.sub, Pos.map, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, e⟩ => e ▸ i.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

private theorem mem_cols {hl : c ≤ l} {x : Fin (p + c)} : x ∈ (pos p hl).1.2 ↔ p ≤ x.1 := by
  simp only [pos, Sig.sub, Pos.map, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, e⟩ => e ▸ by simp [lastCols], fun h => ⟨⟨x - p, by omega⟩, Fin.ext (by simp [lastCols, h])⟩⟩

/-- The set `{0, …, p - 1} ∪ {p + c, …, p + 2c - 1}`. -/
private def gap (p : ℕ) (hl : c ≤ l) : IndexSubset (p + c + l) (p + c) := Sig.coord (pos p hl)

private theorem mem_gap {hl : c ≤ l} {x : Fin (p + c + l)} :
    x ∈ (gap p hl).1 ↔ x.1 < p ∨ (p + c ≤ x.1 ∧ x.1 < p + c + c) := by
  simp only [gap, Sig.coord, Finset.mem_union, Finset.mem_map, Finset.mem_compl, mem_rows, mem_cols, not_le]
  refine ⟨?_, fun h => h.imp (fun h => ⟨⟨x, by omega⟩, h, rfl⟩) fun h => ⟨⟨x - (p + c), by omega⟩, ?_, Fin.ext ?_⟩⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> simp [hi]
  · exact Nat.sub_lt_left_of_lt_add h.1 h.2
  · simp [h.1]

/-- The coordinate of `ξ(w)` at `gap` is the minor `D_c(w)`. -/
private theorem xi_gap (hl : c ≤ l) (w : Matrix (Fin l) (Fin (p + c)) R) : xi w (gap p hl) = D c w := by
  have sign : coordSign (pos p hl) = 1 := by
    rw [coordSign, shuffle_eq_one (W := (Sig.coord _).1) _ rfl, shuffle_eq_one _ (by ext; simp [em']), mul_one]
    · simp only [Finset.mem_compl, mem_cols, Fin.lt_def]
      omega
    · simp only [Finset.forall_mem_map, Fin.lt_def, Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.val_castAdd,
        Fin.val_natAdd]
      omega
  have e := minor_eq_xi w (pos p hl)
  rw [sign, Int.cast_one, one_mul] at e
  rw [gap, ← e, pos, Sig.sub, ← minor_submatrix, D_eq (Nat.le_add_left c p) hl,
    minor_eq _ (head le_rfl) (head le_rfl) (by ext; simp [mem_head]) (by ext; simp [mem_head]),
    compound_apply, increasingList_head]
  rfl

private theorem shuffle_head_mid (h₁ : p + c - c ≤ p + c + l) :
    shuffle (head h₁).1 (mid p c l).1 (head (Nat.le_add_right (p + c) l)).1 = 1 := by
  refine shuffle_eq_one (fun s hs t ht => ?_) (Finset.ext fun x => ?_)
  · rw [mem_head] at hs
    exact Fin.lt_def.2 (by have := mem_mid.1 ht; omega)
  · rw [Finset.mem_union, mem_head, mem_mid, mem_head]
    omega

private theorem shuffle_mid_gap (hl : c ≤ l) (h₁ : p + c - c ≤ p + c + l) (h₂ : p + c + c ≤ p + c + l) :
    shuffle (mid p c l).1 (gap p hl).1 (head h₂).1 = (-1) ^ (c * (p + c - c)) := by
  refine Eq.trans (ite_eq_left ⟨?d, ?u⟩) ?p
  · have hs : ∀ s ∈ (mid p c l).1, (∏ t ∈ (gap p hl).1, if s < t then (1 : ℤ) else -1) = (-1) ^ (p + c - c) := by
      intro s hs
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ← (head h₁).2]
      congr 2
      ext t
      rw [Finset.mem_filter, mem_gap, mem_head, Fin.lt_def]
      have := mem_mid.1 hs
      omega
    rw [Finset.prod_congr rfl hs, Finset.prod_const, (mid p c l).2, ← pow_mul, mul_comm]
  · exact Finset.disjoint_left.2 fun x hx hx' => by
      have := mem_mid.1 hx
      have := mem_gap.1 hx'
      omega
  · ext x
    rw [Finset.mem_union, mem_mid, mem_gap, mem_head]
    omega

/-- At the initial segments `π_c(e ⊗ y)` is `y (gap p hl)`, for `e` the unit vector at `head`. -/
private theorem piC_head (hl : c ≤ l) (y : IndexSubset (p + c + l) (p + c) → R) (h₁ : p + c - c ≤ p + c + l)
    (h₂ : p + c + c ≤ p + c + l) :
    ((piC (p + c + l) (p + c) c).map (Int.cast : ℤ → R) *ᵥ
      tensorOfTwo (Pi.single (head (Nat.le_add_right (p + c) l)) 1) y) (head h₁, head h₂) = y (gap p hl) := by
  have hm : (mid p c l).1 = (head (Nat.le_add_right (p + c) l)).1 \ (head h₁).1 := by
    ext x
    rw [Finset.mem_sdiff, mem_mid, mem_head, mem_head]
    omega
  have hg : (gap p hl).1 = (head h₂).1 \ (mid p c l).1 := by
    ext x
    rw [Finset.mem_sdiff, mem_mid, mem_head, mem_gap]
    omega
  simp only [mulVec, dotProduct, map_apply, piC, of_apply, Fintype.sum_prod_type, Pi.single_apply, ite_mul, one_mul,
    tensorOfTwo_apply, zero_mul, mul_ite, mul_zero, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  calc _ = (-1) ^ (c * (p + c - c)) * ∑ C : IndexSubset (p + c + l) c,
        (shuffle (head h₁).1 C.1 (head (Nat.le_add_right (p + c) l)).1 : R) *
          ∑ S' : IndexSubset (p + c + l) (p + c), (shuffle C.1 S'.1 (head h₂).1 : R) * y S' := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = y (gap p hl) := by
        rw [sum_shuffle_right _ hm, sum_shuffle_right _ hg, shuffle_head_mid, shuffle_mid_gap hl h₁]
        push_cast
        rw [one_mul, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- One factor of Lemma 21.4 (a): `⟨π_c (ξ(u) ⊗ ξ(u')), e_[g-c] ⊗ e_[g+c]⟩ = D_c(u' - u)`. -/
theorem xi_tau_xi (hc : c ≤ g) (h : g + c ≤ g + l) (u u' : Matrix (Fin l) (Fin g) R) :
    xi u ⬝ᵥ (tauC h).map (Int.cast : ℤ → R) *ᵥ xi u' = D c (u' - u) := by
  have hl : c ≤ l := by omega
  have e : xi u ⬝ᵥ (tauC h).map (Int.cast : ℤ → R) *ᵥ xi u' = ((piC (g + l) g c).map (Int.cast : ℤ → R) *ᵥ
      tensorOfTwo (xi u) (xi u')) (head (by omega), head h) := by
    rw [mulVec, dotProduct_comm _ (tensorOfTwo _ _), tensorOfTwo_dotProduct_eq]
    rfl
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hc
  rw [e, piC_pairing_reduce, xi_zero, piC_head hl, xi_gap]

end QL.Square
