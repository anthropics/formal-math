/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Square.ChartNorm
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.RootsOfUnity.Complex
import QL.P01.Shape.Basic
import QL.P01.Shape.Alpha
import QL.LinAlg.Tensor.Two
import QL.P01.Square.Alpha
public import QL.P01.Square.Chart
import QL.P01.Square.Cauchy

/-! # Proposition 21.7 and its proof -/

public section

/-! ## The spaces `Y^(i)` (proof of Proposition 21.7, Step 1) -/

namespace QL.Square.Sig

open Matrix Shape MvPolynomial Module
open scoped Kronecker

variable {δ g l m i : ℕ}

private theorem eval_smul_of_isHomogeneous {σ : Type} {P : MvPolynomial σ ℂ} (hP : P.IsHomogeneous i) (z : ℂ)
    (x : σ → ℂ) : eval (z • x) P = z ^ i * eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hP.degree_eq_sum_deg_support hd, mul_left_comm]

private theorem isHomogeneous_of_eval_smul {σ : Type} {P : MvPolynomial σ ℂ}
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, eval (z • x) P = z ^ i * eval x P) : P.IsHomogeneous i := by
  rw [← sum_homogeneousComponent P]
  refine IsHomogeneous.sum _ _ _ fun n hn => ?_
  obtain rfl | hne := eq_or_ne n i
  · exact homogeneousComponent_isHomogeneous ..
  have hz := Complex.isPrimitiveRoot_exp (n + i + 1) (Nat.succ_ne_zero _)
  generalize Complex.exp _ = z at hz
  have e : ∑ k ∈ Finset.range (P.totalDegree + 1), z ^ k • homogeneousComponent k P = z ^ i • P :=
    MvPolynomial.funext fun x => by
      rw [smul_eval, ← h z (hz.norm'_eq_one (Nat.succ_ne_zero _)), ← sum_homogeneousComponent P, map_sum, map_sum]
      simp only [sum_homogeneousComponent, smul_eval,
        eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous _ P)]
  have e' := congrArg (homogeneousComponent n) e
  simp only [map_sum, map_smul, homogeneousComponent_of_mem (homogeneousComponent_mem _ P), smul_ite, smul_zero,
    Finset.sum_ite_eq, hn, ite_true] at e'
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right
    (sub_ne_zero.2 fun h => hne (hz.pow_inj (by omega) (by omega) h))] at e'
  exact e' ▸ isHomogeneous_zero ..

/-- The powers of two are distinct. -/
theorem two_pow_inj : Function.Injective fun i : ℕ => (2 : ℂ) ^ i := fun _ _ h =>
  Nat.pow_right_injective le_rfl (by beta_reduce at h ⊢; exact_mod_cast h)

variable (hg : g ∈ Set.Ioo 0 (g + l)) (m)

/-- The polynomial `⟨ξ(u)^m, y⟩` in the entries of `u`; it is conjugate linear in `y`. -/
@[expose] noncomputable def chartPoly : (Tab (m • ω (g + l) g) → ℂ) →ₗ⋆[ℂ] MvPolynomial (Fin l × Fin g) ℂ :=
  pairPoly (xiPow hg m (mvPolynomialX _ _ ℂ))

/-- Proof of 21.7, Step 1: `Y^(i)`, the `y ∈ V_m` for which `⟨ξ(u)^m, y⟩` is homogeneous of degree `i`. -/
@[expose] noncomputable def Ysp (i : ℕ) : Submodule ℂ (Tab (m • ω (g + l) g) → ℂ) :=
  V _ ℂ ⊓ (homogeneousSubmodule _ ℂ i).comap (chartPoly m hg)

/-- Proof of 21.7, Step 1: `Y = ⨁_(i ≤ e) Y^(i)`. -/
@[expose]
noncomputable def Yle (e : ℕ) : Submodule ℂ (Tab (m • ω (g + l) g) → ℂ) := (Finset.range (e + 1)).sup (Ysp m hg)

variable {hg m}

theorem eval_chartPoly (y : Tab (m • ω (g + l) g) → ℂ) (x : Fin l × Fin g → ℂ) :
    eval x (chartPoly m hg y) = inn (xiPow hg m (of x.curry)) y := by
  rw [chartPoly, eval_pairPoly, ← funext (xiPow_map (eval x) _)]
  exact congrArg (inn · y) (congrArg _ (Matrix.ext fun _ _ => eval_X _))

private theorem eq_zero_of_inn {y : Tab (m • ω (g + l) g) → ℂ} (hy : y ∈ V _ ℂ) (h : ∀ u, inn (xiPow hg m u) y = 0) :
    y = 0 := star_eq_zero.1 (eq_zero_of_xiPow (comp_mem_V (starRingEnd ℂ) hy) h)

/-- Proof of 21.7, Step 1: `dim Y^(i)` is at most the number of monomials of degree `i` in `t` variables. -/
theorem finrank_Ysp_le : finrank ℂ (Ysp m hg i) ≤ (g * l + i - 1).choose i := by
  simpa [mul_comm] using finrank_le_of_isHomogeneous _ (Y := Ysp m hg i) (fun _ hy => hy.2) fun y hy h0 =>
    eq_zero_of_inn hy.1 fun u => (eval_chartPoly y fun p => u p.1 p.2).symm.trans (by rw [chartPoly, h0, map_zero])

/-- The matrix `diag(1^g, z^(δ - g))`. -/
@[expose] def tor (g l : ℕ) (z : ℂ) : Matrix (Fin (g + l)) (Fin (g + l)) ℂ := diagonal fun a => if a.1 < g then 1 else z

/-- Proof of 21.7, Step 1: `diag(1^g, z^(δ - g))` maps `ξ(u)^m` to `ξ(zu)^m`. -/
theorem wordMat_tor_mulVec (z : ℂ) (u : Matrix (Fin l) (Fin g) ℂ) :
    wordMat _ (tor g l z) *ᵥ xiPow hg m u = xiPow hg m (z • u) := by
  have e : blk 1 (diagonal fun _ => z) = tor g l z :=
    (blk_diagonal ..).trans (congrArg diagonal (funext (Fin.addCases (by simp) (by simp))))
  simpa [e, ← smul_eq_diagonal_mul] using wordMat_blk_mulVec (hg := hg) (m := m) 1 (diagonal fun _ => z) u

/-- The exponent of `z` in the eigenvalue of `diag(1^g, z^(δ - g))` at a basis vector. -/
private def deg (A : Tab (m • ω (g + l) g)) : ℕ := ∑ a : Fin (g + l) with ¬a.1 < g, A.wt a

private theorem wordMat_tor (z : ℂ) :
    wordMat (m • ω (g + l) g).len (tor g l z) = diagonal fun A => z ^ deg A := by
  simp [tor, wordMat_diagonal, deg, Finset.prod_ite, Finset.prod_pow_eq_pow_sum]

private theorem eval_smul_chartPoly (z : ℂ) (y : Tab (m • ω (g + l) g) → ℂ) (x : Fin l × Fin g → ℂ) :
    eval (z • x) (chartPoly m hg y) = inn (xiPow hg m (of x.curry)) (wordMat _ (tor g l (star z)) *ᵥ y) := by
  rw [eval_chartPoly, show of (z • x).curry = z • of x.curry from rfl, ← wordMat_tor_mulVec, inn_mulVec, wordMat_tor,
    wordMat_tor, diagonal_conjTranspose]
  simp only [← star_pow]
  rfl

private theorem tor_mulVec {y : Tab (m • ω (g + l) g) → ℂ} (hy : y ∈ Ysp m hg i) (z : ℂ) :
    wordMat _ (tor g l z) *ᵥ y = z ^ i • y := by
  refine sub_eq_zero.1 (eq_zero_of_inn (hg := hg)
    (sub_mem (wordMat_mulVec_mem_VW _ hy.1) (Submodule.smul_mem _ _ hy.1)) fun u => ?_)
  have h := eval_smul_chartPoly (hg := hg) (star z) y fun p => u p.1 p.2
  rw [eval_smul_of_isHomogeneous hy.2, eval_chartPoly, star_star, ← star_pow, ← inn_smul_right] at h
  rw [inn, star_sub, dotProduct_sub, sub_eq_zero]
  exact h.symm

/-- Proof of 21.7, Step 1: the `Y^(i)` are the common eigenspaces on `V_m` of the `diag(1^g, z^(δ - g))`, `|z| = 1`. -/
theorem mem_Ysp_iff {y : Tab (m • ω (g + l) g) → ℂ} :
    y ∈ Ysp m hg i ↔ y ∈ V _ ℂ ∧ ∀ z : ℂ, ‖z‖ = 1 → wordMat _ (tor g l z) *ᵥ y = z ^ i • y :=
  ⟨fun hy => ⟨hy.1, fun z _ => tor_mulVec hy z⟩, fun hy => ⟨hy.1, isHomogeneous_of_eval_smul fun z hz x => by
    rw [eval_smul_chartPoly, hy.2 _ (by rwa [norm_star]), inn_smul_right, eval_chartPoly, star_pow, star_star]⟩⟩

/-- The projection onto the eigenspace for `z^i`. -/
private noncomputable def cut (i : ℕ) : Matrix (Tab (m • ω (g + l) g)) (Tab (m • ω (g + l) g)) ℂ :=
  diagonal fun A => if deg A = i then 1 else 0

private theorem cut_mulVec_mem (i : ℕ) {y : Tab (m • ω (g + l) g) → ℂ} (hy : y ∈ V _ ℂ) : cut i *ᵥ y ∈ Ysp m hg i := by
  refine mem_Ysp_iff.2 ⟨?_, fun z _ => funext fun A => ?_⟩
  · convert coeff_mem_of_eval_mem (V _ ℂ) (fun A => monomial (Finsupp.single () (deg A)) (y A)) one_ne_zero
      (fun z _ => ?_) (Finsupp.single () i) using 2 with A
    · simp [cut, mulVec_diagonal, coeff_monomial]
    · convert wordMat_mulVec_mem_VW (tor g l (z ())) hy using 2 with A
      simp [wordMat_tor, mulVec_diagonal, eval_monomial, mul_comm]
  · simp only [wordMat_tor, cut, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    split_ifs with h <;> simp [h]

/-- Proof of Proposition 21.7, Step 1: `V_m` is the sum of the `Y^(i)`. -/
theorem iSup_Ysp : ⨆ i, Ysp m hg i = V _ ℂ := by
  refine le_antisymm (iSup_le fun _ => inf_le_left) fun y hy => ?_
  rw [show y = ∑ i ∈ Finset.univ.image (deg (g := g) (l := l) (m := m)), cut i *ᵥ y by
    ext A; simp [cut, mulVec_diagonal]]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (cut_mulVec_mem i hy)

/-- Proof of 21.7, Step 1: `dim Y ≤ ∑_(i ≤ e) C(t + i - 1, i) = 𝖻_e`. -/
theorem finrank_Yle_le (e : ℕ) : finrank ℂ (Yle m hg e) ≤ bE (g * l) e := by
  have h (s : Finset ℕ) : finrank ℂ (s.sup (Ysp m hg) :) ≤ ∑ i ∈ s, (g * l + i - 1).choose i := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sup_cons, Finset.sum_cons]
      exact (Submodule.finrank_add_le_finrank_add_finrank ..).trans (add_le_add finrank_Ysp_le ih)
  refine (h _).trans_eq ?_
  simp only [← Nat.multichoose_eq]
  rw [Nat.sum_range_multichoose, add_comm, bE]

/-- Proof of 21.7, Step 1: `σ_α ∈ Y ⊗ Y`. As `V_m` is the sum of the `Y^(i)` and `D_α(u' - u)` is homogeneous of degree
`e` in the entries of `u`, `u'`, only the `Y^(i) ⊗ Y^(j)` with `i + j = e` occur. -/
theorem sigma_mem_Yle (α : Alpha hg m) : α.sigma ℂ ∈ tensorSpan (Yle m hg α.size) (Yle m hg α.size) := by
  have homogeneous : (wordMat _ (tor g l 2) ⊗ₖ wordMat _ (tor g l 2)) *ᵥ α.sigma ℂ = (2 : ℂ) ^ α.size • α.sigma ℂ := by
    refine sub_eq_zero.1 (eq_zero_of_xiPow₂ (hg := hg) (sub_mem (kronecker_mulVec_mem (fun _ => wordMat_mulVec_mem_VW _)
      (fun _ => wordMat_mulVec_mem_VW _) α.sigma_mem) (Submodule.smul_mem _ _ α.sigma_mem)) fun u u' => ?_)
    rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, ← kroneckerMap_transpose, ← wordMat_transpose,
      show (tor g l 2)ᵀ = tor g l 2 from diagonal_transpose _, kronecker_mulVec_tensorOfTwo, wordMat_tor_mulVec,
      wordMat_tor_mulVec, dotProduct_smul, chart_exchange, chart_exchange, ← smul_sub,
      Dsh_smul (by simpa using α.row_min)]
    exact sub_self _
  let T := (wordMat (m • ω (g + l) g).len (tor g l 2) ⊗ₖ wordMat (m • ω (g + l) g).len (tor g l 2)).mulVecLin
  let W (k : ℕ) := ⨆ q ∈ Finset.antidiagonal k, tensorSpan (Ysp m hg q.1) (Ysp m hg q.2)
  have sum : α.sigma ℂ ∈ ⨆ k, W k := by
    refine apply_mem_of_mem_tensorBy .id (W := ⨆ k, W k) (fun x hx y hy => ?_) (α.sigma_mem (F := ℂ))
    change tensorOfTwo x y ∈ _
    rw [← iSup_Ysp (hg := hg)] at hx hy
    induction hx using Submodule.iSup_induction' with
    | zero => simp
    | add x x' _ _ h h' => simpa using add_mem h h'
    | mem i x hx =>
      induction hy using Submodule.iSup_induction' with
      | zero => simp
      | add y y' _ _ h h' => simpa using add_mem h h'
      | mem j y hy =>
        exact Submodule.mem_iSup_of_mem (i + j) (Submodule.mem_iSup_of_mem (i, j)
          (Submodule.mem_iSup_of_mem (Finset.mem_antidiagonal.2 rfl) (mem_tensorBy hx hy)))
  have degree (k) : W k ≤ End.eigenspace T (2 ^ k) := iSup₂_le fun q hq => Submodule.span_le.2 <| by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine End.mem_eigenspace_iff.2 ((kronecker_mulVec_tensorOfTwo ..).trans ?_)
    rw [tor_mulVec hx, tor_mulVec hy, ← Finset.mem_antidiagonal.1 hq]
    ext
    simp [tensorOfTwo_apply, pow_add]
    ring
  have indep := (End.eigenspaces_iSupIndep T).comp (f := fun k : ℕ => (2 : ℂ) ^ k) two_pow_inj
  rw [iSup_split_single _ α.size, Submodule.mem_sup] at sum
  obtain ⟨x, hx, y, hy, e⟩ := sum
  have rest : y = 0 := Submodule.disjoint_def.1 (indep α.size) y
    (eq_sub_of_add_eq' e ▸ sub_mem (End.mem_eigenspace_iff.2 homogeneous) (degree _ hx))
    (iSup₂_mono (fun k _ => degree k) hy)
  rw [← e, rest, add_zero]
  have le {i} (hi : i ≤ α.size) : Ysp m hg i ≤ Yle m hg α.size := Finset.le_sup (Finset.mem_range_succ_iff.2 hi)
  refine (iSup₂_le fun q hq => Submodule.span_mono ?_ : W _ ≤ _) hx
  have hq := Finset.mem_antidiagonal.1 hq
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact ⟨x, le (by omega) hx, y, le (by omega) hy, rfl⟩

/-! ## The tensors `τ_c`, the tensors `Z_λμ` and the ratios `N_λ(m) / N_λ(a)` (proof of Proposition 21.7, Steps 2, 3) -/

open Finset

variable {a c : ℕ}

/-! ### Step 2 -/

/-- The sign of a term of `τ_c`. -/
@[expose] def tauSign (hg : c ≤ g) (hl : c ≤ l) (p : Pos c c) : ℤ :=
  sumSign p * (-1) ^ #p.1.1 * (coordSign (sub hg hl p) * coordSign (sub hg hl p.compl))

/-- Proof of 21.7, Step 2: `τ_c = ∑ ± e_S ⊗ e_S'`, where `S` and `S'` belong to a minor of the submatrix on the rows and
columns of `D_c` and to the complementary minor. -/
@[expose] noncomputable def tauSum (hg : c ≤ g) (hl : c ≤ l) : IndexSubset (g + l) g × IndexSubset (g + l) g → ℂ :=
  ∑ p : Pos c c, (tauSign hg hl p : ℂ) •
    tensorOfTwo (Pi.single (coord (sub hg hl p)) 1) (Pi.single (coord (sub hg hl p.compl)) 1)

/-- Proof of 21.7, Step 2: `D_c(u' - u) = ⟨ξ(u) ⊗ ξ(u'), τ_c⟩` (`τ_c` is real). -/
theorem dotProduct_tauSum (hg : c ≤ g) (hl : c ≤ l) (u u' : Matrix (Fin l) (Fin g) ℂ) :
    tensorOfTwo (xi u) (xi u') ⬝ᵥ tauSum hg hl = D c (u' - u) := by
  rw [D_sub_eq_sum hg hl, tauSum, dotProduct_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [dotProduct_smul, minor_eq_xi, minor_eq_xi, tauSign]
  simp only [dotProduct, tensorOfTwo_apply, Fintype.sum_prod_type, Pi.single_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true, smul_eq_mul]
  push_cast
  ring

/-- Proof of 21.7, Step 2: `‖τ_c‖_∞ = 1`, as both families `e_S`, `e_S'` are orthonormal. -/
theorem opNorm_tauSum (hg : c ≤ g) (hl : c ≤ l) : opNorm (tauSum hg hl) = 1 := by
  have : Nonempty (Pos c c) := ⟨⟨(∅, ∅), rfl⟩⟩
  have on {f : Pos c c → IndexSubset (g + l) g} (hf : Function.Injective f) :
      Orthon fun p => (Pi.single (f p) 1 : _ → ℂ) := fun p q => by
    simp [inn, Pi.single_apply, hf.eq_iff, eq_comm]
  have hs : Function.Injective (coord ∘ sub hg hl) := coord_injective.comp (Pos.map_injective _ _)
  refine opNorm_sum_sign (fun p => ?_) (on hs) (on (hs.comp Pos.compl_injective))
  rw [tauSign, mul_pow, mul_pow, mul_pow, sumSign_sq, coordSign_sq, coordSign_sq, ← pow_mul, mul_comm _ 2, pow_mul]
  simp

theorem colLen_le_left (α : Alpha hg m) (i : ℕ) : α.sh.colLen i ≤ g := (α.colLen_le i).trans (min_le_left ..)

theorem colLen_le_right (α : Alpha hg m) (i : ℕ) : α.sh.colLen i ≤ l := by have := α.colLen_le i; omega

/-- `⨂_(i ≤ m) τ_(c_i)`. -/
@[expose] noncomputable def tauProd (α : Alpha hg m) : Tab (m • ω (g + l) g) × Tab (m • ω (g + l) g) → ℂ := fun x =>
  ∏ i : Fin m, tauSum (colLen_le_left α i) (colLen_le_right α i)
    ((powEquiv hg m).symm x.1 i, (powEquiv hg m).symm x.2 i)

/-- Proof of 21.7, Step 2: `⨂ τ_(c_i)` and `σ_α` have the same inner products with all `ξ(u)^m ⊗ ξ(u')^m`. -/
theorem dotProduct_tauProd (α : Alpha hg m) (u u' : Matrix (Fin l) (Fin g) ℂ) :
    tensorOfTwo (xiPow hg m u) (xiPow hg m u') ⬝ᵥ tauProd α =
      tensorOfTwo (xiPow hg m u) (xiPow hg m u') ⬝ᵥ α.sigma ℂ := by
  rw [chart_exchange, Dsh_eq_prod (by simpa using α.row_min) α.cols_le,
    ← prod_congr rfl fun (i : Fin m) _ => dotProduct_tauSum (colLen_le_left α i) (colLen_le_right α i) u u']
  simp only [dotProduct, tensorOfTwo_apply, tauProd, xiPow, Fintype.sum_prod_type, ← (powEquiv hg m).sum_comp,
    Equiv.symm_apply_apply, Fintype.prod_sum, prod_mul_distrib]

/-- Proof of 21.7, Step 2: `σ_α` is the orthogonal projection of `⨂ τ_(c_i)` onto `V_m ⊗ V_m`. -/
theorem sigma_eq_proj (α : Alpha hg m) :
    α.sigma ℂ = (prAt _ (m • ω (g + l) g) ⊗ₖ prAt _ (m • ω (g + l) g)) *ᵥ tauProd α := by
  have hP : (prAt _ (m • ω (g + l) g) ⊗ₖ prAt _ (m • ω (g + l) g)) *ᵥ tauProd α ∈ VV _ _ ℂ := by
    rw [VV, V, ← extQ_VW, extQ_eq_range, tensorSpan_range]
    exact ⟨_, rfl⟩
  refine sub_eq_zero.1 (eq_zero_of_xiPow₂ (hg := hg) (sub_mem α.sigma_mem hP) fun u u' => ?_)
  rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose, ← kroneckerMap_transpose, prAt_transpose,
    kronecker_mulVec_tensorOfTwo, prAt_mulVec (xiPow_mem u), prAt_mulVec (xiPow_mem u'), dotProduct_tauProd, sub_self]

/-! ### Step 3 -/

private theorem inn_tensorOfTwo_left {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℂ) (y : κ → ℂ) (Z : ι × κ → ℂ) :
    inn (tensorOfTwo x y) Z = inn x (Matrix.ofPairs Z *ᵥ star y) := by
  simp [inn, dotProduct, mulVec, tensorOfTwo_apply, ofPairs_apply, Fintype.sum_prod_type, mul_sum, mul_comm, mul_assoc]

private theorem inn_row {ι κ : Type} [Fintype κ] (y : κ → ℂ) (Z : ι × κ → ℂ) (i : ι) :
    inn y (fun j => Z (i, j)) = star ((Matrix.ofPairs Z *ᵥ star y) i) := by
  simp [inn, dotProduct, mulVec, ofPairs_apply, mul_comm]

/-- Lemma 21.6 (b), applied in both factors. -/
theorem eq_zero_of_sum_inn_Vmap₂ (s : Finset (Shape δ))
    (Z : ∀ lam μ : Shape δ, (Word l lam.len × Word g lam.len) × (Word l μ.len × Word g μ.len) → ℂ)
    (hZ : ∀ lam μ, Z lam μ ∈ tensorSpan (Xsp g l lam) (Xsp g l μ))
    (h : ∀ u u', ∑ lam ∈ s, ∑ μ ∈ s, inn (tensorOfTwo (Vmap lam u) (Vmap μ u')) (Z lam μ) = 0) :
    ∀ lam ∈ s, ∀ μ ∈ s, Z lam μ = 0 := fun lam hl μ hμ => funext fun p => by
  have h₁ (u') := eq_zero_of_sum_inn_Vmap s (fun lam => ∑ μ ∈ s, Matrix.ofPairs (Z lam μ) *ᵥ star (Vmap μ u'))
    (fun lam _ => Submodule.sum_mem _ fun μ _ => ofPairs_mulVec_mem (hZ lam μ) _)
    (fun u => by simpa only [inn_sum_right, inn_tensorOfTwo_left] using h u u') lam hl
  refine congrFun (eq_zero_of_sum_inn_Vmap s (fun μ j => Z lam μ (p.1, j))
    (fun μ _ => row_mem_of_mem_tensorSpan (hZ lam μ) _) (fun u' => ?_) μ hμ) p.2
  simp only [inn_row, ← star_sum, ← Finset.sum_apply, h₁, Pi.zero_apply, star_zero]

/-- An isometry `y ↦ (A i y)_i` of `X`, applied in both factors of `X ⊗ X`. -/
private theorem len_sq_eq_sum_kronecker {ι I : Type} [Fintype ι] {κ : I → Type} [∀ i, Fintype (κ i)]
    {X : Submodule ℂ (ι → ℂ)} {s : Finset I} {A : ∀ i, Matrix (κ i) ι ℂ}
    (hA : ∀ y ∈ X, len y ^ 2 = ∑ i ∈ s, len (A i *ᵥ y) ^ 2) {σ : ι × ι → ℂ} (hσ : σ ∈ tensorSpan X X) :
    len σ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, len ((A i ⊗ₖ A j) *ᵥ σ) ^ 2 := by
  classical
  calc len σ ^ 2 = ∑ j, len (Matrix.ofPairs σ *ᵥ Pi.single j 1) ^ 2 := by
        simp [len_sq, Fintype.sum_prod_type_right]
    _ = ∑ i ∈ s, ∑ k, len ((A i).row k ᵥ* Matrix.ofPairs σ) ^ 2 := by
      simp only [hA _ (ofPairs_mulVec_mem hσ _)]
      refine sum_comm.trans (sum_congr rfl fun i _ => ?_)
      simp only [len_sq, mulVec_single_one]
      exact sum_comm
    _ = _ := by
      have row (z) : z ᵥ* Matrix.ofPairs σ ∈ X := mulVec_transpose _ z ▸ ofPairs_mulVec_mem (swap_mem_tensorSpan hσ) z
      simp only [hA _ (row _)]
      refine sum_congr rfl fun i _ => sum_comm.trans (sum_congr rfl fun j _ => ?_)
      simp only [len_sq, Fintype.sum_prod_type]
      refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => congrArg (‖·‖ ^ 2) ?_
      exact (dotProduct_comm ..).trans (congrFun₂ (ofPairs_kronecker_mulVec (A i) (A j) σ) k k').symm

/-- Lemma 21.6 (a), applied in both factors; the sums may be extended over `𝒜_M` for any `M ≥ m`. -/
theorem exists_expansion {M : ℕ} (hM : m ≤ M) {σ : Tab (m • ω (g + l) g) × Tab (m • ω (g + l) g) → ℂ}
    (hσ : σ ∈ VV _ _ ℂ) :
    ∃ Z : ∀ lam μ : Shape (g + l), (Word l lam.len × Word g lam.len) × (Word l μ.len × Word g μ.len) → ℂ,
      (∀ lam μ, Z lam μ ∈ tensorSpan (Xsp g l lam) (Xsp g l μ)) ∧
      (∀ lam μ, Z lam μ ≠ 0 → lam.cols ≤ m ∧ μ.cols ≤ m) ∧
      (∀ u u', inn (tensorOfTwo (xiPow hg m u) (xiPow hg m u')) σ =
        ∑ lam ∈ Aset (g + l) g M, ∑ μ ∈ Aset (g + l) g M, inn (tensorOfTwo (Vmap lam u) (Vmap μ u')) (Z lam μ)) ∧
      len σ ^ 2 = ∑ lam ∈ Aset (g + l) g M, ∑ μ ∈ Aset (g + l) g M, len (Z lam μ) ^ 2 / (Ndim lam m * Ndim μ m) := by
  obtain ⟨Ψ, hΨ⟩ := exists_chart_isometry hg m
  let Φ (lam : Shape (g + l)) : Matrix (Word l lam.len × Word g lam.len) (Tab (m • ω (g + l) g)) ℂ :=
    if h : lam ∈ Aset (g + l) g m then Ψ ⟨lam, h⟩ else 0
  have e (lam : Alpha hg m) : Φ lam.sh = Ψ lam := dite_eq_left lam.mem
  have hs {N : Type} [AddCommMonoid N] (F : Shape (g + l) → N) (hF : ∀ lam, Φ lam = 0 → F lam = 0) :
      ∑ lam ∈ Aset (g + l) g M, F lam = ∑ lam : Alpha hg m, F lam.sh :=
    (sum_subset (fun lam h => mem_Aset.2 ⟨(mem_Aset.1 h).1.trans hM, (mem_Aset.1 h).2⟩)
      fun lam _ h => hF lam (dite_eq_right h)).symm.trans (sum_coe_sort _ F).symm
  have h0 (lam) (h : Φ lam ≠ 0) : lam.cols ≤ m := (mem_Aset.1 (by_contra fun h' => h (dite_eq_right h'))).1
  have h1 (lam) (y) (hy : y ∈ V _ ℂ) : Φ lam *ᵥ y ∈ Xsp g l lam := by
    by_cases h : lam ∈ Aset (g + l) g m
    · exact (e ⟨lam, h⟩).symm ▸ (hΨ y hy).1 ⟨lam, h⟩
    · rw [show Φ lam = 0 from dite_eq_right h, zero_mulVec]
      exact zero_mem _
  have h2 (y) (hy : y ∈ V _ ℂ) : len y ^ 2 = ∑ lam ∈ Aset (g + l) g M, len (Φ lam *ᵥ y) ^ 2 := by
    rw [hs _ fun lam h => by rw [h, zero_mulVec, len_zero, zero_pow two_ne_zero]]
    simpa only [e] using (hΨ y hy).2.1
  have h3 (y) (hy : y ∈ V _ ℂ) (u) : inn (xiPow hg m u) y =
      ∑ lam ∈ Aset (g + l) g M, (√(Ndim lam m) : ℝ) * inn (Vmap lam u) (Φ lam *ᵥ y) := by
    rw [hs _ fun lam h => by rw [h, zero_mulVec, inn, star_zero, dotProduct_zero, mul_zero]]
    simpa only [e] using (hΨ y hy).2.2 u
  refine ⟨fun lam μ => ((√(Ndim lam m) * √(Ndim μ m) : ℝ) : ℂ) • (Φ lam ⊗ₖ Φ μ) *ᵥ σ,
    fun lam μ => Submodule.smul_mem _ _ (kronecker_mulVec_mem (h1 lam) (h1 μ) hσ),
    fun lam μ h => ⟨h0 lam fun e => h (by simp only [e, zero_kronecker, zero_mulVec, smul_zero]),
      h0 μ fun e => h (by simp only [e, kronecker_zero, zero_mulVec, smul_zero])⟩, fun u u' => ?_, ?_⟩
  · induction hσ using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, hx, y, hy, rfl⟩ := h
      rw [inn_tensorOfTwo, h3 x hx, h3 y hy, sum_mul_sum]
      refine sum_congr rfl fun lam _ => sum_congr rfl fun μ _ => ?_
      rw [inn_smul_right, kronecker_mulVec_tensorOfTwo, inn_tensorOfTwo, RCLike.star_def, Complex.conj_ofReal,
        Complex.ofReal_mul]
      ring
    | zero => simp only [inn, mulVec_zero, smul_zero, star_zero, dotProduct_zero, sum_const_zero]
    | add _ _ _ _ h h' => simp only [mulVec_add, smul_add, inn_add_right, sum_add_distrib, h, h']
    | smul c _ _ h => simp only [mulVec_smul, smul_comm _ c, inn_smul_right c, ← mul_sum, h]
  · refine (len_sq_eq_sum_kronecker h2 hσ).trans (sum_congr rfl fun lam _ => sum_congr rfl fun μ _ => ?_)
    by_cases h : Φ lam = 0 ∨ Φ μ = 0
    · rcases h with h | h <;>
        simp only [h, zero_kronecker, kronecker_zero, zero_mulVec, smul_zero, len_zero, zero_pow two_ne_zero, zero_div]
    have hN {lam} (h : ¬Φ lam = 0) : (Ndim lam m : ℝ) ≠ 0 :=
      mod_cast fun e => (h0 lam h).not_gt ((Ndim_eq_zero_iff _).1 e)
    rw [len_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _), mul_div_cancel_left₀ _ (mul_ne_zero (hN (not_or.1 h).1) (hN (not_or.1 h).2))]

private theorem inn_sigma (α : Alpha hg m) (u u' : Matrix (Fin l) (Fin g) ℂ) :
    inn (tensorOfTwo (xiPow hg m u) (xiPow hg m u')) (α.sigma ℂ) = Dsh α.sh (u' - u) := by
  rw [inn, show star (α.sigma ℂ) = α.sigma ℂ from funext fun p => star_ratCast _, chart_exchange]

/-- Proof of 21.7, Step 3: `D_α(u' - u) = ∑ ⟨V_λ(u) ⊗ V_μ(u'), Z_λμ⟩` with `Z_λμ ∈ 𝖷_λ ⊗ 𝖷_μ`, which vanish unless
`|λ| + |μ| = e` and `λ_1, μ_1 ≤ a`, and the formulas for `|σ_α|²` and `|σ'|²`. Here `β` is `α` as an element of `𝒜_a`;
the `Z_λμ` are unique by `eq_zero_of_sum_inn_Vmap₂`. -/
theorem exists_Z (α : Alpha hg m) (β : Alpha hg a) (h : β.sh = α.sh) (ham : a ≤ m) :
    ∃ Z : ∀ lam μ : Shape (g + l), (Word l lam.len × Word g lam.len) × (Word l μ.len × Word g μ.len) → ℂ,
      (∀ lam μ, Z lam μ ∈ tensorSpan (Xsp g l lam) (Xsp g l μ)) ∧
      (∀ u u', Dsh α.sh (u' - u) =
        ∑ lam ∈ Aset (g + l) g m, ∑ μ ∈ Aset (g + l) g m, inn (tensorOfTwo (Vmap lam u) (Vmap μ u')) (Z lam μ)) ∧
      (∀ lam ∈ Aset (g + l) g m, ∀ μ ∈ Aset (g + l) g m, Z lam μ ≠ 0 →
        lam.size + μ.size = α.size ∧ lam.cols ≤ a ∧ μ.cols ≤ a) ∧
      len (α.sigma ℂ) ^ 2 =
        ∑ lam ∈ Aset (g + l) g m, ∑ μ ∈ Aset (g + l) g m, len (Z lam μ) ^ 2 / (Ndim lam m * Ndim μ m) ∧
      len (β.sigma ℂ) ^ 2 =
        ∑ lam ∈ Aset (g + l) g m, ∑ μ ∈ Aset (g + l) g m, len (Z lam μ) ^ 2 / (Ndim lam a * Ndim μ a) := by
  obtain ⟨Z, hZ, -, hp, hn⟩ := exists_expansion (hg := hg) le_rfl (α.sigma_mem (F := ℂ))
  obtain ⟨Z', hZ', hs', hp', hn'⟩ := exists_expansion (hg := hg) ham (β.sigma_mem (F := ℂ))
  simp only [inn_sigma, h] at hp hp'
  have e := eq_zero_of_sum_inn_Vmap₂ (Aset (g + l) g m) (fun lam μ => Z lam μ - Z' lam μ)
    (fun lam μ => sub_mem (hZ lam μ) (hZ' lam μ)) fun u u' => by
      simpa only [inn, star_sub, dotProduct_sub, sum_sub_distrib, sub_eq_zero] using (hp u u').symm.trans (hp' u u')
  have e' := eq_zero_of_sum_inn_Vmap₂ (Aset (g + l) g m)
    (fun lam μ => ((2 : ℂ) ^ (lam.size + μ.size) - 2 ^ α.size) • Z' lam μ)
    (fun lam μ => Submodule.smul_mem _ _ (hZ' lam μ)) fun u u' => by
      have := hp' ((2 : ℂ) • u) ((2 : ℂ) • u')
      rw [← smul_sub, Dsh_smul (by simpa using α.row_min), hp', mul_sum, eq_comm, ← sub_eq_zero,
        ← sum_sub_distrib] at this
      refine (sum_congr rfl fun lam _ => ?_).trans this
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun μ _ => ?_
      rw [Vmap_smul, Vmap_smul, show tensorOfTwo ((2 : ℂ) ^ lam.size • Vmap lam u) ((2 : ℂ) ^ μ.size • Vmap μ u') =
        (2 : ℂ) ^ (lam.size + μ.size) • tensorOfTwo (Vmap lam u) (Vmap μ u') by ext; simp [tensorOfTwo_apply]; ring,
          inn_smul_left, inn_smul_right, ← sub_mul]
      simp [Alpha.size]
  refine ⟨Z', hZ', hp', fun lam hl μ hμ h0 => ⟨?_, hs' lam μ h0⟩, hn.trans ?_, hn'⟩
  · exact two_pow_inj (sub_eq_zero.1 ((smul_eq_zero_iff_left h0).1 (e' lam hl μ hμ)))
  · exact sum_congr rfl fun lam hl => sum_congr rfl fun μ hμ => by rw [sub_eq_zero.1 (e lam hl μ hμ)]

/-- Proof of 21.7, Step 3: `N_λ(m) / N_λ(a) = ∏ (m + r - j) / (a + r - j)` over the boxes `(r, j)` of `λ`, by the
hook-content formula of Fact 21.5. -/
theorem Ndim_div_Ndim (lam : Shape δ) (m a : ℕ) :
    (Ndim lam m : ℝ) / Ndim lam a = ∏ r : Fin δ, ∏ j ∈ range (lam r), ((m : ℝ) + r - j) / (a + r - j) := by
  have h (m : ℕ) := congrArg (Rat.cast : ℚ → ℝ) (hook_content lam m)
  push_cast at h
  rw [h, h, ← prod_div_distrib]
  refine prod_congr rfl fun r _ => (prod_div_distrib ..).symm.trans (prod_congr rfl fun j _ => ?_)
  exact div_div_div_cancel_right₀ (by unfold hook; positivity) _ _

/-- `(m + x) / (a + x)` does not increase with `x`. -/
private theorem div_antitone {m a x y : ℝ} (ham : a ≤ m) (hx : 0 < a + x) (hxy : x ≤ y) :
    (m + y) / (a + y) ≤ (m + x) / (a + x) := by
  rw [div_le_div_iff₀ (by linarith) hx]
  nlinarith

/-- Proof of 21.7, Step 3: `N_λ(m) / N_λ(a) ≥ q^(-|λ|)` for `q = (a + r₀ - 1) / (m + r₀ - 1)`, if `λ` has at most `r₀`
parts and `λ_1 ≤ a ≤ m`; for the boxes `1 - a ≤ r - j ≤ r₀ - 1`. -/
theorem inv_pow_le_Ndim_div {lam : Shape δ} {r₀ : ℕ} (hr : lam.row r₀ = 0) (ha : lam.cols ≤ a) (ham : a ≤ m) :
    (((a : ℝ) + r₀ - 1) / (m + r₀ - 1))⁻¹ ^ lam.size ≤ (Ndim lam m : ℝ) / Ndim lam a := by
  have box (r : Fin δ) (j) (hj : j ∈ range (lam r)) : (1 - a : ℝ) ≤ r - j ∧ (r - j : ℝ) ≤ r₀ - 1 := by
    have h₁ : j + 1 ≤ a := (mem_range.1 hj).trans_le ((lam.le_cols r).trans ha)
    have h₂ : r.1 + 1 ≤ r₀ := by
      by_contra! h
      have := lam.row_antitone (Nat.le_of_lt_succ h)
      rw [hr, row_coe] at this
      have := mem_range.1 hj
      omega
    have h₁ : (j : ℝ) + 1 ≤ a := mod_cast h₁
    have h₂ : (r : ℝ) + 1 ≤ r₀ := mod_cast h₂
    constructor <;> linarith [(r.1.cast_nonneg : (0 : ℝ) ≤ r), (j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hm : (a : ℝ) ≤ m := mod_cast ham
  rw [Ndim_div_Ndim, inv_div, size, ← prod_pow_eq_pow_sum]
  have pos (r : Fin δ) (j) (hj : j ∈ range (lam r)) : 0 ≤ ((m : ℝ) + r₀ - 1) / (a + r₀ - 1) :=
    div_nonneg (by linarith [box r j hj]) (by linarith [box r j hj])
  rw [prod_congr rfl fun r _ => (congrArg (_ ^ ·) (card_range (lam r)).symm).trans (prod_const _).symm]
  refine prod_le_prod₀ (fun r _ => prod_nonneg (pos r)) fun r _ => prod_le_prod₀ (pos r) fun j hj => ?_
  simpa only [add_sub_assoc] using div_antitone hm (by linarith [box r j hj]) (box r j hj).2

end QL.Square.Sig

/-! ## The norms of the tensors `σ_α` (Proposition 21.7) -/

namespace QL.Square

open _root_.QL.Square.Sig

variable {δ g m : ℕ}

namespace Alpha

variable {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m)

/-- Proof of 21.7, Step 1: the rank. -/
private theorem rank_sigma_le : (Matrix.ofPairs (α.sigma ℂ)).rank ≤ bE (tg δ g) α.size := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.2.le
  simpa [tg] using (rank_ofPairs_le (sigma_mem_Yle α)).trans (finrank_Yle_le _)

/-- Proposition 21.7, Step 2: `‖σ_α‖_∞ ≤ 1`. -/
theorem opNorm_sigma_le : opNorm (α.sigma ℂ) ≤ 1 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.2.le
  rw [sigma_eq_proj]
  refine (opNorm_kronecker_mulVec_le (prAt_conjTranspose ..) (prAt_mul_self ..) (prAt_conjTranspose ..)
    (prAt_mul_self ..) _).trans_eq ((opNorm_prod (powEquiv hg m) (powEquiv hg m) _).trans ?_)
  exact Finset.prod_eq_one fun i _ => opNorm_tauSum ..

/-- Proposition 21.7, Step 2: `|σ_α|² ≤ 𝖻_e`. -/
theorem len_sigma_sq_le_bE : len (α.sigma ℂ) ^ 2 ≤ bE (tg δ g) α.size := by
  have := opNorm_nonneg (α.sigma ℂ)
  refine (tensor_norms _).2.trans (le_trans ?_ (mul_one _).le)
  gcongr
  exacts [mod_cast α.rank_sigma_le, pow_le_one₀ this α.opNorm_sigma_le]

/-- Proposition 21.7, Step 3: `|σ_α|² ≤ q^e |σ'|²` for `q = (a + r₀ - 1) / (m + r₀ - 1)`, where `σ'` is the tensor `σ_α`
for `a` in place of `m`. -/
private theorem len_sigma_sq_le_mul {a : ℕ} {hg : g ∈ Set.Ioo 0 δ} (α : Alpha hg m) (β : Alpha hg a) (h : β.sh = α.sh)
    (ha : 0 < a) (ham : a ≤ m) : len (α.sigma ℂ) ^ 2 ≤
      (((a : ℝ) + (min g (δ - g) : ℕ) - 1) / (m + (min g (δ - g) : ℕ) - 1)) ^ α.size * len (β.sigma ℂ) ^ 2 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hg.2.le
  obtain ⟨Z, -, -, h0, hm, ha'⟩ := exists_Z α β h ham
  set q : ℝ := ((a : ℝ) + (min g (g + l - g) : ℕ) - 1) / (m + (min g (g + l - g) : ℕ) - 1)
  have hq : 0 < q := by
    have : (1 : ℝ) ≤ (min g (g + l - g) : ℕ) := mod_cast (by have := hg.1; have : g < g + l := hg.2; omega)
    have : (0 : ℝ) < a := mod_cast ha
    have : (a : ℝ) ≤ m := mod_cast ham
    exact div_pos (by linarith) (by linarith)
  have hN {lam} (hl : lam ∈ Aset (g + l) g m) (hc : lam.cols ≤ a) :
      (Ndim lam m : ℝ)⁻¹ ≤ q ^ lam.size * (Ndim lam a : ℝ)⁻¹ := by
    have pos {n} (hn : a ≤ n) : (0 : ℝ) < Ndim lam n :=
      mod_cast Nat.pos_of_ne_zero fun e => (hc.trans hn).not_gt ((Ndim_eq_zero_iff _).1 e)
    have := inv_pow_le_Ndim_div (mem_Aset.1 hl).2 hc ham
    rwa [inv_pow, inv_le_comm₀ (pow_pos hq _) (div_pos (pos ham) (pos le_rfl)), inv_div, div_eq_mul_inv, mul_comm,
      ← le_mul_inv_iff₀ (pos le_rfl)] at this
  rw [hm, ha', Finset.mul_sum]
  refine Finset.sum_le_sum fun lam hl => (Finset.sum_le_sum fun μ hμ => ?_).trans_eq (Finset.mul_sum ..).symm
  by_cases hZ : Z lam μ = 0
  · rw [hZ, len_zero, zero_pow two_ne_zero, zero_div, zero_div, mul_zero]
  obtain ⟨he, h₁, h₂⟩ := h0 lam hl μ hμ hZ
  rw [← he, div_eq_mul_inv, div_eq_mul_inv, mul_left_comm, mul_inv, mul_inv, pow_add q, mul_mul_mul_comm]
  gcongr _ * (?_ * ?_)
  exacts [hN hl h₁, hN hμ h₂]

/-- Proposition 21.7, Step 3: `q ≤ r₀ a / m`. -/
private theorem ratio_le {a r m : ℝ} (ha : 1 ≤ a) (hr : 1 ≤ r) (hm : 0 < m) :
    (a + r - 1) / (m + r - 1) ≤ r * a / m :=
  div_le_div₀ (by positivity) (by nlinarith) hm (by linarith)

/-- Proof of 21.7, Steps 2 and 3: the first bound. -/
private theorem len_sigma_sq_le (hm : 0 < m) : len (α.sigma ℂ) ^ 2 ≤
    bE (tg δ g) α.size * min 1 (((delta0 δ : ℝ) * α.size / m) ^ α.size) := by
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _), mul_one]
  refine le_min α.len_sigma_sq_le_bE ?_
  rcases α.size.eq_zero_or_pos with he | he
  · simpa [he] using α.len_sigma_sq_le_bE
  have ha : 0 < α.sh.cols := Nat.pos_of_ne_zero fun h => by
    have := size_le_of_mem α.mem
    rw [h] at this
    exact he.not_ge this
  obtain ⟨β, same⟩ : ∃ β : Alpha hg α.sh.cols, β.sh = α.sh :=
    ⟨⟨α.sh, mem_Aset.2 ⟨le_rfl, α.row_min⟩⟩, by unfold sh; rfl⟩
  have h := len_sigma_sq_le_mul α β same ha α.cols_le
  have first := β.len_sigma_sq_le_bE
  rw [size, same, ← size] at first
  have hr : ((min g (δ - g) : ℕ) : ℝ) ≤ delta0 δ := mod_cast min_le_delta0
  have hr1 : (1 : ℝ) ≤ (min g (δ - g) : ℕ) := mod_cast (by have := hg.1; have : g < δ := hg.2; omega)
  generalize ((min g (δ - g) : ℕ) : ℝ) = r at h hr hr1
  have ha1 : (1 : ℝ) ≤ α.sh.cols := mod_cast ha
  have hm0 : (0 : ℝ) < m := mod_cast hm
  have hq : (α.sh.cols + r - 1) / (m + r - 1) ≤ delta0 δ * α.size / m :=
    (ratio_le ha1 hr1 hm0).trans (by gcongr; exact α.sh.cols_le_size)
  have hq0 : 0 ≤ (α.sh.cols + r - 1) / (m + r - 1) := div_nonneg (by linarith) (by linarith)
  rw [mul_comm]
  exact h.trans (mul_le_mul (pow_le_pow_left₀ hq0 hq _) first (sq_nonneg _) (pow_nonneg (hq0.trans hq) _))

/-- Proof of 21.7: the second bound follows from the first one and the bound for the rank, by (21.1). -/
private theorem nucNorm_sigma_le (hm : 0 < m) : nucNorm (α.sigma ℂ) ≤
    bE (tg δ g) α.size * min 1 (((delta0 δ : ℝ) * α.size / m) ^ ((α.size : ℝ) / 2)) := by
  have h1 := α.len_sigma_sq_le hm
  have h2 : ((Matrix.ofPairs (α.sigma ℂ)).rank : ℝ) ≤ bE (tg δ g) α.size := mod_cast α.rank_sigma_le
  set x : ℝ := (delta0 δ : ℝ) * α.size / m
  have hx : 0 ≤ x := by positivity
  have e : min 1 (x ^ α.size) = min 1 (x ^ ((α.size : ℝ) / 2)) ^ 2 := by
    rw [(pow_left_monotoneOn (n := 2)).map_min (by simp) (Real.rpow_nonneg hx _), one_pow, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hx, ← Real.rpow_natCast]
    norm_num
  refine (pow_le_pow_iff_left₀ (nucNorm_nonneg _) (by positivity) two_ne_zero).1 ((tensor_norms _).1.trans ?_)
  rw [mul_pow, ← e, sq (bE _ _ : ℝ), mul_assoc]
  gcongr

end Alpha

/-- PAPER. Proposition 21.7. -/
theorem sigma_norms {hg : g ∈ Set.Ioo 0 δ} (hm : 1 ≤ m) (α : Alpha hg m) :
    (Matrix.ofPairs (α.sigma ℂ)).rank ≤ bE (tg δ g) α.size ∧
    len (α.sigma ℂ) ^ 2 ≤ bE (tg δ g) α.size * min 1 (((delta0 δ : ℝ) * α.size / m) ^ α.size) ∧
    nucNorm (α.sigma ℂ) ≤ bE (tg δ g) α.size * min 1 (((delta0 δ : ℝ) * α.size / m) ^ ((α.size : ℝ) / 2)) :=
  ⟨α.rank_sigma_le, α.len_sigma_sq_le hm, α.nucNorm_sigma_le hm⟩

end QL.Square
