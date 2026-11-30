/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Sym.Card
import QL.Gauss.Continuous.Polynomial
import QL.Analysis.Measure.Integrable
import QL.Gauss.Continuous.Std
import QL.Gauss.Continuous.Stein
import QL.Gauss.RandomMatrix.Cycles
import QL.Analysis.Matrix.Dilation
import QL.LinAlg.Matrix.Powers
public import QLStatement.Base.Math.Blocks

/-! # The moments `E Tr[(X Xᵀ)^p]` of a Gaussian matrix as sums over cycles, and their comparison
[BvH16, Proposition 2.1 and Section 3.1] -/

public section

namespace QL.Cycles

open Finset Matrix MeasureTheory ProbabilityTheory

local notation "𝒩" => Measure.pi fun _ => gaussianReal 0 1

variable {α β E : Type}

/-- The matrix with the entries `b_ij g_ij`; the coefficient and the variable at the place `(i, j)` are those with the
index `e (i, j)`. -/
@[expose] def entries (e : α × β → E) (b g : E → ℝ) : Matrix α β ℝ := of fun i j => b (e (i, j)) * g (e (i, j))

/-- The index of a place in a symmetric matrix. -/
abbrev unordered (x : α × α) : Sym2 α := s(x.1, x.2)

private theorem isSymm_entries (b g : Sym2 α → ℝ) : (entries unordered b g).IsSymm :=
  .ext fun i j => by simp only [entries, of_apply, Sym2.eq_swap (a := i)]

variable [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] {q : ℕ}

@[expose] noncomputable def moment (k : ℕ) : ℝ := ∫ x, x ^ k ∂gaussianReal 0 1

private theorem moment_odd {k : ℕ} (hk : Odd k) : moment k = 0 := by
  rw [moment, ← stdGaussian_real]
  exact integral_odd hk.neg_pow

private theorem moment_nonneg (k : ℕ) : 0 ≤ moment k :=
  k.even_or_odd.elim (fun h => integral_nonneg fun _ => h.pow_nonneg _) fun h => (moment_odd h).ge

variable [Fintype E] [DecidableEq E]

private theorem monomial {I : Type} [Fintype I] (e : I → E) :
    Integrable (fun g : E → ℝ => ∏ i, g (e i)) 𝒩 ∧ ∫ g : E → ℝ, ∏ i, g (e i) ∂𝒩 = weight moment e := by
  have h (g : E → ℝ) : ∏ i, g (e i) = ∏ x, g x ^ #{i | e i = x} := by rw [← prod_fiberwise' univ e]; simp
  simp only [h]
  refine ⟨Integrable.fintype_prod (f := fun x (y : ℝ) => y ^ #{i | e i = x}) fun x => ?_,
    integral_fintype_prod_eq_prod fun x (y : ℝ) => y ^ #{i | e i = x}⟩
  exact integrable_pow_gaussianReal 1 _

private theorem integral_sum_monomial {C I : Type} [Fintype I] (s : Finset C) (e : C → I → E) (b : E → ℝ) :
    ∫ g : E → ℝ, ∑ x ∈ s, ∏ i, b (e x i) * g (e x i) ∂𝒩 = ∑ x ∈ s, (∏ i, b (e x i)) * weight moment (e x) := by
  simp only [prod_mul_distrib]
  rw [integral_finsetSum _ fun x _ => (monomial _).1.const_mul _]
  simp only [integral_const_mul, (monomial _).2]

omit [DecidableEq β] [DecidableEq E] in
theorem integrable_trace (e : α × β → E) (b : E → ℝ) (q : ℕ) :
    Integrable (fun g => ((entries e b g * (entries e b g)ᵀ) ^ (q + 1)).trace) 𝒩 := by
  let M : Matrix α β (MvPolynomial E ℝ) := of fun i j => .C (b (e (i, j))) * .X (e (i, j))
  have eval_eq (g) : M.map (MvPolynomial.eval g) = entries e b g := by ext; simp [M, entries]
  simpa only [AddMonoidHom.map_trace, Matrix.map_pow, Matrix.map_mul, transpose_map, eval_eq] using
    integrable_eval_pi ((M * Mᵀ) ^ (q + 1)).trace

/-- The comparison for the diagonal entries of the color `c₀` of the powers of a symmetric matrix. -/
private theorem integral_diag_le {C : Type} [Nonempty α] [Fintype C] [DecidableEq C] {col : α → C} {col' : β → C}
    {ϖ : Sym2 C → ℝ} {b : Sym2 α → ℝ} {A : C → ℝ} (hb : ∀ x, |b x| ≤ 1) (hϖ : ∀ x, 0 ≤ ϖ x)
    (occurs : ∀ x, b x * ϖ (x.map col) = b x) (hA : ∀ i c, ∑ j with col j = c, b s(i, j) ^ 2 ≤ A c)
    (hr : ∀ c, A c + (q + 1) ≤ #{j | col' j = c}) (c₀ : C) :
    #{j | col' j = c₀} * ∫ g, ∑ i with col i = c₀, (entries unordered b g ^ (2 * (q + 1))) i i ∂𝒩 ≤ #{i | col i = c₀} *
      ∫ g, ∑ i with col' i = c₀, (entries unordered (fun x => ϖ (x.map col')) g ^ (2 * (q + 1))) i i ∂𝒩 := by
  have length : 2 * (q + 1) = 2 * q + 1 + 1 := by ring
  simp only [length, sum_diag_pow _ (col · = c₀), sum_diag_pow _ (col' · = c₀)]
  exact (congrArg _ (integral_sum_monomial _ loop b)).trans_le ((sum_loops_le (by simp [moment]) moment_nonneg
    (fun _ => moment_odd) hb hϖ occurs hA length.symm (mod_cast hr) c₀).trans_eq
      (congrArg _ (integral_sum_monomial _ loop fun x => ϖ (x.map col')).symm))

/-- [BvH16, Proposition 2.1]: `r E Tr[X^(2p)] ≤ n E Tr[Y^(2p)]` for the symmetric `r × r` Gaussian matrix `Y`, if
`σ_* ≤ 1` and `σ² + p ≤ r`. -/
theorem integral_trace_symm_le [Nonempty α] {b : Sym2 α → ℝ} {A : ℝ} (hb : ∀ x, |b x| ≤ 1)
    (hA : ∀ i, ∑ j, b s(i, j) ^ 2 ≤ A) {r : ℕ} (hr : A + (q + 1) ≤ r) :
    r * ∫ g, ((entries unordered b g * (entries unordered b g)ᵀ) ^ (q + 1)).trace ∂𝒩 ≤ Fintype.card α *
      ∫ g : Sym2 (Fin r) → ℝ, ((entries unordered 1 g * (entries unordered 1 g)ᵀ) ^ (q + 1)).trace ∂𝒩 := by
  simp only [(isSymm_entries _ _).eq, ← sq, ← pow_mul]
  simpa using! integral_diag_le (col := fun _ => ()) (col' := fun _ : Fin r => ()) (ϖ := 1) (A := fun _ => A) hb
    (by simp) (by simp) (by simpa) (by simpa) ()

/-- The coefficients of the symmetric matrix with the blocks `0, X, Xᵀ, 0`. -/
private def dilate (b : α × β → ℝ) : Sym2 (α ⊕ β) → ℝ :=
  Sym2.lift ⟨dilation (of b.curry), by rintro (_ | _) (_ | _) <;> rfl⟩

private theorem integral_trace (b : α × β → ℝ) (q : ℕ) :
    ∫ g, ((entries id b g * (entries id b g)ᵀ) ^ (q + 1)).trace ∂𝒩 =
      ∫ g, ∑ i with i.isLeft = true, (entries unordered (dilate b) g ^ (2 * (q + 1))) i i ∂𝒩 := by
  let e (x : α × β) : Sym2 (α ⊕ β) := s(.inl x.1, .inr x.2)
  have law : HasLaw (fun g : Sym2 (α ⊕ β) → ℝ => g ∘ e) 𝒩 𝒩 :=
    ((iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id).precomp (g := e) fun _ _ => by
      simp [e, Prod.ext_iff]).hasLaw_pi fun x => (measurePreserving_eval (fun _ => gaussianReal 0 1) (e x)).hasLaw
  have blocks (g) : entries unordered (dilate b) g = dilation (entries id b (g ∘ e)) := by
    ext (_ | _) (_ | _) <;>
      simp [entries, unordered, dilate, dilation, e, Sym2.eq_swap (a := Sum.inr _) (b := Sum.inl _)]
  rw [← law.integral_comp (integrable_trace id b q).1]
  simp [blocks, pow_mul, sq, dilation_sq, fromBlocks_diagonal_pow, sum_filter, trace]

/-- [BvH16, Section 3.1], the analogue of Proposition 2.1: `r E Tr[(X Xᵀ)^p] ≤ n E Tr[(Y Yᵀ)^p]` for the `r × r'`
Gaussian matrix `Y`, if `σ_* ≤ 1`, `σ₂² + p ≤ r` and `σ₁² + p ≤ r'`. -/
theorem integral_trace_le [Nonempty α] [Nonempty β] {b : α × β → ℝ} {A B : ℝ} (hb : ∀ x, |b x| ≤ 1)
    (hA : ∀ i, ∑ j, b (i, j) ^ 2 ≤ A) (hB : ∀ j, ∑ i, b (i, j) ^ 2 ≤ B) {r r' : ℕ} (hr : B + (q + 1) ≤ r)
    (hr' : A + (q + 1) ≤ r') :
    r * ∫ g, ((entries id b g * (entries id b g)ᵀ) ^ (q + 1)).trace ∂𝒩 ≤ Fintype.card α *
      ∫ g : Fin r × Fin r' → ℝ, ((entries id 1 g * (entries id 1 g)ᵀ) ^ (q + 1)).trace ∂𝒩 := by
  let ϖ (x : Sym2 Bool) : ℝ := if x.IsDiag then 0 else 1
  have A_nonneg : 0 ≤ A := (sum_nonneg fun _ _ => sq_nonneg _).trans (hA (Classical.arbitrary α))
  have B_nonneg : 0 ≤ B := (sum_nonneg fun _ _ => sq_nonneg _).trans (hB (Classical.arbitrary β))
  have ones : dilate (1 : Fin r × Fin r' → ℝ) = fun x => ϖ (x.map Sum.isLeft) := by
    funext x
    obtain ⟨_ | _, _ | _⟩ := x <;> simp [dilate, dilation, ϖ]
  have card {γ δ : Type} [Fintype γ] [Fintype δ] (c) :
      #{j : γ ⊕ δ | j.isLeft = c} = bif c then Fintype.card γ else Fintype.card δ := by
    cases c <;> rw [card_filter] <;> simp [-sum_boole]
  rw [integral_trace, integral_trace, ones]
  -- The color `true` marks the rows, over which the squares sum to at most `B`; `false` the columns, with `A`.
  have sums : ∀ i c, ∑ j with j.isLeft = c, dilate b s(i, j) ^ 2 ≤ bif c then B else A := by
    rintro (_ | _) (_ | _) <;> simp [dilate, dilation, sum_filter, *]
  have sizes : ∀ c, (bif c then B else A) + (q + 1) ≤ #{j : Fin r ⊕ Fin r' | j.isLeft = c} := by
    rintro (_ | _) <;> rw [card] <;> simpa
  have compare := integral_diag_le (ϖ := ϖ) (hb := by rintro ⟨_ | _, _ | _⟩ <;> simp [dilate, dilation, hb])
    (hϖ := fun x => by unfold ϖ; positivity) (occurs := by rintro ⟨_ | _, _ | _⟩ <;> simp [dilate, dilation, ϖ])
    sums sizes true
  rwa [card, card, Bool.cond_true, Bool.cond_true, Fintype.card_fin] at compare

end QL.Cycles
