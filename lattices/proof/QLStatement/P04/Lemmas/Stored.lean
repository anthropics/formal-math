/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Form
public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.P04.Model

/-! TRUSTED; no machine here. Paper 4: states as they are stored (Appendix A.2), what Algorithms 5.5 and 7.11 return. -/

public section

namespace QL.P04

open MeasureTheory Matrix Real Euclid
open scoped MatrixOrder

/-! ## States -/

/-- Bases of a family `(Λ_i)_(j ≤ i < k)` of primitive sublattices `Λ_i ≠ 0`, and block `k`
(`Printed.Coords.valid_iff`). -/
structure Fam.From {n : ℕ} {ι : Type} (k j : ℕ) (F : Fam n ι) : Prop extends F.Valid k where
  le_lev : ∀ a, j ≤ F.lev a
  onto : ∀ i, j ≤ i → i ≤ k → ∃ a, F.lev a = i

/-- `e` numbers the basis vectors of block `i`. -/
structure Fam.Lists {n : ℕ} {ι ρ : Type} (F : Fam n ι) (i : ℕ) (e : ρ → ι) : Prop where
  inj : e.Injective
  lev : ∀ a, F.lev (e a) = i
  onto : ∀ b, F.lev b = i → ∃ a, e a = b

/-- The basis of `Λ_i` and the removed columns together form a matrix `U_i ∈ GL_n(ℤ)`. -/
@[expose] def Fam.CompletesAt {n : ℕ} {ι : Type} (F : Fam n ι) (out : Removed n) (i : ℕ) : Prop :=
  Nat.card (F.At i) + (out.at i).length = n ∧ Submodule.span ℤ (F.u '' {a | F.lev a = i} ∪ {v | v ∈ out.at i}) = ⊤

/-- The matrices `U_i` are given for the blocks `i < k` of the family. -/
structure Fam.Completes {n : ℕ} {ι : Type} (F : Fam n ι) (k : ℕ) (out : Removed n) : Prop where
  used : ∀ x ∈ out, ∃ a, F.lev a = x.1
  full : ∀ a, F.lev a < k → F.CompletesAt out (F.lev a)

/-- (Schur bound) for block `i`, in coordinates (`Printed.Coords.valid_iff`). -/
@[expose]
def Par.Inv (P : Par) {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix (Fin P.n) (Fin P.n) ℝ) (F : Fam P.n ι)
    (H : Matrix ι ι ℝ) (i : ℕ) : Prop :=
  ((P.e i : ℝ) ^ 2 / 2) • (F.gram P.k B).submatrix (Subtype.val : F.At i → ι) Subtype.val ≤
    sch (Subtype.val : F.At i → ι) H

namespace State

variable {P : Par} (O : Oracle P.Query) (B : Matrix (Fin P.n) (Fin P.n) ℝ) (s : State ℝ P.n)

/-- All conditions of Definition 4.1 except the one on `Φ`. -/
structure Pre : Prop where
  one_le : 1 ≤ s.l
  le_k : s.l ≤ P.k
  fam : s.fam.From P.k s.l
  above : ∀ a, s.l < s.up.lev a
  posDef : s.H.PosDef
  inv : ∀ i, s.l ≤ i → i ≤ P.k → P.Inv B s.fam s.H i
  full : s.fam.Completes P.k s.out
  unit : IsUnit B.det

/-- The data represent a state in the sense of Definition 4.1 (`Printed.Coords.valid_iff`, `Valid.exists_printed`). -/
structure Valid : Prop extends s.Pre B where
  root : IsRoot s.N s.S

/-- The numbers of Definition 4.2 in coordinates (`Printed.Coords.aG_eq` and so on): `a^G(x)` -/
@[expose] noncomputable def aG (x : Matrix (Fin P.n) (Fin s.f) ℝ) : ℝ := P.accept O s.famExt (s.ext B x)

/-- `a^U(x)`; the compression of `H[x]` to `𝒱_(≥l)` does not depend on the basis of `Λ`. -/
@[expose] noncomputable def aU (x : Matrix (Fin P.n) (Fin s.f) ℝ) : ℝ := P.accept O s.fam (s.ext₀ x).toBlocks₂₂

/-- `B(Δ)` -/
@[expose] noncomputable def bee (Δ : Matrix (Fin s.f) (Fin s.f) ℝ) : ℝ := P.accept O s.fam (s.raised Δ)

/-- `B(0)` -/
@[expose] noncomputable def bee₀ : ℝ := P.accept O s.fam s.H

/-- `B_∞` -/
@[expose] noncomputable def beeInf : ℝ := P.accept O s.up s.H.toBlocks₂₂

/-- The advantage of the state. -/
@[expose] noncomputable def adv : ℝ := |s.bee₀ O - s.beeInf O|

/-- The bases of the blocks `i > l` satisfy the condition of Definition 5.1. -/
@[expose] def AdmAbove : Prop := ∀ i, s.l < i → i < P.k → P.AdmAt s.fam s.H i

/-- The property of `Θ` in Lemma 4.9 (`Printed.Coords.isTheta_iff`). -/
@[expose] def IsTheta (Θ : Matrix (Fin s.f) (Fin s.f) ℝ) : Prop :=
  Θ.IsSymm ∧ ∀ Δ : Matrix (Fin s.f) (Fin s.f) ℝ, Δ.PosSemidef →
    |s.bee O Δ - s.bee₀ O - (Θ * Δ).trace| ≤ P.R ^ 2 * Δ.trace ^ 2

/-- The operator `Θ` of the state (`State.lem_raise`, `State.IsTheta.unique`) satisfies `Θ ⪰ c I` or `Θ ⪯ -c I`. -/
@[expose] def Definite (c : ℝ) : Prop := ∀ Θ, s.IsTheta O Θ → c • 1 ≤ Θ ∨ Θ ≤ -c • 1

/-- The input of Algorithm 5.5: a state with bases as in Definition 5.1 for the blocks `i > l`. -/
structure Ready : Prop extends s.Valid B where
  adm : s.AdmAbove

/-- The Euclidean norms of the vectors of the stored bases, of `Λ` and of the lattices `Λ_i`, are at most `e^a`. -/
structure Short (a : ℝ) : Prop where
  base : ∀ i, √((B * Bᵀ) i i) ≤ Real.exp a
  levels : ∀ b, √(s.fam.gram P.k B b b) ≤ Real.exp a

end State

/-- The basis of `Λ` has passed step 1 of Algorithm 6.2 or 7.14. -/
structure Based (P : Par) (B : Matrix (Fin P.n) (Fin P.n) ℝ) : Prop where
  unit : IsUnit B.det
  long : P.Long B

/-- With answers in `ans` to the calls that it makes, the text `t` ends, within a bound for the calls and rounds, and
its output satisfies `Q`. -/
@[expose] def Returns {S : Interface} {α : Type} (t : Alg S α) (ans : AllowedAnswers S) (Q : α → Prop) : Prop :=
  (∃ N, ∀ 𝒪 : S.Oracle, (∀ h q, t.Asked ans q → ∀ a ∈ (𝒪 h q).support, ans q a) → AtMost t 𝒪 N) ∧ t.Sure ans Q

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] {P : Par}

/-- A state at which `a^G` and `a^U` can be estimated. -/
structure Probed (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (s : State 𝕜 P.n) : Prop where
  based : Based P (re B)
  valid : s.real.Valid (re B)
  adm : P.Adm s.fam (re s.H)

/-! ## Algorithm 5.5 -/

variable (P) in
/-- The estimates that the algorithms compute: bases as in Definition 5.1, and (Schur bound) for block `k`. -/
structure Par.Estimable (x : Scale 𝕜 P.n) : Prop where
  fam : ∃ j ≤ P.k, x.F.From P.k j
  full : x.F.Completes P.k x.out
  posDef : (re x.H).PosDef
  adm : P.Adm x.F (re x.H)
  top : ∀ a, x.F.lev a = P.k → (P.e P.k : ℝ) ^ 2 / 2 ≤ ((re x.H)⁻¹ a a)⁻¹

/-- All estimates are accurate. -/
@[expose] def Par.accurate (P : Par) (O : Oracle P.Query) : AllowedAnswers (estSig 𝕜 P.n) :=
  fun x a => P.Estimable x → |a - P.accept O x.F (re x.H)| ≤ 2 * P.eps

section
variable [Enc 𝕜] (θ : ℚ) (ch : Choices 𝕜 P.n) (O : Oracle P.Query)

/-- Rounds of one run of Algorithm 5.5 with `2ε`-accurate estimates lead from the first state to the second. -/
abbrev Rounds : State 𝕜 P.n → State 𝕜 P.n → Prop :=
  Relation.ReflTransGen fun t t' => (exploreRound θ t).Out ((P.accurate O).add ch) (.inl t')

/-- Steps 1 and 2 of a round on `t` do not return YES and lead to the state `u` (`round_split`). -/
@[expose] def Trimmed (t u : State 𝕜 P.n) : Prop := ∃ s₁, t.reduce.Out ch s₁ ∧ P.cut (gsSq s₁.N) ≠ 0 ∧
  (trim s₁ (P.cut (gsSq s₁.N))).Out ch u ∧
    ¬(s₁.l < P.k ∧ ∃ i : Fin s₁.f, i < P.cut (gsSq s₁.N) ∧ √(algebraMap 𝕜 ℝ (gsSq s₁.N i)) < P.low s₁.l)

/-- A sequence of rounds of Algorithm 5.5 with `2ε`-accurate estimates and of noise additions by arbitrary positive
semidefinite operators, with the number of noise additions that the rounds perform and the sum of the changes of `B(0)`
by their restrictions and noise additions. -/
inductive Trace : State 𝕜 P.n → State 𝕜 P.n → ℕ → ℝ → Prop
  | refl (s) : Trace s s 0 0
  | more {s t u t' c d} : Trace s t c d → Trimmed ch t u → (stopOrAdd θ u).Out ((P.accurate O).add ch) (.inl t') →
      Trace s t' (c + 1) (d + |u.real.bee₀ O - t.real.bee₀ O| + |t'.real.bee₀ O - u.real.bee₀ O|)
  | stop {s t t' c d} : Trace s t c d → (exploreRound θ t).Out ((P.accurate O).add ch) (.inr (some t')) →
      Trace s t' c (d + |t'.real.bee₀ O - t.real.bee₀ O|)
  | noise {s t t' c d} (Δ) : Trace s t c d → (re Δ).PosSemidef → (t.noise Δ).choose.Out ch t' → Trace s t' c d

end

/-! ## Algorithm 7.11 -/

/-- The queries of step 3. -/
structure Par.Drawable (x : Cand 𝕜 P.n) : Prop where
  dims : Dims P.n x.f P.h
  psd : (re x.Q).PosSemidef
  primal : Primal P.h (re x.Q) (re x.S)

/-- What step 3 returns. -/
@[expose] def Par.candOk (P : Par) : AllowedAnswers (candSig 𝕜 P.n) :=
  fun x o => ∀ v ∈ o, GoodV P.h (re x.Q) (re x.S) (re v)

/-- Step 3 does not return YES. -/
@[expose] def Par.candSome (P : Par) : AllowedAnswers (candSig 𝕜 P.n) :=
  fun x o => P.candOk x o ∧ (P.Drawable x → o ≠ none)

section
variable {ι : Type} [Fintype ι]

/-- The span of the eigenvectors with eigenvalues greater than `c`. -/
@[expose] noncomputable def above (Y : Matrix ι ι ℝ) (c : ℝ) : Submodule ℝ (ι → ℝ) :=
  .span ℝ {v | ∃ μ, c < μ ∧ Y *ᵥ v = μ • v}

/-- P04 Definition 7.8: the singular values of `P` are the square roots of the eigenvalues of `Pᵀ P`. -/
@[expose] noncomputable def nsmall (h : ℕ) (P : Matrix ι ι ℝ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {v : ι → ℝ | ∃ μ, √μ < 2 ^ (12 * h) ∧ (Pᵀ * P) *ᵥ v = μ • v})

end

/-- The output of Algorithm 7.11: RESTART comes with a symmetric operator `P' ⪰ I`, DESCEND with a state with the
index `l - 1`. -/
@[expose] def Returned (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (l : ℕ) : RungOut 𝕜 P.n → Prop :=
  Sum.elim ⊤ (Sum.elim (fun P' => 1 ≤ re P') fun t => t.real.Ready (re B) ∧ t.l + 1 = l)

/-- What Proposition 7.13 (b) asserts of RESTART(`P'`), for the operators `Q` and `Z` of step 2. -/
structure Restart (c ς : ℝ) (A : Matrix (Fin P.n) (Fin P.n) ℝ) {f : ℕ} (Q : Op P.n f ℝ) (Z : Matrix (Fin f) (Fin f) ℝ)
    (P' : Matrix (Fin P.n) (Fin P.n) ℝ) : Prop where
  dims : Dims P.n f P.h
  psd : Q.PosSemidef
  dual : Dual P.h Q Z
  step : DualStep c ς P.h Q Z (some P')
  rank : 1 ≤ Module.finrank ℝ (above (ups Q Z) (bst f P.h / 2)) ∧
    (Module.finrank ℝ (above (ups Q Z) (bst f P.h / 2)) : ℝ) ≤ nsmall P.h A / (45 * P.h)

/-- What Proposition 7.13 (b) asserts of the output, beyond `Returned`. -/
@[expose] def Progress (c ς : ℝ) (O : Oracle P.Query) (A : Matrix (Fin P.n) (Fin P.n) ℝ) (l : ℕ) :
    RungOut 𝕜 P.n → Prop :=
  Sum.elim (· = false) (Sum.elim (fun P' => ∃ (f : ℕ) (Q : Op P.n f ℝ) (Z : _), Restart c ς A Q Z (re P'))
    fun t => P.θc (l - 1) ≤ t.real.adv O)

end QL.P04
