/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Lemmas.States
public import QLStatement.P04.Lemmas.Stored

/-! TRUSTED; no machine here. Paper 4: the condition on bases as printed (Section 5.1), and the state that stored
data represent (Appendix A.2). -/

public section

namespace QL.P04

open Matrix Euclid
open scoped InnerProductSpace

/-- The basis vectors of the lattices `Λ_i`, `i < k`. -/
abbrev Fam.Lower {n : ℕ} {ι : Type} (F : Fam n ι) (k : ℕ) : Type := {a // F.lev a < k}

/-- `b` precedes `a` in the concatenation of the reversed dual bases. -/
@[expose] def Fam.Precedes {n : ℕ} {ι : Type} (F : Fam n ι) (b a : ι) : Prop :=
  F.lev b < F.lev a ∨ F.lev b = F.lev a ∧ F.pos a < F.pos b

namespace Printed

/-! ## Bases -/

/-- The projections of the vectors `c a` to `V`. -/
@[expose] noncomputable def proj {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) (c : ι → E) (a : ι) : V := V.orthogonalProjectionOnto (c a)

/-- The distance of `b a` from the span of the vectors `b c`, `c ∈ s`, for the norm `w ↦ (wᵀ N w)^(1/2)`: the
Gram–Schmidt norm if `s` is the set of the indices that precede `a`. -/
@[expose] noncomputable def gsNorm {U κ : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (N : U →L[ℝ] U)
    (b : κ → U) (s : Set κ) (a : κ) : ℝ :=
  √(⨅ u : Submodule.span ℝ (b '' s), ⟪b a + u.1, N (b a + u.1)⟫_ℝ)

section
variable {k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {ι : Type} (F : Fam n ι)

variable (k) in
/-- The basis vectors, each in its block. -/
@[expose] noncomputable def vec (a : ι) : Amb k n := if F.lev a < k then place (F.lev a) (point B (F.u a)) else last

/-- `F` consists of bases of the lattices `Λ_i`. -/
structure Bases (L : ℕ → Submodule ℤ (Amb k n)) (F : Fam n ι) : Prop extends F.Valid k where
  unit : IsUnit B.det
  span : ∀ i, L i = .span ℤ (vec k B F '' {a | F.lev a = i})

end

variable {P : Par} (B : Matrix (Fin P.n) (Fin P.n) ℝ) {L : ℕ → Submodule ℤ (Amb P.k P.n)}
  (H : Space L →L[ℝ] Space L)

/-! ## Section 5.1 -/

/-- P04 Definition 5.1: the basis `b` of `Λ_i`, in the order given by `pos`, satisfies the condition for `H`. -/
@[expose] def Admissible {κ : Type} (i : ℕ) (pos : κ → ℕ) (b : κ → linearSpan (L i)) : Prop :=
  ∀ a, 2 ^ (-(P.n : ℝ) / 4 - 1) * P.e i * P.γ ≤ gsNorm (schur (linearSpan (L i)) H) b {c | pos c < pos a} a

variable (L) in
/-- The span of `𝒦' = K_j ⊕ … ⊕ K_(k-1)`. -/
noncomputable abbrev Lower : Submodule ℝ (Amb P.k P.n) := Space (Function.update L P.k ⊥)

variable (L) in
/-- The basis of `Λ_i` that `F` gives. -/
noncomputable abbrev level {ι : Type} (F : Fam P.n ι) (i : ℕ) : F.At i → linearSpan (L i) :=
  proj _ (vec P.k B F ∘ Subtype.val)

/-- `d` is the concatenation of the duals of the bases of the lattices `Λ_i`, `i < k`. -/
structure Duals {ι : Type} [DecidableEq ι] {F : Fam P.n ι} (d : F.Lower P.k → Lower L) : Prop where
  mem : ∀ a : F.Lower P.k, (d a).1 ∈ linearSpan (L (F.lev a))
  dual : ∀ a c : F.Lower P.k, ⟪vec P.k B F a, (d c).1⟫_ℝ = if a = c then 1 else 0

/-! ## Appendix A.2 -/

/-- `G` is the Gram matrix of the bases `F` for the inner product given by `H`. -/
@[expose] def IsGram {ι : Type} (F : Fam P.n ι) (G : Matrix ι ι ℝ) : Prop :=
  ∀ a d, G a d = ⟪proj (Space L) (vec P.k B F) a, H (proj (Space L) (vec P.k B F) d)⟫_ℝ

/-- `s` consists of the coordinates of `(l, 𝚲, H, Φ)`: the matrices `U_i`, the Gram matrix of `H`, and `S = 𝐁_lᵀ Φ`. -/
structure Coords (s : State ℝ P.n) (Φ : EuclideanSpace ℝ (Fin s.f) ≃L[ℝ] linearSpan (L s.l)) : Prop where
  bases : Bases B L s.fam
  above : ∀ a, s.l < s.up.lev a
  stored : s.fam.Completes P.k s.out
  entries : IsGram B H s.fam s.H
  root : ∀ a c, s.S a c = Φ.toContinuousLinearMap.adjoint (proj _ (vec P.k B s.fam ∘ .inl) a) c

end Printed

end QL.P04
