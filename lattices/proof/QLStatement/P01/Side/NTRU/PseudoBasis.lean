/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.NTRU.UniqueSVP

/-! TRUSTED. Paper 1, Proposition 13.5 (a) and the text after Definition 13.4 and after Corollary 13.6: the instances of
Mod-GIVP [LS15] and of `γ`-wc-uSVP_mod [FPS22] are modules `M ⊆ K^k`, `K = ℚ[X]/(Xⁿ + 1)`, with the norm of the
canonical embedding. The programs of Theorems B and D read `ModuleLattice.data`, which are computed from `M`.
Nothing is assumed. -/

public section

namespace QL.ModuleLattices

open Negacyclic Matrix Submodule

/-- A module `M` of rank `k` in `K^k`, given by a `ℤ`-basis `v` [LS15, Section 2.2]. -/
structure ModuleBasis : Type where
  (a k : ℕ)
  v : Fin (k * 2 ^ a) → Fin k → Negacyclic ℚ (2 ^ a)
  one_le : 1 ≤ k
  indep : LinearIndependent ℚ v
  closed : ∀ p, zeta ℚ (2 ^ a) • v p ∈ span ℤ (.range v)

/-- A pseudo-basis of the module `M = ∑ I_i b_i` of rank `k` in `K^k` [FPS22, Section 2.3]; the fractional ideal `I_i`
is given by a `ℤ`-basis `u i`. These are written data for `IsPseudoBasis` (`PseudoBasis.isPseudoBasis`). -/
structure PseudoBasis : Type where
  (a k : ℕ)
  b : Fin k → Fin k → Negacyclic ℚ (2 ^ a)
  u : Fin k → Fin (2 ^ a) → Negacyclic ℚ (2 ^ a)
  one_le : 1 ≤ k
  indep : LinearIndependent (Negacyclic ℚ (2 ^ a)) b
  basis : ∀ i, LinearIndependent ℚ (u i)
  ideal : ∀ i j, zeta ℚ (2 ^ a) * u i j ∈ span ℤ (.range (u i))

/-- The vectors `u_(i,j) b_i`, which generate `M` over `ℤ`. -/
@[expose] noncomputable def PseudoBasis.v (M : PseudoBasis) (p : Fin (M.k * 2 ^ M.a)) :
    Fin M.k → Negacyclic ℚ (2 ^ M.a) :=
  M.u p.divNat p.modNat • M.b p.divNat

/-- `Λ` is the module that has the `ℤ`-basis `v`: the point with the coordinates `x` stands for `∑ x_p v_p`, the matrix
`Z` for the multiplication by `ζ`, and the norm is that of the canonical embedding. -/
structure ModuleLattice.IsModule (Λ : ModuleLattice) {a k : ℕ} (v : Fin Λ.r → Fin k → Negacyclic ℚ (2 ^ a)) : Prop where
  degree : Λ.n = 2 ^ a
  rank : Λ.k = k
  indep : LinearIndependent ℚ v
  zeta : ∀ x : Fin Λ.r → ℚ, ∑ p, (Λ.Z *ᵥ x) p • v p = Negacyclic.zeta ℚ (2 ^ a) • ∑ p, x p • v p
  norm : ∀ x : Fin Λ.r → ℚ,
    ‖rationalPoint Λ.b x‖ ^ 2 = ∑ i, ‖canon (.toLp 2 fun j => (((∑ p, x p • v p) i).coefficients j : ℝ))‖ ^ 2

/-- Given `x`, the program `V` writes the data of `Λ`, the module that has the `ℤ`-basis `v`. -/
@[expose] def ModuleLattice.IsWritten (Λ : ModuleLattice) (V : Crypto.Prog Empty Empty) (C : ℕ) {α : Type} [Enc α]
    (x : α) {a k : ℕ} (v : Fin (k * 2 ^ a) → Fin k → Negacyclic ℚ (2 ^ a)) : Prop :=
  ∃ rank : Λ.r = k * 2 ^ a, Λ.IsModule (fun p => v (p.cast rank)) ∧ Maps V C x Λ.data

/-- In polynomial time `V` computes the data of `M` from a `ℤ`-basis, and `W` from a pseudo-basis. -/
@[expose] def DataOfModules (V W : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  (PolyTime V C ∧ ∀ M : ModuleBasis, ∃ Λ : ModuleLattice, Λ.IsWritten V C M.v M.v) ∧
    PolyTime W C ∧ ∀ M : PseudoBasis, ∃ Λ : ModuleLattice, Λ.IsWritten W C (M.b, M.u) M.v

/-- Proposition 13.5 (a), «over `K`»: from a `ℤ`-basis of `M` the program `W` writes the input on which `P` solves
Mod-GIVP. -/
@[expose] def ModGIVPOverK (W P : Crypto.Prog Empty Empty) (C C' : ℕ) : Prop :=
  PolyTime W C ∧ ∀ M : ModuleBasis, ∃ Λ : ModuleLattice, Λ.IsWritten W C M.v M.v ∧
    ∀ (f α ε : ℝ) κ, 9 ≤ Λ.r → 0 < α → α ≤ f / √Λ.n → 0 < ε → ε ≤ 1 / 2 → 1 ≤ κ →
      SolvesWithin P κ Λ.data (steps C' Λ.n (Λ.k + 1) κ) (Λ.SolvesGIVP ε (LS15.gamma Λ.n Λ.k f α))

/-- The text after Corollary 13.6, «over `K`»: from a pseudo-basis of `M` the program `W` writes the input on which `P`
solves `γ`-wc-uSVP_mod. -/
@[expose] def UniqueSVPOverK (W P V : Crypto.Prog Empty Empty) (C C' : ℕ) : Prop :=
  PolyTime W C ∧ ∀ M : PseudoBasis, M.k = 2 → ∃ Λ : ModuleLattice, Λ.IsWritten W C (M.b, M.u) M.v ∧
    ∀ κ, 1 ≤ κ → Λ.UniqueSolved P V C' κ

end QL.ModuleLattices
