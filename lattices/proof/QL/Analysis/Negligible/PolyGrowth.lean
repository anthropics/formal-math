/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Words.PolyBd
public import QL.Analysis.Asymp.Tactic.Rules
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.ZMod.ValMinAbs
public import PaperDetails.Common.PPT

/-! # Polynomial growth of natural and of real sequences -/

public section

namespace QL.Cryptography

open Crypto

theorem polyBounded_iff {f : ℕ → ℕ} : PolyBounded f ↔ PolyBd f :=
  ⟨fun ⟨c, h⟩ => (PolyBd.poly c).of_le h, PolyBd.le_poly⟩

attribute [fun_prop] PolyBd PolyBd.const PolyBd.var PolyBd.add PolyBd.mul PolyBd.pow PolyBd.comp PolyBd.max PolyBd.tsub

end QL.Cryptography

namespace Crypto.PolyBd

open Filter

variable {f g : ℕ → ℕ}

theorem of_eventually_le (h : PolyBd g) (e : ∀ᶠ n in atTop, f n ≤ g n) : PolyBd f := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 e
  refine (h.add (const ((Finset.range N).sup f))).of_le fun n => ?_
  obtain large | small := le_or_gt N n
  · exact (hN n large).trans (Nat.le_add_right ..)
  · exact (Finset.le_sup (f := f) (Finset.mem_range.2 small)).trans (Nat.le_add_left ..)

@[asymp_elim] theorem eventually_le (h : PolyBd f) : ∃ c : ℕ, ∀ᶠ n in atTop, f n ≤ n ^ c := by
  obtain ⟨a, d, h⟩ := h
  exact ⟨d + 1, by asymp⟩

@[asymp_goal] theorem of_exists_le (h : ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ (n : ℝ) ^ c) : PolyBd f :=
  have ⟨c, h⟩ := h
  (var.pow c).of_eventually_le (mod_cast h)

end Crypto.PolyBd

namespace QL.Cryptography

open Filter Crypto

variable {f : ℕ → ℕ} {p q : ℕ → ℝ}

attribute [asymp_norm] polyBounded_iff

/-- A real function whose absolute value is bounded by a polynomial. -/
@[expose, fun_prop] def PolyGrowth (p : ℕ → ℝ) : Prop := PolyBd fun n => ⌈|p n|⌉₊

namespace PolyGrowth

@[asymp_goal] theorem of_exists_le (h : ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, |p n| ≤ (n : ℝ) ^ c) : PolyGrowth p :=
  PolyBd.of_exists_le (h.imp fun _ h =>
    h.mono fun _ h => mod_cast Nat.ceil_le.2 (h.trans_eq (Nat.cast_pow ..).symm))

@[asymp_elim] theorem exists_le (h : PolyGrowth p) : ∃ c : ℕ, ∀ᶠ n : ℕ in atTop, |p n| ≤ (n : ℝ) ^ c :=
  h.eventually_le.imp fun _ h => h.mono fun _ h => (Nat.ceil_le.1 h).trans_eq (Nat.cast_pow ..)

@[fun_prop] theorem natCast (h : PolyBd f) : PolyGrowth fun n => (f n : ℝ) := by asymp

@[fun_prop] theorem const (c : ℝ) : PolyGrowth fun _ => c := by asymp

@[fun_prop] theorem add (hp : PolyGrowth p) (hq : PolyGrowth q) : PolyGrowth fun n => p n + q n := by asymp

@[fun_prop] theorem mul (hp : PolyGrowth p) (hq : PolyGrowth q) : PolyGrowth fun n => p n * q n := by asymp

@[fun_prop] theorem pow (hp : PolyGrowth p) (k : ℕ) : PolyGrowth fun n => p n ^ k := by asymp

end PolyGrowth

end QL.Cryptography
