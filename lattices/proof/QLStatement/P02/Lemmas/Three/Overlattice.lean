/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Digits
public import QLStatement.Base.Model.Unreadable
public import QLStatement.P02.Text.Three.Grid
public import PaperDetails.Common.Mixtures

/-! TRUSTED. Papers 2 and 3: overlattices, associated pairs, the lattices `Λ(x)` and `Emb(x)`, tests and their
acceptance probabilities. -/

public section

namespace QL.P02

open Euclid MeasureTheory
open scoped InnerProductSpace

export Common (Pair trunc truncAll unifPair)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- P02 Definition 20.6 (a); P03 Definition 3.4 (a): an overlattice `(Y, 𝖺)` of `X` for `ℤ_q^k`. -/
structure Over (X : Submodule ℤ F) (k q : ℕ) : Type where
  Y : Submodule ℤ F
  k' : ℕ
  lab : Y →+ (Fin k' → ZMod q)
  isLat : IsDiscreteLattice Y
  le : X ≤ Y
  le_sp : ∀ y ∈ Y, y ∈ linearSpan X
  k'_le : k' ≤ k
  surj : Function.Surjective lab
  ker : ∀ y : Y, lab y = 0 ↔ (y : F) ∈ X

variable {X : Submodule ℤ F} {k k' q m p : ℕ}

/-- P02 Definition 20.6 (b); P03 Definition 3.4 (b): the pair associated with `x`, `z` and `e`. -/
@[expose] noncomputable def Over.pair (O : Over X k q) (x : F) (z : O.Y) (e : ℝ) : Pair O.k' q :=
  (O.lab z, ((⟪x, (z : F)⟫_ℝ + e : ℝ) : UnitAddCircle))

/-- The re-randomized pairs for given `a''` and `𝐳`. -/
@[expose] noncomputable def rerandBy [NeZero q] (a'' : Fin m → Fin k → ZMod q) (z : Fin k → ZMod q)
    (y : Fin m → Pair k' q) : Fin m → Pair k q :=
  fun i => Common.shiftPair z (extend (y i).1 (a'' i), (y i).2)

/-- P02 Definition 20.6 (c); P03 Definition 3.4 (c): the re-randomization. -/
@[expose] noncomputable def rerand (k : ℕ) [NeZero q] (y : Fin m → Pair k' q) : PMF (Fin m → Pair k q) :=
  (uniformLaw ((Fin m → Fin k → ZMod q) × (Fin k → ZMod q))).map fun r => rerandBy r.1 r.2 y

/-- P02 Definition 20.6 (d); P03 Definition 3.4 (d): an LWE sample with secret `0` and noise rate `ς`. -/
noncomputable abbrev sample₀ (k q : ℕ) [NeZero q] (ς : ℝ) : Measure (Pair k q) := Common.torusSample ς 0

/-- The distribution of the pair associated with `x`, `z ∼ D_(Y,σ)` and `e ∼ ν_χ`. -/
@[expose] noncomputable def Over.pairLaw (O : Over X k q) (x : F) (σ χ : ℝ) : Measure (Pair O.k' q) :=
  (latticeGaussian O.Y σ 0).mix fun z => (gaussianMeasure ℝ χ).map (O.pair x z)

/-- The space `𝔈 = V ⊕ ℝ`. -/
abbrev Ext (F : Type) : Type := WithLp 2 (F × ℝ)

/-- P02 Lemma 20.7; P03 Lemma 3.5: the lattice `Λ(x)`. -/
@[expose] noncomputable def lamOf (X : Submodule ℤ F) (σ χ : ℝ) (x : F) : Submodule ℤ (Ext F) where
  carrier := {g | ∃ v ∈ X, ∃ i : ℤ, g = WithLp.toLp 2 (σ⁻¹ • v, (i - ⟪x, v⟫_ℝ) / χ)}
  add_mem' := by
    rintro _ _ ⟨v, hv, i, rfl⟩ ⟨v', hv', i', rfl⟩
    refine ⟨v + v', add_mem hv hv', i + i', ?_⟩
    rw [← WithLp.toLp_add, Prod.mk_add_mk, smul_add, inner_add_right]
    congr 2
    push_cast
    ring
  zero_mem' := ⟨0, zero_mem _, 0, by simp; rfl⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, i, rfl⟩
    refine ⟨c • v, X.smul_mem c hv, c * i, ?_⟩
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_comm c, ← Int.cast_smul_eq_zsmul ℝ c v, real_inner_smul_right]
    congr 2
    push_cast
    rw [zsmul_eq_mul]
    ring

/-- P02 Lemma 20.7; P03 Lemma 3.5: the embedding lattice `Emb(x)`. -/
@[expose] noncomputable def emb (X : Submodule ℤ F) (σ χ : ℝ) (x : F) : Submodule ℤ (Ext F) where
  carrier := {g | ∃ w ∈ dual X, ∃ l : ℤ, g = WithLp.toLp 2 (σ • (w + l • x), χ * l)}
  add_mem' := by
    rintro _ _ ⟨v, hv, i, rfl⟩ ⟨v', hv', i', rfl⟩
    refine ⟨v + v', add_mem hv hv', i + i', ?_⟩
    rw [← WithLp.toLp_add, Prod.mk_add_mk, ← smul_add, add_smul]; congr 2
    · congr 1; abel
    · push_cast; ring
  zero_mem' := ⟨0, zero_mem _, 0, by simp; rfl⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, i, rfl⟩
    refine ⟨c • v, (dual X).smul_mem c hv, c * i, ?_⟩
    rw [← WithLp.toLp_smul, Prod.smul_mk, smul_comm c, smul_add, mul_smul]
    congr 2
    push_cast
    rw [zsmul_eq_mul]
    ring

/-- A test: a law of an output bit for each input of `m` elements of `ℤ_q^k × ℝ/ℤ`, truncated to `p` digits. A circuit
with quantum advice that has one output bit is seen through these laws. -/
abbrev Test (k m q p : ℕ) : Type := Common.RandomFunction (Common.Samples (ZMod q) (ZMod (2 ^ p)) m k) fun _ => Bool

variable [NeZero q] (T : Test k m q p)

/-- P02 Definition 20.1 (c); P03 Definition 3.1 (c): the number `a_𝒯(ς)`. -/
@[expose] noncomputable def aT (ς : ℝ) : ℝ := T.accepts (Common.lweTorus k m q p ς)

/-- P02 Definition 20.1 (c); P03 Definition 3.1 (c): the number `a_𝒯(∞)`. -/
@[expose] noncomputable def aTop : ℝ := T.accepts (uniformLaw _)

/-- P02 Definition 20.1 (b); P03 Definition 3.1 (b): a `δ`-distinguisher. -/
@[expose] def IsDist (α δ : ℝ) : Prop := δ ≤ |aT T α - aTop T|

/-- P02 Section 20.4, before Proposition 20.9: `F₀(ς)`. -/
@[expose] noncomputable def F0 (ς : ℝ) : ℝ := (1 + aT T ς) / 2

/-- The probability that `𝒯` accepts the re-randomization of the pairs `y`. -/
@[expose] noncomputable def accR (y : Fin m → Pair k' q) : ℝ := T.accepts ((rerand k y).map (truncAll p))

end QL.P02
