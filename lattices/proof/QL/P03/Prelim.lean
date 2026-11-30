/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Q.Unit
public import QL.P02.Lwe.Embedding
import QL.Lattice.Haar.Siegel
import QL.P02.Q.Theta
public import QL.P02.PartTwo.Small
import QL.Algebra.Circle.Characters

/-! # Paper 3, Sections 2 to 4, as quoted from paper 2

The statements that are those of paper 2 carry both labels there (Section 1: `QL.P02.Prelim`). This file has the
statements that join several parts, and the claims in the running text. -/

public section

namespace QL.P03.Prelim

open P02 Euclid InnerProductSpace Submodule MeasureTheory Ket
open scoped Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {X : Submodule ℤ F}

/-! ## Decoders: `R = 2^l`; points of `𝔾 = R⁻¹ X^*` and of `X` are given by their coefficients -/

section
variable {k l : ℕ} {b : Fin k → F}

/-- PAPER. P02 Section 19.2; P03 Section 2.2: the pairing `⟨e, y⟩ mod 1` identifies `X / R X = ℤ_R^n'` with the dual
group of `𝔾 / X^*`. -/
theorem pairing [FiniteDimensional ℝ F] (hb : IsBasis b X) :
    (∀ e y, ((⟪gridPoint b l e, latticePoint b y⟫_ℝ : ℝ) : UnitAddCircle) =
      ZMod.toAddCircle (residueOf (2 ^ l) e ⬝ᵥ residueOf (2 ^ l) y)) ∧
    (∀ y, latticePoint b y ∈ (2 ^ l : ℝ) • X ↔ residueOf (2 ^ l) y = 0) ∧
    ∀ χ : Coset k l →+ UnitAddCircle, ∃! y : Coset k l, ∀ c, χ c = ZMod.toAddCircle (c ⬝ᵥ y) := by
  refine ⟨hb.coe_inner_gpt_latPoint, fun y => mod_cast hb.latPoint_mem_smul_iff (2 ^ l) y, fun χ => ?_⟩
  simpa using existsUnique_character (lab := .id (Coset k l)) (χ := χ) Function.surjective_id (by simp)

/-- PAPER. P02 Section 19.2; P03 Section 2.2: `𝔾 ⊇ X^*`; the coefficient vectors identify `𝔾` with `ℤ^n'` and `𝔾 / X^*`
with `ℤ_R^n'`. -/
theorem gpt_spec [FiniteDimensional ℝ F] (hb : IsBasis b X) :
    dual X ≤ (2 ^ l : ℝ)⁻¹ • dual X ∧ (gridPoint b l).Injective ∧
    Set.range (gridPoint b l) = (2 ^ l : ℝ)⁻¹ • dual X ∧
      (∀ e e', gridPoint b l (e + e') = gridPoint b l e + gridPoint b l e') ∧
      ∀ e, gridPoint b l e ∈ dual X ↔ residueOf (2 ^ l) e = 0 := by
  refine ⟨le_inv_two_pow_smul, ?_, ?_, ?_, hb.gpt_mem_dual_iff⟩ <;> rw [← funext (latPoint_grid b l)]
  exacts [(hb.grid l).latticePoint_injective, congrArg SetLike.coe (hb.grid l).range_latticePoint, map_add _]

/-- PAPER. P02 Definition 19.3; P03 Definition 2.3, the output register: its finitely many strings hold distinct points
of `𝔾`, and `0` holds `0`. The points that no string holds do not occur, so that `U` need not act on them. -/
theorem coefOf_spec {w : ℕ} : (coefOf k w).Injective ∧ coefOf k w (fun _ => false) = 0 :=
  ⟨coefOf_injective, coefOf_zero⟩

variable {Z : Type} {s : ℝ}

/-- PAPER. P02 Definition 19.3; P03 Definition 2.3: `∑_(w ∈ X^*) p(e + w) ≤ 1`; the points of `X^*` have the
coefficients `R w`. -/
theorem tsum_hit_le [Fintype Z] [DecidableEq Z] (U : Decoder k l Z) (e : Coefficients k) :
    let p (e : Coefficients k) := U.law (residueOf (2 ^ l) e) e
    ∑' w : Coefficients k, p (e + 2 ^ l • w) ≤ 1 :=
  U.tsum_law_le e

/-- PAPER. P02 Definition 19.3; P03 Definition 2.3: `S` is the mean of `p(e)` for `e` drawn from the discrete Gaussian
of width `s` on `𝔾`. -/
theorem success_eq [FiniteDimensional ℝ F] [Fintype Z] [DecidableEq Z] (U : Decoder k l Z) (hb : IsBasis b X)
    (hs : 0 < s) :
    let p (e : Coefficients k) := (U.law (residueOf (2 ^ l) e)).real e
    U.success b s = ∑' e, (cosetLaw ((2 ^ l : ℝ)⁻¹ • dual X) s 0).real (gridPoint b l e) * p e := by
  refine tsum_congr fun e => ?_
  rw [← hb.gLaw_map hs, ← PMF.pr_singleton _ (gridPoint b l e), PMF.pr_map, ← Set.image_singleton,
    (gpt_spec hb).2.1.preimage_image, PMF.pr_singleton]

end

/-! ## LWE -/

section
variable {k m q p : ℕ} {ς : ℝ}

/-- PAPER. P02 Definition 20.1 (a); P03 Definition 3.1 (a): instances and uniform samples, truncated to `p` binary
digits. -/
theorem map_truncAll [NeZero q] (s : Fin k → ZMod q) :
    (Measure.pi fun _ => Common.torusSample ς s).map (truncAll p) = (Common.lweTorusAt m q p ς s).toMeasure ∧
      (Measure.pi fun _ : Fin m => unifPair k q).map (truncAll p) = (uniformLaw _).toMeasure :=
  ⟨Common.pi_torusSample_map_truncAll s m p ς, Common.pi_unifPair_map_truncAll m p⟩

/-- PAPER. P02 Section 20; P03 Section 3: rounding the numbers `bᵢ` to multiples of `1/q` gives the form with rounded
errors. -/
theorem map_roundTo [NeZero q] (s : Fin k → ZMod q) : (Measure.pi fun _ => Common.torusSample ς s).map
    (Common.readAll (Common.roundTo q)) =
      (Common.lweSamplesAt (Common.errors q m (Common.floorLaw (ς * q) (1 / 2))) s).toMeasure ∧
    (Measure.pi fun _ : Fin m => unifPair k q).map (Common.readAll (Common.roundTo q)) =
      (uniformLaw _).toMeasure :=
  ⟨Common.pi_torusSample_map_roundTo s m ς, Common.pi_unifPair_map_cell m q _⟩

end

/-! ## Haar-random lattices -/

/-- PAPER. P02 Definition 13.3; P03 Definition 4.2: `μ_k` exists and is unique. -/
theorem existsUnique_haar (k : ℕ) : ∃! μ : Measure (Haar.LatticeSpace k), Haar.IsHaarRandom μ :=
  have ⟨μ, h⟩ := Haar.exists_isHaarRandom k
  ⟨μ, h, fun _ h' => h'.unique h⟩

/-- PAPER. P02 Definition 13.3; P03 Definition 4.2: `μ_k` is induced by a Haar measure on `SL_k(ℝ)`, restricted to any
measurable fundamental domain `D`. -/
theorem haar_induced (k : ℕ) :
    let domain (D : Set (Haar.SL k)) :=
      MeasurableSet D ∧ ∀ x : Haar.LatticeSpace k, ∃! B, B ∈ D ∧ QuotientGroup.mk B = x
    (∃ D, domain D) ∧ ∃ ν : Measure (Haar.SL k), ν.IsHaarMeasure ∧ ν.IsMulRightInvariant ∧
      ∀ μ, Haar.IsHaarRandom μ → ∀ D, domain D → μ = (ν D)⁻¹ • (ν.restrict D).map QuotientGroup.mk :=
  ⟨Haar.exists_isDomain k, Haar.coneMeasure k, inferInstance, inferInstance, fun _ h _ domain =>
    h.unique (Haar.IsDomain.isHaarRandom domain (h.coneMeasure_ne_top domain))⟩

/-- PAPER. P02 Definition 13.3; P03 Definition 4.2: `μ_1` is the point mass at `ℤ`. -/
theorem haar_one :
    ∃ x : Haar.LatticeSpace 1, Haar.lattice x = integerLattice (Fin 1) ∧ Haar.IsHaarRandom (.dirac x) := by
  refine ⟨QuotientGroup.mk 1, ?_, inferInstance, fun g => by rw [Subsingleton.elim g 1]; simp⟩
  rw [Haar.lattice_mk]
  refine le_antisymm (span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨j, rfl⟩ i
    exact ⟨1, by rw [Subsingleton.elim i j]; simp [Haar.vecs]⟩
  · obtain ⟨z, e⟩ := hx 0
    rw [show x = z • Haar.vecs 1 0 by ext i; simp [Haar.vecs, Subsingleton.elim i 0, e]]
    exact smul_mem _ _ (subset_span ⟨0, rfl⟩)

end QL.P03.Prelim
