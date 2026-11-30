/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Limits.Lower
import QL.P03.Limits.Price
import QL.P03.PartOne.Bridge
import QL.Num.Logs.Basic
public import QL.P03.PartOne.Ends.Basic

/-! # Paper 3, Section 13: the text after Propositions 13.1 and 13.2 -/

public section

namespace QL.P03

section
open QL.Common Real Euclid

variable {n : ℕ}

/-- PAPER. P03 Section 13.1: if `λ₁(L*) ≥ c √n/τ`, then the vector of Theorem A has norm at most
`(C/c) ln (2 n/δ) λ₁(L*)`. -/
theorem ShortDual.norm_le_mul_lam {B : RatMatrix n n} {C : ℕ} {c τ δ : ℝ} {d : RatVector n} (hn : 1 ≤ n) (hc : 0 < c)
    (δ_pos : 0 < δ) (δ_le : δ ≤ 1) (long : c * √n / τ ≤ successiveMinimum (dual (latticeOf B)) 1)
    (h : ShortDual B (C * √n * log (2 * n / δ) / τ) d) :
    ‖toSpace d‖ ≤ C / c * log (2 * n / δ) * successiveMinimum (dual (latticeOf B)) 1 := by
  have log_nonneg : 0 ≤ log (2 * n / δ) := by logs
  calc _ ≤ C / c * log (2 * n / δ) * (c * √n / τ) := h.2.2.trans_eq (by field_simp)
    _ ≤ _ := by gcongr

/-- PAPER. P03 Section 13.1: the lattices of the proposition have `λ₁(L*) = Ω(√n/τ)`. -/
theorem exists_lower_lam (hn : 6 ≤ n) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (τ : ℝ) (a : EuclideanSpace ℝ (Fin n) → ℝ), IsFullRankLattice L ∧
      0 < τ ∧
      IsAcceptOn L a ∧ 0.72 ≤ adv L a τ ∧ 0.07 * √n / τ ≤ successiveMinimum (dual L) 1 := by
  obtain ⟨L, τ, a, hL, hτ, ha, adv, long⟩ := normLower n hn
  exact ⟨L, τ, a, hL, hτ, ha, adv, (le_lam_one_iff hL.dual.isLattice (hL.dual.ne_bot_fin (by omega))).2 long⟩

end

open Limits Filter Topology Matrix Real

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {d : P02.Vec (Fin n)} {x : Fin n → ℤ} {τ : ℝ}

private theorem one_le_and_ne_zero (hB : IsUnit B.det) (hx : Bᵀ *ᵥ d.ofLp = fun i => (x i : ℝ)) (h0 : d ≠ 0) :
    1 ≤ n ∧ x ≠ 0 :=
  have ne := coords_ne_zero hB hx h0
  ⟨(Function.ne_iff.1 ne).choose.pos, ne⟩

/-- PAPER. P03 Section 13.2: for large `p`, the output of a quantum algorithm with `Q = o(1/δ)` copies of `𝒰_ε` is
within `o(1)` of its output for `𝒰_0`, where `δ` is the advantage of `a_ε`; the lattice, `d`, `τ` and `p` are fixed, and
`ε` varies. -/
theorem tendsto_tv_quantum (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Enc.Injective G]
    (hB : IsUnit B.det) (hx : Bᵀ *ᵥ d.ofLp = fun i => (x i : ℝ)) (h0 : d ≠ 0) (hτ : 0 < τ) (h1 : τ * ‖d‖ ≤ 1) :
    ∃ p₀, ∀ p ≥ p₀, ∀ (Q : ℕ → ℕ) (ε : ℕ → ℝ) (σ : ℕ → Start G n p) (γ : ℕ → Type) (A : ∀ i, Algorithm (γ i))
      (μ ν : ∀ i, PMF (γ i)),
      let few (i) (l : List (Limits.Circ G n p)) := (∀ C ∈ l, C.WF) ∧ (l.map Circ.copies).sum ≤ Q i
      (∀ i, ε i ∈ Set.Icc 0 (1 / 4)) → (∀ i, (A i).Ends (circuits G (σ i) (rotation p x (ε i))) (few i) (μ i)) →
      (∀ i, (A i).Ends (circuits G (σ i) (rotation p x 0)) (few i) (ν i)) →
      Tendsto (fun i => Q i * adv (latM B) (accFn B p (bias x (ε i))) τ) atTop (𝓝 0) →
      Tendsto (fun i => (μ i).totalVariation (ν i)) atTop (𝓝 0) := by
  obtain ⟨p₀, large⟩ := exists_le_adv hB hx h0 hτ h1
  obtain ⟨hn, ne⟩ := one_le_and_ne_zero hB hx h0
  refine ⟨max p₀ 1, fun p hp Q ε σ γ A μ ν => ?_⟩
  intro few hε hμ hν lim
  refine squeeze_zero (fun _ => PMF.tv_nonneg ..) (fun i => ?_)
    (by simpa only [mul_zero] using lim.const_mul (1.58 * 24))
  calc _ ≤ 1.58 * Q i * ε i :=
        priceQuantum G n p _ x _ _ _ _ _ _ hn (le_of_max_le_right hp) ne (hε i).1 (hε i).2 (hμ i) (hν i)
    _ ≤ _ := (price_le_adv (large p (le_of_max_le_left hp) _ (hε i).1)).1

/-- PAPER. P03 Section 13.2: the same for a probabilistic algorithm with `Q = o(1/δ²)` queries to `a_ε` and `a_0`. -/
theorem tendsto_tv_classical (hB : IsUnit B.det) (hx : Bᵀ *ᵥ d.ofLp = fun i => (x i : ℝ)) (h0 : d ≠ 0) (hτ : 0 < τ)
    (h1 : τ * ‖d‖ ≤ 1) : ∃ p₀, ∀ p ≥ p₀, ∀ (Q : ℕ → ℕ) (ε : ℕ → ℝ) (a : ℕ → Grid p n → PMF Bool)
      (a₀ : Grid p n → PMF Bool) (γ : ℕ → Type) (A : ∀ i, Algorithm (γ i)) (μ ν : ∀ i, PMF (γ i)),
      (∀ i, ε i ∈ Set.Icc 0 (1 / 4)) → (∀ i y, (a i y).prob {true} = bias x (ε i) y) →
      (∀ y, (a₀ y).prob {true} = bias x 0 y) → (∀ i, (A i).Ends (runs (a i)) (·.length ≤ Q i) (μ i)) →
      (∀ i, (A i).Ends (runs a₀) (·.length ≤ Q i) (ν i)) →
      Tendsto (fun i => Q i * adv (latM B) (accFn B p (bias x (ε i))) τ ^ 2) atTop (𝓝 0) →
      Tendsto (fun i => (μ i).totalVariation (ν i)) atTop (𝓝 0) := by
  obtain ⟨p₀, large⟩ := exists_le_adv hB hx h0 hτ h1
  obtain ⟨hn, ne⟩ := one_le_and_ne_zero hB hx h0
  refine ⟨max p₀ 1, fun p hp Q ε a a₀ γ A μ ν hε ha ha₀ hμ hν lim => ?_⟩
  refine squeeze_zero (fun _ => PMF.tv_nonneg ..) (fun i => ?_)
    (by simpa only [sqrt_zero, mul_zero] using lim.sqrt.const_mul (1.16 * 24))
  calc _ ≤ 1.16 * ε i * √(Q i) :=
        priceClassical n p _ x _ _ _ _ _ _ _ hn (le_of_max_le_right hp) ne (hε i).1 (hε i).2 (ha i) ha₀ (hμ i) (hν i)
    _ ≤ _ := (price_le_adv (large p (le_of_max_le_left hp) _ (hε i).1)).2 (abs_nonneg _)

/-- A nonzero vector of `(ℤ^n)* = ℤ^n` is at least as long as a unit vector. -/
private theorem ShortDual.single {r : ℝ} {d : RatVector n} (h : ShortDual 1 r d) (i : Fin n) :
    ShortDual 1 r (Pi.single i 1) := by
  obtain ⟨mem, ne, short⟩ := h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
  obtain ⟨z, hz⟩ := (mem_dual_lat (by simp)).1 mem j
  have entry : (1 : ℝ) ≤ ‖toSpace d j‖ := by
    have value : d j = z := by simpa using hz
    have : z ≠ 0 := by simpa [value] using hj
    simp only [castPoint_apply, eq_ratCast, value, Rat.cast_intCast, norm_eq_abs]
    exact_mod_cast Int.one_le_abs this
  refine ⟨(mem_dual_lat (by simp)).2 fun k => ⟨Pi.single (M := fun _ => ℤ) i 1 k, ?_⟩, by simp, ?_⟩
  · simp [Pi.single_apply, one_apply]
  · have unit : toSpace (Pi.single i 1 : RatVector n) = EuclideanSpace.single i 1 := by
      ext k
      simp [toSpace, Pi.single_apply, apply_ite]
    rw [unit, PiLp.norm_single, norm_one]
    exact entry.trans ((PiLp.norm_apply_le _ j).trans short)

variable {G : Type} [Gates G] [Gates.Matrices G] {I : Instance G}

/-- For `L = ℤ^n`: if some output meets the claim of Theorem A, then so does the constant output `𝐞_i`. -/
private theorem Instance.Finds.single {C : ℕ} (hB : I.B = 1) {μ}
    (h : I.Finds C μ) (i : Fin I.n) : I.Finds C (.pure (some (Pi.single i 1))) := fun hadv => by
  obtain ⟨_, d, -, short⟩ : Set.Nonempty {o : Option (RatVector I.n) | ∃ d ∈ o, ShortDual I.B _ d} := by
    by_contra! empty
    have half := h hadv
    rw [empty] at half
    norm_num at half
  rw [hB] at short
  rw [PMF.pr_pure, ite_eq_left ⟨_, rfl, hB ▸ short.single i⟩]
  norm_num

/-- The clause of Theorem A on the output. -/
private theorem ThmA.exists_finds [Enc G] {P R P' C e} (h : ThmA G P R P' C e) (I : Instance G) :
    ∃ μ, I.Finds C μ := by
  obtain ⟨longer, glue, width, reals, means, series, turns, draws, each⟩ := h
  exact (each I).imp fun _ => And.left

/-- PAPER. P03 Section 13.2: for `L = ℤ^n` no call to the distinguisher is needed; the constant output `𝐞_i` meets the
claim of Theorem A, with its constant. -/
theorem ThmA.finds_single [Enc G] {P R P' C e} (h : ThmA G P R P' C e) (hB : I.B = 1) (i : Fin I.n) :
    I.Finds C (.pure (some (Pi.single i 1))) :=
  have ⟨_, finds⟩ := h.exists_finds I
  finds.single hB i

end QL.P03
