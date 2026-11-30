/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Value.Compute
import QL.Text.Alg.Course.Plain
public import QL.Run.Texts.Finitary
import QL.Text.Alg.Law.Chance
public import QL.P02.Decoder.Segment
import QL.Algo.Lattice.Basis.Lists
import QL.Analysis.Matrix.OpNorm
public import QLStatement.P02.Precision
public import QL.P02.Background.Subfield
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Rat.Plane
import QL.Lattice.Euclid.Flag.Basic
import QL.Text.Alg.Loops.Counter

/-! # Paper 2, Sections 21.2 to 21.4: the algorithms Dec, TestDecoder and NearOrthogonal

The algorithms are written once, over an ordered field `K ⊆ ℝ`, with numbers `A` for the real parameters and
procedures `D` for the random choices. `K = ℝ` with exact numbers and samples gives Section 21; `K = ℚ` with rounded
numbers and random bits gives the finite-precision versions of Appendix B.2. -/

public section

namespace QL.P02

open Euclid Module Real Submodule MeasureTheory Matrix Alg

/-- PAPER. P02 Algorithm 21.7: `s(ϱ) = d₀ / √n = α / (√(2n) ϱ)`, where `d₀ = χ₀ / ϱ`. -/
theorem Arith.exact_s (n m : ℕ) (α δ ϱ : ℝ) : (exact n m α δ).s ϱ = (exact n m α δ).χ₀ / ϱ / √n ∧
    (exact n m α δ).χ₀ / ϱ / √n = α / (√(2 * n) * ϱ) := by
  simp only [exact, sqrt_mul zero_le_two]
  constructor <;> ring

theorem Count.le {N : ℕ} {y : ℝ} (h : Count N y) : y ≤ N := Nat.ceil_le.1 h.1

theorem Count.ceil (y : ℝ) : Count ⌈y⌉₊ y := ⟨le_rfl, Nat.le_mul_of_pos_left _ two_pos⟩

theorem Count.le_two_mul {N : ℕ} {y : ℝ} (h : Count N y) (hy : 0 ≤ y) : N ≤ 2 * (y + 1) :=
  calc (N : ℝ) ≤ 2 * ⌈y⌉₊ := mod_cast h.2
    _ ≤ _ := by gcongr; exact (Nat.ceil_lt_add_one hy).le

variable {K : Type} [Field K] [LinearOrder K] {S : Interface} {n k k' m q p : ℕ}

section
variable [Emb K]

/-- Moreover `χ₀` is rounded down, and `h` and the exponents `μ₀`, `h` of the two factors change by at most `η`. -/
structure Arith.Good (A : Arith K) (n m : ℕ) (α δ η : ℝ) : Prop extends A.Rounded n α η where
  χ_le : re A.χ₀ ≤ α / √2
  le_χ : α / √2 ≤ (1 + η) * re A.χ₀
  h : |re A.h - lenH m δ α| ≤ η
  start : ∀ t ∈ Set.Icc 0 1, 1 ≤ re (A.start t) ∧ |log (re (A.start t)) - log √(2 / (1 + re t))| ≤ η
  top : 1 ≤ re A.top ∧ |log (re A.top) - re A.h| ≤ η

end

theorem vecK_toK [Emb K] {ι : Type} (x : ι → ℚ) : vecK (toK x : ι → K) = toSpace x := by
  ext i
  simp [vecK, toK]

theorem re_frobSq [Emb K] {a b : Type} [Fintype a] [Fintype b] (M : Matrix a b K) :
    re (frobSq M) = frob (M.map re) ^ 2 := by
  rw [frob_sq]; simp [frobSq]

section Texts
variable [FloorRing K]

/-- The number `⌈5 v / ε²⌉` of vectors of a batch. -/
@[expose] def batchSize (v e : K) : ℕ := ⌈5 * v / e ^ 2⌉₊

/-- The number `⌈lg (32 N₀)⌉` of experiments for a score matrix. -/
@[expose] def tryCount (N₀ : ℕ) : ℕ := Nat.clog 2 (32 * N₀)

/-- The coefficients of `NP^*(t)` in the dual basis: the nearest plane algorithm for the reversed dual basis. -/
@[expose] noncomputable def nearestDual (B : List (QVec n)) (t : Fin n → K) : Coefficients B.length := fun j =>
  -nearestPlane (((gramL B)⁻¹.map (↑) : Matrix _ _ K).submatrix Fin.rev Fin.rev) (fun i => -(toK B[i.rev] ⬝ᵥ t)) j.rev

variable [Enc K]

theorem out_planeDual {B : List (QVec n)} {t : Fin n → K} : (planeDual B t).Out ⊤ (nearestDual B t) :=
  ⟨_, out_planeText.2 rfl, rfl⟩

theorem sure_planeDual {B : List (QVec n)} {t : Fin n → K} : (planeDual B t).Sure ⊤ (· = nearestDual B t) :=
  out_planeDual.always.sure _

/-! ## Termination -/

theorem Setup.finitary_decode (P : Setup K n k' q) (l : ℕ) (ϱ : K) (ω : Omega K n k m q) (c) :
    Finitary (P.decode p l ϱ ω c) := by walk ! [Finitary.compute out_planeDual]

/-- The algorithms that only run the test terminate, and their outputs have distributions with finite support. -/
theorem Setup.dist_decode (P : Setup K n k' q) (T : Test k m q p) (l : ℕ) (ϱ : K) (ω c) :
    ∃ μ, (P.decode p l ϱ ω c).Dist (.one T.law) μ ∧ μ.support.Finite ∧ μ.map (·.1) = P.decLaw T l ϱ ω c := by
  obtain ⟨μ, h⟩ := (P.finitary_decode l ϱ ω c).lawful T.law
  have fin := (P.finitary_decode (p := p) l ϱ ω c).finite_out.subset fun _ ha => (h.out ha).mono fun _ _ _ => trivial
  have output := (h.map (·.1)).distributed
  have chosen := @Classical.epsilon_spec _ _ ⟨_, output⟩
  exact ⟨μ, h, fin, PMF.ext_real fun a => (output a).symm.trans (chosen a)⟩

/-- The procedures `D` have the property `C`. -/
structure Draws.All (D : Draws S K k m q p) (C : ∀ {α : Type}, Alg S α → Prop) : Prop where
  factor : ∀ h, C (D.factor h)
  noise : ∀ χ, C (D.noise χ)
  bit : C D.bit
  rerand : C D.rerand
  run : ∀ y, C (D.run y)

variable {D : Draws S K k m q p} (hD : D.All Finitary) {samp : K → Alg S (QVec n)} (hs : ∀ σ, Finitary (samp σ))
  (P : Setup K n k' q)
include hD hs

omit [Enc K] in
theorem finitary_drawOmega (ϱ p₀) : Finitary (P.drawOmega D samp ϱ p₀) := by
  cases hD
  walk !

theorem finitary_round {err} (he : Finitary err) (l ϱ ε₀ N₁) : Finitary (P.round D samp err l ϱ ε₀ N₁) := by
  walk ! [finitary_drawOmega hD hs, P.finitary_decode, hD.run]

theorem finitary_direction (σ₀ u σ' ε₀) : Finitary (P.direction D samp σ₀ u σ' ε₀) := by
  cases hD
  walk !

end Texts

/-! ## Samplers, and the hypotheses on the random choices and the numbers (Section 21.2, Appendix B.2) -/

variable [Emb K]

/-- P02 Definition 21.6: `samp σ` returns a vector of `Y` with the distribution `law σ`; distinct calls are
independent. -/
structure IsSampler (E : Fn S) (ans : AllowedAnswers S) (Y : Submodule ℤ (Vec (Fin n))) (samp : K → Alg S (QVec n))
    (law : K → PMF (QVec n)) : Prop where
  law : ∀ σ, Law E (samp σ) (law σ)
  mem : ∀ σ, (samp σ).Sure ans (toSpace · ∈ Y)

/-- The random choices are exact (`η = 0`) or as in Appendix B.2, (i), (ii), (iv); the runs are runs of `T`. -/
structure Draws.Good [NeZero q] (D : Draws S K k m q p) (k' : ℕ) (E : Fn S) (ans : AllowedAnswers S) (T : Test k m q p)
    (η : ℝ) :
    Prop where
  upper : Upper E ans
  factor : ∀ h, 0 < h → Lifts ((D.factor h).wp E 0) (unifSeg (re h))
    (fun φ μ => μ ∈ Set.Icc 0 (re h) ∧ |log (re φ) - μ| ≤ η ∧ 1 ≤ φ ∧ re φ ≤ (1 + η) * exp (re h)) η
  noise : ∀ χ,
    0 < χ → Lifts ((D.noise χ).wp E 0) (gaussianMeasure ℝ (re χ)) (fun e' e => |re e' - e| ≤ η * (re χ + |e|)) η
  bit : ∃ μ, Law E D.bit μ ∧ μ.totalVariation (uniformLaw _) ≤ η
  rerand : ∃ μ, Law E D.rerand μ ∧ Rerand.Near k' μ η
  run : ∀ y, Law E (D.run y) (T.law y)

/-- The rounding error `η` is small enough, for `p` digits and the lengths of paths at most `H` (Proposition B.2). -/
@[expose] def Precise (η ε H : ℝ) (p : ℕ) : Prop := η * (2 ^ p * (ε⁻¹ + H)) ^ 256 ≤ 1

/-- `η` times a count that is at most `(ε⁻¹ + H)^18` is at most `1/16`, as `18 + 1 ≤ 256`. -/
theorem Precise.mul_le_of_le {η ε H N : ℝ} (h : Precise η ε H p) (hη : 0 ≤ η) (large : 16 ≤ ε⁻¹ + H)
    (le : N ≤ (ε⁻¹ + H) ^ 18) : η * N ≤ 1 / 16 := by
  have mul_le : N * 16 ≤ (2 ^ p * (ε⁻¹ + H)) ^ 256 := by
    grw [le, large]
    logs
  linarith [(mul_le_mul_of_nonneg_left mul_le hη).trans h]

theorem Precise.mul_le {η ε H : ℝ} (h : Precise η ε H p) (hη : 0 ≤ η) (hε : 16 ≤ ε⁻¹) (hH : 0 ≤ H) :
    η * H ≤ 1 / 16 :=
  h.mul_le_of_le hη (by linarith) (le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num)))

/-- Convention 21.1, up to rounding. -/
@[sign] structure Setup.Good {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q) (P : Setup K n O.k' q) (m : ℕ) (ε η : ℝ) :
    Prop extends P.Ok O m ε where
  η_nonneg : 0 ≤ η
  η_le : η ≤ ε
  arith : P.A.Good n m (re P.α) (re P.δ) η

namespace Setup.Good

variable {X : Submodule ℤ (Vec (Fin n))} {O : Over X k q} {P : Setup K n O.k' q} {ε η : ℝ} (hP : P.Good O m ε η)
include hP

theorem conv : Conv n m (re P.α) (re P.δ) ε η (re P.χ₀) (re P.h) :=
  { hP, hP.arith with
    α_pos := re_pos.2 hP.α_pos
    α_lt := by simpa only [map_one] using re_lt_re.2 hP.α_lt
    δ_pos := re_pos.2 hP.δ_pos
    δ_le := by simpa only [map_one] using re_le_re.2 hP.δ_le
    le_h := by linarith [(abs_le.1 hP.arith.h).1]
    h_le := by linarith [(abs_le.1 hP.arith.h).2] }

theorem χ_pos : 0 < P.χ₀ := re_pos.1 hP.conv.χ_pos

theorem isLat : IsDiscreteLattice X := hP.lat_eq ▸ hP.indep.isBasis.isLat

theorem linearSpan_eq : linearSpan X = spanL P.B := (congrArg (linearSpan ·) hP.lat_eq).symm.trans (sp_latL _)

end Setup.Good

/-- The standing hypotheses of Lemma 21.8 and Propositions 21.10, 21.12 and B.2; `H` bounds the lengths of paths. -/
structure Setup.Ready [NeZero q] {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q) (P : Setup K n O.k' q)
    (D : Draws S K k m q p) (samp : K → Alg S (QVec n)) (law : K → PMF (QVec n)) (E : Fn S) (ans : AllowedAnswers S)
    (T : Test k m q p) (ε η H : ℝ) : Prop where
  setup : P.Good O m ε η
  draws : D.Good O.k' E ans T η
  sampler : IsSampler E ans O.Y samp law
  precise : Precise η ε H p
  H_nonneg : 0 ≤ H

/-- The number `I` of stages is the least one with `2.1 ‖B̃‖ d₀ ≤ 4^I`. -/
theorem Setup.stages_le_iff [FloorRing K] {P : Setup K n k' q} {ϱ : K} {i : ℕ} (h : Indep P.B)
    (d₀ : 0 ≤ re (P.d ϱ 0)) :
    P.stages ϱ ≤ i ↔ 2.1 * maxGramSchmidtNorm (fam P.B) * re (P.d ϱ 0) ≤ 4 ^ i := by
  rw [← sq_le_sq₀ (b := (4 : ℝ) ^ i) (by positivity [maxGramSchmidtNorm_nonneg (fam P.B)]) (by positivity), ← pow_mul,
    mul_comm i, pow_mul, Setup.stages, Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le, ← re_le_re]
  simp only [map_mul, map_pow, re_ofScientific, map_ratCast, h.gsMaxSq_eq, map_natCast, mul_pow]
  norm_num

theorem Accurate.mono {Y} {law : K → PMF (QVec n)} {N N' : ℕ} {I I' : Set ℝ} (h : Accurate Y law I N)
    (le : N' ≤ N) (sub : I' ⊆ I) : Accurate Y law I' N' := by
  intro σ hσ
  obtain rfl | pos := N'.eq_zero_or_pos
  · rw [Subsingleton.elim (fun i : Fin 0 => (law (σ i)).map toSpace) fun i => cosetLaw Y (re (σ i)) 0]; simp
  let τ (i : Fin N) : K := if h : i < N' then σ ⟨i, h⟩ else σ ⟨0, pos⟩
  have mem (i) : re (τ i) ∈ I := by unfold τ; split <;> exact sub (hσ _)
  have first := (PMF.tv_map_le _ _ fun x k => x (Fin.castLE le k)).trans (h τ mem)
  rw [PMF.map_pi_injective _ (Fin.castLE_injective le), PMF.map_pi_injective _ (Fin.castLE_injective le)] at first
  simpa [τ] using first

end QL.P02
