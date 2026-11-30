/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Reduce
public import QLStatement.P01.Text.Three.Maps
public import QLStatement.P01.Text.Three.Tests
public import QLStatement.Base.Math.Blocks

/-! TRUSTED. The algorithms of Section 19 and of Proposition 21.14 of paper 1 as texts. -/

public section

namespace QL

/-! ## Randomized rounding (Proposition 19.3) -/

section

open Matrix NumberField Module Alg

variable {ι κ : Type} [Fintype ι]

namespace NLat

variable {k : ℕ} [DecidableEq ι]

variable [Enumeration ι] [QCoord (EN k)]

/-- The sampling instance of Lemma 19.2 for `S = 2⁶ N G` and `ε = 1/4` (proof of Proposition 19.3). -/
@[expose] noncomputable def roundInst (S : NLat (EN k) ι) (a : MForm (EN k) ι) (c : ι → EN k) : SamplingInstance :=
  S.inst a.φ ((2 ^ 6 * 2 ^ k : EN k) • a.G) c false

variable [Enc ι] [Fintype κ] [DecidableEq κ] [Enumeration κ] [Enc κ] (S : NLat (EN k) ι) (a : MForm (EN k) ι)
  (lift : (ι → EN k) →ₗ[EN k] Matrix κ κ (EN k))
  (A : Matrix κ κ (EN k)) (ρ : ℚ) (c : ι → EN k)

/-- One call of a randomized rounding, on the instance `p`, and the test of its answer. -/
@[expose] noncomputable def roundingTry (p : Test.Based k ι) : Alg SamplingAndCoins (Option (ι → EN k)) := do
  let y ← sample p.1
  let χ ← Test.functionalOn p.2 y
  Alg.step [19, 3, 2] (if ← Test.absLe₁ (lift (χ - c)) ((ρ : EN k) • A) then some χ else none)

/-- Proposition 19.3: a randomized rounding calls the sampling oracle until the answer passes the test. The instance is
the same for all calls (proof of D.4, Step 2). -/
@[expose] noncomputable def rounding : Alg SamplingAndCoins (ι → EN k) := do
  retry (roundingTry lift A ρ c (← Test.instText S.toHermitianLattice a.φ ((2 ^ 6 * 2 ^ k : EN k) • a.G) c false))

end NLat

end

/-! ## Rounding along a filtration; the square-root step (Lemma 19.5, Corollary 19.6) -/

section

open Matrix NumberField Alg

section

variable {E : Type} [Field E] [CharZero E] {ι : Type} [Fintype ι]

namespace Filtered

variable {𝒜 : Type} [Fintype 𝒜] [LinearOrder 𝒜] {κ : 𝒜 → Type} [∀ α, Fintype (κ α)]
  (C : Filtered E ι 𝒜 κ)

/-- Lemma 19.5, proof: the center `c_α = [F* - ∑_{α' < α} ϑ_{α'}(χ_{α'})]_α`, where `α'` runs through `B`; it reads `χ`
below `α` only. -/
@[expose] noncomputable def center (B : Finset 𝒜) (F : Matrix ι ι E) (χ : ∀ α, κ α → E) (α : 𝒜) : κ α → E :=
  C.comp α (F - ∑ β ∈ B with β < α, C.theta β (χ β))

/-- Lemma 19.5, proof: `F = ∑ ϑ_α(χ_α)`. -/
@[expose] def rounded (B : Finset 𝒜) (χ : ∀ α, κ α → E) : Matrix ι ι E := ∑ α ∈ B, C.theta α (χ α)

/-- Lemma 19.5, proof: the map `u ↦ (ι_α(u)).dilation` to which Proposition 19.3 is applied. -/
@[expose] def hatLift (α : 𝒜) : (κ α → E) →ₗ[E] Matrix (ι ⊕ ι) (ι ⊕ ι) E where
  toFun u := (C.lift α u).dilation
  map_add' u w := by simp [dilation, fromBlocks_add]
  map_smul' a u := by simp [dilation, fromBlocks_smul]

end Filtered

end

namespace Filtered

variable {k : ℕ} [QCoord (EN k)] {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] {𝒜 : Type} [Fintype 𝒜]
  [LinearOrder 𝒜] {κ : 𝒜 → Type} [∀ α, Fintype (κ α)] [∀ α, DecidableEq (κ α)] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)]
  (C : Filtered (EN k) ι 𝒜 κ)
  (T : Matrix ι ι (EN k)) (a : ∀ α, MForm (EN k) (κ α)) (ρ : 𝒜 → ℚ) (B : Finset 𝒜) (F : Matrix ι ι (EN k))

/-- Proof of Lemma 19.5: `c_α`, then `χ_α` by the randomized rounding of `c_α / 2`, and the terms `ϑ_α(χ_α)` of `F` and
`ι_α(2 χ_α - c_α)` of `F_e`. The state consists of the functionals and the partial sums of `F` and `F_e`. -/
@[expose] noncomputable def roundStep (α : 𝒜) (s : (∀ α, κ α → EN k) × Matrix ι ι (EN k) × Matrix ι ι (EN k)) :
    Alg SamplingAndCoins ((∀ α, κ α → EN k) × Matrix ι ι (EN k) × Matrix ι ι (EN k)) := do
  let c ← Alg.step [19, 5, 1] (C.comp α (F - s.2.1))
  let χ ← (C.L α).rounding (a α) (C.hatLift α) (fromBlocks T 0 0 T) (ρ α) ((2⁻¹ : EN k) • c)
  let sums ← Alg.step [19, 5, 2] (s.2.1 + C.theta α χ, s.2.2 + C.lift α ((2 : EN k) • χ - c))
  return (Function.update s.1 α χ, sums)

/-- Lemma 19.5: the functionals `χ_α` for `α ∈ B`, in increasing order, `F` and `F_e`. -/
@[expose] noncomputable def roundAlong :
    Alg SamplingAndCoins ((∀ α, κ α → EN k) × Matrix ι ι (EN k) × Matrix ι ι (EN k)) :=
  forEach (B.sort (· ≤ ·)) (0, 0, 0) (C.roundStep T a ρ F)

/-- Lemma 19.5: the forms `F` and `F_e`. -/
@[expose] noncomputable def orders : Alg SamplingAndCoins (Matrix ι ι (EN k) × Matrix ι ι (EN k)) := do
  return (← C.roundAlong T a ρ B F).2

/-- Corollary 19.6: the square-root step. -/
@[expose] noncomputable def sqrtStep (X : ℚ) : Alg SamplingAndCoins (Matrix ι ι (EN k)) := do
  let o ← C.orders T a ρ Finset.univ (((X / 2 : ℚ) : EN k) • T)
  Alg.step [19, 6, 1] (o.1 + o.1ᵀ)

end Filtered

end

/-! ## Lattices of rank one (Proposition 19.7) -/

section

open Matrix NumberField Module Alg

section Steps

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι]

section Entry

omit [Fintype ι] [DecidableEq ι]

theorem eq_diagonal_unique [DecidableEq ι] (G : Matrix ι ι ℝ) : G = diagonal fun _ => G default default := by
  ext i j
  simp [Subsingleton.elim i default, Subsingleton.elim j default]

/-- A `1 × 1` matrix is positive definite iff its entry is positive. -/
theorem posDef_unique {G : Matrix ι ι ℝ} : G.PosDef ↔ 0 < G default default := by
  classical
  exact ⟨fun h => h.diag_pos, fun h => eq_diagonal_unique G ▸ posDef_diagonal_iff.2 fun _ => h⟩

end Entry

namespace LatData

variable [SphereFacts] (L : LatData E ι)

/-- The tensor power `L^{⊗ n}` of a lattice `L = (𝔞 e, w)` of rank one, in the coordinate `e^{⊗ n}`: the ideal `𝔞^n`
with the metric `w^n`. -/
@[expose] noncomputable def tpow (n : ℕ) : LatData E ι where
  ideal i := L.ideal i ^ n
  ne i := pow_ne_zero n (L.ne i)
  T := L.T.map (· ^ n)
  pos v := posDef_unique.2 <| by simpa using pow_pos (posDef_unique.1 (L.pos v)) n

/-- Proposition 19.7, Step 2: the filtered space of forms on `L` with the single lattice `M = L ⊗ L`, where the norming
sets are the unit spheres, `ι = ϑ / 2` is the identity, `ε = 1`, and `Z_v` consists of one unit vector. -/
@[expose] noncomputable def square (M : LatData E ι) : Filtered E ι Unit fun _ => ι where
  symm := false
  L _ := .sphere M
  lift _ := { toFun u := of fun i _ => u i, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  theta _ := (2 : E) • { toFun u := of fun i _ => u i, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  compMat _ := of fun _ _ => 1
  ε _ := 1
  Z _ v := {fun i => (((v (L.T i i))⁻¹ : ℝ) : ℂ)}

end LatData

end Steps

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι]

namespace LatData

variable (L : LatData (EN k) ι)

variable [DegreeFacts] [Part3.Apps] [Pow2Rule]

open scoped Part3.Apps in
/-- `s₀ ≃ N 2^(N + 1) exp(2 deg L^(0))`, from `r = exp(-2N deg L) = exp(-2 deg L^(0))`. -/
@[expose] noncomputable def seedOf (N : ℕ) (r : ℚ) : ℚ := simeq (N * 2 ^ (N + 1) / r : ℚ)

variable [Unique ι] [Enc ι] [SphereFacts]

/-- Step 2 in the proof of Proposition 19.7: from `(L^(i), φ_i, s_i)` to `(L^(i+1), φ_(i+1), s_(i+1))`, where
`L^(i) = L^(⊗ 2^(J - i))` and `J = k`. -/
@[expose] noncomputable def rankOneStep (i : ℕ) (p : LatData (EN k) ι × Matrix ι ι (EN k) × ℚ) :
    Alg SamplingAndCoins (LatData (EN k) ι × Matrix ι ι (EN k) × ℚ) := do
  let L' ← Alg.step [19, 7, 3, 1] (L.tpow (2 ^ (k - (i + 1))))
  let ρ ← Alg.step [19, 7, 3] (rootErr (2 ^ k) p.2.2)
  let F ← (L'.square p.1).sqrtStep L'.T (fun _ => .ofForm p.2.1 p.1.T p.2.2) (fun _ => ρ) (16 * ρ)
  return (L', ← Alg.step [19, 7, 4] (F, 20 * ρ))

/-- Proposition 19.7: the algorithm; it returns `(φ, s h, s)`. In Step 1, `e` is the HNF basis of the dual of `L^(0)`,
`ψ` is the first vector of the basis that the LLL algorithm makes of it, and `r` is the number of Lemma C.4 (c) for the
given pseudo-basis of `L`. -/
@[expose] noncomputable def rankOne : Alg SamplingAndCoins (MForm (EN k) ι) := do
  let L₀ ← Alg.step [19, 7, 1, 1] (L.tpow (2 ^ k))
  let e ← Alg.step [19, 7, 1, 2] (zb (dualModule L₀.lat.carrierModule))
  let B ← lllText (trGram L₀.T⁻¹ e)
  let ψ ← Alg.step [19, 7, 1, 3] ((List.ofFn fun i => ∑ j, B i j • e j).headD 0)
  let r ← Alg.step [103, 4, 3, 7] (normDet L.T L.ideal fun i => Pi.single i 1)
  let p₀ ← Alg.step [19, 7, 2] (vecMulVec ψ ψ, seedOf (2 ^ k) r)
  let p ← forEach (List.range k) (L₀, p₀) L.rankOneStep
  return .ofForm p.2.1 L.T p.2.2

end LatData

end

/-! ## The square-root step on L_ν (Proposition 21.14) -/

namespace Square

open Matrix NumberField Real Alg Maps

variable {δ : ℕ} {ν : Shape δ}

/-- The square of `ε_α`, a rational number. -/
@[expose] noncomputable def epsRootSq (α : Path ν ν) : ℚ := dimV α.shape ^ 2 / dimV ν * ν.pathNorm α.tab

variable [WeylFacts] [FlagFacts] [DegreeFacts] [Part3.Apps] [Pow2Rule] {k : ℕ} (U : LatData (EN k) (Fin δ))
  (ν : Shape δ)
  (c : ∀ α : Path ν ν, MForm (EN k) (SST α.shape))

/-- Proposition 21.14, Step 1 of the proof: the square-root step on `L_ν`. Marks that begin with 103 or 104 stand for
Appendix C or D; the numbers `ε_α²` belong to Lemma D.1 (a), as in `Maps.partA`. -/
@[expose] noncomputable def root : Alg SamplingAndCoins (MForm (EN k) (SST ν)) := do
  let d ← rootText U ν
  let e ← Alg.step [104, 1, 1, 7] epsRootSq
  let ρ ← Alg.step [21, 14, 1] fun α => nearRho (2 ^ k) (mRoot δ ν.cols) (e α) (c α).s
  let X ← Alg.step [21, 14, 2] (nearX (∑ α, ρ α))
  let F ← d.1.sqrtStep d.2 c ρ X
  Alg.step [21, 14, 3] (.ofForm F d.2 (5 / 4 * X * Fintype.card (SST ν)))

end Square

end QL
