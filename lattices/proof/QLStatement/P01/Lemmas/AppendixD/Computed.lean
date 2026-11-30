/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.P01.Lemmas.AppendixC.Bits
public import QLStatement.P01.Slopes
public import QLStatement.P01.Text.Three.Computed
public import QLStatement.P01.Lemmas.Descent.Round

/-! TRUSTED. Appendix D of paper 1: Lemma D.1 on the machine, Lemma D.3 on the text of Lemma 19.5.
Nothing is assumed. -/

public section

namespace QL

open Matrix Shape Square Crypto

/-- Given `x`, the deterministic program `P` executes `t` and writes `y`, within `T` steps and `T` words of memory.
It is told the length of `x` and nothing else. -/
@[expose] def RunsTextIn {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (T : ℕ) (x : α) (t : Alg noInterface β)
    (y : β) :
    Prop := RunsText P x t ∧ DeterministicTime P x T (· = y)

/-- The bit length of a form; its shape is given besides. -/
noncomputable instance {δ k : ℕ} : HasBits (ShapeForm δ (EN k)) := ⟨fun a => bits a.2⟩

namespace Maps

/-- `ϖ` projects `L_ν(ℤ^δ) ⊗ L_ν(ℤ^δ)` onto its intersection with `X`, and preserves the weight spaces. -/
structure Projects {δ : ℕ} {ν : Shape δ} (ϖ : Matrix (SST ν × SST ν) (SST ν × SST ν) ℤ)
    (X : Submodule ℚ (SST ν × SST ν → ℚ)) : Prop where
  into : ∀ x ∈ integerVectors _, ϖ.map Int.cast *ᵥ x ∈ integerVectors _ ⊓ X.restrictScalars ℤ
  onto : ∀ x ∈ integerVectors _ ⊓ X.restrictScalars ℤ, ϖ.map Int.cast *ᵥ x = x
  weights : ∀ σ, ∀ x ∈ wtLat pairWt σ, ϖ.map Int.cast *ᵥ x ∈ wtLat pairWt σ

variable [WeylFacts] [FlagFacts] [DegreeFacts] [Part3.Apps]

/-- Lemma D.1. The input begins with a number that names the part; `β` bounds the bits of `U`, the forms and the vector.
Functions on `𝒜(ν,ν)` and `𝒜_m` are written with the list of their arguments, so these sets are part of the output. -/
structure ComputedBy (P : Prog Empty Empty) (C : ℕ) : Prop where
  /-- (a) -/
  paths : ∀ k δ (U : LatData (EN k) (Fin δ)) (ν : Shape δ) β, 1 ≤ ν.cols → bits U ≤ β →
    let 𝒮 := rootFiltered U (varpi (Path.R (ν := ν) (ν' := ν)) (EN k))
    RunsTextIn P (((1 + ν.cols) ^ δ ^ 2 * β) ^ C) (1, U, ν) (partA k ν) fun α =>
      ⟨α.shape, epsRootSq α, ssMap α.R, compMat α.R, varpiZ Path.R α, 𝒮.lift α, 𝒮.theta α⟩
  /-- (a) (i), (iii) -/
  pathsMean : ∀ δ (ν : Shape δ) (α : Path ν ν),
    (epsRootSq α : ℝ) = epsRoot α ^ 2 ∧ Projects (varpiZ Path.R α) (ssFil ℚ Path.R α)
  /-- (b) (i), and (ii) without `ι_0` -/
  maps : ∀ k δ (U : LatData (EN k) (Fin δ)) g (hg : g ∈ Set.Ioo 0 δ) m β, 1 ≤ m → bits U ≤ β →
    let 𝒮 := filteredAll U Alpha.R (varpi Alpha.R (EN k)) fun α : Alpha hg m => epsNear δ g m α.sh
    let 𝒮' := pieces U hg m (varpi Alpha.R (EN k)) fun α => epsNear δ g m α
    RunsTextIn P (((1 + m) ^ δ ^ 2 * β) ^ C) (2, U, g, m) (partB k hg m)
      (fun α => ⟨α.nu, epsNear δ g m α.sh ^ 2, ssMap α.R, compMat α.R, varpiZ Alpha.R α, 𝒮.lift α, 𝒮.theta α⟩,
        fun α => epsNear δ g m α.sh, fun α => ⟨𝒮'.lift α, 𝒮'.theta α, 𝒮'.compMat α⟩, projLowMat hg m)
  /-- (b) (i), the projections -/
  mapsMean : ∀ δ g (hg : g ∈ Set.Ioo 0 δ) m (α : Alpha hg m), Projects (varpiZ Alpha.R α) (ssFil ℚ Alpha.R α)
  /-- (b) for `m = 2 j`: `ι_0` of (ii), and (iii) -/
  even : ∀ k δ (U : LatData (EN k) (Fin δ)) g (hg : g ∈ Set.Ioo 0 δ) j β, 1 ≤ j → bits U ≤ β →
    RunsTextIn P (((1 + 2 * j) ^ δ ^ 2 * β) ^ C) (3, U, g, j) (partEven U hg j)
      (iota0 (EN k) δ g j, (calculus U hg j).psi₀)
  /-- (c), first part -/
  products : ∀ k δ (U : LatData (EN k) (Fin δ)) (F : List (ShapeForm δ (EN k))) β,
    1 ≤ cols (F.map (·.1)).sum → bits (U, F) ≤ β →
    RunsTextIn P (((1 + cols (F.map (·.1)).sum) ^ δ ^ 2 * β) ^ C) (4, U, F) (factorsText F) (formProd F)
  /-- (c), second part -/
  powers : ∀ k δ (U : LatData (EN k) (Fin δ)) (G : Matrix (Fin δ) (Fin δ) (EN k)) (ν : Shape δ) β,
    1 ≤ ν.cols → bits (U, G) ≤ β →
    RunsTextIn P (((1 + ν.cols) ^ δ ^ 2 * β) ^ C) (5, (U, G), ν) (powersText ν G) (ssForm ν G)
  /-- (d), for `W = U ∩ S` of rank `g` -/
  submodule : ∀ k δ (U : LatData (EN k) (Fin δ)) (S : Submodule (EN k) (Fin δ → EN k)) g (hg : g ≤ δ) m
    (y : SST (m • ω δ g) → EN k) β, 0 < g → 1 ≤ m → moduleRank (U.lat.intersection S) = g → y ≠ 0 →
    yM _ _ *ᵥ y ∈
      Submodule.span (EN k) (wordMod (m • ω δ g).len fun _ => U.lat.intersection S : Set (Tab (m • ω δ g) → EN k)) →
    bits (U, y) ≤ β →
    RunsTextIn P (((1 + m) ^ δ ^ 2 * β) ^ C) (6, U, y) (submoduleText U hg y) (U.written S)

end Maps

/-! ## Lemma D.3 -/

namespace Part3

attribute [local instance] Space.fι Space.dι Space.eι Space.cι Space.f𝒜 Space.o𝒜 Space.fκ Space.dκ Space.eκ Space.cκ

section
variable {k : ℕ} (X : Space k) (a : ∀ α, MForm (EN k) (X.κ α)) (ρ : X.𝒜 → ℚ) (B : Finset X.𝒜)
  (F : Matrix X.ι X.ι (EN k))

/-- The states of the loop in Lemma 19.5: the `χ_α` and the partial sums of `F` and `F_e`. -/
abbrev Space.State : Type := (∀ α, X.κ α → EN k) × Matrix X.ι X.ι (EN k) × Matrix X.ι X.ι (EN k)

/-- The center `c_α / 2` that the round at `α` forms in the state `s`. -/
@[expose] noncomputable def Space.halfCenter (α : X.𝒜) (s : X.State) : X.κ α → EN k :=
  (2⁻¹ : EN k) • X.C.comp α (F - s.2.1)

/-- The round at `α`. Beside it the bits of its center, of its `χ_α` and of the new partial sums are added up. -/
@[expose] noncomputable def Space.countedStep (α : X.𝒜) (p : X.State × ℕ) : Alg SamplingAndCoins (X.State × ℕ) := do
  let s ← X.C.roundStep X.T a ρ F α p.1
  return (s, p.2 + bits (s.1 α, X.halfCenter F α p.1, s.2))

/-- For every sampling oracle, after the rounds at the members of any initial segment `u` of `ℬ`: the `χ_α`, centers and
partial sums of these rounds, with the center of the next round, have at most `x^c` bits in total. -/
@[expose] def Space.ShortRecords (c : ℕ) : Prop :=
  ∀ u v, B.sort (· ≤ ·) = u ++ v → (Alg.forEach u (0, 0) (X.countedStep a ρ F)).Sure ⊤ fun p =>
    p.2 + (v.head?.elim 0 fun α => bits (X.halfCenter F α p.1)) ≤
      bits (F, X.T, fun α : B => (X.C.compMat α, X.C.lift α, X.C.theta α, (X.C.L α).data, ρ α)) ^ c

end

/-- Lemma D.3, in the situation of Lemma 19.5. -/
@[expose] def RoundBits (c : ℕ) : Prop :=
  ∀ k (X : Space k) (α₁ α₂ : X.𝒜) (B : Finset X.𝒜) a ρ m F, α₁ ≤ α₂ → ↑B = Set.Icc α₁ α₂ → X.C.Given a ρ B m →
    F ∈ X.C.ge α₁ → X.ShortRecords a ρ B F c

end Part3

end QL
