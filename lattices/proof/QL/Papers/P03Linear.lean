/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Letters
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
import QL.P03.Linear.BetterFrom
import QL.P03.Linear.Text
import QL.P03.Side.Better

/-! # Paper 3: the statements of `PaperDefs` on reductions linear in the number of gates -/

public section

namespace QL.P03

open QL.Common

private theorem isLinearInGates_eq (𝒢 : GateSet) :
    @IsLinearInGates 𝒢 = @QuasiLinearReduction 𝒢.Gate _ _ _ := rfl

private theorem improvesSIVP_eq (𝒢 : GateSet) : ImprovesSIVP 𝒢 = Improves (QuasiLinearReduction 𝒢.Gate) := by
  unfold ImprovesSIVP
  rw [isLinearInGates_eq]
  rfl

theorem theorem_21_2 : Theorem_21_2 := by
  intro 𝒢 standard
  obtain ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  rw [improvesSIVP_eq]
  exact better

theorem corollary_21_3_detailed : Corollary_21_3_detailed := by
  intro 𝒢 standard
  obtain ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  rw [improvesSIVP_eq, isLinearInGates_eq]
  intro K c θ n₀ r dom ranks svp sivp gap hK hc hθ hr h
  have one := betterFrom (G := 𝒢.Gate) K c θ n₀ r hK hc hθ hr
  have all := betterFromAll (G := 𝒢.Gate) K c θ n₀ hK hc hθ
  obtain ⟨lt, red | red | red | red⟩ | ⟨lt, red | red⟩ := h
  exacts [one (.inl ⟨lt, red⟩), one (.inr (.inl ⟨lt, red⟩)), all (.inl ⟨lt, red⟩), all (.inr (.inl ⟨lt, red⟩)),
    one (.inr (.inr ⟨lt, red⟩)), all (.inr (.inr ⟨lt, red⟩))]

section
variable {𝒢 : GateSet} {ι : Type} [Enc ι] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
  [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] {dom dom' : ι → Prop}
  {P : ∀ i, Search (I i) (O i)} {P' P'' : ∀ i, Search (I' i) (O' i)}

/-- A reduction to `P'` is one to a harder problem. -/
private theorem IsLinearInGates.harder (h : IsLinearInGates 𝒢 dom P P') (sub : ∀ i, dom i → (P' i).Sub (P'' i)) :
    IsLinearInGates 𝒢 dom P P'' :=
  have ⟨M, d, reduces⟩ := h
  ⟨M, d, fun i b V hi short ⟨unitary, solver⟩ =>
    reduces i b V hi short ⟨unitary, SolvesUpTo.mono solver (sub i hi) le_rfl⟩⟩

@[inherit_doc IsLinearInGates.harder]
private theorem IsBlackBox.harder (h : IsBlackBox 𝒢 dom P P') (less : ∀ i, dom' i → dom i)
    (sub : ∀ i, dom' i → (P' i).Sub (P'' i)) (total : ∀ i, dom' i → (P'' i).Total) : IsBlackBox 𝒢 dom' P P'' :=
  h.imp (.imp fun _ => .imp fun _ calls i x V hi hx solver =>
      calls i x V (less i hi) hx (SolvesUpTo.mono solver (sub i hi) le_rfl))
    (.imp fun _ reduces i hi => ⟨(total i hi).exists_orc, fun 𝒪 solves => (reduces i (less i hi)).2 𝒪 fun x hx =>
      (solves x (sub i hi x hx).1).trans ((sub i hi).wins_le hx _)⟩)

private theorem IsBlackBox.blackBox (h : IsBlackBox 𝒢 dom P P') : BlackBox 𝒢.Gate dom P P' :=
  h.imp_left (.imp fun _ => .imp fun _ calls i x V hi hx solver => ⟨_, calls i x V hi hx solver⟩)

/-- More ranks. -/
private theorem sub_all {J : ℕ → Type} {Y : ∀ r, J r → Type} {A : ∀ r, Search (J r) (Y r)} {R R' : ℕ → Prop}
    (le : ∀ r, R r → R' r) : (Search.all R A).Sub (.all R' A) := fun _ hx => ⟨⟨le _ hx.1, hx.2⟩, fun _ => id⟩

end

theorem corollary_21_3 : Corollary_21_3 := by
  intro 𝒢 standard K c θ n₀ R dom svp sivp gap hK hc hθ hR h
  obtain ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  rw [improvesSIVP_eq]
  refine betterFromAll (G := 𝒢.Gate) K c θ n₀ hK hc hθ ?_
  rw [← isLinearInGates_eq]
  obtain ⟨lt, red | red⟩ | ⟨lt, red⟩ := h
  exacts [.inl ⟨lt, red.harder fun i hi => sub_all (hR i · hi)⟩,
    .inr (.inl ⟨lt, red.harder fun i hi => sub_all (hR i · hi)⟩),
    .inr (.inr ⟨lt, red.harder fun i hi => sub_all (hR i · hi)⟩)]

theorem reduction_in_the_same_rank : Reduction_in_the_same_rank := by
  intro 𝒢 standard c n₀ dom gap h
  have dom_eq : dom = InBetter 1 c n₀ := by
    ext i
    simp [dom, InBetter]
  rw [isLinearInGates_eq, dom_eq] at h
  exact quasiPolynomial_of_sameRank standard h

theorem abstract_exponents_detailed : Abstract_exponents_detailed := by
  intro 𝒢 standard a c θ d n₀ r dom ranks svp sivp hr h
  obtain ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  refine exponentsStay_blackBox (G := 𝒢.Gate) a c θ d n₀ ?_
  obtain ⟨lt, red | red⟩ | ⟨lt, red | red⟩ := h
  exacts [.inl ⟨r, hr, .inl ⟨lt, red.blackBox⟩⟩, .inr (.inl ⟨lt, red.blackBox⟩), .inl ⟨r, hr, .inr ⟨lt, red.blackBox⟩⟩,
    .inr (.inr ⟨lt, red.blackBox⟩)]

theorem abstract_exponents : Abstract_exponents := by
  intro 𝒢 standard a c θ d n₀ R dom hR h
  obtain ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  have less i (hi : InFactors (max c 0) (max n₀ 1) i) := hi.mono
  refine exponentsStay_blackBox (G := 𝒢.Gate) a (max c 0) θ d (max n₀ 1) (.inr (h.imp (.imp_right fun red => ?_)
    (.imp_right fun red => ?_)))
  · exact (red.harder (fun i hi => (less i hi).1) (fun i hi => sub_all (hR i · (less i hi).1)) fun i hi =>
      Search.total_all fun _ _ => total_SIVP (less i hi).2).blackBox
  · exact (red.harder (fun i hi => (less i hi).1) (fun i hi => sub_all (hR i · (less i hi).1)) fun i hi =>
      Search.total_all fun _ rank => total_SVP rank.1 (less i hi).2).blackBox

theorem abstract_exponents_linearInGates : Abstract_exponents_linearInGates := by
  intro 𝒢 standard a c θ d n₀ r dom ranks svp sivp hr h
  obtain ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  rw [isLinearInGates_eq] at h
  refine exponentsStay (G := 𝒢.Gate) a c θ d n₀ ?_
  obtain ⟨lt, red | red⟩ | ⟨lt, red | red⟩ := h
  exacts [.inl ⟨r, hr, .inl ⟨lt, red⟩⟩, .inr (.inl ⟨lt, red⟩), .inl ⟨r, hr, .inr ⟨lt, red⟩⟩, .inr (.inr ⟨lt, red⟩)]

theorem factor_cannot_be_lowered : Factor_cannot_be_lowered := by
  intro 𝒢 standard K hK θ hθ C dom h
  rw [isLinearInGates_eq] at h
  exact (quasiPolynomial_of_move standard hK hθ h).2

/-! ## Such reductions exist on the boundary of the ranges (after Corollary 21.3) -/

open Real

variable {𝒢 : GateSet} (standard : 𝒢.Standard)
include standard

private theorem boundary_over : Boundary (IsLinearInGates 𝒢) := by
  obtain ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  rw [isLinearInGates_eq]
  exact boundary

/-- Theorem 4.7 has `θ = 2` and `K = 1`. -/
theorem exists_linearInGates_svp : ∃ (c : ℝ) (n₀ : ℕ), 1 ≤ c ∧
    IsLinearInGates 𝒢 (fun i : ℕ × ℕ => n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ (1 : ℝ) * i.1)
      (fun i => SVP i.1 (i.1 ^ c * (2 ^ i.2) ^ (2 : ℝ))) fun i => SIVP i.1 (2 ^ i.2) := (boundary_over standard).svp

/-- Corollary 18.9 has `θ = 1/2` and `K = 1`. -/
theorem exists_linearInGates_sivp : ∃ (c : ℝ) (n₀ : ℕ), 1 ≤ c ∧
    IsLinearInGates 𝒢 (fun i : ℕ × ℕ => n₀ ≤ i.1 ∧ c * logb 2 i.1 ≤ i.2 ∧ i.2 ≤ (1 : ℝ) * i.1)
      (fun i => SIVP i.1 (i.1 ^ c * (2 ^ i.2) ^ (1 / 2 : ℝ))) fun i => SVP (i.1 + 1) (2 ^ i.2) :=
  (boundary_over standard).sivp

/-- Proposition 20.4 has `1 + ε` in place of `θ < 1`. -/
theorem exists_linearInGates_move {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) : ∃ C : ℕ, IsLinearInGates 𝒢
    (fun i : ℕ × ℕ × ℕ =>
      C ≤ i.1 ∧ C * logb 2 i.1 ≤ i.2.1 ∧ i.2.1 ≤ (i.1 + 1) / 2 ∧ i.1 / K ≤ i.2.2 ∧ i.2.2 ≤ K * i.1)
    (fun i => SIVP i.2.2 (2 ^ ((1 + ε) * (i.2.2 / i.1) * i.2.1))) fun i => SIVP i.1 (2 ^ i.2.1) :=
  (boundary_over standard).move K ε hK hε

/-- The hypothesis of Theorem 21.2 holds with `ε = 0`. -/
theorem improvesSIVP_zero {c : ℝ} (hc : 1 ≤ c) : ImprovesSIVP 𝒢 0 c := by
  obtain ⟨_, fits⟩ := standard.exists_kit
  have := fits.turning
  rw [improvesSIVP_eq]
  exact improves_zero hc

end QL.P03
