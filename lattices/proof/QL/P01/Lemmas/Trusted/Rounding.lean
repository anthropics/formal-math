/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Round.RankOne
import QL.Text.Alg.Runs.History
public import QL.P01.Major.Weyl

/-! # The trusted statements of Section 19 -/

public section

namespace QL.Part3

open Matrix NumberField Alg

/-- "One computes", from a bound `D` for the dimensions and a bound `T` for the expected number of calls and rounds. -/
private theorem computes {α : Type} {t : Alg SamplingAndCoins α} {P : α → Prop} {D : ℕ} (T : ℕ) (outputs : t.Sure ⊤ P)
    (calls : t.Asks ⊤ (OnInstance D)) (events : t.events gauss ≤ T) : Computes t P :=
  ⟨outputs, ⟨D, calls⟩, T, .of_wp events⟩

/-- PAPER. Proposition 19.3. -/
theorem rounding (k : ℕ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] [Nonempty ι] [Fintype κ]
    [DecidableEq κ] [Enumeration κ] [Enc κ] (S : NLat (EN k) ι) (a : MForm (EN k) ι) (c : ι → EN k)
    (lift : (ι → EN k) →ₗ[EN k] Matrix κ κ (EN k)) (A : Matrix κ κ (EN k)) (ε m : ℝ) (ρ : ℚ) (maj : S.IsMajorized a)
    (data : S.RoundingData lift A ε m) (le : Theta0 (2 ^ k) m * ε * √a.s ≤ ρ) :
    Computes (S.rounding a lift A ρ c) (S.Rounded lift A ρ c) ∧
      (S.rounding a lift A ρ c).Expects gauss sampCalls 0 0 2 := by
  have events : (S.rounding a lift A ρ c).events gauss ≤ 2 * (1 + 1) := NLat.rounding_wp c maj data le 1 1
  have calls : (S.rounding a lift A ρ c).wp (gauss.fn sampCalls) 0 0 ≤ 2 * (0 + 1) :=
    NLat.rounding_wp c maj data le sampCalls 0
  exact ⟨computes (2 * (1 + 1)) (S.rounding_sure a lift A ρ c data.symm data.pos.isSymm)
    (NLat.rounding_onInstance c maj Fintype.card_pos le_rfl) (mod_cast events), .of_wp (by simpa using calls)⟩

attribute [local instance] Space.fι Space.dι Space.eι Space.cι Space.f𝒜 Space.o𝒜 Space.fκ Space.dκ Space.eκ Space.cκ
  Space.full

/-- A common bound for the dimensions of the sampling instances on the pieces. -/
theorem dim_le {𝒜 : Type} [Fintype 𝒜] {κ : 𝒜 → Type} [∀ α, Fintype (κ α)] [∀ α, Nonempty (κ α)] (k : ℕ) (α : 𝒜) :
    0 < Fintype.card (κ α) ∧ 2 ^ k * Fintype.card (κ α) ≤ 2 ^ k * ∑ α, Fintype.card (κ α) :=
  ⟨Fintype.card_pos, Nat.mul_le_mul_left _
    (Finset.single_le_sum (f := fun α => Fintype.card (κ α)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ α))⟩

/-- PAPER. Lemma 19.5. The text `orders` consists of `#𝓑` randomized roundings; together they make at most `2 #𝓑` calls
in expectation if the oracle is Gaussian. -/
theorem orders :
    ∀ k (X : Space k) (α₁ α₂ : X.𝒜) (B : Finset X.𝒜) a ρ m F, α₁ ≤ α₂ → ↑B = Set.Icc α₁ α₂ → X.C.Given a ρ B m →
      F ∈ X.C.ge α₁ →
      (Computes (X.C.orders X.T a ρ B F) fun o => X.M.HasIntegralValues o.1 ∧ o.1 ∈ X.C.ge α₁ ∧ o.2 ∈ X.C.ge α₁ ∧
        o.1 - F - o.2 ∈ X.C.gt α₂ ∧ ∀ v : Place (EN k), NormLe (X.T.map v) (o.2.map v) (2 * ∑ α ∈ B, (ρ α : ℝ))) ∧
      (X.C.orders X.T a ρ B F).Expects gauss sampCalls 0 0 (2 * B.card) := by
  intro k X _ _ B a ρ _ F _ interval given mem
  have := X.valid.nonempty
  have events : (X.C.orders X.T a ρ B F).events gauss ≤ 1 + B.card * (1 + 2 * (1 + 1)) :=
    X.valid.orders_wp X.over given fun _ _ => le_rfl
  have calls : (X.C.orders X.T a ρ B F).wp (gauss.fn sampCalls) 0 0 ≤ 0 + B.card * (0 + 2 * (0 + 1)) :=
    X.valid.orders_wp X.over given (by rintro (_ | _) - <;> simp [sampCalls])
  exact ⟨computes (1 + B.card * (1 + 2 * (1 + 1)))
    ((X.valid.orders_sure X.over interval mem).mono fun o out => by simpa only [X.over _] using out)
    (Filtered.orders_onInstance X.over.totPos.isSymm given.maj fun α _ => dim_le k α) (mod_cast events),
    .of_wp (by simpa [mul_comm] using calls)⟩

/-- PAPER. Corollary 19.6. -/
theorem squareRoot : ∀ k (X : Space k) a ρ m (x : ℚ), X.C.Given a ρ Finset.univ m → 16 * ∑ α, ρ α ≤ x →
      Computes (X.C.sqrtStep X.T a ρ x) fun F => X.M.IsIntegralForm F ∧
        TotLe (((3 / 4 * x : ℚ) : EN k) • X.T) F ∧ TotLe F (((5 / 4 * x : ℚ) : EN k) • X.T) := by
  intro k X a ρ _ x given le
  have := X.valid.nonempty
  have events : (X.C.sqrtStep X.T a ρ x).events gauss ≤ 1 + Fintype.card X.𝒜 * (1 + 2 * (1 + 1)) :=
    X.valid.sqrtStep_wp X.over given fun _ _ => le_rfl
  exact computes (1 + Fintype.card X.𝒜 * (1 + 2 * (1 + 1))) (X.valid.sqrtStep_sure X.over given le)
    (Filtered.sqrtStep_onInstance X.over.totPos.isSymm (fun α => given.maj α (Finset.mem_univ α)) (dim_le k) x)
    (mod_cast events)

/-- PAPER. Proposition 19.7; `cphi N = 2 log Θ₀(N) + 12`. -/
theorem rankOne [Apps] [Pow2Rule] [Pow2Rule.Sound] :
    ∀ (k : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] [Unique ι] (L : LatData (EN k) ι),
      Computes L.rankOne fun c => c = .ofForm c.φ L.T c.s ∧ L.lat.IsIntegralForm c.φ ∧
        TotLe c.φ ((c.s : EN k) • L.T) ∧ c.logBound ≤ 2 * L.lat.deg + cphi (2 ^ k) ∧
        ∀ S : NLat (EN k) ι, S.toHermitianLattice = L.lat → S.IsMajorized c := by
  intro k _ _ _ _ _ _ L
  refine computes (L.seedRounds + (1 + 7 * k)) (fun c out => ?_) L.rankOne_onInstance (mod_cast L.rankOne_events)
  obtain ⟨shape, integral, le, bound⟩ := L.rankOne_sure c out
  exact ⟨shape, integral, le, bound, fun _ same => (L.rankOne_isMajorized same c out).1⟩

end QL.Part3
