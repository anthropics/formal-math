/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Conjectures.Gap
import QL.P01.Conjectures.Genus
public import QL.P01.Conjectures.Search
import QL.P01.Claims.Sharp
import QL.P01.SharpEnds.Close
import QL.Close.Words.Shapes
import QL.Machine.Runs.Halting

/-! # Section 31.4: the conjectures imply the two lower bounds, and quasi-polynomial algorithms refute them -/

public section

namespace QL.Iso

open Crypto Filter Real QL.Sharp

variable {P : Prog Empty Empty} {e κ r : ℕ} {t t' : ℝ}

/-! ## More time -/

private theorem Searches.mono {Q : Matrix (Fin r) (Fin r) ℚ} (h : Searches P κ Q t) (le : t ≤ t') :
    Searches P κ Q t' := fun Q' input same given => (h Q' input same given).imp fun _ => (·.mono le le fun _ => id)

private theorem Distinguishes.mono {Q : Fin 2 → Matrix (Fin r) (Fin r) ℚ} (h : Distinguishes P κ Q t) (le : t ≤ t') :
    Distinguishes P κ Q t' := fun Q' input b same given =>
  (h Q' input b same given).imp fun _ => (·.mono le le fun _ => id)

/-- With probability at least `2/3` the word that is returned `Says` a `good` output. -/
private theorem within_of_solves [Lagrange.Program] {books} {K α β : Type} [Enc K] [Enc α] [Enc β] {key : K}
    {x : α} {u N ok} {good : β → Prop} (h : Five.Solves P books key x u N N (1 / 3) ok good) {input}
    (given : Gives κ input x) : ∃ m, Within P [κ] input (N (64 * κ)) (N (64 * κ)) fun p : (BitVec m → Prop) → ℝ =>
      2 / 3 ≤ p fun y => ∃ z, good z ∧ Says y z :=
  Program.ReturnsWithin.within ((h κ input given).2.mono le_rfl le_rfl fun _ both =>
    le_of_eq_of_le (by norm_num) both.2)

theorem SearchesBy.searches [Lagrange.Program] {books u N} {Q : Matrix (Fin r) (Fin r) ℚ}
    (h : SearchesBy P books Q u N) (κ) : Searches P κ Q (N (64 * κ)) :=
  fun Q' _ same => within_of_solves (h Q' same)

/-! ## The conjectures imply the bounds -/

section
variable {n : ℕ → ℕ} {f : ℕ → ℝ}

theorem IsLinear.exists_le (h : IsLinear f) (mono : StrictMono n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, (2 : ℝ) ^ (c * n i) ≤ 2 ^ f (n i) := by
  obtain ⟨c, c_pos, bound⟩ := h.2.symm.isBigO.exists_pos
  refine ⟨c⁻¹, inv_pos.2 c_pos, (mono.tendsto_atTop.eventually bound.bound).mono fun i le => ?_⟩
  rw [norm_natCast, norm_of_nonneg (h.1 _)] at le
  exact rpow_le_rpow_of_exponent_le one_le_two ((inv_mul_le_iff₀ c_pos).2 le)

theorem Conjecture72.distinguishBound {R} (h : Conjecture72 R) : DistinguishBound R := by
  intro n Q family same
  obtain ⟨f, linear, a, hard⟩ :=
    h n Q family fun i => (invariantsAreGenus _ _ _ ((family 0).posDef i) ((family 1).posDef i)).2 (same i)
  obtain ⟨c, c_pos, le⟩ := linear.exists_le (family 0).mono
  refine ⟨c, c_pos, a, fun P fast => hard P ?_⟩
  filter_upwards [fast, le] with i fast le κ hκ using (fast κ hκ).mono le

theorem Conjecture73.searchBound {R} (h : Conjecture73 R) : SearchBound R := by
  intro n Q family
  obtain ⟨f, linear, a, hard⟩ := h n Q family
  obtain ⟨c, c_pos, le⟩ := linear.exists_le family.mono
  refine ⟨c, c_pos, a, fun P fast => hard P ?_⟩
  filter_upwards [fast, le] with i fast le κ hκ using (fast κ hκ).mono le

end

/-! ## Bounds that are less than `2^(cn)` -/

/-- On inputs of polynomially many words, both bounds are less than `2^(cn)` for all large `n`. -/
private theorem eventually_le (C a : ℕ) {c : ℝ} (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ κ ≤ n ^ a,
    T C n n (64 * κ) + 2 ^ logb 2 (2 * n) ^ C * (64 * κ : ℕ) ^ C ≤ 2 ^ (c * n) ∧ T C n n (64 * κ) ≤ 2 ^ (c * n) := by
  filter_upwards [eventually_lt_two_rpow C (1 + a) hc, eventually_ge_atTop 64] with n lt large κ hκ
  have sum := (lt (64 * κ) (by rw [pow_add, pow_one]; gcongr)).le
  exact ⟨sum, (le_add_of_nonneg_right (by positivity)).trans sum⟩

/-- One program serves all families in `𝒞`, all `c` and all `a`. -/
private theorem eventually_searches {C} {𝒞 : ∀ r, Matrix (Fin r) (Fin r) ℚ → Prop}
    (h : ∀ n κ Q, 1 ≤ n → 𝒞 n Q → Searches P κ Q (T C n n (64 * κ))) (n : ℕ → ℕ)
    (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ) (mono : StrictMono n) (mem : ∀ i, 𝒞 (n i) (Q i)) (c : ℝ) (hc : 0 < c)
    (a : ℕ) : ∀ᶠ i in atTop, ∀ κ ≤ n i ^ a, Searches P κ (Q i) (2 ^ (c * n i)) := by
  filter_upwards [mono.tendsto_atTop.eventually (eventually_le C a hc), mono.tendsto_atTop.eventually_ge_atTop 1]
    with i le pos κ hκ using (h _ κ _ pos (mem i)).mono (le κ hκ).2

/-- One program serves all sequences of pairs, all `c` and all `a`. -/
theorem TellsScalePairs.eventually_distinguishes [Lagrange.Program] {C} (h : TellsScalePairs P C) (m : ℕ → ℕ)
    (S : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ) (g : ℕ → ℕ) (mono : StrictMono m) (hS : ∀ i, (S i).PosDef)
    (hg : ∀ i, 2 ≤ g i) (c : ℝ) (hc : 0 < c) (a : ℕ) : ∀ᶠ i in atTop, ∀ κ ≤ (m i + m i) ^ a,
      Distinguishes P κ (scalePair (S i) (g i)) (2 ^ (c * (m i + m i : ℕ))) := by
  filter_upwards [(mono.add mono).tendsto_atTop.eventually (eventually_le C a hc),
    mono.tendsto_atTop.eventually_ge_atTop 1] with i le pos κ hκ Q' input b same given
  refine (within_of_solves (h.choose_spec _ _ _ Q' b pos (hS i) (hg i) same) given).imp fun _ within => ?_
  simpa using within.mono (le κ hκ).2 (le κ hκ).2 fun _ => id

/-! ## Both bounds fail -/

variable {C : ℕ}

theorem SearchesRotations.eventually [Lagrange.Program] (h : SearchesRotations P C) (n : ℕ → ℕ)
    (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ) (mono : StrictMono n) (mem : ∀ i, Isometric (Q i) 1) (c : ℝ)
    (hc : 0 < c) (a : ℕ) : ∀ᶠ i in atTop, ∀ κ ≤ n i ^ a, Searches P κ (Q i) (2 ^ (c * n i)) :=
  eventually_searches (𝒞 := fun _ Q => Isometric Q 1) (fun n κ Q hn mem => (h.choose_spec n Q hn mem).searches κ) n Q
    mono mem c hc a

theorem SearchesBarnesWall.eventually (h : SearchesBarnesWall P C) (n : ℕ → ℕ)
    (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ) (mono : StrictMono n) (mem : ∀ i, IsScaledBarnesWall (Q i)) (c : ℝ)
    (hc : 0 < c) (a : ℕ) : ∀ᶠ i in atTop, ∀ κ ≤ n i ^ a, Searches P κ (Q i) (2 ^ (c * n i)) :=
  eventually_searches (𝒞 := fun _ => IsScaledBarnesWall) (fun _ κ _ _ mem => h.searches mem κ) n Q mono mem c hc a

theorem SearchesRotations.fails [Lagrange.Program] (h : SearchesRotations P C) :
    SearchBoundFails (fun _ Q => Isometric Q 1) (1 / 2) :=
  ⟨fun n Q mono mem c hc ⟨a, hard⟩ => hard P (h.eventually n Q mono mem c hc a), fun _ _ => formGap_rotation⟩

theorem SearchesBarnesWall.fails (h : SearchesBarnesWall P C) :
    SearchBoundFails (fun _ => IsScaledBarnesWall) (1 / 4) :=
  ⟨fun n Q mono mem c hc ⟨a, hard⟩ => hard P (h.eventually n Q mono mem c hc a), fun _ _ _ => formGap_barnesWall⟩

theorem searchesRandomCodes [Lagrange.Program] (h : ∃ books, ∀ n (Q : Matrix (Fin n) (Fin n) ℚ), 1 ≤ n → IsHalfCode Q →
    SearchesBy P books Q (searchByLip Q) fun β => T C n n β + 2 ^ logb 2 (2 * n) ^ C * β ^ C) :
    SearchesRandomCodes P C := by
  refine h.imp fun _ runs δ c a hδ hc => ?_
  filter_upwards [eventually_le_pr_gap hδ, eventually_le C a hc, eventually_ge_atTop 1] with n likely fast pos even
    p prime le
  have : Fact p.Prime := ⟨prime⟩
  have inhabited : 0 < Nat.card (Codes.Grass p n (n / 2)) := Codes.Grass.card_pos (n.div_le_self 2)
  refine ((le_div_iff₀ (mod_cast inhabited)).1 (likely even p le)).trans (Nat.cast_le.2 ?_)
  refine Nat.card_le_card_of_injective (Subtype.map id ?_) (Subtype.map_injective _ Function.injective_id)
  rintro D ⟨trivial_hull, lower, upper⟩ Q hQ
  have half : IsHalfCode Q := ⟨even, p, this, D, trivial_hull, hQ⟩
  exact ⟨formGap_constructionA hQ ▸ ⟨lower, upper.le⟩, runs n Q pos half,
    fun κ hκ => ((runs n Q pos half).searches κ).mono (fast κ hκ).1⟩

theorem TellsScalePairs.distinguishBoundFails [Lagrange.Program] (h : TellsScalePairs P C) : DistinguishBoundFails :=
  ⟨fun m S g mono hS hg c hc ⟨a, hard⟩ => hard P (h.eventually_distinguishes m S g mono hS hg c hc a),
    fun _ _ _ hS => sameInvariants_scalePair hS, formGap_scalePair⟩

/-- Section 31.4, by `ℤ^n` and by `2ℤ^m ⊥ 3ℤ^m`, `ℤ^m ⊥ 6ℤ^m`. -/
theorem conjecturesFail (search : SearchBoundFails (fun _ Q => Isometric Q 1) (1 / 2))
    (distinguish : DistinguishBoundFails) : ConjecturesFail := by
  refine fun R => ⟨Conjecture72.distinguishBound, Conjecture73.searchBound, fun bound => ?_, fun bound => ?_⟩
  · obtain ⟨c, c_pos, hard⟩ :=
      bound _ _ (isFamily_scalePair R) fun _ => (distinguish.invariants _ _ _ .one le_rfl).genus
    exact distinguish.fails (· + 1) (fun _ => 1) (fun _ => 2) (isFamily_one R).mono (fun _ => .one) (fun _ => le_rfl) c
      c_pos hard
  · obtain ⟨c, c_pos, hard⟩ := bound _ _ (isFamily_one R)
    exact search.1 _ _ (isFamily_one R).mono (fun _ => ⟨1, isUnit_one, by simp⟩) c c_pos hard

end QL.Iso
