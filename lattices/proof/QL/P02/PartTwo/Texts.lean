/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartTwo.Wins
public import QL.Algo.Problems.Det
import QL.Num.Logs.Basic

/-! # Paper 2, Part 2: queries and running time of the texts; the closing for stateless and stateful oracles -/

public section

namespace QL.P02

open Real End Common
open scoped ENNReal

variable {n : ℕ}

namespace Rand

/-! ## The queries -/

section
variable {β : Type} {ans : AllowedAnswers (AskM n β)} {H : IMat n}

private theorem cost_query (x : QMat n) : cost ans 1 (query x) ≤ 1 :=
  (Laws.fn_le_const (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _)

private theorem calls_query {ok : QMat n → Prop} {x : QMat n} (h : ok x) : Calls ans (query x) ok :=
  .ask (S := AskM n β) h

theorem Query.isBasis (h : Query H) : Common.HasIndependentColumns (ratM H) := isBasis_ratM h.hermite.det_ne_zero

private theorem Query.leafCount_scaled_entry (h : Query H) (i j) :
    leafCount (((dilation n : ℚ)⁻¹ • ratM H) i j) ≤ 4 * (14 * n) + 2 * (2 + 14 * n * n) + 8 := by
  have one_le : (1 : ℚ) ≤ dilation n := mod_cast Nat.one_le_two_pow
  have pos : (0 : ℚ) < dilation n := one_pos.trans_le one_le
  refine leafCount_rat_le_of_le
    (Rat.den_le_of_mul_eq (d := dilation n) (z := H i j) (mod_cast pos) (by simp [pos.ne'])) ?_
  calc |(dilation n : ℚ)⁻¹ * H i j| = (dilation n : ℚ)⁻¹ * |(H i j : ℚ)| := by rw [abs_mul, abs_inv, Nat.abs_cast]
    _ ≤ |(H i j : ℚ)| := mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ one_le)
    _ ≤ 2 ^ (2 + 14 * n * n) := mod_cast h.abs_le i j

/-- The queries of Corollary 16.6 have size polynomial in `n`. -/
theorem Query.scaled (hn : nZero ≤ n) (h : Query H) :
    Common.HasIndependentColumns ((dilation n : ℚ)⁻¹ • ratM H) ∧
      leafCount ((dilation n : ℚ)⁻¹ • ratM H) ≤ (n + 2) ^ 8 := by
  refine ⟨isBasis_iff_det.2 (by simp [det_ratM_ne h.hermite.det_ne_zero, dilation]), ?_⟩
  have rows := leafCount_fun_le ((dilation n : ℚ)⁻¹ • ratM H).row fun i =>
      leafCount_fun_le _ (h.leafCount_scaled_entry i)
  rw [Enumeration.card_fin] at rows
  calc leafCount ((dilation n : ℚ)⁻¹ • ratM H)
      ≤ leafCount (List.finRange n) +
        n * (leafCount (List.finRange n) + n * (4 * (14 * n) + 2 * (2 + 14 * n * n) + 8)) :=
        rows
    _ ≤ 200 * (n + 2) ^ 4 := by
        grw [leafCount_finRange_le n]
        ring_nf
        omega
    _ ≤ (n + 2) ^ 8 := by logs [large_real hn]

end

theorem count_sivpText (hn : nZero ≤ n) {g δ : ℚ} {B : QMat n} (hB : Common.HasIndependentColumns B) (hg : 0 < g) {ans}
    (le : 2 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) :
    (sivpText g δ B).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ (⌊500 * n ^ 2 / δ⌋₊ : ℕ) :=
  calc _ ≤ ((n + 1) * runs n δ : ℕ) * (1 : ℝ≥0∞) :=
        sivp_claims.count hn hg (isBasis_iff_det.1 hB) fun _ _ => cost_query _
    _ ≤ _ := by simpa using mod_cast runs_le (le_trans (by decide) hn) (Range.pos ⟨hn, le, le'⟩) le'

/-- The query is the Hermite normal form of a sublattice of `ℤ^n` of finite index. -/
private def OnHnf (x : QMat n) : Prop := ∃ H, IsHermiteForm H ∧ x = ratM H

section
variable {β : Type} (hn : nZero ≤ n) {g g' γ δ : ℚ} {B : QMat n} (hB : B.det ≠ 0)

private theorem calls_direct {ans : AllowedAnswers (AskM n β)} (H) (h : Query H) : Calls ans (direct H) OnHnf :=
  calls_query ⟨H, h.hermite, rfl⟩

private theorem calls_primalAsk {ans} (H : IMat n) (h : Query H) : Calls ans (primalAsk H) OnHnf :=
  (calls_direct H h).bind fun _ _ => .step

include hn hB

/-- The oracles for `HSVP^±`, `HSVP` and `SIVP` of Section 16. -/
private theorem calls_onHnf_sivp (hg : 0 < g) (hγ : 1 ≤ γ) : (∀ ans, Calls ans (sivpText g δ B) OnHnf) ∧
    (∀ ans, Calls ans (primalText g δ B) OnHnf) ∧ ∀ ans, Calls ans (selfText γ δ B) OnHnf :=
  ⟨fun _ => (sivp_claims.calls hn hg hB calls_direct).bind fun _ _ => .pure,
    fun _ => (sivp_claims.calls hn hg hB calls_primalAsk).bind fun _ _ => .pure,
    fun _ => .step_bind ((sivp_claims.calls hn (parG_mem hn hγ).1 hB fun H h =>
      (calls_direct H h).bind fun _ _ => .step).bind fun _ _ => .pure)⟩

omit hn in
/-- The oracle of Theorem 17.2. -/
private theorem calls_onHnf_pairs (h : Range n δ) (hg : 0 < g) (hg' : 0 < g') {ans} :
    Calls ans (pairsText g g' δ B) OnHnf := (pairs_claims.calls h hg hg' hB calls_direct).bind fun _ _ => .pure

/-- The oracle of Theorem B (c). -/
private theorem calls_onHnf_hsvp (hg : 0 < g) (le : 4 * 2⁻¹ ^ n ≤ δ) (le' : δ ≤ 1) {ans} :
    Calls ans (hsvpText g δ B) OnHnf := by
  have pos : 0 < 6600 * n * g := mul_pos (mul_pos (by norm_num) (mod_cast one_le_of_large hn)) hg
  refine .step_bind ((pairs_claims.calls (range_half hn le_rfl le le') hg pos hB fun H h => ?_).bind
    fun _ _ => .pure)
  exact (calls_direct H h).bind fun _ _ =>
    (sivp_claims.calls hn hg (by simpa using det_ratM_ne h.hermite.det_ne_zero) calls_primalAsk).bind fun _ _ => .step

end

/-- PAPER. P02 Section 13, notation: except for the solvers for worst-case problems and the oracle of Corollary 16.6,
oracles are queried on Hermite normal forms (Proposition 16.1, also for `HSVP_g`, Corollary 16.4, Theorem 17.2, Theorem
B (c)), for some procedures that approximate the real numbers. -/
theorem asks_hermite : ∃ (_ : Draw.Reals) (_ : Logs) (_ : Reals), ∀ n ≥ nZero, ∀ (g g' γ δ : ℚ) (B : QMat n),
    0 < g → 0 < g' → 1 ≤ γ → 2 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 → Common.HasIndependentColumns B →
    let ok : ℕ ⊕ QMat n → Prop := Sum.elim ⊤ fun x => ∃ H, IsHermiteForm H ∧ x = ratM H
    (∀ ans, (sivpText g δ B).Asks ans ok) ∧ (∀ ans, (primalText g δ B).Asks ans ok) ∧
      (∀ ans, (selfText γ δ B).Asks ans ok) ∧ (∀ ans, (pairsText g g' δ B).Asks ans ok) ∧
      (4 * 2⁻¹ ^ n ≤ δ → ∀ ans, (hsvpText g δ B).Asks ans ok) := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun n hn g g' γ δ B hg hg' hγ le le' basis => ?_⟩
  have hB := isBasis_iff_det.1 basis
  obtain ⟨sivp, primal, self⟩ := calls_onHnf_sivp (δ := δ) hn hB hg hγ
  exact ⟨sivp, primal, self, fun _ => calls_onHnf_pairs hB ⟨hn, le, le'⟩ hg hg',
    fun le => fun _ => calls_onHnf_hsvp hn hB hg le le'⟩

/-! ## The running time -/

section
variable {Γ : Ctx} {n k : Γ.ι → ℕ} {B : ∀ i, QMat (n i)} {g g' δ : Γ.ι → ℚ} {β : Γ.ι → Type} [∀ i, Enc (β i)]

@[poly] theorem poly_first {v : ∀ i, Fin (n i) → QVec (n i)} (hn : PolyU Γ n) (hv : Poly Γ v) :
    Poly Γ fun i => first (v i) := by
  poly [first]

derive_poly parG given unary n

theorem polyU_ansBd (hk : PolyU Γ k) (h : Poly Γ B) : PolyU Γ fun i => ansBd (k i) (B i) := by
  poly [ansBd, h.enum_of_matrix.un]

private theorem brisk_finish {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (List (QVec (n i)))} (hn : PolyU Γ n) (h : Brisk Γ ans t) : Brisk Γ ans fun i => finish (t i) :=
  h.bind (.pure (by poly))

private theorem pbd_half (bδ : PBd Γ fun i => ⌈(δ i)⁻¹⌉₊) : PBd Γ fun i => ⌈(δ i / 2)⁻¹⌉₊ :=
  ((PBd.const 2).mul bδ).of_le fun i => by simpa using Nat.ceil_div_le 2 (δ i)

theorem shortOn_ansBd (hk : PolyU Γ k) (ok : ∀ i, QMat (n i) → Prop) :
    Common.Short Γ (O := fun i _ => β i) ok fun i x o => ∀ y ∈ o, leafCount y ≤ ansBd (k i) x :=
  .of_bd (bd := fun i => ansBd (k i)) (polyU_ansBd hk.weaken .var).bd

private theorem _root_.QL.Common.Short.query {ok} {ans : ∀ i, AllowedAnswers (askSig (QMat (n i)) fun _ => β i)}
    (h : Common.Short Γ ok ans) {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {x : ∀ j, QMat (n (φ j))} (hx : Poly Δ x)
    (o : ∀ j, ok (φ j) (x j)) : Brisk Δ (S := fun j => AskM (n (φ j)) (β (φ j)))
      (fun j => AllowedAnswers.add (S := coinSig) ⊤ (ans (φ j))) fun j => query (x j) :=
  .ask ((PolyT.const _).cons hx) (Small.le h (hφ.cut hx o))

private theorem quick_direct {ans : ∀ i, AllowedAnswers (askSig (QMat (n i)) fun _ => β i)}
    (h : Common.Short Γ (fun _ => Common.HasIndependentColumns) ans) : Quick Γ ans fun _ => direct :=
  h.query Ctx.Le.refl.ext (by poly) fun p => p.2.2.isBasis

private theorem quick_primalAsk {ans} (h : Common.Short Γ (fun i => Common.HasIndependentColumns (n := n i)) ans) :
    Quick Γ ans fun _ => primalAsk :=
  Feas.bind (quick_direct h) (.step _ (by poly))

variable (hn : PolyU Γ n)
include hn

private theorem quick_selfAsk {ans} (h : Common.Short Γ (fun i => Common.HasIndependentColumns (n := n i)) ans) :
    Quick Γ ans fun _ => selfAsk :=
  Feas.bind (quick_direct h) (.step _ (by poly))

private theorem quick_haarAsk {ans} (large : ∀ i, nZero ≤ n i)
    (h : Common.Short Γ (fun i (Θ : QMat (n i)) => Common.HasIndependentColumns Θ ∧ leafCount Θ ≤ (n i + 2) ^ 8) ans) :
    Quick Γ ans fun _ => haarAsk :=
  Feas.bind (h.query Ctx.Le.refl.ext (by poly [dilation]) fun p => p.2.2.scaled (large _))
    (.step _ (by poly [dilation]))

private theorem quick_sameAsk {ans} (h : Common.Short Γ (fun i => Common.HasIndependentColumns (n := n i)) ans) :
    Quick Γ ans fun _ => sameAsk := by
  refine Feas.bind (quick_direct h) (.bind ?_ (.step _ (by poly)))
  exact h.query Ctx.Le.refl.ext⁺ (by poly) fun p => p.1.2.2.isBasis.inv_transpose

private theorem quick_hsvpAsk {ans} (large : ∀ i, nZero ≤ n i) (hg : Poly Γ g) (hδ : Poly Γ δ)
    (bδ : PBd Γ fun i => ⌈(δ i)⁻¹⌉₊) (pos : ∀ i, 0 < g i)
    (h : Common.Short Γ (fun i => Common.HasIndependentColumns (n := n i)) ans) :
    Quick Γ ans fun i => hsvpAsk (g i) (δ i) := by
  refine Feas.bind (quick_direct h) (.bind ?_ (.step _ (by poly)))
  exact sivp_claims.time hn.weaken⁺ (by poly) (by poly) (by poly) bδ.weaken⁺ (fun _ => large _)
    (fun p => isBasis_iff_det.1 p.1.2.2.isBasis.inv_transpose) (fun _ => pos _)
      ((quick_primalAsk h).le Ctx.Le.refl.ext⁺)

variable (hB : Poly Γ B) (large : ∀ i, nZero ≤ n i) (basis : ∀ i, Common.HasIndependentColumns (B i)) (hg : Poly Γ g)
  (hδ : Poly Γ δ) (bδ : PBd Γ fun i => ⌈(δ i)⁻¹⌉₊)
include hB large basis hg hδ bδ

theorem brisk_sivpText {ans} (pos : ∀ i, 0 < g i) (h : Common.Short Γ (fun _ => Common.HasIndependentColumns) ans) :
    Brisk Γ (fun i => AllowedAnswers.add (S := coinSig) ⊤ (ans i)) fun i => sivpText (g i) (δ i) (B i) :=
  brisk_finish hn (sivp_claims.time hn hB hg hδ bδ large (fun i => isBasis_iff_det.1 (basis i)) pos (quick_direct h))

theorem brisk_primalText {ans} (pos : ∀ i, 0 < g i) (h : Common.Short Γ (fun _ => Common.HasIndependentColumns) ans) :
    Brisk Γ (fun i => AllowedAnswers.add (S := coinSig) ⊤ (ans i)) fun i => primalText (g i) (δ i) (B i) :=
  brisk_finish hn (sivp_claims.time hn hB hg hδ bδ large (fun i => isBasis_iff_det.1 (basis i)) pos (quick_primalAsk h))

theorem brisk_selfText {ans} (one : ∀ i, 1 ≤ g i) (h : Common.Short Γ (fun _ => Common.HasIndependentColumns) ans) :
    Brisk Γ (fun i => AllowedAnswers.add (S := coinSig) ⊤ (ans i)) fun i => selfText (g i) (δ i) (B i) :=
  .step_let (by poly) <| brisk_finish hn.weaken (sivp_claims.time hn.weaken hB.weaken .var (by poly)
    (pbd_half bδ).weaken (fun _ => large _) (fun _ => isBasis_iff_det.1 (basis _))
    (fun p => p.2.2 ▸ (parG_mem (large _) (one _)).1) ((quick_selfAsk hn h).le Ctx.Le.refl.ext))

theorem brisk_pairsText {ans} (hg' : Poly Γ g') (pos : ∀ i, 0 < g i) (pos' : ∀ i, 0 < g' i)
    (le : ∀ i, 2 * 2⁻¹ ^ n i ≤ δ i) (le' : ∀ i, δ i ≤ 1)
    (h : Common.Short Γ (fun _ => Common.HasIndependentColumns) ans) :
    Brisk Γ (fun i => AllowedAnswers.add (S := coinSig) ⊤ (ans i)) fun i => pairsText (g i) (g' i) (δ i) (B i) :=
  brisk_finish hn (pairs_claims.time hn hB hg hg' hδ bδ (fun i => ⟨large i, le i, le' i⟩)
    (fun i => isBasis_iff_det.1 (basis i)) pos pos' (quick_direct h))

theorem brisk_hsvpText {ans} (pos : ∀ i, 0 < g i)
    (le : ∀ i, 4 * 2⁻¹ ^ n i ≤ δ i) (le' : ∀ i, δ i ≤ 1)
    (h : Common.Short Γ (fun _ => Common.HasIndependentColumns) ans) :
    Brisk Γ (fun i => AllowedAnswers.add (S := coinSig) ⊤ (ans i)) fun i => hsvpText (g i) (δ i) (B i) :=
  have pos' i : 0 < 6600 * n i * g i := mul_pos (mul_pos (by norm_num) (mod_cast one_le_of_large (large i))) (pos i)
  .step_let (by poly) <| brisk_finish hn.weaken (pairs_claims.time hn.weaken hB.weaken hg.weaken .var (by poly)
    (pbd_half bδ).weaken (fun _ => range_half (large _) le_rfl (le _) (le' _)) (fun _ => isBasis_iff_det.1 (basis _))
    (fun _ => pos _) (fun p => p.2.2 ▸ pos' _) ((quick_hsvpAsk hn large hg hδ bδ pos h).le Ctx.Le.refl.ext))

end

/-! ## Corollary 16.6 and Theorem B (b) -/

/-- What Corollary 16.6 claims of its algorithm. -/
structure HaarClaims : Prop where
  wins : ∀ {n : ℕ} {B : QMat n} {g δ : ℚ}, nZero ≤ n → Common.HasIndependentColumns B → 0 < g →
    8 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 →
    Wins (haarText g δ B) {𝒪 | ∀ ν, End.Perturbed ν → δ ≤ 𝒪.success (HermiteSVPOrDual n g) ν} (SIVP n (600 * √n * g)) B
  calls : ∀ {n : ℕ} {B : QMat n} {g δ : ℚ} {ans}, nZero ≤ n → Common.HasIndependentColumns B → 0 < g →
    (haarText g δ B).Asks ans (Sum.elim ⊤ fun Θ => Common.HasIndependentColumns Θ ∧ leafCount Θ ≤ (n + 2) ^ 8)
  count : ∀ {n : ℕ} {B : QMat n} {g δ : ℚ} {ans}, nZero ≤ n → Common.HasIndependentColumns B →
    0 < g → 8 * 2⁻¹ ^ n ≤ δ → δ ≤ 1 → (haarText g δ B).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ (⌊1000 * n ^ 2 / δ⌋₊ : ℕ)
  time : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, QMat (n i)} {g δ : Γ.ι → ℚ} {ans}, PolyU Γ n → Poly Γ B →
    (∀ i, nZero ≤ n i) → (∀ i, Common.HasIndependentColumns (B i)) → Poly Γ g → Poly Γ δ → (PBd Γ fun i => ⌈(δ i)⁻¹⌉₊) →
    (∀ i, 0 < g i) → Common.Short Γ (fun i Θ => Common.HasIndependentColumns Θ ∧ leafCount Θ ≤ (n i + 2) ^ 8) ans →
    Brisk Γ (fun i => AllowedAnswers.add (S := coinSig) ⊤ (ans i)) fun i => haarText (g i) (δ i) (B i)

/-- P02 Corollary 16.6; P03 Corollary 4.4. -/
theorem haar_claims : HaarClaims where
  wins := wins_haarText
  calls hn hB hg := by
    refine (sivp_claims.calls hn hg (isBasis_iff_det.1 hB) fun _ query => ?_).bind fun _ _ => .pure
    exact (calls_query (query.scaled hn)).bind fun _ _ => .step
  count {n _ _ δ _} hn hB hg le le' := by
    have range := range_half hn (by norm_num) le le'
    have count : (n + 1) * runs n (δ / 2) ≤ ⌊1000 * n ^ 2 / δ⌋₊ :=
      (runs_le (le_trans (by decide) hn) range.pos range.le_one).trans_eq (by congr 1; ring)
    calc _ ≤ ((n + 1) * runs n (δ / 2) : ℕ) * (1 : ℝ≥0∞) :=
          sivp_claims.count (ask := haarAsk) hn hg (isBasis_iff_det.1 hB) fun _ _ => cost_query _
      _ ≤ _ := by simpa using mod_cast count
  time hn hB large basis hg hδ bδ pos h :=
    brisk_finish hn (sivp_claims.time hn hB hg (by poly) (pbd_half bδ) large (fun i => isBasis_iff_det.1 (basis i)) pos
      (quick_haarAsk hn large h))

/-- What Theorem B (b) claims of its algorithm. -/
structure SameClaims : Prop where
  wins : ∀ {n : ℕ} {B : QMat n} {γ : ℚ}, nZero ≤ n → Common.HasIndependentColumns B → 1 ≤ γ → Wins (sameText γ B)
    {𝒪 | 𝒪.Solves (SIVP n γ) (2 / 3)} (MinimaSvp n (2 ^ 26 * √n ^ 3 * √(logb 2 n) * γ ^ 2)) B
  calls : ∀ {n : ℕ} {B : QMat n} {γ : ℚ} {ans}, nZero ≤ n → Common.HasIndependentColumns B → 1 ≤ γ →
    (sameText γ B).Asks ans (Sum.elim ⊤ Common.HasIndependentColumns)
  time : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, QMat (n i)} {γ : Γ.ι → ℚ} {ans}, PolyU Γ n → Poly Γ B →
    (∀ i, nZero ≤ n i) → (∀ i, Common.HasIndependentColumns (B i)) → Poly Γ γ → (∀ i, 1 ≤ γ i) →
    Common.Short Γ (fun _ => Common.HasIndependentColumns) ans →
    Brisk Γ (fun i => AllowedAnswers.add (S := coinSig) ⊤ (ans i)) fun i => sameText (γ i) (B i)

/-- P02 Theorem B (b); P03 Theorem 4.7. -/
theorem same_claims : SameClaims where
  wins := wins_sameText
  calls hn hB hγ := by
    have pos := (parG_mem hn hγ).1
    refine .step_bind ((pairs_claims.calls (range_two_fifths hn) pos pos (isBasis_iff_det.1 hB)
      fun _ query => ?_).bind fun _ _ => .pure)
    exact (calls_query query.isBasis).bind fun _ _ =>
      (calls_query query.isBasis.inv_transpose).bind fun _ _ => .step
  time hn hB large basis hγ one h :=
    have pos i := (parG_mem (large i) (one i)).1
    .step_let (by poly) <| brisk_finish hn.weaken (pairs_claims.time hn.weaken hB.weaken .var .var (.const _) (.const _)
      (fun _ => range_two_fifths (large _)) (fun _ => isBasis_iff_det.1 (basis _)) (fun p => p.2.2 ▸ pos _)
      (fun p => p.2.2 ▸ pos _) ((quick_sameAsk hn h).le Ctx.Le.refl.ext))

/-- The choice of a shortest vector. -/
theorem shortest_of_minimaSvp {γ : ℝ} {B : QMat n} {v} (hn : 1 ≤ n) (h : (MinimaSvp n γ).IsSolution B v) :
    ∃ w ∈ shortest (List.ofFn v), (SVP n γ).IsSolution B w := by
  obtain ⟨w, hw, mem, -⟩ := exists_shortest_list (List.mem_ofFn.2 ⟨⟨0, hn⟩, rfl⟩ : v _ ∈ List.ofFn v)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 mem
  exact ⟨_, hw, h.2 i fun j => norm_shortest_le hw (List.mem_ofFn.2 ⟨j, rfl⟩)⟩

/-! ## The closing -/

open MeasureTheory in
theorem isBasis_of_perturbed {ν : PMF (QMat n)} (h : End.Perturbed ν) :
    ∀ x ∈ ν.support, Common.HasIndependentColumns x := by
  obtain ⟨P, -, -, ae, law⟩ := h
  intro x hx
  by_contra singular
  refine hx ?_
  rw [← ν.toMeasure_apply_singleton x (measurableSet_singleton x), ← law, Measure.snd_apply (measurableSet_singleton x),
    Measure.snd_apply (measurable_snd (measurableSet_singleton x))]
  refine measure_mono_null ?_ (ae_iff.1 ae)
  rintro z (rfl : z.2.2 = x) ⟨-, -, basis, -⟩
  exact singular basis

/-- What is known of the input. -/
structure Given (Γ : Ctx) {n : Γ.ι → ℕ} {α : Γ.ι → Type} [∀ i, Enc (α i)] (u : Γ.ι → ℕ) (a : ∀ i, α i)
    (B : ∀ i, QMat (n i)) : Prop where
  u : PolyU Γ u
  a : Poly Γ a
  B : Poly Γ B
  n : PolyU Γ n

theorem given_told {ι : Type} {n u : ι → ℕ} {α : ι → Type} [∀ i, Enc (α i)] {a : ∀ i, α i} {B : ∀ i, QMat (n i)} :
    Given (told u fun i => (a i, B i)) u a B :=
  have h := Poly.given (x := fun i => (UnaryNumber.mk (u i), a i, B i))
  ⟨h.fst, h.snd.fst, h.snd.snd, h.snd.snd.enum_of_matrix.un⟩

/-- In the dimensions below `nZero` the exact solution `y`, else `t`. -/
@[expose] def orElse {S : Interface} {V : Type} (n : ℕ) (y : V) (t : Alg S (Option V)) : Alg S (Option V) :=
  if n < nZero then .pure (some y) else t

theorem asks_top {J γ : Type} {O : J → Type} {t : Alg (Ask J O) γ} {ans} : t.Asks ans (Sum.elim ⊤ ⊤) := by
  rintro (_ | _) _ <;> trivial

/-- A program that carries out a text that rarely fails finds solutions, with stateless and with stateful oracles. -/
theorem finds_of_rarely {β I J : Type} {O : I → Type} {O' : J → Type} [Enc β] [Enc I] [Enc J]
    [∀ x, Enc (O x)] [∀ x, Enc (O' x)] {P : PolyOracleProgram} {u : ℕ} {a : β} {𝒮 : Set (RandomFunction J O')}
    {A : Search I O} {p : ℝ} {ok : J → Prop} {Q : ℕ∞} {bd : J → ℕ} {t : ∀ x, Alg (Ask J O') (Option (O x))} (hp : p ≤ 1)
    (carries : ∀ x, A.IsInstance x → Carries P u (a, x) bd (t x))
    (rarely : ∀ 𝒪 ∈ 𝒮, ∀ x, A.IsInstance x →
      Rarely (t x) (RandomFunction.clip bd '' 𝒮) (fun o => ¬∃ y ∈ o, A.IsSolution x y) (1 - p))
    (queries : ∀ x, A.IsInstance x → ∀ ans, (t x).Asks ans (Sum.elim ⊤ ok) ∧
      (t x).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ Q) :
    End.Finds P u a 𝒮 A p ok Q := by
  refine fun x hx => ⟨fun 𝒪 mem => ?_, fun κ input given K hK => ?_, ?_⟩
  · exact (carries x hx).runs_of_rarely hp (rarely 𝒪 mem x hx) mem (fun ans => (queries x hx ans).1)
      fun ans => (queries x hx ans).2
  · obtain ⟨𝒪, mem, -⟩ := hK.1 []
    exact (carries x hx).runsLog_of_rarely hp (rarely 𝒪 mem x hx) κ input given K hK
  · exact ((carries x hx).runs _ ok Q ⊤ (queries x hx _).1 (queries x hx _).2 fun _ _ => trivial).calls

end Rand

end QL.P02
