/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Cited.Reg09.Classical.Conv
import QL.Cited.Reg09.Classical.Routines
public import QL.Cited.Reg09.Classical.Verify
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Smooth

/-! # Reg09, Section 3.2.1: from samples to CVP (Lemmas 3.4, 3.5, 3.11) -/

public section

namespace QL.Reg09

open Common Cryptography Process Matrix Real
open Euclid (successiveMinimum smoothingParameter)

variable {n m q p k κ : ℕ} {B D : RatMatrix n n} {d δ r ε : ℝ}

/-- `C` solves `CVP_(L(D),d)` except with probability `δ`; it returns the coefficient vector. -/
@[expose]
def Decodes (D : RatMatrix n n) (d δ : ℝ) (C : RatVector n → PMF (Coef n)) : Prop :=
  ∀ x c, gap D x c ≤ d → (C x).prob {c}ᶜ ≤ δ

/-- `C` solves `CVP^(q)_(L(D),d)` except with probability `δ`. -/
@[expose] def DecodesMod (D : RatMatrix n n) (q : ℕ) (d δ : ℝ) (C : RatVector n → PMF (Secret n q)) : Prop :=
  ∀ x c, gap D x c ≤ d → (C x).prob {fun i => (c i : ZMod q)}ᶜ ≤ δ

/-- The first `j` rounds of `fromModText`: `x_(j+1)` and the vectors `a_i mod q`, the last first. -/
@[expose] noncomputable def residueRounds (D : RatMatrix n n) (q : ℕ) (x : RatVector n) (j : ℕ) :
    Process (functionInterface (RatVector n) (Secret n q)) (RatVector n × List (Coef n)) :=
  iter (fun _ (s : RatVector n × List (Coef n)) =>
    (query (S := functionInterface (RatVector n) (Secret n q)) s.1).bind fun a =>
    let a' : Coef n := fun i => (a i).val
    ret ((q : ℚ)⁻¹ • (s.1 - point D a'), a' :: s.2)) (x, []) j

private theorem party_fromModText (h : HasIndependentColumns D) (x) : (fromModText D q x).party =
    (residueRounds D q x n).bind fun s => ret (s.2.foldl (fun a a' => (q : ℤ) • a + a') (nearest D s.1)) := by
  simp only [fromModText, bind_eq, party_bind, party_iter, party_step, ret_bind, (meets_babaiText h _).party_unfold,
    party_foldlM, foldlM_ret]
  rfl

theorem fromMod_costs (h : HasIndependentColumns D) (c : ℕ) (x : RatVector n) :
    (fromModText D q x).party.Costs (fun _ => c) (n * c) :=
  party_fromModText h x ▸ Costs.bind (n := 0)
    (costs_iter (m := c) fun _ _ _ => Costs.bind (n := 0) (.query le_rfl) fun _ _ => .ret) fun _ _ => .ret

@[sign] private theorem gap_nonneg (D : RatMatrix n n) (x : RatVector n) (c : Coef n) : 0 ≤ gap D x c := norm_nonneg _

/-- `a_(i+1) = (a_i - (a_i mod q))/q`, and the distance is divided by `q`. -/
private theorem gap_step (hq : 0 < q) (x : RatVector n) (c : Coef n) :
    gap D ((q : ℚ)⁻¹ • (x - point D fun i => c i % q)) (fun i => c i / q) = gap D x c / q := by
  have e : point D (fun i => c i / q) = (q : ℚ)⁻¹ • (point D c - point D fun i => c i % q) := by
    rw [point, point, point, ← mulVec_sub, ← mulVec_smul]
    refine congrArg _ (funext fun i => ?_)
    have : (c i : ℚ) = q * (c i / q : ℤ) + (c i % q : ℤ) := mod_cast (Int.mul_ediv_add_emod ..).symm
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, this]
    field
  rw [gap, gap, e, ← map_sub toSpace, ← map_sub toSpace, ← smul_sub, sub_sub_sub_cancel_right, toSpace_smul,
    norm_smul, div_eq_inv_mul]
  simp

/-- `x_(j+1)` is within `d/q^j` of the point `a_(j+1)`, from which `a₁ = c` is recovered. -/
private def OnTrack (D : RatMatrix n n) (q : ℕ) (d : ℝ) (c : Coef n) (j : ℕ) : Set (RatVector n × List (Coef n)) :=
  {s | ∃ a, gap D s.1 a ≤ d / q ^ j ∧ s.2.foldl (fun a a' => (q : ℤ) • a + a') a = c}

private theorem pr_residueRounds_le (hq : 2 ≤ q) {C} (hC : DecodesMod D q d δ C) {x c} (hx : gap D x c ≤ d) (j : ℕ) :
    ((residueRounds D q x j).call C).prob (OnTrack D q d c j)ᶜ ≤ j * δ := by
  have : NeZero q := ⟨by omega⟩
  have hδ : 0 ≤ δ := (PMF.pr_nonneg ..).trans (hC x c hx)
  unfold residueRounds
  induction j with
  | zero => simp [iter, PMF.prob, OnTrack, hx]
  | succ j ih =>
    rw [iter, call_bind]
    refine (PMF.pr_bind_le _ _ (S := (OnTrack D q d c j)ᶜ) (b := 1) (c := δ) (fun _ _ => ?_) fun s hs => ?_).trans
      (by push_cast; linarith)
    · exact (PMF.pr_le_one ..).trans (le_add_of_nonneg_left hδ)
    obtain ⟨a, near, recovers⟩ := not_not.1 hs
    have within : gap D s.1 a ≤ d :=
      near.trans (div_le_self ((gap_nonneg ..).trans hx) (one_le_pow₀ (mod_cast NeZero.one_le)))
    refine .trans ?_ (hC s.1 a within)
    rw [call_bind, call_query]
    refine ((C s.1).pr_map _ _).trans_le (PMF.pr_mono _ fun b off (right : b = _) => off ⟨fun i => a i / q, ?_, ?_⟩)
    · simp only [right, ZMod.val_intCast, gap_step (NeZero.pos q), pow_succ, ← div_div]
      gcongr
    · simp only [right, ZMod.val_intCast, List.foldl_cons, ← recovers]
      exact congrArg (s.2.foldl _) (funext fun i => Int.mul_ediv_add_emod ..)

/-- Reg09 Lemma 3.5 -/
theorem fromMod_spec (h : HasIndependentColumns D) (hq : 2 ≤ q) (hd : d < successiveMinimum (latticeOf D) 1 / 2) {C}
    (hC : DecodesMod D q d δ C) :
    Decodes D d (n * δ) fun x => (fromModText D q x).party.call C := by
  intro x c hx
  refine .trans ?_ (pr_residueRounds_le hq hC hx n)
  simp only [party_fromModText h, call_bind]
  refine (PMF.pr_map _ _ _).trans_le (PMF.pr_mono _ fun s wrong ⟨a, near, recovers⟩ => wrong ?_)
  refine (congrArg (s.2.foldl _) (nearest_eq h ?_)).trans recovers
  have factor : √2 ^ (n + 1) ≤ 2 * q ^ n :=
    calc √2 ^ (n + 1) ≤ 2 ^ (n + 1) := by
          gcongr
          exact sqrt_le_self_iff.2 (.inr one_le_two)
      _ = 2 * 2 ^ n := pow_succ' ..
      _ ≤ 2 * q ^ n := by
          gcongr
          exact_mod_cast hq
  calc √2 ^ (n + 1) * gap D s.1 a ≤ 2 * q ^ n * (d / q ^ n) := by gcongr
    _ = 2 * d := by field_simp
    _ < successiveMinimum (latticeOf D) 1 := by linarith

theorem viaLWE_samples {S : Interface} {P N : ℕ} {t : Text (S ⊞ sampleSig n q P) (Option (Secret n q))}
    (h : t.party.Costs onRight N) (α : ℚ) (x : RatVector n) : (viaLWEText t B α x).party.Costs onRight N := by
  rw [viaLWEText, party_bind, party_transformed]
  exact (h.through_right _).bind (n := 0) fun _ _ => .ret

/-- Reg09 Lemma 3.11 -/
theorem viaLWE_spec [NeZero q] {S : Interface} {P N : ℕ} {t : Text (S ⊞ sampleSig n q P) (Option (Secret n q))}
    {K} {α : ℚ} (h0 : 0 < α) (hN : t.party.Costs onRight N) (ht : ∀ β : ℝ, 0 < β → β ≤ α → ∀ s,
      (t.party.call (both (S' := sampleSig n q P) K fun _ => sample P β s)).prob {some s}ᶜ ≤ δ)
    (h : HasIndependentColumns B) (hε : 0 < ε) (hr : √2 * q * smoothingParameter ε (latticeOf B) < r) :
    DecodesMod (dualB B) q (α * q / (√2 * r)) (δ + N * (4 * ε)) fun x =>
      (viaLWEText t B α x).party.call (both (S' := gaussSig n) K fun _ => gauss B r) := by
  intro x c hx
  have ha : (0 : ℝ) < α := mod_cast h0
  have hr0 : 0 < r := lt_of_le_of_lt (by have := Euclid.eta_nonneg ε (latticeOf B); positivity) hr
  have le : (r * gap (dualB B) x c / q) ^ 2 ≤ α ^ 2 / 2 :=
    calc _ ≤ (r * (α * q / (√2 * r)) / q) ^ 2 := by gcongr
      _ = α ^ 2 / 2 := by
          field_simp
          rw [sq_sqrt zero_le_two]
  set β := √((r * gap (dualB B) x c / q) ^ 2 + (α ^ 2 / 2 : ℚ))
  have tv : ((gauss B r).bind (toSample B q P (α ^ 2 / 2) x)).totalVariation (sample P β fun i => (c i : ZMod q)) ≤
      4 * ε := by
    obtain h1 | h1 := le_or_gt (1 / 2) ε
    · exact (PMF.tv_le_one ..).trans (by linarith)
    exact tv_toSample_le_of_eta_le h hε h1 hr0 hr.le le_rfl (by positivity) (mod_cast le)
  have rate_le : β ≤ α := (sqrt_le_left ha.le).2 (by push_cast; linarith)
  have finds := ht β (by positivity) rate_le fun i => (c i : ZMod q)
  simp only [viaLWEText, party_bind, party_transformed, party_step, call_bind, call_through]
  refine (PMF.pr_map _ _ _).trans_le (le_trans (PMF.pr_mono _ (B := {some fun i => (c i : ZMod q)}ᶜ) ?_)
    ((PMF.pr_le_add_tv _ _ _).trans (add_le_add finds ?_)))
  · exact fun o wrong right => Set.notMem_singleton_iff.1 wrong (right ▸ rfl)
  · exact (tv_call_both_le hN ..).trans (by gcongr)

/-- The algorithm of Lemma 3.4 with an oracle for the samples. -/
noncomputable abbrev cvp (m q p k κ : ℕ) (α : ℚ) (B : RatMatrix n n) (x : RatVector n) :
    Process (lweSig n m q p ⊞ gaussSig n) (Coef n) :=
  ((fromModText (dualB B) q x).answered (viaLWEText (anyRateText (P := digits m p α) k κ α) B α)).party

/-- The probability of failure in Lemma 3.4. -/
@[expose] noncomputable def cvpErr (n m k κ : ℕ) (ε : ℝ) : ℝ := n * (rateErr m k κ + rateSamples m k κ * (4 * ε))

/-- The bound says nothing unless `ε` is small. -/
theorem one_le_rateErr_add (h : exp (-π) ≤ ε) : 1 ≤ rateErr m k κ + rateSamples m k κ * (4 * ε) := by
  obtain rfl | hκ := κ.eq_zero_or_pos
  · simp [rateErr, rateSamples, rateCalls]
  have calls := le_rateCalls (m := m) hκ
  obtain rfl | hk := k.eq_zero_or_pos
  · exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (by logs) (by positivity)) (by logs)
  have samples : rateCalls m κ ≤ rateSamples m k κ := Nat.le_mul_of_pos_right _ (by omega)
  exact le_add_of_nonneg_of_le (by unfold rateErr; positivity) (by logs)

theorem cvp_samples (h : HasIndependentColumns B) (α : ℚ) (x : RatVector n) :
    (cvp m q p k κ α B x).Costs onRight (supply n m k κ) := by
  rw [cvp, party_answered]
  exact (costs_subst (fromMod_costs (isBasis_dualB h) _ x) fun _ => viaLWE_samples (anyRate_samples α) α _).mono
    (fun _ => le_rfl) (Nat.le_succ _)

/-- The distance in Lemma 3.4: `α q/(√2 r) < 1/(2 η_ε(L)) ≤ λ₁(L*)/2`, by Claim 2.13. -/
theorem radius_lt [NeZero q] (h : HasIndependentColumns B) (hn : 1 ≤ n)
    (first : 1 / successiveMinimum (latticeOf (dualB B)) 1 ≤ smoothingParameter ε (latticeOf B)) {α : ℝ}
    (h0 : 0 < α) (hr : α * (√2 * q * smoothingParameter ε (latticeOf B)) < r) :
    α * q / (√2 * r) < successiveMinimum (latticeOf (dualB B)) 1 / 2 := by
  have lam_pos : 0 < successiveMinimum (latticeOf (dualB B)) 1 := (isBasis_dualB h).lam_pos le_rfl hn
  have eta_pos : 0 < smoothingParameter ε (latticeOf B) := (one_div_pos.2 lam_pos).trans_le first
  calc α * q / (√2 * r) < α * q / (√2 * (α * (√2 * q * smoothingParameter ε (latticeOf B)))) := by gcongr
    _ = 1 / smoothingParameter ε (latticeOf B) / 2 := by
        field_simp
        rw [sq_sqrt zero_le_two]
    _ ≤ successiveMinimum (latticeOf (dualB B)) 1 / 2 := by
        gcongr
        exact (one_div_le eta_pos lam_pos).2 first

/-- Reg09 Lemma 3.4 -/
theorem cvp_spec [NeZero q] (hq : 2 ≤ q) {α : ℚ} (h0 : 0 < α) (h1 : α ≤ 1) {W} (hW : Solves (m := m) (p := p) α W)
    (h : HasIndependentColumns B) (hε : 0 < ε) (hr : √2 * q * smoothingParameter ε (latticeOf B) < r) :
    Decodes (dualB B) (α * q / (√2 * r)) (cvpErr n m k κ ε) fun x =>
      (cvp m q p k κ α B x).call (both (S := lweSig n m q p) (S' := gaussSig n) W fun _ => gauss B r) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact fun x c _ => by
      simp [cvpErr,
        show ({c}ᶜ : Set (Coef 0)) = ∅ from Set.compl_empty_iff.2 (Subsingleton.eq_univ_of_nonempty (by simp))]
  obtain h2 | h2 := le_or_gt (exp (-π)) ε
  · exact fun x c _ => (PMF.pr_le_one ..).trans
      (one_le_mul_of_one_le_of_one_le (mod_cast hn) (one_le_rateErr_add h2))
  simp only [cvp, party_answered, call_subst]
  refine fromMod_spec (isBasis_dualB h) hq ?_ (viaLWE_spec h0 (anyRate_samples α)
    (fun β hβ le s => anyRate_spec h0 h1 le_rfl hW hβ le s) h hε hr)
  exact radius_lt h hn (le_eta_of_le_exp h hn hε h2.le).1 (mod_cast h0)
    ((mul_le_of_le_one_left (by have := Euclid.eta_nonneg ε (latticeOf B); positivity) (mod_cast h1)).trans_lt hr)

end QL.Reg09
