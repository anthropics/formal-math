/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.AR05Verifier
public import QL.Cited.GMSS99.Svp
public import QL.Cited.Reg09.Eff.Basic
import QL.Cited.Reg09.Eff.LWE
import QL.Lattice.Euclid.Short.Minima
import QL.Run.Party.Texts.Lines
import QL.Data.Matrix.Definite
import QL.Lattice.Smoothing.Bounds

/-! # Reg09, Section 3.3: from `GapSVP` to discrete Gaussian sampling (Definition 3.19, Lemma 3.20), and its
running time -/

public section

namespace QL.Reg09

open Common Cryptography Process Real AR05 GMSS99 Euclid

variable {n : ℕ} {B : RatMatrix n n} {d : ℚ} {γ δ : ℝ}

/-- Reg09 Definition 3.19 -/
@[expose] def GapCVP' (n : ℕ) (γ : ℝ) : Search (RatMatrix n n × RatVector n × ℚ) fun _ => Bool := Promise.search
  ⟨fun x => HasIndependentColumns x.1 ∧ 0 < x.2.2 ∧ Metric.infDist (toSpace x.2.1) (latticeOf x.1) ≤ x.2.2,
    fun x => HasIndependentColumns x.1 ∧ 0 < x.2.2 ∧ γ * x.2.2 < successiveMinimum (latticeOf x.1) 1 ∧
      γ * x.2.2 < Metric.infDist (toSpace x.2.1) (latticeOf x.1)⟩

/-- `O` solves `DGS_(√n γ/λ₁(L*))` within `δ`. -/
@[expose] def SamplesAbove (γ δ : ℝ) (O : RatMatrix n n × ℚ → PMF (Coef n)) : Prop :=
  ∀ B w, HasIndependentColumns B → 0 < w → √n * γ / successiveMinimum (latticeOf (dualB B)) 1 < √(w : ℚ) →
    (O (B, w)).totalVariation (gauss B √w) ≤ δ

open Classical in
/-- The verifier accepts if and only if the three tests are passed. -/
private theorem party_verifier {S : Interface} {t : RatVector n} {W : List (RatVector n)} :
    (verifier (S := S) (dualB B) t d W).party = ret (decide (Accepts B t d W)) := by
  simp only [verifier, bind_eq, pure_eq, party_bind, party_step, party_ret, ret_bind]
  exact congrArg ret (Bool.eq_iff_iff.2 (by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact and_assoc))

open Classical in
private theorem party_gapCvpText (x : RatMatrix n n × RatVector n × ℚ) : (gapCvpText x).party =
    (times (witnesses n) (query (S := anySig n) (dualB x.1, 1 / (100 * x.2.2) ^ 2))).bind fun l =>
      ret (decide ¬Accepts x.1 x.2.1 x.2.2 (l.map (point (dualB x.1)))) := by
  simp only [gapCvpText, bind_eq, party_bind, party_times, party_step, ret_bind, party_verifier, decide_not]
  rfl

theorem gapCvp_asked {x ans y} (h : (gapCvpText (n := n) x).party.Asked ans y) :
    y = (dualB x.1, 1 / (100 * x.2.2) ^ 2) :=
  asked_query.1 (asked_times ((asked_bind.1 (party_gapCvpText x ▸ h)).resolve_right fun ⟨_, _, h⟩ => h))

/-- Reg09 Lemma 3.20 -/
theorem gapCvp_spec (hγ : 1 ≤ γ) (hδ : 0 ≤ δ) {O} (hO : SamplesAbove γ δ O) (x) :
    ((gapCvpText x).party.call O).prob {b | ¬(GapCVP' n (100 * √n * γ)).IsSolution x b} ≤
      witnesses n * δ + AR05.err n (witnesses n) := by
  classical
  obtain ⟨B, t, d⟩ := x
  have yes_instance (l) (yes : HasIndependentColumns B ∧ 0 < d ∧ Metric.infDist (toSpace t) (latticeOf B) ≤ d) :
      ¬Accepts B t d l :=
    not_accepts yes.1 yes.2.1 yes.2.2
  rw [party_gapCvpText, pr_call_map, call_times, call_query (S := anySig n)]
  by_cases no : HasIndependentColumns B ∧ 0 < d ∧ 100 * √n * γ * d < successiveMinimum (latticeOf B) 1 ∧
    100 * √n * γ * d < Metric.infDist (toSpace t) (latticeOf B)
  · obtain ⟨h, hd, long, far⟩ := no
    have width : √(1 / (100 * d) ^ 2 : ℚ) = 1 / (100 * d) := by
      push_cast
      rw [← one_div_pow, sqrt_sq (by positivity)]
    have wide : √n * γ / successiveMinimum (latticeOf B) 1 < 1 / (100 * d) := by
      rw [div_lt_div_iff₀ (lt_of_le_of_lt (by positivity) long) (by positivity)]
      linarith
    have valid : (O (dualB B, 1 / (100 * d) ^ 2)).totalVariation (gauss (dualB B) (1 / (100 * d))) ≤ δ :=
      width ▸ hO (dualB B) _ (isBasis_dualB h) (by positivity) (by rwa [width, dualB_dualB h])
    have still_far : 100 * √n * d < Metric.infDist (toSpace t) (latticeOf B) :=
      calc 100 * √n * d = 100 * √n * 1 * d := by rw [mul_one]
        _ ≤ 100 * √n * γ * d := by gcongr
        _ < _ := far
    have rejects := (PMF.pr_le_add_tv _ _ _).trans
      (add_le_add (pr_not_accepts_le (N := witnesses n) h hd still_far) (PMF.tv_samples_le valid _))
    refine le_trans (PMF.pr_mono _ fun l wrong => ?_) (rejects.trans_eq (add_comm ..))
    intro accepted
    exact wrong ⟨fun yes => absurd accepted (yes_instance _ yes), fun _ => decide_eq_false (not_not.2 accepted)⟩
  · refine le_trans (PMF.pr_mono _ (B := ∅) fun l wrong => wrong ?_) ?_
    · exact ⟨fun yes => decide_eq_true (yes_instance _ yes), (absurd · no)⟩
    · rw [PMF.pr_empty, AR05.err]
      positivity

private theorem party_viaCvpText : (viaCvpText B d).party =
    ((List.finRange n).mapM fun i => query (S := gapSig n) (scaleCol B i 2, B.col i, d)).bind
      fun l => ret (l.any id) := by
  simp only [viaCvpText, bind_eq, party_bind, party_mapM, party_step]
  rfl

theorem viaCvp_asked {ans y} (h : (viaCvpText B d).party.Asked ans y) : ∃ i, y = (scaleCol B i 2, B.col i, d) := by
  obtain ⟨i, -, e⟩ := asked_mapM ((asked_bind.1 (party_viaCvpText ▸ h)).resolve_right fun ⟨_, _, h⟩ => h)
  exact ⟨i, asked_query.1 e⟩

/-- The reduction of [GMSS99] before Reg09 Lemma 3.20, by the proof of AR05 Lemma A.1. -/
theorem viaCvp_spec (hn : 1 ≤ n) (hδ : 0 ≤ δ) {O : RatMatrix n n × RatVector n × ℚ → PMF Bool}
    (hO : ∀ x, (GapCVP' n γ).IsInstance x → (O x).prob {b | ¬(GapCVP' n γ).IsSolution x b} ≤ δ) :
    ((viaCvpText B d).party.call O).prob {b | ¬(GapSVP n γ).IsSolution (B, d) b} ≤ n * δ := by
  let x (i : Fin n) := (scaleCol B i 2, B.col i, d)
  have some_wrong := pr_mapM_le (K := O) (f := fun i => query (S := gapSig n) (x i)) (l := List.finRange n)
    (P := fun i b => (GapCVP' n γ).IsInstance (x i) → (GapCVP' n γ).IsSolution (x i) b) fun i _ => by
      rw [call_query (S := gapSig n)]
      by_cases h : (GapCVP' n γ).IsInstance (x i)
      · simpa [h] using hO _ h
      · simpa [h]
  rw [List.length_finRange] at some_wrong
  rw [party_viaCvpText, pr_call_map]
  refine le_trans (PMF.pr_mono _ fun l wrong => ?_) some_wrong
  refine fun all => wrong ?_
  obtain ⟨len, all⟩ := List.forall₂_iff_get.1 all
  rw [List.length_finRange] at len
  replace all (i : Fin n) : (GapCVP' n γ).IsInstance (x i) → (GapCVP' n γ).IsSolution (x i) (l[i.1]'(len ▸ i.2)) := by
    simpa using all i (by simp) (len ▸ i.2)
  refine ⟨fun ⟨h, hd, short⟩ => ?_, fun ⟨h, hd, long⟩ => ?_⟩
  · obtain ⟨i, close⟩ := exists_distTo_le_lam 2 h hn
    have yes := And.intro (isBasis_scaleCol (i := i) h two_ne_zero) (And.intro hd (close.trans short))
    exact List.any_eq_true.2 ⟨_, List.getElem_mem _, (all i (.inl yes)).1 yes⟩
  · have basis (i) : HasIndependentColumns (scaleCol B i 2) := isBasis_scaleCol h two_ne_zero
    have sublattice (i) : successiveMinimum (latticeOf B) 1 ≤ successiveMinimum (latticeOf (scaleCol B i 2)) 1 :=
      lam_anti (isLat_latP B) (latP_scaleCol_le B i 2) ((basis i).rk_latP.ge.trans' i.pos)
    have no (i) := And.intro (basis i)
      (And.intro hd (And.intro (long.trans_le (sublattice i)) (long.trans_le (lam_le_distTo h i))))
    refine List.any_eq_false.2 fun b hb => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    simpa using (all ⟨i, len ▸ hi⟩ (.inr (no _))).2 (no _)

/-- The reduction of `GapSVP` to `DGS`, as a party. -/
noncomputable abbrev gapSvp (B : RatMatrix n n) (d : ℚ) : Process (anySig n) Bool := (gapSvpText B d).party

theorem gapSvp_asked {ans y} (h : (gapSvp B d).Asked ans y) : ∃ i, y = (dualB (scaleCol B i 2), 1 / (100 * d) ^ 2) := by
  rw [gapSvp, gapSvpText, party_answered] at h
  obtain ⟨x, hx, h⟩ := asked_subst h
  obtain ⟨i, rfl⟩ := viaCvp_asked hx
  exact ⟨i, (gapCvp_asked h :)⟩

/-- Lemma 3.20 after the reduction of [GMSS99]. -/
theorem gapSvp_spec (hn : 1 ≤ n) (hγ : 1 ≤ γ) (hδ : 0 ≤ δ) {O} (hO : SamplesAbove γ δ O) :
    ((gapSvp B d).call O).prob {b | ¬(GapSVP n (100 * √n * γ)).IsSolution (B, d) b} ≤ gapErr n δ := by
  rw [gapSvp, gapSvpText, party_answered, call_subst]
  have calls : (witnesses n : ℝ) = 256 * n ^ 4 := by simp [witnesses]
  refine viaCvp_spec hn (by positivity) fun x _ => (gapCvp_spec hγ hδ hO x).trans ?_
  rw [calls]
  exact add_le_add_right (AR05.err_witnesses_le n) _

/-- Reg09 Lemma 2.11 -/
theorem eta_two_pow_le (h : HasIndependentColumns B) :
    smoothingParameter (2⁻¹ ^ n) (latticeOf B) ≤ √n / successiveMinimum (latticeOf (dualB B)) 1 := by
  have smooth := Euclid.eta_two_pow_le (isLat_latP B)
  rwa [h.rk_latP, ← h.lat_inv_transpose] at smooth

/-- Reg09 Section 3.3 with Lemma 2.11: `GapSVP_O(n/a)` from `DGS_(√(2 n) η_ε(L)/a)`, `ε = 2^-n`. -/
theorem SamplesSmooth.gapSvp_spec {a : ℝ} {O} (hO : SamplesSmooth a (2⁻¹ ^ n) δ O) (hB : HasIndependentColumns B)
    (hn : 1 ≤ n) (h0 : 0 < a) (h1 : a ≤ 1) :
    ((gapSvp B d).call O).prob {b | ¬(GapSVP n (100 * √2 * n / a)).IsSolution (B, d) b} ≤ gapErr n δ := by
  have factor : 100 * √2 * n / a = 100 * √n * (√(2 * n) / a) := by
    rw [sqrt_mul zero_le_two]
    nth_rw 1 [← mul_self_sqrt n.cast_nonneg]
    ring
  have rank : (1 : ℝ) ≤ n := mod_cast hn
  have one_le : 1 ≤ √(2 * n) / a := (one_le_div h0).2 (h1.trans (one_le_sqrt.2 (by linarith)))
  rw [factor]
  refine Reg09.gapSvp_spec hn one_le (hO.nonneg hB) fun B w h _ wide => hO B w h ?_
  calc √(2 * n) * smoothingParameter (2⁻¹ ^ n) (latticeOf B) / a ≤
    √(2 * n) * (√n / successiveMinimum (latticeOf (dualB B)) 1) / a := by
        gcongr
        exact eta_two_pow_le h
    _ = √n * (√(2 * n) / a) / successiveMinimum (latticeOf (dualB B)) 1 := by ring
    _ < √w := wide

/-! ## The running time -/

variable {Γ : Ctx} {ex : Γ.ι → Bool} {n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (n i) (n i)} {d : Γ.ι → ℚ}

/-- AR05 Section 6, the running time; one Hermite form serves all tests of membership. -/
private theorem effT_verifier {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, RatVector (n i)} {W : ∀ i, List (RatVector (n i))} (hB : Poly Γ B) (ht : Poly Γ t) (hd : Poly Γ d)
    (hW : Poly Γ W) : EffT Γ ex ans fun i => verifier (B i) (t i) (d i) (W i) := by
  have hn := ht.enum_of_fun
  have lattice := poly_qlat hn hB
  have members : Poly Γ fun i => ∀ w ∈ W i, toSpace w ∈ latticeOf (B i) :=
    hW.list_forall ((poly_mem_qlat_of hB.weaken lattice.weaken .var).congr_iff fun _ => mem_latP_iff_qlat.symm)
  poly [verifier, sumCos, outer]

/-- The queries to an oracle for `DGS` that make sense. -/
abbrev Proper {n : ℕ} (x : RatMatrix n n × ℚ) : Prop := HasIndependentColumns x.1 ∧ 0 < x.2

theorem proper_of_asked {n : ℕ} {B : RatMatrix n n} {d : ℚ} {ans x} (h : HasIndependentColumns B ∧ 0 < d)
    (o : (gapSvp B d).Asked ans x) :
    Proper x := by
  obtain ⟨j, rfl⟩ := gapSvp_asked o
  exact ⟨isBasis_dualB (isBasis_scaleCol h.1 two_ne_zero), by have := h.2; positivity⟩

/-- The bases and widths that Lemma 3.20 asks for. -/
theorem small_gapSvp (hB : Poly Γ B) (hd : Poly Γ d) : Small Γ (fun i => RatMatrix (n i) (n i) × ℚ) fun i y =>
    ∃ j, y = (dualB (GMSS99.scaleCol (B i) j 2), 1 / (100 * d i) ^ 2) := by
  have hn := hB.enum_of_matrix
  exact ((Small.mem (.list_finRange hn.un)).image
    (f := fun i j => (dualB (GMSS99.scaleCol (B i) j 2), 1 / (100 * d i) ^ 2)) (by poly)).mono
      fun _ _ ⟨j, e⟩ => ⟨j, List.mem_finRange j, e⟩

private theorem effT_gapCvp {t : ∀ i, RatVector (n i)} {G : ∀ i, RatMatrix (n i) (n i) × ℚ → Coef (n i) → Prop}
    (hB : Poly Γ B) (ht : Poly Γ t) (hd : Poly Γ d)
    (hG : Small Γ (fun i => Coef (n i)) fun i => G i (dualB (B i), 1 / (100 * d i) ^ 2)) :
    EffT Γ (S := fun i => anySig (n i)) ex G fun i => gapCvpText (B i, t i, d i) := by
  have hn : PolyU Γ n := hB.enum_of_matrix.un
  let Δ := Γ.ext (fun i => RatMatrix (n i) (n i)) fun i D => D = dualB (B i)
  have samples : Small Δ (fun p => Coef (n p.1)) fun p => G p.1 (p.2.1, 1 / (100 * d p.1) ^ 2) :=
    hG.weaken.mono fun p _ h => p.2.2 ▸ h
  unfold Δ at *
  refine .bind' (.step (poly_dualB hB)) (fun _ _ => eq_of_out_step) (.bind_do
    (.times (by poly [AR05.witnesses]) (.put (by poly) samples)) (.bind_do (.step (by poly)) ?_))
  exact .bind_do (effT_verifier Poly.var.weaken.weaken ht.weaken⁺ hd.weaken⁺ .var) (by poly)

/-- Reg09 Lemma 3.20, the running time. -/
theorem effT_gapSvp [Γ.Metered] {G : ∀ i, RatMatrix (n i) (n i) × ℚ → Coef (n i) → Prop} (hB : Poly Γ B) (hd : Poly Γ d)
    (h : ∀ i, HasIndependentColumns (B i) ∧ 0 < d i)
    (hG : Small (Γ.query (fun i => anySig (n i)) fun _ => Proper) (fun p => Coef (n p.1)) fun p => G p.1 p.2.1) :
    EffT Γ (S := fun i => anySig (n i)) ex G fun i => gapSvpText (B i) (d i) := by
  have hn := hB.enum_of_matrix
  have cosets : Poly (Γ.ext (fun i => Fin (n i)) fun i j => j ∈ List.finRange (n i)) fun p =>
    (GMSS99.scaleCol (B p.1) p.2.1 2, (B p.1).col p.2.1, d p.1) := by poly
  have duals :
      Poly (Γ.ext (fun i => RatMatrix (n i) (n i) × RatVector (n i) × ℚ) fun i x => HasIndependentColumns x.1 ∧
        0 < x.2.2) fun p =>
    (dualB p.2.1.1, 1 / (100 * p.2.1.2.2) ^ 2) := by poly
  refine .answered (S := fun i => gapSig (n i)) (ans := fun _ => ⊤) (fun i x => HasIndependentColumns x.1 ∧ 0 < x.2.2)
    (by poly [viaCvpText]) (fun i x o => ?_)
    (fun _ _ _ _ _ => trivial) (effT_gapCvp Poly.var.fst Poly.var.snd.fst Poly.var.snd.snd ?_)
  · obtain ⟨j, rfl⟩ := viaCvp_asked (asked_party.2 o)
    exact ⟨GMSS99.isBasis_scaleCol (h i).1 two_ne_zero, (h i).2⟩
  · exact hG.le (Ctx.Le.refl.ext.cut duals fun p => ⟨isBasis_dualB p.2.2.1, by have := p.2.2.2; positivity⟩)

end QL.Reg09
