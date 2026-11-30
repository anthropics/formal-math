/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.MaxSlope.Main
import QL.P01.Weyl.Dim
import QL.P01.Shape.Basic
import QL.P01.Exact.FindPoly
public import QL.P01.Exact.Query
import QL.P01.Weyl.Tab
import QL.P01.Data.PolyZGiven
import QL.Num.Logs.Basic
import QL.Run.Inside.Det

/-! # Certificates for the canonical polygon (Corollary 25.17); the second proof of Corollary 24.8 -/

public section

namespace QL

open Shape Echelon Matrix

variable {k δ m : ℕ} {η : ℝ}

/-- Step 1 of the proof of Corollary 25.17: `r ≤ (m + 1)^(δ²/4)`. -/
private theorem dimV_le_rpow {g : ℕ} (hg : g < δ) : (dimV (m • ω δ g) : ℝ) ≤ (m + 1 : ℝ) ^ (δ ^ 2 / 4 : ℝ) := by
  have pairs_le : ((g * (δ - g) : ℕ) : ℝ) ≤ δ ^ 2 / 4 := by
    rw [Nat.cast_mul, Nat.cast_sub hg.le]
    linarith [sq_nonneg (δ - 2 * g : ℝ)]
  calc (dimV (m • ω δ g) : ℝ) ≤ (m + 1 : ℝ) ^ ((g * (δ - g) : ℕ) : ℝ) := mod_cast dimV_smul_ω_le m g
    _ ≤ _ := by gcongr; num

/-- The error term of transference for `ν = m ω_g`. -/
theorem log_dimV_smul_ω_le {g : ℕ} (h₀ : 0 < g) (hg : g < δ) : Real.log (4 * (2 ^ k) ^ 3 * dimV (m • ω δ g) ^ 3) ≤
    3 * Real.log (2 * 2 ^ k) + 3 / 4 * δ ^ 2 * Real.log (m + δ) :=
  have dim_pos := dimV_pos (m • ω δ g)
  have dim_le : (dimV (m • ω δ g) : ℝ) ≤ (m + δ : ℝ) ^ (δ ^ 2 / 4 : ℝ) := (dimV_le_rpow hg).trans (by gcongr; num)
  calc _ ≤ Real.log ((2 * 2 ^ k) ^ 3 * ((m + δ : ℝ) ^ (δ ^ 2 / 4 : ℝ)) ^ 3) := by
        gcongr
        nlinarith [pow_pos (pow_pos (two_pos (α := ℝ)) k) 3]
    _ = _ := by logs

/-- PAPER. Section 25.6, first sentence, and Step 1 of the proof of Corollary 25.17: for `ν = m ω_g` the error term in
Theorem 25.1 (b) is logarithmic in `m`. -/
theorem HermitianLattice.log_error_smul_ω_le (U : HermitianLattice (EN k) (Fin δ)) [U.Full] {g : ℕ} (h₀ : 0 < g)
    (hg : g < δ) (m : ℕ) :
    Real.log (4 * (2 ^ k) ^ 3 * (weylLattice (m • ω δ g) U).rank ^ 3 * (m • ω δ g).ddProd) ≤
      3 * Real.log (2 * 2 ^ k) + 5 / 4 * δ ^ 2 * Real.log (m + δ) := by
  have dd_le : Real.log (m • ω δ g).ddProd / 2 ≤ δ ^ 2 / 4 * Real.log (m + δ) := by
    simpa only [cols_smul, cols_ω h₀ hg.le, mul_one] using (m • ω δ g).log_ddProd_le
  have dim_pos := dimV_pos (m • ω δ g)
  rw [rk_weylLattice, Real.log_mul (by positivity) (by positivity)]
  linarith [log_dimV_smul_ω_le (k := k) (m := m) h₀ hg]

/-- PAPER. Section 25.6, first sentence: the logarithm of the coefficient of `T` in (15.2) exceeds `2 m p_𝒲(g)` by
`2 η m`. -/
theorem HermitianLattice.log_coefficient {U : HermitianLattice (EN k) (Fin δ)} {𝒲 : Finset U.Saturated} {η : ℝ}
    {m g : ℕ} {φ} (h : U.IsCertificate 𝒲 η m φ) (h₀ : 0 < g) (hg : g < δ) :
    ∃ c > (0 : ℝ), Real.log c - 2 * m * U.polygonOf 𝒲 g = 2 * η * m ∧ ∃ L, IsWeyl (m • ω δ g) U L ∧
      ∀ v, L.IsAtMostAt v ((φ g).map v) (c • L.metric.gram v) :=
  ⟨_, Real.exp_pos _, by rw [Real.log_exp]; ring, (h.forms g h₀ hg).imp fun _ form => ⟨form.1, form.2.2⟩⟩

/-- Step 1 of the proof of Corollary 25.17: integral forms on the `L_(m,g)(U)` with `log |φ|_T ≤ 2 p_U(m ω_g) + 2 η m`
are a certificate, as `p_𝒲 = p_U` and `p_U(m ω_g) = m p_U(g)`. -/
theorem exists_isCertificate_of_forms {U : HermitianLattice (EN k) (Fin δ)} [U.Full] (hδ : 2 ≤ δ)
    {𝒲 : Finset U.Saturated} (h𝒲 : ∀ W, W ∈ 𝒲 ↔ ∃ t, U.IsGe t W) (h₀ : 0 < η) (h₁ : η ≤ 1) (hm : 1 ≤ m)
    (h : ∀ g, 0 < g → g < δ → ∃ φ, (weylLattice (m • ω δ g) U).IsIntegralForm φ ∧
      Real.log ((weylLattice (m • ω δ g) U).formOperatorNorm φ) ≤ 2 * (m • ω δ g).eval U.polygon + 2 * η * m) :
    ∃ φ, U.IsCertificate 𝒲 η m φ := by
  have term_mem {W} (term : U.IsTerm W) : W ∈ 𝒲 := (h𝒲 W).2 (term.imp fun _ => (U.eq_ge_iff W).1)
  choose! φ integral le using h
  refine ⟨φ, hδ, ⟨term_mem U.degree.isTerm_bot, term_mem U.degree.isTerm_top⟩, ⟨h₀, h₁⟩, hm, fun g g₀ g₁ =>
    ⟨_, isWeyl _ U,
      integral g g₀ g₁, fun v => (HermitianLattice.leAt_opNorm _ _ v).smul_mono (Real.le_exp_of_log_le ?_)⟩⟩
  have polygonOf_eq : U.polygonOf 𝒲 g = U.polygon g :=
    U.degree.majorant_eq_polygon (fun _ => term_mem) (g₁.le.trans U.rk_fin.ge)
  have eval_eq : (m • ω δ g).eval U.polygon = m * U.polygon g := by rw [eval_smul, eval_ω_of_pos g₀ g₁.le]
  rw [polygonOf_eq]
  linarith [le g g₀ g₁]

/-- Step 2 of the proof of Corollary 25.17: the function `2 η m - (5/4) δ² log (m + δ)` increases for `m ≥ δ²/η`. -/
private theorem monotoneOn_gap {δ : ℝ} (hδ : 0 < δ) (h₀ : 0 < η) :
    MonotoneOn (fun m : ℝ => 2 * η * m - 5 / 4 * δ ^ 2 * Real.log (m + δ)) (Set.Ici (δ ^ 2 / η)) := by
  intro a ha b _ hab
  have a_pos : 0 < a := lt_of_lt_of_le (by positivity) ha
  have gap_nonneg : 0 ≤ b - a := sub_nonneg.2 hab
  have sq_le : δ ^ 2 ≤ η * (a + δ) := ((div_le_iff₀' h₀).1 ha).trans (by gcongr; linarith)
  have log_le : Real.log (b + δ) - Real.log (a + δ) ≤ (b - a) / (a + δ) := by
    rw [← Real.log_div (by linarith) (by positivity), ← add_sub_add_right_eq_sub b a δ, ← div_sub_one (by positivity)]
    exact Real.log_le_sub_one_of_pos (div_pos (by linarith) (by positivity))
  have slower : δ ^ 2 * (Real.log (b + δ) - Real.log (a + δ)) ≤ η * (b - a) :=
    calc _ ≤ δ ^ 2 * ((b - a) / (a + δ)) := by gcongr
      _ ≤ η * (a + δ) * ((b - a) / (a + δ)) := by gcongr
      _ = η * (b - a) := by field_simp
  linarith [mul_nonneg h₀.le gap_nonneg]

/-- PAPER. Corollary 25.17, "in particular": the second condition implies `m ≥ 1` and the first one (Step 2 of the
proof); `N = 2^k`. -/
theorem first_condition_of_second {k δ m : ℕ} {η : ℝ} (hδ : 2 ≤ δ) (h₀ : 0 < η) (h₁ : η ≤ 1)
    (h : 3 * δ ^ 2 * Real.log (2 * δ * 2 ^ k / η) / η ≤ m) :
    1 ≤ m ∧ 3 * Real.log (2 * 2 ^ k) + 5 / 4 * δ ^ 2 * Real.log (m + δ) ≤ 2 * η * m := by
  obtain ⟨x, hx⟩ : ∃ x, Real.log (2 * δ * 2 ^ k / η) = x := ⟨_, rfl⟩
  have exp_eq : Real.exp x = 2 * δ * 2 ^ k / η := hx ▸ Real.exp_log (by positivity)
  have log_four_le : Real.log 4 ≤ x := hx ▸ by logs
  have log_le : Real.log (2 * 2 ^ k) ≤ x := hx ▸ by logs
  have le_div : δ ≤ δ / η := le_div_self (by positivity) h₀ h₁
  have div_le : δ / η ≤ Real.exp x / 2 := exp_eq ▸ by logs
  rw [hx] at h
  clear hx exp_eq
  have one_le : 1 ≤ x := by logs
  have four_le : (4 : ℝ) ≤ δ ^ 2 / η := by logs
  set m₀ := 3 * δ ^ 2 * x / η with hm₀
  have add_le : m₀ + δ ≤ Real.exp (3 * x) :=
    calc m₀ + δ ≤ 4 * δ ^ 2 * x / η := hm₀ ▸ by logs
      _ ≤ x * Real.exp (2 * x) := by logs
      _ ≤ Real.exp (3 * x) := by logs
  have at_m₀ : 3 * Real.log (2 * 2 ^ k) + 5 / 4 * δ ^ 2 * Real.log (m₀ + δ) ≤ 2 * η * m₀ :=
    calc _ ≤ 3 * x + 5 / 4 * δ ^ 2 * (3 * x) := by gcongr; exact (Real.log_le_iff_le_exp (by positivity)).2 add_le
      _ = 3 * x + 15 / 4 * δ ^ 2 * x := by ring
      _ ≤ 6 * δ ^ 2 * x := by logs
      _ = 2 * η * m₀ := by
        rw [hm₀]
        field_simp
        ring
  have in_range : δ ^ 2 / η ≤ m₀ :=
    calc δ ^ 2 / η ≤ 3 * x * (δ ^ 2 / η) := le_mul_of_one_le_left (by positivity) (by linarith)
      _ = m₀ := by rw [hm₀]; ring
  have increases := monotoneOn_gap (by positivity) h₀ in_range (in_range.trans h) h
  exact ⟨(Nat.one_le_cast (α := ℝ)).1 (by linarith), by linarith⟩

/-- Corollary 25.17. -/
theorem exists_isCertificate {U : HermitianLattice (EN k) (Fin δ)} [U.Full] (hδ : 2 ≤ δ) {𝒲 : Finset U.Saturated}
    (h𝒲 : ∀ W, W ∈ 𝒲 ↔ ∃ t, U.IsGe t W) (h₀ : 0 < η) (h₁ : η ≤ 1)
    (h : 1 ≤ m ∧ 3 * Real.log (2 * 2 ^ k) + 5 / 4 * δ ^ 2 * Real.log (m + δ) ≤ 2 * η * m ∨
      3 * δ ^ 2 * Real.log (2 * δ * 2 ^ k / η) / η ≤ m) : ∃ φ, U.IsCertificate 𝒲 η m φ := by
  obtain ⟨hm, first⟩ := h.elim id (first_condition_of_second hδ h₀ h₁)
  refine exists_isCertificate_of_forms hδ h𝒲 h₀ h₁ hm fun g g₀ g₁ => ?_
  obtain ⟨W, rk_eq⟩ := U.degree.exists_rk g (g₁.le.trans U.rk_fin.ge)
  obtain ⟨_, ⟨⟨φ, integral, rfl⟩, -⟩, -, -, le⟩ := duality_forms (smul_ω_ne_zero hm g₀ g₁.le) (isFlagFor_const m rk_eq)
  exact ⟨φ, integral, le.trans (add_le_add_right ((U.log_error_smul_ω_le g₀ g₁ m).trans first) _)⟩

/-- The exponent `m = ⌈12 δ² N log (8 δ N²)⌉` of the second proof of Corollary 24.8, for `N = 2^k`. -/
noncomputable abbrev dualityExponent (k δ : ℕ) : ℕ := ⌈12 * δ ^ 2 * 2 ^ k * Real.log (8 * δ * (2 ^ k) ^ 2)⌉₊

/-- Second proof of Corollary 24.8: `m ≥ δ²`. -/
private theorem sq_le_dualityExponent (hδ : 1 ≤ δ) : δ ^ 2 ≤ dualityExponent k δ := by
  have one_le_log : 1 ≤ Real.log (8 * δ * (2 ^ k) ^ 2) := by logs
  refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))
  calc ((δ ^ 2 : ℕ) : ℝ) = 1 * δ ^ 2 * 1 * 1 := by simp
    _ ≤ 12 * δ ^ 2 * 2 ^ k * Real.log (8 * δ * (2 ^ k) ^ 2) := by
        gcongr
        exacts [by norm_num, one_le_pow₀ one_le_two]

/-- Second proof of Corollary 24.8, for one lattice `V = U_S`: the terms of its canonical filtration, and a certificate
that `p_V ≤ p_𝒲 + 3 η_U / 4`, which the algorithm of Proposition 24.1 (a) accepts. -/
private theorem LatData.exists_claim [Part3.Apps] (V : LatData (EN k) (Fin δ)) (hδ : 2 ≤ δ) :
    ∃ c : Claim (EN k) δ, c.Accepted V (etaU k) ∧ c.𝒲 = V.lat.termSpans ∧ c.m = dualityExponent k δ ∧
      c.OfTerms V (3 / 4 * etaU k) c.m := by
  have eta_eq : (3 / 4 * etaU k : ℝ) = 1 / (4 * 2 ^ k) := by
    rw [etaU]
    push_cast
    field_simp
  have terms (W) : W ∈ V.lat.satSet V.lat.termSpans ↔ ∃ t, V.lat.IsGe t W := by
    rw [← W.saturatedCut_span, HermitianLattice.saturatedCut_mem_satSet, mem_termSpans]
    exact exists_congr fun _ => V.lat.eq_ge_iff _
  have large : 3 * δ ^ 2 * Real.log (2 * δ * 2 ^ k / (3 / 4 * etaU k)) / (3 / 4 * etaU k) ≤ dualityExponent k δ := by
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    rw [eta_eq]
    field_simp
    ring_nf
  obtain ⟨φ, certificate⟩ := exists_isCertificate hδ terms (by rw [eta_eq]; positivity)
    (by rw [eta_eq, div_le_one (by positivity)]; linarith [one_le_pow₀ (n := k) (one_le_two (α := ℝ))]) (.inr large)
  have cert := Certificate.of_isCertificate certificate
  have members := Claim.𝒲_basisOf V V.lat.termSpans (dualityExponent k δ) fun g => (yM _ _)ᵀ * φ g.1 * yM _ _
  rw [← members] at cert
  have accepted := Claim.accepted_of_certificate etaU_pos etaU_le_one cert (sq_le_dualityExponent (by omega))
    (List.forall_mem_map.2 fun _ _ => (basisOf_spec _).1)
  exact ⟨_, accepted, members, rfl, congrArg _ members.symm, members.symm ▸ nodup_termSpans,
    members.symm ▸ fun _ => mem_termSpans.1, le_rfl, cert⟩

/-- The second proof of Corollary 24.8, over `𝓞_N`: Verify accepts the terms of the canonical filtrations of the `U_S`
with certificates of the exponent `⌈12 δ² N log (8 δ N²)⌉`, and the empty string if `δ = 1`; by Theorem 24.5
(`chain_eq`) the candidates at the vertices are the terms of the canonical filtration of `U`. -/
theorem LatData.exists_verify [Part3.Apps] {β : Type} (U : LatData (EN k) (Fin δ))
    (tr : Submodule (EN k) (Fin δ → EN k) → β) (hδ : 1 ≤ δ) :
    ∃ π : List (Claim (EN k) δ), U.Verify tr (U.lat.termSpans.map tr) (Claim.written π) ∧
      List.Forall₂ (fun A c => c.𝒲 = (U.modif A).lat.termSpans ∧ c.m = dualityExponent k δ ∧
        c.OfTerms (U.modif A) (3 / 4 * etaU k) c.m) (Echelon.proper δ) π := by
  rcases hδ.eq_or_lt with rfl | h2
  · exact ⟨[], by simp [Verify, termSpans_of_eq_one, Claim.written], proper_one ▸ .nil⟩
  choose c accepts terms using fun A => (U.modif A).exists_claim h2
  have accepted : List.Forall₂ (fun A c => c.Accepted (U.modif A) (etaU k)) (proper δ) ((proper δ).map c) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun A _ => accepts A)
  refine ⟨(proper δ).map c, ?_, List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun A _ => terms A)⟩
  rw [← LatData.chain_eq h2 accepted.length_eq fun _ hp => List.forall₂_zip accepted hp]
  exact verify_written h2.ne' accepted

private theorem LatData.exists_out_verify [Part3.Apps] (U : LatData (EN k) (Fin δ)) {β : Type} [Enc β]
    (tr : Submodule (EN k) (Fin δ → EN k) → β) (Y π) : ∃ b, (U.verify (S := noInterface) tr Y π).Out ⊤ b :=
  have finite := verify_wp (U := U) (tr := tr) (S := noInterface) (E := .det nofun 0) Fn.good_det 1 Y π
  (Alg.exists_out_det one_ne_zero (ne_top_of_le_ne_top (by finiteness) finite)).imp fun _ out => out.mono nofun

/-- PAPER. Corollary 24.8, second proof (Section 25.6), over `𝓞_N`: if `Z` lists the terms of the canonical filtration
of `U`, then Verify accepts `Z` with the string that consists of one part `c` for each subspace `S` with basis `A`, in
the order of Construction 24.6: the terms of the canonical filtration of `V = U_S` and a certificate that
`p_V ≤ p_𝒲 + 3 η_U / 4` with the printed exponent. For `δ = 1` the string is empty. -/
theorem LatData.accepts_terms [Part3.Apps] {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (hδ : 1 ≤ δ) {β : Type} [Enc β]
    (tr : Submodule (EN k) (Fin δ → EN k) → β) {Z : List (Submodule (EN k) (Fin δ → EN k))}
    (terms : ∀ S, S ∈ Z ↔ Part3.IsStep U S)
    (sorted : Z.Pairwise fun S S' : Submodule (EN k) (Fin δ → EN k) =>
      Module.finrank (EN k) S < Module.finrank (EN k) S') :
    ∃ π : List (Claim (EN k) δ), (δ = 1 → Claim.written π = []) ∧
      (∀ b, (U.verify (S := noInterface) tr (Z.map tr) (Claim.written π)).Out ⊤ b ↔ b = true) ∧
      List.Forall₂ (fun A c => ∀ V, (U.residueText.bind fun r => U.modifText (S := noInterface) r A).Out ⊤ V →
        (∀ S, S ∈ c.𝒲 ↔ Part3.IsStep V.1 S) ∧ c.bases = c.𝒲.map V.1.basisOf ∧
        c.m = ⌈12 * δ ^ 2 * 2 ^ k * Real.log (8 * δ * (2 ^ k) ^ 2)⌉₊ ∧ Part3.Certifies c V.1 (3 / 4 * etaU k))
        (Echelon.after 0) π := by
  obtain rfl : Z = U.lat.termSpans := eq_termSpans terms sorted
  obtain ⟨π, accepted, parts⟩ := U.exists_verify tr hδ
  have only (b) (out : (U.verify (S := noInterface) tr _ (Claim.written π)).Out ⊤ b) : b = true :=
    ((verify_abides _ _).sure b out).2 accepted
  obtain ⟨b, halts⟩ := U.exists_out_verify tr (U.lat.termSpans.map tr) (Claim.written π)
  refine ⟨π, fun one => ?_, fun b' => ⟨only b', fun e => e ▸ only b halts ▸ halts⟩, parts.imp ?_⟩
  · exact ((ite_eq_left one).mp accepted).2
  · rintro A c ⟨members, exponent, written⟩ V out
    obtain rfl : V = (U.modif A, U.frame A) := ((U.plain_residueText.bind (U.plain_modifText A)).out ..).1 out
    exact ⟨fun S => members ▸ mem_termSpans.trans Part3.isStep_iff.symm, written.written, exponent,
      Part3.certifies_iff.2 written.cert⟩

/-- The second proof of Corollary 24.8, over `𝓞_N`, with the bit length of `π`: as in Step 2 of the proof of Theorem A,
fewer than `4 δ 2^(δ²/4)` parts, each bounded by Proposition 24.1 (b). -/
private theorem exists_cert_over {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {β : Γ.ι → Type}
    (tr : ∀ i, Submodule (EN (k i)) (Fin (δ i) → EN (k i)) → β i)
    (hδ : ∀ i, 1 ≤ δ i) (hU : Poly Γ U) (hm : PBd Γ fun i => (2 + dualityExponent (k i) (δ i)) ^ δ i ^ 2) :
    ∃ m, PBd Γ m ∧ ∀ i, ∃ π, leafCount π ≤ m i ∧ (U i).Verify (tr i) ((U i).lat.termSpans.map (tr i)) π := by
  obtain ⟨n, hn, le⟩ := Small.parts (η := fun i => 3 / 4 * etaU (k i)) hδ (hU.lat_degree hδ)
    (LatData.poly_T hU).enum_of_matrix hU hm
  exact ⟨n, hn, fun i => have ⟨l, accepted, parts⟩ := (U i).exists_verify (tr i) (hδ i)
    ⟨_, le i _ ⟨l, parts.imp fun _ _ part => part.2.1 ▸ part.2.2, rfl⟩, accepted⟩⟩

/-- The exponent of the certificates is at most `(2kn)^C`, as `m_♯` in Step 2 of the proof of Theorem A. -/
private theorem exponent_le {M : ℕ} (hM : 2 ≤ M) (h : δ * 2 ^ k ≤ M) : 2 + dualityExponent k δ ≤ M ^ 10 := by
  have cube : dualityExponent k δ ≤ 96 * (δ * 2 ^ k) ^ 3 := Nat.ceil_le.2 (by logs)
  calc _ ≤ 2 * M ^ 3 + 96 * M ^ 3 := add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (cube.trans (by gcongr))
    _ ≤ 2 ^ 7 * M ^ 3 := by omega
    _ ≤ M ^ 7 * M ^ 3 := by gcongr
    _ = _ := by ring

/-- The second proof of Corollary 24.8: the bound in the size of the situation, without Theorem 14.1. -/
theorem exists_cert_of_duality {Γ : Ctx} {x : Γ.ι → FiltQuery} (hx : ∀ i, (x i).Valid) (hk : ∀ i, 1 ≤ (x i).k)
    (hp : Poly Γ x) (hm : PBd Γ fun i => (2 * (x i).k * (x i).n) ^ (x i).k ^ 2) :
    ∃ m, PBd Γ m ∧ ∀ i, ∃ π, leafCount π ≤ m i ∧ (hx i).Verify (filtrationOf (x i).q.G) π := by
  simp only [← FiltQuery.Valid.map_under (hx _)]
  refine exists_cert_over (fun i => (hx i).under) (fun i => (hx i).one_le_overRank (hk i))
    (.overO (hp.un_filtQuery_n hx hk) (FiltQuery.poly_q hp)) ((hm.pow 40).of_le fun i => ?_)
  obtain ⟨degree_le, -, rank_le⟩ := (hx i).bounds
  have two_le : 2 ≤ 2 * (x i).k * (x i).n :=
    (Nat.le_mul_of_pos_right 2 (hk i)).trans (Nat.le_mul_of_pos_right _ ((Nat.two_pow_pos _).trans_le degree_le))
  refine (Nat.pow_le_pow_left (exponent_le two_le (Nat.mul_le_mul rank_le degree_le)) _).trans ?_
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.pow_le_pow_left rank_le 2])

/-- Corollary 24.8, second proof (Section 25.6): the statement of `exists_certificate` without Theorem 14.1. -/
theorem exists_certificate_of_duality : ∃ᵈ C : ℕ, ∀ (x : ModLat) (β : ℕ), leafCount x ≤ β → ∃ π : x.1.Cert,
    leafCount π ≤ (2 * x.1.k * x.1.n) ^ (C * x.1.k ^ 2) * β ^ C ∧ x.2.1.Verify (filtrationOf x.1.q.G) π :=
  have ⟨_, hK, le⟩ :=
    exists_cert_of_duality (Γ := modLats fun n k => (2 * k * n) ^ k ^ 2) (fun x => x.2.1) (fun x => x.2.2)
    poly_modLats pbd_modLats
  have ⟨C, hC⟩ := hK.exists_mul_pow (by decide) ModLat.large
  ⟨C, fun x _ hβ => (le x).imp fun _ => And.imp_left fun short => (short.trans (hC x)).trans <| by
    rw [mul_comm C, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hβ) _⟩

end QL
