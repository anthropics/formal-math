/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.Assembly.Matrix
import Zeta23.Assembly.Inputs
import Zeta23.Defs.Counting
import Zeta23.PrimeSideTemp

/-!
# §6 Window bookkeeping and fixed-`T` concrete seams (Parts F0–F1)

* Part F0 (`Windows`): interval additivity of `N`, `N_d`, `N₀*`, `N₀ˢ` and the set-level
  boundary inequalities for `I′ = (T − D₀, 2T + D₀]`.
* Part F1 (`FixedTConcrete`): `seamA`, `seamA_BC`, and `seamB` for the concrete matrices
  `Ĝ = P.hat T (Z.Gz P T)` and `G̃ = P.tilde T (Z.Gz P T)`.
-/

noncomputable section

open Matrix RHLinalg

namespace Zeta23
namespace Assembly

/-! ### F0.  Window bookkeeping for an abstract `ZeroConfig` (interval additivity; the four
"set-level" facts of prop:zeroside-rank / prop:zeroside:
`s₁+s₂ ≤ N₀*(T,2T) + N(I′∖I)`, `s₁ ≤ N₀ˢ(T,2T) + N(I′∖I)`, `#𝒵(I′) ≤ N_d(T,2T) + N(I′∖I)`,
`N(I′) = N(T,2T) + N(I′∖I)`, where `N(I′∖I) := N(T−D₀,T) + N(2T,2T+D₀)`). -/

section Windows
open Set

variable (Z : ZeroConfig)

lemma window_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Z.window a c = Z.window a b ∪ Z.window b c :=
  Z.window_union hab hbc

lemma window_disjoint (a b c : ℝ) : Disjoint (Z.window a b) (Z.window b c) :=
  Z.window_disjoint a b c

/-- Interval additivity of `N` (with multiplicity). -/
theorem N_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : Z.N a c = Z.N a b + Z.N b c :=
  Z.N_add hab hbc

/-- Interval additivity of `N_d`. -/
theorem Nd_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : Z.Nd a c = Z.Nd a b + Z.Nd b c := by
  unfold ZeroConfig.Nd
  rw [window_union Z hab hbc, Set.ncard_union_eq (window_disjoint Z a b c)
    (Z.window_finite a b) (Z.window_finite b c)]

/-- Interval additivity of `N₀*`. -/
theorem N0star_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Z.N0star a c = Z.N0star a b + Z.N0star b c := by
  unfold ZeroConfig.N0star
  rw [window_union Z hab hbc, Set.union_inter_distrib_right,
    Set.ncard_union_eq ((window_disjoint Z a b c).mono inter_subset_left inter_subset_left)
    ((Z.window_finite a b).subset inter_subset_left) ((Z.window_finite b c).subset inter_subset_left)]

/-- Interval additivity of `N₀ˢ`. -/
theorem N0s_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Z.N0s a c = Z.N0s a b + Z.N0s b c := by
  unfold ZeroConfig.N0s
  rw [window_union Z hab hbc, Set.union_inter_distrib_right, Set.union_inter_distrib_right,
    Set.ncard_union_eq (((window_disjoint Z a b c).mono inter_subset_left inter_subset_left).mono
      inter_subset_left inter_subset_left)
    (((Z.window_finite a b).subset inter_subset_left).subset inter_subset_left)
    (((Z.window_finite b c).subset inter_subset_left).subset inter_subset_left)]

variable (T : ℝ)

lemma D0_nonneg : 0 ≤ D0 T := Real.sqrt_nonneg _

variable {T}

/-- "`N(I′) = N(T,2T) + N(I′∖I)`" (proof of prop:zeroside-rank). -/
theorem NIprime_eq (hT : 0 ≤ T) : Z.NIprime T = Z.N T (2 * T) + NII Z T := by
  unfold ZeroConfig.NIprime NII
  have h0 := D0_nonneg T
  rw [N_add Z (b := T) (by linarith) (by linarith), N_add Z (a := T) (b := 2 * T) (by linarith) (by linarith)]
  ring

/-- `𝒮₁ ∪ 𝒮₂ = 𝒵(I′) ∩ {β = 1/2}` (every zero has `m_ρ ≥ 1`), hence
"`s₁ + s₂` = number of distinct on-line zeros with ordinate in `I′`" `= N₀*(T−D₀, 2T+D₀)`. -/
theorem s1_add_s2_eq : Z.s1 T + Z.s2 T = Z.N0star (T - D0 T) (2 * T + D0 T) := by
  unfold ZeroConfig.s1 ZeroConfig.s2 ZeroConfig.N0star
  have hfin : (Z.ZIprime T ∩ ZeroConfig.onLine).Finite :=
    (Z.window_finite _ _).subset inter_subset_left
  have hdisj : Disjoint (Z.S1 T) (Z.S2 T) := by
    rw [Set.disjoint_left]
    rintro ρ ⟨_, h1⟩ ⟨_, h2⟩
    simp only [ZeroConfig.simple, mem_ofPred_eq] at h1 h2
    omega
  have hunion : Z.S1 T ∪ Z.S2 T = Z.ZIprime T ∩ ZeroConfig.onLine := by
    ext ρ
    simp only [ZeroConfig.S1, ZeroConfig.S2, ZeroConfig.simple, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rintro ⟨h1, h2⟩
      have : 1 ≤ Z.mult ρ := Z.one_le_mult ρ (Z.window_subset_carrier _ _ h1)
      rcases this.eq_or_lt with h | h
      · exact Or.inl ⟨⟨h1, h2⟩, h.symm⟩
      · exact Or.inr ⟨⟨h1, h2⟩, h⟩
  rw [← Set.ncard_union_eq hdisj (hfin.subset (hunion ▸ subset_union_left))
    (hfin.subset (hunion ▸ subset_union_right)), hunion]
  rfl

/-- "`s₁ + s₂ ≤ N₀*(T,2T) + N(I′∖I)`" (proof of prop:zeroside-rank). -/
theorem s1_add_s2_le (hT : 0 ≤ T) : Z.s1 T + Z.s2 T ≤ Z.N0star T (2 * T) + NII Z T := by
  rw [s1_add_s2_eq]
  have h0 := D0_nonneg T
  rw [N0star_add Z (b := T) (by linarith) (by linarith),
    N0star_add Z (a := T) (b := 2 * T) (by linarith) (by linarith)]
  unfold NII
  have h1 := (Z.N0star_le_Nd (T - D0 T) T).trans (Z.Nd_le_N _ _)
  have h2 := (Z.N0star_le_Nd (2 * T) (2 * T + D0 T)).trans (Z.Nd_le_N _ _)
  omega

/-- "`s₁ ≤ N₀ˢ(T,2T) + N(I′∖I)`" (proof of prop:zeroside); `s₁ = N₀ˢ` over `I′` by definition. -/
theorem s1_le (hT : 0 ≤ T) : Z.s1 T ≤ Z.N0s T (2 * T) + NII Z T := by
  have hs1 : Z.s1 T = Z.N0s (T - D0 T) (2 * T + D0 T) := rfl
  have h0 := D0_nonneg T
  rw [hs1, N0s_add Z (b := T) (by linarith) (by linarith),
    N0s_add Z (a := T) (b := 2 * T) (by linarith) (by linarith)]
  unfold NII
  have c1 := Z.trivial_chain (T - D0 T) T
  have c2 := Z.trivial_chain (2 * T) (2 * T + D0 T)
  have h1 : Z.N0s (T - D0 T) T ≤ Z.N (T - D0 T) T := c1.1.trans (c1.2.1.trans c1.2.2.1)
  have h2 : Z.N0s (2 * T) (2 * T + D0 T) ≤ Z.N (2 * T) (2 * T + D0 T) :=
    c2.1.trans (c2.2.1.trans c2.2.2.1)
  omega

/-- "`#𝒵(I′) ≤ N_d(T,2T) + N(I′∖I)`" (proof of prop:zeroside). -/
theorem card_ZIprime_le (hT : 0 ≤ T) : (Z.ZIprime T).ncard ≤ Z.Nd T (2 * T) + NII Z T := by
  have h : (Z.ZIprime T).ncard = Z.Nd (T - D0 T) (2 * T + D0 T) := rfl
  have h0 := D0_nonneg T
  rw [h, Nd_add Z (b := T) (by linarith) (by linarith),
    Nd_add Z (a := T) (b := 2 * T) (by linarith) (by linarith)]
  unfold NII
  have h1 := Z.Nd_le_N (T - D0 T) T
  have h2 := Z.Nd_le_N (2 * T) (2 * T + D0 T)
  omega

end Windows

/-! ### F1.  Fixed-`T` assembly with the concrete matrices `Ĝ = P.hat T (Z.Gz P T)` etc.

The inputs from prop:block (ZeroSide.lean) and prop:tail (Tail.lean) are packaged as the two
Prop-structures in `Zeta23/Assembly/Inputs.lean`, whose fields are exactly the statements those
files announce; they are discharged in those files' instantiation sections. -/

section FixedTConcrete

variable (Z : ZeroConfig) (P : Params) (T : ℝ)

-- `BlockInputs`, `TailInputs`, `NII` live in `Zeta23/Assembly/Inputs.lean` (shared with ZeroSide/Tail).

variable {Z P T}

lemma hat_add {m : Type*} (M N : Matrix m m ℂ) : P.hat T (M + N) = P.hat T M + P.hat T N := by
  simp [Params.hat, smul_add]

/-- **Seam A — [eq:zeroside-rank], explicit, for the concrete matrices.**  For `T ≥ 0`, with
`Ĝ := P.hat T (Z.Gz P T)`, `B₀ := θ₀/(aL)`, `N(I′∖I) = NII Z T`:
`4 tr Ĝ − ‖Ĝ‖_F² − 2N(T,2T) − 3N(I′∖I) − B₀(4 + 2‖Ĝ‖_F + B₀) ≤ N₀*(T,2T)`. -/
theorem seamA (hT : 0 ≤ T) (hB : BlockInputs Z P T) {θ₀ : ℝ} (hTl : TailInputs Z P T θ₀)
    (ha : 0 < P.a T) (hL : 0 < P.L T) :
    4 * rtrace (P.hat T (Z.Gz P T)) - frobSq (P.hat T (Z.Gz P T)) - 2 * (Z.N T (2 * T) : ℝ)
      - 3 * (NII Z T : ℝ)
      - θ₀ / (P.a T * P.L T) * (4 + 2 * Real.sqrt (frobSq (P.hat T (Z.Gz P T))) + θ₀ / (P.a T * P.L T))
      ≤ Z.N0star T (2 * T) := by
  obtain ⟨Pm, Qm, p, hPm, hQm, hdec, hrank, htrP, hpos, hcount⟩ := hB.hat
  obtain ⟨B, hB0, htrE, hfrE, hBle⟩ := hTl.hat
  -- Ĝ = Â + Ê
  have hGAE : P.hat T (Z.Gz P T) = P.hat T (Z.Az P T) + P.hat T (Z.Ez P T) := by
    rw [← hat_add]; congr 1; simp [ZeroConfig.Ez]
  have hB₀ : 0 ≤ θ₀ / (P.a T * P.L T) := div_nonneg hTl.theta_nonneg (mul_pos ha hL).le
  have hcore := zeroside_rank_core hdec hPm hQm hrank hpos htrP hcount
  have hpert := ctr_sub_frobSq_perturb 4 (by norm_num) hGAE hB₀ (htrE.trans hBle)
    (hfrE.trans (pow_le_pow_left₀ hB0 hBle 2))
  have hcount' : ((Z.s1 T + Z.s2 T : ℕ) : ℝ) ≤ (Z.N0star T (2 * T) : ℝ) + (NII Z T : ℝ) := by
    exact_mod_cast s1_add_s2_le Z hT
  have hNI : (Z.NIprime T : ℝ) = (Z.N T (2 * T) : ℝ) + (NII Z T : ℝ) := by
    exact_mod_cast NIprime_eq Z hT
  rw [hNI] at hcore
  exact N0star_lower_explicit hcount' hcore hpert

/-- **Seam A for Theorems B, C — [eq:zeroside2], for the concrete matrices.**  For `T ≥ 0` and
`θ ≥ θ₀`: `2 n₊^θ(G̃) − N(T,2T) − 2N(I′∖I) ≤ N₀ˢ(T,2T)` and `n₊^θ(G̃) − N(I′∖I) ≤ N_d(T,2T)`. -/
theorem seamA_BC (hT : 0 ≤ T) (hB : BlockInputs Z P T) {θ₀ θ : ℝ} (hTl : TailInputs Z P T θ₀)
    (hθ : θ₀ ≤ θ) (hGt : (P.tilde T (Z.Gz P T)).IsHermitian) :
    2 * (posIndexAbove hGt θ : ℝ) - (Z.N T (2 * T) : ℝ) - 2 * (NII Z T : ℝ) ≤ Z.N0s T (2 * T) ∧
      (posIndexAbove hGt θ : ℝ) - (NII Z T : ℝ) ≤ Z.Nd T (2 * T) := by
  obtain ⟨p, hAt, hpos, hrank, hcount⟩ := hB.tilde
  obtain ⟨hEt, heig⟩ := hTl.tilde
  have hGAE : P.tilde T (Z.Gz P T) = P.tilde T (Z.Az P T) + P.tilde T (Z.Ez P T) := by
    simp [Params.tilde, ← smul_add, ZeroConfig.Ez]
  have heig' : ∀ i, |hEt.eigenvalues i| ≤ θ := fun i => (heig i).trans hθ
  have h := zeroside_core hAt hEt heig' hpos hrank hcount
  rw [← posIndexAbove_congr hGt (hAt.add hEt) hGAE θ] at h
  have hNI : (Z.NIprime T : ℝ) = (Z.N T (2 * T) : ℝ) + (NII Z T : ℝ) := by
    exact_mod_cast NIprime_eq Z hT
  have hs1 : (Z.s1 T : ℝ) ≤ (Z.N0s T (2 * T) : ℝ) + (NII Z T : ℝ) := by exact_mod_cast s1_le Z hT
  have hcard : ((Z.ZIprime T).ncard : ℝ) ≤ (Z.Nd T (2 * T) : ℝ) + (NII Z T : ℝ) := by
    exact_mod_cast card_ZIprime_le Z hT
  have h2 : (posIndexAbove hGt θ : ℝ) ≤ ((Z.ZIprime T).ncard : ℝ) := by exact_mod_cast h.2
  constructor <;> linarith [h.1]

/-- **Seam B — the trace inputs in hat units, for the concrete matrices**, given the H-EF bridge
`Z.Gz P T = P.Gp T` (zero side = prime side, [eq:Gdef] "the two expressions agreeing by
Proposition prop:EF"), [eq:tr1]/[eq:tr2] at height `T` with constants `C₁, C₂`, and [eq:RvM] at `T`
in the form `Tℓ₁/2π ≤ N + R_N`:
`|tr Ĝ − N| ≤ C₁√X/a` (the taper constant cancels in the main term) and
`‖Ĝ‖_F² ≤ cλ N + cλ((K−1)N + K R_N)`, `K = (1 + C₂𝓔_T)/a²`, `cλ = 1/λ₁ + λ₁/3`. -/
theorem seamB (hGzGp : Z.Gz P T = P.Gp T) (ha : 0 < P.a T) (hL : 0 < P.L T) (hℓ₁ : 0 < ell1 T)
    {C₁ C₂ ET RN : ℝ}
    (htr1 : |P.trGtilde T - P.a T * P.L T * (Z.N T (2 * T) : ℝ)| ≤ C₁ * (P.L T * Real.sqrt (P.X T)))
    (hK : 0 ≤ 1 + C₂ * ET)
    (htr2 : P.trGtildeSq T - P.mainTr2 T ≤ C₂ * ET * P.mainTr2 T)
    (hRvM : T * ell1 T / (2 * Real.pi) ≤ (Z.N T (2 * T) : ℝ) + RN) :
    |rtrace (P.hat T (Z.Gz P T)) - (Z.N T (2 * T) : ℝ)| ≤ C₁ * Real.sqrt (P.X T) / P.a T ∧
    frobSq (P.hat T (Z.Gz P T)) ≤ (1 / P.lam1 T + P.lam1 T / 3) * (Z.N T (2 * T) : ℝ)
      + (1 / P.lam1 T + P.lam1 T / 3) * (((1 + C₂ * ET) / P.a T ^ 2 - 1) * (Z.N T (2 * T) : ℝ)
          + (1 + C₂ * ET) / P.a T ^ 2 * RN) := by
  rw [hGzGp, rtrace_hat, frobSq_hat, rtrace_tilde_Gp, frobSq_tilde_Gp]
  refine ⟨trGhat_sub_N_le ha hL htr1, ?_⟩
  have := frobGhat_le (T := T) (trG2 := P.trGtildeSq T) (N := (Z.N T (2 * T) : ℝ)) ha hL hℓ₁ hK
    (by simpa [Params.mainTr2] using htr2) hRvM
  simpa [Params.lam1] using this

end FixedTConcrete

end Assembly
end Zeta23

end
