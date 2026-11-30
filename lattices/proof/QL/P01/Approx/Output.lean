/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.WeylLattice.Duality
import QL.P01.Constants
public import QL.P01.Data.Poly.Relative
import QL.Poly.Tactic.Enc.Derive
import QL.P01.Boot.Params
public import QLStatement.P01.Lemmas.Three.Slack
public import QL.P01.Zero.Trusted.Facts
import QL.Num.Logs.Basic
public import QL.Lattice.Hermitian.Filtration.Canonical
import QL.Lattice.Slope.PolygonOf

/-! # The output of Approx: parts (a) to (c) of Theorem 14.1, the number m_*, the encoding

The unnamed constant C of these parts has the values that the proof of Theorem 17.16 gives. -/

public section

namespace QL

open Module NumberField Real Boot

namespace Part3

variable {k δ C : ℕ} {U : LatData (EN k) (Fin δ)}

/-- The trusted notion of a certificate, in the bases `(y_Q)`. -/
theorem certifies_iff {c : Claim (EN k) δ} {η : ℝ} :
    Certifies c U η ↔ Certificate U.lat (U.lat.satSet c.𝒲) η c.m c.φ :=
  ⟨fun ⟨_, h, forms⟩ => funext forms ▸ .of_isCertificate h, Certificate.exists_isCertificate⟩

/-- The terms of the canonical filtration are the saturated submodules whose points are vertices of `p_U`. -/
theorem isStep_iff {S} : IsStep U S ↔ U.lat.IsTerm (U.lat.saturatedCut S) := by
  rw [U.lat.isTerm_iff_isVertex.1, U.lat.rk_eq_card, Fintype.card_fin]
  rfl

variable {η : ℚ} {o : Approx.Output U}

/-- `first` spans the least nonzero member of the chain. -/
theorem Approximates.first_spec (h : Approximates C U η o) (hU : (⊤ : Submodule (EN k) (Fin δ → EN k)) ≠ ⊥) :
    o.first ∈ o.𝒲 ∧ o.first ≠ ⊥ ∧ ∀ S ∈ o.𝒲, S ≠ ⊥ → o.first ≤ S := by
  obtain ⟨-, top_mem, increasing⟩ := h.chain
  obtain ⟨Y, found⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun S => decide (S ≠ ⊥))).2 ⟨⊤, top_mem, decide_eq_true hU⟩)
  obtain rfl : o.first = Y := congrArg (·.getD ⊤) found
  obtain ⟨ne, before, after, split, zero⟩ := List.find?_eq_some_iff_append.1 found
  refine ⟨List.mem_of_find?_eq_some found, of_decide_eq_true ne, fun S mem nonzero => ?_⟩
  obtain earlier | same | later : S ∈ before ∨ S = o.first ∨ S ∈ after := by simpa [split] using mem
  · exact absurd (by simpa using zero S earlier) nonzero
  · exact same.ge
  · exact (List.rel_of_pairwise_cons (List.pairwise_append.1 (split ▸ increasing)).2.1 later).le

/-- As the chain consists of terms, p_𝒲(1) = μ(Y₁) (proof of Proposition 23.5). -/
theorem Approximates.polygon_one (h : Approximates C U η o) (hU : (⊤ : Submodule (EN k) (Fin δ → EN k)) ≠ ⊥) :
    U.lat.polygonOf (U.lat.satSet o.𝒲) 1 = U.lat.metric.submoduleSlope (U.lat.intersection o.first) := by
  obtain ⟨mem, ne, least⟩ := h.first_spec hU
  have cert := h.certificate.1 ▸ certifies_iff.1 h.certificate.2
  have pos : ⊥ < U.lat.saturatedCut o.first := Ne.bot_lt (mt HermitianLattice.saturatedCut_eq_bot.1 ne)
  have term : ∀ W ∈ U.lat.satSet o.𝒲, U.lat.IsTerm W := fun W hW => by
    obtain ⟨S, hS, rfl⟩ := HermitianLattice.mem_satSet.1 hW
    exact isStep_iff.1 (h.terms S hS)
  have first_le : ∀ W ∈ U.lat.satSet o.𝒲, ⊥ < W → U.lat.saturatedCut o.first ≤ W := fun W hW pos => by
    obtain ⟨S, hS, rfl⟩ := HermitianLattice.mem_satSet.1 hW
    rw [← Sat.span_le_span, HermitianLattice.span_saturatedCut,
      HermitianLattice.span_saturatedCut]
    exact least S hS (mt HermitianLattice.saturatedCut_eq_bot.2 pos.ne')
  rw [HermitianLattice.polygonOf, U.lat.degree.polygonOf_eq_of_isTerm cert.bot cert.top term cert.bot
    (HermitianLattice.saturatedCut_mem_satSet.2 mem) pos first_le (U.lat.degree.rk_bot.le.trans zero_le_one)
    (U.lat.degree.rk_bot.ge.trans_lt (U.lat.degree.rk_strictMono pos)), U.lat.degree.rk_bot,
      U.lat.degree.deg_bot,
    U.lat.degree_slope_bot]
  simp [HermitianLattice.saturatedCut]

end Part3

theorem Claim.𝒲_basisOf {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (l : List (Submodule (EN k) (Fin δ → EN k))) (m φ) :
    Claim.𝒲 ⟨l.map U.basisOf, m, φ⟩ = l := by
  simp [Claim.𝒲, Function.comp_def, (LatData.basisOf_spec _).2]

namespace Const

/-- A number with e^(C_M + 3) ≤ 2^(C - 1). -/
@[expose] def CD : ℕ := 13 * (CM + 3) / 9 + 2

/-- The exponent in the bound (2N)^C for the numbers D and the dimensions in Proposition 23.5. -/
@[expose] def CPlane : ℕ := 272 * CD

/-- The constant in m_* and m_♯ and in part (c) of Theorem 14.1. -/
@[expose] def CR : ℕ := 68 * CD + 4 * Cm + Cc + 1

theorem lt_CD : CM + 4 < CD := by
  obtain ⟨-, -, -, -, -, value⟩ := values
  unfold CD
  omega

theorem CD_le_CR : CD ≤ CR := by unfold CR; omega

theorem four_le_CR : 4 ≤ CR := by unfold CR CD; omega

end Const

/-- The bound for the dimensions in the proof of Theorem 14.1: `m_*` with its two constants named apart. -/
@[expose] noncomputable def mDim (N δ : ℕ) (η : ℝ) : ℕ :=
  ⌈(2 * N / η) ^ ((Const.CM + 4) * δ ^ 2) * 2 ^ (Const.CD * δ ^ 4)⌉₊

variable {N δ : ℕ}

theorem mDim_mono {N' δ' : ℕ} {η η' : ℝ} (h₀ : 0 < η) (h : 2 * N / η ≤ 2 * N' / η') (one_le : 1 ≤ 2 * N' / η')
    (hδ : δ ≤ δ') : mDim N δ η ≤ mDim N' δ' η' := by
  refine Nat.ceil_mono (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact (pow_le_pow_left₀ (by positivity) h _).trans (pow_le_pow_right₀ one_le (by gcongr))
  · exact pow_le_pow_right₀ one_le_two (by gcongr)

namespace Part3

variable {C C' k : ℕ} {η : ℚ} (h₀ : 0 < η)
include h₀

theorem mStarOver_pos : 0 < mStarOver C k δ η := Nat.ceil_pos.2 (by positivity)

variable (h₁ : η ≤ 1)
include h₁

private theorem le_base : (2 * 2 ^ k : ℝ) ≤ 2 * 2 ^ k / η := le_div_self (by positivity) (mod_cast h₀) (mod_cast h₁)

private theorem one_le_base : (1 : ℝ) ≤ 2 * 2 ^ k / η :=
  (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two)).trans (le_base h₀ h₁)

theorem pow_mul_pow_le_mStarOver {a b : ℕ} (ha : a ≤ C * δ ^ 2) (hb : b ≤ C * δ ^ 4) :
    (2 * 2 ^ k / η : ℝ) ^ a * 2 ^ b ≤ mStarOver C k δ η := by
  refine le_trans ?_ (Nat.le_ceil _)
  gcongr
  exacts [one_le_base h₀ h₁, one_le_two]

theorem mStarOver_mono (h : C ≤ C') : mStarOver C k δ η ≤ mStarOver C' k δ η :=
  Nat.ceil_le.2 (pow_mul_pow_le_mStarOver h₀ h₁ (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_right _ h))

theorem mDim_le_mStarOver : mDim (2 ^ k) δ η ≤ mStarOver Const.CR k δ η := by
  rw [mDim, Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat]
  exact pow_mul_pow_le_mStarOver h₀ h₁ (Nat.mul_le_mul_right _ (Const.lt_CD.le.trans Const.CD_le_CR))
    (Nat.mul_le_mul_right _ Const.CD_le_CR)

theorem pow_mul_two_pow_le_mStarOver {a b : ℕ} (ha : a ≤ C * δ ^ 2) (hb : b ≤ C * δ ^ 4) :
    (2 * 2 ^ k) ^ a * 2 ^ b ≤ mStarOver C k δ η := by
  have le : (2 * 2 ^ k : ℝ) ^ a * 2 ^ b ≤ (2 * 2 ^ k / η) ^ a * 2 ^ b := by
    gcongr
    exact le_base h₀ h₁
  exact_mod_cast le.trans (pow_mul_pow_le_mStarOver h₀ h₁ ha hb)

/-- m_* is an upper bound for the dimensions in Proposition 23.5 (b) (proof of Theorem 14.1). -/
theorem pow_CPlane_le_mStarOver (hδ : 2 ≤ δ) : (2 * 2 ^ k) ^ Const.CPlane ≤ mStarOver Const.CR k δ η := by
  have exponent : Const.CPlane ≤ Const.CR * δ ^ 2 :=
    calc Const.CPlane ≤ Const.CR * 2 ^ 2 := by unfold Const.CR Const.CPlane; omega
      _ ≤ Const.CR * δ ^ 2 := by gcongr
  simpa using pow_mul_two_pow_le_mStarOver h₀ h₁ exponent (Nat.zero_le _)

/-- The assertions (a) to (c) of Theorem 14.1 remain true if the constant is increased. -/
theorem Approximates.mono {U : LatData (EN k) (Fin δ)} {o : Approx.Output U} (h : Approximates C U η o)
    (le : C ≤ C') : Approximates C' U η o := by
  have hδ : (1 : ℝ) ≤ δ := mod_cast one_le_two.trans (certifies_iff.1 h.certificate.2).two_le
  have log_nonneg : 0 ≤ log (2 * δ * 2 ^ k / η) := log_nonneg ((one_le_base (k := k) h₀ h₁).trans (by gcongr; linarith))
  exact { h with
    exponent := ⟨h.exponent.1, h.exponent.2.trans (Nat.ceil_mono (by gcongr))⟩
    scale := h.scale.trans (by gcongr) }

end Part3

private theorem Boot.Setting.two_mul_add_one_le {η : ℝ} (P : Setting Const.boot N δ η) :
    (2 * P.D + 1 : ℝ) ≤ (2 * N / η) ^ (Const.CM + 3) * 2 ^ (Const.CD * δ ^ 2) := by
  obtain ⟨b, CD_eq, le_b⟩ : ∃ b, Const.CD = b + 1 ∧ 13 * (Const.CM + 3) ≤ 9 * b :=
    ⟨13 * (Const.CM + 3) / 9 + 1, rfl, by omega⟩
  have log_D := P.log_D_le
  have four_mul : (2 * P.D + 1 : ℝ) ≤ P.D * 2 ^ δ ^ 2 := by logs [P.M_pos, P.M_le_D, P.two_le_δ]
  rw [CD_eq]
  change _ ≤ (Const.CM + 3 : ℝ) * _ at log_D
  generalize Const.CM = c at *
  logs [P.η_pos, P.one_le_N]

/-- `mDim` is an upper bound for N (2D + 1)^(δ²) (proof of Theorem 14.1). -/
theorem Boot.Setting.mul_pow_le_mDim {η : ℝ} (P : Setting Const.boot N δ η) :
    N * (2 * P.D + 1) ^ δ ^ 2 ≤ mDim N δ η := by
  have N_le : (N : ℝ) ≤ 2 * N / η := by logs [P.η_pos, P.η_le_one]
  refine Nat.cast_le.1 (le_trans ?_ (Nat.le_ceil _))
  have D_le := P.two_mul_add_one_le
  generalize Const.CM = c, Const.CD = c' at *
  logs [P.one_le_N, P.two_le_δ, P.η_pos]

/-- For δ = 4 and η = 1 the number `mDim` is at most (2N)^C, with C = `Const.CPlane`. -/
theorem mDim_plane_le (hN : 1 ≤ N) : mDim N 4 1 ≤ (2 * N) ^ Const.CPlane := by
  have one_le : (1 : ℝ) ≤ N := mod_cast hN
  rw [mDim, div_one, Nat.ceil_le, Const.CPlane, show 272 * Const.CD = Const.CD * 4 ^ 2 + Const.CD * 4 ^ 4 by omega,
    pow_add]
  push_cast
  gcongr
  exacts [by linarith, Const.lt_CD.le, by linarith]

open Approx

attribute [fields] instEncOutput

theorem PolyEnum.inner {Γ : Ctx} {δ : Γ.ι → ℕ} (h : PolyEnum Γ fun i => Fin (δ i)) : PolyEnum Γ fun i => Inner (δ i) :=
  .subtype h ((Poly.const 0).nat_lt Poly.var.fin_val)

theorem Poly.output_first {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {o : ∀ i, Output (U i)}
    (hk : PolyU Γ fun i => 2 ^ k i) (rank : PolyEnum Γ fun i => Fin (δ i)) (hU : Poly Γ U) (h : Poly Γ o) :
    Poly Γ fun i => (U i).hold (o i).first := by
  have one := en_one hk
  have nonzero {P} : Poly (Γ.ext (fun i => (U i).Sub) P) fun p => p.2.1.span ≠ ⊥ :=
    ((sub_rank hk.weaken rank.weaken var).toPoly.ne (const 0)).congr_iff fun _ => Submodule.finrank_eq_zero.not
  exact ((Output.poly_held h).list_find? nonzero.decide).option_getD (data_hold hk rank hU (sub_top one rank))

end QL
