/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.P02.AverageCase.Remarks
public import QL.P02.PartOne.ModuleEnd
import QL.P02.CoinsTime.ModuleText
import QL.P02.PartOne.End
import QL.Prob.Test.Solvers

/-! # Paper 2, after Theorem 10.2: module lattices of lower rank, by appending uniform rows to the instances -/

public section

namespace QL.P02

open Real Common Alg End Draw

section
variable {N d e m q p : ℕ} {β : ℝ}

/-- The distribution of `padDraw`. -/
@[expose] noncomputable def padLaw (N e m q p : ℕ) : PMF (MsisInst N e m q) :=
  .pi fun _ => .pi fun _ => .pi fun _ => (unifApx q p).map (↑)

theorem dist_padText (bd) (𝒪 : MsisOrc N (d + e) m q) (a : MsisInst N d m q) :
    (padText e p a).Dist (askLaws bd 𝒪.spec)
      ((padLaw N e m q p).bind fun w => 𝒪.clip bd fun i => Fin.append (a i) (w i)) :=
  .bind (Law.coined (.tab fun _ => .tab fun _ => .tab fun _ => (dist_unif q p).map _) fair_ask) fun _ _ =>
    .step_bind (dist_query _)

variable [NeZero q]

/-- Fact A.1 (a) for each appended coefficient. -/
theorem tv_padLaw : (padLaw N e m q p).totalVariation (uniformLaw _) ≤ m * (e * (N * 2⁻¹ ^ p)) := by
  have family {k : ℕ} {α : Type} [Fintype α] [Nonempty α] {μ : PMF α} {c}
      (h : μ.totalVariation (PMF.uniformOfFintype _) ≤ c) :
      (PMF.pi fun _ : Fin k => μ).totalVariation (PMF.uniformOfFintype _) ≤ k * c := by
    simpa only [PMF.pi_uniform, Fintype.card_fin] using PMF.tv_pi_le_card_mul fun _ : Fin k => h
  exact family (family (family (tv_unifMod q p)))

theorem success_padText (𝒪 : MsisOrc N (d + e) m q) :
    𝒪.success (ModuleSIS N (d + e) m q β) (uniformLaw _) - m * (e * (N * 2⁻¹ ^ p)) ≤
      RandomFunction.success (fun a => (padLaw N e m q p).bind fun w => 𝒪 fun i => Fin.append (a i) (w i))
      (ModuleSIS N d m q β)
        (uniformLaw _) := by
  have close (a : MsisInst N d m q) :
      ((uniformLaw (MsisInst N e m q)).bind fun w => 𝒪 fun i => Fin.append (a i) (w i)).totalVariation
      ((padLaw N e m q p).bind fun w => 𝒪 fun i => Fin.append (a i) (w i)) ≤ m * (e * (N * 2⁻¹ ^ p)) :=
    (PMF.tv_bind_left ..).trans ((PMF.tv_comm ..).trans_le tv_padLaw)
  refine sub_le_iff_le_add.2 ((fewerRows N d e m q β 𝒪).trans ?_)
  simp only [RandomFunction.success]
  exact (PMF.pr_le_add_tv _ _ _).trans
    (add_le_add_right (PMF.tv_bind_le_of_forall fun a _ => (PMF.tv_map_le ..).trans (close a)) _)

end

theorem brisk_padText {Γ : Ctx} {N d e m q p : Γ.ι → ℕ} {bd : Γ.ι → ℕ} {a : ∀ i, MsisInst (N i) (d i) (m i) (q i)}
    (hN : PolyU Γ N) (he : PolyU Γ e) (hm : PolyU Γ m) (hq : Poly Γ q) (hp : PolyU Γ p) (hbd : PBd Γ bd)
    (ha : Poly Γ a) : Brisk Γ (fun i => askAns fun _ => bd i) fun i => padText (e i) (p i) (a i) := by
  refine .bind (brisk_coined_ask (.tab (.fin hm) (.tab (by poly) (.tab (by poly)
    (.bind (swift_unif (by poly) (by poly)) (.pure (by poly)))))))
    (.step_share ?_ fun padded => feas_query padded hbd.weaken⁺)
  exact .lam (by poly) (.fin_append (by poly) (by poly))

section
variable {a d e m q bsq : ℕ} {δ : ℚ}

theorem ModNumbers.half (h : ModNumbers a d m q bsq δ) : ModNumbers a d m q bsq (δ / 2) :=
  { h with pos := half_pos h.pos, le_one := (half_le_self h.pos.le).trans h.le_one }

private theorem padP_spec (N e m : ℕ) (h : 0 < δ) : (m * (e * (N * 2⁻¹ ^ padP N e m δ)) : ℝ) ≤ δ / 2 := by
  logs [show 2 * (m * (e * N)) / δ ≤ 2 ^ padP N e m δ from ceilLog_le_iff.1 (ceilLog_eq _).le]

/-- PAPER. P02, after Theorem 10.2: if the coefficients of the appended elements are drawn as in Fact A.1 (a), with
`padP` further random bits, the success probability decreases by at most `δ / 2`. -/
theorem success_padText_padP [NeZero q] {N : ℕ} {β : ℝ} (h : 0 < δ) (𝒪 : MsisOrc N (d + e) m q) :
    let residue : PMF ℕ := (uniformBelow (2 ^ (Nat.clog 2 q + padP N e m δ))).map (· % q)
    let appended : PMF (MsisInst N e m q) := .pi fun _ => .pi fun _ => .pi fun _ => residue.map (↑)
    𝒪.success (ModuleSIS N (d + e) m q β) (uniformLaw _) - δ / 2 ≤
      RandomFunction.success (fun x => appended.bind fun w => 𝒪 fun i => Fin.append (x i) (w i)) (ModuleSIS N d m q β)
      (uniformLaw _) :=
  (sub_le_sub_left (padP_spec N e m h) _).trans (success_padText 𝒪)

theorem prob_lowerText [NeZero q] {𝒪 : MsisOrc (2 ^ a) (d + e) m q} (h : ModNumbers a d m q bsq δ)
    (h𝒪 : δ ≤ 𝒪.success (ModuleSIS (2 ^ a) (d + e) m q √bsq) (uniformLaw _)) {B : RatMatrix (2 ^ a * d) (2 ^ a * d)}
    (hB : Common.HasIndependentColumns B) (hm : IsMod (xMatrix (2 ^ a) _) (latL (cols B))) :
    (lowerText (2 ^ a) d e m q bsq δ B).prob (askLaws (fun _ => msisBd (2 ^ a) m bsq) 𝒪.spec) (fun o => ¬∃ v ∈ o,
      (MinimaFiltration _ ((2 * cMod : ℕ) * √bsq * √((2 ^ a * d : ℕ) * logb 2 ((2 ^ a * d : ℕ) * m / δ)))).IsSolution
        B v ∧
        Covers B ((2 * cMod : ℕ) * √bsq * √(2 ^ a * d : ℕ)) ((δ / ((2 ^ a * d : ℕ) * m)) ^ (2 * cMod)) v) ≤
      .ofReal (2⁻¹ ^ (2 ^ a * d + 2)) := by
  set p := padP (2 ^ a) e m δ
  let 𝒪' : MsisOrc (2 ^ a) d m q := fun x => (padLaw (2 ^ a) e m q p).bind fun w =>
    𝒪.clip (fun _ => msisBd (2 ^ a) m bsq) fun i => Fin.append (x i) (w i)
  have success : ((δ / 2 : ℚ) : ℝ) ≤ 𝒪'.success (ModuleSIS (2 ^ a) d m q √bsq) (uniformLaw _) := by
    refine le_trans ?_ (success_padText_padP h.pos (𝒪.clip fun _ => msisBd (2 ^ a) m bsq))
    rw [fits_moduleSIS.success_clip 𝒪 fun _ _ => trivial, Rat.cast_div, Rat.cast_ofNat]
    linarith
  have plug : Plugs (fun _ => msisBd (2 ^ a) m bsq) (thmM (2 ^ a) d m q bsq (δ / 2) B) (padText e p)
      (askLaws (fun _ => msisBd (2 ^ a) m bsq) 𝒪.spec) 𝒪'.spec :=
    ⟨fair_ask, fun x _ => .of_dist (dist_padText _ 𝒪 x) rfl⟩
  have pos : (0 : ℝ) < δ := mod_cast h.pos
  have le_one : (δ : ℝ) ≤ 1 := mod_cast h.le_one
  have two_le : (2 : ℝ) ≤ (2 ^ a * d : ℕ) * m := mod_cast Nat.mul_le_mul h.two_le h.one_le
  have half_pos : (0 : ℝ) < (δ / 2 : ℚ) := mod_cast h.half.pos
  have le_double : (δ : ℝ) ≤ 2 * (δ / 2 : ℚ) := by push_cast; linarith
  refine (plug.prob_le _).trans (le_trans (prob_mono fun _ _ fails ⟨v, hv, minima, covers⟩ => fails ⟨v, hv, ?_, ?_⟩)
    (h.half.prob_thmM success hB hm))
  · simpa only [Nat.cast_mul 2, Nat.cast_ofNat] using
      minima_mono minima (factor_le_two cMod.cast_nonneg two_le pos le_one half_pos le_double)
  · simpa only [Nat.cast_mul 2, Nat.cast_ofNat] using covers_two covers two_le pos le_one le_double

end

theorem fast_lowerText {Γ : Ctx} {a d e m q bsq : Γ.ι → ℕ} [∀ i, NeZero (q i)] {δ : Γ.ι → ℚ}
    {B : ∀ i, RatMatrix (2 ^ a i * d i) (2 ^ a i * d i)} (hd : PolyU Γ d) (he : PolyU Γ e) (hm : PolyU Γ m)
    (hq : Poly Γ q) (hN : PolyU Γ fun i => 2 ^ a i) (hs : Poly Γ bsq) (hδ : Poly Γ δ) (hδ' : PBd Γ fun i => ⌈1 / δ i⌉₊)
    (hB : Poly Γ B) (h : ∀ i, ModNumbers (a i) (d i) (m i) (q i) (bsq i) (δ i))
    (basis : ∀ i, Common.HasIndependentColumns (B i)) (hm' : ∀ i, IsMod (xMatrix (2 ^ a i) _) (latL (cols (B i)))) :
    Fast Γ (fun i _ => msisBd (2 ^ a i) (m i) (bsq i)) fun i =>
      lowerText (2 ^ a i) (d i) (e i) (m i) (q i) (bsq i) (δ i) (B i) := by
  have precision : PolyU Γ fun i => padP (2 ^ a i) (e i) (m i) (δ i) := by poly [padP]
  have half_inv : PBd Γ fun i => ⌈1 / (δ i / 2)⌉₊ :=
    ((PBd.const 2).mul hδ').of_le fun i => by simpa using Nat.ceil_div_le 2 (δ i)
  refine .of_brisk (.step_share precision fun precision => Fast.brisk ?_) (readable_msis hN hm hs)
  exact ((fast_thmM hd hm hq hN hs (by poly) half_inv hB (fun i => (h i).half) basis hm').le Ctx.Le.refl.ext).via
    (brisk_padText hN.weaken⁺ he.weaken⁺ hm.weaken⁺ hq.weaken⁺ precision.weaken
      (msisBd.polyU hN hm hs).bd.weaken⁺ .var) (readable_msis hN.weaken hm.weaken hs.weaken)

/-- P02, after Theorem 10.2, with the program as data. -/
theorem exists_modulesOfLowerRank : ∃ᵈ s : MadeAfter, ModulesOfLowerRank (2 * cMod) s.oalg := by
  obtain ⟨s, carries, finds⟩ := exists_findsMinima (κ := ModIdx × ℕ) (n := fun k => 2 ^ k.1.a * k.1.d)
    (u := fun k => k.1.m + k.2 + ⌈1 / k.1.δ⌉₊) (a := fun k => (2 ^ k.1.a, k.1.d, k.2, k.1.m, k.1.q, k.1.bsq, k.1.δ))
    (inst := fun k => IsModuleLattice (2 ^ k.1.a))
    (t := fun k => lowerText (2 ^ k.1.a) k.1.d k.2 k.1.m k.1.q k.1.bsq k.1.δ)
    (bd := fun k _ => msisBd (2 ^ k.1.a) k.1.m k.1.bsq) fun ⟨hu, ha, hB⟩ =>
      fast_lowerText (Γ := posed _ _ _) (a := (·.1.1.a)) (d := (·.1.1.d)) (e := (·.1.2)) (B := (·.2.1))
        (PolyU.of_le (by poly) hB.un_dim fun i => i.1.1.rank_le)
        (PolyU.of_le (by poly) hu fun _ => (Nat.le_add_left ..).trans (Nat.le_add_right ..))
        (PolyU.of_le (by poly) hu fun _ => (Nat.le_add_right ..).trans (Nat.le_add_right ..)) (by poly)
        (PolyU.of_le ha.fst hB.un_dim fun i => i.1.1.degree_le) (by poly) (by poly)
        (hu.bd.of_le fun _ => Nat.le_add_left ..) hB (fun i => i.1.1.holds) (fun i => i.2.2.1)
        fun i => isMod_two_pow i.2.2.2
  have numbers {a d m q bsq : ℕ} {δ : ℚ} (hn : 2 ≤ 2 ^ a * d) (hm : 1 ≤ m) (hq : IsPrimePow q) (hb : 1 ≤ bsq)
      (pos : 0 < δ) (le_one : δ ≤ 1)
      (le : (2 * cMod : ℕ) * √bsq * √((2 ^ a * d : ℕ) * logb 2 (2 ^ a * d : ℕ)) ≤ q) :
      ModNumbers a d m q bsq δ := ⟨⟨hn, hm, hb, pos, le_one, le_trans (by gcongr; omega) le⟩, hq⟩
  refine ⟨s, fun a d e m q bsq _ δ 𝒪 hn hm hq hb pos le_one le h𝒪 => ?_, _, _, _,
    fun a d e m q bsq _ δ hn hm hq hb pos le_one le B hB hM =>
      (carries (⟨a, d, m, q, bsq, δ, numbers hn hm hq hb pos le_one le⟩, e) B hB hM).executes⟩
  have numbers := numbers hn hm hq hb pos le_one le
  exact finds (⟨a, d, m, q, bsq, δ, numbers⟩, e) 𝒪 _ _ _ (by positivity) fun B hB hM =>
    (prob_lowerText numbers h𝒪 hB (isMod_two_pow hM)).trans (ofReal_half_pow_le (Nat.le_add_right ..))

end QL.P02
