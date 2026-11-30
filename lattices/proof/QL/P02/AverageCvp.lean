/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.AverageCase.Remarks
import QL.Num.Logs.Basic
import QL.P02.PartOne.End
public import QL.P02.PartTwo.Reductions
import QL.P02.CoinsTime.Sis
import QL.Cited.DH11.Main
import QL.P02.PartOne.Time

/-! # Paper 2, after Theorem A: CVP from part (a) and [DH11, Theorem 2] -/

public section

namespace QL.P02

open Real Common Alg End

section
variable {n k m q bsq : ℕ} [NeZero q] {δ : ℚ}

/-- A shortest one of the vectors solves SVP (after Definition 1.2; P03, after Definition 1.4). -/
theorem sol_shortest {γ : ℝ} {B : RatMatrix n n} {v} (hn : 1 ≤ n) (hB : Common.HasIndependentColumns B)
    (h : (MinimaFiltration n γ).IsSolution B v) :
    ∃ w ∈ shortest (List.ofFn v), (SVP n γ).IsSolution B w :=
  Rand.shortest_of_minimaSvp hn (Rand.minimaSvp_of_minima hB h le_rfl)

namespace SisNumbers

omit [NeZero q]
variable (h : SisNumbers n m q bsq δ)
include h

theorem one_le_factor : 1 ≤ cA * √bsq * √(n * logb 2 (n * m / δ)) := by
  logs [cA, h.le_one, h.pos, h.two_le, h.one_le, h.one_le_bsq, 1 ≤ logb 2 (n * m / δ)]

theorem factor_le : cA * √bsq * √(n * logb 2 (n * m / δ)) ≤ factorBd n m bsq δ := by
  logs [factorBd, cA, h.le_one, h.pos, h.two_le, h.one_le, h.one_le_bsq, (2 : ℝ) ≤ n * m / δ,
    logb 2 (n * m / δ) ≤ n * m / δ]

private theorem one_le_factorBd : 1 ≤ factorBd n m bsq δ := mod_cast h.one_le_factor.trans h.factor_le

end SisNumbers

section
variable {𝒪 : SisOrc n m q} (h : SisNumbers n m q bsq δ) (h𝒪 : δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _))
  {B : RatMatrix n n} (hB : Common.HasIndependentColumns B)
include h h𝒪 hB

/-- A solution is picked from the vectors of Theorem A (a). -/
theorem prob_picked {Y : Type} [Enc Y] {line} {pick : Option (Fin n → QVec n) → Option Y} {good : Y → Prop}
    (picks : ∀ v, (MinimaFiltration n (cA * √bsq * √(n * logb 2 (n * m / δ)))).IsSolution B v →
      ∃ y ∈ pick (some v), good y) :
    ((thmA₁ n m q bsq δ B).bind fun o => .step line (pick o)).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec)
      (fun o => ¬∃ y ∈ o, good y) ≤ .ofReal (2⁻¹ ^ (n + 2)) := by
  refine (prob_bind_step _).le.trans ((prob_mono fun o _ => mt ?_).trans (prob_thmA₁ h h𝒪 hB))
  rintro ⟨v, rfl, sol, -⟩
  exact picks v sol

theorem prob_svpText : (svpText n m q bsq δ B).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec)
    (fun o => ¬∃ v ∈ o, (SVP n (cA * √bsq * √(n * logb 2 (n * m / δ)))).IsSolution B v) ≤ .ofReal (2⁻¹ ^ (n + 2)) :=
  prob_picked h h𝒪 hB fun _ => sol_shortest (one_le_two.trans h.two_le) hB

end

theorem prob_cvpText {κ : Five.MadeBounds} (hκ : κ.Good) {𝒪 : SisOrc (k + 1) m q} (h : SisNumbers (k + 1) m q bsq δ)
    (h𝒪 : δ ≤ 𝒪.success (SIS (k + 1) m q √bsq) (uniformLaw _)) {x : RatMatrix k k × QVec k}
    (hx : Common.HasIndependentColumns x.1) :
    ((cvpText k m q bsq δ x).alg κ).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec) (fun o => ¬∃ v ∈ o,
      (CVP k ((cA * √bsq * √((k + 1 : ℕ) * logb 2 ((k + 1 : ℕ) * m / δ))) ^ 2 * √(k + 1 : ℕ))).IsSolution x v) ≤
        .ofReal ((k + 1 : ℕ) * 2⁻¹ ^ (k + 1 + 1)) := by
  have pos : 1 ≤ k := Nat.le_of_succ_le_succ h.two_le
  let p : ℝ := 1 - 2⁻¹ ^ (k + 1 + 2)
  have error : 1 - p = 2⁻¹ ^ (k + 1 + 2) := sub_sub_cancel ..
  have le_p : 2 / 3 ≤ p := by linarith [half_pow_le (K := ℝ) (show 2 ≤ k + 1 + 2 by omega)]
  have p_le : p ≤ 1 := sub_le_self _ (by positivity)
  have stops := hκ.cvpSvp _ _ _ x pos h.one_le_factor h.factor_le hx
  have stopped := Five.prob_stopped stops le_p p_le
    (DH11.sound_cvpSvp h.one_le_factor pos hx) (Five.answers_pad h.one_le_factor h.factor_le)
    (fits_SVP (h.factor_le.trans ratCast_le_two_pow_ceilLog))
  have asks := (Five.asks_cvpSvp (N := κ.cvp.timed.bound (factorBd (k + 1) m bsq δ, x)) pos hx).mono
    (Five.answers_pad h.one_le_factor h.factor_le).inst
  have among B (hB : Common.HasIndependentColumns B) :=
    Among.of_prob_of_sol (A := SVP (k + 1) _) (x := B) (by linarith) p_le
    (total_SVP k.succ_pos h.one_le_factor B hB) ((prob_svpText h h𝒪 hB).trans_eq (congrArg _ error.symm))
  have plugs := Plugs.of_asks (bd := solBd (ceilLog (factorBd (k + 1) m bsq δ)))
    (t := (Five.Red.cvpBySvp (factorBd (k + 1) m bsq δ) x).alg κ) fair_ask (Five.asks_stopped stops asks) among
  refine (prob_mono fun _ _ => mt ?_).trans (((plugs.prob_le _).trans stopped).trans (ENNReal.ofReal_le_ofReal ?_))
  · exact fun ⟨v, hv, sol⟩ => ⟨v, hv, CVP.sol_mono (by gcongr; omega) sol⟩
  · rw [error]
    logs

end

section
variable {Γ : Ctx} {n m q bsq : Γ.ι → ℕ} [∀ i, NeZero (q i)] {δ : Γ.ι → ℚ} (hm : PolyU Γ m) (hq : Poly Γ q)
  (hb : Poly Γ bsq) (hδ : Poly Γ δ) (hδ' : PBd Γ fun i => ⌈1 / δ i⌉₊)
include hm hq hb hδ hδ'

theorem brisk_svpText {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B)
    (h : ∀ i, SisNumbers (n i) (m i) (q i) (bsq i) (δ i)) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    Brisk Γ (fun i => askAns fun _ => sisBd (m i) (bsq i)) fun i => svpText (n i) (m i) (q i) (bsq i) (δ i) (B i) :=
  .bind (fast_thmA₁ hm hq hb hδ hδ' hB.un_dim hB h basis).brisk
    (.step _ (.option_bind .var (poly_shortest (Poly.var.values.congr fun _ => List.ofFn_eq_map.symm))))

theorem fast_cvpText {κ : Five.MadeBounds} (hκ : κ.Good) {x : ∀ i, RatMatrix (n i) (n i) × QVec (n i)} (hx : Poly Γ x)
    (h : ∀ i, SisNumbers (n i + 1) (m i) (q i) (bsq i) (δ i)) (basis : ∀ i, Common.HasIndependentColumns (x i).1) :
    Fast Γ (fun i _ => sisBd (m i) (bsq i)) fun i => (cvpText (n i) (m i) (q i) (bsq i) (δ i) (x i)).alg κ := by
  have hn : PolyU Γ n := hx.fst.un_dim
  have pos i : 1 ≤ n i := Nat.le_of_succ_le_succ (h i).two_le
  have factor : Poly Γ fun i => factorBd (n i + 1) (m i) (bsq i) (δ i) := by poly [factorBd]
  have cvp := Five.rdx_cvpSvp hn factor (fun i => (h i).one_le_factorBd) hκ pos |>.toReduction
  have fast := cvp.fast (readable_vec (polyU_ceilLog factor) (.fin hn.un_succ)) hx basis
  exact fast.via (brisk_svpText hm.weaken hq.weaken hb.weaken hδ.weaken hδ'.weaken .var (fun p => h p.1) fun p =>
    cvp.asks _ _ (basis _) _ (.inr p.2.1) p.2.2) (readable_sis hm hb)

end

/-- P02, after Theorem A, for the programs of `Five.exists_bounds` (closed in `Named/P02`). -/
theorem exists_closestFromMinima {κ : Five.MadeBounds} (hκ : κ.Good) :
    ∃ᵈ s : MadeAfter, ClosestFromMinima cA s.oalg κ.bounds := by
  obtain ⟨s, carries, hs⟩ :=
    exists_findsClosest (κ := Idx fun n m q bsq _ δ => SisNumbers (n + 1) m q bsq δ) (n := (·.n))
    (u := fun k => k.m + ⌈1 / k.δ⌉₊) (a := fun k => (k.n + 1, k.m, k.q, k.bsq, k.δ))
    (t := fun k x => (cvpText k.n k.m k.q k.bsq k.δ x).alg κ) (bd := fun k _ => sisBd k.m k.bsq)
    fun ⟨told, numbers, hx⟩ => by
      have sizes := numbers.snd.snd
      exact fast_cvpText (PolyU.of_le numbers.snd.fst told fun _ => Nat.le_add_right ..) sizes.fst sizes.snd.fst
        sizes.snd.snd (told.bd.of_le fun _ => Nat.le_add_left ..) hκ hx (fun i => i.1.holds) fun i => i.2.2
  refine ⟨s, fun n m q bsq _ δ 𝒪 hn hm hq hb h₀ h₁ le h𝒪 => ?_, inferInstance, inferInstance, inferInstance,
    fun k m q bsq _ _ δ hk hb h₀ h₁ le x hx => ?_⟩
  swap
  · have h : SisNumbers (k + 1) m q bsq δ := ⟨Nat.succ_le_succ hk, NeZero.one_le, hb, h₀, h₁, le⟩
    exact Five.Red.executedBy (ok := ⊤) (carries ⟨k, m, q, bsq, 0, δ, h⟩ x hx)
      (Five.Plays.via (hκ.plays_cvpBySvp hk h.one_le_factorBd hx) fun _ _ => Five.Plays.text Rand.asks_top)
  have : NeZero m := ⟨by omega⟩
  have h : SisNumbers n m q bsq δ := ⟨hn, hm, hb, h₀, h₁, le⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact hs ⟨k, m, q, bsq, 0, δ, h⟩ 𝒪 _ _ (by positivity) fun x hx => prob_cvpText hκ h h𝒪 hx

end QL.P02
