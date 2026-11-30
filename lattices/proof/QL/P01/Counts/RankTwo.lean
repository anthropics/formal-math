/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.RankTwo.Base
public import QL.P01.RankTwo.Up
public import QL.P01.Counts.Sizes.Sizes
public import QL.P01.Oracle.VegasFamily
import QL.P01.RankTwoQueryBits
import QL.Close.Vegas.Exists
import QL.Num.Logs.Basic

/-! # The rank-two algorithms and their cost (Construction 23.4, Proposition 23.5, Lemma 23.6)

The level k stands for the ring 𝓞_N with N = 2^k. One program carries out all the algorithms RankTwo_N. -/

public section

open scoped ENNReal

namespace QL

open Alg Approx RankTwo
open Part3 (mStarOver)

/-! ## Approx with a rank-two oracle -/

/-- What holds for all rank-two oracles holds for the correct ones. -/
theorem Vegas.correct {Γ : Ctx} {cs : ℕ} {k : Γ.ι → ℕ} {a₀ : Γ.ι → ℚ} {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {u : ∀ i, Alg (Two (EN (k i))) (α i)} {P t} (h : Vegas Γ (fun i => twoOracles cs 0 (a₀ i)) u P t) :
    Vegas Γ (fun i => (gaussian cs).add (correct (a₀ i))) u P t :=
  h.anti (fun _ => twoAns_of_correct) (fun _ => rfl) fun _ => rfl

section
variable {k δ : ℕ} {η : ℚ} (h : ParOk (2 ^ k, δ, η))
include h

theorem Approx.ParOk.mDim_le : mDim (2 ^ k) δ η ≤ mStarOver Const.CR k δ η :=
  have ⟨_, _, η_pos, η_le⟩ := h
  Part3.mDim_le_mStarOver η_pos η_le

theorem Approx.mul_pow_le_mStarOver : 2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ δ ^ 2 ≤ mStarOver Const.CR k δ η :=
  (setting h).mul_pow_le_mDim.trans h.mDim_le

/-- Theorem 17.16, first sentence. -/
theorem Approx.approx_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (U : LatData (EN k) (Fin δ)) :
    (approx U η).Sure ⊤ fun o => Part3.Approximates Const.CR U η o ∧
      Real.log o.a ≤ 2 * U.lat.polygonOf (U.lat.satSet o.𝒲) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * δ ^ 2 :=
  have ⟨_, thm⟩ := relaxation
  (thm k δ U η h).1

/-- The dimensions of the sampling instances (Proposition D.4 (b)), and the bit lengths of the inputs of the rank-two
oracle (Theorem 22.4). The bound for `c_Q = 22 log Θ` enters through Lemma 16.4 (a): `Θ ≤ M ≤ D`. -/
theorem Approx.approx_asks_le [Part3.Apps] (U : LatData (EN k) (Fin δ)) :
    (approx U η).Asks ⊤ (Sum.elim (OnInstance (2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ δ ^ 2))
      fun q => q.bits ≤ 2 ^ 10 * 2 ^ k * (2 ^ k + (DOf (2 ^ k) δ η).log2)) := by
  obtain ⟨n, hn⟩ := (par_for h).theta.pow.exists_nat (by exact_mod_cast (par k δ η).one_le)
  have hn : (par k δ η).Θ = 2 ^ n := by exact_mod_cast hn
  have hΘ : 2 ^ n ≤ DOf (2 ^ k) δ η :=
    ((Nat.cast_le (α := ℚ)).1 ((Nat.cast_pow 2 n).trans_le hn.ge)).trans (thetaOf_le_DOf h)
  have hlog : n ≤ (DOf (2 ^ k) δ η).log2 := (Nat.le_log2 (by have := four_le_DOf h; omega)).2 hΘ
  have exponent : δ * (δ - 1) / 2 ≤ δ ^ 2 := (Nat.div_le_self ..).trans (sq δ ▸ Nat.mul_le_mul_left _ (Nat.sub_le ..))
  refine (approx_asks U h).mono ?_
  rintro (q | q) hq
  · exact OnInstance.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) exponent)) q hq
  · exact (Descent.Par.IsQuery.bits_le_of_eq hq hn).trans (by gcongr)

/-- The bit lengths of the inputs of the rank-two oracle are at most `N (2D + 1)^(δ²)`. -/
theorem Approx.queryBits_le [Part3.Apps] :
    2 ^ 10 * 2 ^ k * (2 ^ k + (DOf (2 ^ k) δ η).log2) ≤ 2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ δ ^ 2 := by
  have hM : 0 < MOf (2 ^ k) δ η := mod_cast (near_MOf h).pos
  have hD : 16 ≤ DOf (2 ^ k) δ η := Nat.mul_le_mul (Nat.le_mul_of_pos_right 16 (tau_pos h.2.1)) hM
  have hN := le_DOf h
  have hlog := (DOf (2 ^ k) δ η).log2_le_self
  rw [mul_comm (2 ^ 10), mul_assoc]
  refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left h.2.1 2)))
  calc _ ≤ 33 ^ 3 * (2 * DOf (2 ^ k) δ η + 1) := Nat.mul_le_mul (by norm_num) (by omega)
    _ ≤ (2 * DOf (2 ^ k) δ η + 1) ^ 3 * (2 * DOf (2 ^ k) δ η + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 3)
    _ = _ := (pow_succ ..).symm

end

/-- Proposition D.4, for a family of inputs. -/
theorem Vegas.approx {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {η : Γ.ι → ℚ}
    (ok : ∀ i, ParOk (2 ^ k i, δ i, η i)) (hU : Poly Γ U) (hη : Poly Γ η) {cs ca : ℕ}
    (hX : PBd Γ fun i => 2 ^ k i * (2 * DOf (2 ^ k i) (δ i) (η i) + 1) ^ δ i ^ 2) :
    Vegas Γ (fun i => twoOracles cs ca (a0 (2 ^ k i))) (fun i => approx (U i) (η i))
      (fun i => Part3.Approximates Const.CR (U i) (η i)) 1 := by
  obtain ⟨_, e, c, sizes⟩ := sizes cs ca
  have input := hU.mk hη
  have bound := hX.powers input.bits_bd
  exact .of_program input.1 (bound e.steps) (bound e.calls) (bound e.out) (bound e.space) (fun _ => le_rfl) fun i =>
    have h := sizes _ _ (U i) (η i) _ (ok i) le_rfl
    ⟨h.steps.mono (one_mul _).ge, h.bits.2.2.2.mono fun _ e => e.1, h.bits.2.2.1, h.bits.1⟩

/-- The exponent in the bound (2N)^C for the bit lengths of the inputs of the calls to RankTwo_(N/2). -/
@[expose] def Const.CBits : ℕ := 10 + (Const.CPlane + 1).size + 2

namespace RankTwo

variable {k : ℕ}

theorem parOk (k : ℕ) : ParOk (2 ^ k, 4, 1) := ⟨Nat.one_le_two_pow, by norm_num, one_pos, le_rfl⟩

section

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

/-- Proof of Proposition 23.5 (a), the case N ≥ 2: by Theorem 17.16, whatever the oracle over 𝓞_(N/2) answers. -/
theorem step_sure (q : Query (EN (k + 1))) {a₀ : ℚ}
    (h : Const.Ca * Theta0 (2 ^ (k + 1) : ℕ) (2 ^ (k + 1) : ℕ) ^ 4 ≤ a₀) :
    (step k q).Sure ⊤ (q.Correct a₀) :=
  (plain_resText q).sure_bind <| (approx_spec (parOk k) _).bind fun o ho _ out =>
    ((plain_readAnswer q _ _ o).out ..).1 out ▸ correct_answerOf q ho.1 ho.2 (isRes_resData q)
      (Nat.pow_le_pow_right two_pos k.le_succ) h

/-- The outputs of RankTwo_N are correct for all numbers `a₀ ≥ C_a Θ₀(N)⁴` (Convention 17.6, second sentence). -/
theorem rankTwo_sure_of_le : ∀ {k} (q : Query (EN k)) {a₀ : ℚ},
    Const.Ca * Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ^ 4 ≤ a₀ → (rankTwo k q).Sure ⊤ (q.Correct a₀)
  | 0, q, a₀, h => by
    have one_le : 1 ≤ Theta0 1 1 ^ 4 := one_le_pow₀ (by linarith [le_Theta0 le_rfl le_rfl])
    rw [pow_zero, Nat.cast_one] at h
    have six : (6 : ℝ) ≤ a₀ :=
      calc (6 : ℝ) ≤ Const.Ca := mod_cast Const.six_le_Ca
        _ ≤ a₀ := (le_mul_of_one_le_right (by positivity) one_le).trans h
    exact base_sure (finrank_EN 0) q (mod_cast six)
  | _ + 1, q, _, h => .answer (ans' := ⊤) (fun _ _ _ => trivial) (step_sure q h).of_top

/-- Proposition 23.5 (a): in every execution, for every sampling oracle, every output is correct. -/
theorem rankTwo_sure (q : Query (EN k)) : (rankTwo k q).Sure ⊤ (q.Correct (a0 (2 ^ k))) :=
  rankTwo_sure_of_le q (near_a0 Nat.one_le_two_pow).le

end

/-- Proof of Lemma 23.6, Step 1: the number `N (2D + 1)^16` in the executions of Approx for δ = 4 and η = 1. -/
theorem mul_pow_le_mDim [Part3.Apps] (k : ℕ) : 2 ^ k * (2 * DOf (2 ^ k) 4 1 + 1) ^ 4 ^ 2 ≤ mDim (2 ^ k) 4 1 :=
  (setting (parOk k)).mul_pow_le_mDim.trans_eq (by rw [Rat.cast_one])

theorem mul_pow_le_pow [Part3.Apps] (k : ℕ) :
    2 ^ k * (2 * DOf (2 ^ k) 4 1 + 1) ^ 4 ^ 2 ≤ (2 * 2 ^ k) ^ Const.CPlane :=
  (mul_pow_le_mDim k).trans (mDim_plane_le Nat.one_le_two_pow)

theorem DOf_le [Part3.Apps] (k : ℕ) : DOf (2 ^ k) 4 1 ≤ (2 * 2 ^ k) ^ Const.CPlane :=
  (DOf_le_pow (parOk k)).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (mul_pow_le_pow k))

/-- Proof of Lemma 23.6, Step 1 (iii): the bound of `approx_asks_le` is at most `(2N)^C`, as `D ≤ (2N)^C`. -/
private theorem queryBits_le_pow [Part3.Apps] (k : ℕ) :
    2 ^ 10 * 2 ^ k * (2 ^ k + (DOf (2 ^ k) 4 1).log2) ≤ (2 * 2 ^ k) ^ Const.CBits := by
  have hlog : (DOf (2 ^ k) 4 1).log2 ≤ (k + 1) * Const.CPlane := by logs [DOf_le k]
  have hk : k + 1 ≤ 2 ^ k := k.lt_two_pow_self
  have hC := (Const.CPlane + 1).lt_size_self.le
  have two : 2 ≤ 2 * 2 ^ k := by omega
  calc _ ≤ 2 ^ 10 * 2 ^ k * (2 ^ k * (Const.CPlane + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.add_le_add_left (hlog.trans (Nat.mul_le_mul_right _ hk)) _).trans_eq (by ring))
    _ = 2 ^ 10 * (Const.CPlane + 1) * (2 ^ k) ^ 2 := by ring
    _ ≤ (2 * 2 ^ k) ^ 10 * (2 * 2 ^ k) ^ (Const.CPlane + 1).size * (2 * 2 ^ k) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left two _) (hC.trans (Nat.pow_le_pow_left two _)))
          (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [Const.CBits, pow_add, pow_add]

/-- Proof of Lemma 23.6, Step 1: the dimensions in (ii), and (iii). -/
theorem step_asks [Part3.Apps] (q : Query (EN (k + 1))) :
    (step k q).Asks ⊤ (Sum.elim (OnInstance (mDim (2 ^ k) 4 1))
    fun q' => q'.bits ≤ (2 * 2 ^ k) ^ Const.CBits ∧ q'.bits ≤ (2 * 2 ^ k) ^ Const.CPlane) := by
  refine (plain_resText q).asks_bind
    (.bind ((approx_asks_le (parOk k) _).mono ?_) fun o _ => (plain_readAnswer q _ _ o).asks _ _)
  rintro (q | q) h
  · exact OnInstance.mono (mul_pow_le_mDim k) q h
  · exact ⟨h.trans (queryBits_le_pow k), h.trans ((queryBits_le (parOk k)).trans (mul_pow_le_pow k))⟩

theorem rankTwo_asks_mDim [Part3.Apps] : ∀ {k} (q : Query (EN k)), (rankTwo k q).Asks ⊤ (OnInstance (mDim (2 ^ k) 4 1))
  | 0, q => base_asks q _
  | k + 1, q =>
    have one_le : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have up := OnInstance.mono (mDim_mono (N := 2 ^ k) (N' := 2 ^ (k + 1)) (η' := 1) one_pos
      (by push_cast; gcongr <;> norm_num) (by push_cast; linarith [pow_succ (2 : ℝ) k]) (le_refl 4))
    .answer (ans' := ⊤) (ok' := ⊤) (fun _ _ _ => trivial)
      ((step_asks q).of_top.mono fun | .inl q => up q | .inr _ => fun _ => trivial)
      fun q _ => (rankTwo_asks_mDim q).mono up

/-- The dimensions in Proposition 23.5 (b). -/
theorem rankTwo_asks {k} (q : Query (EN k)) : (rankTwo k q).Asks ⊤ (OnInstance ((2 * 2 ^ k) ^ Const.CPlane)) :=
  (rankTwo_asks_mDim q).mono (OnInstance.mono (mDim_plane_le Nat.one_le_two_pow))

/-! ## The arithmetic of the recurrence (23.2)

The first inequality of (23.2), for all rings of the tower, gives the second one. -/

section
open Real

/-- Proof of Lemma 23.6, Step 2, the last inequality: log² 2N - log² N ≥ log 2 · log 2N and (log 2)² ≥ 1/3. -/
private theorem pow_mul_rpow_le {N : ℝ} (hN : 1 ≤ N) (K : ℕ) :
    (2 * N) ^ K * 2 ^ (3 * K * log N ^ 2) ≤ 2 ^ (3 * K * log (2 * N) ^ 2) := by
  have h₁ : log 2 * log (2 * N) ≤ log (2 * N) ^ 2 - log N ^ 2 := by logs
  have h₂ : 1 / 3 ≤ log 2 ^ 2 := by interval
  calc _ ≤ (2 : ℝ) ^ (3 * K * (1 / 3 / log 2 * log (2 * N))) * 2 ^ (3 * K * log N ^ 2) := by logs
    _ ≤ (2 : ℝ) ^ (3 * K * (log 2 * log (2 * N))) * 2 ^ (3 * K * log N ^ 2) := by
        gcongr
        exacts [one_le_two, by logs, (div_le_iff₀ (log_pos one_lt_two)).2 (h₂.trans_eq (sq _))]
    _ ≤ (2 : ℝ) ^ (3 * K * (log (2 * N) ^ 2 - log N ^ 2)) * 2 ^ (3 * K * log N ^ 2) := by gcongr; exact one_le_two
    _ = _ := by logs

/-- Step 2 of the proof of Lemma 23.6: the second inequality of (23.2), with c' = 3 (c + b e + 1), where c and e are
the exponents of 2N and of β' and the inputs of the calls have at most (2N)^b bits; the paper takes c = e = b. -/
theorem le_of_recurrence {t : ℕ → ℕ → ℝ≥0∞} {c e b : ℕ} (h₀ : ∀ β, t 0 β ≤ (β : ℝ≥0∞) ^ e)
    (h : ∀ k β, t (k + 1) β ≤ (2 * 2 ^ (k + 1)) ^ c * (β : ℝ≥0∞) ^ e * (1 + t k ((2 * 2 ^ (k + 1)) ^ b))) (k β : ℕ) :
    t k β ≤ ENNReal.ofReal (2 ^ (3 * (c + b * e + 1) * Real.log (2 * 2 ^ k) ^ 2 : ℝ)) * (β : ℝ≥0∞) ^ e := by
  have one (x : ℝ) : 1 ≤ ENNReal.ofReal (2 ^ (3 * (c + b * e + 1) * log x ^ 2 : ℝ)) :=
    ENNReal.one_le_ofReal.2 (one_le_rpow one_le_two (by positivity))
  induction k generalizing β with
  | zero => exact (h₀ β).trans (le_mul_of_one_le_left' (one _))
  | succ k ih =>
    replace ih := ih ((2 * 2 ^ (k + 1)) ^ b)
    replace h := h k β
    have last := ENNReal.ofReal_le_ofReal (pow_mul_rpow_le (N := (2 ^ (k + 1) : ℕ)) (mod_cast Nat.one_le_two_pow)
      (c + b * e + 1))
    have cast : (2 : ℝ) ^ (k + 1) = (2 ^ (k + 1) : ℕ) := by push_cast; rfl
    have cast' : (2 : ℝ≥0∞) ^ (k + 1) = (2 ^ (k + 1) : ℕ) := by push_cast; rfl
    rw [← pow_succ' (2 : ℝ), cast] at ih
    rw [cast'] at h
    rw [cast]
    have hN : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    generalize 2 ^ (k + 1) = N at *
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat] at last
    push_cast at last ih h
    rw [← pow_mul] at ih
    have := one N
    generalize ENNReal.ofReal (2 ^ (3 * (c + b * e + 1) * log N ^ 2 : ℝ)) = A at *
    have h₁ : (1 : ℝ≥0∞) ≤ N := mod_cast hN
    calc t (k + 1) β ≤ (2 * N) ^ c * β ^ e * (2 * (A * (2 * N) ^ (b * e))) := by
          refine h.trans (mul_le_mul_right ?_ _)
          rw [two_mul (A * _)]
          exact add_le_add (one_le_mul this (one_le_pow₀ (one_le_mul one_le_two h₁))) ih
      _ = (2 * N) ^ (c + b * e) * 2 * A * β ^ e := by ring
      _ ≤ (2 * N) ^ (c + b * e + 1) * A * β ^ e := by
          rw [pow_succ _ (c + b * e)]
          gcongr
          exact le_mul_of_one_le_right' h₁
      _ ≤ _ := mul_le_mul_left last _

end

/-! ## The steps of the rank-two algorithms -/

/-- With the program `c`, RankTwo_N solves its problem in an expected number of at most `T` steps on all inputs of at
most `β` bits (Definition C.2). -/
@[expose] def SolvesUpTo (cs : ℕ) (c : BinaryTree) (k β : ℕ) (T : ℝ≥0∞) : Prop :=
  ∀ q : Query (EN k), q.bits ≤ β → Solves (gaussian cs) c (enc q) (rankTwo k q) (q.Correct (a0 (2 ^ k))) T

/-- The program `c` carries out RankTwo_N, N = 2^(k+1), on `q` as Construction 23.4 says: it runs Approx and executes
itself for the calls to RankTwo_(N/2); the expected number of steps outside these calls is at most `T`. -/
@[expose] def CallsItself (cs : ℕ) (c : BinaryTree) {k : ℕ} (q : Query (EN (k + 1))) (T : ℝ≥0∞) : Prop :=
  SolvesOutside (S' := planeSig (EN k)) (gaussian cs) (correct (a0 (2 ^ k))) c c (enc q) (step k q)
    (q.Correct (a0 (2 ^ (k + 1)))) T

/-- The number 𝗍_N(β') of Lemma 23.6 for the program `c`; it is ∞ if there is no finite bound. -/
@[expose] noncomputable def towerSteps (cs : ℕ) (c : BinaryTree) (k β : ℕ) : ℝ≥0∞ := sInf {T | SolvesUpTo cs c k β T}

variable {cs k β β' : ℕ} {R : BinaryTree}

theorem towerSteps_mono (h : β ≤ β') : towerSteps cs R k β ≤ towerSteps cs R k β' :=
  sInf_le_sInf fun _ s q e => s q (e.trans h)

theorem towerSteps_zero : towerSteps cs R k 0 = 0 :=
  le_zero_iff.1 (sInf_le fun q e => absurd (q.two_le_bits.trans e) (by omega))

/-- RankTwo_1, by the proof of Lemma 23.6 for N = 1. -/
private theorem vegas_base (cs : ℕ) : Vegas ⟨Query (EN 0), enc, Query.bits⟩ (fun _ => gaussian cs) base
    (fun q => q.Correct (a0 (2 ^ 0))) 1 :=
  (feas_base ⟨.inp, Query.pbd_leafCount (k := fun _ => 0) .sz⟩).vegas (fun q => (rankTwo_sure q).of_top)
    ⟨_, ((PBd.const 2).mul .sz).add (.const 3), fun q => (base_rounds q le_rfl _).trans_eq (by push_cast; rfl)⟩

/-- The inputs of RankTwo_N, N = 2^(k+1) ≥ 2; bounds are polynomials in 2N and β'. -/
@[expose, reducible] noncomputable def upper : Ctx :=
  .two (Σ k, Query (EN (k + 1))) (fun p => enc p.2) (fun p => 2 * 2 ^ (p.1 + 1) - 1) fun p => p.2.bits

theorem exists_pow_upper {Y : upper.ι → ℕ} (h : PBd upper Y) :
    ∃ᵈ (c : ℕ) (e : ℕ), ∀ k (q : Query (EN (k + 1))), Y ⟨k, q⟩ ≤ (2 * 2 ^ (k + 1)) ^ c * q.bits ^ e := by
  obtain ⟨d, hd⟩ := h.exists_two
  refine ⟨d.1 + d.2.2 + d.2.1, d.2.2, fun k q => (hd ⟨k, q⟩).le.trans ?_⟩
  have := q.two_le_bits
  have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  calc 2 ^ d.1 * ((2 * 2 ^ (k + 1) - 1 + 1) ^ d.2.1 * (q.bits + 1) ^ d.2.2)
      ≤ 2 ^ d.1 * ((2 * 2 ^ (k + 1)) ^ d.2.1 * (2 * q.bits) ^ d.2.2) := by gcongr <;> omega
    _ = 2 ^ (d.1 + d.2.2) * (2 * 2 ^ (k + 1)) ^ d.2.1 * q.bits ^ d.2.2 := by ring
    _ ≤ (2 * 2 ^ (k + 1)) ^ (d.1 + d.2.2) * (2 * 2 ^ (k + 1)) ^ d.2.1 * q.bits ^ d.2.2 := by gcongr; omega
    _ = _ := by rw [← pow_add]

/-- Approx on `U`, and the reading of its output. -/
private theorem vegas_rest (cs ca : ℕ) {Γ : Ctx} {k : Γ.ι → ℕ} {q : ∀ i, Query (EN (k i + 1))}
    {U : ∀ i, LatData (EN (k i)) (Fin 4) × Matrix (Fin 4) (Fin 4) (EN (k i))}
    (hk : PolyU Γ fun i => 2 ^ (k i + 1)) (hq : Poly Γ q) (hU : Poly Γ U) (unit : ∀ i, IsUnit (U i).2)
    (hX : PBd Γ fun i => 2 ^ k i * (2 * DOf (2 ^ k i) 4 1 + 1) ^ 4 ^ 2)
    (plane : Poly Γ fun i => (standard (EN (k i + 1)), fun j => (2 * towerBasis (k i) j)⁻¹)) :
    Vegas Γ (fun i => twoOracles cs ca (a0 (2 ^ k i)))
      (fun i => (approx (U i).1 1).bind (readAnswer (q i) (U i).1 (U i).2)) ⊤ 1 := by
  exact (Vegas.approx (cs := cs) (ca := ca) (fun _ => parOk _) hU.fst (.const 1) hX).bind (Q := ⊤)
    (k := fun i => readAnswer (q i) (U i).1 (U i).2)
    ((Feas.readAnswer hk.weaken hq.weaken hU.fst.weaken hU.snd.weaken (fun _ => unit _) .var plane.weaken).vegas
      (fun _ _ _ => trivial) ⟨_, .const 0, fun p => ((plain_readAnswer _ _ _ p.2.1).wp ..).trans_le zero_le⟩)

/-- Proof of Lemma 23.6, Step 1 (i), (ii): an execution of RankTwo_N, N = 2^(k+1), consists of an execution of Approx,
to which Proposition D.4 applies, and of polynomial-time computations. -/
theorem vegas_step (cs ca : ℕ) : Vegas upper (fun p => twoOracles cs ca (a0 (2 ^ p.1)))
    (fun p => step p.1 p.2) (fun p => p.2.Correct (a0 (2 ^ (p.1 + 1)))) 1 := by
  have hq : Poly upper fun p => p.2 := ⟨.inp, Query.pbd_leafCount .two_of_two⟩
  have hk : PolyU upper fun p => 2 ^ (p.1 + 1) :=
    hq.query_degree.resize (PBd.one_of_two.of_le fun p => by have := (p.1 + 1).two_pow_pos; omega).leafCount_un
  have lattice := Poly.resValue hk hq
  have hX : PBd upper fun p => 2 ^ p.1 * (2 * DOf (2 ^ p.1) 4 1 + 1) ^ 4 ^ 2 :=
    ((PBd.one_of_two.succ_pow Const.CPlane).add (.const 1)).of_le fun p =>
      (mul_pow_le_pow p.1).trans ((Nat.pow_le_pow_left (by omega) _).trans le_tsub_add)
  have whole : Vegas upper (fun p => twoOracles cs ca (a0 (2 ^ p.1))) (fun p => step p.1 p.2) ⊤ 1 :=
    .share (Poly.planeData hk) fun plane =>
      .plain_bind (.resText hk.weaken hq.weaken plane) (fun p => plain_resText p.1.2) (fun _ => le_rfl) fun value =>
        vegas_rest cs ca hk.weaken.weaken hq.weaken.weaken (value.resize lattice.leafCount.weaken.weaken)
          (fun _ => isUnit_resMat _) hX.weaken.weaken plane.weaken
  exact whole.imp fun p => (step_sure p.2 (near_a0 Nat.one_le_two_pow).le).of_top

/-- The spaces of the levels of the tower add up: the inputs of the calls have at most `(2N)^b` bits. -/
private theorem thrifty_tower {z d b : ℕ}
    (bottom : ∀ q : Query (EN 0), Thrifty (baseAns cs) R (enc q) (base q) (q.bits ^ z))
    (outside : ∀ k (q : Query (EN (k + 1))), ThriftyOutside (S' := planeSig (EN k)) (baseAns cs)
      (correct (a0 (2 ^ k))) R R (enc q) (step k q) ((2 * 2 ^ (k + 1)) ^ d * q.bits ^ z))
    (short : ∀ k (q : Query (EN (k + 1))), (step k q).Asks ⊤ (Sum.elim ⊤ fun q' => q'.bits ≤ (2 * 2 ^ (k + 1)) ^ b))
    (k : ℕ) (q : Query (EN k)) :
    Thrifty (baseAns cs) R (enc q) (rankTwo k q) (powers (2 * 2 ^ k) q.bits (d + b * z + 1, z)) := by
  have levels {M B} (hB : M ^ b ≤ B) (k) (hM : 2 * 2 ^ k ≤ M) (q : Query (EN k)) (hq : q.bits ≤ B) :
      Thrifty (baseAns cs) R (enc q) (rankTwo k q) ((k + 1) * (M ^ d * B ^ z)) := by
    induction k with
    | zero =>
      exact (bottom q).mono ((Nat.pow_le_pow_left hq z).trans
        ((Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))).trans_eq (one_mul _).symm))
    | succ k ih =>
      have own : (2 * 2 ^ (k + 1)) ^ d * q.bits ^ z ≤ M ^ d * B ^ z := by gcongr
      exact ((outside k q).mono own _ _ fun q' o => ⟨(rankTwo_sure q').of_top, ih (by omega) q'
        (((short k q).of_top _ o).trans ((Nat.pow_le_pow_left hM b).trans hB))⟩).mono (Nat.succ_mul ..).ge
  have pos : 0 < q.bits := two_pos.trans_le q.two_le_bits
  have depth : k + 1 ≤ 2 * 2 ^ k := by have := k.lt_two_pow_self; omega
  refine (levels (Nat.le_mul_of_pos_right _ pos) k le_rfl q (Nat.le_mul_of_pos_left _ (by positivity))).mono
    ((Nat.mul_le_mul_right _ depth).trans_eq ?_)
  rw [powers, mul_pow _ q.bits, ← pow_mul]
  ring

/-- The proof of Lemma 23.6 for the tree programs, the step on the way to 23.5 and 14.1 (`Part3.TowerTimes` states
(23.2) for the tower of programs and shares `le_of_recurrence`): 𝗍_N(β') is the least bound, and the two inequalities of
(23.2) hold, the second one also for N = 1. The program `R` carries out all RankTwo_N by calling itself, with the bound
of Step 1 (i). The exponents of 2N, of β' and in the bit length of the calls are named `c`, `e`, `b`; the paper takes
one constant `c` for them. The space is polynomial in 2N and β'. -/
theorem towerSteps_le (cs : ℕ) : ∃ᵈ R : BinaryTree, ∃ᵈ c : ℕ, ∃ᵈ e : ℕ, ∃ᵈ b : ℕ, ∃ᵈ c' : ℕ, ∃ᵈ z : ℕ × ℕ,
    (∀ k β (q : Query (EN (k + 1))), q.bits ≤ β → CallsItself cs R q ((2 * 2 ^ (k + 1)) ^ c * β ^ e)) ∧
    (∀ k β, IsLeast {T | SolvesUpTo cs R k β T} (towerSteps cs R k β)) ∧
    (∀ k β, towerSteps cs R (k + 1) β ≤
      (2 * 2 ^ (k + 1)) ^ c * β ^ e * (1 + towerSteps cs R k ((2 * 2 ^ (k + 1)) ^ b))) ∧
    (∀ k β, towerSteps cs R k β ≤ quasiR c' (2 ^ k) * β ^ e) ∧
    ∀ k (q : Query (EN k)), Thrifty (baseAns cs) R (enc q) (rankTwo k q) (powers (2 * 2 ^ k) q.bits z) := by
  have hq : Poly ⟨Σ k, Query (EN k), fun p => enc p.2, fun p => p.2.bits⟩ fun p => p.2 :=
    ⟨.inp, Query.pbd_leafCount .sz⟩
  obtain ⟨R, ⟨Y₀, Z₀, hY₀, hZ₀, bottom⟩, Y₁, Z₁, hY₁, hZ₁, outside⟩ := Vegas.exists_self (T := fun k => planeSig (EN k))
    (cor := fun k => correct (a0 (2 ^ k))) (hq.query_level.toPoly.eq (.const 0)) (vegas_base cs)
    (vegas_step cs 0).correct
  obtain ⟨e₀, le₀⟩ := hY₀.exists_le_pow Query.two_le_bits
  obtain ⟨c, e₁, le₁⟩ := exists_pow_upper hY₁
  obtain ⟨z₀, room₀⟩ := hZ₀.exists_le_pow Query.two_le_bits
  obtain ⟨d, z₁, room₁⟩ := exists_pow_upper hZ₁
  obtain ⟨z, hz₀, hz₁⟩ : ∃ᵈ z, z₀ ≤ z ∧ z₁ ≤ z := ⟨_, le_max_left .., le_max_right ..⟩
  have more {k} (q : Query (EN k)) {i} (h : i ≤ z) : q.bits ^ i ≤ q.bits ^ z :=
    Nat.pow_le_pow_right (two_pos.trans_le q.two_le_bits) h
  obtain ⟨b, short⟩ : ∃ᵈ b : ℕ, ∀ k (q : Query (EN (k + 1))), (step k q).Asks ⊤
      (Sum.elim ⊤ fun q' => q'.bits ≤ (2 * 2 ^ (k + 1)) ^ b) := ⟨Const.CBits, fun k q => (step_asks q).mono fun
    | .inl _ => fun _ => trivial
    | .inr _ => fun h => h.1.trans (Nat.pow_le_pow_left (by omega) _)⟩
  obtain ⟨e, he₀, he₁⟩ : ∃ᵈ e, e₀ ≤ e ∧ e₁ ≤ e := ⟨_, le_max_left .., le_max_right ..⟩
  have up {k} (q : Query (EN k)) {β i} (h : q.bits ≤ β) (he : i ≤ e) : q.bits ^ i ≤ β ^ e :=
    (Nat.pow_le_pow_left h i).trans (Nat.pow_le_pow_right (two_pos.trans_le (q.two_le_bits.trans h)) he)
  have zero (β) : SolvesUpTo cs R 0 β (β ^ e) :=
    fun q hq => (bottom q).1.mono (mod_cast (le₀ q).trans (up q hq he₀))
  have self (k β) (q : Query (EN (k + 1))) (hq : q.bits ≤ β) :
      CallsItself cs R q ((2 * 2 ^ (k + 1)) ^ c * β ^ e) :=
    (outside k q).1.mono (mod_cast (le₁ k q).trans (Nat.mul_le_mul_left _ (up q hq he₁)))
  have succ (k β T) (h : SolvesUpTo cs R k ((2 * 2 ^ (k + 1)) ^ b) T) :
      SolvesUpTo cs R (k + 1) β ((2 * 2 ^ (k + 1)) ^ c * β ^ e * (1 + T)) := fun q hq =>
    have : β ≠ 0 := (two_pos.trans_le (q.two_le_bits.trans hq)).ne'
    (self k β q hq).cut (by simp [this]) (short k q).of_top h
  have ne (k) : ∀ β, {T | SolvesUpTo cs R k β T}.Nonempty := by
    induction k with
    | zero => exact fun β => ⟨_, zero β⟩
    | succ k ih => exact fun β => ⟨_, succ k β _ (ih _).some_mem⟩
  have mem (k β) : SolvesUpTo cs R k β (towerSteps cs R k β) :=
    fun q hq => .sInf (ne k β) fun _ h => h q hq
  have first (k β) := sInf_le (s := {T | SolvesUpTo cs R (k + 1) β T}) (succ k β _ (mem k _))
  refine ⟨R, c, e, b, 3 * (c + b * e + 1), _, self, fun k β => ⟨mem k β, fun _ => sInf_le⟩, first, fun k β => ?_,
    thrifty_tower (fun q => (bottom q).2.mono ((room₀ q).trans (more q hz₀)))
      (fun k q => (outside k q).2.mono ((room₁ k q).trans (Nat.mul_le_mul_left _ (more q hz₁)))) short⟩
  simpa [quasiR] using le_of_recurrence (t := towerSteps cs R) (fun β => sInf_le (zero β)) first k β

section
variable {c e : ℕ} (own : ∀ k (q : Query (EN (k + 1))) I, (step k q).Asked
  ((baseAns cs).add (correct (a0 (2 ^ k)))) (.inl I) → (InterfaceCode.q I).size ≤ (2 * 2 ^ (k + 1)) ^ c * q.bits ^ e)
include own

/-- Proof of Lemma 23.6, Step 3: the calls to the sampling oracle within the calls to the smaller rings, whose inputs
have at most `M^b` bits, are made on instances of dimension at most `M^P` and of at most `M^(c + b e)` bits; here
`M = 2N`, `b = Const.CBits`, `P = Const.CPlane`, and `c`, `e` are the exponents of Step 1 (ii). -/
theorem calls_within {M : ℕ} (hM : 2 * 2 ^ k ≤ M) (q : Query (EN k)) (hq : q.bits ≤ M ^ Const.CBits) :
    (rankTwo k q).Asks (baseAns cs) fun I =>
      OnInstance (M ^ Const.CPlane) I ∧ (InterfaceCode.q I).size ≤ M ^ (c + Const.CBits * e) := by
  refine ((rankTwo_asks q).mono (OnInstance.mono (Nat.pow_le_pow_left hM _))).of_top.and ?_
  induction k with
  | zero => exact (base_asks q _).of_top
  | succ k ih =>
    have half : 2 * 2 ^ k ≤ M := by omega
    refine .answer_asked (fun q' _ => (rankTwo_sure q').of_top) (fun I o => ?_) fun q' o =>
      ih half q' (((step_asks q).of_top _ o).1.trans (Nat.pow_le_pow_left half _))
    rw [pow_add, pow_mul]
    exact (own k q I o).trans (Nat.mul_le_mul (Nat.pow_le_pow_left hM c) (Nat.pow_le_pow_left hq e))

private theorem calls_le (q : Query (EN k)) : (rankTwo k q).Asks (baseAns cs) fun I =>
    (InterfaceCode.q I).size ≤ (2 * 2 ^ k) ^ (c + Const.CBits * e) * q.bits ^ e := by
  obtain _ | k := k
  · exact (base_asks q _).of_top
  have half : 2 * 2 ^ k ≤ 2 * 2 ^ (k + 1) := by omega
  have pos : 0 < q.bits := two_pos.trans_le q.two_le_bits
  refine .answer_asked (fun q' _ => (rankTwo_sure q').of_top) (fun I o => (own k q I o).trans ?_) fun q' o => ?_
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (Nat.le_add_right ..))
  have short : q'.bits ≤ (2 * 2 ^ (k + 1)) ^ Const.CBits :=
    ((step_asks q).of_top _ o).1.trans (Nat.pow_le_pow_left half _)
  exact (calls_within own half q' short).mono fun _ call => call.2.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos))

end

/-- Proof of Lemma 23.6, Steps 1 (ii) and 3: the sizes of the output and of the calls to the sampling oracle. -/
private theorem exists_sizes (cs : ℕ) : ∃ᵈ (o : ℕ) (c : ℕ) (e : ℕ), ∀ k (q : Query (EN k)),
    (rankTwo k q).Sure (baseAns cs) (leafCount · ≤ q.bits ^ o) ∧
    (rankTwo k q).Asks (baseAns cs) fun I => (InterfaceCode.q I).size ≤ (2 * 2 ^ k) ^ c * q.bits ^ e := by
  obtain ⟨_, e₀, bottom⟩ := (vegas_base cs).exists_pow one_pos Query.two_le_bits
  obtain ⟨_, _, Q, O, _, -, hQ, hO, -, outside⟩ := (vegas_step cs 0).correct.runs
  obtain ⟨c, e, asks⟩ := exists_pow_upper hQ
  obtain ⟨c', e', out⟩ := exists_pow_upper hO
  refine ⟨max e₀.out (c' + e'), c + Const.CBits * e, e, fun k q => ⟨?_, calls_le
    (fun k q I o => (Nat.le_add_left ..).trans (((outside ⟨k, q⟩).asks _ o).trans (asks k q))) q⟩⟩
  have pos : 0 < q.bits := two_pos.trans_le q.two_le_bits
  obtain _ | k := k
  · exact (bottom q _ le_rfl).out.mono fun _ le => le.trans (Nat.pow_le_pow_right pos (le_max_left ..))
  refine .answer (fun q' => (rankTwo_sure q').of_top) ((outside ⟨k, q⟩).out.mono fun _ le => le.trans ?_)
  calc O ⟨k, q⟩ ≤ (2 * 2 ^ (k + 1)) ^ c' * q.bits ^ e' := out k q
    _ ≤ q.bits ^ c' * q.bits ^ e' := by gcongr; exact (mul_comm ..).trans_le q.two_pow_le_bits
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right pos (le_max_right ..)

/-- The assertions of Proposition 23.5 for the constant `c_s`, the ring 𝓞_N with N = 2^k and the program `R`. The
exponent of 2^(log² 2N) is `a`, that of 2N is `b` (`s` in the bound for the space), those of β' are `e`; the paper takes
one constant `C` for them. The executions of Approx in RankTwo_N take place over the rings 𝓞_(2^j) with 2^j < N, for
δ = 4 and η = 1. -/
structure Planes (cs a b s : ℕ) (e : Expo ℕ) (R : BinaryTree) (k : ℕ) : Prop where
  /-- Proposition 23.5 (a), for every number `a₀ ≥ C_a Θ₀(N)⁴`, hence for every `a₀ ≃ C_a Θ₀(N)⁴` -/
  defect : (∀ q (a₀ : ℚ), Const.Ca * Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ^ 4 ≤ a₀ → (rankTwo k q).Sure ⊤ (q.Correct a₀)) ∧
    ∀ j < k, DOf (2 ^ j) 4 1 ≤ (2 * 2 ^ k) ^ b
  /-- Proposition 23.5 (b) -/
  cost : ∀ (q : Query (EN k)) (β : ℕ), q.bits ≤ β →
    (rankTwo k q).Asks (baseAns cs)
      (SampleFits ((2 * 2 ^ k) ^ b) ((2 * 2 ^ k) ^ b * β ^ e.calls) ((2 * 2 ^ k) ^ b * β ^ e.bits)) ∧
    Solves (gaussian cs) R (enc q) (rankTwo k q) (q.Correct (a0 (2 ^ k))) (quasiR a (2 ^ k) * β ^ e.steps)
  /-- The output is short. On the machine of the paper the number of steps bounds its length; the tree machine shares
  subtrees, so that this is a separate assertion. -/
  size : ∀ (q : Query (EN k)) (β : ℕ), q.bits ≤ β → (rankTwo k q).Sure (baseAns cs) (leafCount · ≤ β ^ e.out)
  /-- The space is polynomial in every execution, as in Proposition D.4 (a). -/
  space : ∀ (q : Query (EN k)) (β : ℕ), q.bits ≤ β →
    Thrifty (baseAns cs) R (enc q) (rankTwo k q) ((2 * 2 ^ k) ^ s * β ^ e.space)

/-- The assertions of Proposition 23.5 remain true if the constants are increased. -/
theorem Planes.mono {a a' b b' s s' : ℕ} {e e' : Expo ℕ} (h : Planes cs a b s e R k) (ha : a ≤ a') (hb : b ≤ b')
    (hs : s ≤ s') (he : e ≤ e') : Planes cs a' b' s' e' R k := by
  have dim : (2 * 2 ^ k) ^ b ≤ (2 * 2 ^ k) ^ b' := Nat.pow_le_pow_right (by positivity) hb
  have room : (2 * 2 ^ k) ^ s ≤ (2 * 2 ^ k) ^ s' := Nat.pow_le_pow_right (by positivity) hs
  have pow {q : Query (EN k)} {β i j : ℕ} (hβ : q.bits ≤ β) (h : i ≤ j) : β ^ i ≤ β ^ j :=
    Nat.pow_le_pow_right (two_pos.trans_le (q.two_le_bits.trans hβ)) h
  exact ⟨⟨h.defect.1, fun j hj => (h.defect.2 j hj).trans dim⟩, fun q β hβ =>
    ⟨(h.cost q β hβ).1.mono (SampleFits.mono dim (mod_cast Nat.mul_le_mul dim (pow hβ he.2.1))
        (mod_cast Nat.mul_le_mul dim (pow hβ he.2.2.2.2))),
      (h.cost q β hβ).2.mono (mul_le_mul' (quasiR_mono_left (mod_cast ha)) (mod_cast pow hβ he.1))⟩,
    fun q β hβ => (h.size q β hβ).mono fun _ le => le.trans (pow hβ he.2.2.1),
    fun q β hβ => (h.space q β hβ).mono (Nat.cast_le.2 (Nat.mul_le_mul room (pow hβ he.2.2.2.1)))⟩

/-- The proof of Proposition 23.5 for the tree programs (trusted form: `Part3.RankTwo`). The steps in (b) are bounded by
Lemma 23.6. -/
theorem planes : 6 ≤ Const.Ca ∧ (∀ N ≥ 1, Near (a0 N) (Const.Ca * Theta0 N N ^ 4)) ∧
    ∀ cs, ∃ᵈ R : BinaryTree, ∃ᵈ a : ℕ, ∃ᵈ b : ℕ, ∃ᵈ s : ℕ, ∃ᵈ e : Expo ℕ, ∀ k, Planes cs a b s e R k := by
  refine ⟨Const.six_le_Ca, fun _ => near_a0, fun cs => ?_⟩
  obtain ⟨R, _, e, _, c', z, -, least, -, bound, space⟩ := towerSteps_le cs
  obtain ⟨o, c, b, sizes⟩ := exists_sizes cs
  obtain ⟨f, fits⟩ := exists_fits
  obtain ⟨P, dim, hD⟩ : ∃ᵈ P : ℕ, (∀ k q, (rankTwo k q).Asks ⊤ (OnInstance ((2 * 2 ^ k) ^ P))) ∧
    ∀ k, DOf (2 ^ k) 4 1 ≤ (2 * 2 ^ k) ^ P := ⟨_, fun _ => rankTwo_asks, DOf_le⟩
  obtain ⟨d, hP, hc⟩ : ∃ᵈ d, P ≤ d ∧ (c + 1) * (f + 1) ≤ d := ⟨_, le_max_left .., le_max_right ..⟩
  refine ⟨R, c', d, z.1, ⟨e, b, o, z.2, b * f⟩, fun k => {
    defect := ⟨fun q _ => rankTwo_sure_of_le q, fun j hj => (hD j).trans ?degree⟩
    cost q β hβ := ⟨?calls, ((least k β).1 q hβ).mono (bound k β)⟩
    size q β hβ := (sizes k q).1.mono fun _ le => le.trans (Nat.pow_le_pow_left hβ o)
    space q β hβ := (space k q).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hβ z.2)) }⟩
  case degree =>
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right two_pos hj.le)) P).trans
      (Nat.pow_le_pow_right (by positivity) hP)
  case calls =>
    have two : 2 ≤ 2 * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k)
    have pos : 0 < β := two_pos.trans_le (q.two_le_bits.trans hβ)
    have large : 2 ≤ (2 * 2 ^ k) ^ (c + 1) * β ^ b :=
      (two.trans (Nat.le_self_pow c.succ_ne_zero _)).trans (Nat.le_mul_of_pos_right _ (by positivity))
    refine ((dim k q).of_top.and (sizes k q).2).mono fun I call => ?_
    have short : (InterfaceCode.q I).size ≤ (2 * 2 ^ k) ^ (c + 1) * β ^ b := call.2.trans (by gcongr; omega)
    obtain ⟨encoded, printed⟩ : c + 1 ≤ d ∧ (c + 1) * f ≤ d := by rw [mul_add_one] at hc; omega
    refine (fits large I call.1 short).mono (by gcongr) ?_ ?_ I
    · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) encoded)
    · rw [mul_pow, ← pow_mul, ← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) printed)

/-- Every input of a rank-two oracle has a correct answer, for every number `a₀ ≥ C_a Θ₀(N)⁴`. -/
theorem exists_correct_of_le {a₀ : ℚ} (le : Const.Ca * Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ^ 4 ≤ a₀) (q : Query (EN k)) :
    ∃ a, q.Correct a₀ a :=
  have ⟨_, _, _, _, _, h⟩ := planes.2.2 4
  have solves := ((h k).cost q _ le_rfl).2
  Solves.exists_good ⟨fun a out => (h k).defect.1 q a₀ le a (out.mono fun _ _ _ => trivial), solves.cost, solves.takes⟩
    (nonempty_gaussBits le_rfl) (by unfold quasiR; finiteness)

theorem exists_correct (q : Query (EN k)) : ∃ a, q.Correct (a0 (2 ^ k)) a :=
  exists_correct_of_le (near_a0 Nat.one_le_two_pow).le q

/-- There are Gaussian sampling oracles and correct rank-two oracles, for every number `a₀ ≃ C_a Θ₀(N)⁴`. -/
theorem nonempty_gaussTwo {a₀ : ℚ} (near : Near a₀ (Const.Ca * Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ^ 4)) :
    ∀ q, (gaussTwo (E := EN k) a₀ q).Nonempty
  | .inl q => nonempty_gauss q
  | .inr q => have ⟨a, h⟩ := exists_correct_of_le near.le q; ⟨.pure a, fun b hb => by simp_all [correct]⟩

end RankTwo

end QL
