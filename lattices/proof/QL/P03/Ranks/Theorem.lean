/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Ranks.Move
public import QL.P03.Ranks.Numbers
import QL.Close.Short.FP
import QL.Num.Logs.Basic

/-! # Paper 3, Theorem 20.1 -/

public section

namespace QL.P03

open QL.Common Real

/-! ## The parameters can be computed -/

section
variable {Γ : Ctx} {k m q : Γ.ι → ℕ} {α : Γ.ι → ℚ}

theorem polyA_lgInv (hα : Poly Γ α) : PolyA Γ fun i => app (lgInv (α i)) := by poly

theorem polyA_slope (hk : Poly Γ k) (hq : Poly Γ q) (hα : Poly Γ α) (h : ∀ i, 1 ≤ k i) (h' : ∀ i, 2 ≤ q i) :
    PolyA Γ fun i => app (slope (k i) (q i) (α i)) := by
  have denominator : PolyA Γ fun i => app (4 * k i * logb 2 (q i)) := by poly
  exact ((polyA_lgInv hα).pow (.const _)).div (.inv_of_one_le denominator fun i => by logs [h i, h' i])

theorem polyU_ceilStar (hk : PolyU Γ k) (hm : PolyU Γ m) (hq : Poly Γ q) (hα : Poly Γ α) :
    PolyU Γ fun i => ceilStar (k i) (m i) (q i) (α i) := by
  unfold ceilStar
  poly

/-- `⌈N_*⌉`, if a bound `m` is known. -/
theorem polyU_ceil_rankStar (hk : PolyU Γ k) (hm : PolyU Γ m) (hq : Poly Γ q) (hα : Poly Γ α) (pos : ∀ i, 0 < q i)
    (rate : ∀ i, 0 < α i ∧ α i < 1) {N : Γ.ι → ℕ} (eN : ∀ i, N i = ⌈rankStar (k i) (q i) (α i)⌉₊)
    (le : ∀ i, N i ≤ m i) :
    PolyU Γ N :=
  (polyU_ceilStar hk hm hq hα).congr fun i =>
    congrArg UnaryNumber.mk ((ceilStar_eq (pos i) (rate i).1 (rate i).2 (eN i ▸ le i)).trans (eN i).symm)

/-- The integer that is given to Proposition 20.4 in part (b) can be computed. -/
theorem poly_attFactor (κ : ℕ) {n : Γ.ι → ℕ} (hk : Poly Γ k) (hq : Poly Γ q) (hα : Poly Γ α) (hn : Poly Γ n)
    (h : ∀ i, 1 ≤ k i) (h' : ∀ i, 2 ≤ q i) : Poly Γ fun i => attFactor κ (n i) (k i) (q i) (α i) := by
  poly [polyA_slope, attFactor, appUp]

private theorem inv_le_slope {κ : ℕ} {a : LweArgs} (hk : 1 ≤ a.k) (hq : 2 ≤ a.q) (hα : 1 ≤ lgInv a.α) :
    (1 / (4 * a.k * a.q) : ℚ) ≤ (1 + 3 / (5 * κ) : ℚ) * slope a.k a.q a.α := by
  have rate : 1 ≤ lgInv a.α ^ 2 := one_le_pow₀ hα
  have modulus : logb 2 a.q ≤ a.q := (logb_le_iff_le_two_pow (by positivity)).2 (mod_cast a.q.lt_two_pow_self.le)
  logs [slope, one_le_logb_natCast hq]

/-- The increased dimension «can be computed from rational approximations of `ℓ_α`, `ℓ_α'` and `ℓ_q'`». -/
theorem poly_lweDim (κ : ℕ) {a : Γ.ι → LweArgs} (ha : Poly Γ a) (hk : Poly Γ k) (hq : Poly Γ q) (hα : Poly Γ α)
    (h : ∀ i, 1 ≤ (a i).k ∧ 2 ≤ (a i).q ∧ 1 ≤ lgInv (a i).α) (h' : ∀ i, 2 ≤ q i) :
    Poly Γ fun i => lweDim κ (a i) (k i) (q i) (α i) := by
  have pos i : (0 : ℚ) < 1 / (4 * (a i).k * (a i).q) := by obtain ⟨_, _, _⟩ := h i; positivity
  have low i := inv_le_slope (κ := κ) (h i).1 (h i).2.1 (h i).2.2
  have given := (PolyA.ratCast (.const (1 + 3 / (5 * κ) : ℚ))).mul
    (polyA_slope (LweArgs.poly_k ha) (LweArgs.poly_q ha) (LweArgs.poly_α ha) (h · |>.1) (h · |>.2.1))
  have inverse := given.inv (fun i => ((Rat.cast_pos.2 (pos i)).trans_le (low i)).ne')
    (PLog.of_rat_le given (by poly) pos fun i => (low i).trans (le_abs_self _))
  have := (polyA_slope (.const 1) hq hα (fun _ => le_rfl) h').div inverse
  poly [lweDim]

end

/-- The level of a number `ξ` with `2 - ξ ≤ ε/16`. -/
@[expose] def redLevel (κ : ℕ) : ℕ := Nat.clog 2 (16 * κ)

/-- The number that `k` has to exceed in parts (a) and (b) for `K = κ` and `ε = 1/κ`. -/
@[expose] def kRed (κ : ℕ) : ℕ := ranksT κ (eCount (redLevel κ)) (cMove (2 * κ))

/-- The constant of parts (a) and (b). -/
@[expose] def cRed (κ : ℕ) : ℕ := kRed κ ^ κ

/-- The constant of Theorem 20.1. -/
@[expose] def cRanks (κ : ℕ) : ℕ := cRed κ + (kRed (5 * κ) ^ κ + 3)

theorem cRed_le_cRanks (κ : ℕ) : cRed κ ≤ cRanks κ := Nat.le_add_right ..

theorem two_sub_xi_redLevel_le {κ : ℕ} (hκ : 2 ≤ κ) : 2 - xi (redLevel κ) ≤ 1 / κ / 16 :=
  (two_sub_xi_le _).trans (by logs [redLevel])

section
variable {κ n : ℕ} {a : LweArgs}

/-- The hypotheses of Theorem 20.1, with the constants of the library. -/
abbrev RedBig (κ : ℕ) : LweArgs → ℕ → Prop := RanksBig κ cB (eCount (redLevel κ)) (cMove (2 * κ))

theorem kRed_le_cRed (hκ : 2 ≤ κ) : kRed κ ≤ cRed κ := Nat.le_self_pow (by omega) _

theorem LweArgs.InRanks.big (H : a.InRanks κ (cRed κ) n) (hκ : 2 ≤ κ) : RedBig κ a n :=
  ⟨H.mono (mod_cast one_le_two.trans hκ) le_rfl (kRed_le_cRed hκ), hκ, one_le_cB, cB_le,
    H.le_dim_of_pow (one_le_two.trans hκ) le_rfl⟩

private theorem LweArgs.InRanks.pow_kRed_le (H : a.InRanks κ (cRed κ) n) (hκ : 2 ≤ κ) : a.k ^ kRed κ ≤ a.k ^ cRed κ :=
  Nat.pow_le_pow_right H.valid.1 (kRed_le_cRed hκ)

theorem LweArgs.InRanks.toRed (H : a.InRanks κ (cRanks κ) n) (hκ : 2 ≤ κ) : a.InRanks κ (cRed κ) n :=
  H.mono (mod_cast one_le_two.trans hκ) le_rfl (cRed_le_cRanks κ)

/-- Part (a) is applied with `5 K` in the rank `m'`. -/
private theorem LweArgs.InRanks.five_mul {N k' q' : ℕ} {α' : ℚ} {K : ℝ} (H : a.InRanks κ (cRanks κ) n) (hκ : 2 ≤ κ)
    (hK : 1 ≤ K ∧ K ≤ κ) (T : a.Target K (1 / κ) k' q' α') (eN : N = ⌈rankStar (lweDim κ a k' q' α') q' α'⌉₊) :
    RedBig (5 * κ) a N := by
  obtain ⟨one_le_K, K_le⟩ := hK
  have big := (H.toRed hκ).big hκ
  have pow_le : kRed (5 * κ) ^ κ ≤ cRanks κ := by unfold cRanks; omega
  have wider : a.InRanks (5 * κ : ℕ) (kRed (5 * κ)) n :=
    H.mono (one_le_K.trans K_le) (mod_cast by omega) ((Nat.le_self_pow (by omega) _).trans pow_le)
  exact { wider with
    two := by omega
    one_le := one_le_cB
    const_le := cB_le
    ranksT_le := H.le_dim_of_pow (by omega) pow_le
    le_rank := le_trans (by push_cast; gcongr) (big.le_lwe_rank T ⟨one_le_K, K_le⟩ eN)
    rank_le := (big.lwe_rank_le T ⟨one_le_K, K_le⟩ eN).trans (by push_cast; gcongr) }

end

theorem InvertRange.dim_le {N k q p : ℕ} {α γ ε : ℝ} (H : InvertRange (2 ^ 8) N k q p α γ ε) : k ≤ N := by
  logs [H.dim.2]

private theorem InvertRange.two_le {N k q p : ℕ} {α γ ε : ℝ} (H : InvertRange (2 ^ 8) N k q p α γ ε) : 2 ≤ N := by
  logs [H.rank]

section
variable {κ : ℕ} (hκ : 2 ≤ κ) {Γ : Ctx} {a : Γ.ι → LweArgs} {n n' k' q' : Γ.ι → ℕ} {α' : Γ.ι → ℚ} {K : Γ.ι → ℝ}
  (hk : PolyU Γ fun i => (a i).k) (ha : Poly Γ a) (H : ∀ i, (a i).InRanks κ (cRed κ) (n i))
include hκ hk ha H

omit hκ H in
/-- `N₀` can be computed. -/
theorem polyU_redRank (big : ∀ i, RedBig κ (a i) (n i)) : PolyU Γ fun i => redRank κ (a i) := by
  let test i (j : ℕ) := ((a i).q ^ (2 * (a i).k * (8 * κ - 1)) * (a i).α ^ (8 * κ * (j + 1)) : ℚ) < 1
  have le_iff i j : redRank κ (a i) ≤ j ↔ test i j := (big i).redRank_le_iff
  have found i : ∃ j, test i j := ⟨_, (le_iff i _).1 le_rfl⟩
  have least i : Nat.find (found i) = redRank κ (a i) :=
    le_antisymm (Nat.find_min' _ ((le_iff i _).1 le_rfl)) ((le_iff i _).2 (Nat.find_spec (found i)))
  have bound := (hk.bd.pow (κ + 2)).of_le fun i => (least i).trans_le (big i).redRank_le_pow
  exact (Poly.un_natFind bound (by poly [test])).congr fun i => congrArg UnaryNumber.mk (least i)

omit hk in
/-- The number of further coordinates in part (c) can be computed. -/
theorem polyU_further {p : Γ.ι → ℕ} (hn : PolyU Γ n') (hk' : Poly Γ k') (hq' : Poly Γ q') (hα' : Poly Γ α')
    (T : ∀ i, (a i).Target (K i) (1 / κ) (k' i) (q' i) (α' i)) (hK : ∀ i, 1 ≤ K i ∧ K i ≤ κ)
    (eN : ∀ i, n' i = ⌈rankStar (lweDim κ (a i) (k' i) (q' i) (α' i)) (q' i) (α' i)⌉₊)
    (hp : ∀ i, logb 2 (2 ^ 8 * n' i / α' i) ≤ p i) :
    PolyU Γ fun i => lweDim κ (a i) (k' i) (q' i) (α' i) - k' i :=
  .of_bd ((poly_lweDim κ ha hk' hq' hα' (fun i => ((H i).big hκ).lower) (T · |>.modulus)).nat_sub hk')
    (hn.bd.of_le fun i =>
    (Nat.sub_le ..).trans (((H i).big hκ).lwe_invertRange (T i) (hK i) (eN i) (hp i)).dim_le)

theorem poly_at_ranks {G : Type} [Gates G] [Gates.Matrices G] {V : Γ.ι → QuantumCircuit G} (hn : PolyU Γ n')
    (hV : Poly Γ fun i => unary (V i).inputQubits) (broken : ∀ i, (a i).Broken (V i)) :
    Poly Γ fun i => LweAt.mk (a i) (n' i) := by
  have hm : PolyU Γ fun i => (a i).m :=
    .of_bd (LweArgs.poly_m ha) ((hk.bd.pow κ).of_le fun i => ((H i).big hκ).samples_le)
  have hp : PolyU Γ fun i => (a i).p :=
    .of_bd (LweArgs.poly_p ha) ((PolyU.of_unary hV).bd.of_le fun i => ((broken i).le (H i).valid).2.2.2)
  have hδ := LweArgs.poly_δ ha
  have hδ' : PolyU Γ fun i => ⌈1 / (a i).δ⌉₊ :=
    .of_bd (by poly) ((hk.bd.pow κ).of_le fun i => ((H i).big hκ).ceil_inv_success_le)
  poly [poly_at_mk]

end

/-! ## The three parts, for boxes -/

/-- The integers of parts (a) and (b) for `K = κ` and `ε = 1/κ`, and those of part (c) for `κ'`. -/
@[expose] noncomputable def rankRules (κ κ' : ℕ) : RankRules :=
  ⟨redFactor κ, fun k q α n => attFactor κ n k q α, fun a k' q' α' => lweDim κ' a k' q' α' - k'⟩

theorem quick_rankRules (κ κ' : ℕ) : (rankRules κ κ').Quick where
  f₀ := by
    have given := Poly.given (x := fun a : LweArgs => a)
    exact Poly.fp (show Poly (.given fun a : LweArgs => a) (redFactor κ) by poly [redFactor])
  g := Poly.fp (poly_attFactor κ Poly.given.fst Poly.given.snd.fst Poly.given.snd.snd.fst Poly.given.snd.snd.snd
    (·.2.1) (·.2.2))
  d := Poly.fp (.nat_sub (poly_lweDim κ' Poly.given.fst Poly.given.snd.fst Poly.given.snd.snd.fst
    Poly.given.snd.snd.snd (·.2.1) (·.2.2)) Poly.given.snd.fst)

@[inherit_doc rankRules] noncomputable abbrev ranksSetup (κ : ℕ) (κ' : ℕ := κ) : Setup :=
  setup (2 * κ) (redLevel κ) (rankRules κ κ')

section
variable {K ε : ℝ} {Φ : Setup → ℕ → ℝ → ℝ → Prop} {κ : ℕ} (hκ : 2 ≤ κ) (hK : K ≤ κ) (hε : 1 / κ ≤ ε)
include hκ hK hε

theorem Chosen.of_ranks (h : Φ (ranksSetup κ) cB κ (1 / κ)) : Chosen K ε Φ :=
  .of_setup _ rfl hK hε h hκ (quick_rankRules ..)

/-- In part (c), `ε` is decreased to `3/(5 κ)`. -/
theorem Chosen.of_padded (h : Φ (ranksSetup (5 * κ) κ) cB κ (3 / (5 * κ))) : Chosen K ε Φ :=
  .of_rat (κ := 2 * (5 * κ)) (i₀ := redLevel (5 * κ)) κ (3 / (5 * κ)) (quick_rankRules (5 * κ) κ) (mod_cast hK)
    (by positivity) (by push_cast; exact RanksBig.lweEps_le.trans hε) (by push_cast; exact h)

end

section
variable {κ : ℕ} {ι : Type} [Enc ι] {a : ι → LweArgs} {n N p k' q' b : ι → ℕ} {α' : ι → ℚ} {K : ι → ℝ}

private theorem cast_two_mul_level [Circuits] {B : Setup} :
    moveText B cB (2 * κ : ℕ) (1 / (2 * κ : ℕ)) = moveText B cB (2 * κ) (1 / κ / 2) := by
  rw [div_div, mul_comm (κ : ℝ), Nat.cast_mul, Nat.cast_ofNat]

variable [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] (hκ : 2 ≤ κ)
include hκ

/-- Proposition 20.4 is applied to the algorithm of Theorem B, for numbers `N₀` and `f₀` that are at hand. -/
private theorem sivpBy_moved (hz : Poly (.of ι) fun i => LweAt.mk (a i) (n i)) (hb : PolyU (.of ι) b)
    (big : ∀ i, RedBig κ (a i) (n i)) (κ' : ℕ) (hN : PolyU (.of ι) fun i => redRank κ (a i))
    (hf : Poly (.of ι) fun i => redFactor κ (a i)) :
    SivpBy (fun w β => (a w.1).By β) n (fun i => (1 + 1 / κ) * slope (a i).k (a i).q (a i).α * n i)
      (fun i => (a i).k ^ kRed κ) b fun i => let N₀ := redRank κ (a i)
        (moveText (ranksSetup κ κ') cB (2 * κ) (1 / κ / 2) N₀ (n i) (redFactor κ (a i)) (n i)).afterWriting
          [20, 1, 11] ((thmBBoth (redLevel κ) (a i) N₀).box (N₀ ^ cMove (2 * κ))) := by
  have hk : PolyU (.of ι) fun i => (a i).k := poly_at_k hz
  have hn : PolyU (.of ι) n := LweAt.polyU_n hz
  have ha : Poly (.of ι) a := LweAt.poly_a hz
  have hα : Poly (.of ι) fun i => (a i).α := LweArgs.poly_α ha
  have last i : 2 ≤ redRank κ (a i) ∧ redRank κ (a i) ≤ redRank κ (a i) := ⟨(big i).two_le_redRank, le_rfl⟩
  have range i := (big i).red_inRange (last i) (two_sub_xi_redLevel_le hκ)
  have args := poly_at_mk hk (poly_at_m hz) (LweArgs.poly_q ha) (poly_at_p hz) hα (LweArgs.poly_δ ha)
    (poly_at_inv hz :) (LweArgs.poly_solver ha) hN
  have size := hN.un_pow (cMove (2 * κ))
  have level : 1 ≤ xi (redLevel κ) ∧ xi (redLevel κ) ≤ xi (redLevel κ) := ⟨(xi_spec.1 _).1, le_rfl⟩
  obtain ⟨_, _, unitary⟩ :=
    (sivpBy_thmB size level args range fun i => (big i).red_factor (last i)).solver (last · |>.1)
  have move := sivpBy_move (κ := 2 * κ) (R := rankRules κ κ') (by omega) (redLevel κ) hN hn hf hn hb
    fun i =>
    { rank := (big i).le_redRank_of_const
      factor := (big i).lg_redRank_le
      lower := (big i).redRank_le_mul
      upper := (big i).rank_le_mul_redRank
      given := ⟨le_rfl, le_add_of_nonneg_right zero_le_two⟩
      input := ⟨one_le_two.trans (big i).two_le_rank, le_rfl⟩ }
  rw [cast_two_mul_level] at move
  exact (move.afterWriting _ unitary fun _ _ _ _ => Solver.sivp_emb).mono (fun _ _ h => h)
    (fun i => (big i).red_result) (by poly) fun i => (big i).red_count

/-- P03 Theorem 20.1 (a). -/
theorem sivpBy_red (hz : Poly (.of ι) fun i => LweAt.mk (a i) (n i)) (hb : PolyU (.of ι) b)
    (H : ∀ i, RedBig κ (a i) (n i)) (κ' : ℕ := κ) :
    SivpBy (fun w β => (a w.1).By β) n (fun i => (1 + 1 / κ) * slope (a i).k (a i).q (a i).α * n i)
      (fun i => (a i).k ^ kRed κ) b fun i => toRank (ranksSetup κ κ') cB κ (1 / κ) (a i) (n i) := by
  have hk : PolyU (.of ι) fun i => (a i).k := poly_at_k hz
  have ha : Poly (.of ι) a := LweAt.poly_a hz
  have hf : Poly (.of ι) fun i => redFactor κ (a i) := by poly [redFactor]
  have hN := polyU_redRank hk ha H
  let numbers i := (redRank κ (a i), redFactor κ (a i))
  have par := Recorded.le (v := numbers)
  have read := Recorded.read (v := numbers)
  have moved := sivpBy_moved hκ (hz.le par) (hb.le par) (fun z => H z.1.1) κ'
    (.of_bd read.fst (hN.bd.le par)) read.snd
  refine .stored (v := numbers) [20, 1, 10] (hN.toPoly.mk hf) (moved.provided fun z => ?_)
  have big := H z.1.1
  refine ⟨le_trans (by omega) (add_two_le_moveC (by omega)), two_sub_xi_redLevel_le hκ,
    le_trans ?_ big.le_redFactor, big.redFactor_le⟩
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (logb_natCast_nonneg _))

/-- P03 Theorem 20.1 (b). -/
theorem viaSivp_att [∀ i, NeZero (a i).q] (hk : PolyU (.of ι) fun i => (a i).k) (hq : Poly (.of ι) fun i => (a i).q)
    (hf : Poly (.of ι) fun i => attFactor κ (n i) (a i).k (a i).q (a i).α) (hn : PolyU (.of ι) n) (hN : PolyU (.of ι) N)
    (H : ∀ i, (a i).InRanks κ (cRed κ) (n i)) (eN : ∀ i, N i = ⌈rankStar (a i).k (a i).q (a i).α⌉₊)
    (hp : ∀ i, logb 2 (2 ^ 8 * N i / (a i).α) ≤ p i) :
    ViaSivp (BySivp n (fun i => (1 - 1 / κ) * slope (a i).k (a i).q (a i).α * n i) fun i => (a i).k ^ cRed κ)
      (fun i => (a i).k) N (fun i => (a i).q) p (fun i => (a i).α) (fun i => (a i).k ^ cRed κ)
      fun i => FromRank (ranksSetup κ) cB κ (1 / κ) (a i) (n i) (N i) (p i)
        (attFactor κ (n i) (a i).k (a i).q (a i).α) := by
  have big i := (H i).big hκ
  have range i := (big i).att_invertRange (eN i) (hp i)
  have move := sivpBy_move (κ := 2 * κ) (R := rankRules κ κ) (by omega) (redLevel κ) hn hN hf hN
    (askedSize.polyU hN hq) fun i =>
    { rank := (big i).le_rank_of_const
      factor := (big i).lg_rank_le
      lower := eN i ▸ (big i).rank_le_mul_ceil
      upper := eN i ▸ (big i).ceil_le_mul_rank
      given := (big i).attFactor_mem
      input := ⟨one_le_two.trans (range i).two_le, le_rfl⟩ }
  rw [cast_two_mul_level] at move
  have count i : 3 * n i ^ cMove (2 * κ) ≤ (a i).k ^ cRed κ := (big i).att_count.trans ((H i).pow_kRed_le hκ)
  have size_le i : n i ^ cMove (2 * κ) ≤ (a i).k ^ cRed κ := le_trans (by omega) (count i)
  exact ⟨_, _, _, _, thrice_solve range fun i => qarySize_le_pow (mod_cast (range i).rank),
    move.mono (fun w _ h => h.sivp_mono le_rfl (size_le w.1)) (fun _ => le_rfl) (hn.un_pow _) fun _ => le_rfl,
    fun i => (range i).two_le, by poly, count,
    fun i => ⟨(big i).attFactor_mem.1, (big i).attFactor_mem.2, rfl, rfl⟩⟩

/-- P03 Theorem 20.1 (c). -/
theorem viaSivp_lwe [∀ i, NeZero (q' i)] (hz : Poly (.of ι) fun i => LweAt.mk (a i) (N i)) (hq' : Poly (.of ι) q')
    (hd : PolyU (.of ι) fun i => lweDim κ (a i) (k' i) (q' i) (α' i) - k' i) (hK : ∀ i, 1 ≤ K i ∧ K i ≤ κ)
    (H : ∀ i, (a i).InRanks κ (cRanks κ) (n i)) (T : ∀ i, (a i).Target (K i) (1 / κ) (k' i) (q' i) (α' i))
    (eN : ∀ i, N i = ⌈rankStar (lweDim κ (a i) (k' i) (q' i) (α' i)) (q' i) (α' i)⌉₊)
    (hp : ∀ i, logb 2 (2 ^ 8 * N i / α' i) ≤ p i) :
    ViaSivp (fun w β => (a w.1).By β) k' N q' p (fun i => α' i) (fun i => (a i).k ^ cRanks κ)
      fun i => Padded (ranksSetup (5 * κ) κ) cB κ (3 / (5 * κ)) (a i) (k' i) (q' i) (α' i) (N i) (p i)
        (lweDim κ (a i) (k' i) (q' i) (α' i) - k' i) := by
  have hk : PolyU (.of ι) fun i => (a i).k := poly_at_k hz
  have hN : PolyU (.of ι) N := LweAt.polyU_n hz
  have range i := (((H i).toRed hκ).big hκ).lwe_invertRange (T i) (hK i) (eN i) (hp i)
  have padded := thrice_solvePadded hd (fun i => (T i).dim)
    (fun i => (Nat.add_sub_cancel' le_lweDim).symm ▸ range i) fun i => qarySize_le_pow (mod_cast (range i).rank)
  have red := sivpBy_red (κ' := κ) (by omega) hz (askedSize.polyU hN hq')
    fun i => (H i).five_mul hκ (hK i) (T i) (eN i)
  have big i := ((H i).toRed hκ).big hκ
  have dim i : k' i + (lweDim κ (a i) (k' i) (q' i) (α' i) - k' i) = _ := Nat.add_sub_cancel' le_lweDim
  have third : (1 / (5 * κ : ℕ) : ℝ) = 3 / (5 * κ) / 3 := by push_cast; ring
  rw [third, Nat.cast_mul, Nat.cast_ofNat] at red
  refine ⟨_, _, _, _, padded, red, fun i => (range i).two_le, by poly, fun i => ?_,
    fun i => ⟨(dim i).symm ▸ (big i).le_slope_lweDim (T i),
      (dim i).symm ▸ (big i).slope_lweDim_le (T i), (dim i).symm ▸ eN i, rfl, rfl⟩⟩
  logs [cRanks, (H i).dim, Nat.le_self_pow (n := κ) (by omega) (kRed (5 * κ))]

end

/-! ## The programs -/

variable {κ : ℕ} (G : Type) [Gates G] [Gates.Matrices G]

/-- The situations of part (a). -/
structure RedAt (κ : ℕ) : Type where
  a : LweArgs
  n : ℕ
  V : QuantumCircuit G
  range : a.InRanks κ (cRed κ) n
  broken : a.Broken V

instance : Enc (RedAt G κ) := ⟨fun z => enc (LweAt.mk z.a z.n)⟩

/-- The situations of part (b). -/
structure AttAt (κ : ℕ) : Type where
  a : LweArgs
  (n N p : ℕ)
  V : QuantumCircuit G
  range : a.InRanks κ (cRed κ) n
  rank : N = ⌈rankStar a.k a.q a.α⌉₊
  digits : logb 2 (2 ^ 8 * N / a.α) ≤ p
  solves : SolvesUpTo V (SIVP n (2 ^ ((1 - 1 / κ) * slope a.k a.q a.α * n))) (a.k ^ cRed κ)

instance : Enc (AttAt G κ) :=
  ⟨fun z => enc (UnaryNumber.mk z.a.k, z.a.q, z.a.α, UnaryNumber.mk z.n, UnaryNumber.mk z.N)⟩

instance (z : AttAt G κ) : NeZero z.a.q := ⟨by have := z.range.valid.2.2.1; omega⟩

/-- The situations of part (c). -/
structure LweToLwe (κ : ℕ) : Type where
  a : LweArgs
  (n N p k' q' : ℕ)
  α' : ℚ
  K : ℝ
  V : QuantumCircuit G
  level : 1 ≤ K ∧ K ≤ κ
  range : a.InRanks κ (cRanks κ) n
  range' : a.Target K (1 / κ) k' q' α'
  rank : N = ⌈rankStar (lweDim κ a k' q' α') q' α'⌉₊
  digits : logb 2 (2 ^ 8 * N / α') ≤ p
  broken : a.Broken V

instance : Enc (LweToLwe G κ) := ⟨fun z => enc (LweAt.mk z.a z.N, z.k', z.q', z.α')⟩

instance (z : LweToLwe G κ) : NeZero z.q' := ⟨by have := z.range'.modulus; omega⟩

section
variable {G} {K ε : ℝ} {a : LweArgs} {n k' q' p : ℕ} {α' : ℚ} {V : QuantumCircuit G} (hK : 1 ≤ K) (le : K ≤ κ)
  (hε : 1 / κ ≤ ε)
  (H : a.InRanks K (cRanks κ) n)

theorem LweArgs.InRanks.pow_cRed_le (H : a.InRanks K (cRanks κ) n) : a.k ^ cRed κ ≤ a.k ^ cRanks κ :=
  Nat.pow_le_pow_right H.valid.1 (cRed_le_cRanks κ)

/-- The hypotheses of part (b) as a situation. -/
@[expose]
noncomputable def AttAt.of (hV : SolvesUpTo V (SIVP n (2 ^ ((1 - ε) * slope a.k a.q a.α * n))) (a.k ^ cRanks κ))
    (hp : logb 2 ((256 : ℕ) * ⌈rankStar a.k a.q a.α⌉₊ / a.α) ≤ p) : AttAt G κ :=
  { a, n, p, V
    N := ⌈rankStar a.k a.q a.α⌉₊
    range := H.mono hK le (cRed_le_cRanks κ)
    rank := rfl
    digits := by norm_num at hp ⊢; exact hp
    solves := by exact hV.mono (sub_SIVP (rpow_le_rpow_of_exponent_le one_le_two (by gcongr))) H.pow_cRed_le }

/-- The hypotheses of part (c) as a situation. -/
@[expose] noncomputable def LweToLwe.of (H' : a.Target K ε k' q' α') (hV : a.Broken V)
    (hp : logb 2 ((256 : ℕ) * ⌈rankStar (lweDim κ a k' q' α') q' α'⌉₊ / α') ≤ p) : LweToLwe G κ :=
  { a, n, p, k', q', α', K, V
    N := ⌈rankStar (lweDim κ a k' q' α') q' α'⌉₊
    level := ⟨hK, le⟩
    range := H.mono hK le le_rfl
    range' := H'.mono hε
    rank := rfl
    digits := by norm_num at hp ⊢; exact hp
    broken := hV }

end

section
variable [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow]

/-- The algorithm of part (b) records `g` and hands it to Proposition 20.4. -/
theorem AttAt.toLwe (hκ : 2 ≤ κ) : ToLwe (ι := AttAt G κ)
    (BySivp (·.n) (fun z => (1 - 1 / κ) * slope z.a.k z.a.q z.a.α * z.n) fun z => z.a.k ^ cRed κ)
    (·.a.k) (·.N) (·.a.q) (·.p) (·.a.α) (fun z => z.a.k ^ cRed κ)
    fun z => fromRank (ranksSetup κ) cB κ (1 / κ) z.a z.n z.N z.p := by
  have given :
      Poly (.of (AttAt G κ)) fun z => (UnaryNumber.mk z.a.k, z.a.q, z.a.α, UnaryNumber.mk z.n, UnaryNumber.mk z.N) :=
    Poly.self.of_enc fun _ => rfl
  have hk : PolyU (.of (AttAt G κ)) fun z => z.a.k := given.fst
  have hn : PolyU (.of (AttAt G κ)) fun z => z.n := given.snd.snd.snd.fst
  let g (z : AttAt G κ) := attFactor κ z.n z.a.k z.a.q z.a.α
  have par := Recorded.le (v := g)
  have att := viaSivp_att hκ (a := fun z : Recorded g => z.1.1.a) (hk.le par) (given.snd.fst.le par)
    Recorded.read (hn.le par) (given.snd.snd.snd.snd.le par) (·.1.1.range) (·.1.1.rank) (·.1.1.digits)
  exact .stored (v := g) [20, 1, 20] (poly_attFactor κ hk.toPoly given.snd.fst given.snd.snd.fst hn.toPoly
    (·.range.valid.1) (·.range.valid.2.2.1)) att.toLwe

/-- The algorithm of part (c) records the number `d` of further coordinates and draws that many. -/
theorem LweToLwe.toLwe (hκ : 2 ≤ κ) : ToLwe (ι := LweToLwe G κ) (fun w β => w.1.a.By β)
    (·.k') (·.N) (·.q') (·.p) (·.α') (fun z => z.a.k ^ cRanks κ)
    fun z => lweToLwe (ranksSetup (5 * κ) κ) cB κ (3 / (5 * κ)) z.a z.k' z.q' z.α' z.N z.p := by
  have given : Poly (.of (LweToLwe G κ)) fun z => (LweAt.mk z.a z.N, z.k', z.q', z.α') :=
    Poly.self.of_enc fun _ => rfl
  have hd := polyU_further hκ (LweAt.poly_a given.fst) (·.range.toRed hκ)
    (LweAt.polyU_n given.fst) given.snd.fst given.snd.snd.fst given.snd.snd.snd (·.range') (·.level) (·.rank) (·.digits)
  let d (z : LweToLwe G κ) := lweDim κ z.a z.k' z.q' z.α' - z.k'
  have par := Recorded.le (v := d)
  have lwe := viaSivp_lwe hκ (a := fun z : Recorded d => z.1.1.a) (given.fst.le par)
    (given.snd.snd.fst.le par) (.of_bd Recorded.read (hd.bd.le par)) (·.1.1.level) (·.1.1.range) (·.1.1.range')
    (·.1.1.rank) (·.1.1.digits)
  exact .stored (v := d) [20, 1, 30] hd.toPoly lwe.toLwe

end

variable [Gates.Lawful G] [Enc G] [Gates.Turned G] {τ₀ : P02.Turns} (words : Words G τ₀)
include words

theorem exists_red (hκ : 2 ≤ κ) : ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ), ∀ _ : Form, let _ := Form.circuits G τ₀
    ∀ z : RedAt G κ, (∀ Q : ℝ, (z.a.k ^ cRed κ : ℕ) ≤ Q →
    Both.Solves (.made s s' e) z.a.k (z.a, z.n) z.V Q
      (SIVP z.n (2 ^ ((1 + 1 / κ) * slope z.a.k z.a.q z.a.α * z.n))) (1 - 2⁻¹ ^ z.n)) ∧ ∀ L, HasIndependentColumns L →
    Both.Follows (.made s s' e) z.a.k ((z.a, z.n), L) z.V
      ((toRank (ranksSetup κ) cB κ (1 / κ) z.a z.n).text L) := by
  let Γ := told (ι := Σ i : RedAt G κ, {B : RatMatrix i.n i.n // HasIndependentColumns B}) (fun j => j.1.a.k)
    fun j => (((j.1.a, j.1.n), j.2.1), unary j.1.V.inputQubits, unary j.1.V.outputQubits)
  have input : Poly Γ _ := .given
  have hn : PolyU Γ fun j => j.1.n := input.snd.fst.snd.enum_of_matrix.un
  have par := poly_at_ranks hκ input.fst input.snd.fst.fst.fst (·.1.range) hn input.snd.snd.fst (·.1.broken)
  have given : Poly (.of (RedAt G κ)) fun z => LweAt.mk z.a z.n := Poly.self.of_enc fun _ => rfl
  have red [HMode] [Phase] [Among] [Circuits] [Circuits.Built] [HSlot.Listed] [Fact HMode.allow] :=
    (sivpBy_red hκ given (.un_const 0) (·.range.big hκ)).text.mono (fun _ _ h => h) (fun _ => le_rfl)
      ((poly_at_k given).un_pow (cRed κ)) (·.range.pow_kRed_le hκ)
  exact ToSivp.exists_both words red (u := (·.a.k)) (g := fun z => (z.a, z.n)) (V := (·.V)) (·.broken.wf)
    (fun z E => z.broken.by E) (par.of_enc fun _ => rfl) (LweArgs.poly_k ·.fst) (·.range.valid.1)

theorem exists_att (hκ : 2 ≤ κ) : ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ), ∀ _ : Form, let _ := Form.circuits G τ₀
    ∀ z : AttAt G κ, (∀ Q : ℝ, (z.a.k ^ cRed κ : ℕ) ≤ Q →
    Both.HalfSolves (.made s s' e) z.a.k (z.a.k, z.a.m, z.a.q, z.a.α, z.a.δ, z.n) z.V Q z.a.k z.N z.a.q z.p
      z.a.α) ∧ ∀ x, Both.Follows (.made s s' e) z.a.k ((z.a.k, z.a.m, z.a.q, z.a.α, z.a.δ, z.n), x) z.V
        (fromRank (ranksSetup κ) cB κ (1 / κ) z.a z.n z.N z.p x) := by
  let Γ := told (ι := Σ z : AttAt G κ, Samples (ZMod z.a.q) (ZMod (2 ^ z.p)) z.N z.a.k) (fun j => j.1.a.k)
    fun j => (((j.1.a.k, j.1.a.m, j.1.a.q, j.1.a.α, j.1.a.δ, j.1.n), j.2), unary j.1.V.inputQubits,
      unary j.1.V.outputQubits)
  have input : Poly Γ _ := .given
  have given : Poly Γ fun j => (j.1.a.q, j.1.a.α, j.1.a.δ, j.1.n) := input.snd.fst.fst.snd.snd
  have hk : PolyU Γ fun j => j.1.a.k := input.fst
  have hn : PolyU Γ fun j => j.1.n :=
    .of_bd given.snd.snd.snd ((hk.bd.pow (κ + 3)).of_le fun j => (j.1.range.big hκ).rank_le_pow)
  have hN : PolyU Γ fun j => j.1.N := input.snd.fst.snd.snd.enum_of_fun.un
  exact ToLwe.exists_both words (AttAt.toLwe G hκ) (u := (·.a.k))
    (g := fun z => (z.a.k, z.a.m, z.a.q, z.a.α, z.a.δ, z.n)) (V := (·.V)) (·.solves.1) (fun z E => z.solves.solver E)
    ((hk.mk (given.fst.mk (given.snd.fst.mk (hn.mk hN)))).of_enc fun _ => rfl) (·.fst) (·.range.valid.1)

theorem exists_lwe (hκ : 2 ≤ κ) : ∃ᵈ (s : MadeA) (s' : MadeM) (e : ℕ), ∀ _ : Form, let _ := Form.circuits G τ₀
    ∀ z : LweToLwe G κ, (∀ Q : ℝ, (z.a.k ^ cRanks κ : ℕ) ≤ Q →
    Both.HalfSolves (.made s s' e) z.a.k (z.a, z.n, z.k', z.q', z.α') z.V Q z.k' z.N z.q' z.p z.α') ∧
      ∀ x, Both.Follows (.made s s' e) z.a.k ((z.a, z.n, z.k', z.q', z.α'), x) z.V
        (lweToLwe (ranksSetup (5 * κ) κ) cB κ (3 / (5 * κ)) z.a z.k' z.q' z.α' z.N z.p x) := by
  let Γ := told (ι := Σ z : LweToLwe G κ, Samples (ZMod z.q') (ZMod (2 ^ z.p)) z.N z.k') (fun j => j.1.a.k)
    fun j => (((j.1.a, j.1.n, j.1.k', j.1.q', j.1.α'), j.2), unary j.1.V.inputQubits, unary j.1.V.outputQubits)
  have input : Poly Γ _ := .given
  have hN : PolyU Γ fun j => j.1.N := input.snd.fst.snd.snd.enum_of_fun.un
  have par := poly_at_ranks hκ input.fst input.snd.fst.fst.fst (·.1.range.toRed hκ) hN input.snd.snd.fst (·.1.broken)
  exact ToLwe.exists_both words (LweToLwe.toLwe G hκ) (u := (·.a.k))
    (g := fun z => (z.a, z.n, z.k', z.q', z.α')) (V := (·.V)) (·.broken.wf) (fun z E => z.broken.by E)
    ((par.mk input.snd.fst.fst.snd.snd).of_enc fun _ => rfl) (LweArgs.poly_k ·.fst) (·.range.valid.1)

omit words in
/-- The number `m' ≤ 5 K N_*` of samples in part (c). -/
theorem LweArgs.InRanks.lwe_rank_le {K ε : ℝ} {a : LweArgs} {n k' q' : ℕ} {α' : ℚ} (H : a.InRanks K (cRanks κ) n)
    (hκ : 2 ≤ κ) (hK : 1 ≤ K) (le : K ≤ κ) (hε : 1 / κ ≤ ε) (T : a.Target K ε k' q' α') :
    ⌈rankStar (lweDim κ a k' q' α') q' α'⌉₊ ≤ 5 * K * rankStar a.k a.q a.α :=
  ((H.mono hK le (cRed_le_cRanks κ)).big hκ).lwe_rank_le (T.mono hε) ⟨hK, le⟩ rfl

/-- P03 Theorem 20.1: the programs, for `K ≤ κ` and `ε ≥ 1/κ`; `C` can be chosen above the exponents of their time. -/
theorem exists_ranks (hκ : 2 ≤ κ) :
    ∃ᵈ (s₁ : MadeA) (s₁' : MadeM) (e₁ : ℕ) (s₂ : MadeA) (s₂' : MadeM) (e₂ : ℕ) (s₃ : MadeA) (s₃' : MadeM) (e₃ : ℕ),
      ∀ K ε : ℝ, 1 ≤ K → K ≤ κ → 1 / κ ≤ ε → ∀ C, cRanks κ ≤ C → ∀ _ : Form, let _ := Form.circuits G τ₀
        Ranks G (ranksSetup κ) cB κ (1 / κ) (ranksSetup (5 * κ) κ) κ (3 / (5 * κ)) 256 K ε C
          (.made s₁ s₁' e₁) (.made s₂ s₂' e₂) (.made s₃ s₃' e₃) := by
  obtain ⟨s₁, s₁', e₁, red⟩ := exists_red G words hκ
  obtain ⟨s₂, s₂', e₂, att⟩ := exists_att G words hκ
  obtain ⟨s₃, s₃', e₃, lwe⟩ := exists_lwe G words hκ
  refine ⟨s₁, s₁', e₁, s₂, s₂', e₂, s₃, s₃', e₃, fun K ε hK le hε C hC φ => ?_⟩
  intro circuits
  have lower {a : LweArgs} {n} (H : a.InRanks K C n) : a.InRanks K (cRanks κ) n := H.mono hK le_rfl hC
  have pow_le {a : LweArgs} {n} (H : a.InRanks K C n) : a.k ^ cRanks κ ≤ a.k ^ C := Nat.pow_le_pow_right H.valid.1 hC
  refine ⟨fun a n V H hV => ?_, fun a n V H hV p _ hp => ?_,
    fun a n k' q' α' H T => ⟨_, (lower H).lwe_rank_le hκ hK le hε T, fun V hV p _ hp => ?_⟩⟩
  · have red := red φ ⟨a, n, V, (lower H).mono hK le (cRed_le_cRanks κ), hV⟩
    refine ⟨fun B hB => (red.1 _ (mod_cast (lower H).pow_cRed_le.trans (pow_le H)) B hB).mono fun μ wins => ?_, red.2⟩
    exact wins.trans (sivp_wins_mono (rpow_le_rpow_of_exponent_le one_le_two (by gcongr)) ..)
  · have att := att φ (.of hK le hε (lower H) (hV.mono (.refl _) (pow_le H)) hp)
    exact ⟨att.2, att.1 _ (mod_cast (lower H).pow_cRed_le.trans (pow_le H))⟩
  · have lwe := lwe φ (.of hK le hε (lower H) T hV hp)
    exact ⟨lwe.2, lwe.1 _ (mod_cast pow_le H)⟩

end QL.P03
