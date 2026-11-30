/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Tower.Small
import QL.Num.Logs.Basic
public import QLStatement.P02.PartOne
import QL.P02.PartOne.End

/-! # Paper 2: Proposition 11.6 and Theorem 11.1 on the trusted machine -/

public section

namespace QL.P02

open Common Alg End

/-- The numbers are read from the input, and `1/δ₁ + 1/ω` is given in unary; we have `m, q ≤ m q ≤ 1/δ₁`. -/
theorem given_of_input {Γ : Ctx} {n m q bsq : Γ.ι → ℕ} {δ : Γ.ι → ℚ}
    (ha : Poly Γ fun i => (n i, m i, q i, bsq i, δ i)) (hn : PolyU Γ n)
    (hu : PolyU Γ fun i => ⌈1 / (δ i / (m i * q i))⌉₊ + ⌈1 / (1 - bsq i / q i ^ 2 : ℚ)⌉₊)
    (valid : ∀ i, TowerNumbers (n i) (m i) (q i) (bsq i) (δ i)) :
    Tw.Given Γ fun i => (.ofNumbers (bsq i) (δ i) : Tw (n i) (m i) (q i)) := by
  have bound : PBd Γ fun i => ⌈1 / (δ i / (m i * q i))⌉₊ := hu.bd.of_le fun _ => Nat.le_add_right ..
  have one_le i : 1 ≤ m i ∧ 1 ≤ q i := ⟨one_le_two.trans (valid i).two_le_m, one_le_two.trans (valid i).two_le_q⟩
  have factors i : m i * q i ≤ ⌈1 / (δ i / (m i * q i))⌉₊ := by logs [(valid i).pos, (valid i).le_one, one_le i]
  exact
    { valid := fun i => Tw.valid_ofNumbers (valid i)
      n := hn
      m := .of_bd ha.snd.fst (bound.of_le fun i => (Nat.le_mul_of_pos_right _ (one_le i).2).trans (factors i))
      q := .of_bd ha.snd.snd.fst (bound.of_le fun i => (Nat.le_mul_of_pos_left _ (one_le i).1).trans (factors i))
      bsq := ha.snd.snd.snd.fst
      δ := ha.snd.snd.snd.snd
      inv_δ := bound.of_le fun i => Nat.ceil_mono (by logs [Tw.ofNumbers, (valid i).pos, one_le i])
      inv_ω := hu.bd.of_le fun _ => Nat.le_add_left .. }

/-- The algorithms of Proposition 11.6; the programs compute `1/δ₁ + 1/ω`. -/
theorem exists_towers : ∃ᵈ (s₁ : MadeGuest) (s₂ : MadeGuest), Towers₁ s₁.oalg ∧ Towers₂ s₂.oalg := by
  let u {P} (k : Idx P) := ⌈1 / (k.δ / (k.m * k.q))⌉₊ + ⌈1 / (1 - k.bsq / k.q ^ 2 : ℚ)⌉₊
  obtain ⟨hu, ha, hB⟩ := poly_posed (κ := Idx fun n m q bsq _ δ => TowerNumbers n m q bsq δ) (u := u)
    (a := fun k => (k.n, k.m, k.q, k.bsq, k.δ)) (A := fun k => SIVP k.n 1)
  obtain ⟨s₁, carries₁⟩ := (prop_tower.minima_time
    (given_of_input ha hB.un_dim hu fun i => i.1.holds) hB fun i => i.2.2).exists_madeGuest
    (of_input fun _ => by poly [u])
  obtain ⟨hu, ha, hx⟩ := poly_posed (κ := Idx fun n m q bsq _ δ => TowerNumbers (n + 1) m q bsq δ) (u := u)
    (a := fun k => (k.n + 1, k.m, k.q, k.bsq, k.δ)) (A := fun k => CVP k.n 1)
  obtain ⟨s₂, carries₂⟩ := (prop_tower.closest_time
    (given_of_input ha hx.fst.un_dim.un_succ hu fun i => i.1.holds) hx fun i => i.2.2).exists_madeGuest
    (of_input fun _ => by poly [u])
  exact ⟨s₁, s₂, fun n m _ B hB q _ T h => carries₁ ⟨⟨n, m, q, T.bsq, 0, T.δ, h.toTowerNumbers⟩, B, hB⟩,
    fun n m _ x hx q _ T h => carries₂ ⟨⟨n, m, q, T.bsq, 0, T.δ, h.toTowerNumbers⟩, x, hx⟩⟩

/-- P02 Proposition 11.6, for the programs of `exists_towers` (closed in `Named/P02Towers`). -/
theorem coprimeSolutions {Q₁ Q₂ : MadeGuest} (towers₁ : Towers₁ Q₁.oalg) (towers₂ : Towers₂ Q₂.oalg) :
    CoprimeSolutions cTower Q₁.oalg Q₂.oalg := by
  refine ⟨fun n m q bsq _ δ 𝒪 hn hm hq hb lt δ₀ δ₁ h𝒪 => ?_, _, _, towerBy towers₁ towers₂⟩
  have : NeZero m := ⟨by omega⟩
  have valid := Tw.valid_ofNumbers (⟨hn, hm, hq, hb, lt, δ₀, δ₁⟩ : TowerNumbers n m q bsq δ)
  refine ⟨findsMinima_of_carries Q₁.untold (fun B hB _ => towers₁ n m B hB q _ valid) 𝒪 _ _ _
    (by positivity) fun B hB _ => (prob_mono fun _ _ h ⟨v, e, h'⟩ => h ⟨v, e, h', trivial⟩).trans
      (prop_tower.minima valid h𝒪 hB :), ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact findsClosest_of_carries Q₂.untold (fun x hx => towers₂ k m x hx q _ valid) 𝒪 _ _
    (by positivity) fun x hx => (prop_tower.closest valid h𝒪 hx :)

/-- The numbers are read from the input, and `m + β_∞ + 1/δ` is given in unary. -/
private theorem smallGiven_of_input {Γ : Ctx} {n m q bsq binf : Γ.ι → ℕ} {δ : Γ.ι → ℚ}
    (ha : Poly Γ fun i => (n i, m i, q i, bsq i, binf i, δ i)) (hn : PolyU Γ n)
    (hu : PolyU Γ fun i => m i + binf i + ⌈1 / δ i⌉₊)
    (valid : ∀ i, SmallNumbers (n i) (m i) (q i) (bsq i) (binf i) (δ i)) :
    SmallGiven Γ n m q bsq binf δ where
  valid := valid
  inv_δ := hu.bd.of_le fun _ => Nat.le_add_left ..
  n := hn
  m := .of_le ha.snd.fst hu fun _ => by omega
  q := ha.snd.snd.fst
  bsq := ha.snd.snd.snd.fst
  binf := .of_le ha.snd.snd.snd.snd.fst hu fun _ => by omega
  δ := ha.snd.snd.snd.snd.snd

/-- P02 Theorem 11.1, for the programs of `exists_towers` (closed in `Named/P02`). -/
theorem exists_smallStopped {Q₁ Q₂ : MadeGuest} (T₁ : Towers₁ Q₁.oalg) (T₂ : Towers₂ Q₂.oalg) :
    ∃ᵈ (s₁ : MadeAfter) (s₂ : MadeAfter), SmallModuli cSmall s₁.oalg s₂.oalg Q₁.oalg Q₂.oalg := by
  obtain ⟨s₁, carries₁, finds₁⟩ := exists_findsMinima (κ := Idx SmallNumbers) (n := (·.n))
    (u := fun k => k.m + k.binf + ⌈1 / k.δ⌉₊) (a := fun k => (k.n, k.m, k.q, k.bsq, k.binf, k.δ))
    (inst := fun _ _ => True) (t := fun k => small₁ Q₁.oalg k.n k.m k.q k.bsq k.binf k.δ)
    (bd := fun k _ => sisBd k.m k.bsq) fun ⟨hu, ha, hB⟩ =>
      thm_small.minima_time Q₁.isMadeGuest (smallGiven_of_input ha hB.un_dim hu fun i => i.1.holds) hB
        fun i => i.2.2.1
  obtain ⟨s₂, carries₂, finds₂⟩ := exists_findsClosest (κ := Idx fun n => SmallNumbers (n + 1)) (n := (·.n))
    (u := fun k => k.m + k.binf + ⌈1 / k.δ⌉₊) (a := fun k => (k.n + 1, k.m, k.q, k.bsq, k.binf, k.δ))
    (t := fun k => small₂ Q₂.oalg k.n k.m k.q k.bsq k.binf k.δ) (bd := fun k _ => sisBd k.m k.bsq)
    fun ⟨hu, ha, hx⟩ => thm_small.closest_time Q₂.isMadeGuest
      (smallGiven_of_input ha hx.fst.un_dim.un_succ hu fun i => i.1.holds) hx fun i => i.2.2
  refine ⟨s₁, s₂, fun n m q bsq binf _ δ 𝒪 hn hm hq hi hb lt δ₀ δ₁ h𝒪 => ?_, _, _, towerBy T₁ T₂,
    fun n m q bsq binf _ _ δ => ⟨fun h B hB => (carries₁ ⟨n, m, q, bsq, binf, δ, h⟩ B hB trivial).executes,
      fun h x hx => (carries₂ ⟨n, m, q, bsq, binf, δ, h⟩ x hx).executes⟩⟩
  have : NeZero m := ⟨by omega⟩
  have h : SmallNumbers n m q bsq binf δ := ⟨⟨hn, hm, hq, (Nat.one_le_pow _ _ hi).trans hb, lt, δ₀, δ₁⟩, hi, hb⟩
  refine ⟨finds₁ ⟨n, m, q, bsq, binf, δ, h⟩ 𝒪 _ _ _ (by positivity) fun B hB _ =>
    (prob_mono fun _ _ h ⟨v, e, h'⟩ => h ⟨v, e, h', trivial⟩).trans (thm_small.minima T₁ h h𝒪 hB), ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact finds₂ ⟨k, m, q, bsq, binf, δ, h⟩ 𝒪 _ _ (by positivity) fun x hx => thm_small.closest T₂ h h𝒪 hx

/-- PAPER. A witness for P02 Theorem 11.1, in the case that is not reduced to Theorem A: `q = 2 n`, `m = β² = 2 n²`,
`β_∞ = δ = 1`. -/
theorem exists_towerCase {n : ℕ} (hn : 2 ≤ n) : let m := 2 * n * n; let q := 2 * n
    ∃ (_ : NeZero q) (𝒪 : SisOrc n m q), SmallNumbers n m q m 1 1 ∧ ¬Large n q (cap m m 1) ∧
      𝒪.success (SISIn n m q (smallSet m m 1)) (uniformLaw _) = 1 := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have lt : (2 * n) ^ n < 2 ^ (2 * n * n) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
  obtain ⟨𝒪, h⟩ := exists_sisOracle lt (S := smallSet (2 * n * n) (2 * n * n) 1)
    (fun z _ h => ⟨by simpa using sqrt_sum_sq_le h, by simpa using h⟩) (uniformLaw _)
  have numbers : SmallNumbers n (2 * n * n) (2 * n) (2 * n * n) 1 1 :=
    ⟨⟨hn, by nlinarith, by omega, by nlinarith, by nlinarith, one_pos, le_rfl⟩, le_rfl, by nlinarith⟩
  refine ⟨this, 𝒪, numbers, fun large => ?_, h⟩
  rw [Large, Nat.clog_le_iff_le_pow one_lt_two] at large
  have le := (Nat.pow_le_pow_iff_right one_lt_two).1 ((Nat.pow_le_pow_left hn _).trans large)
  simp only [cap, cA, one_pow, mul_one, min_self] at le
  nlinarith [Nat.mul_le_mul hn (Nat.mul_pos (two_pos.trans_le hn) (two_pos.trans_le hn))]

end QL.P02
