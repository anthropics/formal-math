/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Wide
import QL.P01.Ball.Decoder.Samples
import QL.P01.LongCircuits.Bridge
import QL.Quantum.Built.Tables
import QL.P01.Witness.Regev
import Mathlib.Data.Int.Star

/-! # Consistency: the situation of Proposition 28.4 occurs -/

public section

namespace QL.Ball

open Matrix Real Common Regev IntLat

variable {s : Size}

/-- A row of `n` places with the contents `cell k`. -/
private theorem exists_row {n b : ℕ} (pos : 0 < b) (cell : Fin n → Option (Fin s.m → ℚ))
    (wide : ∀ k, ∀ z ∈ cell k, 2 * leafCount z ≤ b) :
    ∃ y : Fin (n * b) → Bool, ∀ z, z ∈ ListInput.points s b y ↔ ∃ k, z ∈ cell k := by
  let y (i : Fin (n * b)) := writeOut b (cell i.divNat) i.modNat
  have place (k : Fin n) : reading (((List.ofFn y).drop (k * b)).take b) = cell k := by
    refine .trans (congrArg reading (List.ext_getElem ?_ fun i hi hi' => ?_)) (reading_writeOut (wide k))
    · have := Nat.mul_le_mul_right b k.2
      simp only [List.length_take, List.length_drop, List.length_ofFn, Nat.succ_mul] at *
      omega
    · have low : i < b := by simpa using hi'
      simp [y, Fin.divNat, Fin.modNat, Nat.mod_eq_of_lt low, mul_comm k.1 b, Nat.mul_add_div pos, Nat.div_eq_of_lt low]
  refine ⟨y, fun z => ?_⟩
  simp only [ListInput.points, Nat.mul_div_cancel _ pos, List.mem_filterMap, List.mem_range]
  exact ⟨fun ⟨k, hk, read⟩ => ⟨⟨k, hk⟩, (place ⟨k, hk⟩).symm.trans read⟩,
    fun ⟨k, read⟩ => ⟨k, k.2, (place k).trans read⟩⟩

/-- If the registers hold all `z` with `b(z, z) ≤ 1`, some circuit `𝒞₀` always returns the list that Proposition 28.4
asks for. -/
theorem exists_lister {A : Matrix (Fin s.m) (Fin s.m) ℤ} (integral : Matrix.PosDef A)
    (room : s.log + s.m * leafCount A + 2 ≤ s.errWidth) {ϱ : ℚ} (radius : ϱ ^ 2 ≤ 1) :
    ∃ (𝒞₀ : Common.QuantumCircuit) (b : ℕ), 𝒞₀.WellFormed ∧ 𝒞₀.inputQubits = s.m * s.log ∧ b ≤ 𝒞₀.outputQubits ∧ ∀ t,
      (𝒞₀.lawFrom (StepInput.holding 𝒞₀ 0) (StepInput.word t)).prob
        {y | ∀ z, z ∈ ListInput.points s b y ↔ z ∈ Decoder.errors A ϱ (s.target t)} = 1 := by
  classical
  let point (u : Words s.m s.errWidth) (i) : ℚ := u.val i / 2 ^ s.log
  obtain ⟨b, wide⟩ := Finite.exists_le fun u => 2 * leafCount (point u)
  obtain ⟨n, pos, e, onto⟩ : ∃ n, 0 < n ∧ ∃ e : Fin n → Words s.m s.errWidth, e.Surjective :=
    ⟨_, Fintype.card_pos, _, (Fintype.equivFin _).symm.surjective⟩
  let close (t : Words s.m s.log) (z : Fin s.m → ℚ) := z ∈ Decoder.errors A ϱ (s.target t)
  have fits t z (near : close t z) : ∃ k, z = point (e k) := by
    obtain ⟨⟨v, rfl⟩, short⟩ := near
    have scaled : s.target t + ratV v = fun i => (((t i).val + 2 ^ s.log * v i : ℤ) : ℚ) / 2 ^ s.log := by
      ext i
      simp [Size.target, ratV, add_div]
    rw [scaled] at short ⊢
    have held := holds_red integral room _ (short.trans radius)
    obtain ⟨k, hk⟩ := onto _
    exact ⟨k, by unfold point; rw [hk, held]⟩
  choose row spec using fun t => exists_row b.succ_pos
    (fun k => if close t (point (e k)) then some (point (e k)) else none) fun k z held =>
      have ⟨_, same⟩ := Option.ite_none_right_eq_some.1 held
      Option.some.inj same ▸ (wide _).trans b.le_succ
  obtain ⟨w, steps, wf, -, law⟩ :=
    Gates.Tabular.exists_law (G := Crypto.Gate) fun x => row (Function.invFun StepInput.word x)
  refine ⟨_, b + 1, wf, rfl, Nat.le_mul_of_pos_left _ pos, fun t => ?_⟩
  refine (congrArg (PMF.prob · _) ((congrFun Common.QuantumCircuit.lawFrom_blank _).trans (law _))).trans
    ((PMF.pr_pure ..).trans (ite_eq_left fun z => ?_))
  rw [Function.leftInverse_invFun StepInput.word_injective, spec]
  refine ⟨fun ⟨k, held⟩ => ?_, fun near => ?_⟩
  · obtain ⟨near, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 held
    exact near
  · obtain ⟨k, rfl⟩ := fits t z near
    exact ⟨k, ite_eq_left near⟩

/-- The hypotheses on the data are met for `Λ = ℤ`, `s = 2`, `ϱ = 1`, `ε = 1/2` (the proof takes `c = 0`). -/
theorem exists_listInput : ∃ (β β₁ : ℕ) (x : ListInput ⟨1, 1 / 2, β₁, Step.errBits β₁ (1 * β + 2)⟩ β),
    leafCount ((1 : Matrix (Fin 1) (Fin 1) ℤ), x.H, x.c, (4 : ℚ), (1 : ℚ), (1 / 2 : ℚ)) ≤ β ∧
      IsWideDraw ⟨1, 1, x.H, x.c, 4, 1, 1 / 2, β₁, 1 * β + 2⟩ ∧ x.gram = (4 : ℚ) • x.H := by
  let one : Matrix (Fin 1) (Fin 1) ℚ := 1
  refine ⟨leafCount ((1 : Matrix (Fin 1) (Fin 1) ℤ), one, (0 : Fin 1 → ℚ), (4 : ℚ), (1 : ℚ), (1 / 2 : ℚ)),
    leafCount ((4 : ℚ) • one, (0 : Fin 1 → ℚ), (1 / 2 : ℚ)),
    ⟨⟨(4 : ℚ) • 1, 0, PosDef.one.smul (by norm_num), le_rfl⟩, 1, ?_⟩, le_rfl, ?_, rfl⟩
  · exact (Nat.le_add_right ..).trans (Nat.le_add_left ..)
  refine ⟨le_rfl, .one, .one, by norm_num, by norm_num,
    by norm_num [SmallEps], le_rfl, ?_⟩
  have four : log 4 = 2 * log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have root : √(28 * log 4) ≤ 7 := sqrt_le_iff.2 ⟨by norm_num, by linarith [log_two_lt_d9]⟩
  have root' : 4 ≤ √(8 * π) := le_sqrt_of_sq_le (by linarith [pi_gt_three])
  have root'' : 2 ≤ √(4 : ℝ) := le_sqrt_of_sq_le (by norm_num)
  norm_num [spectrum.one_eq, -sqrt_mul, -sqrt_mul']
  nlinarith

end QL.Ball
