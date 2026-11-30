/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.Base.Registers.Qubits
public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
import QL.Papers.P01.Circuits
import QL.Papers.P01.Runs
import QL.P01.Sharp.Circuit.Written
import QL.Papers.P01.Hermite

/-! # Paper 1, Proposition 38.1, in the words of `PaperDetails` -/

public section

namespace QL.P01

open Crypto Matrix IntLat

variable {m β k q : ℕ} {ε τ R₁sq : ℚ}

private def IsDecoderInput.data {x} (h : IsDecoderInput (m := m) β k R₁sq x) : Iso.SharpData m β k R₁sq :=
  ⟨x.1, x.2.1, x.2.2, (leafCount_le_length_bitsOf _).trans h.1, h.2.1.posDef,
    (isDualFullRankSet_iff h.2.1).1 h.2.2.1, h.2.2.2⟩

private theorem AreDecoderParameters.eq (h : AreDecoderParameters m β k q ε τ R₁sq) : q = Ball.listDen m τ R₁sq := by
  obtain ⟨-, -, -, -, -, -, pos, -, -, -, -, least⟩ := h
  refine least.unique ?_
  simpa only [← div_le_iff₀ (pow_pos pos 2), Ball.listDen] using isLeast_sqrtUp (4 * m * R₁sq / τ ^ 2)

/-- Two strings of which neither begins with the other are ordered as their fillings are. -/
private theorem lt_of_takeD_le : ∀ {a b : List Bool} {κ : ℕ}, a.length ≤ κ → b.length ≤ κ → ¬a <+: b → ¬b <+: a →
    a.takeD κ false ≤ b.takeD κ false → a < b
  | [], _, _, _, _, apart, _, _ => (apart List.nil_prefix).elim
  | _ :: _, [], _, _, _, _, apart, _ => (apart List.nil_prefix).elim
  | x :: a, y :: b, κ + 1, short, short', apart, apart', le => by
    rw [List.takeD_succ, List.takeD_succ, List.head?_cons, List.head?_cons, List.tail_cons, List.tail_cons,
      Option.getD_some, Option.getD_some] at le
    obtain lt | ⟨rfl, rest⟩ := List.cons_le_cons_iff.1 (not_lt.2 le)
    · exact List.cons_lt_cons_iff.2 (.inl lt)
    · exact List.cons_lt_cons_iff.2 (.inr ⟨rfl, lt_of_takeD_le (Nat.le_of_succ_le_succ short)
        (Nat.le_of_succ_le_succ short') (mt (List.prefix_cons_inj x).2 apart) (mt (List.prefix_cons_inj x).2 apart')
        (not_lt.1 rest)⟩)

private theorem sorted {n κ : ℕ} {l : List (Fin m → ℚ)} (h : SortedIn n κ l) (nodup : l.Nodup) :
    FitsIn n κ l ∧ l.Pairwise (bitsOf · < bitsOf ·) := by
  have width y (mem : y ∈ l) : (true :: bitsOf y).length ≤ κ :=
    h.width _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  have apart {y z : Fin m → ℚ} (ne : y ≠ z) : ¬true :: bitsOf y <+: true :: bitsOf z := fun begins =>
    ne (eq_of_marked_prefix begins List.prefix_rfl)
  refine ⟨⟨?_, width⟩, ?_⟩
  · have := h.count
    simp only [slots, List.length_append, List.length_replicate, List.length_map] at this
    omega
  · refine ((List.pairwise_map.1 (List.pairwise_append.1 h.sorted).2.1).and nodup).imp_of_mem fun hy hz both => ?_
    simpa using lt_of_takeD_le (width _ hy) (width _ hz) (apart both.2) (apart both.2.symm) both.1

/-- The tie to the printed circuit `R` is dropped. -/
private theorem listsBall {α : Type} [Enc α] {𝒢 : GateSet} {P : Prog Empty Empty} {C n κ : ℕ} {told : α} {size : ℝ}
    {radius : ℚ} {R : Iso.SharpData m β k R₁sq → Trial (List (Fin m → ℚ))}
    (uniform : UniformIn 𝒢 P C m β told (size * (β + 2) ^ C) (q * (β + 2) ^ C) R
      (fun l => Common.inCells κ (slots n l)) {n * κ})
    (lists : ∀ x, ListsSet n κ (R x) (Decoder.errors x.G radius x.t) ε) :
    ListsBall 𝒢 P C m β k q n told size ε R₁sq radius := by
  let Φ (x : Iso.SharpData m β k R₁sq) := OneSided
    (fun l : List _ => l.Pairwise (bitsOf · < bitsOf ·) ∧ ∀ z ∈ l, z ∈ cosetBall x.G radius x.t)
    (∀ z, z ∈ · ↔ z ∈ cosetBall x.G radius x.t) ε
  refine (ReturnsList.of_uniformIn uniform (Φ := Φ) fun x => ?_).comap (·.2.data) (fun _ => rfl) fun _ _ => id
  obtain ⟨K, law, always, mostly⟩ := lists x
  refine ⟨K, law, fun l mem => (sorted (always l mem).1 (always l mem).2.1).1, fun _ between =>
    ⟨(between _).2.antisymm ((K.pr_eq_one fun l mem => ?_).ge.trans (between _).1), mostly.trans (between _).1⟩⟩
  exact ⟨(sorted (always l mem).1 (always l mem).2.1).2, (always l mem).2.2⟩

private theorem decoderEntries_eq : decoderEntries m q ε = q * (Decoder.runs (ε / q) * (m + 1)) := by
  rw [decoderEntries, Decoder.runs, inv_div]

theorem proposition_38_1a : Proposition_38_1a := ⟨Four.C₄, fun _ elementary => by
  obtain ⟨_, words⟩ := elementary.exists_worded
  obtain ⟨s, C, circuit⟩ := Iso.sharpList_circuit words
  refine ⟨s.det, C, fun m β k q ε τ R₁sq h bits => ?_⟩
  obtain rfl := h.eq
  obtain ⟨hm, le, hk, le', hε, hε', hτ, hτ', hR, bitsε, bitsR, -⟩ := h
  obtain ⟨_, uniform, output⟩ := circuit m β k ε τ R₁sq hm le hk le' ⟨hε, hε'⟩ ⟨hτ, hτ'⟩ hR
    ((leafCount_le_length_bitsOf _).trans bitsε) ((leafCount_le_length_bitsOf _).trans bits)
    ((leafCount_le_length_bitsOf _).trans bitsR)
  rw [decoderEntries_eq]
  exact ⟨listsBall uniform fun x => (output x).1, fun _ input => (output input.data).2⟩⟩

theorem proposition_38_1b : Proposition_38_1b := ⟨Four.C₄, fun _ elementary => by
  obtain ⟨_, words⟩ := elementary.exists_worded
  obtain ⟨s, C, circuit⟩ := Iso.sharpBall_circuit words
  refine ⟨s.det, C, fun m β k q ε R₁sq h => ?_⟩
  obtain rfl := h.eq
  obtain ⟨hm, le, hk, le', hε, hε', -, -, hR, bitsε, bitsR, -⟩ := h
  obtain ⟨_, uniform, output⟩ := circuit m β k ε R₁sq hm le hk le' ⟨hε, hε'⟩ hR
    ((leafCount_le_length_bitsOf _).trans bitsε) ((leafCount_le_length_bitsOf _).trans bitsR)
  rw [Nat.cast_add_one, Nat.cast_mul, Nat.cast_ofNat, Iso.listSize, ← mul_assoc] at uniform
  rw [decoderEntries_eq]
  exact listsBall uniform output⟩

/-- There are inputs: `ℤ` with its basis and the target `0`. -/
example : ∃ β, IsDecoderInput (m := 1) β 2 1 (1, 1, 0) :=
  ⟨_, le_rfl, by simpa [IsGramMatrix] using PosDef.one, isDualFullRankSet_one,
    (rank_le_width _).trans le_rfl⟩

end QL.P01
