/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03.Rounds
public import QL.P03.PartOne.Closing
public import QL.Quantum.Closings.Applied
import QL.Quantum.Closings.Coded
import QL.Quantum.Texts.Close.Bounds

/-! # Paper 3, the text after Theorem A: rounds on the quantum machine, with the law of the first output -/

public section

namespace QL.P03

open QL.Common Crypto

section
variable {Y : Type} (μ : ℕ → PMF (Option Y))

/-- The first round is made; if it has no output, the others follow. -/
theorem firstOutput_succ' (J : ℕ) : firstOutput μ (J + 1) =
    (μ 0).bind fun o => o.elim (firstOutput (fun j => μ (j + 1)) J) fun y => .pure (some y) := by
  induction J with
  | zero =>
    refine (PMF.pure_bind ..).trans ((PMF.bind_pure _).symm.trans (congrArg _ (funext ?_)))
    rintro (_ | _) <;> rfl
  | succ J ih =>
    rw [firstOutput, ih, PMF.bind_bind]
    refine congrArg _ (funext ?_)
    rintro (_ | _)
    exacts [rfl, PMF.pure_bind ..]

/-- The first output is good if the first round has a good output, or if it has none and the first output of the others
is good. -/
theorem pr_firstOutput_succ_le (J : ℕ) (good : Y → Prop) : (firstOutput μ (J + 1)).prob {o | ∃ y ∈ o, good y} ≤
    (μ 0).prob {o | ∃ y ∈ o, good y} +
      (μ 0).prob {none} * (firstOutput (fun j => μ (j + 1)) J).prob {o | ∃ y ∈ o, good y} := by
  rw [firstOutput_succ', PMF.pr_bind, mul_comm, ← PMF.bind_pure (μ 0), PMF.pr_bind, PMF.bind_pure]
  refine PMF.ex_le_ex_add_mul_pr ?_ ?_
  · rintro _ - rfl
    exact le_add_of_nonneg_left (PMF.pr_nonneg ..)
  · rintro (_ | y) - other
    exacts [(other rfl).elim, le_rfl]

/-- There is no output if the first round has none and the others have none. -/
theorem pr_firstOutput_succ_none (J : ℕ) : (firstOutput μ (J + 1)).prob {none} =
    (μ 0).prob {none} * (firstOutput (fun j => μ (j + 1)) J).prob {none} := by
  simp [firstOutput_succ', PMF.prob, PMF.toOuterMeasure_apply_singleton, ← ENNReal.toReal_mul,
    tsum_eq_single none (f := fun o => μ 0 o * (o.elim (firstOutput (fun j => μ (j + 1)) J)
      fun y => .pure (some y)) none) (by rintro (_ | y) <;> simp)]

end

variable {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] {x : ∀ i, α i} {c : ι × ℕ → ℕ}
  {t : ∀ p : ι × ℕ, Alg holeSig (Option (γ p.1))}

/-- The program that carries out the round `j` asks for circuits of size `2 ^ j` times a polynomial, whatever the oracle
answers. -/
theorem exists_steady_rounds {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Letters G]
    [Gates.Equipped G] {C : ι → Common.QuantumCircuit G}
    (h : HFast (told 0 fun p : ι × ℕ => (x p.1, unary p.2)) (mode := HMode.all.gates G) (ph := .none)
      (fun p => (C p.1).inputQubits) (fun p => (C p.1).outputQubits) (fun p => 2 ^ p.2) c t)
    (wf : ∀ i, (C i).WellFormed) : ∃ᵈ e : ℕ, ∀ (P : PolyOracleProgram) i j μ,
      Common.Carries P 0 (x i, unary j) (fun T => T.qubits * 2 + 1) ((t (i, j)).subst (Hole.trusted · G)) →
      (t (i, j)).Dist (holeLaws ((C i).box (wf i) (C i).blank (Letters.env G))) μ →
      Expand.Steady P 0 (x i, unary j) (C i) (2 ^ j * (bitSize (x i) + j + 2) ^ e) ((bitSize (x i) + j + 2) ^ e)
        (c (i, j)) μ := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  obtain ⟨e₁, cost⟩ := h.exists_cost_le
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨e₂, -, few⟩ := hE.exists_le_base 0
  refine ⟨2 * (e₁ + e₂), fun P i j μ carried law => ?_⟩
  have short : leafCount (x i) ≤ bitSize (x i) := leafCount_le_length_bitsOf _
  have pos : 0 < leafCount (x i, unary j) := BinaryTree.size_pos _
  have base : leafCount (x i, unary j) + 0 + 2 ≤ (bitSize (x i) + j + 2) ^ 2 := by
    have leaves : leafCount (x i, unary j) = leafCount (x i) + (j + 1) := congrArg _ (leafCount_unary j)
    nlinarith
  have power {d} (le : d ≤ e₁ + e₂) :
      (leafCount (x i, unary j) + 0 + 2) ^ d ≤ (bitSize (x i) + j + 2) ^ (2 * (e₁ + e₂)) :=
    (Nat.pow_le_pow_right (by omega) le).trans ((Nat.pow_le_pow_left base _).trans_eq (pow_mul ..).symm)
  have told : 1 + leafCount (x i, unary j) < 2 ^ 0 * (leafCount (x i, unary j) + 0 + 2) := by omega
  exact Expand.steady_of_carries carried (wf i) (h.wf _)
    ((cost _).trans (Nat.cast_le.2 (Nat.mul_le_mul_left _ (power (Nat.le_add_right ..)))))
    ((events _).trans (Nat.cast_le.2 ((few (i, j) _ (by omega) told).trans (power (Nat.le_add_left ..)))))
    (h.calls _) law

/-- CLOSING for rounds `j = 0, 1, …`, the round `j` having `2 ^ j` steps: a program on the quantum machine, which is
given the standard code of its input, makes them until one has an output. -/
theorem exists_stopsInTurn {𝒢 : GateSet} [Gates.Lawful 𝒢.Gate] [Letters 𝒢.Gate] [Gates.Equipped 𝒢.Gate]
    [∀ i, Enc.Injective (γ i)] {C : ι → Common.QuantumCircuit 𝒢.Gate}
    (h : HFast (told 0 fun p : ι × ℕ => (x p.1, unary p.2)) (mode := HMode.all.gates 𝒢.Gate) (ph := .none)
      (fun p => (C p.1).inputQubits) (fun p => (C p.1).outputQubits) (fun p => 2 ^ p.2) c t)
    (wf : ∀ i, (C i).WellFormed) : ∃ (P : Prog Empty Empty) (e : ℕ), ∀ i (μ : ℕ → PMF (Option (γ i))),
      (∀ j, (t (i, j)).Dist (holeLaws ((C i).box (wf i) (C i).blank (Letters.env 𝒢.Gate))) (μ j)) →
      (∀ J good, StopsInLinearTime P e J (x i) (C i) good
        ((firstOutput μ (J + 1)).prob {o | ∃ y ∈ o, good y} - 2⁻¹ ^ bitSize (x i))) ∧
      ∀ p, (∀ J, (firstOutput μ (J + 1)).prob {o | o.isSome} ≤ p) →
        HaltsAtMost P (x i) (C i) (p + 2⁻¹ ^ bitSize (x i)) := by
  have kitted : Gates.Kitted 𝒢.Gate := ⟨_, inferInstance⟩
  obtain ⟨s, -, -, carried, -⟩ := exists_exactly (C := fun p : ι × ℕ => C p.1) h fun p => wf p.1
  obtain ⟨l, narrow⟩ := Expand.exists_narrow (G := 𝒢.Gate)
  obtain ⟨g, pairs⟩ := exists_pairer (x := x)
  obtain ⟨w, ample⟩ := Expand.exists_ample narrow s.oalg.widthExponent (s.oalg.paired g).timeExponent
  obtain ⟨d, steady⟩ := exists_steady_rounds h wf
  obtain ⟨P, e, stops⟩ := exists_sweeps_coded l x C narrow s.oalg ample (γ := γ) pairs d
  refine ⟨P, e, fun i μ law => ?_⟩
  obtain ⟨finds, halts⟩ := stops i _ μ (wf i) fun j => steady _ i j _ (carried (i, j)).1 (law j)
  refine ⟨fun J good => finds good
    (fun j => (firstOutput (fun k => μ (k + j)) (J + 1 - j)).prob {o | ∃ y ∈ o, good y}) J
    (fun _ => ⟨PMF.pr_nonneg .., PMF.pr_le_one ..⟩) (fun j hj => ?_) (by simp [firstOutput, PMF.pr_pure]),
    fun p le => halts p fun n => ⟨fun j => 1 - (firstOutput (fun k => μ (k + j)) (n + 1 - j)).prob {none}, ?_,
      fun _ => sub_nonneg.2 (PMF.pr_le_one ..), fun j hj => le_of_eq ?_⟩⟩
  · simpa only [Nat.succ_sub hj, Nat.add_sub_add_right, Nat.zero_add, Nat.add_right_comm _ 1, Nat.add_assoc] using
      pr_firstOutput_succ_le (fun k => μ (k + j)) (J - j) good
  · refine le_trans (le_of_eq ((PMF.pr_compl ..).symm.trans (congrArg _ ?_))) (le n)
    ext (_ | _) <;> simp
  · simp only [Nat.succ_sub hj.le, Nat.add_sub_add_right, pr_firstOutput_succ_none, sub_sub_cancel, Nat.zero_add,
      Nat.add_right_comm _ 1, Nat.add_assoc]

end QL.P03
