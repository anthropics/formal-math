/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Term.Space
public import QL.Quantum.Stream.Term.Stepped
public import QL.Close.Vegas.Solves
import QL.Quantum.Registers.Raw
import QL.Comb.List.Blocks
import QL.Text.Alg.Compare.Loops

/-! # What `Timed` and `Stepped` say of steps, qubits and space

In the words of P01 Definition A.8 and Definition 32.1. -/

public section

namespace QL

/-- The space of a long circuit, which has no input register. A stream that sees outcomes has `b` qubits. -/
@[expose] noncomputable def Stream.space (J : Stream) : ℕ :=
  bif J.reports then J.b else J.circ.space ∅ (Stream.outs J.b).toFinset

/-- CONSISTENCY of `Stream.steps`, `qubits` and `space`: the gates of a long circuit are elementary. -/
theorem Stream.elem_circ {J : Stream} {γ} (mem : γ ∈ J.circ) : γ.Elem := by
  rw [circ] at mem
  split at mem
  case isFalse => cases mem
  obtain ⟨_ | ⟨_ | _ | _ | _ | _ | _, _⟩ | _ | _, -, mem⟩ := List.mem_flatMap.1 mem <;> revert mem <;>
    simp +contextual [Order.gates]

/-- The wires in place and the last wires of the ring are all that is in use. -/
private theorem Order.Tidy.space_le {l : List Order} {L b : ℕ} (tidy : Tidy L l 0) (fits : ∀ o ∈ l, o.Fits b) (out) :
    Circ.space (l.flatMap gates) ∅ out ≤ 2 * L + out.card := by
  have timed {l top} (tidy : Tidy L l top) (fits : ∀ o ∈ l, o.Fits b) : ∃ l' : List (Gate Spot × ℕ),
      l'.map (·.1) = l.flatMap gates ∧ l'.Pairwise (·.2 ≤ ·.2) ∧ ∀ p ∈ l', top ≤ p.2 ∧ ∀ w ∈ p.1.wires,
        w.Live L p.2 := by
    induction l generalizing top with
    | nil => exact ⟨[], rfl, .nil, nofun⟩
    | cons o l ih =>
      obtain ⟨l', e, times, live⟩ := ih tidy.2 fun o ho => fits o (.tail _ ho)
      have le : top ≤ o.taken top := by cases o <;> simp [taken]
      refine ⟨o.gates.map (·, top) ++ l', by simp [e, Function.comp_def], List.pairwise_append.2 ⟨List.pairwise_map.2
        (List.pairwise_of_forall fun _ _ => le_rfl), times, List.forall_mem_map.2 fun _ _ p hp =>
          le.trans (live p hp).1⟩,
        List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun γ hγ => ⟨le_rfl, fun w hw => ?_⟩,
          fun p hp => (live p hp).imp_left le.trans⟩⟩
      obtain _ | _ | _ | _ := o
      case gate => exact tidy.1 w ((fits _ (.head _)).wf.2 (List.mem_flatMap.2 ⟨γ, hγ, hw⟩))
      all_goals cases hγ
  obtain ⟨l', e, times, live⟩ := timed tidy fits
  refine e ▸ (Circ.space_le_of_window (A := {false} ×ˢ Finset.range L ∪ out) (ring := fun k => {(true, k)}) (W := L)
    (c := 1) times (by simp) (by simp +contextual) (fun p hp ⟨ring, k⟩ hw => ?_) (by simp)).trans ?_
  · have := (live p hp).2 _ hw
    cases ring
    exacts [.inl (by simpa using .inl this), .inr ⟨k, this.1, this.2, by simp⟩]
  · have := Finset.card_union_le ({false} ×ˢ Finset.range L) out
    simp only [Finset.card_product, Finset.card_singleton, Finset.card_range] at this
    omega

theorem Stream.Fits.space_le {B M W : ℕ} {J : Stream} (h : J.Fits B M W) : J.space ≤ (3 * W + 3) * (2 * B + 1) := by
  obtain ⟨hb, ⟨l, lists, -, tidy⟩ | ⟨-, μ, reacts⟩⟩ := h
  case inr => rw [Stream.space, reacts.reports, Bool.cond_true]; nlinarith
  rw [Stream.space, lists.silent, Bool.cond_false, lists.yields.circ_eq]
  refine (tidy.space_le (fun o ho => (lists.yields.fits o ho).1) _).trans ?_
  have read := List.toFinset_card_le (outs J.b)
  simp only [outs, List.length_map, List.length_range] at read ⊢
  nlinarith [Nat.mul_le_mul_left W hb]

/-- The quantum space of the algorithm `t` is at most `s`. -/
@[expose] def Alg.SpaceAtMost {α : Type} (t : Alg runSig α) (s : ℝ) : Prop :=
  Alg.Asks runLaws.ans t fun J => J.space ≤ s

/-- A count that is linear in `a ≤ B y`. -/
private theorem linear_mul_le {y : ℝ} {a B : ℕ} (U : ℕ) (hy : 0 ≤ y) (ha : a ≤ B * y) :
    ((3 * a + 3) * U : ℕ) ≤ (3 * (B + 1) * U : ℕ) * (y + 1) :=
  calc (((3 * a + 3) * U : ℕ) : ℝ) = 3 * (a + 1) * U := by push_cast; ring
    _ ≤ 3 * ((B + 1) * (y + 1)) * U := by gcongr; nlinarith [B.cast_nonneg (α := ℝ)]
    _ = _ := by push_cast; ring

/-- The quantum space (Definition 32.1) of an algorithm with circuits of space `W poly`. -/
theorem Timed.spaceLe {Γ : Ctx} {L : Laws runSig} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg runSig (β i)}
    {M W : Γ.ι → ℝ} (h : Timed Γ L t M W) : Γ.Bdd fun i p => (t i).SpaceAtMost (p * (max (W i) 0 + 1)) := by
  obtain ⟨B, hB, q, hq, fits⟩ := h.fits
  exact ⟨fun i => 3 * (q i + 1) * (2 * B i + 1), by poly, fun i => (fits i).mono
    fun J ⟨_, w, _, cells, fit⟩ => (Nat.cast_le.2 fit.space_le).trans (linear_mul_le _ (le_max_right ..) cells)⟩

/-! ## Steps, qubits and quantum space of an algorithm -/

open Alg
open scoped ENNReal

namespace Stream

variable (J : Stream)

/-- The number of qubits of the circuit, or of a stream that sees outcomes. -/
@[expose] noncomputable def qubits : ℕ := bif J.reports then J.b else (J.circ.wires ++ outs J.b).toFinset.card

/-- The steps for the construction of the circuit, its gates, and the measurements at the end. A stream that sees
outcomes has a gate or a measurement in each of its `M` steps. -/
@[expose] noncomputable def steps : ℝ≥0∞ :=
  (⨅ (l) (_ : J.Lists l), ((l.length + 1) * J.b + J.circ.length + J.b : ℕ)) ⊓
    ⨅ (M) (μ) (_ : J.Reacts M μ), ((M + 1) * J.b + M + J.b : ℕ)

variable {J} {B M W : ℕ}

theorem Fits.qubits_le (h : J.Fits B M W) : J.qubits ≤ (3 * M + 3) * (2 * B + 1) := by
  obtain ⟨hb, ⟨l, lists, hl, -⟩ | ⟨-, μ, reacts⟩⟩ := h
  case inr => rw [qubits, reacts.reports, Bool.cond_true]; nlinarith
  have wires : (Circ.wires (l.flatMap Order.gates)).length ≤ l.length * 3 := by
    rw [Circ.wires, List.flatMap_assoc]
    exact List.length_flatMap_le_mul fun o _ => by rcases o with _ | ⟨_ | _ | _ | _ | _ | _, _⟩ | _ | _ <;>
      simp [Order.gates, Gate.wires]
  rw [qubits, lists.silent, Bool.cond_false, lists.yields.circ_eq]
  refine (List.toFinset_card_le _).trans ?_
  simp only [outs, List.length_append, List.length_map, List.length_range]
  nlinarith

theorem Fits.steps_le (h : J.Fits B M W) : J.steps ≤ ((3 * M + 3) * (2 * B + 1) : ℕ) := by
  obtain ⟨hb, ⟨l, lists, hl, -⟩ | ⟨-, μ, reacts⟩⟩ := h
  · have gates : (l.flatMap Order.gates).length ≤ l.length * 2 := List.length_flatMap_le_mul fun o _ => by
      rcases o with _ | ⟨_ | _ | _ | _ | _ | _, _⟩ | _ | _ <;> simp [Order.gates]
    refine inf_le_of_left_le (iInf₂_le_of_le l lists (Nat.cast_le.2 ?_))
    rw [lists.yields.circ_eq]
    nlinarith [Nat.mul_le_mul hl hb]
  · exact inf_le_of_right_le (iInf_le_of_le M (iInf₂_le_of_le μ reacts
      (Nat.cast_le.2 (by nlinarith [Nat.mul_le_mul_left M hb]))))

end Stream

/-- P01 Definition A.8, quantum algorithms, with the tree machine for the random access machine: the program `c` carries
out `t` on `x`; for the laws `L` the expected number of its steps, with those of its circuits, is at most `T`; its
circuits have at most `q` qubits and space at most `s`. -/
structure IsQuantumAlg {α : Type} [Enc α] (L : Laws runSig) (c x : BinaryTree) (t : Alg runSig α) (T q s : ℝ) :
    Prop where
  steps : ∃ T₀, Takes runLaws.ans L c x t T₀ ∧ T₀ + t.wp (L.fn Stream.steps) 0 0 ≤ .ofReal T
  qubits : t.Asks runLaws.ans fun J => J.qubits ≤ q
  space : t.SpaceAtMost s

/-- CONSISTENCY of `Timed`: what it says in the terms of Definitions A.8 and 32.1. -/
theorem Timed.isQuantumAlg {Γ : Ctx} {L : Laws runSig} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg runSig (β i)}
    {M W : Γ.ι → ℝ} (h : Timed Γ L t M W) (hL : ∀ J l, L.ans J l → runLaws.ans J l) : ∃ᵈ c, ∃ p, PBd Γ p ∧ ∀ i,
      IsQuantumAlg L c (Γ.inp i) (t i) (p i * (max (M i) 0 + 1)) (p i * (max (M i) 0 + 1))
      (p i * (max (W i) 0 + 1)) := by
  obtain ⟨c, K, hK, sim⟩ := h.feas.sim
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨B, hB, q, hq, fits⟩ := h.fits
  obtain ⟨p, hp, space⟩ := h.spaceLe
  let run i := (K i + 1) * (1 + E i)
  let unit i := 3 * (q i + 1) * (2 * B i + 1)
  refine ⟨c, fun i => run i + unit i * (E i + 1) + p i, by poly [run, unit], fun i => ?_⟩
  have solves := (sim i).solves (𝒪 := ⟨runLaws.ans, L, 0, hL, fun _ => Nat.zero_le _⟩) (P := fun _ => True)
    (fun _ _ => trivial) (fun _ _ => Nat.zero_le _) (events i)
  have size := le_max_right (M i) 0
  refine ⟨⟨_, solves.takes, ?_⟩, (fits i).mono fun J ⟨a, _, acts, _, fit⟩ => ?_,
    (space i).mono fun J le => le.trans (by gcongr; exact Nat.le_add_left ..)⟩
  · have price J (asked : (t i).Asked L.ans J) : J.steps ≤ .ofReal (unit i * (max (M i) 0 + 1)) := by
      obtain ⟨a, _, acts, -, fit⟩ := fits i J (asked.mono hL)
      exact fit.steps_le.trans ((ENNReal.ofReal_natCast _).ge.trans
        (ENNReal.ofReal_le_ofReal (linear_mul_le _ size acts)))
    calc _ ≤ (K i + 1 : ℝ≥0∞) * (1 + E i) + .ofReal (unit i * (max (M i) 0 + 1)) * E i :=
          add_le_add_right ((wp_le_mul_events zero_le price).trans (mul_le_mul_right (events i) _)) _
      _ = .ofReal (run i + unit i * (max (M i) 0 + 1) * E i) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul' (E i).cast_nonneg,
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          simp [run]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          push_cast
          nlinarith [mul_nonneg (run i).cast_nonneg size, mul_nonneg (unit i).cast_nonneg size,
            mul_nonneg (p i).cast_nonneg size, (unit i).cast_nonneg (α := ℝ), (p i).cast_nonneg (α := ℝ)])
  · calc (J.qubits : ℝ) ≤ unit i * (max (M i) 0 + 1) :=
          (Nat.cast_le.2 fit.qubits_le).trans (linear_mul_le _ size acts)
      _ ≤ _ := by gcongr; nlinarith [Nat.zero_le (unit i * E i)]

/-- CONSISTENCY of `Stepped`. The steps of the circuits of an execution in the sense of Definition A.8 add up to at
most `(M + 1) poly`. -/
theorem Stepped.steps_le {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg runSig (β i)} {M W : Γ.ι → ℝ}
    (h : Stepped Γ t M W) : ∃ p, PBd Γ p ∧ ∀ i l, (t i).Executes l →
    (l.map Stream.steps).sum ≤ .ofReal (p i * (max (M i) 0 + 1)) := by
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨B, hB, p, hp, total⟩ := h.total
  refine ⟨_, (PBd.const 6).mul (hp.add ((hB.add (.const 1)).mul hE)), fun i l run => ?_⟩
  obtain ⟨size, w, -, fits, total⟩ := total i
  have few : (l.length : ℝ) ≤ E i := mod_cast run.length_le (events i)
  have operations : ((1 + B i) * (l.map size).sum : ℝ) ≤ p i * max (M i) 0 := mod_cast total l run
  have sum : (l.map fun J => 6 * (1 + B i) * (size J + 1)).sum =
      6 * ((1 + B i) * (l.map size).sum + (1 + B i) * l.length) := by
    simp only [List.sum_map_mul_left, List.sum_map_add, List.map_const', List.sum_replicate_nat]
    ring
  calc (l.map Stream.steps).sum ≤ (l.map fun J => ((6 * (1 + B i) * (size J + 1) : ℕ) : ℝ≥0∞)).sum :=
        List.sum_le_sum fun J mem => (fits J (run.asked mem)).steps_le.trans (Nat.cast_le.2 (by nlinarith))
    _ = .ofReal (6 * ((1 + B i) * (l.map size).sum + (1 + B i) * l.length) : ℕ) := by
        rw [ENNReal.ofReal_natCast, ← sum, Nat.cast_list_sum, List.map_map]
        rfl
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        push_cast [-Nat.cast_list_sum]
        grw [operations, few]
        nlinarith [mul_nonneg (mul_nonneg (B i).cast_nonneg (E i).cast_nonneg) (le_max_right (M i) 0),
          (p i).cast_nonneg (α := ℝ), mul_nonneg (E i).cast_nonneg (le_max_right (M i) 0)]

end QL
