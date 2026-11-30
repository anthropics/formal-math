/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Linear.BlackBox
import QL.P03.Ranks.Theorem
import QL.Quantum.Texts.Close.Bounds
public import QLStatement.P03.Side.PaperTwo
import QL.Close.Short.AskWord

/-! # Paper 3: the hypotheses on black-box reductions can be met; a host cannot ignore its guest -/

public section

namespace QL.P03

open QL.Common

/-- A rank, an exponent, a basis and a solver. -/
private structure Case (G : Type) [Gates G] : Type where
  i : ℕ × ℕ
  B : RatMatrix i.1 i.1
  basis : HasIndependentColumns B
  V : QuantumCircuit G
  wf : V.WellFormed

private theorem tame_sivp : let P (i : ℕ × ℕ) := SIVP i.1 (2 ^ i.2); Tame (fun i => i.2 ≤ i.1) P P :=
  tame_of_fits (K := 1) (fun _ _ h => h) (fun _ h => by simpa using h)
    (fun _ _ => total_SIVP (one_le_pow₀ one_le_two)) fun _ => fits_SIVP le_rfl

/-- The hypotheses of `FromBlackBox` for coherent calls, by the reduction of SIVP within `2^f`, `f ≤ n`, to itself that
calls the solver once. -/
theorem exists_coherentBy (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Kitted G] :
    let P (i : ℕ × ℕ) := SIVP i.1 (2 ^ i.2)
    ∃ R d e, CoherentBy G (fun i => i.2 ≤ i.1) P P R d ∧ ShortBy (fun i => i.2 ≤ i.1) P P e := by
  intro P
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  let _ := HMode.all.gates G
  let _ := Phase.none
  let input (z : Case G) := ((z.i, z.B), unary z.V.inputQubits, unary z.V.outputQubits)
  have given : Poly (told (fun _ => 0) input) input :=
    (Poly.given (x := fun z => (UnaryNumber.mk 0, input z))).snd
  have basis : Poly (told (fun _ => 0) input) Case.B := given.fst.snd
  have rank : PolyU (told (fun _ => 0) input) fun z => z.i.1 :=
    .of_bd given.fst.fst.fst (basis.leafCount.of_le fun z => z.basis.rank_le_leafCount)
  have ins : PolyU (told (fun _ => 0) input) fun z => z.V.inputQubits := PolyU.of_unary given.snd.fst
  have outs : PolyU (told (fun _ => 0) input) fun z => z.V.outputQubits := PolyU.of_unary given.snd.snd
  have once : HFast (told (fun _ => 0) input) (·.V.inputQubits) (·.V.outputQubits) (fun _ => 1) (fun _ => 1)
      fun z => Hole.ask (O := fun _ => Fin z.i.1 → RatVector z.i.1) z.V.inputQubits z.V.outputQubits z.B :=
    .runs outs (brisk_runOn ins outs basis (poly_readOut (PolyDec.pi (.fin rank) (.pi (.fin rank) .rat)).weaken .var))
      (fun _ => asks_runOn _ _) fun _ => (total_runOn _ _).trans_eq Nat.cast_one.symm
  obtain ⟨s, d, calls, -⟩ := exists_exactly (C := Case.V) once Case.wf
  obtain ⟨-, e, short⟩ := tame_sivp
  refine ⟨s.oalg, d + 1, e, fun i B V _ basis ⟨wf, solves⟩ => ⟨1, ?_⟩, short⟩
  obtain ⟨μ, law, coherent⟩ := (calls ⟨i, B, basis, V, wf⟩).1
  obtain rfl := law.unique
    ((dist_runOn_orc (O := fun _ => Fin i.1 → RatVector i.1) (V.box wf V.blank _) B).hole_once (asks_runOn _ B))
  refine coherent.mono le_rfl ?_ ?_
  · exact (one_mul _).trans_le (Nat.pow_le_pow_right (by omega) d.le_succ)
  · rintro _ rfl
    rw [QuantumCircuit.orc_box]
    have part : bitSize (i, B) = bitSize i + bitSize B + 1 := congrArg (· + 1) List.length_append
    exact solves B basis (le_trans (by omega) (Nat.le_self_pow d.succ_ne_zero _))

/-- The same for an oracle: the reduction puts its instance to the oracle and returns the answer. -/
theorem exists_reducesOnce : let P (i : ℕ × ℕ) := SIVP i.1 (2 ^ i.2)
    ∃ (R : PolyOracleProgram) (e : ℕ), ShortBy (fun i => i.2 ≤ i.1) P P e ∧
      (∀ i q, (P i).IsInstance q → ∃ y, (P i).IsSolution q y) ∧ ∀ i, i.2 ≤ i.1 → R.Reduces 0 i (P i) (P i) (2 / 3) := by
  intro P
  let Dom := {i : ℕ × ℕ // i.2 ≤ i.1}
  have total (i) : (P i).Total := total_SIVP (one_le_pow₀ one_le_two)
  have ⟨_, numbers, basis⟩ := poly_posed (u := fun _ => 0) (a := Subtype.val) (A := fun k : Dom => P k.1)
  have rank := PolyU.of_bd numbers.fst (basis.leafCount.of_le fun z => HasIndependentColumns.rank_le_leafCount z.2.2)
  have exponent := PolyU.of_bd numbers.snd (rank.bd.of_le fun z => z.1.2)
  obtain ⟨s, -, reduces⟩ := exists_reduces (u := fun _ => 0) (a := Subtype.val) (A := fun k : Dom => P k.1)
    (B := fun k => P k.1) (p := fun _ => 2 / 3) (bd := fun z => solBd z.1.1.2) (t := fun z => query z.2.1)
    ⟨feas_query basis (polyU_solBd exponent basis).bd, polyU_solBd exponent.weaken .var,
      (PolyDec.pi (.fin rank) (.pi (.fin rank) .rat)).weaken⟩
    (fun _ => by norm_num) (fun _ => total _) fun z 𝒪 solves =>
      (Alg.prob_mono_laws (askLaws_mono solves.spec_subset)).trans
        (prob_query_le z.2.2 fun y => fits_SIVP le_rfl _ y z.2.2)
  obtain ⟨-, e, short⟩ := tame_sivp
  exact ⟨s.oalg, e, short, total, fun i le => reduces ⟨i, le⟩⟩

end QL.P03

namespace QL

open Crypto Machine

/-- A program cannot meet a goal and its opposite with probabilities that add up to more than one. -/
private theorem QuantumTime.add_le_one {α β : Type} [Enc α] [Enc β] [Enc.Injective β] {P : Prog Empty Empty} {x : α}
    {T T' p p' : ℝ} {good : β → Prop} (h : QuantumTime P x T good p) (h' : QuantumTime P x T' (¬good ·) p') :
    p + p' ≤ 1 := by
  obtain ⟨m, -, N, -, halts, le⟩ := h
  obtain ⟨m', -, N', -, halts', le'⟩ := h'
  rw [← halts.outputWeight_eq (le_max_left N N'), outputWeight_setWidth (le_max_left m m')] at le
  rw [← halts'.outputWeight_eq (le_max_right N N'), outputWeight_setWidth (le_max_right m m')] at le'
  refine (add_le_add le (le'.trans (outputWeight_mono ?_))).trans (outputWeight_add_not_le _)
  rintro r ⟨y', bad, written'⟩ ⟨y, ok, written⟩
  have wide : Says r y := written.widen (le_max_left ..) fun i hi => by simp [hi]
  have wide' : Says r y' := written'.widen (le_max_right ..) fun i hi => by simp [hi]
  exact bad (wide.unique wide' ▸ ok)

/-- CONSISTENCY of `HostsFor`: a host that ignores its guest serves only guests with whose circuits `Q` does not reach
opposite goals. -/
theorem P02.End.HostsFor.add_le_one {G β : Type} [Gates G] [Gates.Matrices G] [Enc G] [Enc β] {v : β → ℕ}
    {J : Forwarder} {Q d} (h : HostsFor G v J Q d) {M M' κ u T} {V V' : Common.QuantumCircuit G}
    (made : DeterministicTime M (alone G κ u T) ((κ + u + T + 2) ^ d : ℕ) (· = V))
    (made' : DeterministicTime M' (alone G κ u T) ((κ + u + T + 2) ^ d : ℕ) (· = V'))
    (same : J.1 M = J.1 M') {a : β} {n} {B : RatMatrix n n} {good : (Fin n → ℚ) → Prop} {p p' : ℝ}
    (one : Q.Returns 0 ((unary (v a), a, V), B) fun μ => p ≤ μ.prob {o | ∃ z ∈ o, good z})
    (other : Q.Returns 0 ((unary (v a), a, V'), B) fun μ => p' ≤ μ.prob {o | ∃ z ∈ o, ¬good z}) : p + p' ≤ 1 :=
  (h.2 M κ u T V made a n B good p one).1.add_le_one
    (same ▸ (h.2 M' κ u T V' made' a n B (¬good ·) p' other).1)

end QL
