/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Run
public import QL.Host.Device.Held

/-! # The device for long circuits holds qubits only while it runs a circuit -/

public section

namespace QL.Long

open Crypto Crypto.Lang Crypto.Comp ITree Machine

attribute [local irreducible] locate obey in
/-- The rounds begin with a gate or a measurement, or they have no effect. -/
private theorem starts_rounds {M n T K : ℕ} {pos : 0 < n} (cells : 0 < K) {m c} (k : ℕ) (p q r j w) {β : Type}
    {last : LoopWords n (n * 3) → Comp noOracle β} (h : ∀ a, Starts (last a)) :
    Starts ((rounds noOracle T K (M := M) m c pos k (withSizes K p q r j w)).bind last) := by
  induction k generalizing p q r j w with
  | zero => exact h _
  | succ k ih =>
    obtain ⟨_, _, _, j, ⟨st, mk, y, ⟨⟩⟩, found, -⟩ := exists_locate (Θ := noOracle) (T := T) pos cells
      ((), (), (), (), (), c, m.top, m.A, m.B, fun _ => (1 : Word), ()) p q r j w
    have first : Starts (struck noOracle j) ∨ struck noOracle j = .done false := by
      unfold struck
      iterate 8 refine iteInduction (motive := fun t => Starts t ∨ t = .done false) (fun _ => .inl trivial) fun _ => ?_
      exact .inr rfl
    rw [rounds, walkM, found, done_bind, den_obey]
    obtain begins | idle := first
    · exact (((begins.map _).rename _).bind _).bind _
    · rw [idle]
      exact ih ..

private theorem handles_host {L M R T K : ℕ} {β : Type} (F : Slots.Val M → Comp (Rec .empty) β) :
    Handles (host L M R T K) ((), (), (), (), ()) (400 * R + 400)
      (fun t (_ : Unit) => Spares (ar := .empty) 0 ((mapNames (beside .empty) t).bind F)) fun _ _ => () := by
  intro v w g κ _ good points room next
  obtain ⟨c, φ, -, den, stored⟩ := den_hostWith (S := coreOf M R T K) good points (by omega) w.out
  have whole : ⟦host L M R T K⟧ ((), (), (), (), (), ()) w = (⟦hostWith M (R + 1) T (K + 1) (coreOf M R T K)⟧
      ((), (), (), (), w.query, ()) (w.out, heap w)).map fun y => answered w y.1 y.2 := by
    unpack w
    run_proc [coreOf, host, hostOf]
  rw [whole, den, den_sample, bind_map, bind_map, mapNames_bind, ITree.bind_assoc]
  refine Spares.run (by simp) ((scopedFrom_map.2
    (numQubits_rings ▸ (behaves_walkM (three_le R.succ_pos K.succ_pos) ..).isScoped)).bind
    le_rfl fun _ => scopedFrom_map.2 (scoped_measureAll fun _ => mem_finalReads.1)) ?_ fun x => ?_
  · rw [ITree.bind_map]
    exact starts_rounds K.succ_pos _ _ _ _ _ _ fun _ => by
      refine Starts.map ?_ _
      rw [finalReads, show (R + 1) * 3 = R * 3 + 2 + 1 from Nat.succ_mul .., List.range_succ_eq_map]
      trivial
  obtain ⟨g', good', ext, points'⟩ := stored x
  exact next _ _ g' _ good' (ext.mono (by omega)) points'

/-- The paths of the program with the recorder are sparing. -/
theorem spares_den {c : BinaryTree} {Λ : ℕ} (room : low.eval Λ + (3 * textSize c + 5) ≤ mid.eval Λ) {μ : ℕ → Word}
    {l : List Word} (hμ : ∀ i < low.eval Λ, μ i = l.getD i 0) : Spares (ar := .empty) 0 (noting.den c Λ μ) := by
  refine bind_done (noting.den c Λ μ) ▸ Device.rel_recorded (D := noting) (host := fun _ _ => ()) (halt := fun _ => ())
    (R := fun t (_ : Unit) => Spares (ar := .empty) 0 t) (stop := ()) (mark := fun _ _ => ())
    (.seq (host := fun _ _ => ()) (after := fun _ _ => ())
      (.mapNames (Φ := fun t _ => Spares 0 t) handles_host) fun z g u F _ good points next => ?_)
    (Record.marks fun _ _ _ h => h.sent _) room (fun _ => .done _) (.done _) hμ
  exact Record.den_echo good points ▸ sent_bind .. ▸ Spares.sent next _

end QL.Long
