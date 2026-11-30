/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Jobs.Seen
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
public import QL.Close.Words.Untold
public import QL.Quantum.Texts.Jobs.Prompt
import QL.Close.Format.Bounds
import QL.Close.Format.Reading
import QL.Close.Short.Quasi
public import QL.Text.Alg.Hosted.Shown

/-! # From texts to quantum programs of the trusted machine: polynomial time in every run, the full law of the output -/

public section

namespace QL.Common

open Machine Alg

/-- What determines a quantum program. -/
structure MadeQ : Type where
  code : BinaryTree
  (a b e C : ℕ)

/-- The quantum program. Its level is at least the square of `(κ + u + 2)^(e / 2 + 1)`. -/
@[expose] def MadeQ.qalg (s : MadeQ) : PolyQuantumProgram :=
  ⟨progPar (hosted s.code) (s.a, s.b) (.level 1 (s.e / 2 + 1) 0), s.e, s.C⟩

/-- The coefficient of the time of the program for the code `c` at the level `level 1 d 0`. -/
@[expose] def MadeQ.coef (c : BinaryTree) (a : ℕ × ℕ) (d : ℕ) : ℕ :=
  timeCoef (textSize (hosted c)) a (8 * ((1 : ℕ).size + d.size + (0 : ℕ).size) + 90) 0

/-- The program for the code `c`, with its time. -/
@[expose] def MadeQ.ofCode (c : BinaryTree) (a : ℕ × ℕ) (e : ℕ) : MadeQ :=
  ⟨c, a.1, a.2, e, ((coef c a (e / 2 + 1)).size + 24 * a.1 + 4 * (24 * a.2 + 24)) / 6 + 1 +
    (e / 2 + 1 + 2) * (2 * (24 * a.2 + 24)) + 1⟩

theorem PolyQuantumProgram.Returns.mono {α γ : Type} [Enc α] [Enc γ] {P : PolyQuantumProgram} {u : ℕ} {x : α}
    {Φ Φ' : PMF (Option γ) → Prop} (h : P.Returns u x Φ) (hΦ : ∀ μ, Φ μ → Φ' μ) : P.Returns u x Φ' := by
  intro κ input given
  obtain ⟨qubits, halts, μ, good, law⟩ := h κ input given
  exact ⟨qubits, halts, μ, hΦ μ good, law⟩

/-! ## The level -/

theorem pow_le_level (e κ u : ℕ) : (κ + u + 2) ^ e ≤ level 1 (e / 2 + 1) 0 κ u :=
  calc (κ + u + 2) ^ e ≤ ((κ + u + 2) ^ (e / 2 + 1)) ^ 2 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := le_trans (by simp [Machine.quasi]) (sq_quasi_le_level 1 (e / 2 + 1) 0 κ u)

theorem add_le_level (e κ u : ℕ) : κ + u ≤ level 1 e 0 κ u := (add_le_join ..).trans (le_join_right ..)

/-- The constants are paid by `64 κ ≥ 2^6`. -/
theorem time_level_le (x d : ℕ) {κ : ℕ} (hκ : 1 ≤ κ) (u : ℕ) (a : ℕ × ℕ) : 1 + x * timeAt a (level 1 d 0 κ u) ≤
    (64 * κ + u + 2) ^ ((x.size + 24 * a.1 + 4 * (24 * a.2 + 24)) / 6 + 1 + (d + 2) * (2 * (24 * a.2 + 24)) + 1) := by
  have time := mul_timeAt_le x a (level 1 d 0 κ u)
  have level_le := level_pow_le 1 d 0 (24 * a.2 + 24) κ u
  rw [Machine.quasi, zero_mul, zero_mul, pow_zero, mul_one] at level_le
  generalize 24 * a.2 + 24 = m at *
  generalize x.size + 24 * a.1 = k at *
  generalize x * timeAt a (level 1 d 0 κ u) = T at *
  have product_le : T ≤ (64 * κ + u + 2) ^ ((k + 4 * m) / 6 + 1 + (d + 2) * (2 * m)) :=
    calc _ ≤ 2 ^ k * ((2 ^ 2) ^ (2 * m) * (κ + u + 2) ^ ((d + 2) * (2 * m))) :=
          time.trans (Nat.mul_le_mul_left _ (level_le.trans (by gcongr; decide)))
      _ = 2 ^ (k + 4 * m) * (κ + u + 2) ^ ((d + 2) * (2 * m)) := by
          rw [← pow_mul, ← mul_assoc, ← mul_assoc 2, ← pow_add (2 : ℕ) k, (rfl : 2 * 2 = 4)]
      _ ≤ (64 * κ + u + 2) ^ ((k + 4 * m) / 6 + 1) * (64 * κ + u + 2) ^ ((d + 2) * (2 * m)) :=
          Nat.mul_le_mul (two_pow_le_pow_div (by omega) _) (Nat.pow_le_pow_left (by omega) _)
      _ = _ := (pow_add ..).symm
  have power_pos : 1 ≤ (64 * κ + u + 2) ^ ((k + 4 * m) / 6 + 1 + (d + 2) * (2 * m)) := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  generalize (64 * κ + u + 2) ^ _ = P at *
  exact le_trans (by omega) (Nat.mul_le_mul_left _ (by omega : 2 ≤ 64 * κ + u + 2))

variable {ι : Type} {u : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i}

/-- The situations of the program: the level and the words of the input. -/
@[expose, reducible] def atLevel (u : ι → ℕ) (x : ∀ i, α i) (d : ℕ) : Ctx :=
  Machine.apart (ι := {p : ι × ℕ × List Crypto.Word // Gives p.2.1 p.2.2 (x p.1)})
    (fun p => level 1 d 0 p.1.2.1 (u p.1.1)) (fun p => p.1.2.1 + u p.1.1 + 1)
    fun p => p.1.2.2

/-- The program reads `u` off the level and `x` off the input. -/
theorem atLevel_le (d : ℕ) : (atLevel u x d).Le (told u x) fun p => p.1.1 := by
  have hL : PolyU (atLevel u x d) fun p => level 1 d 0 p.1.2.1 (u p.1.1) := top_level.le apart_le_top
  have hx : Poly (atLevel u x d) fun p => x p.1.1 :=
    apart_begins fun p => p.2.begins.mono ((Nat.le_add_right ..).trans (add_le_level d _ (u p.1.1)))
  have hu : PolyU (atLevel u x d) fun p => u p.1.1 := (un_of_join (un_of_join hL).2).2
  refine .of_sz (hu.mk hx).1 (((PBd.const 32).mul (PBd.two_of_two.add (.const 1))).of_le fun p => ?_)
  exact (Nat.le_add_right _ 2).trans (sz_told_le p.2 _)

/-! ## The closing -/

/-- What a program that is never stopped spells has a law that is possible for the text. -/
theorem exists_said_law {γ : Type} [Enc γ] [Enc.Injective γ] {S : Interface} {laws : Laws S} {t : Alg S (Option γ)}
    {P ps input} {L E T s W : ℕ} (h : Bears laws laws.ans P ps input L E T s (t.bind fun o => .pure (markO o)))
    (events : t.events (.on laws.ans) ≤ E) (wide : W ≤ 64 * L) (fits : ∀ o, t.Out laws.ans o → (markO o).length ≤ W) :
    ∃ μ, Below t laws μ ∧
      ∀ y, outputWeight P ps T input (fun r : BitVec W => Says r y) = (μ (some y)).toReal := by
  classical
  obtain ⟨ε, -, never, mean⟩ := h.mean
  obtain ⟨ν, hν⟩ := exists_law_avg (K := emptyLaw) (m := W) (Tape.avg_const (h.halts T le_rfl) 1)
  refine ⟨ν.map said, fun f => ?_, fun y => ?_⟩
  · calc ∑' o, ν.map said o * f o = emptyLaw.avg P ps T input fun r => f (said r.out) := by
          rw [PMF.tsum_map_mul, hν fun r => f (said r)]
      _ ≤ t.wp (laws.fn 0) 0 (fun o => f (said (Common.word W (markO o)))) + ε * f (said 0) :=
          mean T W le_rfl wide fun r => f (said r)
      _ = t.wp (laws.fn 0) 0 fun o => f (said (Common.word W (markO o))) := by
          rw [never events, zero_mul, add_zero]
      _ ≤ t.wp (laws.fn 0) 0 f := wp_mono (laws.good 0) fun o out => by rw [said_word (fits o out)]
  · rw [map_said_apply, ← hν fun r => if Says r y then 1 else 0, ← ENNReal.toReal_ofReal (outputWeight_nonneg _),
      ← emptyLaw_avg_ite]

private theorem MadeQ.returns {γ : Type} [Enc γ] [Enc.Injective γ] {t : Alg circSig (Option γ)} {c a e κ u input E}
    (words : 1 ≤ κ) (h : FollowsCirc c a input (level 1 (e / 2 + 1) 0 κ u) E (t.bind fun o => .pure (markO o)))
    (wf : t.Asks circLaws.ans fun J => ∀ g ∈ J.gates, g.WF) (events : t.events (.on circLaws.ans) ≤ E)
    (small : ∀ o, t.Out circLaws.ans o → leafCount o ≤ (κ + u + 2) ^ e) :
    let P := (ofCode c a e).qalg
    QubitsOn P.prog [κ, u] input (P.time κ u) ∧ HaltsOn P.prog [κ, u] input (P.time κ u) ∧
      (∃ μ, Below t circLaws μ ∧ ∀ y, outputWeight P.prog [κ, u] (P.time κ u) input
        (fun r : BitVec (P.width κ u) => Says r y) = (μ (some y)).toReal) ∧
      Executes .empty ⊤ [κ, u] input P.prog (t.Shown jobDisplay) (m := P.width κ u) (orFailure Says) := by
  dsimp only
  have time : 1 + coef c a (e / 2 + 1) * timeAt a (level 1 (e / 2 + 1) 0 κ u) ≤ (ofCode c a e).qalg.time κ u := by
    dsimp only [ofCode, qalg, Bounded.time]
    exact time_level_le _ _ words u a
  generalize (ofCode c a e).qalg.time κ u = T at time ⊢
  dsimp only [ofCode, qalg, Bounded.width]
  have wide : 64 * (κ + u + 2) ^ e ≤ 64 * level 1 (e / 2 + 1) 0 κ u := Nat.mul_le_mul_left 64 (pow_le_level e κ u)
  generalize e / 2 + 1 = d at *
  have plays : PlaysAll (progPar (hosted c) a (.level 1 d 0)) [κ, u] (hosted c) (level 1 d 0 κ u)
      (roundsAt a (level 1 d 0 κ u)) (coef c a d * timeAt a (level 1 d 0 κ u)) :=
    plays_two (hosted c) a 1 d 0 κ u (by rw [coef])
  generalize progPar _ _ _ = P at plays ⊢
  have carries : Machine.Carries circLaws circAns circLaws.ans P [κ, u] input (level 1 d 0 κ u) E T T
      (t.bind fun o => .pure (markO o)) :=
    (h.carries plays (wf.bind fun _ _ => .pure)).mono (by omega) (by omega)
  have fits o (out : t.Out circLaws.ans o) : (markO o).length ≤ 64 * (κ + u + 2) ^ e :=
    (length_markO_le o).trans (Nat.mul_le_mul (by decide) (small o out))
  refine ⟨carries.qubitsOn, carries.haltsOn le_rfl, exists_said_law carries.toBears events wide fits, ?_⟩
  refine (h.executes plays (wf.bind fun _ _ => .pure) wide events).mono ?_
  rintro l _ _ run ⟨rfl, out⟩
  obtain ⟨o, shown, rfl⟩ := shown_map.1 run
  obtain ⟨o', out, same⟩ := out
  exact ⟨o, Behavior.to_loose shown, orFailure_word (same ▸ fits o' out)⟩

/-- The quantum program executes the text. -/
theorem exists_behaves {t : ∀ i, Alg circSig (Option (γ i))} (h : Prompt (told u x) t)
    (wf : ∀ i, (t i).Asks circLaws.ans fun J => ∀ g ∈ J.gates, g.WF) :
    ∃ᵈ s : MadeQ, ∀ i, (∀ Φ, (∀ μ, Below (t i) circLaws μ → Φ μ) → s.qalg.Returns (u i) (x i) Φ) ∧
      s.qalg.Behaves (u i) (x i) ((t i).Shown jobDisplay) := by
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨m, hm, small⟩ := h.feas.small
  obtain ⟨e, he, room⟩ := hm.exists_le_base
  have written : Feas (told u x) (fun _ => circLaws.ans) fun i => (t i).bind fun o => .pure (markO o) :=
    h.feas.bind (.pure Poly.var.markO)
  have power (p : (atLevel u x (e / 2 + 1)).ι) : (p.1.2.1 + u p.1.1 + 1 + 1) ^ e ≤ _ + 1 :=
    (pow_le_level ..).trans (Nat.le_succ _)
  obtain ⟨c, a, follows⟩ := ((written.le (atLevel_le _)).of_two_pow he power).exists_code
    ((hE.le (atLevel_le _)).of_two_pow he power)
  have made i κ input (given : Gives κ input (x i)) := MadeQ.returns given.begins.pos
    (follows ⟨(i, κ, input), given⟩) (wf i) (events i) fun o out =>
      (small i o out).trans (room i _ (by have := given.begins.pos; omega) (Nat.lt_of_succ_lt (sz_told_le given _)))
  refine ⟨.ofCode c a e, fun i => ⟨fun Φ hΦ κ input given => ?_, fun κ input given => (made i κ input given).2.2.2⟩⟩
  obtain ⟨qubits, halts, ⟨μ, below, law⟩, -⟩ := made i κ input given
  exact ⟨qubits, halts, μ, hΦ μ below, law⟩

/-- A quantum program that is made from a text, behind the guest. -/
abbrev MadeQAfter : Type := Ticker × MadeQ

/-- The program. -/
@[expose] def MadeQAfter.qalg (s : MadeQAfter) : PolyQuantumProgram := s.2.qalg.after s.1

theorem MadeQAfter.untold (s : MadeQAfter) : s.qalg.Untold := rfl

end QL.Common
