/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.PT18.Steps
public import QL.Machine.Table.Linked
import QL.Text.Alg.Records.Shown
import QL.Given.Interp.Counted
import QL.Machine.Runs.Markov
import QL.Close.Short.ToPoly
import Batteries.Data.BitVec.Lemmas
import QL.Cited.PT18.Alg

/-! # One execution of the algorithm of [PT18], for a bounded number of steps (P01, proof of Proposition 39.3) -/

public section

open Quaternion
open scoped ENNReal

namespace QL.Lagrange

open Alg Common Machine

private instance : Dec ℍ[ℤ] :=
  ⟨fun v => let p : ℤ × ℤ × ℤ × ℤ := Dec.dec v; ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun x => by
    rw [show (Dec.dec (enc x) : ℤ × ℤ × ℤ × ℤ) = _ from Dec.dec_enc (x.re, x.imI, x.imJ, x.imK)]⟩

/-- The components of an answer are at most its norm. -/
private theorem small_answer {Γ : Ctx} {n : Γ.ι → ℕ} (hn : Poly Γ n) :
    Small Γ (fun _ => Option ℍ[ℤ]) fun i => squaresTask.Ok (n i) := by
  have part := Small.natAbs_le hn
  obtain ⟨m, hm, parts⟩ := part.prod (part.prod (part.prod part))
  have component {z : ℤ} {k : ℕ} (h : z ^ 2 ≤ k) : z.natAbs ≤ k := by
    have := Int.natAbs_le_self_sq z
    omega
  refine Small.option (P := fun i x => Quaternion.normSq x = (n i : ℤ))
    ⟨m, hm, fun i x norm => parts i (x.re, x.imI, x.imJ, x.imK) ?_⟩
  simp only [normSq_def'] at norm
  refine ⟨component ?_, component ?_, component ?_, component ?_⟩ <;>
    linarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]

variable [F : Program] {n : ℕ}

/-- The length of the words that the program reads and writes. -/
private abbrev width (n : ℕ) : ℕ := 128 * (64 * (wordsOf n).length) ^ F.e

/-- The run, before its output is read. -/
private noncomputable abbrev run (n : ℕ) : Alg coinSig (Option (BitVec (width n))) :=
  forSteps (served (width n)) (width n) F.prog [(wordsOf n).length] (wordsOf n) (2 * expectedSteps n)

private theorem execution_eq : execution n = (run n).andThen fun r => .pure (said r) := by
  unfold execution said reading Says
  congr!

private theorem vegas (n : ℕ) :
    (AnswerLaw.law (W := width n) fun _ _ => .pure 0).LasVegas F.prog [(wordsOf n).length] (wordsOf n)
    (expectedSteps n) :=
  (F.runs n _ _ (gives_wordsOf n)).2 _

private theorem classical : F.prog.Classical := ((vegas 0).one_le 0 0).1

private theorem sure_run : (run n).Sure ⊤ (∀ r ∈ ·, ∃ x : ℍ[ℤ], said r = some x ∧ Quaternion.normSq x = (n : ℤ)) :=
  ((F.runs n _ _ (gives_wordsOf n)).1.sure_forSteps classical).mono fun _ ho r hr =>
    have ⟨_, x, shown, out⟩ := ho r hr
    ⟨x, said_eq_some.2 out, sure_fourSquares x (shown.out fun _ _ _ _ => trivial)⟩

omit F in
private theorem dist_served (W : ℕ) (x o q) :
    (served W o q).Dist .fair ((AnswerLaw.law (W := W) (fun _ _ => .pure 0) x o q).map some) := by
  obtain _ | _ | ⟨⟨⟩⟩ := o
  · refine ((Law.ask rfl).map _).congr ?_
    exact (PMF.map_comp ..).symm.trans (congrArg _ (PMF.map_uniform_of_bijective (Crypto.bitsEquiv 64).symm.bijective))
  · exact (Law.pure _).congr (PMF.pure_map ..).symm

/-- By Markov's inequality, a run that is cut after twice the expected number of steps is unfinished with probability at
most `1/2`. -/
theorem implements_execution : squaresTask.Implements ⊤ .fair execution := by
  refine ⟨fun n _ => ?_, fun n _ => ?_⟩ <;> rw [execution_eq]
  · refine sure_run.bind ?_
    rintro (_ | r) read
    · exact .pure nofun
    · obtain ⟨x, said, norm⟩ := read r rfl
      exact .pure fun y hy => Option.some.inj (said.symm.trans hy) ▸ norm
  have halts := ((vegas n).one_le (2 * expectedSteps n) (width n)).2
  rw [← ProgramTable.wp_forSteps (dist_served _) classical fun _ => 1] at halts
  obtain ⟨μ, law⟩ : ∃ μ, (run n).Dist .fair μ := ⟨_, ProgramTable.dist_forSteps (dist_served _) classical⟩
  have total :
      (run n).wp (Laws.fair.fn 0) 0 (·.elim 0 fun _ => 1) + (run n).wp (Laws.fair.fn 0) 0 (·.elim 1 0) = 1 := by
    rw [law, law, ← ENNReal.tsum_add]
    exact (tsum_congr (by rintro (_ | _) <;> simp)).trans μ.tsum_coe
  have cut : (run n).wp (Laws.fair.fn 0) 0 (·.elim 1 0) ≤ expectedSteps n / ((2 * expectedSteps n : ℕ) + 1) :=
    have finite := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans total.le)
    (ENNReal.add_le_add_iff_left finite).1 (total.le.trans halts)
  have seldom : (expectedSteps n : ℝ≥0∞) / ((2 * expectedSteps n : ℕ) + 1) ≤ .ofReal (squaresTask.eps n) := by
    rw [show (squaresTask.eps n : ℝ) = 1 / 2 by simp [squaresTask], ENNReal.ofReal_div_of_pos two_pos,
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
    refine ENNReal.div_le_of_le_mul (le_trans (le_of_eq ?_) (mul_le_mul_right le_self_add _))
    rw [Nat.cast_mul, ← mul_assoc, Nat.cast_ofNat, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  refine le_trans (wp_mono (t := run n) (g := (·.elim 1 0)) ((Laws.fair.good 0).mono fun _ _ _ => trivial) ?_)
    (cut.trans seldom)
  rintro (_ | r) out
  · simp [squaresTask]
  · obtain ⟨x, said, -⟩ := sure_run _ out r rfl
    simp [squaresTask, said]

/-- The executions solve the task in polynomial time, if the text of the program is computed. -/
theorem solves_execution {tc} (hc : Coins tc) (e C : ℕ) (he : e = F.e) (hC : C = F.C)
    (known : ProgramTable.Listed (ProgramTable.numbers (·.elim 0 fun o => o.elim 0 (fun _ => 1) + 1)) (louder F.prog)) :
    squaresTask.Solves (fun n => tick.bind fun _ => (execution n).subst tc) 1 1 := by
  let Γ := Ctx.asked squaresSig ⊤
  have hn : Poly Γ fun q => q.1 := ⟨.inp, .sz⟩
  have input := hn.wordsOf
  have words := hn.un_wordBits
  have wide : PolyU Γ fun q => width q.1 := ((Poly.un_const 128).un_mul (words.un_pow e)).congr fun _ => he ▸ rfl
  have steps : PolyU Γ fun q => 2 * expectedSteps q.1 :=
    ((Poly.un_const 2).un_mul (words.un_pow C)).congr fun _ => hC ▸ rfl
  have coin : Brisk Γ (fun _ => ⊤) fun q => served (width q.1) none (0 : BitVec 0) :=
    .bind (.coin (.un_const 64)) (.pure (Poly.some (.bv_ofFnLE (.un_const 64) (by poly))))
  have runs : Brisk Γ (fun _ => ⊤) fun q => run q.1 :=
    ProgramTable.brisk_forSteps classical (input.list_length.cons .nil) ((PBd.length input).of_le fun _ => by simp)
      input wide steps wide coin (.pure (Poly.some .bv_zero)) known
  have read : PolyDec Γ fun _ => ℍ[ℤ] := (PolyDec.int.prod (.prod .int (.prod .int .int))).of_enc fun _ => rfl
  have text : Brisk Γ (fun _ => ⊤) fun q => execution q.1 :=
    (runs.andThen (k := fun _ r => .pure (said r)) (.pure (ProgramTable.poly_said read.weaken wide.weaken .var))).congr
      fun _ => execution_eq.symm
  obtain ⟨E, hE, events⟩ := text.events
  have short := text.feas.resize_sure (small_answer hn) fun q => implements_execution.sure q.1 trivial
  exact .of_text hc.served hc.refines (fun _ _ _ => id) implements_execution (fun _ => short) hE events (.const 1)
    (fun _ _ _ => ⟨trivial, by simp, by simp⟩) fun _ _ => by norm_num [squaresTask]

end QL.Lagrange
