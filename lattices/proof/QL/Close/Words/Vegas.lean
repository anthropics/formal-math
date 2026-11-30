/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Hosted
import QL.Close.Texts.ShownWords
import QL.Close.Format.Reading

/-! # Las Vegas programs -/

public section

open scoped ENNReal

namespace QL

open Crypto Alg Machine Tape

/-- The program takes `z` steps for each event on average. -/
theorem Machine.Worths.lasVegas {W N B z : ℕ} {allowed} {P : Prog (Adjoin Names) Empty} {ps input t}
    [Withheld none P] (h : Worths W allowed P ps input t 1 z) (hP : (silence P).classical) {law}
    (supp : ∀ q, ∀ μ ∈ law q, ∀ a, μ a ≠ 0 → allowed q a) (events : t.events (bitLaws law) ≤ B)
    (hN : startCost(silence P, ps) + 2 * (z * (B + 1)) ≤ N) {κ : AnswerLaw W} (hκ : ∀ t q, κ t q ∈ law q) :
    κ.law.LasVegas (silence P) ps input N := by
  have price : ∀ o, (oracleAndCoin W).price o ≤ 1 := fun | none | some none => le_rfl
  have mean q (_ : True) f g x (le : ∀ a y, f a y ≤ g a) :
      onBits (deaf (logged κ.law)) q f x ≤ (bitLaws law).fn 0 q g :=
    le_trans (b := bitFn κ q f x) (by cases q <;> exact le_rfl)
      (bitFn_le (ok := ⊤) (fun t q _ => hκ t q) (fun _ _ => trivial) le)
  have time : z + t.wp ((bitLaws law).fn ((z : ℝ≥0∞) • 1)) z 0 ≤ (z * (B + 1) : ℕ) := by
    grw [wp_le_mul_events (c := z) le_rfl (by simp), events]
    exact le_of_eq (by push_cast; ring)
  have run := (((h.priced_laws (good_bitLaws supp) (ok := ⊤) (fun _ _ => trivial) (good_deaf (good_logged κ.law))
    (fun _ => keeps_deaf) mean 0 []).silence (good_logged κ.law)).mono time).to_drawn hP
  refine ⟨(run.tendsto_avg_halts (m := 0) price (by finiteness)).congr fun _ => by
    simp [OracleLaw.prob, OracleLaw.mean_eq_avg hP], fun n => OracleLaw.mean_le_avg.trans
      ((run.avg_cost_le price n).trans ?_)⟩
  exact_mod_cast hN

/-- Random bits cost events on words. -/
private theorem mean_flips {W n K : ℕ} (le : n ≤ K) {law : BitVec W → Set (PMF (BitVec W))} (f) :
    (flips n).wp ((bitLaws law).fn 1) 1 f ≤ Laws.fair.fn ((1 + K * 2 : ℝ≥0∞) • 1) n f := by
  refine wp_le_cost_add.trans (add_le_add ((wp_flips_le _ 1 1 n).trans ?_) ((wp_flips n f).trans (zero_add _).le))
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, one_add_one_eq_two]
  gcongr

/-- Closing of texts that toss coins and have polynomially many events on average. The program does not ask its
oracle. -/
theorem Feas.exists_tossing {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
    {t : ∀ i, Alg coinSig (β i)} (h : Feas (.given x) (fun _ => ⊤) t)
    (events : (Ctx.given x).Bdd fun i E => (t i).events .fair ≤ E) :
    ∃ᵈ (s : Tape.Source) (e : ℕ) (C : ℕ), ∀ i κ input, Gives κ input (x i) →
      Executes (oracleAndCoin (128 * (64 * κ) ^ e)) ⊤ [κ] input s.oracle ((t i).Shown .coin)
        (m := 128 * (64 * κ) ^ e) Says ∧
      ∀ K : AnswerLaw (128 * (64 * κ) ^ e), K.law.LasVegas s.oracle [κ] input ((64 * κ) ^ C : ℕ) := by
  let ι' := {p : ι × List Word // Gives p.2.length p.2 (x p.1)}
  let sz (p : ι') := p.1.2.length
  let Γ := fed sz 0 (·.1.2)
  have le : Γ.Le (.given x) (·.1.1.1) :=
    (poly_fed.fst.of_prefix fun p : Γ.ι => inputBits_length _ ▸ p.1.2.begins).le_given
  have small := small_fed (sz := sz) (L := 0) (input := (·.1.2)) .sz (.const 0)
  obtain ⟨E, hE, events⟩ := events
  obtain ⟨K, hK, asks⟩ := h.asks
  obtain ⟨Z, hZ, short⟩ := h.small
  obtain ⟨_, hZ', out⟩ := (hZ.le le).of_ext small
  obtain ⟨B, hB, few⟩ := (((PBd.const 1).add ((hK.le le).mul (.const 2))).mul (hE.le le)).of_ext small
  obtain ⟨e, wide⟩ := hZ'.exists_le_bits
  have words : PolyU Γ fun p => 2 * (64 * sz p.1) ^ e :=
    (Poly.un_const 2).un_mul ((poly_fed.fst.un_length.congr fun p => by simp [sz]).un_pow e)
  obtain ⟨s, z, hz, H⟩ := (((h.le le).subst (.flips_query (Γ := Γ) (W := fun p => 64 * (2 * (64 * sz p.1) ^ e))
    (allowed := fun _ => ⊤)) (fun _ _ _ _ _ => trivial)
    fun _ _ => by trivial).bind (k := fun _ y => .pure (true :: bitsOf y)) (.pure (.cons (.const true) Poly.var.bitsOf))
      ).exists_worths (t := fun p : ι' => ((t p.1.1).subst QL.flips).bind fun y => .pure (true :: bitsOf y))
      (w := fun p => 2 * (64 * sz p) ^ e) (allowed := fun _ => ⊤) .sz (.const 0)
      ((PBd.const 2).mul (((PBd.const 64).mul .sz).pow e)) words
  obtain ⟨C, slow⟩ :=
    (((hz.add (.const 11)).add .sz).add ((PBd.const 2).mul (hz.mul (hB.add (.const 1))))).exists_le_bits
  refine ⟨s, e, C, ?_⟩
  rintro i _ input ⟨rfl, given⟩
  let p : ι' := ⟨(i, input), rfl, given⟩
  have pos : 1 ≤ input.length := p.2.begins.pos
  obtain ⟨length, worths⟩ := H p
  rw [show 128 * (64 * input.length) ^ e = 64 * (2 * (64 * input.length) ^ e) by omega]
  refine ⟨Priced.executes fun T goal fair => ⟨⊤, (mul_zero (z p : ℝ≥0∞) ▸ worths 0).one.logging le_rfl
    (fun _ _ _ => trivial) fair fun l _ shown => ?_⟩, fun κ => (mul_one (z p : ℝ≥0∞) ▸ worths 1).one.lasVegas
      (s.classical_oracleWith .nil) (law := ⊤) (fun _ _ _ _ _ => trivial) (B := B p) ?_ ?_ fun _ _ => trivial⟩
  · obtain ⟨y, run, rfl⟩ := shown_map.1 shown
    have seen : (t i).Shown .coin l (some y) := run.of_subst_some (D := wordDisplay ⊤) (ans := ⊤) rfl
      (fun _ _ _ _ => trivial) fun q _ l a call => shown_flips (N := Display.plain.note)
        (call.mono (D := wordDisplay _) (fun _ _ _ => And.left) fun _ _ _ => id)
    have size : _ ≤ (64 * input.length) ^ e :=
      ((short i y (seen.out fun _ _ _ _ => trivial)).trans (out p _ rfl)).trans (wide p pos)
    exact le_zero_iff.1 ((said_le List.prefix_rfl).trans_eq
      (fine_eq_zero.2 ⟨seen, (bitSize_lt_two_mul size).trans_le (by omega)⟩))
  · refine le_trans ?_ (Nat.cast_le.2 (few p _ rfl))
    rw [Alg.events, wp_bind, wp_subst]
    refine (wp_le_mul (Laws.good _ _).top (τ := 1) (by simp) fun q o =>
      mean_flips (K := K i) (le_trans (by simp [InterfaceCode.q]) (asks i q o))).trans ?_
    push_cast
    exact mul_le_mul_right (events i) _
  · have := Prog.wt_le_succ (sz p)
    refine le_trans ?_ (slow p pos)
    simp only [List.map, List.sum_cons, List.sum_nil]
    change s.oracle.length + (Prog.wt (sz p) + 0) + _ ≤ z p + 11 + sz p + 2 * (z p * (B p + 1))
    omega

end QL
