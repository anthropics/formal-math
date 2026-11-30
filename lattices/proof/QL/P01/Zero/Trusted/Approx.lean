/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Trusted.Finder
public import QL.P01.Exact.Certificates
import QL.Run.Texts.Records
import QL.P01.Exact.FindPoly
import QL.Num.Logs.Basic
import QL.Close.Letters.Shown
import QL.P01.RankTwo.Base

/-! # Theorem 14.1, Proposition 23.5 and Remark 24.10 on the trusted machine -/

public section

namespace QL.Part3

open Machine Approx ModuleLattices Real

/-- The size of an encoding of `β` bits is at most a power of `M ≥ β`. -/
theorem mul_sq_le {c β M : ℕ} (two : 2 ≤ β) (le : β ≤ M) : c * (β + 1) ^ 2 ≤ M ^ (c + 4) :=
  calc _ ≤ M ^ c * (M ^ 2) ^ 2 := Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by nlinarith) 2)
    _ = _ := by ring

/-- Theorem 14.1 on the trusted machine: ONE program executes `R`, whatever `c_s` is. -/
theorem exists_runsApprox (R : BinaryTree) :
    ∃ᵈ (F : Tape.Source) (d : ℕ × ℕ), ∀ cs a e, QL.TheoremR (2 * cs) Const.CR a e R →
      Approximator F.oracle cs Const.CR (constFor d.1 cs a (e.sum.1 + e.sum.2 + d.2) + Const.CR) := by
  obtain ⟨F, d, samples⟩ := exists_samples (x := fun x : Input => (x.U, x.η))
    (u := fun x : Input => approxN x.k x.δ x.U x.η) (R := R) Case.feas (fun _ _ _ => id) fun _ _ => le_rfl
  obtain ⟨c, written⟩ := BitsGe.le (α := fun p : ℕ × ℕ => LatData (EN p.1) (Fin p.2) × ℚ)
  refine ⟨F, (d, c + 4), fun cs a e costs k δ U η β h₁ h₃ h₄ short => ?_⟩
  intro m
  let x : Input := ⟨k, δ, U, η, Nat.one_le_two_pow, h₁, h₃, h₄⟩
  have le : mStarOver Const.CR k δ η ≤ m := mStarOver_mono h₃ h₄ (Nat.le_add_left ..)
  have bits_le : 2 ≤ β := x.two_le_bits.trans short
  have base : β ≤ m * β := Nat.le_mul_of_pos_left _ (mStarOver_pos h₃)
  have power {i j} (le : i ≤ j) : (m * β) ^ i ≤ (m * β) ^ j := Nat.pow_le_pow_right (by omega) le
  have size : leafCount (U, η) ≤ (m * β) ^ (c + 4) :=
    ((written (k, δ) _).trans (by gcongr)).trans (mul_sq_le bits_le base)
  obtain ⟨_, -, spaced⟩ := approxN_spaced (Γ := .of Unit) (U := fun _ => U) (η := fun _ => η) (.un_const _)
    (.const _) (.const _) (fun _ => .const _) (.un_const _) (.const _) (fun _ => x.ok) fun _ => le_rfl
  have within := (costs x β short).within (mStarOver_pos h₃) (by omega)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ le) _).trans (power (Nat.le_add_right _ (c + 4))))
    (size.trans (power (Nat.le_add_left ..))) (spaced ())
  exact (samples cs a _ _ (Nat.le_add_right _ Const.CR) x _ _ _ _ (by omega) within (approxN_sure U x.ok)).1.mono
    (fun _ => id) le le_rfl (by push_cast; rfl)

open _root_.QL.RankTwo (Query rankTwo Planes)

/-- The string of an input of the rank-two oracle is polynomial in its bit length in the sense of Definition C.2. -/
theorem exists_length_le : ∃ᵈ c : ℕ, ∀ k (q : Query (EN k)), (bitsOf q).length ≤ q.bits ^ c := by
  let Γ : Ctx := ⟨Σ k, Query (EN k), fun p => enc p.2, fun p => p.2.bits⟩
  have written : PBd Γ fun p => 2 * leafCount p.2 := (PBd.const 2).mul (Query.pbd_leafCount .sz)
  obtain ⟨c, le⟩ := written.exists_le_pow fun p => p.2.two_le_bits
  exact ⟨c, fun k q => (Nat.le_succ _).trans ((length_bitsOf q).trans_le (le ⟨k, q⟩))⟩

/-- The bounds of Proposition 23.5 (b) are powers of `2 N β`. -/
private theorem within_of_planes {cs a b s k β c : ℕ} {e : Expo ℕ} {R : BinaryTree} (h : Planes (2 * cs) a b s e R k)
    {q : Query (EN k)} (bits : q.bits ≤ β) (size : leafCount q ≤ β ^ c) : RunsWithin cs a (2 ^ k) ((2 * 2 ^ k) ^ b)
      ((2 * 2 ^ k * β) ^ (b + s + e.sum + c)) R (enc q) (rankTwo k q) := by
  have two := q.two_le_bits
  have le {i j : ℕ} (hij : i + j ≤ b + s + e.sum + c := by simp only [Expo.sum]; omega) :
      (2 * 2 ^ k) ^ i * β ^ j ≤ (2 * 2 ^ k * β) ^ (b + s + e.sum + c) := pow_mul_pow_le (by positivity) (by omega) hij
  have power {j} (hj : 0 + j ≤ b + s + e.sum + c := by simp only [Expo.sum]; omega) :=
    (one_mul (β ^ j)).ge.trans (le hj)
  obtain ⟨calls, steps⟩ := h.cost q β bits
  replace calls := calls.mono fun I fits => OnInstanceOf.mono le_rfl (le (i := b) (j := e.calls)) I fits.1
  obtain ⟨_, _, spaced⟩ := RankTwo.exists_spaced
  have space := (h.space q β bits).mono (le (i := s) (j := e.space))
  exact ⟨size.trans power,
    ⟨{ steps.mono (mul_le_mul_right (mod_cast power (j := e.steps)) _) with sure := fun _ _ => trivial },
      calls.mono OnInstanceOf.size_le, (h.size q β bits).mono fun _ out => out.trans (power (j := e.out)),
      space⟩, calls, SimY.notes space (spaced k q).of_top⟩

/-- `x ≤ 2^(3 log² x)` for `x ≥ 2`. -/
private theorem le_two_rpow_log_sq {x : ℝ} (two : 2 ≤ x) : x ≤ 2 ^ (3 * log x ^ 2) := by
  logs [log 2 ≤ log x, 1 ≤ log 2 * (3 * log x)]

/-- RankTwo_1 makes no call and few rounds, so that all its runs are short. -/
private theorem cost_base {F cs c β} {q : Query (EN 0)} {good D B T₀}
    (samples : Samples F cs q (rankTwo 0 q) good D B T₀)
    (paced : PacedBy F cs q (rankTwo 0 q) ((2 * 2 ^ 0 * β) ^ c)) (short : q.bits ≤ β) {O T r}
    (hr : r ∈ runsWith (ar := oracleAndCoin (64 * 1)) F [(wordsOf q).length] T (wordsOf q) O 0)
    (kept : Common.Letter.AnswersFit (samplers cs) (bitSize · ^ cs) r.side.base.log) : r.cost ≤ β ^ (2 * c + 3) := by
  have long : 2 ≤ β := q.two_le_bits.trans short
  obtain ⟨l, run, seen⟩ := samples.begun O T r hr ⟨_, kept.uniform⟩
  have silent : ((rankTwo 0 q).subst spoken).Asks ⊤ ⊥ := Alg.Asks.subst_asked (ans := ⊤) (fun _ _ _ _ => trivial)
    fun call asked => (RankTwo.base_asks q ⊥ call asked).elim
  have quiet : r.side = [] := List.reverse_eq_nil_iff.1 (seen.symm.trans (Common.Letter.among_of_silent silent run))
  have rounds : Alg.Spaced ⊤ Common.Proper (2 * β + 3) (rankTwo 0 q) :=
    .of_events ((RankTwo.base_rounds q short _).trans_eq (by push_cast; rfl))
  calc r.cost ≤ (2 * β + 3 + 1) * (2 * β) ^ c := by simpa [quiet] using paced.2 _ rounds T O r hr kept
    _ ≤ β ^ 3 * (β ^ 2) ^ c := by gcongr <;> nlinarith [Nat.pow_le_pow_left long 2]
    _ = β ^ (2 * c + 3) := by ring

/-- Proposition 23.5 on the trusted machine: ONE program executes `R`, whatever `c_s` is. -/
theorem exists_runsRankTwo (R : BinaryTree) :
    ∃ᵈ (F : Tape.Source) (d : ℕ × ℕ), ∀ cs a b s e, (∀ k, Planes (2 * cs) a b s e R k) →
      Answerer F.oracle cs (4 * constFor d.1 cs a (b + s + e.sum + d.2) + b) ∧
        AnswersAtOnce F.oracle cs (4 * constFor d.1 cs a (b + s + e.sum + d.2) + b) := by
  obtain ⟨F, d, samples⟩ := exists_samples (x := fun p : Σ k, Query (EN k) => p.2) (u := fun p => rankTwo p.1 p.2)
    (R := R) Case.feas (fun _ _ _ => id) fun _ _ => le_rfl
  obtain ⟨l, written⟩ := exists_length_le
  refine ⟨F, (d, l), fun cs a b s e planes => ?_⟩
  set c := constFor d cs a (b + s + e.sum + l)
  have runs k (q : Query (EN k)) β (short : q.bits ≤ β) := samples cs a _ c le_rfl ⟨k, q⟩ _ _ _
    (fun y => ∀ a₀ : ℚ, Const.Ca * Theta0 (2 ^ k) (2 ^ k) ^ 4 ≤ a₀ → q.Correct a₀ y)
    ((q.two_le_bits.trans short).trans (Nat.le_mul_of_pos_left _ (by positivity)))
    (within_of_planes (q := q) (planes k) short
      ((leafCount_le_length_bitsOf q).trans ((written k q).trans (Nat.pow_le_pow_left short l))))
    fun y out a₀ le => (planes k).defect.1 q a₀ (mod_cast le) y out
  refine ⟨fun k q β short => ?_, fun q β short O T r hr kept => ?_⟩
  swap
  · have large : 2 ≤ c := le_add_right (le_trans (by omega) (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_add_left 2 _) (Nat.le_add_left 2 _)) (Nat.le_add_left 1 _)))
    exact (cost_base (runs 0 q β short).1 (runs 0 q β short).2 short hr kept).trans
      (Nat.pow_le_pow_right (two_pos.trans_le (q.two_le_bits.trans short)) (by omega))
  have long : 2 ≤ β := q.two_le_bits.trans short
  have base : 2 ≤ 2 * 2 ^ k * β := long.trans (Nat.le_mul_of_pos_left _ (by positivity))
  refine (runs k q β short).1.mono (fun _ => id) (Nat.pow_le_pow_right (by positivity) (Nat.le_add_left ..))
    (Nat.pow_le_pow_right (by omega) (by omega)) ?_
  have two : (2 : ℝ) ≤ 2 * 2 ^ k := le_mul_of_one_le_right zero_le_two (one_le_pow₀ one_le_two)
  have one : (1 : ℝ) ≤ β := mod_cast (by omega : 1 ≤ β)
  have factor := le_two_rpow_log_sq two
  push_cast
  set L := log (2 * 2 ^ k : ℝ) ^ 2
  calc _ = 2 ^ (c * L) * (2 * 2 ^ k : ℝ) ^ c * β ^ c := by ring
    _ ≤ 2 ^ (c * L) * (2 ^ (3 * L) : ℝ) ^ c * β ^ (4 * c + b) := by
        gcongr
        omega
    _ ≤ _ := by logs

/-! ## Remark 24.10: Verify and Find over `𝓞_N` -/

private theorem isFiltration_iff {x : LatO} {Y} : IsFiltration x.U Y ↔ Y = x.terms := by
  have step S : IsStep x.U S ↔ S ∈ x.U.lat.termSpans := isStep_iff.trans LatData.mem_termSpans.symm
  refine ⟨?_, fun e => ⟨_, e, fun S => (step S).symm, LatData.pairwise_termSpans⟩⟩
  rintro ⟨Z, rfl, members, increasing⟩
  exact congrArg _ (LatData.eq_termSpans members increasing)

/-- The program `V` executes Verify over `𝓞_N`; the outputs of Find pass it, and certificates exist. -/
structure VerifiesOver (V : Crypto.Prog Empty Empty) (C : ℕ) : Prop where
  time : PolyTime V C
  verifies : ∀ (x : LatO) Y w,
    MapsBy V C (x.U, Y, w) (x.U.verify x.U.written Y w) ∧ (¬IsFiltration x.U Y → Maps V C (x.U, Y, w) false)
  certificate : ∀ (x : LatO) Y, IsFiltration x.U Y → ∃ w, IsWitness V C x.U Y w
  passes : ∀ x : LatO, (x.U.find x.U.written (approxN _ _)).Sure ⊤ fun o =>
    IsFiltration x.U o.1 ∧ IsWitness V C x.U o.1 o.2

open Classical in
/-- One program executes Verify over all rings `𝓞_N`. -/
theorem exists_verifiesOver : ∃ᵈ (V : Source) (C : ℕ), VerifiesOver V.plain C := by
  have h := Poly.given (x := fun p : LatO × List (List (List ℤ)) × List Bool => (p.1.U, p.2))
  have degree := h.fst.lat_degree fun p => p.1.pos
  have rank := (LatData.poly_T h.fst).enum_of_matrix
  obtain ⟨V, a, program⟩ := Feas.exists_fp (x := fun p : LatO × List (List (List ℤ)) × List Bool => (p.1.U, p.2))
    (f := fun p => decide (p.1.U.Verify p.1.U.written p.2.1 p.2.2))
    (t := fun p => p.1.U.verify p.1.U.written p.2.1 p.2.2)
    (.verify degree rank h.fst (by poly) (fun p => p.1.pos) h.snd.fst h.snd.snd) fun p => fun _ out =>
        Bool.eq_iff_iff.2 (((LatData.verify_abides _ _).sure _ out).trans decide_eq_true_iff.symm)
  obtain ⟨c, found⟩ := exists_find_over
  obtain ⟨d, exist⟩ := certificate_over
  obtain ⟨C, ha, hc, hd⟩ : ∃ᵈ C : ℕ, a ≤ C ∧ c ≤ C ∧ d ≤ C := ⟨max a (max c d), by omega⟩
  obtain ⟨computes, runs⟩ := program C ha
  have only (x : LatO) {Y w} (v : x.U.Verify x.U.written Y w) : IsFiltration x.U Y :=
    isFiltration_iff.2 (x.eq_of_verify v)
  have witness (x : LatO) {Y w e} (le : e ≤ C) (v : x.U.Verify x.U.written Y w)
      (short : leafCount w ≤ (2 * x.δ * 2 ^ x.k) ^ (e * x.δ ^ 2) * leafCount x.U ^ e) :
        IsWitness V.plain C x.U Y w := by
    have base : 0 < 2 * x.δ * 2 ^ x.k := Nat.mul_pos (Nat.mul_pos two_pos x.pos) (Nat.two_pow_pos _)
    have size : 0 < leafCount x.U := BinaryTree.size_pos _
    refine ⟨short.trans (Nat.mul_le_mul (Nat.pow_le_pow_right base (Nat.mul_le_mul_right _ le))
      (Nat.pow_le_pow_right size le)), ?_⟩
    exact decide_eq_true v ▸ computes.2 (x, Y, w)
  refine ⟨V, C, computes.1, fun x Y w => ⟨runs (x, Y, w), fun wrong => ?_⟩, fun x Y hY => ?_, fun x o out => ?_⟩
  · exact decide_eq_false (fun v => wrong (only x v)) ▸ computes.2 (x, Y, w)
  · obtain ⟨w, short, v⟩ := exist x _ le_rfl
    exact ⟨w, witness x hd (isFiltration_iff.1 hY ▸ v) short⟩
  · obtain ⟨short, v⟩ := found x _ le_rfl o out
    exact ⟨only x v, witness x hc v short⟩

/-- The program of `F` carries out Find over `𝓞_N`; every property of the outputs of Find holds of its outputs. -/
def FindsOver (F : Tape.Source) (cs C : ℕ) : Prop :=
  ∀ (x : LatO) β good, (x.U.find x.U.written (approxN _ _)).Sure ⊤ good → bits x.U ≤ β →
    let m := ModuleLattices.samplingRank C (2 ^ x.k) x.δ
    Samples F.oracle cs x.U (x.U.find x.U.written (approxN _ _)) good m ((m * β) ^ C)
      (2 ^ (C * log (2 * 2 ^ x.k) ^ 2) * (m * β) ^ C)

/-- ONE program executes Find over all rings `𝓞_N`, whatever `c_s` is. -/
theorem exists_findsOver (R : BinaryTree) : ∃ᵈ (F : Tape.Source) (d : ℕ × ℕ), ∀ cs A, FindOverCosts R (2 * cs) A →
    FindsOver F cs (constFor d.1 cs A (d.2 * (10 * A + 1)) + A) := by
  obtain ⟨F, d, samples⟩ := exists_samples (x := LatO.U) (u := fun x => x.U.find x.U.written (approxN _ _)) (R := R)
    Case.feas (fun _ _ _ => id) fun _ _ => le_rfl
  obtain ⟨c, written⟩ := BitsGe.le (α := fun p : ℕ × ℕ => LatData (EN p.1) (Fin p.2))
  refine ⟨F, (d, c + 5), fun cs A costs x β good sure short => ?_⟩
  intro m
  have pos : 0 < samplingRank A (2 ^ x.k) x.δ := mStar_pos Nat.one_le_two_pow
  have le : samplingRank A (2 ^ x.k) x.δ ≤ m := mStar_mono Nat.one_le_two_pow (Nat.le_add_left ..)
  have sum : (Expo.all (A, A)).sum.1 + (Expo.all (A, A)).sum.2 = 10 * A := by
    simp only [Expo.sum, Prod.fst_add, Prod.snd_add]
    omega
  have index : Nonempty (Fin x.δ) := ⟨⟨0, x.pos⟩⟩
  have long : 2 ≤ β := (add_le_add (BitsPos.pos x.U.ideal) (BitsPos.pos x.U.T)).trans short
  have base : β ≤ m * β := Nat.le_mul_of_pos_left _ (pos.trans_le le)
  have power {i j} (le : i ≤ j) : (m * β) ^ i ≤ (m * β) ^ j := Nat.pow_le_pow_right (by omega) le
  have size : leafCount x.U ≤ (m * β) ^ (c + 4) :=
    ((written (x.k, x.δ) _).trans (by gcongr)).trans (mul_sq_le long base)
  obtain ⟨_, -, spaced⟩ := LatData.find_spaced (Γ := .of Unit) (U := fun _ => x.U) (tr := fun _ => x.U.written)
    (.un_const _) (.const _) (.const _) (fun _ => .const _) (.fin (.un_const _)) fun _ => le_rfl
  have room : (samplingRank A (2 ^ x.k) x.δ * (m * β) ^ (c + 4)) ^ (10 * A) ≤ (m * β) ^ ((c + 5) * (10 * A + 1)) :=
    calc _ ≤ ((m * β) ^ (c + 5)) ^ (10 * A) := Nat.pow_le_pow_left ((Nat.mul_le_mul_right _
          (le.trans (Nat.le_mul_of_pos_right _ (by omega)))).trans_eq (pow_succ' ..).symm) _
      _ ≤ _ := (pow_mul ..).ge.trans (power (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  have within := (costs x _ size).within pos (Nat.pow_pos (by omega)) (by rwa [sum])
    (size.trans (power (j := (c + 5) * (10 * A + 1)) (by nlinarith))) (spaced ())
  exact (samples cs A _ _ (Nat.le_add_right _ A) x _ _ _ _ (by omega) within sure).1.mono (fun _ => id) le le_rfl
    (by push_cast; rfl)

/-- Remark 24.10 on the trusted machine. -/
theorem TheoremAOver.of {V C₀} {F : Tape.Source} {C : ℕ → ℕ} (hV : VerifiesOver V C₀)
    (hF : ∀ cs, FindsOver F cs (C cs)) : Part3.TheoremAOver V C₀ F.oracle C :=
  ⟨hV.time, fun k δ U Y w pos => hV.verifies ⟨k, δ, U, pos⟩ Y w, fun k δ U Y pos => hV.certificate ⟨k, δ, U, pos⟩ Y,
    fun cs k δ U β pos => hF cs ⟨k, δ, U, pos⟩ β _ (hV.passes ⟨k, δ, U, pos⟩), gaussianExists⟩

end QL.Part3
