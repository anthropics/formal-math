/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.TwoOracles
import QL.Papers.P01.FollowApprox
import QL.Papers.P01.FollowMachine
public import QL.P01.Lemmas.Trusted.Machine.Room
import QL.P01.Boot.Params

/-! # Theorem 17.16 in the words of `PaperDetails` -/

public section

namespace QL.P01

open Real Alg Common ModuleLattices Part3 Approx _root_.QL.RankTwo

/-- The bound (16.4), for every allowed number `M`. -/
private theorem log_columns_le {k δ M : ℕ} {η : ℚ} (ok : ParOk (2 ^ k, δ, η))
    (near : Near M (exp (Const.CM * Boot.bigL (2 ^ k) δ η))) : log (16 * (δ ^ 2 / 4) * M : ℕ) ≤
      (Const.CM + 3) * (log (2 * (2 ^ k : ℕ)) + δ ^ 2 + log (1 / η)) :=
  have four : 4 ≤ 16 * tau δ * M := by nlinarith [tau_pos ok.2.1, show 0 < M from mod_cast near.pos]
  (Const.setting ok.1 ok.2.1 ok.cast_pos ok.cast_le_one (near_mcOf ok) near (near_thetaOf ok.1 ok.2.1 four)).log_D_le

theorem theorem_17_16_of {F C} (h : BitsAndSteps F Const.CR C) : Theorem_17_16 := by
  obtain ⟨_, relaxes⟩ := Approx.relaxation
  obtain ⟨_, _, rooms⟩ := exists_rooms_approx
  obtain ⟨C₁, outer⟩ := approx_outer
  refine ⟨F, Const.CR + (Const.CM + 3 + C₁), fun k => MOf (2 ^ k), fun k => mcOf (2 ^ k),
    fun k δ D => thetaOf (2 ^ k) δ D, fun k => a0 (2 ^ k), weight,
    fun c => ⟨2 * C c, forCosineFields_of fun k δ η two pos le => ?_⟩⟩
  intro n₀
  have ok : ParOk (2 ^ k, δ, η) := ⟨Nat.one_le_two_pow, two, pos, le⟩
  have scale : roundingFactor (2 ^ k) = Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) := by
    simp [roundingFactor, Theta0, sq, mul_assoc]
  refine ⟨isAllowed_numbersOf ok, fun n allowed => ?_, fun x U β given short => ?_⟩
  · have : (0 : ℝ) ≤ log (2 * 2 ^ k) ∧ (0 : ℝ) ≤ log (1 / η) :=
      ⟨log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ one_le_two)),
        log_nonneg (one_le_one_div (mod_cast pos) (mod_cast le))⟩
    refine (log_columns_le ok ((isAllowed_iff ok).1 allowed).columns).trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [Const.CR.cast_nonneg (α := ℝ), C₁.cast_nonneg (α := ℝ)])
      (by linarith [sq_nonneg (δ : ℝ)])
  intro good
  obtain ⟨D, rfl, codes⟩ := given.exists_codes
  obtain ⟨-, string, rows⟩ := id codes
  have fine (o : Output D) (h : Part3.Approximates Const.CR D η o ∧
      log o.a ≤ 2 * D.lat.polygonOf (D.lat.satSet o.𝒲) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * δ ^ 2) :
      good (writtenOutput o) := by
    refine ⟨_, (h.1.mono pos le (Nat.le_add_right ..)).written rows, ?_⟩
    rw [polygonOf_chain o h.1.chain.1 h.1.chain.2.1, scale]
    simpa [writtenOutput, theta0, Const.values.2.1] using h.2
  have long : 2 ≤ β := two_le_bitSize.trans short
  refine ⟨fun n allowed l o run => ?_, ?_⟩
  · replace allowed := (isAllowed_iff ok).1 allowed
    refine ⟨fun output mem => ?_, (outer codes allowed .called β short l o run).trans ?_,
      approx_found codes allowed .called run⟩
    · obtain ⟨o', rfl, h⟩ := (approx_keeps codes allowed (fine := ⊤) (fun _ _ _ _ => by simp) (fun _ _ _ _ => by simp)
        trivial trivial trivial trivial l o run).2 output mem
      exact fine o' h
    · have : (1 : ℝ) ≤ 2 * β / η := (one_le_div (mod_cast pos)).2 (mod_cast le.trans (mod_cast by omega))
      gcongr
      exacts [log_nonneg this, by omega]
  intro X
  have input : enc (D, η) = enc (x, η) := congrArg (BinaryTree.cons · _) string
  have written : 2 * leafCount (D, η) ≤ β + 1 := by
    rw [← length_bitsOf, bitsOf, input]
    exact Nat.succ_le_succ short
  have run := (h.1 c).2 k δ D η (2 * β) two pos le ((BitsLe.le _).trans (by omega))
  obtain ⟨u, room, steps, -⟩ := run.steps
  obtain ⟨w, -, ⟨-, -, brief⟩, -⟩ := rooms k δ D η _ two pos le le_rfl
  have large : 2 ≤ X := long.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have power : (2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ δ ^ 2 * (2 * β)) ^ C c ≤ X ^ (2 * C c) :=
    (Nat.pow_le_pow_left (((mul_left_comm ..).trans_le (Nat.mul_le_mul_right X large)).trans_eq (sq X).symm) _).trans_eq
      (pow_mul ..).symm
  have time : ((2 ^ k * (2 * DOf (2 ^ k) δ η + 1) ^ δ ^ 2 * (2 * β)) ^ C c : ℕ) ≤ ENNReal.ofReal (X ^ (2 * C c)) := by
    rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
    exact_mod_cast power
  have output o (out : (Approx.approx D η).Out ⊤ o) : ∃ o', enc o' = enc o ∧ good o' :=
    ⟨_, enc_writtenOutput o, fine o ((relaxes k δ D η ok).1 o out)⟩
  refine ⟨run.carriesOut input brief fun V sees =>
      (approx_refines codes ok sees).imp fun o _ e => e ▸ enc_writtenOutput o,
    withTwoOracles_of_solves (ok := ⊤) room exists_correct (.recode ?_ input output) (.recode ?_ input output)
      fun _ _ => trivial⟩
  · refine .of_text run.classical run.executes run.begun (Asks.subst_asked (ans := ⊤) (fun _ _ _ _ => trivial) ?_)
      (Sure.subst_asked (fun _ => id) fun _ _ _ _ => trivial) (fun K speaks kept => (steps K speaks kept).mono time)
      brief
    rintro ((I | n) | q) asked
    exacts [.bind (.ask (run.instances _ asked)) fun _ _ => .pure, .ask trivial, .bind (.ask trivial) fun _ _ => .pure]
  · exact run.solves_correct (fun _ => id) brief (fun K speaks kept => (steps K speaks kept).mono time) power power

end QL.P01
