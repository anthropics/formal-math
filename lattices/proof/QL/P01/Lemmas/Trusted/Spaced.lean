/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.AppendixD.Spaced
public import QL.P01.Zero.Trusted.Finder
import QL.P01.Claims.Programs.Basic
import QL.Close.Letters.Shown

/-! # Lemma D.5 on the trusted machine -/

namespace QL.ModuleLattices

open Alg Real

/-- The rounds of Find for each call, in the printed form. -/
private theorem exists_rounds :
    ∃ b : ℕ, ∀ (Λ : ModuleLattice) (w : ℕ), samplingRank 1 Λ.n Λ.k * leafCount Λ.data ≤ w →
    ∃ R : ℕ, Spaced ⊤ Common.Proper R Λ.find ∧ (R + 1 : ℝ) ≤ 2 ^ (b * log (2 * Λ.n) ^ 2) * w ^ b := by
  let m (n k : ℕ) := samplingRank 1 n k
  have pos (x : ModLat) : 0 < m x.1.n x.1.k := mStar_pos x.one_le_n
  have two_le (n : ℕ) : 2 ^ 1 ≤ quasi n := Nat.pow_le_pow_right two_pos (Nat.one_le_pow _ _ n.size.succ_pos)
  have size : PBd (modLats fun n k => quasi n * m n k) fun x => quasi x.1.n * m x.1.n x.1.k := pbd_modLats
  obtain ⟨⟨R, hR, spaced⟩, -⟩ := findQuery_spaced (Γ := modLats fun n k => quasi n * m n k) (·.2.1) (·.2.2)
    poly_modLats
    (((size.of_le fun x => Nat.le_mul_of_pos_left _ (two_pos.trans_le (two_le _))).pow Const.CA).of_le fun x => by
      simp only [m, samplingRank, one_mul, mul_pow, ← pow_mul, mul_comm Const.CA, le_refl])
    (fun a => (size.of_le fun x => Nat.le_mul_of_pos_right _ (pos x)).pow a) 0
  obtain ⟨c, le⟩ := (hR.add (.const 1)).exists_mul_pow (s := 1) one_pos fun x =>
    (two_le _).trans (Nat.le_mul_of_pos_right _ (pos x) |>.trans (Nat.le_mul_of_pos_right _ (BinaryTree.size_pos _)))
  refine ⟨9 * c, fun Λ w large => ?_⟩
  let x : ModLat := ⟨Λ.query, Λ.valid, Λ.one_le_k⟩
  obtain ⟨l, degree⟩ := Λ.pow_two
  have told : 1 ≤ w := (Nat.mul_pos (Λ.query_k ▸ pos x :) (BinaryTree.size_pos _)).trans_le large
  have factor : quasi Λ.n ≤ (2 ^ (l + 1) ^ 2) ^ 4 := by
    rw [degree, quasi, Nat.size_pow, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by nlinarith [l.zero_le])
  have rounds : R x + 1 ≤ (2 ^ (l + 1) ^ 2 * 1 * w) ^ (4 * c) :=
    calc R x + 1 ≤ (quasi Λ.n * (samplingRank 1 Λ.n Λ.k * leafCount Λ.data)) ^ c := by
          rw [← mul_assoc, ← Λ.query_k, ← Λ.leafCount_query]
          exact le x
      _ ≤ ((2 ^ (l + 1) ^ 2) ^ 4 * w ^ 4) ^ c := by
          gcongr
          exact large.trans (Nat.le_self_pow (by decide) w)
      _ = _ := by rw [mul_one, ← mul_pow, ← pow_mul]
  have printed := quasi_mul_pow_le (a := l) (d := 4 * c) (C := (9 * c : ℕ)) (le_refl 1) (show 1 ≤ 1 * w by omega)
    (mod_cast by omega)
  rw [Nat.cast_one, one_mul (w : ℝ), rpow_natCast, ← degree] at printed
  exact ⟨R x, (spaced x).bind_pure, le_trans (mod_cast rounds) printed⟩

/-- The calls and rounds up to `I` calls, whatever the answers are. -/
private theorem expected_budget_le {α : Type} {t : Alg SamplingAndCoins α} {R : ℕ} (spaced : Spaced ⊤ Common.Proper R t)
    (I : ℕ) :
    (t.budget I).expected (fun _ => .univ) 0 ≤ (2 * R * (I + 1) : ℕ) := by
  have laws : (fun _ => Set.univ) = Laws.on (S := SamplingAndCoins) ⊤ :=
    funext fun _ => (Set.eq_univ_of_forall fun _ _ _ => trivial).symm
  have total : ((Laws.on (S := SamplingAndCoins) ⊤).fn 1).restrict (fun q => (Laws.on ⊤ q).Nonempty) =
      (Laws.on ⊤).fn 1 := by
    funext q f
    have : (Laws.on (S := SamplingAndCoins) ⊤ q).Nonempty := by
      obtain _ | _ := q
      exacts [⟨.pure fun _ => 0, fun _ _ => trivial⟩, ⟨.pure fun _ => false, fun _ _ => trivial⟩]
    simp [Fn.restrict, this]
  rw [laws, expected_eq_wp, total]
  exact spaced.count_all.events_budget I

/-! ## The exchanges of a run, grouped by the calls of a text -/

section
open Crypto Machine Common Letter

variable {cs : ℕ} {α : Type} {t : Alg SamplingAndCoins α}

/-- The events of an execution are grouped by its calls. -/
private theorem exists_grouped {l o} (run : t.Shown spokenDisplay l o) :
    ∃ calls, t.Shown spokenDisplay.grouped calls o ∧ among l = among calls.flatten := by
  refine run.exists_rel (R := fun l calls => among l = among calls.flatten) (ans := ⊤)
    (D' := spokenDisplay.grouped) (fun _ _ _ _ => trivial) rfl (fun first rest => ?_)
    (fun q _ l o call => ⟨[l], .inr ⟨l, rfl, call⟩, by simp⟩) fun v l o note => ⟨[], rfl, among_note note⟩
  rw [List.flatten_append, among, among, exchanges_seen_append, exchanges_seen_append]
  exact congrArg₂ _ first rest

/-- A call shows at most `b + b^(c_s) + 1` exchanges if instances have at most `b` bits and at most `b` random bits are
asked for at a time. -/
private theorem shown_call {b : ℕ} {q μ l o} (short : Sum.elim (bitSize · ≤ b) (· ≤ b) q)
    (clean : pending (heard μ) = ([], [])) (kept : AnswersFit (samplers cs) (bitSize · ^ cs) (heard (μ ++ l)))
    (call : spokenDisplay.call q l o) : (among l).length ≤ b + b ^ cs + 1 ∧
      ∀ a ∈ o, ((IsBrief cs).add ⊤ : AllowedAnswers SamplingAndCoins) q a ∧ pending (heard (μ ++ l)) = ([], []) := by
  obtain I | n := q
  · have few : bitSize I + bitSize I ^ cs + 1 ≤ b + b ^ cs + 1 :=
      Nat.succ_le_succ (Nat.add_le_add short (Nat.pow_le_pow_left short cs))
    obtain ⟨run, rfl⟩ | ⟨l, y, _, run, ⟨rfl, value⟩, rfl⟩ := call
    · exact ⟨(shown_chat (q := .inr I) clean kept run).1.trans few, nofun⟩
    rw [List.append_nil] at kept ⊢
    obtain ⟨length, after⟩ := shown_chat (q := .inr I) clean kept run
    obtain ⟨ended, _, ⟨ν, brief, rfl⟩, possible⟩ := after y rfl
    obtain ⟨z, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 possible
    exact ⟨length.trans few, fun a ha => ⟨value a ha ▸ brief z drawn, ended⟩⟩
  · obtain ⟨length, after⟩ := shown_chat (q := .inl n) clean kept call
    exact ⟨length.trans (le_trans short (by omega)), fun a ha => ⟨trivial, (after a ha).1⟩⟩

/-- So the calls of an execution show at most so many exchanges each. -/
private theorem length_le_of_grouped {b : ℕ} (short : t.Asks ((IsBrief cs).add ⊤) (Sum.elim (bitSize · ≤ b) (· ≤ b)))
    {calls o} (run : t.Shown spokenDisplay.grouped calls o)
    (kept : AnswersFit (samplers cs) (bitSize · ^ cs) (heard calls.flatten)) :
    (among calls.flatten).length ≤ calls.length * (b + b ^ cs + 1) := by
  have each : ∀ es ∈ calls, (among es).length ≤ b + b ^ cs + 1 := by
    refine (run.handed (ans := (IsBrief cs).add ⊤) (J := fun μ => pending (heard μ.flatten) = ([], []))
      (good := fun μ => AnswersFit (samplers cs) (bitSize · ^ cs) (heard μ.flatten)) (μ := [])
      (fun _ _ kept => AnswersFit.before (List.flatten_append ▸ kept)) ?_ ?_ rfl kept).1
    · rintro q asked μ _ o clean kept (⟨rfl, rfl⟩ | ⟨es, rfl, call⟩)
      · exact ⟨nofun, nofun⟩
      rw [List.flatten_append, List.flatten_singleton] at kept ⊢
      exact (shown_call (short q asked) clean kept call).imp_left List.forall_mem_singleton.2
    · rintro v μ _ o clean rfl
      exact ⟨nofun, by rwa [List.append_nil]⟩
  clear kept run
  induction calls with
  | nil => exact Nat.zero_le _
  | cons es calls ih =>
    rw [List.flatten_cons, among, exchanges_seen_append, List.length_append, List.length_cons, add_one_mul calls.length,
      add_comm]
    exact add_le_add (ih fun _ h => each _ (.tail _ h)) (each _ List.mem_cons_self)

end

/-- The exchanges of a call, with a factor for the steps of an exchange, are at most a power of `M = m_* β`. -/
private theorem exchanges_le_pow {M C cs : ℕ} (two : 2 ≤ M) :
    (M ^ C + (M ^ C) ^ cs + 1) * M ^ C ≤ M ^ (C * (cs + 2) + 2) :=
  have one : 1 ≤ M ^ C := Nat.pow_pos (by omega)
  calc _ ≤ 4 * (M ^ C) ^ (cs + 1) * M ^ C := by
        have first : M ^ C ≤ (M ^ C) ^ (cs + 1) := Nat.le_self_pow cs.succ_ne_zero _
        have second : (M ^ C) ^ cs ≤ (M ^ C) ^ (cs + 1) := Nat.pow_le_pow_right one cs.le_succ
        exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ M ^ 2 * (M ^ C) ^ (cs + 1) * M ^ C := by gcongr; nlinarith
    _ = _ := by ring

/-- Lemma D.5, of a program that executes Find with few steps for each round. -/
public theorem stepsBetweenCalls {V F} {C₀ : ℕ} {C : ℕ → ℕ} (thmA : TheoremA V C₀ F C)
    (paced : ∀ cs, FinderPaced F cs (C cs)) : StepsBetweenCalls V C₀ F := by
  obtain ⟨b, rounds⟩ := exists_rounds
  have larger cs : C cs ≤ C cs * (cs + 2) + 2 + b := by nlinarith [Nat.zero_le (C cs * cs)]
  refine ⟨fun cs => C cs * (cs + 2) + 2 + b, thmA.mono le_rfl larger, fun cs Λ β short => ?_⟩
  beta_reduce
  intro N
  set M := samplingRank (C cs * (cs + 2) + 2 + b) Λ.n Λ.k * β
  set B := (samplingRank (C cs) Λ.n Λ.k * β) ^ C cs
  have star {C C' : ℕ} (le : C ≤ C') : samplingRank C Λ.n Λ.k ≤ samplingRank C' Λ.n Λ.k :=
    mStar_mono Λ.one_le_n le
  have two : 2 ≤ M := (two_le_bitSize.trans short).trans (Nat.le_mul_of_pos_left _ (mStar_pos Λ.one_le_n))
  have bits : B ≤ M ^ C cs := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (star (larger cs))) _
  obtain ⟨coins, steps⟩ := paced cs Λ β short
  obtain ⟨R, spaced, few⟩ := rounds Λ M (Nat.mul_le_mul (star (by omega)) ((leafCount_le_length_bitsOf _).trans short))
  have room : ((R + 1) * M ^ (C cs * (cs + 2) + 2) : ℝ) ≤ N :=
    calc _ ≤ (2 ^ (b * log (2 * Λ.n) ^ 2) * M ^ b * M ^ (C cs * (cs + 2) + 2) : ℝ) := by gcongr
      _ = 2 ^ (b * log (2 * Λ.n) ^ 2) * M ^ (C cs * (cs + 2) + 2 + b) := by ring
      _ ≤ _ := by
          simp only [N, M, Nat.cast_mul (samplingRank ..)]
          gcongr
          exacts [one_le_two, Nat.le_add_left ..]
  have samples := thmA.finder cs Λ β short
  refine ⟨fun O T r hr kept => ⟨?_, ?_⟩, fun I => ?_⟩
  · obtain ⟨l, run, seen⟩ := samples.begun O T r hr ⟨_, kept.uniform⟩
    obtain ⟨calls, run, same⟩ := exists_grouped (t := Λ.find) (by rwa [subst_subst, shown_subst] at run)
    exact ⟨_, calls, _, run, rfl, same.symm.trans seen⟩
  · rintro _ ⟨calls, o, run, rfl, seen⟩
    have lengths : Λ.find.Asks ((IsBrief cs).add ⊤) (Sum.elim (bitSize · ≤ M ^ C cs) (· ≤ M ^ C cs)) := by
      rintro (I | n) asked
      exacts [(samples.calls _ asked).2.2.2.trans bits, le_trans (coins _ asked) bits]
    have count := length_le_of_grouped lengths run
      (by rwa [Common.Letter.heard, Common.Letter.among, seen, List.reverse_reverse])
    rw [Common.Letter.among, seen, List.length_reverse] at count
    have cost : r.cost ≤ (calls.length + 1) * ((R + 1) * M ^ (C cs * (cs + 2) + 2)) :=
      calc r.cost ≤ (r.side.length + 1) * ((R + 1) * B) := steps R spaced T O r hr kept
        _ ≤ (calls.length + 1) * (M ^ C cs + (M ^ C cs) ^ cs + 1) * ((R + 1) * M ^ C cs) :=
            Nat.mul_le_mul (by rw [add_mul _ 1]; omega) (Nat.mul_le_mul_left _ bits)
        _ = (calls.length + 1) * ((R + 1) * ((M ^ C cs + (M ^ C cs) ^ cs + 1) * M ^ C cs)) := by ring
        _ ≤ _ := by gcongr; exact exchanges_le_pow two
    exact le_trans (mod_cast cost) (mul_le_mul_of_nonneg_left room (by positivity))
  · have twice : (2 * R : ℝ) ≤ (R + 1) * M ^ (C cs * (cs + 2) + 2) := by
      rw [mul_comm]
      exact mul_le_mul (by linarith) (mod_cast two.trans (Nat.le_self_pow (by omega) M)) zero_le_two (by positivity)
    refine (expected_budget_le spaced I).trans ((ENNReal.ofReal_natCast _).ge.trans (ENNReal.ofReal_le_ofReal ?_))
    rw [mul_comm]
    push_cast
    exact mul_le_mul_of_nonneg_left (twice.trans room) (by positivity)

end QL.ModuleLattices
