/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.World
import QL.Prob.Pmf.Uniform
public import PaperDetails.Common.Coins

/-! # A law of the answers as a mean over oracles -/

public section

namespace QL

open Crypto

/-- The coin alone. -/
@[expose] noncomputable def fairCoin : OracleLaw Arity.empty.withCoin := .withCoin fun _ => nofun

end QL

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Quantum ITree
open scoped ENNReal

variable {Ω β : Type} {ar : Arity Ω Empty}
  {K : OracleLaw ar} {t : Comp ar.qsig β} {x y : Transcript ar} {n : ℕ} {ψ : Ket n} {f : β → Transcript ar → ℝ≥0∞}

open Classical in
/-- Pay `f` if the exchanges are `y`. -/
@[expose] noncomputable def only (y : Transcript ar) (f : β → Transcript ar → ℝ≥0∞) (a : β) (x : Transcript ar) : ℝ≥0∞
    :=
  if x = y then f a x else 0

open Classical in
/-- The oracle that answers as in `y`. -/
private noncomputable def replay (y : Transcript ar) : Oracle ar := fun o x q =>
  if h : ∃ a, (⟨o, q, a⟩ :: x : Transcript ar) <:+ y then h.choose else 0

private theorem replay_eq {o q a} (h : (⟨o, q, a⟩ :: x : Transcript ar) <:+ y) : replay y o x q = a := by
  have ex : ∃ a, (⟨o, q, a⟩ :: x : Transcript ar) <:+ y := ⟨a, h⟩
  rw [replay, dite_eq_left ex]
  simpa using (List.suffix_of_suffix_length_le ex.choose_spec h (by simp)).eq_of_length (by simp)

variable {O : Oracle ar}

private theorem worth_only_eq_zero (h : ¬x <:+ y) : worth K t (only y f) x ψ = 0 := by
  induction t generalizing x n with
  | done => exact ite_eq_right fun e : x = y => h (e ▸ List.suffix_rfl)
  | ask e q k ih =>
    obtain ⟨o, rfl⟩ | ⟨-, ι, _, c, a, φ, -, -, eq⟩ := call_or_outcomes e q ⟨n, ψ⟩
    · rw [worth_call]
      exact Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ (ih a fun s => h ((List.suffix_cons ..).trans s))
    · exact (eq ..).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (ih _ h))

/-- Among all oracles the one that replays `y` gives the exchanges `y` their full weight. -/
private theorem worth_only_le_replay :
    worth (surely O) t (only y f) x ψ ≤ worth (surely (replay y)) t (only y f) x ψ := by
  induction t generalizing x n with
  | done => rfl
  | ask e q k ih =>
    obtain ⟨o, rfl⟩ | ⟨-, ι, _, c, a, φ, -, -, eq⟩ := call_or_outcomes e q ⟨n, ψ⟩
    · rw [worth_surely_call, worth_surely_call]
      by_cases agrees : (⟨o, q, O o x q⟩ :: x : Transcript ar) <:+ y
      · rw [replay_eq agrees]; exact ih _
      · exact (worth_only_eq_zero agrees).trans_le zero_le
    · simp only [worth, val, eq]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_right (ih _) _

private theorem tsum_replay :
    ∑' y, K.chance y * worth (surely (replay y)) t (only y f) x ψ = K.chance x * worth K t f x ψ := by
  induction t generalizing x n with
  | done a => rw [tsum_eq_single x fun y hy => by simp [only, hy.symm]]; simp [only]
  | ask e q k ih =>
    obtain ⟨o, rfl⟩ | ⟨-, ι, _, c, a, φ, -, -, eq⟩ := call_or_outcomes e q ⟨n, ψ⟩
    · have split (y) : worth (surely (replay y)) (.ask (.call o) q k) (only y f) x ψ =
          ∑ a, worth (surely (replay y)) (k a) (only y f) (⟨o, q, a⟩ :: x) ψ := by
        rw [worth_surely_call, Finset.sum_eq_single (replay y o x q) _ (by simp)]
        exact fun a _ ha => worth_only_eq_zero fun s => ha (replay_eq s).symm
      simp only [split, worth_call, Finset.mul_sum]
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      exact Finset.sum_congr rfl fun a _ => (ih a).trans (mul_assoc ..)
    · simp only [worth] at ih
      simp only [worth, val, eq, Finset.mul_sum, mul_left_comm _ (c _)]
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      simp only [ENNReal.tsum_mul_left, ih]

/-- The exchanges are drawn first, and the best oracle for them answers. -/
theorem tsum_chance_mul_iSup :
    ∑' y, K.chance y * ⨆ O, worth (surely O) t (only y f) [] ψ = worth K t f [] ψ := by
  have best (y) : ⨆ O, worth (surely O) t (only y f) [] ψ = worth (surely (replay y)) t (only y f) [] ψ :=
    (iSup_le fun _ => worth_only_le_replay).antisymm (le_iSup_of_le (replay y) le_rfl)
  simp only [best]
  exact tsum_replay.trans (one_mul _)

/-! ## The fair coin as a mean over tapes -/

private theorem worth_surely_congr {O' : Oracle ar} (h : ∀ y, x <:+ y → ∀ o q, O o y q = O' o y q) :
    worth (surely O) t f x ψ = worth (surely O') t f x ψ := by
  induction t generalizing x n with
  | done => rfl
  | ask e q k ih =>
    obtain ⟨o, rfl⟩ | ⟨-, ι, _, c, a, φ, -, -, eq⟩ := call_or_outcomes e q ⟨n, ψ⟩
    · rw [worth_surely_call, worth_surely_call, h x List.suffix_rfl]
      exact ih _ fun y s => h y ((List.suffix_cons ..).trans s)
    · simp only [worth] at ih
      simp only [worth, val, eq, ih _ h]

/-- The words of the coin may be drawn first, if there are enough of them. -/
theorem worth_fairCoin_eq_tsum {N b : ℕ} {t : Comp Arity.empty.withCoin.qsig β} {f} {x : Transcript _}
    (calls : t.CallsWithin (fun _ => 1) b) (room : x.log.length + b ≤ N) :
    worth fairCoin t f x ψ = ∑' c, uniformLaw (Fin N → Word) c * worth (surely (coinTape c)) t f x ψ := by
  induction t generalizing x n b with
  | done => exact (PMF.tsum_mul_const ..).symm
  | ask e q k ih =>
    obtain ⟨_ | ⟨⟨⟩⟩, rfl⟩ | ⟨-, ι, _, c, a, φ, -, -, eq⟩ := call_or_outcomes e q ⟨n, ψ⟩
    · obtain ⟨(one : 1 ≤ b), rest⟩ := calls
      let i : Fin N := ⟨x.log.length, by omega⟩
      have now (c : Fin N → Word) : coinTape c none x q = c i := by
        simp [coinTape, Oracle.adjoin, freshAt, i, i.2]
      have later (c : Fin N → Word) (a) :
          worth (surely (coinTape (Function.update c i a))) (k a) f (⟨none, q, a⟩ :: x) ψ =
            worth (surely (coinTape c)) (k a) f (⟨none, q, a⟩ :: x) ψ := by
        refine worth_surely_congr ?_
        rintro y s (_ | ⟨⟨⟩⟩) _
        have longer : (Transcript.log (⟨none, q, a⟩ :: x)).length ≤ (Transcript.log y).length :=
          (s.filterMap _).length_le
        simp only [coinTape, Oracle.adjoin, freshAt]
        split
        · rw [Function.update_of_ne fun e => Nat.ne_of_gt longer (congrArg Fin.val e)]
        · rfl
      rw [PMF.uniform_eq_bind_update i, PMF.tsum_bind_mul, worth_call, tsum_fintype]
      refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
      simp only [PMF.tsum_map_mul, worth_surely_call, now, Function.update_self, later]
      exact ih a (rest a) (show x.log.length + 1 + (b - 1) ≤ N by omega)
    · simp only [worth] at ih
      simp only [worth, val, eq, Finset.mul_sum, mul_left_comm _ (c _)]
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.tsum_mul_left, ← ih _ (calls.2 _) (room.trans' (by omega))]

end QL.Tape
