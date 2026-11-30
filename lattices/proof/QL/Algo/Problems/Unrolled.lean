/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Problems.Det
public import QL.Text.Party.Unfold
public import QL.Text.Party.Near
import QL.Run.Party.Texts.Lines

/-! # Reductions with their loops unrolled

A reduction that ends whatever its oracle answers is a party; its calls and its probability of failure are those of the
algorithm. -/

public section

namespace QL

open Cryptography Process
open scoped ENNReal

namespace Alg.Unfolds

variable {S : Interface} {α : Type} {t : Alg S α} {u : Text S α}

/-- What unfolds for all answers unfolds for the answers in `ans`. -/
theorem anti (h : t.Unfolds ⊤ u) (ans : AllowedAnswers S) : t.Unfolds ans u := by
  induction h with
  | pure a => exact .pure a
  | ask x => exact .ask x
  | note v => exact .note v
  | bind _ _ first rest => exact .bind first fun a o => rest a (o.mono fun _ _ _ => trivial)
  | loop _ round => exact .loop round

/-- The party, followed by `k`, makes no more calls than the algorithm, if `k a` makes at most `f a` calls. -/
private theorem calls_bind (h : t.Unfolds ⊤ u) {β : Type} {k : α → Process S β} {f : α → ℝ≥0∞}
    (hk : ∀ a, t.Out ⊤ a → ∀ N : ℕ, f a ≤ N → (k a).Calls N) {N : ℕ} (le : t.wp ((Laws.on ⊤).fn 1) 0 f ≤ N) :
    (u.party.bind k).Calls N := by
  induction h generalizing N with
  | pure a => exact hk a rfl N le
  | note v => exact hk () rfl N le
  | ask q =>
    have rest a : 1 + f a ≤ N := (Laws.le_fn_on (ans := ⊤) (p := 1) trivial).trans le
    have pos : 1 ≤ N := by simpa [Laws.fn] using le_self_add.trans le
    refine ⟨pos, fun a => hk a trivial _ ?_⟩
    rw [ENNReal.natCast_sub, Nat.cast_one]
    exact ENNReal.le_sub_of_add_le_left ENNReal.one_ne_top (rest a)
  | bind _ _ first rest =>
    rw [party_bind, bind_assoc']
    exact first (fun a out N le => rest a out (fun b o => hk b ⟨a, out, o⟩) le) le
  | loop _ round =>
    exact round (fun a o => hk a (out_round.1 o)) (by rwa [wp_round (good_on ..), zero_add] at le)

end Alg.Unfolds

namespace Common

variable {I α : Type} {O : I → Type} {t : Alg (askSig I O) α} {u : Text (askSig I O) α}

theorem calls_party (h : t.Unfolds ⊤ u) {ok N} (le : Queries t ok N) : u.party.Calls N := by
  simpa using h.calls_bind (k := ret) (fun _ _ _ _ => trivial) le.calls_le

/-- A randomized oracle `K` fails with probability at most `ε` on each instance. -/
theorem Det.pr_party {B : Search I O} {m : ℕ} {P : α → Prop} (det : Det t B m P) (h : t.Unfolds ⊤ u)
    {K : ∀ q, PMF (Option (O q))} {ε : ℝ} (hε : 0 ≤ ε)
    (hK : ∀ q, B.IsInstance q → (K q).prob {o | ¬∃ y ∈ o, B.IsSolution q y} ≤ ε) :
    (u.party.call K).prob {a | ¬P a} ≤ m * ε := by
  classical
  have fail := det (askSig I O) (.one K) (Alg.ask (S := askSig I O)) (.ofReal ε) fun q inst =>
    Alg.prob_ask_le (S := askSig I O) fun _ (e : _ = K q) => (congrArg (PMF.prob · _) e).trans_le (hK q inst)
  rw [Alg.subst_ask, Alg.prob_def, ← h.tsum_call fun _ _ _ => trivial] at fail
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_of_eq_of_le ?_ (fail.trans_eq ?_))
  · rw [← mul_one (ENNReal.ofReal _), ← PMF.tsum_mul_indicator]
    exact tsum_congr fun a => by by_cases e : P a <;> simp [e]
  · rw [ENNReal.ofReal_mul m.cast_nonneg, ENNReal.ofReal_natCast]

end Common

end QL
