/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Deterministic.Verdicts
import CryptoConsistency.Hosting.Servers
import CryptoConsistency.Oracle.OnSpelled

/-! # An oracle is replaced by a decider that never errs, in time or in space -/

namespace Crypto.Complexity.PutsVerdict

open ITree Prog Hosting Oracles
open scoped PolyBd

variable {μ : Meter} {K L : Language Bool} {d : ℕ}

/-- The decider answers the queries. -/
public theorem exists_server : PutsVerdict μ L → ∃ (A : Prog Empty Empty) (B : ℕ → ℕ), A.Classical ∧ PolyBd B ∧
    ∀ {w} (q : BitVec w), A.Delivers μ noOracle w (toWords q) (.done (verdictBit L (spelled q))) (B w)
  | ⟨A, c, cl, h⟩ =>
    have ⟨B, hB, answers⟩ := delivers_onSpelled shaped_empty A (.poly c)
    ⟨_, B, classical_onSpelled cl, hB, fun q =>
      answers q ((h (spelled q)).delivers.mono_bound (poly_mono c (length_spelled_le q)))⟩

/-- The coin is answered by the word 0, the oracle by the decider. -/
public theorem link (h : PutsVerdict μ L) : WonAtZero μ (decisionWith L d K) → PutsVerdict μ K
  | ⟨_, c, cl, wins⟩ => by
    obtain ⟨A, B, clA, hB, serves⟩ := h.exists_server
    have := hB.comp (.poly d)
    exact of_served (d := d) (c := c) (fun _ => shaped_guest) (emb := some) (fun _ => rfl)
      (O := fun _ => (member L).adjoin fun _ _ => 0) (fun | _, none, _, _ | _, some _, _, _ => rfl)
      (A := fun | none => zeroWord | some _ => A) (fun | none => rfl | some _ => clA)
      (B := fun n => wt (poly d n) + 1 + B (poly d n)) (by poly_bd) (fun
        | _, none, _, _, _ => delivers_zeroWord.mono_bound (Nat.le_add_right ..)
        | _, some _, q, _, e => e rfl ▸ (serves q).mono_bound (Nat.le_add_left ..)) cl
      fun x => (wins _ ⟨x, rfl⟩).imp fun _ => .imp fun _ h r hr => (h r hr).imp_right (.imp_right winScore_eq_one.1)

/-- A program without the coin, in terms of its runs under true answers. -/
public theorem link_runs (h : PutsVerdict μ L) {G : Prog Unit Unit} {c : ℕ} (cl : G.Classical)
    (runs : ∀ x : List Bool, ∃ T R, ∀ r ∈ G.run (askArity (poly d x.length)) (member L) R [x.length] T (inputWords x) 1,
      r.halted ∧ μ.read ⟨r.cost, r.space⟩ ≤ poly c x.length ∧ r.out = verdictBit K x) : PutsVerdict μ K :=
  have ⟨_, _, clA, hB, serves⟩ := h.exists_server
  of_served (d := d) (fun _ => shaped_ask) (emb := id) (fun _ => rfl) (O := fun _ => member L) (fun _ _ _ _ => rfl)
    (fun _ => clA) (hB.comp (.poly d)) (fun _ _ q _ e => e rfl ▸ serves q) cl runs

end Crypto.Complexity.PutsVerdict
