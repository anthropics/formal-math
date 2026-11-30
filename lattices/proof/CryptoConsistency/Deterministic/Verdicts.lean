/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Deterministic.Sure
public import CryptoConsistency.Hosting.Call
import CryptoConsistency.Deterministic.Clock
import CryptoConsistency.Hosting.Servers
import CryptoConsistency.Languages.Chance

/-! # Programs without names that put out the verdict, on either meter

All names of a sure program are answered by servers. One linking serves time and space; for space no bound on time is
used. -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog Hosting
open scoped PolyBd

variable {μ : Meter} {K : Language Bool} {c d : ℕ}

/-- A classical program without names puts out the verdict on each string, within a polynomial bound on the meter. On
other lists of words it is free. -/
@[expose] public def PutsVerdict (μ : Meter) (K : Language Bool) : Prop :=
  ∃ (P : Prog Empty Empty) (c : ℕ), P.Classical ∧ ∀ x : List Bool,
    P.Tracks μ noOracle 0 0 (.start [x.length] (inputWords x)) (.done (verdictBit K x)) Puts (poly c x.length)

namespace PutsVerdict

/-- A classical program halts with the verdict under answers that servers give. -/
public theorem of_served {Ω Ξ : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Ξ] [DecidableEq Ξ] {ar : ℕ → Arity Ω Ξ}
    {coin : Ω → Bool} (shape : ∀ n, Shaped (ar n) coin (poly d n)) {emb} (same : ∀ n, (ar n).emb = emb)
    {O : ∀ x : List Bool, Oracle (ar x.length)} (hO : ∀ x o t q, O x o t q = O x o [] q) {A : Ω → Prog Empty Empty}
    (clA : ∀ o, (A o).Classical) {B} (hB : PolyBd B)
    (serves : ∀ x o q l, ((ar x.length).inLen o = poly d x.length → l = toWords q) →
      (A o).Delivers μ noOracle (poly d x.length) l (.done (O x o [] q)) (B x.length))
    {G : Prog Ω Ξ} (cl : G.Classical)
    (h : ∀ x : List Bool, ∃ T R, ∀ r ∈ G.run (ar x.length) (O x) R [x.length] T (inputWords x) 1,
        r.halted ∧ μ.read ⟨r.cost, r.space⟩ ≤ poly c x.length ∧ r.out = verdictBit K x) : PutsVerdict μ K := by
  let X : Lengths := { width := .poly d, server := .poly d }
  obtain ⟨B', hB', linked⟩ := tracks_served X coin emb G Arity.empty.emb A (.poly c) hB
  obtain ⟨e, he⟩ := hB'.le_poly
  refine ⟨(served X coin emb G Arity.empty.emb A).assemble, e, classical_served cl clA, fun x => ?_⟩
  obtain ⟨T, R, h⟩ := h x
  have run := linked (b := 1) rfl (same _) shaped_empty (shape x.length) rfl
    (delivers_input (delivers_metered (T := T))) (serves x)
  rw [simulate_metered cl (hO x) h] at run
  exact run.mono_bound (he _)

/-- The coin alone is answered by the word 0. -/
public theorem of_wonAtZero : WonAtZero μ (decision K) → PutsVerdict μ K
  | ⟨_, c, cl, h⟩ => of_served (d := 0) (c := c) (fun _ => shaped_coin) (emb := Empty.elim) (fun _ => funext nofun)
    (O := fun x => ((decision K _).oracle ⟨x, rfl⟩).adjoin fun _ _ => 0) (fun | _, none, _, _ => rfl)
    (A := fun _ => zeroWord) (fun _ => rfl) (B := fun n => wt (poly 0 n) + 1) (by poly_bd)
    (fun | _, none, _, _, _ => delivers_zeroWord) cl fun x => (h _ ⟨x, rfl⟩).imp fun _ => .imp fun _ h r hr =>
      (h r hr).imp_right (.imp_right winScore_eq_one.1)

/-- In polynomial time this is P: the clock makes the program halt on all lists of words. -/
public theorem mem_P : PutsVerdict .steps K → K ∈ Machine.P
  | ⟨_, c, cl, h⟩ =>
    have ⟨_, hL, same⟩ := exists_clocked_language cl (.poly c)
    eq_of_verdictBit_eq (fun x => same x _ (h x)) ▸ hL

end PutsVerdict

end Crypto.Complexity
