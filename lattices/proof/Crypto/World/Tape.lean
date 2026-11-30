/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.World.Payoff
public import Crypto.World.Table
public import Crypto.Machine.Adjoin

/-! # The coin tape sampled lazily -/

namespace Crypto

open ITree Quantum Crypto.Comp Prog

variable {Ω Ξ α τ : Type} {ar : Arity Ω Ξ}

/-- An oracle with a long enough tape of coins is simulated by a handler that draws afresh. -/
public theorem deferred_tape [DecidableEq Ω] {T w : ℕ} {O : Oracle ar} {R : QOracle ar}
    {G : Handler ar.withCoin.qsig world τ} (S : Transcript ar → τ → Prop) (own : G.own = 0)
    (fresh : ∀ q s, G.call .coin q s = (sample (uniform Word)).map (·, s))
    (call : ∀ o q t s, S t s → ∃ s', G.call (some o) q s = .done (O o t q, s') ∧ S (⟨o, q, O o t q⟩ :: t) s')
    (qcall : ∀ o s, G.qcall o s = (query (R o)).map fun _ => s)
    {t : Comp ar.withCoin.qsig α} (ht : Scoped w t) (hT : t.CallsWithin (fun _ => 1) T) {s : τ} (hs : S [] s)
    (silent : G.Silent := by exact fun _ _ => rfl) :
    Deferred table w (fun a _ b => a.1 = b.1 ∧ S a.2.base b.2) (fun _ => none)
      (fun c : Fin T → Word =>
        simulate (Oracle.handler (ar := ar.withCoin) (O.adjoin fun t _ => (freshAt c t).getD 0) R) w t [])
      (simulate G w t s) := by
  have := Deferred.simulate_coins (coin := (none : Option Ω)) (G := G) (H := fun c : Fin T → Word =>
      Oracle.handler (ar := ar.withCoin) (O.adjoin fun t _ => (freshAt c t).getD 0) R)
    (·.log.length) (fun t => S t.base)
    (fun _ => own.symm) (fun q tr s hS lt => ⟨fun x => (x, ⟨none, q, x⟩ :: tr), (·, s),
      fun c => by simp [Labeled.handler, Labeled.of, Oracle.adjoin, freshAt, lt], fresh .., fun x => ⟨rfl, hS, rfl⟩⟩)
    (fun o ho q tr s hS => ?_) (fun o tr s hS => ⟨(query (R o)).map fun _ => tr, fun _ => rfl, ?_⟩) ht hT (s := []) hs
    (by simp) ⟨fun _ _ _ => rfl, silent⟩
  · rwa [own] at this
  · obtain _ | o := o
    · exact absurd rfl ho
    obtain ⟨s', e, hS'⟩ := call o q tr.base s hS
    rw [e]
    exact ⟨.done (O o tr.base q, ⟨some o, q, O o tr.base q⟩ :: tr), fun _ => rfl, .done ⟨rfl, hS', rfl⟩⟩
  · rw [qcall, own]
    exact .map ((Comp.Coupled.refl (scoped_query (R o))).mono fun _ _ _ => ⟨hS, rfl⟩)

end Crypto
