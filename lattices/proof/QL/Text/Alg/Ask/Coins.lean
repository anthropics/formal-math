/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Asking
public import QL.Text.Alg.Law.Basic
public import QL.Text.Alg.Cost.Events
public import QL.Text.Alg.Semantics.Event

/-! # Interfaces with coins -/

public section

namespace QL.Common

open Alg

variable {S : Interface} {α I : Type} {O : I → Type}

/-- `tosses n` gives `n` bits by one call. -/
class HasCoins (S : Interface) extends Coins S where
  event : ∀ n, (tosses n).Event
  events : ∀ n (L : Laws S), (tosses n).events L ≤ 1

instance : HasCoins coinSig where
  event _ := trivial
  events _ _ := events_ask ..

instance : HasCoins (Ask I O) where
  event _ := trivial
  events _ _ := events_ask ..

/-- The coins are fair. -/
@[expose] def Fair [HasCoins S] (L : Laws S) : Prop := ∀ n, (tosses n).Dist L (.uniformOfFintype (Fin n → Bool))

theorem fair_coin : Fair Laws.fair := fun _ => .ask rfl

variable [HasCoins S] {t : Alg coinSig α} {L : Laws S} {ans : AllowedAnswers S}

theorem wp_coined (h : Fair L) (f) : t.coined.wp (L.fn 0) 0 f = t.wp (Laws.fair.fn 0) 0 f := by
  rw [Alg.coined, wp_subst]
  congr 1
  funext n f
  simp [h n f, Laws.fn, Laws.fair]

theorem _root_.QL.Alg.Law.coined {μ} (ht : t.Dist .fair μ) (h : Fair L) : t.coined.Dist L μ :=
  fun f => (wp_coined h f).trans (ht f)

theorem _root_.QL.Alg.Sure.coined {P} (ht : t.Sure ⊤ P) : t.coined.Sure ans P := .subst (fun _ _ _ => trivial) ht

theorem _root_.QL.Alg.Asks.coined {ok} (h : ∀ n, (tosses n).Asks ans ok) : t.coined.Asks ans ok :=
  .subst (ans := ⊤) (ok := ⊤) (fun _ _ _ => trivial) (fun _ _ => trivial) fun n _ => h n

end QL.Common
