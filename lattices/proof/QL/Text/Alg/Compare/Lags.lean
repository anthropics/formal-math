/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Compare.Alike

/-! # Texts that differ in the number of rounds only -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β σ : Type} {ans : AllowedAnswers S} {u t : Alg S α}

/-- `u` is `t` with more rounds. -/
structure Lags (ans : AllowedAnswers S) (u t : Alg S α) : Prop where
  mimics : Mimics ans u t
  more : ∀ (E : Fn S) x f, E.Good ans → t.wp E x f ≤ u.wp E x f

namespace Lags

theorem refl : Lags ans t t := ⟨.refl, fun _ _ _ _ => le_rfl⟩

theorem bind {k k' : α → Alg S β} (h : ∀ a, t.Out ans a → Lags ans (k a) (k' a)) : Lags ans (t.bind k) (t.bind k') :=
  ⟨Alike.refl.bind fun a o => (h a o).mimics, fun E x f hE => wp_mono hE fun a o => (h a o).more E x f hE⟩

theorem same {u' : Alg S α} (h : Lags ans u t) (e : Same ans u' u) : Lags ans u' t :=
  ⟨(e 0).trans h.mimics, fun E x f hE => (h.more E x f hE).trans_eq (e.wp hE x f).symm⟩

/-- The first round of a loop. -/
theorem loop {b : σ → Alg S (σ ⊕ α)} {s : σ} (h : Lags ans ((b s).bind (Sum.elim (.loop b) .pure)) t) :
    Lags ans (.loop b s) t :=
  ⟨.trans (fun _ _ _ _ m hE => congrFun ((wp_round hE).trans (Payoff.zero_add _)) m) h.mimics,
    fun E x f hE => (h.more E x f hE).trans (le_add_self.trans (wp_round hE).ge)⟩

end Lags

end QL.Alg
