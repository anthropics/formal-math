/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Value.Always
public import QL.Text.Alg.Value.Output
public import QL.Text.Alg.Value.NoCalls

/-! # Deterministic computations inside a text -/

public section

namespace QL

namespace Alg

variable {S : Interface} {α β : Type} {ans : AllowedAnswers S} {t : Alg noInterface α} {a : α}

@[simp] theorem out_compute : (compute t).Out ans a ↔ t.Out ⊤ a := out_subst.trans ⟨.mono nofun, .mono nofun⟩

theorem Sure.compute {P} (h : t.Sure ⊤ P) : (compute t).Sure ans P := fun a o => h a (out_compute.1 o)

/-- The text `u` is the text `t` without oracles, read among the oracles `S`. -/
theorem Asks.of_compute {u : Alg S α} {ok} (e : Alg.compute t = u) : u.Asks ans ok := e ▸ .none

@[inherit_doc Asks.of_compute]
theorem Sure.of_compute [Nonempty α] {u : Alg S α} (e : Alg.compute t = u) : u.Sure ans (· = t.val) :=
  e ▸ (sure_val t).compute

theorem Sure.compute_bind {k : α → Alg S β} {P : β → Prop} (sure : t.Sure ⊤ (· = a)) (h : (k a).Sure ans P) :
    ((Alg.compute t).bind k).Sure ans P :=
  fun y ⟨_, e, o⟩ => h y (sure _ (out_compute.1 e) ▸ o)

theorem Asks.compute_bind {k : α → Alg S β} {ok : S.Query → Prop} (sure : t.Sure ⊤ (· = a)) (h : (k a).Asks ans ok) :
    ((Alg.compute t).bind k).Asks ans ok :=
  .bind .none fun _ e => sure _ (out_compute.1 e) ▸ h

/-- A computation that halts. -/
theorem Out.computed (o : t.Out ⊤ a) : (compute t : Alg S α).Always a := o.always.subst

/-- A computation makes no call. -/
theorem wp_compute_zero {E : Fn S} : (compute t).wp E 0 0 = 0 :=
  (wp_subst ..).trans ((congrArg (t.wp · 0 0) (funext fun q : Empty => q.elim)).trans (wp_zero (L := .on ⊤)))

end Alg

end QL
