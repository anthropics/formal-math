/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Hosted.Basic

/-! # A text with further records -/

public section

open scoped ENNReal

namespace QL.Alg

variable {α : Type} {S : Interface}

/-- `u` is `t` with further records, up to the laws of `bind`. -/
inductive Glossed : Alg S α → Alg S α → Prop
  | refl {t} : Glossed t t
  | note {v u t} : Glossed u t → Glossed ((note v).bind fun _ => u) t
  | bind {β : Type} {t : Alg S β} {k k'} : (∀ a, Glossed (k a) (k' a)) → Glossed (t.bind k) (t.bind k')
  | pure {β : Type} {a : β} {k t} : Glossed (k a) t → Glossed ((Alg.pure a).bind k) t
  | assoc {β γ : Type} {u : Alg S β} {k : β → Alg S γ} {k' t} :
      Glossed (u.bind fun a => (k a).bind k') t → Glossed ((u.bind k).bind k') t

namespace Glossed

variable {u t : Alg S α}

theorem wp (h : Glossed u t) {V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] (E : Fn S V) (τ f) :
    u.wp E τ f = t.wp E τ f := by
  induction h with
  | refl => rfl
  | note _ ih | pure _ ih | assoc _ ih => exact ih
  | bind _ ih => exact congrArg _ (funext ih)

theorem out (h : Glossed u t) {ans a} (o : u.Out ans a) : t.Out ans a :=
  Sure.of_wp_le (fun _ => id) (fun f => (h.wp _ _ f).le) a o

end Glossed

end QL.Alg
