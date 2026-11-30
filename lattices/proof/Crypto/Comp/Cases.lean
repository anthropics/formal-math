/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Scope

/-! # Induction on classical computations without coherent names -/

namespace Crypto.Comp.Classical

open ITree

variable {Ω : Type} {α : Type _} {Θ : QSig Ω Empty}

/-- A classical computation ends, breaks off, or calls a name. -/
@[elab_as_elim] public theorem effect_induction {motive : (t : Comp Θ α) → t.Classical → Prop}
    (done : ∀ a, motive (.done a) trivial)
    (abort : ∀ q k, motive (.ask .abort q k) trivial)
    (call : ∀ o q (k : _ → Comp Θ α) (h : ∀ a, (k a).Classical), (∀ a, motive (k a) (h a)) →
      motive (.ask (.call o) q k) h)
    (t : Comp Θ α) (h : t.Classical) : motive t h := by
  induction t with
  | done a => exact done a
  | ask e q k ih =>
    cases e
    case call o => exact call o q k h fun a => ih a (h a)
    case idle o => exact o.elim
    case abort => exact abort q k
    all_goals exact h.elim

/-- The same, for a property of the computation alone. -/
@[elab_as_elim] public theorem induction {motive : Comp Θ α → Prop} {t : Comp Θ α} (h : t.Classical)
    (done : ∀ a, motive (.done a)) (call : ∀ o q k, (∀ r, motive (k r)) → motive (.ask (.call o) q k))
    (abort : motive abort) : motive t :=
  effect_induction (motive := fun t _ => motive t) done (fun _ _ => ask_abort .. ▸ abort)
    (fun o q k _ => call o q k) t h

/-- If it is total, it does not break off. -/
@[elab_as_elim] public theorem total_induction {motive : (t : Comp Θ α) → t.Classical → t.Total → Prop}
    (done : ∀ a, motive (.done a) trivial (.done trivial))
    (call : ∀ o q (k : _ → Comp Θ α) (h : ∀ a, (k a).Classical) (total : Total (.ask (.call o) q k : Comp Θ α)),
      (∀ a, motive (k a) (h a) (total.next a)) → motive (.ask (.call o) q k) h total)
    (t : Comp Θ α) (h : t.Classical) (total : t.Total) : motive t h total := by
  induction t, h using effect_induction with
  | done a => exact done a
  | abort => exact (not_all_abort _ total).elim
  | call o q k h ih => exact call o q k h total fun a => ih a _

/-- A path of a classical computation consists of calls. -/
@[elab_as_elim] public theorem path_induction {r : α}
    {motive : (t : Comp Θ α) → t.Classical → (es : Trace Θ) → t.Path es r → Prop}
    (done : motive (.done r) trivial [] (.done r))
    (call : ∀ o q (k : _ → Comp Θ α) (h : ∀ a, (k a).Classical) a es (path : (k a).Path es r),
      motive (k a) (h a) es path → motive (.ask (.call o) q k) h (⟨.call o, q, a⟩ :: es) (.ask a path))
    (t : Comp Θ α) (h : t.Classical) (es : Trace Θ) (path : t.Path es r) : motive t h es path := by
  induction t, h using effect_induction generalizing es with
  | done => cases path; exact done
  | abort => exact (not_path_abort path).elim
  | call o q k h ih => cases path with | ask a path => exact call o q k h a _ path (ih a _ path)

/-- Without names, a classical computation that ends has no effect. -/
public theorem eq_done {Θ : QSig Empty Empty} {t : Comp Θ α} (h : t.Classical) (total : t.Total) :
    ∃ a, t = .done a := by
  induction t, h, total using total_induction with
  | done a => exact ⟨a, rfl⟩
  | call o => exact o.elim

end Crypto.Comp.Classical
