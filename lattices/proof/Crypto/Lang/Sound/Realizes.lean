/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Stmt
public import Crypto.Lang.Sound.Models

/-! # Code that realizes a meaning: its runs, consequence, sequences

The bounds on steps may depend on the values before and after. -/

namespace Crypto.Lang

open Asm ITree
open Prog (Store)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape} {n n' : ℕ} {h h' : ℕ∞}
  {c c' : Env → Code Ω Ξ} {d d' : R.Val → W.Val → Comp Θ W.Val}
  {B B' B'' : Env → Bounds → Prices Ω Ξ → R.Val → W.Val → W.Val → ℕ}

section

variable {E : Env} {A : Bounds} {C : Store} {wd : ℕ} {r : R.Val} {w : W.Val}

public theorem temps_le : WriteSet.temps E.nd E.na ≤ ⟨E.writes C n W, h⟩ := ⟨Env.temps_subset_writes, zero_le⟩

/-- A run inside a larger write set ends in a store that represents the result. -/
public theorem Realizes.runs (H : Realizes Q c d n h B) {p M} (hC : E.Models C n A wd Q r w)
    (hM : ⟨E.writes C n W, h⟩ ≤ M) :
    (c E).Runs Θ p M wd C (Comp.place (window C Q E.Q) (numQubits Q) wd (d r w)) fun w' D m =>
      E.Models D n A wd Q r w' ∧ Agree (E.writes C n W) C D ∧ m ≤ B E A p r w w' :=
  (H E A p wd C r w hC).use hM fun _ _ _ h e =>
    ⟨hC.step e h.1, e, h.2⟩

/-- A run from a store `D` that agrees with `C`, in the write set and the window of `C`. -/
public theorem Env.Models.seen (hC : E.Models C n A wd Q r w) {D : Store} (hD : Agree (E.writes C n W) C D)
    {α : Type} {c : Code Ω Ξ} {t : Comp Θ α} {p P}
    (run : c.Runs Θ p ⟨E.writes D n W, h⟩ wd D (Comp.place (window D Q E.Q) (numQubits Q) wd t) P) :
    c.Runs Θ p ⟨E.writes C n W, h⟩ wd D (Comp.place (window C Q E.Q) (numQubits Q) wd t) P :=
  hC.writes_eq hD n ▸ hC.window_eq hD ▸ run

/-- The same for a run that begins after writes inside the write set. -/
public theorem Realizes.runs_from (H : Realizes Q c d n h B) {p} (hC : E.Models C n A wd Q r w) {D : Store}
    (hD : Agree (E.writes C n W) C D) {w₁ : W.Val} (holds : W.Holds E.W D w₁) :
    (c E).Runs Θ p ⟨E.writes C n W, h⟩ wd D (Comp.place (window C Q E.Q) (numQubits Q) wd (d r w₁)) fun w' F m =>
      E.Models F n A wd Q r w' ∧ Agree (E.writes C n W) C F ∧ m ≤ B E A p r w₁ w' :=
  (hC.seen hD (H.runs (hC.step hD holds) le_rfl)).mono fun _ _ _ ⟨models, same, steps⟩ =>
    ⟨models, hD.trans (hC.writes_eq hD n ▸ same), steps⟩

end

namespace Realizes

public theorem mono (H : Realizes Q c d n h B) (hn : n ≤ n') (hh : h ≤ h')
    (hB : ∀ E A p r w w', B E A p r w w' ≤ B' E A p r w w') : Realizes Q c d n' h' B' :=
  fun E A p wd C r w hC => .enlarge ((H E A p wd C r w (hC.mono hn)).mono
    fun _ _ _ h => ⟨h.1, h.2.trans (hB ..)⟩) ⟨Env.writes_mono hn, hh⟩

public theorem skip : Realizes (Θ := Θ) (R := R) (W := W) Q (fun _ => .skip) (fun _ => .done) n h B :=
  fun _ _ _ _ _ _ _ hC => .skip ⟨hC.holdsW, Nat.zero_le _⟩

public theorem seq (H : Realizes Q c d n h B) (H' : Realizes Q c' d' n h B')
    (hB : ∀ E A p r w w' w'', B E A p r w w' + B' E A p r w' w'' ≤ B'' E A p r w w'') :
    Realizes Q (fun E => .seq (c E) (c' E)) (fun r w => (d r w).bind (d' r)) n h B'' := by
  intro E A p wd C r w hC
  rw [Comp.place, Comp.rename_bind]
  refine .seq ((H.runs hC le_rfl).mono fun w' D m ⟨hD, e, le⟩ => ?_)
  exact hC.seen e ((H' E A p wd D r w' hD).mono fun _ _ _ h => ⟨h.1, (Nat.add_le_add le h.2).trans (hB ..)⟩)

end Realizes

end Crypto.Lang
