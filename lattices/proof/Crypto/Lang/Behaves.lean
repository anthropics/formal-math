/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Laws

/-! # The meaning of every statement ends, counts its calls and keeps to its qubits -/

namespace Crypto.Lang

open ITree Crypto.Comp

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W R' W' : Ctx} {Q Q' : List Shape}

theorem Actuals.behaves_run (σ : Actuals R W Q R' W' Q') {d : R'.Val → W'.Val → Comp Θ W'.Val} {c a}
    (h : ∀ r w, (d r w).Behaves (numQubits Q') (Q' = []) c a) {r w₀} (apart : σ.Apart r w₀) (w) :
    (σ.run d r w₀ w).Behaves (numQubits Q) (Q = []) c a :=
  (((h _ _).rename apart.isPlacement).map _).mono (fun _ => le_rfl) le_rfl σ.eq_nil

namespace Stmt

variable (S : Stmt Θ R W Q)

public theorem behaves (r : R.Val) (w : W.Val) : (⟦S⟧ r w).Behaves (numQubits Q) (Q = []) S.calls S.ancillas := by
  induction S with
  | skip | set => exact .done
  | seq s t ih ih' =>
    exact ((ih r w).mono (fun _ => le_rfl) le_sup_left).bind fun w => (ih' r w).mono (fun _ => le_rfl) le_sup_right
  | ite c s t ih ih' =>
    rw [den_ite]; split
    exacts [(ih r w).mono (fun _ => le_sup_left) le_sup_left, (ih' r w).mono (fun _ => le_sup_right) le_sup_right]
  | narrow z s t ih ih' =>
    rw [den_narrow]; split
    exacts [(ih _ w).mono (fun _ => le_sup_left) le_sup_left, (ih' r w).mono (fun _ => le_sup_right) le_sup_right]
  | letR e s ih => exact ih _ w
  | letW e s ih => exact (ih r _).map _
  | invoke σ h s ih => exact σ.behaves_run ih (h r w) w
  | each c σ h s stop ih =>
    have round i := (σ.at i).behaves_run ih (h r w i)
    cases stop; exacts [.forM round w, .forUntil round w]
  | call => exact .of_classical (fun _ => trivial) fun _ => by simp [CallsLe, calls, Eff.count]
  | gate g q h =>
    have wires : _ ≠ [] := (q ⟨0, by cases g <;> decide⟩).v.ne_nil
    exact (Behaves.gate (k := fun _ => .done w) (c := 0) (a := 0) (fun j => (q j).first_add_le) (h r w) .done).mono
      (fun _ => le_rfl) le_rfl wires
  | qcall o q h =>
    have := q.first_add_le (r := r) (w := w)
    exact ⟨by simp [CallsLe, calls, Eff.count], ⟨fun j => by have := j.2; dsimp only; omega,
      fun _ _ e => Fin.ext (Nat.add_left_cancel e), rfl⟩, by simp [QubitsWithin, ancillas],
      fun e => absurd e q.v.ne_nil⟩
  | measure p q =>
    exact (Behaves.measure (c := 0) (a := 0) q.first_add_le fun _ => .done).mono (fun _ => le_rfl) le_rfl q.v.ne_nil
  | fresh s _ _ some t ih => exact (ih r w).withFresh.mono (fun _ => le_rfl) le_rfl some
  | prim P => exact P.behaves r w

/-- Every path ends, and its calls cost at most `S.calls p`. -/
public theorem calls_le (p : Prices Ω Ξ) (r : R.Val) (w : W.Val) : (⟦S⟧ r w).CallsLe p (S.calls p) :=
  (S.behaves r w).calls_le p

public theorem total (r : R.Val) (w : W.Val) : (⟦S⟧ r w).Total := (S.calls_le 0 r w).total

/-- The meaning is a computation on the qubits of `Q`. -/
public theorem isScoped (r : R.Val) (w : W.Val) : (⟦S⟧ r w).Scoped (numQubits Q) := (S.behaves r w).isScoped

/-- A statement without wires does not touch qubits. -/
public theorem classical_den (S : Stmt Θ R W []) (r : R.Val) (w : W.Val) : (⟦S⟧ r w).Classical :=
  (S.behaves r w).classical rfl

end Stmt

end Crypto.Lang
