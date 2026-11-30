/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Runs
public import Crypto.Comp.Simulate
import Crypto.Words.WriteAt

/-! # The lender

The machine allocates qubits for hosted programs only; this one hands all its qubits to a coherent oracle. -/

namespace Crypto.Prog

open ITree

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ} (k w : ℕ) (s : Comp Θ α)

/-- The interface of the hosted program: one coherent name, on `k` qubits. -/
public abbrev lenderSig : QSig Unit Unit := ⟨fun _ => k, fun _ => 0, fun _ => k, fun _ => 0⟩

/-- Its one call, on all its qubits. -/
public abbrev lend : Comp (lenderSig k) Unit := .ask (.qcall ()) (fun j => j) fun _ => .done ()

/-- The handler that answers the first call by `s` and keeps the result. -/
public abbrev borrower : Comp.Handler (lenderSig k) Θ (Option α) :=
  { own := w, call _ _ _ := Comp.abort, qcall _ x := match x with | none => s.map some | some _ => Comp.abort }

public theorem simulate_lend : Comp.simulate (borrower k w s) k (lend k) none =
    (Comp.rename (Comp.exchange w k) s).map fun a => ((), some a) := by
  have : Comp.placement (Comp.blockWindow (fun j : Fin ((lenderSig k).block ()) => (j : ℕ)) w)
      ((lenderSig k).block () + w) (k + w) = Comp.exchange w k := by
    funext j; simp only [Comp.placement, Comp.blockWindow, Comp.exchange, QSig.block]; split_ifs <;> omega
  simp only [Comp.simulate, this, Comp.place, Comp.rename_map, bind_done_comp, map_map]

variable {k} in
public theorem runs_lender (hk : 0 < k) (C : Store) :
    (cons (.qcall () 0) .nil).Runs (lenderSig k) k 0 (C.guest 0 0 0) (lend k) fun _ _ κ => κ = ⟨words k + 1, 0⟩ := by
  have empty : C.guest 0 0 0 = {} := by
    simp only [Store.guest, Store.start, readWords, List.range_zero, List.map_nil, writeAt_nil, Store.mk.injEq,
      and_true, true_and]
    exact writeAt_single_eq_self (fun _ => 0) 1
  rw [empty]
  simpa using Prog.Runs.qcall (Θ := lenderSig k) (P := .cons (.qcall () 0) .nil) (w := k) (pc := 0) (C := {})
    (t := .done ()) (R := fun _ _ κ => κ = ⟨words k + 1, 0⟩) rfl hk (by simp)
    (.done rfl (by ext <;> simp [Store.fp, QSig.callSteps, words]))

end Crypto.Prog
