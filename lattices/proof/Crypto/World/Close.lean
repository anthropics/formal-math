/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Compose
public import Crypto.Comp.Trace
public import Crypto.World.Instrument
import Crypto.World.Density

/-! # Coherent calls answered by functions

`close F t` answers the coherent calls of an open computation by functions; a handler that answers as these functions
simulates it. -/

namespace Crypto.Comp

open Matrix Quantum ITree

variable {α β σ τ : Type} {w : ℕ} {Ω Ξ : Type} {Θ : QSig Ω Ξ}
  (F : Θ.QOracle)

/-- The computation with its coherent calls answered by `F`; it stops at a classical call. -/
@[expose] public def close : Comp Θ α → Comp world α
  | .done a => .done a
  | .ask (.qcall o) q k => .ask (.qcall ⟨F o⟩) q fun r => close (k r)
  | .ask (.idle _) _ k => close (k ())
  | .ask (.gate g) q k => .ask (.gate g) q fun r => close (k r)
  | .ask .measure q k => .ask .measure q fun r => close (k r)
  | .ask .alloc q k => .ask .alloc q fun r => close (k r)
  | .ask .free q k => .ask .free q fun r => close (k r)
  | .ask (.call _) _ _ | .ask .abort _ _ => abort

@[simp] public theorem close_done (a : α) : close F (.done a) = .done a := rfl

@[simp] public theorem close_bind (t : Comp Θ α) (f : α → Comp Θ β) :
    close F (t.bind f) = (close F t).bind fun a => close F (f a) := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> simp [close, ih]

@[simp] public theorem close_map (t : Comp Θ α) (f : α → β) : close F (t.map f) = (close F t).map f := by
  simp [← bind_done_comp]

@[simp] public theorem close_rename (ρ : ℕ → ℕ) (t : Comp Θ α) : close F (rename ρ t) = rename ρ (close F t) := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> simp [close, renameQuery, ih]

@[simp] public theorem close_withQubits (m : ℕ) (t : Comp Θ α) :
    close F (withQubits m t) = withQubits m (close F t) := by
  by_cases h : m = 0 <;> simp [withQubits, alloc, free, close, h]

variable {F} in
/-- The value on new wires, where there were none. -/
public theorem val_close_withFresh {k : ℕ} {t : Comp Θ α} (f : α → ℝ) :
    val ((close F (withFresh k 0 t)).map f) (Ket.zero 0) = val ((close F t).map f) (Ket.zero k) := by
  rw [withFresh_zero, close_withQubits, ← bind_done_comp, val_withQubits _ _ fun _ => classical_done _, bind_done_comp]

/-- Every path ends and makes no classical call. -/
public abbrev Coherent (t : Comp Θ α) : Prop := t.CallsLe (Sum.elim 1 0) 0

/-- In state `s` the handler answers each coherent name `o` as `F o` and keeps its state. -/
@[expose] public def Handler.Answers (G : Handler Θ world σ) (s : σ) (F : Θ.QOracle) : Prop :=
  ∀ o, Applies (Θ.block o + G.own) (G.qcall o s) (onWires (oracleU (F o)) Fin.val _) s

/-- The handler that answers as `F` and keeps `own` idle qubits. -/
@[expose] public def Handler.ofQOracle (own : ℕ) : Handler Θ world Unit :=
  { own, call _ _ _ := abort, qcall o _ := query (F o) }

theorem simulate_ofQOracle (own top : ℕ) (t : Comp Θ α) :
    simulate (.ofQOracle F own) top t () = (rename (· + own) (close F t)).map (·, ()) := by
  induction t generalizing top with
  | done => rfl
  | ask e q k ih =>
    cases e <;> simp only [simulate, close, ih, rename_ask, map_ask, renameQuery]
    case call | abort => simp [Handler.ofQOracle]
    case qcall => simp [Handler.ofQOracle, renameQuery, blockWindow, Nat.lt_add_right]
    all_goals rfl

/-- Without names there is nothing to answer. -/
public theorem simulate_eq_close {Θ : QSig Empty Empty} (F : Θ.QOracle) {H : Handler Θ world σ} (own : H.own = 0)
    (top : ℕ) (t : Comp Θ α) (s : σ) : simulate H top t s = (close F t).map (·, s) := by
  induction t generalizing top with
  | done => rfl
  | ask e q k ih => cases e <;> first | contradiction | simp [simulate, close, *]

public theorem Scoped.close {Θ : QSig Empty Empty} (F : Θ.QOracle) {t : Comp Θ α} (h : Scoped w t) :
    Scoped w (close F t) := by
  have := h.simulate (H := (⟨0, nofun, nofun, nofun⟩ : Handler Θ world Unit)) ⟨nofun, nofun, nofun⟩ ()
  rw [simulate_eq_close F rfl] at this
  exact scopedFrom_map.1 this

public theorem _root_.Crypto.ITree.Total.close {Θ : QSig Empty Empty} (F : Θ.QOracle) {t : Comp Θ α} (h : t.Total) :
    (close F t).Total := by
  induction t with
  | done => exact .done trivial
  | ask e q k ih =>
    cases e
    case call o | qcall o | idle o => cases o
    case abort => exact (not_all_abort _ h).elim
    all_goals exact .ask (all_ask.1 h).1 fun r => ih r (h.next r)

namespace Handler.Answers

variable {F} {G : Handler Θ world σ} {s : σ}

/-- Handlers that answer as the same functions give equivalent answers. -/
public theorem coupled {G' : Handler Θ world τ} {u : τ} (h : G.Answers s F) (h' : G'.Answers u F) (own : G.own = G'.own)
    (o : Ξ) : Comp.Coupled (Θ.block o + G'.own) (fun a b => a = s ∧ b = u) (G.qcall o s) (G'.qcall o u) :=
  Acts.coupled (own ▸ h o) (h' o) fun _ => ⟨rfl, rfl⟩

public theorem of_query (h : ∀ o, G.qcall o s = (query (F o)).map fun _ => s) : G.Answers s F := fun o =>
  h o ▸ Acts.qcall (F o) (fun j => Nat.lt_add_right _ j.2) Fin.val_injective s

public theorem simulate_coupled (h : G.Answers s F) {t : Comp Θ α} (ht : t.Scoped w) (hc : t.Coherent)
    (silent : G.Silent := by exact fun _ _ => rfl) :
    Comp.Coupled (w + G.own) (fun b a => b = (a, s)) (simulate G w t s) (rename (· + G.own) (close F t)) := by
  have step {e q} {k : _ → Comp Θ α} (h : Coherent (.ask e q k)) (r) : Coherent (k r) :=
    (h.next r).mono fun _ _ => (Nat.le_add_left ..).trans
  have := Coupled.simulate_of_invariant (H := G) (G := .ofQOracle F G.own) (fun t s' _ => s' = s ∧ t.Coherent) rfl
    (fun o q k _ _ h => by obtain ⟨_, _, p⟩ := (h.2.next 0).exists_path; simpa [Eff.count] using (h.2.next 0).path p)
    (by
      rintro o q k _ _ ⟨rfl, hk⟩
      exact (h.coupled (G' := .ofQOracle F G.own) (of_query fun _ => (ITree.map_id' _).symm) rfl o).mono
        fun _ _ r => ⟨r.1, step hk ()⟩)
    (fun _ _ _ _ _ _ _ h r => ⟨h.1, step h.2 r⟩) ht (s' := ()) ⟨rfl, hc⟩ ⟨silent, fun _ _ => rfl⟩
  rw [simulate_ofQOracle] at this
  simpa [ofQOracle] using (this.mono fun a b r => Prod.ext r.1 r.2.1).map (f := id) (g := Prod.fst)
    (R' := fun b a => b = (a, s))

end Handler.Answers

end Crypto.Comp
