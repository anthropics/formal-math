/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Simulate

/-! # Handlers from handlers: composed, placed on other qubits -/

namespace Crypto.Comp

open ITree

variable {Ω Ξ Ω' Ξ' Ω'' Ξ'' α σ τ : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {Θ'' : QSig Ω'' Ξ''} {H : Handler Θ Θ' σ}

/-- `H` with its own calls answered by `G`; the qubits of `G` come first. -/
@[expose] public def Handler.comp (H : Handler Θ Θ' σ) (G : Handler Θ' Θ'' τ) : Handler Θ Θ'' (σ × τ) where
  own := H.own + G.own
  call o q s := (simulate G H.own (H.call o q s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
  qcall o s := rename (exchange (Θ.block o) G.own) (simulate G (Θ.block o + H.own) (H.qcall o s.1) s.2)
  idle o s := simulate G H.own (H.idle o s.1) s.2

theorem ScopedFrom.simulate_simulate (G : Handler Θ' Θ'' τ) (hH : H.Scoped) {w top : ℕ} {t : Comp Θ α}
    (h : ScopedFrom w top t) (s : σ) (u : τ) : Comp.simulate G (top + H.own) (Comp.simulate H top t s) u =
      (Comp.simulate (H.comp G) top t (s, u)).map fun r => ((r.1, r.2.1), r.2.2) := by
  induction t generalizing top s u with
  | done => rfl
  | ask e q k ih =>
    cases e <;> simp only [Comp.simulate, map_bind, map_ask]
    case call o =>
      rw [Comp.simulate_bind ((hH.call o q s).rename (isPlacement_own _ top)),
        Comp.simulate_rename (placement_add _ _ _) (hH.call o q s)]
      simp only [Handler.comp, rename_map, bind_map]
      congr 1
      · congr 1; funext j; simp only [liftAbove, placement, id]; split_ifs <;> omega
      · exact funext fun r => ih _ (h _) _ _
    case qcall o =>
      rw [Comp.simulate_bind ((hH.qcall o s).rename (isPlacement_blockWindow h.1 h.2.1 _)),
        Comp.simulate_rename (placement_add _ _ _) (hH.qcall o s)]
      simp only [Handler.comp, rename_rename]
      congr 1
      · congr 1; funext j; simp only [liftAbove, placement, blockWindow, exchange, Function.comp]
        split_ifs <;> omega
      · exact funext fun r => ih _ h.2.2 _ _
    case idle o =>
      rw [Comp.simulate_bind ((hH.idle o s).rename (isPlacement_own _ top)),
        Comp.simulate_rename (placement_add _ _ _) (hH.idle o s)]
      simp only [Handler.comp]
      congr 1
      · congr 1; funext j; simp only [liftAbove, placement, id]; split_ifs <;> omega
      · exact funext fun r => ih _ h _ _
    case gate => simp only [ih _ h.2.2, Nat.add_assoc]; rfl
    case measure => simp only [fun r => ih r (h.2 r), Nat.add_assoc]; rfl
    case alloc => simp only [Nat.add_right_comm top H.own, ih _ h]
    case free => simp only [Nat.sub_add_comm (Nat.le_of_add_left_le h.1), ih _ h.2]
    case abort => exact (ask_abort ..).symm

public theorem simulate_simulate (G : Handler Θ' Θ'' τ) (hH : H.Scoped) {w : ℕ} {t : Comp Θ α} (h : Scoped w t)
    (s : σ) (u : τ) : simulate G (w + H.own) (simulate H w t s) u =
      (simulate (H.comp G) w t (s, u)).map fun r => ((r.1, r.2.1), r.2.2) :=
  ScopedFrom.simulate_simulate G hH h s u

public theorem Handler.Scoped.comp {G : Handler Θ' Θ'' τ} (hH : H.Scoped) (hG : G.Scoped) : (H.comp G).Scoped where
  call o q s := scopedFrom_map.2 ((hH.call o q s.1).simulate hG s.2)
  qcall o s := ((hH.qcall o s.1).simulate hG s.2).rename (isPlacement_exchange (Nat.add_assoc ..))
  idle o s := (hH.idle o s.1).simulate hG s.2

/-- The handler with its own qubits placed by `win` among `w`. -/
@[expose, simps] public def Handler.place (win : ℕ → ℕ) (w : ℕ) (H : Handler Θ Θ' σ) : Handler Θ Θ' σ where
  own := w
  call o q s := Comp.place win H.own w (H.call o q s)
  qcall o s := Comp.place (liftAbove (Θ.block o) win) (Θ.block o + H.own) (Θ.block o + w) (H.qcall o s)
  idle o s := Comp.place win H.own w (H.idle o s)

public theorem simulate_place {win : ℕ → ℕ} {w : ℕ} (lt : ∀ j < H.own, win j < w) (top : ℕ) (t : Comp Θ α) (s : σ) :
    simulate (H.place win w) top t s = place win H.own w (simulate H top t s) := by
  induction t generalizing top s with
  | done => rfl
  | ask e q k ih =>
    cases e <;> simp only [simulate, Handler.place_own, Handler.place_call, Handler.place_qcall, Handler.place_idle,
      rename_bind, rename_rename, rename_ask, renameQuery, ih, Nat.add_comm _ H.own, placement_add, Nat.add_comm w]
    case abort => exact (ask_abort ..).symm
    all_goals congr 2; funext j; simp only [placement, blockWindow, liftAbove, Function.comp, id]; grind

end Crypto.Comp
