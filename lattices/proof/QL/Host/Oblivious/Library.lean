/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Load
public import QL.Host.Oblivious.Decode

/-! # A list of programs on the heap, with a pointer to each -/

public section

namespace QL.Machine

open Crypto Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- The programs are written into the heap, and the pointers to the first `k` are found. -/
@[expose]
proc libOf (k M : ℕ) (e : Code Θ M) (size M) (var codes : vec k (vec M)) (var top : vec M) (var A B : vec M (vec M))
    using Θ :=
  var p : vec M
  var t : vec M
  init M
  e t p
  Machine.get A p t
  round : for c in codes do
    Machine.get A t c
    advance M B t

theorem below_libOf {k M i : ℕ} {e e' : Code Θ M} (he : e.Below i e') : (libOf k M e).Below i (libOf k M e') :=
  .letW (.letW (.left (.refl he.pos) (.left (.invoke he) (.refl he.pos))))

/-- The heap holds the programs `c 0, c 1, …` and has room for `J` steps. -/
@[expose] def Held {k M : ℕ} (J : ℕ) (codes : Fin k → Fin M → Word) (top : Fin M → Word) (A B : Fin M → Fin M → Word)
    (c : Fin k → BinaryTree) : Prop :=
  ∃ g, Good (top, A, B, ()) g ∧ g.top + 72 * J + 2 ≤ M ∧ ∀ i, g.Pts (codes i) (c i)

theorem den_libOf {k M J l : ℕ} {v : BinaryTree} {e : Code Θ M} (he : Loads e l (v ⫶ .nil))
    (room : l + 1 + 72 * J + 2 ≤ M) {c : Fin k → BinaryTree} (hc : ∀ i : Fin k, (BinaryTree.tl^[i] v).hd = c i) :
    ∃ codes top A B, Held J codes top A B c ∧
      ⟦libOf k M e⟧ {} { codes := fun _ _ => 0, top := fun _ => 0, A := fun _ _ => 0, B := fun _ _ => 0 } =
        .done { codes, top, A, B } := by
  obtain ⟨m₀, e₀, h₀⟩ := den_init (Θ := Θ) (M := M)
  obtain ⟨p, m, g, e₁, h₁, le, hp⟩ := he (fun _ => 0) (fun _ => 0) m₀ h₀ (by omega)
  obtain ⟨t, _, e₂, ht, -⟩ := h₁.get (Θ := Θ) hp
  replace e₂ := fun out => (e₂ out).1
  obtain ⟨q, rfl, hq⟩ := h₁.walk (Θ := Θ) ht
  choose y _ e₃ hy _ using fun j => h₁.get (Θ := Θ) (hq j).1
  replace e₃ := fun j out => (e₃ j out).1
  unpack m₀; unpack m
  simp only [Mem.Val.A, Mem.Val.B] at *
  refine ⟨fun j => y j, _, _, _, ⟨g, h₁, by omega, fun j => hc j ▸ hy j⟩, ?_⟩
  run_proc [libOf, e₀, e₁, e₂]
  rw [forM_pass (y := fun j => y j) (fun z i => (q i, p, z, top, A, B, ())) rfl fun i z _ => ?_]
  · rfl
  run_proc [libOf.round, e₃, (hq i).2]

end QL.Machine
