/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Host.Visit

/-! # The rule for the call of a text

The call of a text runs the simulation of the guest's computation under the answers that its bindings give. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' α β σ : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {P : Prog Ω Ξ} {w pc : ℕ} {C : Store}

variable [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid : Ω' → ℕ × ℕ} {emb : Ξ' → Ω'}
  {A : Prog Ω' Ξ'} {fr : Callee.Frame} {r v ℓ n k lv : ℕ} {g : Comp Θ' α} {Rg : α → Store → Cost → Prop}
  {H : Handler Θ' Θ σ} {S : σ → Store → Cost → Prop} {s₀ : σ} {t : α × σ → Comp Θ β} {R : β → Store → Cost → Prop}
  {tot : Prop}

variable {h : Ω' → Binding Ω Ξ Ω} {hq : Ξ' → Binding Ω Ξ Ξ}
  (hi : P.at? pc = some (.call (.text wid emb A h hq fr) r)) (entry : Enters wid emb fr r C Θ' v ℓ n k lv)
  (own : H.own = w) (total : tot → (simulate H k g s₀).Total)
include hi entry own total

/-- The call of a text. Guest and answers are followed as far as the simulation returns. -/
public theorem Runs.callText (guest : A.Partly Θ' k 0 (C.guest v ℓ lv) g Rg) (start : S s₀ C ⟨0, C.fp⟩)
    (served : Served H S (v + ℓ + n) h hq)
    (cont : ∀ a s G D κg κh es, (simulate H k g s₀).Path es (a, s) → Rg a G κg → S s D κh →
      P.Runs Θ w (pc + 1) (D.write (v + ℓ) (readWords G.mem (G.aregs 0) n)) (t (a, s))
        (after (hostCost Θ' v ℓ n k lv κg κh) R) tot) :
    P.Runs Θ w pc C ((alloc k).bind fun _ => (simulate H k g s₀).bind fun x => (free k).bind fun _ => t x) R
      tot := by
  refine ⟨fun e => all_bind.2 ((total_alloc k).mono fun _ _ _ => all_bind.2 ((total e).of_path fun _ x sim =>
    all_bind.2 ((total_free k).mono fun _ _ _ => ?_))), fun _ b p => ?_⟩
  · obtain ⟨_, path, -⟩ := path_simulate sim
    obtain ⟨_, l, -, κg, -, hg⟩ := guest.path path
    obtain ⟨D, κh, hS⟩ := served.path start sim
    exact (cont _ _ _ D κg κh _ sim hg hS).1 e
  obtain ⟨_, _, _, entered, inside, rfl⟩ := path_bind.1 p
  obtain ⟨_, ⟨a, s⟩, _, sim, rest, rfl⟩ := path_bind.1 inside
  obtain ⟨_, path, same⟩ := path_simulate sim
  obtain ⟨f, l, q, κg, hκ, hg⟩ := guest.path path
  classical
  -- The guest's own tree is simulated; only the result of the given path is continued.
  refine (Partly.callTree hi entry (f := f) (Rg := fun l' G κ => l' = l → G = l.1 ∧ κ = κg)
    (t := fun x => if x = (l, s) then t (a, s) else Comp.abort) (.refl (fun l' => ?_) _) own start served
    fun l' s' G D κ κh hG hS => ?_).path
    (path_bind.2 ⟨_, (), _, entered, path_bind.2 ⟨_, (l, s), _, same q, by simpa only [ite_true] using rest, rfl⟩, rfl⟩)
  · by_cases e : l' = l
    exacts [⟨κg, e ▸ hκ, fun _ => ⟨e ▸ rfl, rfl⟩⟩, ⟨_, le_rfl, fun e' => (e e').elim⟩]
  · split
    · next e =>
      cases e
      obtain ⟨rfl, rfl⟩ := hG rfl
      exact (cont a s _ D _ κh _ sim hg hS).partly
    · exact Partly.abort

end Crypto.Prog
