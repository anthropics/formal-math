/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Answers
public import Crypto.Machine.Runs
import Crypto.Machine.Footprint
import Crypto.Machine.Space
import Crypto.Words.Memory

/-! # Bindings that answer as a handler -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' σ : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} (H : Handler Θ' Θ σ)

/-- From the store `D`, the binding of `o` answers `q` as `H` does in the state `s`; `post` holds of the next state, the
store and the cost, the return included. Code finds the query at `buf`. -/
public inductive Serves (buf : ℕ) (o : Ω') (q : BitVec (Θ'.inW o)) (s : σ) (D : Store)
    (post : σ → Store → Cost → Prop) : Binding Ω Ξ Ω → Prop where
  | code {P} (run : P.Partly Θ H.own 0 (D.write buf (toWords q)) (H.call o q s)
      fun x E κ => x.1 = E.result _ ∧ post x.2 E (κ + ⟨1, 0⟩)) : Serves buf o q s D post (.code P)
  | same {o' s'} (handed : H.HandsOn o o' q s s') (next : post s' D 0) : Serves buf o q s D post (.same o')

/-- The same for a coherent name; `idle` holds after a call on an ill-formed block, for which code is not started. -/
public inductive QServes (o : Ξ') (s : σ) (D : Store) (post : σ → Store → Cost → Prop) (idle : σ → Prop) :
    Binding Ω Ξ Ξ → Prop where
  | code {P s'} (run : P.Partly Θ (Θ'.block o + H.own) 0 D (H.qcall o s) fun s' E κ => post s' E (κ + ⟨1, 0⟩))
      (silent : H.idle o s = .done s') (idled : idle s') : QServes o s D post idle (.code P)
  | same {o' s' s''} (handed : H.QHandsOn o o' s s' s'') (next : post s' D 0) (idled : idle s'') :
      QServes o s D post idle (.same o')

variable {H} {buf : ℕ} {s : σ} {D : Store} {post : σ → Store → Cost → Prop} {idle : σ → Prop} {es : Trace Θ}

namespace Serves

variable {o q} {b : Binding Ω Ξ Ω}

public theorem path {x} : Serves H buf o q s D post b → (H.call o q s).Path es x → ∃ E κ, post x.2 E κ
  | .code run, p => have ⟨_, _, _, _, _, _, next⟩ := run.path p; ⟨_, _, next⟩
  | .same handed next, p => ⟨_, _, handed.path p ▸ next⟩

end Serves

namespace QServes

variable {o} {b : Binding Ω Ξ Ξ}

public theorem path_qcall {x} : QServes H o s D post idle b → (H.qcall o s).Path es x → ∃ E κ, post x E κ
  | .code run .., p => have ⟨_, _, _, _, _, next⟩ := run.path p; ⟨_, _, next⟩
  | .same handed next _, p => ⟨_, _, handed.path_qcall p ▸ next⟩

public theorem path_idle {x} : QServes H o s D post idle b → (H.idle o s).Path es x → idle x
  | .code _ silent idled, p => by cases silent ▸ p; exact idled
  | .same handed _ idled, p => handed.path_idle p ▸ idled

end QServes

/-- The bindings answer as `H` and keep `S`, which relates the state of `H` to the host's store and to a bound on the
cost of the host's code so far. -/
public structure Served (H : Handler Θ' Θ σ) (S : σ → Store → Cost → Prop) (buf : ℕ) (h : Ω' → Binding Ω Ξ Ω)
    (hq : Ξ' → Binding Ω Ξ Ξ) : Prop where
  call : ∀ o q s D κ, S s D κ → Serves H buf o q s D (after κ S) (h o)
  qcall : ∀ o s D κ, S s D κ → QServes H o s D (after κ S) (S · D κ) (hq o)

/-- Each state that the simulation reaches is represented by some store. -/
public theorem Served.path {S h hq κ} (served : Served H S buf h hq) (start : S s D κ) {α : Type} {g : Comp Θ' α}
    {top x} (p : (simulate H top g s).Path es x) : ∃ D κ, S x.2 D κ :=
  invariant_simulate (J := fun s => ∃ D κ, S s D κ)
    (fun o q s _ _ ⟨D, κ, hS⟩ p => ((served.call o q s D κ hS).path p).imp fun _ ⟨_, h⟩ => ⟨_, h⟩)
    (fun o s _ _ ⟨D, κ, hS⟩ p => ((served.qcall o s D κ hS).path_qcall p).imp fun _ ⟨_, h⟩ => ⟨_, h⟩)
    (fun o s _ _ ⟨D, κ, hS⟩ p => ⟨D, κ, (served.qcall o s D κ hS).path_idle p⟩) ⟨D, κ, start⟩ p

end Crypto.Prog
