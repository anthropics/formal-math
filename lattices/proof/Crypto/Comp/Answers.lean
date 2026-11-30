/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Weight

/-! # Answers that need not end, and answers that hand the name on -/

namespace Crypto.Comp

open ITree

variable {Ω Ξ Ω' Ξ' σ : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {H : Handler Θ Θ' σ}

/-! ## Names that are handed on -/

/-- Asked `q` in the state `s`, `H` answers `o` by one call of `o'`, which has the same widths, and goes to `s'`. -/
@[expose] public def Handler.HandsOn (H : Handler Θ Θ' σ) (o : Ω) (o' : Ω') (q : BitVec (Θ.inW o)) (s s' : σ) : Prop :=
  ∃ (hi : Θ.inW o = Θ'.inW o') (ho : Θ'.outW o' = Θ.outW o),
    H.call o q s = .ask (.call o') (q.cast hi) fun r => .done (r.cast ho, s')

/-- The same for a coherent name; its idle call leads to `s''`. -/
@[expose] public def Handler.QHandsOn (H : Handler Θ Θ' σ) (o : Ξ) (o' : Ξ') (s s' s'' : σ) : Prop :=
  Θ.a o = Θ'.a o' ∧ Θ.b o = Θ'.b o' ∧ H.qcall o s = (.ask (.qcall o') Fin.val fun _ => .done s') ∧
    H.idle o s = .ask (.idle o') () fun _ => .done s''

variable {o : Ω} {o' : Ω'} {ξ : Ξ} {ξ' : Ξ'} {q : BitVec (Θ.inW o)} {s s' s'' : σ} {es : Trace Θ'} {m : ℕ}

namespace Handler.HandsOn

variable (h : H.HandsOn o o' q s s')
include h

public theorem path {r} (p : (H.call o q s).Path es r) : r.2 = s' := by
  obtain ⟨_, _, -, ⟨⟩⟩ := path_ask.1 (h.2.2 ▸ p)
  rfl

public theorem tally (c : Prices Ω Ξ) : (H.tally c).HandsOn o o' q (s, m) (s', m + c (.inl o)) :=
  h.imp fun _ => .imp fun _ => congrArg (ITree.map _)

public theorem weigh (p : Eff Ω' Ξ' → ℕ) : (H.weigh p).HandsOn o o' q (s, m) (s', m + p (.call o')) :=
  h.imp fun _ => .imp fun _ e => by simp only [Handler.weigh, e]; rfl

public theorem mapNames {Ω'' Ξ'' : Type} {Θ'' : QSig Ω'' Ξ''} (φ : Θ'.Hom Θ'') :
    (H.mapNames φ).HandsOn o (φ.call o') q s s' :=
  have ⟨hi, ho, e⟩ := h
  ⟨hi.trans (φ.inW_eq o'), (φ.outW_eq o').symm.trans ho, by simp [Handler.mapNames, e, Comp.mapNames]⟩

end Handler.HandsOn

namespace Handler.QHandsOn

variable (h : H.QHandsOn ξ ξ' s s' s'')
include h

public theorem path_qcall {r} (p : (H.qcall ξ s).Path es r) : r = s' := by
  obtain ⟨_, _, -, ⟨⟩⟩ := path_ask.1 (h.2.2.1 ▸ p)
  rfl

public theorem path_idle {r} (p : (H.idle ξ s).Path es r) : r = s'' := by
  obtain ⟨_, _, -, ⟨⟩⟩ := path_ask.1 (h.2.2.2 ▸ p)
  rfl

public theorem tally (c : Prices Ω Ξ) : (H.tally c).QHandsOn ξ ξ' (s, m) (s', m + c (.inr ξ)) (s'', m) :=
  ⟨h.1, h.2.1, congrArg (ITree.map _) h.2.2.1, congrArg (ITree.map _) h.2.2.2⟩

public theorem weigh (p : Eff Ω' Ξ' → ℕ) :
    (H.weigh p).QHandsOn ξ ξ' (s, m) (s', m + p (.qcall ξ')) (s'', m + p (.idle ξ')) :=
  ⟨h.1, h.2.1, congrArg (Comp.weigh p m) h.2.2.1, congrArg (Comp.weigh p m) h.2.2.2⟩

public theorem mapNames {Ω'' Ξ'' : Type} {Θ'' : QSig Ω'' Ξ''} (φ : Θ'.Hom Θ'') :
    (H.mapNames φ).QHandsOn ξ (φ.qcall ξ') s s' s'' :=
  ⟨h.1.trans (φ.a_eq ξ'), h.2.1.trans (φ.b_eq ξ'), congrArg (Comp.mapNames φ) h.2.2.1,
    congrArg (Comp.mapNames φ) h.2.2.2⟩

end Handler.QHandsOn

end Crypto.Comp
