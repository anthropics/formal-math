/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Wiring
public import Crypto.Circuit.Operator

/-! # Circuits that add a function of some wires to others

`C.Xors F r f` says that `C` maps `|y⟩|q⟩` to `|y ⊕ f q⟩|q⟩`. Such circuits may be conjugated, use ancillas
and clean up their garbage (`compute`). -/

namespace Crypto.Lang

open Matrix

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R : Ctx} {Q Q' : List Shape} {s t : Shape} {n : ℕ}

namespace Circ

variable {F : Θ.QOracle} {r : R.Val}

/-! ## Rearranged circuits are reversible -/

namespace Reversible

variable {C : Circ Θ R Q'}

public theorem subst {σ : Args (Wires R [] Q) Q'} {h} (hC : C.Reversible F r) : (C.subst σ h).Reversible F r :=
  have : (C.subst σ h).Clean F r ↔ C.Clean F r := by clear hC; induction C <;> simp [Circ.subst, Actuals.read, *]
  ⟨by simpa using hC.1, this.2 hC.2⟩

public theorem on {σ : Args (Var Q) Q'} {h} (hC : C.Reversible F r) : (on σ C h).Reversible F r := hC.subst

public theorem up (hC : C.Reversible F r) : (C.up (a := s)).Reversible F r := hC.on

public theorem swap {C : Circ Θ R (s :: t :: Q)} (hC : C.Reversible F r) : C.swap.Reversible F r := hC.on

public theorem part {C : Circ Θ R (t :: Q)} (st : Step R [] s t) (hC : C.Reversible F r) : (part st C).Reversible F r :=
  .invoke ((Args.val_same r .nil .nil).symm ▸ hC :)

end Reversible

/-! ## Adding a function -/

/-- On inputs that satisfy `P`, the circuit adds `f` of the other variables to the first. -/
public structure Xors (F : Θ.QOracle) (C : Circ Θ R (t :: Q)) (r : R.Val) (f : Basis Q → t.Val Bool)
    (P : Basis Q → Prop := fun _ => True) : Prop where
  rev : C.Reversible F r
  perm : ∀ y q, P q → C.perm F r (y, q) = (t.xor y (f q), q)

/-- `C` with ancillas as its second variable. -/
@[expose] public def anc₂ (s : Shape) (z : Sz R [] s.size) (pos : 0 < s.size)
    (C : Circ Θ R (t :: s :: Q)) : Circ Θ R (t :: Q) :=
  anc s z pos nofun C.swap

/-- Compute on ancillas by `G`, use the result by `K`, undo `G`. -/
@[expose] public def compute (s : Shape) (z : Sz R [] s.size) (pos : 0 < s.size)
    (G : Circ Θ R (s :: Q)) (K : Circ Θ R (t :: s :: Q)) : Circ Θ R (t :: Q) :=
  anc₂ s z pos (G.up.conj K)

namespace Xors

variable {C : Circ Θ R (t :: Q)} {f g : Basis Q → t.Val Bool} {P P' : Basis Q → Prop}

public theorem congr (h : C.Xors F r f P) (e : ∀ q, P' q → P q ∧ f q = g q) : C.Xors F r g P' :=
  ⟨h.rev, fun y q hq => (e q hq).2 ▸ h.perm y q (e q hq).1⟩

public theorem conj {G : Circ Θ R Q} (hG : G.Reversible F r) (h : C.Xors F r f P) :
    (G.up.conj C).Xors F r (fun q => f (G.perm F r q)) fun q => P (G.perm F r q) :=
  ⟨hG.up.conj h.rev, fun y q hq => hG.up.perm_conj (by simp only [perm_up, h.perm y _ hq])⟩

public theorem anc₂ {z pos} {C : Circ Θ R (t :: s :: Q)} {f P} (h : C.Xors F r f P) (hP : ∀ q, P (s.zero, q)) :
    (anc₂ s z pos C).Xors F r fun q => f (s.zero, q) :=
  ⟨h.rev.swap.anc fun q => by simp only [perm_swap, h.perm _ _ (hP _)],
    fun y q _ => by simp only [Circ.anc₂, perm_anc, perm_swap, h.perm _ _ (hP _)]⟩

public theorem compute {z pos} {G : Circ Θ R (s :: Q)} {K : Circ Θ R (t :: s :: Q)} {f P} (hG : G.Reversible F r)
    (hK : K.Xors F r f P) (hP : ∀ q, P (G.perm F r (s.zero, q))) :
    (compute s z pos G K).Xors F r fun q => f (G.perm F r (s.zero, q)) :=
  (hK.conj hG).anc₂ hP

/-- The same target, the inputs being the variables `σ`. -/
public theorem on {C : Circ Θ R (t :: Q')} {f P} (h : C.Xors F r f P) (σ : Args (Var Q) Q') (hσ) :
    (C.on (.cons .z (σ.map .s)) hσ).Xors F r (fun q => f (σ.wires.getBits r .nil q))
      fun q => P (σ.wires.getBits r .nil q) :=
  ⟨h.rev.on, fun y q hq => by simp [h.perm y _ hq]⟩

end Xors

public theorem Xors.sized (z : Sz R [] n) {C : Circ Θ [.nat n] (t :: Q)} {f P} (h : C.Xors F ((), ()) f P) :
    (sized z C).Xors F r f P :=
  ⟨.letR (.invoke h.rev), fun y q hq => (perm_sized ..).trans (h.perm y q hq)⟩

end Circ

end Crypto.Lang
