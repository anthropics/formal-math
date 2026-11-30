/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Wiring
public import Crypto.Lang.Syntax.VisiblyApart

/-! # Circuits that add a function of their wires to a target and leave garbage -/

namespace Crypto.Lang

variable {R R' : Ctx} {Q Q' : List Shape} {s t : Shape} {m n : ℕ}

/-- An oracle-free circuit adding `f r q` to its first variable, with garbage in its second. -/
public structure Fn (R : Ctx) (Q : List Shape) (t : Shape) (f : R.Val → Basis Q → t.Val Bool) : Type 1 where
  G : Shape
  circ : Circ₀ R (t :: G :: Q)
  plain : circ.plain
  law : ∀ F r y q,
    ∃ g, circ.perm F r (y, G.zero, q) = (t.xor y (f r q), g, q)

namespace Fn

variable {f f' : R.Val → Basis Q → t.Val Bool}

public theorem perm_lift {Ω Ξ : Type} {Θ : QSig Ω Ξ} (A : Fn R Q t f) (F : Θ.QOracle) (r y q) :
    ∃ g, A.circ.lift.perm F r (y, A.G.zero, q) = (t.xor y (f r q), g, q) :=
  Circ.perm_lift F A.circ nofun ▸ A.law nofun r y q

/-- The same circuit, for an equal function. -/
@[expose] public def cast (A : Fn R Q t f) (h : ∀ r q, f r q = f' r q) : Fn R Q t f' :=
  ⟨A.G, A.circ, A.plain, fun F r y q => h r q ▸ A.law F r y q⟩

/-- Nothing to add. -/
@[expose] public def zero (h : ∀ r q, f r q = t.zero) : Fn R Q t f :=
  ⟨.bits 0, .skip, rfl, fun _ _ _ _ => ⟨Shape.zero _, by simp [h]⟩⟩

/-- A circuit that leaves no garbage, called with the classical arguments `ρ`. -/
@[expose] public def clean {f : R'.Val → Basis Q → t.Val Bool} (ρ : Args (Src R []) R')
    (C : Circ₀ R' (t :: Q)) (plain : C.plain)
    (law : ∀ F r y q, C.perm F r (y, q) = (t.xor y (f r q), q)) :
    Fn R Q t fun r => f (ρ.val (Src.get r .nil .nil)) where
  G := .bits 0
  circ := .invoke ⟨ρ, .nil, .cons (.var .z) (.inputs ..)⟩ (fun r w => Args.Distinct.apart
    (Args.distinct_inputs (l := [_]) (by simp) (by simp))) C
  plain := by simp [plain]
  law F r y q := ⟨Shape.zero _, by simp [Actuals.read, law]⟩

/-- A circuit with garbage, called with the classical arguments `ρ`. -/
@[expose] public def call {f : R'.Val → Basis Q → t.Val Bool} (A : Fn R' Q t f) (ρ : Args (Src R []) R') :
    Fn R Q t fun r => f (ρ.val (Src.get r .nil .nil)) where
  G := A.G
  circ := A.circ.call ρ
  plain := A.plain
  law F r y q := by simpa using A.law F _ y q

/-- A function of a classical word, which is its first variable. -/
@[expose] public def word {f : Ctx.Val (.word :: R) → Basis Q → t.Val Bool} (A : Fn (.word :: R) Q t f)
    (e : WExp R []) : Fn R Q t fun r => f (e.eval r .nil, r) :=
  ⟨A.G, .letR (.word e) A.circ, A.plain, fun F r => A.law F (e.eval r .nil, r)⟩

/-- Add one function, then another. -/
@[expose] public def xor (A : Fn R Q t f) (B : Fn R Q t f') : Fn R Q t fun r q => t.xor (f r q) (f' r q) where
  G := .prod A.G B.G
  circ := .seq (A.circ.subst (.cons (.var .z) (.cons (.sub (.var (.s .z)) .fst) (.inputs ..))) (distinct [_, _]))
    (B.circ.subst (.cons (.var .z) (.cons (.sub (.var (.s .z)) (.snd (.lit _))) (.inputs ..))) (distinct [_, _]))
  plain := by simp [A.plain, B.plain]
  law F r y q := by
    obtain ⟨_, hA⟩ := A.law F r y q
    obtain ⟨_, hB⟩ := B.law F r (t.xor y (f r q)) q
    exact ⟨_, by simp [hA, hB, Shape.xor_assoc]; rfl⟩

/-- Compute `f` on new wires, which `B` reads. -/
@[expose] public def bind {f : R.Val → Basis Q → s.Val Bool} {g : R.Val → Basis (s :: Q) → t.Val Bool} (A : Fn R Q s f)
    (B : Fn R (s :: Q) t g) : Fn R Q t fun r q => g r (f r q, q) where
  G := .prod s (.prod A.G B.G)
  circ :=
    let x : Wires R [] (t :: _ :: Q) s := .sub (.var (.s .z)) .fst
    let g : Wires R [] (t :: _ :: Q) (.prod A.G B.G) := .sub (.var (.s .z)) (.snd (.lit _))
    .seq (A.circ.subst (.cons x (.cons (g.sub .fst) (.inputs ..))) (distinct [_, _]))
      (B.circ.subst (.cons (.var .z) (.cons (g.sub (.snd (.lit _))) (.cons x (.inputs ..)))) (distinct [_, _, _]))
  plain := by simp [A.plain, B.plain]
  law F r y q := by
    obtain ⟨_, hA⟩ := A.law F r s.zero q
    obtain ⟨_, hB⟩ := B.law F r y (f r q, q)
    exact ⟨_, by simp [hA, hB]; rfl⟩

/-- The function of the wires `σ`. -/
@[expose] public def subst {f : R.Val → Basis Q' → t.Val Bool} (A : Fn R Q' t f) (σ : Args (Wires R [] Q) Q')
    (h : ∀ r w, σ.Distinct r w) : Fn R Q t fun r q => f r (σ.getBits r .nil q) where
  G := A.G
  circ := A.circ.subst (.cons (.var .z) (Args.cons (.var .z) σ.up).up) fun r w => ((h r w).cons_up _).cons_up _
  plain := by simp [A.plain]
  law F r y q := by
    obtain ⟨g, hA⟩ := A.law F r y (σ.getBits r .nil q)
    exact ⟨g, by simp [hA]⟩

/-- The function of the variables `σ`. -/
@[expose] public def on {f : R.Val → Basis Q' → t.Val Bool} (A : Fn R Q' t f) (σ : Args (Var Q) Q')
    (h : (σ.toList Var.ix).Nodup := by simp) : Fn R Q t fun r q => f r (σ.wires.getBits r .nil q) :=
  A.subst σ.wires (Args.distinct_wires h)

/-- Add to a part of the target. -/
@[expose] public def part {f : R.Val → Basis Q → s.Val Bool} (A : Fn R Q s f) (st : Step R [] t s)
    (h : ∀ r q y, st.put r .nil y (s.xor (st.get r .nil y) (f r q)) = t.xor y (f' r q)) : Fn R Q t f' where
  G := A.G
  circ := A.circ.subst (.cons (.sub (.var .z) st) (.cons (.var (.s .z)) (.inputs ..))) (distinct [_, _])
  plain := by simp [A.plain]
  law F r y q := by
    obtain ⟨g, hA⟩ := A.law F r (st.get r .nil y) q
    exact ⟨g, by simp [hA, h, -Step.get, -Step.put]⟩

/-- Add to the `m` bits from `o` on. -/
@[expose] public def «at» {f : R.Val → Basis Q → Fin m → Bool} (A : Fn R Q (.bits m) f) (o : ℕ) (h : o + m ≤ n) :
    Fn R Q (.bits n) fun r q => splice o (fun _ => false) (f r q) :=
  A.part (.slice m (.lit o h) .one) fun r q y => funext fun j => by
    simp only [Step.put, Step.get, Shape.xor, Ix.eval, splice, slice]; split <;> simp_all

end Fn

end Crypto.Lang
