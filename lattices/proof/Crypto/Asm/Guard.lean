/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Arith

/-! # Conditions as code -/

namespace Crypto.Asm

/-- A condition as code: after `pre`, it holds if `test` does (`pos`) or if `test` does not. -/
public structure Guard : Type where
  pre : Block
  test : Test
  pos : Bool

namespace Guard

/-- The negation. -/
@[expose] public def not (g : Guard) : Guard := { g with pos := !g.pos }

/-- A condition known at compile time. -/
@[expose] public def const (b : Bool) : Guard := ⟨[], .never, !b⟩

/-- The low word of `e` is zero. -/
@[expose] public def zero (td ta : ℕ) : Arith → Guard
  | .lit n => const (n % 2 ^ wordBits = 0)
  | .reg r => ⟨[], .zero r, true⟩
  | e => ⟨e.toD td (td + 1) ta, .zero td, true⟩

/-- `x = y` -/
@[expose] public def eq (td ta : ℕ) (x y : Arith) : Guard :=
  if x.isWord && y.isWord then zero td ta (match y with | .lit 0 => x | _ => .mkOp .xor x y)
  else ⟨(x.addr td ta).1 ++ (y.addr td (ta + 1)).1, .eq (x.addr td ta).2 (y.addr td (ta + 1)).2, true⟩

/-- `x < y` -/
@[expose] public def lt (td ta : ℕ) (x y : Arith) : Guard :=
  if x.isWord && y.isWord then (zero td ta (.mkOp .ult x y)).not else (eq td ta (y.mkSub x) (.lit 0)).not

/-- `c₁` if the condition holds, else `c₂`. -/
@[expose] public def ite {Ω Ξ : Type} (g : Guard) (c₁ c₂ : Code Ω Ξ) : Code Ω Ξ :=
  g.pre.andThen <| match g.test, (if g.pos then (c₁, c₂) else (c₂, c₁)) with
    | .never, (_, c) => c
    | t, (.skip, c) => .ifNot t c
    | t, (c, c') => .ite t c c'

public theorem avoids_ite {Ω Ξ : Type} (g : Guard) {c₁ c₂ : Code Ω Ξ} {q n} (h₁ : c₁.Avoids q n)
    (h₂ : c₂.Avoids q n) : (g.ite c₁ c₂).Avoids q n := by
  have h : (if g.pos then (c₁, c₂) else (c₂, c₁)).1.Avoids q n ∧
      (if g.pos then (c₁, c₂) else (c₂, c₁)).2.Avoids q n := by split <;> exact ⟨‹_›, ‹_›⟩
  rw [ite, Block.avoids_andThen]
  split <;> simp_all

/-- The steps before either branch, and the jump after one, at bounds `T`, `N`. -/
@[expose] public def cost (g : Guard) (T N : ℕ) : ℕ :=
  g.pre.cost T N + match g.test with | .never => 0 | _ => 2

public theorem le_cost (g : Guard) (T N : ℕ) : g.pre.cost T N + g.test.size + g.test.size ≤ g.cost T N := by
  unfold cost; cases g.test <;> rfl

/-- The steps outside the branch taken when the condition is `b`; `skip`: the other is empty. -/
@[expose] public def around (g : Guard) (T N : ℕ) (b skip : Bool) : ℕ :=
  g.cost T N - bif b == g.pos || skip then g.test.size else 0

/-- The steps of a conditional whose branches take `n₁`, `n₂` steps and are empty if `s₁`, `s₂`. -/
@[expose] public def choose (g : Guard) (T N : ℕ) (s₁ s₂ : Bool) (n₁ n₂ : ℕ) : ℕ :=
  match g.test with
  | .never => g.cost T N + bif g.pos then n₂ else n₁
  | _ => max (g.around T N true s₂ + n₁) (g.around T N false s₁ + n₂)

public theorem around_le_succ (g : Guard) (T N : ℕ) : g.around T N true false ≤ g.around T N false false + 1 := by
  have : g.test.size ≤ 1 := by cases g.test <;> simp [Test.size]
  unfold around; cases g.pos <;> simp <;> omega

public theorem choose_le {g : Guard} {T N n₁ n₂ : ℕ} {s₁ s₂ : Bool} :
    g.choose T N s₁ s₂ n₁ n₂ ≤ g.cost T N + max n₁ n₂ := by
  unfold choose around; split
  · cases g.pos <;> simp
  · omega

end Guard

end Crypto.Asm
