/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Layout
public import Crypto.Lang.Compile
public import Crypto.Lang.SameCode
public import Crypto.Lang.Behaves
public import Crypto.Asm.Near
import Crypto.Util.ByRecursor

/-! # Whole programs: at one level, and one text for all levels -/

namespace Crypto

open Asm ITree Crypto.Comp Lang
open Prog (wt)

variable {Ω Ξ : Type}

namespace Lang

section

variable {Θ : QSig Ω Ξ} {n m : ℕ} {R W : Ctx} {Q : List Shape} {room : ℕ∞}

/-- A program at level `n` whose result is `m` words. -/
public structure Main (Θ : QSig Ω Ξ) (n : ℕ) (Q : List Shape) (m : ℕ) : Type 1 where
  {R W : Ctx}
  layout : Layout n R W
  body : Stmt Θ R W Q
  result : Src R W (.vec m)

eager_def
/-- The layout, then `c`, then the return of `p`. -/
@[expose] public def Layout.wrap (L : Layout n R W room) (o : ℕ) (Q : List Shape) (c : Code Ω Ξ)
    (p : Src R W (.vec m)) : Code Ω Ξ :=
  (L.block o).andThen (.seq c (p.ret (L.env o Q)).code)

/-- The steps around `c`. -/
@[expose] public def Layout.wrapCost (L : Layout n R W room) (o : ℕ) (Q : List Shape) (p : Src R W (.vec m)) : ℕ :=
  L.cost o + (p.ret (L.env o Q)).cost ((L.bounds o Q).upTo p.demand.peak) p.demand.addend

@[simp] public theorem Layout.avoids_wrap (L : Layout n R W room) (o : ℕ) (Q : List Shape) (c : Code Ω Ξ)
    (p : Src R W (.vec m)) (q h) : (L.wrap o Q c p).Avoids q h ↔ c.Avoids q h := by
  simp [wrap]

namespace Main

variable (M : Main Θ n Q m)

eager_def
/-- The code. -/
@[expose] public def code : Code Ω Ξ := M.layout.wrap 0 Q (M.body.code (M.layout.env 0 Q)) M.result

/-- Its steps at the prices `p`. -/
@[expose] public def cost (p : Prices Ω Ξ) : ℕ :=
  M.layout.wrapCost 0 Q M.result + M.body.cost p (M.layout.env 0 Q) (M.layout.bounds 0 Q)

/-- The cells of the read-only variables, which come first. -/
@[expose] public def readOnly : ℕ := M.layout.r.cells

/-- The memory it uses. -/
@[expose] public def memory : ℕ := M.layout.top 0 + M.body.stack

/-- The meaning, from the memory `μ`. -/
@[expose] public noncomputable def den (μ : ℕ → Word) : Comp Θ (Fin m → Word) :=
  (⟦M.body⟧ (M.layout.readR μ) (M.layout.readW μ)).map fun w => M.result.get (M.layout.readR μ) w w

end Main

end

/-- A program for each level, all with the same code. -/
public structure Program (Θ : ℕ → QSig Ω Ξ) (Q : ℕ → List Shape) (m : ℕ → ℕ) : Type 1 where
  main : ∀ n, Main (Θ n) n (Q n) (m n)
  code : Code Ω Ξ := (main 0).code
  uniform : ∀ n, (main n).code = code := by same_code
  wires : ∀ n, (Q n).length ≤ 1 := by simp

namespace Program

variable {Θ : ℕ → QSig Ω Ξ} {m : ℕ → ℕ} {Q : ℕ → List Shape} (P : Program Θ Q m) (n : ℕ)

/-- The text. -/
@[expose] public def prog : Prog Ω Ξ := P.code.assemble

public theorem avoids_code : P.code.Avoids (Q 0 = []) ⊤ :=
  P.uniform 0 ▸ (Layout.avoids_wrap ..).2 (Stmt.avoids_code ..)

/-- Without wires it has no quantum instruction. -/
public theorem classical (h : Q 0 = []) : P.prog.Classical :=
  Code.Classical.assemble (P.avoids_code.mono (fun _ => h) bot_le)

/-- The time at the prices `p`: the text, the qubits, the level, the steps. -/
@[expose] public def time (p : Prices Ω Ξ) : ℕ := P.code.overhead + numQubits (Q n) + wt n + (P.main n).cost p

end Program

end Lang

end Crypto
