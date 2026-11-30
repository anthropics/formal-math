/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Host
import Crypto.Lang.Laws
import Crypto.Lang.Tactic

/-! # Answers that forward the query to an oracle of the host -/

namespace Crypto.Lang

open ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape} {q ℓ m : ℕ}

/-- The first `a + b` words of a vector as a query and an answer. -/
@[expose] public def Var.exchange (v : Var W (.vec q)) (a b : ℕ) (h : a + b ≤ q) :
    Place R W W (.data (.block a b)) :=
  ((Place.var v).sub (.slice (a + b) (.lit 0 (by omega)) .one)).sub (.iso (.split a b .one))

/-- Pass the query found at the start of `v` on to `o`; the answer follows it. -/
@[expose] public def Clause.forward (v : Var W (.vec q)) (o : Ω) {a b : ℕ}
    (h : words (Θ.inW o) + words (Θ.outW o) ≤ q := by index_bound) (hb : b = Θ.outW o := by rfl)
    (z : Sz R W (words (Θ.inW o)) := by size_arg) : Clause Θ R W Q a b :=
  .code (.call o (v.exchange _ _ h) rfl rfl) (.w ((v.exchange _ _ h).sub (.snd z.cells))) (hb ▸ le_rfl)

theorem forward_answer (v : Var W (.vec q)) (o : Ω) (z h) {a b : ℕ} (hb : b = Θ.outW o) (r : R.Val) (u : BitVec a)
    (w₀ w : W.Val) {x : BitVec (Θ.inW o)}
    (hx : ∀ (j : ℕ) (h : j < words (Θ.inW o)), v.get w ⟨j, by omega⟩ = wordsOfBits _ x ⟨j, h⟩) :
    (Clause.forward (Q := Q) v o h hb z).den r u w₀ w = .ask (.call o) x fun y =>
        .done (y.cast hb.symm, v.set w (splice (words (Θ.inW o)) (v.get w) (wordsOfBits (words (Θ.outW o)) y))) := by
  subst hb
  simp only [Clause.forward, Clause.den, Var.exchange, den, Var.get_set]
  congr 1
  · rw [← bitsOfWords_words x]; exact congrArg _ (funext fun j => by simpa [slice] using hx j j.2)
  · funext y
    congr 2
    · refine (congrArg _ (funext fun j => ?_)).trans (bitsOfWords_words y)
      simp only [slice, splice, Shape.Iso.split_inv]
      rw [dite_eq_left (by simp)]; exact (congrArg _ (Fin.ext (by simp))).trans (Fin.append_right _ _ j)
    · congr 1; funext j; simp only [slice, splice, Shape.Iso.split_inv, Fin.append, Fin.addCases]; grind

/-- A forwarded call asks the same query, gives the same answer and changes the query area only. -/
public theorem Host.call_forward {ar : Arity Ω' Ξ'} (H : Host ar Θ R W ℓ m Q) {o : Ω'} {o' : Ω} {z h hb}
    (e : H.call o = .forward H.query o' h hb z) (ha : ar.inLen o = Θ.inW o') (r : R.Val) (x : BitVec (ar.inLen o))
    (w : W.Val) : (H.handler r).call o x w = .ask (.call o') (x.cast ha) fun y => .done (y.cast hb.symm,
      H.query.set w (splice (words (Θ.inW o')) (H.query.get (H.receive x w)) (wordsOfBits (words (Θ.outW o')) y))) := by
  rw [handler_call, e, forward_answer (x := x.cast ha) (hx := fun j hj => by simp [receive, splice, ha, hj]; rfl)]
  simp only [receive, Var.set_set]

end Crypto.Lang
