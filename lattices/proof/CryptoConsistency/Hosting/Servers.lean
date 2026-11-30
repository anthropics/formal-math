/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Hosting.Call
public import Crypto.Comp.Eval
import Crypto.Machine.Footprint
import Crypto.Machine.Space
import Crypto.Words.Memory

/-! # Servers: programs that answer the queries of a guest

A query is answered by a call of a further program, the server (`answerBy`); `served` answers all names in this way. -/

namespace Crypto.Complexity.Hosting

open ITree Crypto.Comp Asm Asm.Code Lang
open Prog hiding Runs
open scoped PolyBd

variable {Ω Ξ Ω' Ξ' σ : Type} {Θ : QSig Ω Ξ} {μ : Meter}

/-! ## The server -/

section Server
variable [Fintype Ω] [Fintype Ξ] [DecidableEq Ω] [DecidableEq Ξ]

/-- Answer a query by a call of `A`, which is handed the names of the host; these are coins, if any. -/
public abbrev answerBy (emb : Ξ → Ω) (A : Prog Ω Ξ) : Code Ω Ξ (.binding false) :=
  .code (.host (ports fun _ => true) emb A .same .qsame ⟨.reg Reg.queryWords, .lit 1, .lit 0, .reg Reg.server⟩
    (.reg Reg.query))

/-- A name is answered by what the server delivers on the words of a query. These are the query if it has the
width of the table. -/
public theorem serves_answerBy {ar : Arity Ω Ξ} {X : Lengths} {n B B' : ℕ}
    (shape : Shaped ar (fun _ => true) (X.width.eval n)) {A : Prog Ω Ξ} {Θ' : QSig Ω' Ξ'} {H : Handler Θ' ar.qsig σ}
    (own : H.own = 0) {o : Ω'} (inW : Θ'.inW o ≤ X.width.eval n) (outW : words (Θ'.outW o) = 1) {q s D}
    (r : X.Loaded n D) (yields : ∀ l, (Θ'.inW o = X.width.eval n → l = toWords q) →
      ∃ g, A.Delivers μ ar.qsig (X.server.eval n) l g B ∧ H.call o q s = g.map (·, s))
    (le : callBound (Fintype.card Ω) (X.size n) B 0 + X.size n + 1 ≤ B') :
    Serves ar.qsig 0 (μ.writeSet B') H (X.query n) o q s D (fun _ E j => X.Loaded n E ∧ (μ = .steps → j ≤ B'))
      (answerBy ar.emb A) := by
  obtain ⟨g, run, e⟩ := yields (readWords (D.write (X.query n) (toWords q)).mem (X.query n) (words (X.width.eval n)))
    fun e => e ▸ length_toWords q ▸ readWords_writeAt ..
  have := words_mono inW
  have called := metered_call (C := D.write (X.query n) (toWords q)) (H := fwd _) (I := fun _ F => X.Loaded n F)
    (s₀ := ()) (N := X.size n) (fr := ⟨.reg Reg.queryWords, .lit 1, .lit 0, .reg Reg.server⟩) (b := .reg Reg.query)
    (r.width ▸ shape) ⟨r.query, r.queryWords, outW.symm, rfl, r.server⟩
    (by rw [show (D.write ..).aregs _ = _ from r.width]; simp only [Lengths.size, Lengths.answer]; omega) run
    { r with } (answering_fwd (B := 0))
  rw [simulate_fwd] at called
  refine .code (Meter.covers (by simp only [Lengths.size, Lengths.answer] at le; omega)) ?_
  rw [e, own]
  refine .map (called.of_map.use (μ.writeSet_mono (by omega)) ?_)
  rintro y _ j ⟨⟨read, F, ws, kept, rfl⟩, steps⟩ -
  exact ⟨read.trans (congrArg (readBits _ · _) kept.answer.symm), { kept with }, fun e => by have := steps e; omega⟩

/-- The call of a classical server is classical. -/
public theorem classical_answerBy {emb : Ξ → Ω} {A : Prog Ω Ξ} (h : A.Classical) : (answerBy emb A).Classical :=
  Code.Classical.host rfl h fun _ => id

end Server

/-- The server that returns the word 0: its registers start at 0. -/
public abbrev zeroWord : Prog Ω Ξ := .cons (.atom (.st 0 0)) .nil

/-- It does so on every input. -/
public theorem delivers_zeroWord {n : ℕ} {l : List Word} :
    zeroWord.Delivers μ Θ n l (.done (0 : Word)) (wt n + 1) := by
  have start := fp_start_level n l
  refine (Prog.Runs.with_space (R := fun y D j => y = D.result _ ∧ j ≤ 1) (.atom rfl (.done rfl ⟨?_, le_rfl⟩))).mono
    fun _ _ _ h => ⟨h.1.1, by cases μ <;> simp only [Meter.read] <;> omega⟩
  simp [Prog.Atom.act, Store.start, Store.result, readBits, readWords, wordsBits, wordsNum, words, wordBits, writeAt]

/-! ## A server for each name -/

/-- Under answers without memory that are given at once, a classical program that halts within the bound puts out its
result. -/
public theorem simulate_metered [DecidableEq Ω'] [DecidableEq Ξ'] {ar : Arity Ω' Ξ'} {O : Oracle ar} {R}
    {G : Prog Ω' Ξ'} (cl : G.Classical) (hO : ∀ o t q, O o t q = O o [] q) {n m T S l y}
    (h : ∀ r ∈ G.run ar O R [n] T l m, r.halted ∧ μ.read ⟨r.cost, r.space⟩ ≤ S ∧ r.out = y) :
    simulate (answeredBy (Θ := Θ) fun o q => .done (O o [] q)) 0 (metered μ ar.qsig G n m T S l) () =
      .done (y, ()) := by
  obtain ⟨r, hr⟩ := cl.exists_mem_run (O := O) (R := R)
  obtain ⟨halted, small, rfl⟩ := h r hr
  obtain ⟨e, value, cost, out⟩ := cl.eval_tree hr hO halted
  refine simulate_of_eval cl.metered ?_
  rw [eval_bind, value, Option.bind_some, ite_eq_left ((μ.read_mono cost).trans small), out, eval_done]

variable [Fintype Ω] [Fintype Ξ] [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω']
  [DecidableEq Ξ'] (X : Lengths)

/-- Run `G` on the input; `A o` answers its queries to `o`. -/
public abbrev served (coin : Ω' → Bool) (emb' : Ξ' → Ω') (G : Prog Ω' Ξ') (emb : Ξ → Ω) (A : Ω' → Prog Ω Ξ) :
    Code Ω Ξ :=
  host X.load point coin emb' (fun o => answerBy emb (A o)) (fun _ => .code skip) G

variable {X} in
/-- With classical servers, a classical guest stays classical. -/
public theorem classical_served {coin emb'} {G : Prog Ω' Ξ'} {emb} {A : Ω' → Prog Ω Ξ} (hG : G.Classical)
    (hA : ∀ o, (A o).Classical) : (served X coin emb' G emb A).assemble.Classical :=
  classical_host X.classical_load hG (fun o => classical_answerBy (hA o)) trivial

/-- The served guest puts out what it returns when its queries are answered by what the servers deliver, within a
polynomial bound on either meter. -/
public theorem tracks_served (coin emb') (G : Prog Ω' Ξ') (emb) (A : Ω' → Prog Ω Ξ) {Bg Ba : ℕ → ℕ} (hg : PolyBd Bg)
    (ha : PolyBd Ba) : ∃ B, PolyBd B ∧
    ∀ {μ} {ar : Arity Ω Ξ} {ar' : Arity Ω' Ξ'} {n l b} {g : Comp ar'.qsig (BitVec b)} {a},
      ar.emb = emb → ar'.emb = emb' → Shaped ar (fun _ => true) (X.width.eval n) → Shaped ar' coin (X.width.eval n) →
      X.bits.eval n = b →
      G.Delivers μ ar'.qsig (X.level.eval n) (readWords (memOf l) 0 (X.input.eval n)) g (Bg n) →
      (∀ o q l, (ar'.inLen o = X.width.eval n → l = toWords q) →
        (A o).Delivers μ ar.qsig (X.server.eval n) l (a o q) (Ba n)) →
      (served X coin emb' G emb A).assemble.Tracks μ ar.qsig 0 0 (.start [n] l)
        ((simulate (answeredBy a) 0 g ()).map (·.1)) Puts (B n) := by
  have := X.polyBd_size
  refine ⟨_, polyBd_hostBound (served X coin emb' G emb A) (Fintype.card Ω') .var X.polyBd_loadCost hg
    (Bh := fun n => callBound (Fintype.card Ω) (X.size n) (Ba n) 0 + X.size n + 1)
    (by simp only [callBound]; poly_bd), ?_⟩
  rintro μ ar ar' n l b g a rfl rfl coins shape bits guest server
  refine tracks_host (prepares_load X _ _) shape bits concludes_point (fun _ e => e ▸ guest) rfl
    (fun _ => ⟨fun _ => by ext; simp [dests], fun _ => rfl⟩) fun D _ r =>
    ⟨fun _ => X.Loaded n, r, fun _ _ h => h.toEnding,
      fun o q _ _ r => serves_answerBy coins rfl ?_ ?_ r (fun l e => ⟨_, server o q l e, rfl⟩) le_rfl,
      fun _ _ _ r => .qcode (.skip ⟨r, fun _ => Nat.le_add_left ..⟩) rfl ⟨r, rfl⟩⟩
  · exact (shape o).1.trans_le (by split <;> simp)
  · exact (congrArg words (shape o).2).trans (by split <;> decide)

end Crypto.Complexity.Hosting
