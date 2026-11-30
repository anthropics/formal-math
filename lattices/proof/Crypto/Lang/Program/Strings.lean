/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Poly
public import Crypto.Machine.ClassicalRun
import Crypto.Asm.Lift

/-! # Programs that return a string of bits

The program works in place. Its first variable is a counter, which ends with the number of bits of the result and is
moved to address register 2. The second lies at address 0; it holds the input at the start and the bits at the end. -/

namespace Crypto.Lang

open ITree Crypto.Comp Asm
open Prog (Store)
open scoped PolyBd

/-! ## A counter and the words at address 0 -/

/-- The address register of the first writable variable, if it has one. -/
def Env.counter (E : Env) : ℕ := match E.W with | .areg t :: _ => t | _ => 0

/-- The store holds the length and the words, at address 0. -/
public structure Returned {k : ℕ} (len : ℕ) (y : Fin k → Word) (D : Store) : Prop where
  length : D.aregs 2 = len
  address : D.aregs 0 = 0
  words : ∀ j, D.mem j.1 = y j

namespace Layout

variable {n k m stack : ℕ} {R W : Ctx} {L : Layout n R (.idx (k + 1) :: .vec m :: W)} {D r w}

/-- The counter is found in its register. -/
theorem Ready.aregs_counter (ready : L.Ready 0 [] stack 0 D r w) : D.aregs (L.env 0 []).counter = w.1.1 := by
  obtain ⟨_, _ | ⟨⟨⟩, _⟩⟩ := L
  exact ready.models.holdsW 0 0 Nat.one_pos

variable (lengths : L.r.cells = 0)
include lengths

/-- If the read-only variables take no cells, the words lie at address 0. -/
theorem Ready.mem_eq (ready : L.Ready 0 [] stack 0 D r w) (j : Fin m) : D.mem j = w.2.1 j := by
  obtain ⟨c, second⟩ := ready.inMem (.s .z)
  have zero : c.eval D.aregs = 0 := by
    have := ready.base (.s .z)
    rw [second, Layout.addr, lengths] at this
    obtain ⟨_, _ | ⟨⟨⟩, _ | ⟨⟨⟩, _⟩⟩, roomy⟩ := L
    exacts [this, nomatch roomy.near.2.2 (.s .z)]
  have := ready.models.holdsW 1 j (by simp [Ctx.sizeAt])
  rw [site, show List.getD _ 1 _ = _ from second, Loc.site, zero, Nat.zero_add] at this
  exact BitVec.eq_of_toNat_eq (this.trans (by simp [Ctx.flat, Kind.flat, Shape.flat]))

/-- At the start the counter is 0 and the words are the first ones of the memory. -/
public theorem exists_readW (μ : ℕ → Word) : ∃ w, L.readW μ = ((0 : Fin _), fun j : Fin m => μ j, w) := by
  obtain ⟨_, _ | ⟨⟨⟩, _ | ⟨⟨⟩, _⟩⟩, roomy⟩ := L
  exacts [⟨_, Prod.ext rfl (Prod.ext (by simp_all [Layout.readW]) rfl)⟩, nomatch roomy.near.2.2 (.s .z)]

end Layout

/-! ## The programs -/

/-- Programs without oracles and qubits that return a string of bits in `m n` words and take `N n` times polynomial
time; the programs that they host take at most `space`. -/
public structure StrAlg (m : ℕ → ℕ) (space : ℕ∞ := ⊤) (N : ℕ → ℕ := 1) : Type 1 where
  {R W : ℕ → Ctx}
  /-- the longest result -/
  bound : ℕ → ℕ
  layout : ∀ n, Layout n (R n) (.idx (bound n + 1) :: .vec (m n) :: W n)
  body : ∀ n, Stmt noOracle (R n) (.idx (bound n + 1) :: .vec (m n) :: W n) []
  poly : Stmt.Poly body space N := by poly_stmt
  polyBd_bound : PolyBd bound
  fits : ∀ n, bound n ≤ 64 * m n
  /-- the read-only variables are lengths -/
  lengths : ∀ n, (layout n).r.cells = 0 := by simp
  block : ∀ n, (layout n).block 0 = (layout 0).block 0 := by intros; kernel_rfl
  env : ∀ n, (layout n).env 0 [] = (layout 0).env 0 [] := by intros; kernel_rfl
  sizes : PolyBd fun n => (layout n).r.peak + (layout n).w.peak := by poly_static

namespace StrAlg

variable {m N : ℕ → ℕ} {space : ℕ∞} (P : StrAlg m space N)

/-- The program that forgets the length. -/
abbrev forget : PolyProgram (fun _ => noOracle) (fun _ => []) m N where
  main n := ⟨P.layout n, P.body n, .w (.var (.s .z))⟩
  poly := { P.poly with hosted _ := le_top }
  block := P.block
  env := P.env
  sizes := by simpa [static] using P.sizes

/-- The code as it is compiled at level `n`. -/
def codeAt (n : ℕ) : Code Empty Empty :=
  let E := (P.layout n).env 0 []
  ((P.layout n).block 0).andThen <| .seq ((P.body n).code E) <|
    .seq (.atom (.acopy 2 (.reg E.counter))) (.atom (.acopy 0 (.lit 0)))

/-- The code. -/
public def code : Code Empty Empty := P.codeAt 0

theorem codeAt_eq (n : ℕ) : P.codeAt n = P.code := by
  simp only [code, codeAt, P.block n, P.env n, P.poly.code n]

/-- It is classical. -/
public theorem classical_code : P.code.Classical := by simp [code, codeAt, Stmt.classical_code]

/-- The length and the words that the body returns on the input `l`. -/
@[expose] public noncomputable def den (n : ℕ) (l : List Word) :
    Comp noOracle (Fin (P.bound n + 1) × (Fin (m n) → Word)) :=
  (⟦P.body n⟧ ((P.layout n).readR (memOf l)) ((P.layout n).readW (memOf l))).map fun w => (w.1, w.2.1)

/-- It runs as its body, at about the cost and in the memory of the program that forgets the length. -/
theorem runs_codeAt (p : Prices Empty Empty) (n : ℕ) (l : List Word) :
    (P.codeAt n).Runs noOracle p (inMemory (.Iio (P.forget.main n).memory) (P.body n).hosted) 0 (.start [n] l)
      (P.den n l) fun out D k => Returned out.1 out.2 D ∧ k ≤ (P.forget.main n).cost p + P.bound n + 2 := by
  obtain ⟨D, load, ready⟩ := (P.layout n).exec 0 (P.body n).stack (Q := []) (C := .start [n] l) (wd := 0) rfl (by simp)
    le_rfl
  rw [memFrom_zero, mem_start] at ready
  have body := ready.runs (P.body n) le_rfl (A := .Iio (P.forget.main n).memory)
    (fun _ ha => (Layout.workspace_eq .. ▸ ha :).2) le_rfl p
  rw [place, show numQubits [] = 0 from rfl, placement_zero, rename_id] at body
  refine .map (load.runs (le_inMemory nofun zero_le) fun j hj => .seq_done (body.mono ?_))
  rintro w F j' ⟨⟨after, hj'⟩, -⟩
  have length := after.aregs_counter
  refine .atom_seq trivial (.atom trivial ⟨⟨by simpa using length, by simp, (after.mem_eq (P.lengths n) :)⟩, ?_⟩)
  have := (Prog.awt_le_self _).trans (Nat.le_of_lt_succ w.1.2)
  simp only [Atom.steps, Operand.eval_reg, Operand.eval_lit, show Prog.awt 0 = 0 from rfl, length, Main.cost,
    Layout.wrapCost, Layout.cost] at *
  omega

/-- It runs as its body, in polynomial memory. -/
public theorem runs (p : Prices Empty Empty) : ∃ B, PolyBd B ∧ ∀ n l,
    P.code.Runs noOracle p (inMemory (.Iio (B n)) space) 0 (.start [n] l) (P.den n l)
      fun out D k => Returned out.1 out.2 D ∧ k ≤ (N n + 1) * B n := by
  obtain ⟨B, hB, cost⟩ := P.forget.exists_cost_le
  obtain ⟨b, hb, calls⟩ := P.poly.bounded
  refine ⟨fun n => (P.forget.main n).peak + (B n + b n + (P.bound n + 2)),
    P.forget.polyBd_peak.add ((hB.add hb).add (P.polyBd_bound.add (.const 2))), fun n l => P.codeAt_eq n ▸
    (P.runs_codeAt p n l).use (le_inMemory (Set.Iio_subset_Iio (le_add_right (P.forget.main n).memory_le_peak))
      (P.poly.hosted n)) fun _ _ _ h _ => ⟨h.1, h.2.trans ?_⟩⟩
  have := cost n p
  have := Subsingleton.elim 1 p ▸ (calls n).calls
  nlinarith

end StrAlg

end Crypto.Lang
