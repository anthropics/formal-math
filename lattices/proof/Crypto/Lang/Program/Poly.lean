/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Time
public import Crypto.Words.PolyBd
public import Crypto.Lang.Measured
public import Crypto.Lang.Program.Sound
import Crypto.Machine.Paths

/-! # Polynomial time

A family of statements, one for each level, is polynomial if all have the same code and their static measures are
polynomially bounded; the time may have a further factor. The tactic `poly_stmt` proves this by `same_code`, the set
`static` and `poly_bd`. -/

namespace Crypto

open Asm PolyBd Lang

public theorem PolyBd.opCost {f : ℕ → ℕ} (hf : PolyBd f) : PolyBd fun n => opCost (f n) := by
  unfold Asm.opCost; poly_bd

public theorem PolyBd.addendOps {f : ℕ → ℕ} (hf : PolyBd f) : PolyBd fun n => addendOps (f n) :=
  (hf.add (const 1)).of_le fun _ => addendOps_le _

public theorem PolyBd.blockCost {b : ℕ → Block} {f g : ℕ → ℕ} (hb : ∀ n, b n = b 0) (hf : PolyBd f) :
    PolyBd fun n => (b n).cost (f n) (g n) :=
  (((const (b 0).length).mul hf.addendOps).mul hf.opCost).of_le fun n =>
    ((b n).cost_mono le_rfl).trans ((b n).cost_le le_rfl (hb n ▸ le_rfl) _)

/-- The counts are finite and polynomially bounded. -/
@[expose] public def PolyCount (f : ℕ → ℕ∞) : Prop := ∃ g, PolyBd g ∧ ∀ n, f n ≤ g n

namespace PolyCount

variable {f g : ℕ → ℕ∞}

theorem of_le (hg : PolyCount g) (h : ∀ n, f n ≤ g n) : PolyCount f :=
  hg.imp fun _ => .imp_right fun b n => (h n).trans (b n)

public theorem cast {f : ℕ → ℕ} (h : PolyBd f) : PolyCount fun n => f n := ⟨f, h, fun _ => le_rfl⟩

/-- The numeral 0, under the name by which `poly_bd` looks for it. -/
public theorem ofNat : PolyCount fun _ => 0 := cast (.const 0)

public theorem add : PolyCount f → PolyCount g → PolyCount fun n => f n + g n
  | ⟨_, ha, a⟩, ⟨_, hb, b⟩ => ⟨_, ha.add hb, fun n => (add_le_add (a n) (b n)).trans_eq (Nat.cast_add ..).symm⟩

public theorem mul : PolyCount f → PolyCount g → PolyCount fun n => f n * g n
  | ⟨_, ha, a⟩, ⟨_, hb, b⟩ => ⟨_, ha.mul hb, fun n => (mul_le_mul' (a n) (b n)).trans_eq (Nat.cast_mul ..).symm⟩

public theorem max (hf : PolyCount f) (hg : PolyCount g) : PolyCount fun n => max (f n) (g n) :=
  (hf.add hg).of_le fun _ => max_le le_self_add le_add_self

public theorem ite {c : ℕ → Prop} [DecidablePred c] (hf : PolyCount f) (hg : PolyCount g) :
    PolyCount fun n => if c n then f n else g n :=
  (hf.max hg).of_le fun n => by split <;> simp

public theorem finsum {ι : Type} (s : Finset ι) {g : ℕ → ι → ℕ∞} (h : ∀ i, PolyCount (g · i)) :
    PolyCount fun n => ∑ i ∈ s, g n i := by
  classical
  induction s using Finset.induction with
  | empty => exact ofNat
  | insert _ _ new ih => simpa only [Finset.sum_insert new] using (h _).add ih

end PolyCount

namespace Lang

attribute [static] Home.peak Homes.peak numQubits

/-- Proves a polynomial bound on static measures of expressions. -/
scoped macro "poly_static" : tactic => `(tactic| ((try simp only [static]); poly_bd))

variable {Ω Ξ : Type}

namespace Stmt

variable {Θ : ℕ → QSig Ω Ξ} {R W : ℕ → Ctx} {Q : ℕ → List Shape} {S : ∀ n, Stmt (Θ n) (R n) (W n) (Q n)}

/-- One code for all levels and polynomial bounds, for operations and calls `N n` times a polynomial; hosted programs
take at most `space`. -/
public structure Poly (S : ∀ n, Stmt (Θ n) (R n) (W n) (Q n)) (space : ℕ∞ := ⊤) (N : ℕ → ℕ := 1) : Prop where
  code : ∀ n, (S n).code = (S 0).code
  bounded : ∃ b, PolyBd b ∧ ∀ n, (S n).Measured (N n * b n) (N n * b n) (b n) (b n) (b n)
  hosted : ∀ n, (S n).hosted ≤ space

namespace Poly

variable {space : ℕ∞}

public theorem intro (code : ∀ n, (S n).code = (S 0).code) (ops : PolyCount fun n => (S n).ops)
    (h : PolyBd fun n => (S n).calls 1 + (S n).peak + (S n).stack + (S n).ancillas)
    (hosted : ∀ n, (S n).hosted ≤ space) : Poly S space :=
  have ⟨_, ho, ops⟩ := ops
  ⟨code, ⟨_, ho.add h, fun n =>
    ⟨(ops n).trans (Nat.cast_le.2 (by simp)), by simp; omega, by omega, by omega, by omega⟩⟩, hosted⟩

variable (h : Poly S space)

include h in
public theorem fits : ∃ b, PolyBd b ∧ ∀ n, (S n).Fits (b n) (b n) :=
  h.bounded.imp fun _ => .imp_right fun bound n => Measured.fits (by simpa using bound n)

/-- The measures that are numbers. -/
public inductive Count : Type where
  | ops | calls | peak | stack | ancillas

/-- The measures of a family under names that the set `static` does not evaluate. -/
public def measure (_ : Poly S space) (i : Count) (n : ℕ) : ℕ :=
  match i with
  | .ops => (S n).ops.toNat
  | .calls => (S n).calls 1
  | .peak => (S n).peak
  | .stack => (S n).stack
  | .ancillas => (S n).ancillas

@[inherit_doc measure] public def hosting (_ : Poly S space) (n : ℕ) : ℕ∞ := (S n).hosted

public theorem measures (n : ℕ) : (S n).ops = h.measure .ops n ∧ (S n).calls 1 = h.measure .calls n ∧
    (S n).peak = h.measure .peak n ∧ (S n).stack = h.measure .stack n ∧ (S n).ancillas = h.measure .ancillas n ∧
    (S n).hosted = h.hosting n :=
  have ⟨_, _, fits⟩ := h.fits
  ⟨(ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (fits n).ops)).symm, rfl, rfl, rfl, rfl, rfl⟩

public theorem hosting_le (n : ℕ) : h.hosting n ≤ space := h.hosted n

public theorem _root_.Crypto.PolyBd.measure (i : Count) : PolyBd fun n => h.measure i n := by
  obtain ⟨b, hb, fits⟩ := h.fits
  refine hb.of_le fun n => ?_
  cases i
  exacts [Nat.cast_le.1 ((h.measures n).1 ▸ (fits n).ops), (fits n).calls, (fits n).peak, (fits n).stack,
    (fits n).ancillas]

end Poly

end Stmt

open Lean Meta Elab Tactic in
/-- Proves `Stmt.Poly`; a family that a hypothesis calls polynomial is not unfolded. -/
scoped elab "poly_stmt" : tactic => do
  evalTactic (← `(tactic| intros))
  let mut measures : Array Ident := #[]
  for d in ← withMainContext getLCtx do
    let type ← instantiateMVars d.type
    if type.getForallBody.cleanupAnnotations.isAppOf ``Stmt.Poly && !d.isImplementationDetail then
      let name ← mkFreshUserName `measures
      liftMetaTactic1 fun g => g.withContext <| forallTelescope type fun xs _ => do
        let fact (c : Name) := do mkLambdaFVars xs (← mkAppM c #[mkAppN d.toExpr xs])
        let (code, measures) := (← fact ``Stmt.Poly.code, ← fact ``Stmt.Poly.measures)
        return (← (← g.note (← mkFreshUserName `code) code).2.note name measures).2
      measures := measures.push (mkIdent name)
  evalTactic (← `(tactic|
    (refine .intro (by same_code) ?_ ?_ (by first | exact fun _ => le_top | (intro; repeat' first
        | simp only [static, Stmt.Poly.hosting_le, max_le_iff, Finset.sup_le_iff, zero_le, le_refl, implies_true,
            and_self, $[$measures:ident],*]
        | split))
     all_goals (try simp only [static, $[$measures:ident],*]) <;> poly_bd)))

section
variable {Θ : ℕ → QSig Ω Ξ} {R W : ℕ → Ctx} {Q : ℕ → List Shape} {S T U : ∀ n, Stmt (Θ n) (R n) (W n) (Q n)}
  {space : ℕ∞}

public theorem Stmt.Poly.skip : Poly (fun n => (.skip : Stmt (Θ n) (R n) (W n) (Q n))) space := by poly_stmt

public theorem Stmt.Poly.seq (hS : Poly S space) (hT : Poly T space) : Poly (fun n => (S n).seq (T n)) space := by
  poly_stmt

/-- A statement, a loop of at most `N n` turns, a statement. -/
public theorem Stmt.Poly.loop {N : ℕ → ℕ} {c : ∀ n, Cond (R n) (W n)}
    {ends : ∀ n r w, EndsWithin ((c n).eval r) (⟦T n⟧ r) (N n) w} (hS : Poly S space) (hT : Poly T space)
    (hU : Poly U space) (hc : PolyBd fun n => (c n).demand.work.ops + (c n).demand.peak)
    (guard : ∀ n E, (c n).guard E = (c 0).guard E := by intros; kernel_rfl) :
    Poly (fun n => (S n).seq ((«while» (c n) (T n) (N n) (ends n)).seq (U n))) space (N · + 1) := by
  obtain ⟨x, hx, first⟩ := hS.fits
  obtain ⟨y, hy, turn⟩ := hT.fits
  obtain ⟨z, hz, last⟩ := hU.fits
  let v n := (c n).demand.work.ops + (c n).demand.peak + 1
  refine ⟨fun n => funext fun E => by simp only [«while», Stmt.code, guard n, hS.code n, hT.code n, hU.code n],
    ⟨fun n => v n + x n + y n + z n, (((hc.add (.const 1)).add hx).add hy).add hz, fun n => ?_⟩,
    fun n => max_le (hS.hosted n) (max_le (hT.hosted n) (hU.hosted n))⟩
  have fits : Fits (Stmt.seq (S n) _) (v n + x n + y n + z n) _ := .seq ((first n).mono le_rfl (by omega))
    (.seq (.while (hn := ends n) (v := v n) ((turn n).mono le_rfl (by omega))
        (by simp only [Work.within_same, Work.add_ops, Work.copyFree_ops, v]; omega))
      ((last n).mono le_rfl (by omega)))
  have total : x n + ((v n + y n) * (N n + 1) + z n) ≤ (N n + 1) * (v n + x n + y n + z n) := by nlinarith
  -- The stack and the further qubits do not grow with the turns.
  have := (first n).stack; have := (turn n).stack; have := (last n).stack
  have := (first n).ancillas; have := (turn n).ancillas; have := (last n).ancillas
  refine ⟨fits.ops.trans (Nat.cast_le.2 total), fits.calls.trans total, fits.peak, ?_, ?_⟩ <;>
    simp only [«while», Stmt.stack, Stmt.ancillas] <;> omega

end

/-! ## Whole programs -/

/-- A program for every level that runs in `N n` times polynomial time. -/
public structure PolyProgram (Θ : ℕ → QSig Ω Ξ) (Q : ℕ → List Shape) (m : ℕ → ℕ) (N : ℕ → ℕ := 1) : Type 1 where
  main : ∀ n, Main (Θ n) n (Q n) (m n)
  poly : Stmt.Poly (fun n => (main n).body) ⊤ N := by poly_stmt
  block : ∀ n, (main n).layout.block 0 = (main 0).layout.block 0 := by intros; kernel_rfl
  env : ∀ n, (main n).layout.env 0 (Q n) = (main 0).layout.env 0 (Q 0) := by intros; kernel_rfl
  ret : ∀ n E, (main n).result.ret E = (main 0).result.ret E := by intros; kernel_rfl
  sizes : PolyBd fun n =>
    (main n).layout.r.peak + (main n).layout.w.peak + (main n).result.demand.peak + numQubits (Q n) := by poly_static
  wires : ∀ n, (Q n).length ≤ 1 := by simp

namespace PolyProgram

variable {Θ : ℕ → QSig Ω Ξ} {Q : ℕ → List Shape} {m N : ℕ → ℕ} (P : PolyProgram Θ Q m N)

/-- As a program. -/
@[expose] public def program : Program Θ Q m where
  main := P.main
  uniform n := by simp only [Main.code, Layout.wrap, P.block n, P.env n, P.ret n, P.poly.code n]
  wires := P.wires

public theorem polyBd_peak : PolyBd fun n => (P.main n).peak :=
  have ⟨_, hb, h⟩ := P.poly.bounded
  (P.sizes.add ((const 3).mul hb)).of_le fun n => by
    have := (h n).stack; have := (h n).ancillas; have := (h n).peak
    simp only [Main.peak]; omega

/-- The steps besides the calls. -/
public theorem exists_cost_le :
    ∃ B, PolyBd B ∧ ∀ n p, (P.main n).cost p ≤ (N n + 1) * B n + (P.main n).body.calls p := by
  obtain ⟨b, hb, h⟩ := P.poly.bounded
  refine ⟨_, (((const (P.main 0).setup).mul P.polyBd_peak.addendOps).add hb).mul P.polyBd_peak.opCost, fun n p => ?_⟩
  refine ((P.main n).cost_le (k := (P.main 0).setup) (by simp only [Main.setup, P.block n, P.env n, P.ret n, le_refl])
    (h n).ops le_rfl _).trans (Nat.add_le_add_right ?_ _)
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by rw [Nat.add_one_mul, Nat.mul_add]; omega)

variable (P : PolyProgram Θ Q m)

public theorem polyBd_cost {p : ℕ → Prices Ω Ξ} (hp : PolyBd fun n => (P.main n).body.calls (p n)) :
    PolyBd fun n => (P.main n).cost (p n) :=
  have ⟨_, hB, h⟩ := P.exists_cost_le
  (((const 2).mul hB).add hp).of_le fun n => h n _

public theorem polyBd_calls : PolyBd fun n => (P.main n).body.calls 1 :=
  have ⟨_, hb, h⟩ := P.poly.fits
  hb.of_le fun n => (h n).calls

public theorem polyBd_time {p : ℕ → Prices Ω Ξ} (hp : PolyBd fun n => (P.main n).body.calls (p n)) :
    PolyBd fun n => P.program.time n (p n) :=
  (((const _).add (P.sizes.of_le fun _ => Nat.le_add_left ..)).add
    (((const 1).add var.awt).of_le fun _ => le_add_tsub)).add (P.polyBd_cost hp)

/-- Without qubits at the start and at prices 1, the run in polynomial time is the denotation. -/
public theorem exists_timed [DecidableEq Ω] [DecidableEq Ξ] {ar : ℕ → Arity Ω Ξ}
    (P : PolyProgram (fun n => (ar n).qsig) Q m) (hQ : ∀ n, numQubits (Q n) = 0) (price : ∀ n, (ar n).prices = 1) :
    ∃ c, ∀ n, P.program.prog.Within (ar n) [n] 0 (Crypto.poly c n) ∧ ∀ l b, words b ≤ m n →
      P.program.prog.timed (ar n) [n] 0 (Crypto.poly c n) l b = ((P.main n).den (memOf l)).map (bitsOfWords b) := by
  obtain ⟨c, hc⟩ := (P.polyBd_time (p := fun n => (ar n).prices) (by simpa only [price] using P.polyBd_calls)).le_poly
  refine ⟨c, fun n => ?_⟩
  have within := (P.program.within n).mono (hc n)
  rw [← hQ n]
  exact ⟨within, fun _ _ hb => (P.program.computes n).timed_eq within trivial (hc n) hb⟩

/-- The same with the number of oracle calls. -/
public theorem exists_uses [DecidableEq Ω] [DecidableEq Ξ] [Fintype Ω] [Fintype Ξ] {ar : ℕ → Arity Ω Ξ}
    (P : PolyProgram (fun n => (ar n).qsig) Q m) (hQ : ∀ n, numQubits (Q n) = 0)
    (price : ∀ n, (ar n).prices = 1) {counted : Ω → Bool} {q : ℕ → ℕ}
    (calls : ∀ n, (P.main n).body.calls ((ar n).counting counted) ≤ q n) :
    ∃ c, ∀ n, P.program.prog.Uses (ar n) [n] { time := Crypto.poly c n, queries := q n } counted ∧
      ∀ l b, words b ≤ m n → P.program.prog.timed (ar n) [n] 0 (Crypto.poly c n) l b =
        ((P.main n).den (memOf l)).map (bitsOfWords b) := by
  obtain ⟨c, timed⟩ := P.exists_timed hQ price
  refine ⟨c, fun n => ⟨Prog.uses_queries_iff.2 ⟨(timed n).1, ?_, Prog.depthWithin_top⟩, (timed n).2⟩⟩
  exact hQ n ▸ (P.program.computes n).counted fun _ => ITree.all_map.2 ((Stmt.calls_le ..).mono (calls n))

end PolyProgram

end Lang

end Crypto
