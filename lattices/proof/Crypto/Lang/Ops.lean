/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Ops.Work
public import Crypto.Lang.Compile
public meta import Crypto.Lang.Tactic
import Crypto.Util.ByRecursor
public import CryptoMeta.Fields

/-! # Counting elementary operations

`S.ops` depends on neither the environment nor the address bounds. With addresses and naturals below `T` the steps are
at most `S.copies * copyCost T + S.ops * 30` plus the prices of the calls: only a copy of an address pays for its words.
Arithmetic on operands at most `N` counts for `addendOps N`. -/

namespace Crypto

open Prog (awt)

namespace Lang

open Asm Arith
open Magnitude (num)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W R' W' : Ctx} {Q Q' : List Shape} {E : Env} {A : Bounds}
  {s t : Shape} {n T stack anc : ℕ} {α : Type}
  [Add α] [Mul α] [Max α] [Min α] [Magnitude α]

/-- The code that moves the wires `Q` past the new ones and passes their number. -/
@[expose] public def freshDemand (Q : List Shape) (z : Sz R W n) (ν : Numbers α R W := by exact .self) : Demand α :=
  ⟨2 * Q.length * (z.e.ops + 2) + 2 * z.e.ops, false, z.e.peak ν, z.e.addend true ν⟩

/-- The operations that allocate and release `n` qubits. -/
@[expose] public def allocOps (n : α) : α := num 4 + num 3 * Magnitude.words n

/-- The code that stores the outcome of a measurement. -/
@[expose] public def Path.outcome {k₀ k} (p : Path R W k₀ k) (ν : Numbers α R W := by exact .self) : Demand α :=
  { p.demand ν with size := 2 * ((p.demand ν).size + 1) + 1 }

/-! ## Statements -/

namespace Stmt

by_recursor
/-- A bound on the naturals it handles, addresses of its variables aside. -/
@[expose] public def peak : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → ℕ
  | _, _, _, skip => 0
  | _, _, _, seq s t => max s.peak t.peak
  | _, _, _, set p e => max p.path.demand.peak e.demand.peak
  | _, _, _, ite c s t => max c.demand.peak (max s.peak t.peak)
  | _, _, _, narrow z s t => max (belowCond z).demand.peak (max s.peak t.peak)
  | _, _, _, letR e s | _, _, _, letW e s => max e.demand.peak s.peak
  | _, _, _, invoke σ _ s => max σ.setup.peak s.peak
  | _, _, _, each c σ _ s stop => stop.elim id (max ·.demand.peak) (max (σ.setup c).peak s.peak)
  | _, _, _, call _ p .. => p.path.demand.peak
  | _, _, _, gate _ q _ => (gateDemand q).peak
  | _, _, _, qcall _ q _ _ => q.path.demand.peak
  | _, _, _, measure p q => max p.path.demand.peak q.path.demand.peak
  | _, _, _, fresh _ z _ _ t => max z.e.peak t.peak
  | _, _, _, prim P => P.peak
termination_by structural _ _ _ s => s

by_recursor
/-- The elementary operations of a run, where arithmetic on addresses up to `N` counts `addendOps N`; `⊤` if some
primitive does not state its own. -/
@[expose] public def work : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → Work ℕ∞
  | _, _, _, skip => 0
  | _, _, _, seq s t => s.work + t.work
  | _, _, _, set p e => .cast ((e.storing p.path.demand).work + .copyFree (e.fill p.path.demand.size))
  | _, _, _, ite c s t => c.demand.work + max s.work t.work
  | _, _, _, narrow z s t => (belowCond z).demand.work + max s.work t.work
  | _, _, _, letR e s | _, _, _, letW e s => e.declareWork + s.work
  | _, _, _, invoke σ _ s => σ.setup.work + s.work
  | _, _, _, each (n := n) c σ _ s stop =>
    stop.elim id (fun t x => t.exitWork n + x) ((σ.setup c).work + n • ((σ.round c).work + s.work))
  | _, _, _, call (a := a) (b := b) _ p .. => .cast (p.path.address.work + .copyFree (a + b + 1))
  | _, _, _, gate _ q _ => .cast ((gateDemand q).work + .copyFree 1)
  | _, _, _, qcall o q _ _ => .cast (q.path.address.work + .copyFree (words (Θ.a o) + words (Θ.b o) + 1))
  | _, _, _, measure p q => .cast (q.path.address.work + .copyFree 1 + p.path.outcome.work)
  | _, _, Q, fresh s z _ _ t => .cast ((freshDemand Q z).work + .copyFree (allocOps s.size)) + t.work
  | _, _, _, prim P => P.work
termination_by structural _ _ _ s => s

/-- Their number. -/
@[expose] public def ops (S : Stmt Θ R W Q) : ℕ∞ := S.work.ops

/-- The number of those that may copy an address. -/
@[expose] public def copies (S : Stmt Θ R W Q) : ℕ∞ := S.work.copies

public theorem work_ops (S : Stmt Θ R W Q) : S.work.ops = S.ops := rfl

public theorem work_copies (S : Stmt Θ R W Q) : S.work.copies = S.copies := rfl

end Stmt

open Lean Meta Simp in
/-- One step on a measure of a statement: its equation, a lemma of the set, or an unfolding; `field`: the measure is
this field of `work`. -/
public meta partial def measureStep (field : Option Name) (e : Expr) : SimpM Simp.Step := do
  let .app μ S ← instantiateMVars e | return .continue
  if ← isConstructorApp S then
    let r ← unfoldAtConstructor (if field.isSome then mkAppN (mkConst ``Stmt.work) e.getAppArgs else e)
    let r ← if S.isAppOf ``Stmt.prim then whnfFields r else pure r
    return .visit { expr := ← field.elim (pure r) (mkAppM · #[r]) }
  for (c, thm) in [(``ite, ``apply_ite), (``dite, ``apply_dite)] do
    if S.isAppOfArity c 5 then
      let pf ← mkAppOptM thm (#[none, none, some μ] ++ (S.getAppArgs.extract 1).map some)
      return .visit { expr := ← Core.betaReduce (← inferType pf).appArg!, proof? := pf }
  let contexts := (← whnfR (← inferType S)).getAppArgs.extract 3
  let e := mkApp (mkAppN (μ.getBoundedAppFn 3) contexts) S
  for thms in (← readThe Simp.Context).simpTheorems do
    if let some r ← Simp.rewrite? e thms.post thms.erased "post" false then return .visit r
  let S' ← whnfFields S
  let some S' ← if S' == S then withDefault (unfoldDefinition? S) else pure S' | return .continue
  measureStep field (mkApp μ S')

open Lean Meta Simp in
/-- One field of a demand, the others being left alone: by its equation for a function named `demand` or `perRound`,
else by unfolding. -/
public meta def demandStep (e : Expr) : SimpM Simp.DStep := do
  let .app field x := e | return .continue
  let some x ← (do
    unless x.getAppFn.constName?.any (·.getString! ∈ ["demand", "perRound"]) do return ← unfoldDefinition? x true
    let .app (.app f S) ν := x | return none
    let S ← whnfR S
    if ← isConstructorApp S then unfoldAtConstructor (mkApp2 f S ν) true else pure none)
    | return .continue
  let e := mkApp field (← whnfCore x)
  return .visit ((← readField? e (pure ·)).getD e)

public section

dsimproc ↓ [static] Demand.evalSize (Demand.size _) := demandStep
dsimproc ↓ [static] Demand.evalCopyFree (Demand.copyFree _) := demandStep
dsimproc ↓ [static] Demand.evalPeak (Demand.peak _) := demandStep
dsimproc ↓ [static] Demand.evalAddend (Demand.addend _) := demandStep
simproc ↓ [static] Stmt.evalOps (Stmt.ops _) := measureStep ``Work.ops
simproc ↓ [static] Stmt.evalCopies (Stmt.copies _) := measureStep ``Work.copies
simproc ↓ [static] Stmt.evalPeak (Stmt.peak _) := measureStep none
simproc ↓ [static] Stmt.evalCalls (Stmt.calls _ _) := measureStep none
simproc ↓ [static] Stmt.evalStack (Stmt.stack _) := measureStep none
simproc ↓ [static] Stmt.evalAncillas (Stmt.ancillas _) := measureStep none
simproc ↓ [static] Stmt.evalHosted (Stmt.hosted _) := measureStep none

end

open scoped Crypto.Lang.Parser.Attr in
attribute [static ↓]
  LenExpr.ops Ix.ops Ix.copyFree copyRate LenExpr.peak Ix.peak Ix.ub Ix.addend Stride.addend Args.toList
  Exp.stack Actuals.once Args.map Place.var Place.sub Wires.var Wires.sub PlaceArg.fix PlaceArg.cur WireArg.fix
  WireArg.cur Stmt.belowCond Option.elim_none Option.elim_some id
  Work.within_same
  Stmt.work_ops Stmt.work_copies Work.add_ops Work.add_copies Work.zero_ops Work.zero_copies Work.max_ops
  Work.max_copies Work.smul_ops Work.smul_copies Work.top_ops Work.top_copies Work.cast_ops Work.cast_copies
  Work.block_ops Work.block_copies Work.copyFree_ops Work.copyFree_copies
  Demand.work Cond.exitWork Exp.storeSize Exp.fill Exp.allocSize Exp.declareWork allocOps

attribute [static]
  addendOps_max max_one_addendOps max_addendOps_one addendOps_of_lt addendOps_zero addendOps_one
  Shape.size Stride.one Sz.cells Sz.cast List.sum_cons List.sum_nil List.cons_append
  List.nil_append List.map_cons List.map_nil List.foldr_cons List.foldr_nil Bool.cond_true Bool.cond_false
  Nat.mul_zero Nat.max_le Nat.zero_le Nat.add_zero Nat.zero_add Nat.mul_one Nat.max_zero Nat.zero_max max_self
  Magnitude.num_nat Magnitude.short_nat Magnitude.pred_nat Magnitude.pow_nat Magnitude.words_nat Kind.num
  add_zero zero_add and_true true_and Bool.true_and Bool.false_and Bool.and_false Bool.not_true Bool.not_false

attribute [static] dite_eq_ite ite_self Finset.sum_const_zero

namespace Stmt

variable {M : Type} (μ : Stmt Θ R W Q → M) (f : Fin n → Stmt Θ R W Q)

theorem sum_unroll [AddCommMonoid M] (skip : μ skip = 0) (seq : ∀ s t, μ (seq s t) = μ s + μ t) :
    μ (seqs (List.ofFn f)) = ∑ i, μ (f i) := by
  rw [← List.sum_ofFn, ← Function.comp_def μ, ← List.map_ofFn]
  induction List.ofFn f using seqs.induct <;> simp_all [seqs]

theorem sup_unroll [LinearOrder M] [OrderBot M] (skip : μ skip = ⊥) (seq : ∀ s t, μ (seq s t) = max (μ s) (μ t)) :
    μ (seqs (List.ofFn f)) = Finset.univ.sup fun i => μ (f i) := by
  refine eq_of_forall_ge_iff fun b => ?_
  simp only [Finset.sup_le_iff, Finset.mem_univ, forall_const, ← List.forall_mem_ofFn_iff (P := (μ · ≤ b))]
  induction List.ofFn f using seqs.induct <;> simp_all [seqs]

@[static] public theorem ops_unroll : (seqs (List.ofFn f)).ops = ∑ i, (f i).ops :=
  sum_unroll ops f rfl fun _ _ => rfl

@[static] public theorem calls_unroll (p) : (seqs (List.ofFn f)).calls p = ∑ i, (f i).calls p :=
  sum_unroll (calls p) f rfl fun _ _ => rfl

@[static] public theorem peak_unroll : (seqs (List.ofFn f)).peak = Finset.univ.sup fun i => (f i).peak :=
  sup_unroll peak f rfl fun _ _ => rfl

@[static] public theorem stack_unroll : (seqs (List.ofFn f)).stack = Finset.univ.sup fun i => (f i).stack :=
  sup_unroll stack f rfl fun _ _ => rfl

@[static] public theorem ancillas_unroll : (seqs (List.ofFn f)).ancillas = Finset.univ.sup fun i => (f i).ancillas :=
  sup_unroll ancillas f rfl fun _ _ => rfl

@[static] public theorem hosted_unroll : (seqs (List.ofFn f)).hosted = Finset.univ.sup fun i => (f i).hosted :=
  sup_unroll hosted f rfl fun _ _ => rfl

end Stmt

@[static] public theorem sup_zero_nat {ι : Type} (s : Finset ι) : s.sup (fun _ => 0 : ι → ℕ) = 0 := s.sup_bot

@[static] public theorem sup_zero_enat {ι : Type} (s : Finset ι) : s.sup (fun _ => 0 : ι → ℕ∞) = 0 := s.sup_bot

public theorem LoopArgs.length_env (σ : LoopArgs R W Q n R' W' Q') (c : Arith) :
    ((σ.slots E c).env E).Q.length = Q'.length := by
  unfold LoopArgs.slots Slots.withCounter; split <;> simp [Slots.env, slotsWith, length_mapSlots]

theorem small_gateSetup (q : Fin n → Wires R W Q .one) :
    ((gateSlots E q).block E Slot.setup).Small (gateDemand q .self).size (gateDemand q .self).copyFree := by
  refine ((gateSlots E q).small_block Slot.small_setup).mono (Nat.mul_le_mul_left _ ?_) fun h => ?_
  · simp only [Slots.size, Slots.all, gateSlots, Demand.join, List.nil_append, List.append_nil, List.map_ofFn,
      List.sum_ofFn]
    exact Finset.sum_le_sum fun j _ => (q j).path.size_erase _
  · simp only [gateDemand, Demand.join, foldr_and, and_true, List.map_ofFn, List.forall_mem_ofFn_iff] at h
    simp only [Slots.all, gateSlots, List.nil_append, List.append_nil, List.forall_mem_ofFn_iff]
    exact fun j => Path.off_of_direct (h j) _

theorem Access.small_measureInto (a : Access) : (a.measureInto E).2.Small (2 * (a.size + 1) + 1) (a.off = .lit 0) := by
  unfold measureInto; split
  exacts [.nil, (small_store ..).mono le_rfl (⟨·, trivial, rfl⟩)]

/-- The steps around new wires. -/
theorem freshCost_le (z : Sz R W n) (hE : E.Q.length = Q.length) (hA : A.Within T stack (n + anc))
    (h : z.e.peak ≤ T) : freshCost E A z ≤ ((freshDemand Q z).work + .copyFree (allocOps n)).steps T := by
  have hz := z.e.size_erase (E := E)
  have size : (freshSlots E (z.e.erase E)).size ≤ Q.length * (z.e.ops + 2) := by
    simp only [Slots.size, Slots.all, freshSlots, List.nil_append, List.append_nil, List.map_map, ← hE]
    exact List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 fun _ _ => Nat.add_le_add_right hz 2) |>.trans (by simp)
  have alloc : Code.allocCost n ≤ (Work.copyFree (4 + 3 * words n)).steps T := by
    have := Nat.log2_le_self n
    simp only [Code.allocCost, awt, Prog.wt, words, bitLen, wordBits, Work.steps_copyFree]; omega
  rw [Work.steps_add]
  refine Nat.add_le_add (Block.cost_le_copying _ (hA.fresh.upTo_le h) ?_ _) alloc
  rw [List.length_append, freshDemand, Nat.mul_assoc]
  exact Nat.add_le_add ((Slots.small_block _ Slot.small_setup).length.trans (Nat.mul_le_mul_left _ size))
    (((small_gen _).addr ..).length.trans (Nat.mul_le_mul_left _ hz))

/-- The steps are those of the operations and the prices of the calls. -/
public theorem Stmt.cost_le (S : Stmt Θ R W Q) {p : Prices Ω Ξ} (hE : E.Q.length = Q.length)
    (hA : A.Within T S.stack S.ancillas) (h : S.peak ≤ T) : S.cost p E A ≤ S.work.steps T + S.calls p := by
  induction S generalizing E A with
  | skip => exact zero_le
  | seq s t ih ih' =>
    rw [peak, Nat.max_le] at h
    exact Work.add_le (ih hE (hA.mono le_sup_left le_sup_left) h.1) (ih' hE (hA.mono le_sup_right le_sup_right) h.2)
  | set q e => exact Work.le_cast (e.storeCost_le (hA.upTo_le h) _ _ (q.path.size_erase _) (Path.off_of_direct · _) _)
  | ite _ s t ih ih' | narrow _ s t ih ih' =>
    simp only [peak, Nat.max_le] at h
    exact (Nat.cast_le.2 Guard.choose_le).trans <| Work.cast_add_le (Cond.cost_le _ hA h.1) (Work.max_le
      (ih hE (hA.mono le_sup_left le_sup_left) h.2.1) (ih' hE (hA.mono le_sup_right le_sup_right) h.2.2))
  | letR e s ih | letW e s ih =>
    rw [peak, Nat.max_le] at h
    exact Work.cast_add_le (e.declareCost_le hA h.1 _) (ih (by cases e <;> exact hE) hA.push h.2)
  | invoke σ _ s ih =>
    rw [peak, Nat.max_le] at h
    exact Work.cast_add_le (σ.setupCost_le hA h.1)
      (ih (by simp [Slots.env, Actuals.slots, LoopArgs.slotsWith, length_mapSlots]) hA h.2)
  | @each _ _ _ _ _ _ n c σ _ s stop ih =>
    have loop (h : max (σ.setup c .self).peak s.peak ≤ T) :=
      (Nat.cast_le.2 (σ.loopCost_le (E := E) hA c (Nat.max_le.1 h).1 _)).trans (Work.cast_add_le le_rfl (Work.mul_le
        (Work.cast_add_le le_rfl (ih (σ.length_env (E := E) (c.e.erase E)) hA (Nat.max_le.1 h).2)) _))
    rw [cost.eq_each, work.eq_each, calls.eq_each]
    obtain _ | t := stop
    · exact (Nat.cast_le.2 (Nat.add_zero _).le).trans (loop h)
    · replace h := Nat.max_le.1 h
      exact Nat.add_comm .. ▸ Work.cast_add_le (t.exitCost_le hA h.1 (hA.upTo_le (Nat.max_le.1 h.2).1) n) (loop h.2)
  | call o q ha hb =>
    have := q.path.cost_le (E := E) (q.v.loc E.W) (hA.upTo_le (n := (q.path.demand .self).peak) h) E.nd E.na
    exact Work.le_cast (by
      simp only [cost, calls, Place.erase, QSig.callSteps, Work.steps_add, Work.steps_copyFree]; omega)
  | gate G q hq =>
    rw [peak] at h
    have := (small_gateSetup (E := E) q).cost_le (hA.upTo_le h) (gateDemand q).addend
    exact Work.le_cast (by simp only [cost, Demand.work, Work.steps_add, Work.steps_copyFree]; omega)
  | qcall o q =>
    rw [peak] at h
    have := q.path.cost_le (E := E) (E.pointer q.v) (hA.upTo_le h) E.nd E.na
    exact Work.le_cast (by
      simp only [cost, calls, Wires.erase, QSig.callSteps, Work.steps_add, Work.steps_copyFree]; omega)
  | measure q x =>
    rw [peak, Nat.max_le] at h
    have := x.path.cost_le (E := E) (E.pointer x.v) (hA.upTo_le h.2) E.nd E.na
    have : (q.erase E E.W).size ≤ _ := q.path.size_erase _
    have := (((q.erase E E.W).small_measureInto (E := E)).mono (m := 2 * (q.path.demand.size + 1) + 1) (by omega)
      (Path.off_of_direct · _)).cost_le (hA.upTo_le h.1) q.path.demand.addend
    exact Work.le_cast (by
      simp only [cost, Wires.erase, Path.outcome, Demand.work, Work.steps_add, Work.steps_copyFree] at *; omega)
  | fresh s z _ _ t ih =>
    rw [peak, Nat.max_le] at h
    exact Work.cast_add_le (freshCost_le z hE hA h.1) (ih (E.length_fresh hE _) hA.fresh h.2)
  | prim P => exact P.cost_le E A p T hE hA h

section
variable (S : Stmt Θ R W Q) {p : Prices Ω Ξ} {m : ℕ}

/-- The steps, for finite counts. -/
public theorem Stmt.cost_le_of_copies_le (hm : S.copies ≤ m) (hn : S.ops ≤ n) (hE : E.Q.length = Q.length)
    (hA : A.Within T S.stack S.ancillas) (h : S.peak ≤ T) : S.cost p E A ≤ m * copyCost T + n * 30 + S.calls p := by
  have : (S.cost p E A : ℕ∞) ≤ m * copyCost T + n * 30 + S.calls p :=
    (S.cost_le hE hA h).trans (by rw [Work.steps, work_ops, work_copies]; gcongr)
  exact_mod_cast this

@[inherit_doc cost_le_of_copies_le]
public theorem Stmt.cost_le_of_ops_le (hn : S.ops ≤ n) (hE : E.Q.length = Q.length)
    (hA : A.Within T S.stack S.ancillas) (h : S.peak ≤ T) : S.cost p E A ≤ n * opCost T + S.calls p := by
  have : (S.cost p E A : ℕ∞) ≤ n * opCost T + S.calls p :=
    (S.cost_le hE hA h).trans (add_le_add_left (S.work.steps_le.trans (mul_le_mul_left hn _)) _)
  exact_mod_cast this

end

end Lang

end Crypto
