/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Sound.Args
public import Crypto.Lang.Sound.Decl
public import Crypto.Lang.Sound.Realizes
public import Crypto.Lang.Compile
public import Crypto.Lang.Laws
import Crypto.Asm.Lift

/-! # The code of tests, assignments, declarations, loops, calls of procedures and of oracles is correct -/

namespace Crypto.Lang

open Asm ITree
open Prog (Store awt)
open Bounds (within_upTo le_upTo)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W R' W' : Ctx} {Q Q' : List Shape} {k : Kind} {n : ℕ} {h : ℕ∞}
  {c c' : Env → Code Ω Ξ} {d d' : R.Val → W.Val → Comp Θ W.Val}
  {B B' B'' : Env → Bounds → Prices Ω Ξ → R.Val → W.Val → W.Val → ℕ}

section

variable {E : Env} {A : Bounds} {C : Store} {wd : ℕ} {r : R.Val} {w : W.Val}

theorem Place.cells_subset (hC : E.Models C n A wd Q r w) (p : Place R W W k) :
    cellsAt ((p.erase E E.W).site C) k.size = cellsAt (p.site E.W C r w) k.size ∧
      cellsAt ((p.erase E E.W).site C) k.size ⊆ W.cells E.W C := by
  have sites := (p.reaches hC within_upTo hC.keptW le_upTo).2.2
  exact ⟨Set.ext fun _ => exists_congr fun j => and_congr_right fun hj => iff_of_eq (congrArg (· = _) (sites j hj)),
    fun _ ⟨j, hj, e⟩ => p.site_mem hj ((sites j hj).symm.trans e)⟩

theorem Place.admits (hC : E.Models C n A wd Q r w) (p : Place R W W k) (x : k.Val) {j : ℕ} (hj : j < k.size) :
    ((p.erase E E.W).site C j).Admits (k.flat x j) := by
  obtain ⟨-, fits, sites⟩ := p.reaches hC within_upTo hC.keptW le_upTo
  have wr := p.writable hC
  have now := (congrArg _ (sites j hj)).trans (p.site_get hC.holdsW hj)
  generalize p.erase E E.W = a at *
  obtain ⟨l, off⟩ := a
  cases l with
  | lit => exact (wr.1 _ rfl).elim
  | areg => exact .inr rfl
  | reg | mem =>
    refine .inl ?_
    cases k with
    | data => exact BitVec.isLt _
    | idx => exact x.2.trans_le ((wr.2 _ rfl).resolve_right nofun)
    | nat => exact now ▸ BitVec.isLt _

end

namespace Realizes

/-- A choice between `c` and `c'`, each of which has to run only where it is chosen. -/
public theorem choose (t : Cond R W) {s s' : Bool} (hs : s → ∀ E, c E = .skip) (hs' : s' → ∀ E, c' E = .skip)
    (H : ∀ E A p wd C r w, E.Models C n A wd Q r w → (bif t.eval r w then c E else c' E).Runs Θ p
      ⟨E.writes C n W, h⟩ wd C (Comp.place (window C Q E.Q) (numQubits Q) wd (d r w)) fun w' D m =>
        W.Holds E.W D w' ∧ m ≤ bif t.eval r w then B E A p r w w' else B' E A p r w w')
    (hB : ∀ E A p r w w',
      (t.guard E).choose (A.upTo t.demand.peak) t.demand.addend s s' (B E A p r w w') (B' E A p r w w') ≤
        B'' E A p r w w') :
    Realizes Q (fun E => (t.guard E).ite (c E) (c' E)) d n h B'' := by
  intro E A p wd C r w hC
  have test := t.decides hC within_upTo le_upTo
  have le w' := test.le_choose.trans (hB E A p r w w')
  refine test.ite_around temps_le (hs · E) (hs' · E) (fun ht D m hm hD => ?_) fun ht D m hm hD => ?_
  all_goals
    have run := hC.seen (hD.mono Env.temps_subset_writes) (H E A p wd D r w (hC.temps hD))
    simp only [ht, Bool.cond_true, Bool.cond_false] at le run
    exact run.mono fun _ _ _ h => ⟨h.1, (Nat.add_le_add hm h.2).trans (le _)⟩

public theorem ite (t : Cond R W) (H : Realizes Q c d n h B) (H' : Realizes Q c' d' n h B') {s s' : Bool}
    (hs : s → ∀ E, c E = .skip) (hs' : s' → ∀ E, c' E = .skip)
    (hB : ∀ E A p r w w',
      (t.guard E).choose (A.upTo t.demand.peak) t.demand.addend s s' (B E A p r w w') (B' E A p r w w') ≤
        B'' E A p r w w') :
    Realizes Q (fun E => (t.guard E).ite (c E) (c' E)) (fun r w => if t.eval r w then d r w else d' r w) n h B'' :=
  choose t hs hs' (fun E A p wd C r w hC => by cases t.eval r w; exacts [H' E A p wd C r w hC, H E A p wd C r w hC]) hB

public theorem set (q : Place R W W k) (e : Exp R W k) :
    Realizes (Θ := Θ) Q (fun E => e.store E E false (q.erase E E.W)) (fun r w => .done (q.put r w w (e.eval r w))) n h
      fun E A _ _ _ _ =>
        e.storeCost E E false (q.erase E E.W) (A.upTo (max q.path.demand.peak e.demand.peak))
          (q.path.demand.addend + e.demand.addend) := by
  intro E A p wd C r w hC
  obtain ⟨valid, fits, sites⟩ := q.reaches hC within_upTo hC.keptW ((le_max_left _ e.demand.peak).trans le_upTo)
  obtain ⟨cells, sub⟩ := q.cells_subset hC
  have := e.runs_store (Θ := Θ) (p := p) (M := ⟨E.writes C n W, h⟩) (fresh := false) hC within_upTo
    ((le_max_right ..).trans le_upTo) le_rfl le_rfl valid fits (hC.disjointTemps.mono_left sub) (fun j => q.admits hC _)
    nofun le_rfl (sub.trans Set.subset_union_left)
    ⟨Set.union_subset_union sub Env.temps_subset_scratch, zero_le⟩
  exact .map (f := fun _ => q.put r w w (e.eval r w)) (this.mono fun _ D _ ⟨hD, val, le⟩ =>
    ⟨hC.put q (hD.mono (cells ▸ Set.union_subset_union_right _ Env.temps_subset_scratch))
      fun j hj => (congrArg _ (sites j hj).symm).trans (val j hj), le⟩)

public theorem letR (e : Exp R W k) {d : Ctx.Val (k :: R) → W.Val → Comp Θ W.Val} {B} (H : Realizes Q c d n h B)
    (hB : ∀ E A p r w w', e.declareCost E A false + B (e.envR E) (A.push e.stack) p (e.eval r w, r) w w' ≤
      B' E A p r w w') :
    Realizes Q (fun E => .seq (e.declare E false) (c (e.envR E))) (fun r w => d (e.eval r w, r) w)
      (e.stack + n) h B' := by
  intro E A p wd C r w hC
  refine .seq_pure ((e.runs_declare false hC ⟨Env.scratch_subset_writes, zero_le⟩).mono
    fun _ D m ⟨hD, al, val, le⟩ => ?_)
  refine hC.seen (hD.mono Env.scratch_subset_writes) ?_
  rw [← e.alloc_Q E]
  exact .enlarge ((H _ _ p wd D _ w (al.modelsR val)).mono
    fun _ _ _ h => ⟨e.alloc_W E ▸ h.1, (Nat.add_le_add le h.2).trans (hB ..)⟩) ⟨al.writesR, le_rfl⟩

public theorem letW (e : Exp R W k) {d : R.Val → Ctx.Val (k :: W) → Comp Θ (Ctx.Val (k :: W))} {B}
    (H : Realizes Q c d n h B) (hB : ∀ E A p r w w', e.declareCost E A true +
      B (e.envW E) (A.push e.stack) p r (e.eval r w, w) w' ≤ B' E A p r w w'.2) :
    Realizes Q (fun E => .seq (e.declare E true) (c (e.envW E))) (fun r w => (d r (e.eval r w, w)).map (·.2))
      (e.stack + n) h B' := by
  intro E A p wd C r w hC
  refine .seq_pure ((e.runs_declare true hC ⟨Env.scratch_subset_writes, zero_le⟩).mono
    fun _ D m ⟨hD, al, val, le⟩ => ?_)
  refine hC.seen (hD.mono Env.scratch_subset_writes) ?_
  rw [← e.alloc_Q E, Comp.place, Comp.rename_map]
  exact .map (.enlarge ((H _ _ p wd D r _ (al.modelsW val)).mono
    fun _ _ _ h => ⟨fun i => h.1 (i + 1), (Nat.add_le_add le h.2).trans (hB ..)⟩) ⟨al.writesW, le_rfl⟩)

section Calls

variable {d : R'.Val → W'.Val → Comp Θ W'.Val} {B : Env → Bounds → Prices Ω Ξ → R'.Val → W'.Val → W'.Val → ℕ}

/-- The callee, run where its arguments have been passed. -/
theorem call_passed (H : Realizes Q' c d n h B) {σ : Actuals R W Q R' W' Q'} {E E' A p wd C r w₀ w}
    (hC : E.Models C n A wd Q r w) (hσ : σ.Passed E E' A C n r w₀ w) (ha : σ.Apart r w₀) :
    (c E').Runs Θ p ⟨E.writes C n W, h⟩ wd C
      (Comp.place (window C Q E.Q) (numQubits Q) wd (σ.run d r w₀ w)) fun w' D m => W.Holds E.W D w' ∧
        Agree (E'.writes C n W') C D ∧ ∃ x, w' = σ.w.put r w₀ x w ∧
          m ≤ B E' A p (σ.r.val (Src.get r w₀ w)) (σ.w.val (Place.get r w₀ w)) x := by
  rw [Actuals.run, Comp.place, Comp.rename_map, Comp.place, Comp.rename_rename, ← hσ.placement_eq hC]
  exact .map (.mono (H.runs (hσ.models hC ha) ⟨hσ.writes_subset, le_rfl⟩)
    fun x _ _ h => ⟨hσ.returns hC ha h.2.1 h.1.holdsW, h.2.1, x, rfl, h.2.2⟩)

public theorem invoke (σ : Actuals R W Q R' W' Q') (ha : ∀ r w, σ.Apart r w) (H : Realizes Q' c d n h B)
    (hB : ∀ E A p r w x, ((σ.slots E).block E Slot.setup).cost (A.upTo σ.setup.peak) σ.setup.addend +
      B ((σ.slots E).env E) A p (σ.r.val (Src.get r w w)) (σ.w.val (Place.get r w w)) x ≤
        B' E A p r w (σ.w.put r w x w)) :
    Realizes Q (fun E => ((σ.slots E).block E Slot.setup).andThen (c ((σ.slots E).env E)))
      (fun r w => σ.run d r w w) n h B' := by
  intro E A p wd C r w hC
  obtain ⟨D, x, hat⟩ := Slots.exec_setup (σ.once.valid_args (N := (_, _)) (M := ⟨1, true, 1, 1⟩) le_upTo hC within_upTo
    (.lit (.inr (by decide)) fun _ => le_rfl) le_rfl ⟨le_rfl, le_rfl⟩) Env.temps_subset_writes
  have e := x.agree.mono (Env.temps_subset_writes (C := C) (n := n) (W := W))
  have hσ := σ.once.passed (w := w) (i := 0) (M := ⟨1, true, 1, 1⟩) le_upTo hC within_upTo (hD := e) fun i s hs => by
    have hat := hat i s hs
    have := List.mem_of_getElem? hs
    simp only [Slots.all, LoopArgs.slotsWith, Actuals.once, Args.toList_map, List.mem_append, Args.mem_toList,
      List.not_mem_nil, or_false] at this
    obtain ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ := this <;> exact hat
  rw [σ.once_at] at hσ
  exact x.runs temps_le fun m hm => (hC.seen e (H.call_passed (hC.temps x.agree) hσ (ha r w))).mono
    fun _ _ _ ⟨h, _, _, e, le⟩ => ⟨h, e ▸ (Nat.add_le_add hm le).trans (hB ..)⟩

variable {m : ℕ} (z : Sz R W m) (σ : LoopArgs R W Q m R' W' Q') (ha : ∀ r w i, (σ.at i).Apart r w)
  {b : Env → Bounds → Prices Ω Ξ → ℕ} (H : Realizes Q' c d n h fun E A p _ _ _ => b E A p)
include ha H

/-- The rule for a loop that is left when `t`, which `g` decides, holds of the arguments. -/
public theorem eachUntil {t : R'.Val → W'.Val → Prop} {g : Env → Guard} {T N L : Bounds → ℕ}
    (hg : ∀ E A C wd r w, E.Models C n A wd Q' r w → (g E).Decides E.nd E.na (T A) (N A) C (t r w))
    (hL : ∀ A r w, t r w → 2 + awt (A.upTo (σ.setup z).peak) ≤ L A) :
    Realizes Q (fun E => (σ.slots E (z.e.erase E)).loopUntil E (g ((σ.slots E (z.e.erase E)).env E))
        (c ((σ.slots E (z.e.erase E)).env E)))
      (fun r w => forUntil (fun i w' => t ((σ.at i).r.val (Src.get r w w')) ((σ.at i).w.val (Place.get r w w')))
        (fun i => (σ.at i).run d r w) w) n h fun E A p _ _ _ =>
      (σ.slots E (z.e.erase E)).loopCost E (A.upTo (σ.setup z).peak) ((σ.setup z).addend, (σ.round z).addend) m
        ((g ((σ.slots E (z.e.erase E)).env E)).around (T A) (N A) false false +
          b ((σ.slots E (z.e.erase E)).env E) A p) + L A := by
  intro E A p wd C r w₀ hC
  obtain ⟨count, size, peak⟩ : m ≤ _ ∧ z.e.peak ≤ _ ∧ _ ≤ _ :=
    (max_le_iff.1 (le_upTo (A := A) (n := (σ.setup z).peak))).imp_right max_le_iff.1
  obtain ⟨exit, ⟨extra, slots⟩, valid⟩ := σ.valid (N := ((σ.setup z).addend, (σ.round z).addend)) peak hC
    within_upTo (z.evaluates hC within_upTo size true) le_rfl ⟨le_rfl, le_rfl⟩ count
  have passed {i w D} (e : Agree (E.writes C n W) C D) (hat) :=
    slots ▸ σ.passed (w := w) (i := i) peak hC within_upTo hat e
  rw [Comp.place, Comp.rename_forUntil]
  refine (Slots.runs_loopUntil valid Env.temps_subset_writes (fun _ _ ⟨w, h⟩ e => ⟨w, h.temps e⟩)
    (J := fun i w D c => E.Models D n A wd Q r w ∧ Agree (E.writes C n W) C D ∧
      c ≤ i * b ((σ.slots E (z.e.erase E)).env E) A p) exit temps_le
    (fun _ _ _ _ _ h e => ⟨h.1.temps e, h.2.1.trans (e.mono Env.temps_subset_writes), h.2.2⟩)
    (fun _ w _ _ h => ⟨w, h.1⟩) ⟨hC, .refl _ _, Nat.zero_le _⟩ (fun i w D c ⟨hD, e, le⟩ hat => ?_)
    (fun i w D _ ⟨hD, e, _⟩ hat => hg _ _ _ _ _ _ ((passed e (slots ▸ hat)).models hD (ha r w₀ i)))
    fun i _ _ _ ⟨hD, e, le⟩ ht => ⟨⟨hD, e, le.trans (Nat.mul_le_mul_right _ i.2.le)⟩, hL A _ _ ht⟩).mono
    fun _ _ _ ⟨_, h, le⟩ => ⟨h.1.holdsW, by have := h.2.2; simp only [Slots.loopCost, Nat.mul_add] at *; index_bound⟩
  have hσ := passed (w := w) e (slots ▸ hat)
  refine (hC.seen e (H.call_passed hD hσ (ha r w₀ i))).mono fun w' F c' ⟨hF, e', x, hx, le'⟩ => ?_
  have e'' := e'.mono hσ.writes_subset
  exact ⟨⟨hD.step e'' hF, e.trans (hC.writes_eq e n ▸ e''), (Nat.add_le_add le le').trans (Nat.succ_mul ..).ge⟩,
    e'.mono fun y hy => ⟨hC.writes_eq e n ▸ hσ.writes_subset hy, fun hy' => hσ.not_mem_writes hD hy' hy⟩⟩

public theorem each : Realizes Q (fun E => (σ.slots E (z.e.erase E)).loop E (c ((σ.slots E (z.e.erase E)).env E)))
    (fun r w => forM (fun i => (σ.at i).run d r w) w) n h fun E A p _ _ _ =>
      (σ.slots E (z.e.erase E)).loopCost E (A.upTo (σ.setup z).peak) ((σ.setup z).addend, (σ.round z).addend) m
        (b ((σ.slots E (z.e.erase E)).env E) A p) := by
  have := H.eachUntil z σ ha (t := fun _ _ => False) (g := fun _ => .const false) (T := 0) (N := 0) (L := 0)
    (fun _ _ _ _ _ _ _ => Guard.decides_false) nofun
  simp only [forUntil_const, not_false_eq_true, ite_true] at this
  exact this.mono le_rfl le_rfl fun _ _ _ _ _ _ => by simp [Guard.const, Guard.around, Guard.cost, Block.cost]

end Calls

public theorem call {a b : ℕ} (o : Ω) (q : Place R W W (.data (.block a b)))
    (ha : a = words (Θ.inW o)) (hb : b = words (Θ.outW o)) (za zb) :
    Realizes Q (Stmt.call (Q := Q) o q ha hb za zb).code ⟦Stmt.call (Q := Q) o q ha hb za zb⟧ n h
      fun E A p _ _ _ => (Stmt.call (Q := Q) o q ha hb za zb).cost p E A := by
  intro E A p wd C r w hC
  subst ha hb
  obtain ⟨v, -, addr, site, -⟩ := (Src.w q).addr hC within_upTo le_upTo nofun
  obtain ⟨D, x, val, -⟩ := addr.exec_addr
  have e := x.agree.mono (Env.temps_subset_writes (C := C) (n := n) (W := W))
  obtain ⟨query, room, answer⟩ := q.areas (hC.temps x.agree) fun j hj =>
    (congrFun₂ (hC.keptW.site_eq e) ..).trans (site j hj)
  exact x.runs temps_le fun m hm => .map (f := fun ans => q.put r w w ((q.get r w w).1, wordsOfBits _ ans))
    (.call_with val (congrArg (wordsBits · _) query) (hC.writes_eq e n ▸ room)
      fun ans => ⟨(ofFn_wordsOfBits ans ▸ answer (wordsOfBits _ ans) :), Nat.add_le_add_right hm _⟩)

end Realizes

end Crypto.Lang
