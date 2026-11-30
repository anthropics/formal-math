/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Reduction
public import Crypto.Lang.Program.HostSound
public import Crypto.Lang.Program.Sound
import Crypto.Asm.Sound

/-! # A reduction computes its meaning within its time -/

namespace Crypto.Lang

open Asm ITree Crypto.Comp
open Prog (Store)

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {n stack wd : ℕ} {s : List ℕ} {Q : List Shape} {C : Store}

namespace Reduction

variable {ar : Arity Ω' Ξ'} {ℓ m m' : ℕ} (X : Reduction ar Θ n ℓ m m' s Q)

/-- The guest can be entered from every store that differs in what the parts may write. -/
theorem ready_host {r y D} (h : X.layout.Ready 0 Q stack wd C r y) (stand : Stand C 1 (n :: s))
    (hD : Agree (X.env.writes C stack X.W) C D) :
    X.host.Ready X.env D (X.operand X.width) (X.operand X.level) X.k X.lv := by
  have := X.few
  have output := X.layout.w.start_succ (a := 0 + X.layout.r.cells) X.host.consecutive.1 X.houses.input X.houses.output
  have query := X.layout.w.start_succ (a := 0 + X.layout.r.cells) X.host.consecutive.2 X.houses.output X.houses.query
  have models := h.told stand (by simp; omega)
  have size {k} (z : SizeArg (toldCtx (n :: s) X.R) k) : (X.operand z).eval D.aregs = k :=
    ((z.eval_op models).2.base hD).trans (z.eval_op models).1
  exact ⟨by simp only [h.models.baseW hD, h.base, Layout.addr, output],
    by simp only [h.models.baseW hD, h.base, Layout.addr, query, output], size _, size _⟩

variable [Fintype Ω'] [Fintype Ξ']

theorem stack_le : (max (max X.pre.stack X.post.stack) X.host.stack : ℕ) ≤ X.room := by
  have sup {ι} [Fintype ι] {f : ι → ℕ} (h : ∀ i, f i ≤ X.room) : (Finset.univ.sup f : ℕ) ≤ X.room :=
    Finset.sup_induction (p := fun k : ℕ => k ≤ X.room) zero_le
      (fun _ a _ b => Nat.mono_cast.map_max.trans_le (max_le a b)) fun i _ => h i
  simp only [Host.stack, Nat.mono_cast.map_max, max_le_iff]
  exact ⟨⟨X.houses.pre, X.houses.post⟩, sup X.houses.call, sup X.houses.qcall⟩

/-- The first part has left the state `y` in the store `F`, from which the guest can be entered. -/
public structure Entering (μ : ℕ → Word) (wd stack : ℕ) (F : Store) (y : X.W.Val) : Prop where
  models : X.env.Models F stack X.bounds wd Q (X.read μ) y
  small : X.host.stack ≤ stack
  ready : ∀ D, Agree (X.env.writes F stack X.W) F D →
    X.host.Ready X.env D (X.operand X.width) (X.operand X.level) X.k X.lv
  window : placement (window F Q X.env.Q) (numQubits Q) wd = placement id (numQubits Q) wd

variable {p : Prices Ω Ξ} (stand : Stand C 1 (n :: s)) (hw : numQubits Q ≤ wd)
include stand hw

/-- The run from a store that holds the numbers told, with `c` in place of the guest, if `c` runs as `u` within `Φ`. -/
public theorem runs_around {c : Code Ω Ξ} {α : Type} {state : α → X.W.Val} {u : X.W.Val → Comp Θ α} {Φ : α → ℕ → Prop}
    {Inp : X.W.Val → Prop} (given : (X.start C.mem).All fun _ => Inp)
    (middle : ∀ F stack y, X.Entering C.mem wd stack F y → Inp y → c.Runs Θ p ⟨X.env.writes F stack X.W, ⊤⟩ wd F (u y)
      fun a D j => X.W.Holds X.env.W D (state a) ∧ Φ a j) :
    (X.around id c).Runs Θ p (inMemory .univ ⊤) wd C
      (((place id (numQubits Q) wd (X.start C.mem)).bind u).bind
        fun a => (place id (numQubits Q) wd (⟦X.post⟧ (X.read C.mem) (state a))).map (·, a))
      fun x D j => X.result.get (X.layout.readR C.mem) x.1 x.1 = D.words m' ∧
        ∃ i, Φ x.2 i ∧ j + frameSteps ar.qsig ℓ m X.bounds ≤ X.fixed p + i := by
  have few := X.few
  let stack := max (max X.pre.stack X.post.stack) X.host.stack
  simp only [around, Code.mapNames_id]
  rw [← memFrom_zero C.mem] at given middle ⊢
  refine (Layout.runs_wrap (stack := stack) (state := Prod.fst) (stand_cons.1 stand).1 X.wires hw (fits := X.stack_le)
    (P := fun x _ j => ∃ i, Φ x.2 i ∧ j ≤ X.pre.cost p X.env X.bounds + i + X.post.cost p X.env X.bounds)
    fun D load ready => ?_).mono fun _ _ _ ⟨result, _, _, ⟨i, during, steps⟩, all, _⟩ =>
      ⟨result, i, during, by rw [fixed]; omega⟩
  replace stand : Stand D 1 (n :: s) := stand.of_eq fun j hj => load.aregs _ (by simp at hj ⊢; omega)
  have part {D r y} (ready : X.layout.Ready 0 Q stack wd D r y) (stand : Stand D 1 (n :: s)) (S) (small) :=
    ready.runs_told (Θ := Θ) (i := 2) (stand_cons.1 stand).2 (by omega) S small (Set.subset_univ _) le_top p
  refine .seq (.seq (((part ready stand X.pre (by omega)).and_all (all_rename.2 given)).mono ?_))
  rintro y F i ⟨⟨⟨ready, before⟩, kept⟩, input⟩
  replace stand : Stand F 1 (n :: s) := stand.of_eq fun j hj => kept _ (by simp at hj; omega) (by omega)
  refine (middle F stack y ⟨ready.told (stand_cons.1 stand).2 (by omega), le_max_right ..,
    fun _ => X.ready_host ready stand, ready.window⟩ input).use (le_inMemory le_top le_rfl) ?_
  rintro a D j ⟨holds, during⟩ same
  refine .map ((part (ready.step same holds) (stand.of_eq fun j hj => same.aregs _
    (ready.params _ (by simp at hj; omega) (by omega))) X.post (by omega)).mono ?_)
  exact fun _ _ _ ⟨⟨ready, after⟩, _⟩ => ⟨ready, j, during, by simp only [env, bounds] at *; omega⟩

variable [DecidableEq Ω'] [DecidableEq Ξ'] {G : Prog Ω' Ξ'} {t : List Word → Comp ar.qsig (Fin m → Word)}
  {T : Prices Ω' Ξ' → ℕ} {Inp : List Word → Prop} (guest : G.Computes ar.qsig [X.lv] X.k t T Inp)
include guest

/-- The run takes the time that it has if the answers cost `c`, and what the weight `v` of its own calls and the
potential `φ` cover; the guest is known on the inputs that it gets. -/
theorem runs_covered {c v φ φ₀} (covers : X.host.Covers X.env X.bounds p c v φ)
    (given : (X.start C.mem).All fun _ y => Inp (List.ofFn (X.host.input.get y)) ∧ φ y ≤ φ₀) :
    (X.body.plug X.site G).Runs Θ p (inMemory .univ ⊤) wd C
      (weigh (Eff.count v) 0 (place id (numQubits Q) wd (X.den t C.mem))) fun x D j => x.1 = D.words m' ∧
        (X.body.plug X.site G).overhead + j ≤ X.overhead + X.fixed p + T c + φ₀ + x.2 := by
  have run := X.runs_around (p := p) stand hw given (c := X.site.run G (X.host.base X.env)) (state := Prod.fst)
    (u := fun y => place id (numQubits Q) wd (weigh (Eff.count v) 0 (X.host.den X.k t (X.read C.mem) y)))
    (Φ := fun a j => j + G.length ≤ frameSteps ar.qsig ℓ m X.bounds + T c + φ₀ + a.2)
    fun F stack y entering input => by
      have hosted := X.host.runs entering.models (entering.ready F (.refl ..)) guest input.1 entering.small covers
      rw [place, entering.window] at hosted
      exact hosted.mono fun _ _ _ ⟨holds, steps⟩ => ⟨holds, by omega⟩
  rw [overheadAt_plug, plug_body]
  refine .congr (.map (f := fun x => (X.result.get (X.layout.readR C.mem) x.1.1 x.1.1, x.2))
    ((run.weighed (Eff.count v) 0).mono ?_)) ?_
  · -- The calls of the answers are among those of the whole run.
    rintro ⟨_, _⟩ D j ⟨⟨result, _, steps, all⟩, _, whole, rfl⟩
    obtain ⟨_, a, _, first, last, rfl⟩ := path_bind.1 whole
    obtain ⟨_, _, _, -, hosted, rfl⟩ := path_bind.1 first
    obtain ⟨_, -, ⟨⟩⟩ := path_map.1 last
    obtain ⟨_, weighed, rfl⟩ := path_rename.1 hosted
    have := (path_weigh.1 weighed).2
    exact ⟨result, by simp only [overhead, Trace.weight_append, Trace.weight_rename] at *; omega⟩
  · rw [← weigh_map (f := fun x : X.W.Val × _ => X.result.get (X.layout.readR C.mem) x.1 x.1), den, denAround]
    simp only [place, rename_map, rename_bind, ITree.map_bind, ITree.map_map, ITree.bind_assoc]
    refine congrArg _ (congrArg _ (funext fun y => ?_))
    conv_rhs => rw [← map_fst_weigh (p := Eff.count v) 0 (X.host.den ..), rename_map, bind_map]

/-- The run at the prices of the answers. -/
public theorem runs (given : (X.start C.mem).All fun _ y => Inp (List.ofFn (X.host.input.get y))) :
    (X.body.plug X.site G).Runs Θ p (inMemory .univ ⊤) wd C (place id (numQubits Q) wd (X.den t C.mem))
      fun x D j => x = D.words m' ∧ (X.body.plug X.site G).overhead + j ≤ X.time T p := by
  have run := X.runs_covered (p := p) stand hw guest (φ₀ := 0) X.host.covers_price
    (given.mono fun _ _ h => ⟨h, le_rfl⟩)
  rw [weigh_count_zero] at run
  exact (run.of_map (f := (·, 0))).mono fun _ _ _ h => ⟨h.1, by simpa only [time, Nat.add_zero] using h.2⟩

end Reduction

section Closed

variable [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {ar : Arity Ω' Ξ'} {root : Arity Ω Ξ}
  {ℓ m m' : ℕ} (X : Reduction ar root.qsig n ℓ m m' s Q) {G : Prog Ω' Ξ'}
  {t : List Word → Comp ar.qsig (Fin m → Word)} {T : Prices Ω' Ξ' → ℕ} {Inp Inp' : List Word → Prop}
  (guest : G.Computes ar.qsig [X.lv] X.k t T Inp')
include guest

/-- The text with its guest computes the meaning on the inputs from which the guest gets one that it is known on. -/
public theorem Reduction.computes
    (given : ∀ l, Inp l → (X.start (memOf l)).All fun _ y => Inp' (List.ofFn (X.host.input.get y))) :
    (X.text.plug G).Computes root.qsig (n :: s) (numQubits Q) (fun l => X.den t (memOf l))
      (X.time T · + numQubits Q + ((n :: s).map Prog.wt).sum) Inp Eff.charge :=
  X.plug_text G ▸ Code.computes_assemble (Nat.succ_le_succ X.few) (fun _ => by omega) fun _ l hl => by
    simpa only [place, placement_id, rename_id, mem_start] using
      (X.runs (stand_start _ l) le_rfl guest (mem_start _ l ▸ given l hl)).mono fun _ _ _ h => ⟨h.1, by omega⟩

/-- The time of each run, against the calls that are made in this run. -/
public theorem Reduction.cost_le {c v φ φ₀ l} (covers : X.host.Covers X.env X.bounds root.prices c v φ)
    (given : (X.start (memOf l)).All fun _ y => Inp' (List.ofFn (X.host.input.get y)) ∧ φ y ≤ φ₀) {fuel es last}
    (path : ((X.text.plug G).tree root.qsig (numQubits Q) 0 (.start (n :: s) l) fuel).Path es last) :
    (X.text.plug G).length + last.2.steps + Trace.weight (Eff.charge root.prices) es ≤
      X.overhead + X.fixed root.prices + T c + φ₀ + Trace.weight (Eff.count v) es := by
  have run := X.runs_covered (stand_start _ l) le_rfl guest covers (mem_start _ l ▸ given)
  rw [← decode_start (ps := n :: s) (Nat.succ_le_succ X.few) l] at run
  rw [plug_text] at path ⊢
  obtain ⟨x, weighed, κ, le, _, ⟨-, time⟩, steps, -⟩ := run.assemble.path_tree path
  obtain ⟨weighed, calls⟩ := path_weigh.1 weighed
  have := (path_weigh.1 weighed).2
  have := le.1
  rw [Code.overhead_eq] at time
  omega

end Closed

end Crypto.Lang
