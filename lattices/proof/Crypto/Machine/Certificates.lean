/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Results
import Crypto.Machine.Runs
import Crypto.Machine.Paths

/-! # Certificates as statements about computations

`Within`, `AtHalt`, `SpaceWithin` and `DepthWithin` quantify over oracles and inputs; each is equivalent to a statement
about the paths of the computation. -/

namespace Crypto

open ITree Crypto.Comp Prog

variable {Ω Ξ α : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ}

namespace Prog

/-- `Φ` on every branch of every run on `fuel` from `Inp`, whatever the oracles. -/
@[expose] public def OnRuns (ar : Arity Ω Ξ) (P : Prog Ω Ξ)
    (ps : List ℕ) (w fuel : ℕ) (Φ : Outcome Ω Ξ Unit 0 → Prop) (Inp : List Word → Prop := fun _ => True) : Prop :=
  ∀ (O : Oracle ar) (R : QOracle ar) (input : List Word), Inp input →
    ∀ r ∈ P.runOn ar O R ps w fuel input 0, Φ { r with side := () }

/-- Runs within `T`: on fuel `T`, every branch has halted at cost ≤ `T`. -/
@[expose] public def Within (ar : Arity Ω Ξ) (P : Prog Ω Ξ)
    (ps : List ℕ) (w T : ℕ) (Inp : List Word → Prop := fun _ => True) : Prop :=
  P.OnRuns ar ps w T (fun r => r.halted = true ∧ r.cost ≤ T) Inp

/-- At halt, `Φ`: at every fuel, every halted branch of every run satisfies `Φ`. -/
@[expose] public def AtHalt (ar : Arity Ω Ξ) (P : Prog Ω Ξ)
    (ps : List ℕ) (w : ℕ) (Φ : Outcome Ω Ξ Unit 0 → Prop) (Inp : List Word → Prop := fun _ => True) : Prop :=
  ∀ fuel, P.OnRuns ar ps w fuel (fun r => r.halted = true → Φ r) Inp

/-- Runs at depth `D`: every halted branch's coherent depth is at most `D` (`⊤`: no bound). -/
@[expose] public def DepthWithin (ar : Arity Ω Ξ) (P : Prog Ω Ξ)
    (ps : List ℕ) (w : ℕ) (D : ℕ∞) (Inp : List Word → Prop := fun _ => True) : Prop :=
  P.AtHalt ar ps w (fun r => r.depth ≤ D) Inp

variable {P : Prog Ω Ξ} {ps : List ℕ} {w : ℕ} {Inp : List Word → Prop}

/-- The outcome that a path with final cost `κ` reports, `p` being its weight in the bank. -/
@[expose] public noncomputable def pathOutcome (ar : Arity Ω Ξ) (P : Prog Ω Ξ) (ps : List ℕ) (w : ℕ)
    (es : Trace ar.qsig)
    (κ : Cost) (p : ℝ) : Outcome Ω Ξ Unit 0 where
  halted := true
  out := 0
  side := ()
  weight := p
  cost := P.length + w + (ps.map wt).sum + κ.steps + Trace.weight (Eff.charge ar.prices) es
  calls := Trace.counts es
  space := P.length + w + κ.space
  depth := Trace.depth ar.qdepth w es

omit [DecidableEq Ω] [DecidableEq Ξ] in
/-- The outcome `r` has the output, the exchanges and the charges of the path `es` to `l`. -/
public structure Along (ar : Arity Ω Ξ) (P : Prog Ω Ξ) (ps : List ℕ) (w : ℕ) {m : ℕ}
    (r : Outcome Ω Ξ (Transcript ar) m) (es : Trace ar.qsig) (l : Store × Cost) : Prop where
  out : r.out = l.1.result m
  cost : r.cost = P.length + w + (ps.map wt).sum + l.2.steps + Trace.weight (Eff.charge ar.prices) es
  space : r.space = P.length + w + l.2.space
  side : r.side.reverse = Trace.exchanges es
  calls : r.calls = Trace.counts es
  depth : r.depth = Trace.depth ar.qdepth w es

section
variable {O : Oracle ar} {R : QOracle ar} {fuel m : ℕ} {input : List Word}

theorem Reached.along {es l r} (h : Reached (ar := ar) True w [] es l r) (halted : (P.outcome ps w fuel m r).halted) :
    Along ar P ps w (P.outcome ps w fuel m r) es (l.1.C, l.2) :=
  ⟨(ite_eq_left halted).trans (h.store ▸ rfl), (congrArg _ h.own).trans (Nat.add_assoc ..).symm, congrArg _ h.space,
    by simp [outcome, h.side], h.calls, h.depth trivial [] [] nofun nofun⟩

theorem Along.eq_pathOutcome {r : Outcome Ω Ξ (Transcript ar) 0} {es l} (h : Along ar P ps w r es l)
    (halted : r.halted) : { r with side := () } = pathOutcome ar P ps w es l.2 r.weight := by
  simp [pathOutcome, halted, h.cost, h.calls, h.space, h.depth, Subsingleton.elim _ 0#0]

/-- A branch that has halted follows a path. -/
public theorem path_of_halted {r} (hr : r ∈ P.runOn ar O R ps w fuel input m) (halted : r.halted) :
    r.cost ≤ fuel ∧ ∃ es l, (P.tree ar.qsig w 0 (.start ps input) fuel).Path es l ∧ Along ar P ps w r es l := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
  obtain ⟨final, time⟩ := of_decide_eq_true halted
  obtain ⟨es, l, path, reached⟩ := cut_of_mem_exec (c := .root P 0 id w (.start ps input)) (K := ⟨w, _⟩)
    (Control.wellFormed_whole (p := True)) hb
  exact ⟨time, es, _, Control.path_tree_iff_cut.2 ⟨_, path, reached.final.1 final, rfl⟩, reached.along halted⟩

/-- A path in time is followed by a halted branch against some oracle. -/
public theorem halted_of_path (R : QOracle ar) {es l} (path : (P.tree ar.qsig w 0 (.start ps input) fuel).Path es l)
    (time : P.length + w + (ps.map wt).sum + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ fuel) :
    ∃ O, ∃ r ∈ P.runOn ar O R ps w fuel input m, r.halted ∧ Along ar P ps w r es l := by
  obtain ⟨_, κ⟩ := l
  obtain ⟨d, cut, final, rfl⟩ := Control.path_tree_iff_cut.1 path
  obtain ⟨O, -, r, run, reached⟩ := mem_exec_of_cut (R := R) (x := []) (K := ⟨w, .basis 0⟩) Control.wellFormed_whole
    (fun _ _ _ => 0) cut
  have halted : (P.outcome ps w fuel m r).halted :=
    decide_eq_true ⟨reached.final.2 final, by rwa [reached.own, ← Nat.add_assoc]⟩
  exact ⟨O, _, List.mem_map_of_mem run, halted, reached.along halted⟩

/-- All branches halt within the fuel, the start costing `a`, exactly if all paths are in time. -/
public theorem final_iff_all {c : Control Ω Ξ Unit} {K : QBank} {base a : ℕ} (h : c.WellFormed True base K.W) :
    (∀ O, ∀ r ∈ exec ar O R fuel (c.cfg K []), r.1.Final ∧ a + r.2.own ≤ fuel) ↔ (c.tree ar.qsig base fuel).All
      fun es l => a + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ fuel := by
  obtain ⟨reached, total⟩ := exists_oracle (R := R) (x := []) (fuel := fuel) h
  refine ⟨fun all => (total fun O r hr => (all O r hr).1).of_path fun es l p => ?_, fun all O r hr => ?_⟩
  · obtain ⟨O, r, hr, rep⟩ := reached es l p
    simpa only [rep.own, ← Nat.add_assoc] using (all O r hr).2
  · obtain ⟨_, _, p, rep⟩ := (path_of_mem_exec h hr).resolve_right fun partly => partly.2 all.total
    exact ⟨rep.final, by rw [rep.own, ← Nat.add_assoc]; exact all.path p⟩

theorem halted_iff (R : QOracle ar) : (∀ O, ∀ r ∈ P.runOn ar O R ps w fuel input m, r.halted) ↔
    (P.tree ar.qsig w 0 (.start ps input) fuel).All fun es l => (pathOutcome ar P ps w es l.2 0).cost ≤ fuel := by
  refine .trans ?_ (final_iff_all (R := R) (K := ⟨w, .basis 0⟩) Control.wellFormed_whole)
  simp only [runOn, List.forall_mem_map, outcome, decide_eq_true_eq]

/-- A halted outcome of one run reports a path in time. -/
public theorem exists_path_of_halted {r} (hr : r ∈ P.run ar O R ps fuel input m) (halted : r.halted) :
    r.cost ≤ fuel ∧ ∃ es l, (P.tree ar.qsig 0 0 (.start ps input) fuel).Path es l ∧
      l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ r.cost ∧ r.calls = Trace.counts es ∧
      r.depth = Trace.depth ar.qdepth 0 es :=
  have ⟨time, es, l, path, along⟩ := path_of_halted (w := 0) hr halted
  ⟨time, es, l, path, by rw [along.cost]; omega, along.calls, along.depth⟩

end

/-- Every branch halts in time and satisfies `Φ`, which does not read the weight. -/
public theorem onRuns_iff {T : ℕ} {Φ : Outcome Ω Ξ Unit 0 → Prop} (hΦ : ∀ r p, Φ r → Φ { r with weight := p }) :
    P.OnRuns ar ps w T (fun r => r.halted = true ∧ Φ r) Inp ↔
      ∀ input, Inp input → (P.tree ar.qsig w 0 (.start ps input) T).All fun es l =>
        (pathOutcome ar P ps w es l.2 0).cost ≤ T ∧ Φ (pathOutcome ar P ps w es l.2 0) := by
  refine ⟨fun h input hin => ?_, fun h O R input hin r hr => ?_⟩
  · have time := (halted_iff fun _ _ => 0).1 fun O r hr => (h O _ input hin r hr).1
    refine time.of_path fun es l p => ⟨time.path p, ?_⟩
    obtain ⟨O, r, hr, halted, along⟩ := halted_of_path (fun _ _ => 0) p (time.path p)
    exact hΦ _ 0 (along.eq_pathOutcome halted ▸ (h O _ input hin r hr).2)
  · have halted := (halted_iff R).2 ((h input hin).mono fun _ _ h => h.1) O r hr
    obtain ⟨-, es, l, p, along⟩ := path_of_halted hr halted
    exact ⟨halted, along.eq_pathOutcome halted ▸ hΦ _ _ ((h input hin).path p).2⟩

public theorem atHalt_iff {Φ : Outcome Ω Ξ Unit 0 → Prop} (hΦ : ∀ r p, Φ r → Φ { r with weight := p }) :
    P.AtHalt ar ps w Φ Inp ↔
      ∀ input, Inp input → ∀ fuel es l, (P.tree ar.qsig w 0 (.start ps input) fuel).Path es l →
        Φ (pathOutcome ar P ps w es l.2 0) := by
  refine ⟨fun h input hin fuel es l p => ?_, fun h fuel O R input hin r hr halted => ?_⟩
  · obtain ⟨O, r, hr, halted, along⟩ :=
      halted_of_path (fun _ _ => 0) (path_tree_mono p (le_max_left ..)) (le_max_right ..)
    exact hΦ _ 0 (along.eq_pathOutcome halted ▸ h _ O _ input hin r hr halted)
  · obtain ⟨-, es, l, p, along⟩ := path_of_halted hr halted
    exact along.eq_pathOutcome halted ▸ hΦ _ _ (h input hin fuel es l p)

/-- What holds of the branches on enough fuel holds of the halted ones on any. -/
public theorem atHalt_of_onRuns {T : ℕ} {Φ : Outcome Ω Ξ Unit 0 → Prop} (hΦ : ∀ r p, Φ r → Φ { r with weight := p })
    (h : P.OnRuns ar ps w T (fun r => r.halted = true ∧ Φ r) Inp) : P.AtHalt ar ps w Φ Inp :=
  (atHalt_iff hΦ).2 fun l hl _ _ _ p =>
    have all := (onRuns_iff hΦ).1 h l hl
    (all.path (path_tree_of_total all.total p)).2

public theorem within_iff {T : ℕ} : P.Within ar ps w T Inp ↔
    ∀ input, Inp input → (P.tree ar.qsig w 0 (.start ps input) T).All fun es l =>
      P.length + w + (ps.map wt).sum + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ T :=
  (onRuns_iff (Φ := fun r => r.cost ≤ T) fun _ _ => id).trans (by simp only [and_self, pathOutcome])

/-- Halted branches take space at most `S`, at every fuel. -/
@[expose] public def SpaceWithin (ar : Arity Ω Ξ) (P : Prog Ω Ξ) (ps : List ℕ) (w S : ℕ)
    (Inp : List Word → Prop := fun _ => True) : Prop :=
  P.AtHalt ar ps w (fun r => r.space ≤ S) Inp

public theorem spaceWithin_iff {S : ℕ} : P.SpaceWithin ar ps w S Inp ↔
    ∀ input, Inp input → ∀ fuel es l, (P.tree ar.qsig w 0 (.start ps input) fuel).Path es l →
      P.length + w + l.2.space ≤ S :=
  atHalt_iff fun _ _ => id

/-- Within `T`, the steps are at most `T`, and so is what the calls cost in steps and prices. -/
public theorem Within.all_tree {T : ℕ} (h : P.Within ar ps w T Inp) {input : List Word} (hin : Inp input) :
    (P.tree ar.qsig w 0 (.start ps input) T).All fun es l =>
      l.2.steps ≤ T ∧ Trace.weight (Eff.charge (ar.qsig.callSteps + ar.prices)) es ≤ T :=
  have h := within_iff.1 h input hin
  h.of_path fun _ _ p => by
    have := h.path p; have := weight_callSteps_le p
    rw [Trace.weight_charge_add]; omega

/-! ## Certificates from `Runs` -/

section
variable {t : List Word → Comp ar.qsig α} {R : List Word → α → Store → Cost → Prop}
  (h : ∀ input, Inp input → P.Runs ar.qsig w 0 (.start ps input) (t input) (R input))
include h

public theorem within_of_runs {T : ℕ} (hT : ∀ input, Inp input → ∀ es a C κ, (t input).Path es a → R input a C κ →
    P.length + w + (ps.map wt).sum + κ.steps + Trace.weight (Eff.charge ar.prices) es ≤ T) :
    P.Within ar ps w T Inp := by
  refine within_iff.2 fun input hin => ?_
  have := (h input hin).rel_tree (T := T) fun es a C κ p hr => by have := hT input hin es a C κ p hr; omega
  refine (this.total (h input hin).total).of_path fun es l p => ?_
  obtain ⟨a, p', κ, hκ, hr⟩ := this.path p
  have := hT input hin es a _ κ p' hr
  have := hκ.1
  omega

/-- A predicate on the call counts and the depth of every path. -/
public theorem atHalt_of_runs {Φ : Counts (Ω ⊕ Ξ) → ℕ∞ → Prop} (hΦ : ∀ input, Inp input → ∀ es a, (t input).Path es a →
    Φ (Trace.counts es) (Trace.depth ar.qdepth w es)) :
    P.AtHalt ar ps w (fun r => Φ r.calls r.depth) Inp := by
  exact (atHalt_iff fun _ _ => id).2 fun input hin _ es _ p => ((h input hin).path_tree p).elim fun a h =>
    hΦ input hin es a h.1

public theorem spaceWithin_of_runs {S : ℕ} (hS : ∀ input, Inp input → ∀ es a C κ, (t input).Path es a → R input a C κ →
    P.length + w + κ.space ≤ S) : P.SpaceWithin ar ps w S Inp := by
  refine (atHalt_iff fun _ _ => id).2 fun input hin _ es _ p => ?_
  obtain ⟨a, p', κ, hκ, hr⟩ := (h input hin).path_tree p
  exact (Nat.add_le_add_left hκ.2 _).trans (hS input hin es a _ κ p' hr)

end

/-! ## The output in the certified time -/

variable {T : ℕ} {input : List Word}

public theorem Within.total_output (hT : P.Within ar ps w T Inp) (hi : Inp input) (m : ℕ) :
    (P.output ar.qsig ps w T input m).Total :=
  all_map.2 (within_iff.1 hT input hi).total

/-- More fuel than certified does not change the output. -/
public theorem Within.output_eq (hT : P.Within ar ps w T Inp) (hi : Inp input) {T' : ℕ} (h : T ≤ T') (m : ℕ) :
    P.output ar.qsig ps w T' input m = P.output ar.qsig ps w T input m := by
  rw [output, tree_eq_of_total (within_iff.1 hT input hi).total h, output]

/-- In the certified time, or more, a run puts out what the computation does. -/
public theorem Within.timed_eq (hT : P.Within ar ps w T Inp) (hi : Inp input) {T' : ℕ} (h : T ≤ T') (m : ℕ) :
    P.timed ar ps w T' input m = P.output ar.qsig ps w T input m := by
  have all := within_iff.1 hT input hi
  rw [← hT.output_eq hi h, Prog.timed_eq fun es l p => (all.path (tree_eq_of_total all.total h ▸ p)).trans h]

public theorem Within.total_timed (hT : P.Within ar ps w T Inp) (hi : Inp input) (m : ℕ) :
    (P.timed ar ps w T input m).Total :=
  hT.timed_eq hi le_rfl m ▸ hT.total_output hi m

public theorem within_iff_total : P.Within ar ps w T Inp ↔ ∀ l, Inp l → (P.timed ar ps w T l 0).Total := by
  refine ⟨fun h l hl => h.total_timed hl 0, fun h => within_iff.2 fun l hl => ?_⟩
  have all := all_bind.1 (h l hl)
  refine (all_weigh (Φ := fun _ => True).1 all.total).of_path fun es r p => by_contra fun late => ?_
  have := all.path (path_weigh.2 ⟨p, rfl⟩ : Path _ es (r, _))
  rw [Nat.zero_add, ite_eq_right late] at this
  exact not_all_abort _ this

end Prog

end Crypto
