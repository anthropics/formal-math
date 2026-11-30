/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Exec
import Crypto.Machine.Embedding
import Crypto.Machine.Paths
import Crypto.Machine.Runs

/-! # The results of a run are those of the program's computation -/

namespace Crypto

open ITree Crypto.Comp Prog

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar}

/-- What a branch of a run on `w` qubits reports. -/
@[expose] public noncomputable def Prog.outcome (P : Prog Ω Ξ) (ps : List ℕ) (w T m : ℕ)
    (r : Cfg Ω Ξ (Transcript ar) × Tally Ω Ξ) : Outcome Ω Ξ (Transcript ar) m :=
  let h := decide (r.1.Final ∧ P.length + w + (ps.map wt).sum + r.2.own ≤ T)
  ⟨h, if h then readBits r.1.C.mem (r.1.C.aregs 0) m else 0, r.1.side, if h then r.1.bank.qs.trace.re else 0,
    P.length + w + (ps.map wt).sum + r.2.own, r.2.calls, P.length + w + r.2.space, cohDepth r.2.events [] []⟩

/-- `run` from any number `w` of qubits, as a guest has them. -/
@[expose] public noncomputable def Prog.runOn (ar : Arity Ω Ξ) (O : Oracle ar) (R : QOracle ar) (P : Prog Ω Ξ)
    (ps : List ℕ) (w T : ℕ) (input : List Word) (m : ℕ) : List (Outcome Ω Ξ (Transcript ar) m) :=
  (exec ar O R T ⟨⟨.root P 0 id w, [], [Store.start ps input], []⟩, ⟨w, .basis 0⟩⟩).map (P.outcome ps w T m)

public theorem Prog.run_eq_runOn (P : Prog Ω Ξ) (ps : List ℕ) (T : ℕ) (input : List Word) (m : ℕ) :
    P.run ar O R ps T input m = P.runOn ar O R ps 0 T input m := rfl

/-- The store, bank and transcript of each halted branch of a run from the store `C`. -/
@[expose] public noncomputable def Prog.runTo (ar : Arity Ω Ξ) (O : Oracle ar) (R : QOracle ar) (fuel : ℕ)
    (P : Prog Ω Ξ) (win : ℕ → ℕ) (w : ℕ) (C : Store) (K : QBank) (x : Transcript ar) : List
      (Store × QBank × Transcript ar) :=
  ((exec ar O R fuel ⟨⟨.root P 0 win w, [], [C], x⟩, K⟩).filter fun r => decide r.1.Final).map
    fun r => (r.1.C, r.1.bank, r.1.side)

/-- The halted branches of a run on any window and bank. -/
public theorem Prog.runTo_eq (fuel : ℕ) (P : Prog Ω Ξ)
    (win : ℕ → ℕ) (w : ℕ) (C : Store) (K : QBank) (x : Transcript ar) :
    Prog.runTo ar O R fuel P win w C K x =
      (branches O R (place win w K.W (P.tree ar.qsig w 0 C fuel)) K x).map fun r => (r.1.1, r.2) := by
  rw [← tree_root]
  exact exec_eq (c := .root P 0 win w C) Control.wellFormed_start fuel

section
omit [DecidableEq Ω] [DecidableEq Ξ]

/-- The `m` bits of the result of the run `t`, on the paths that cost at most `T` when the start costs `c`. -/
@[expose] public noncomputable def Prog.cutAt (ar : Arity Ω Ξ) (c T m : ℕ) (t : Comp ar.qsig (Store × Cost)) :
    Comp ar.qsig (BitVec m) :=
  (weigh (Eff.charge ar.prices) 0 t).bind fun l => if c + l.1.2.steps + l.2 ≤ T then .done (l.1.1.result m) else abort

section
variable {c T m : ℕ} {t : Comp ar.qsig (Store × Cost)}

public theorem Prog.scoped_cutAt {w : ℕ} (h : Scoped w t) : Scoped w (cutAt ar c T m t) :=
  Scoped.bind ((scopedFrom_map (f := Prod.fst)).1 (by rwa [map_fst_weigh])) fun _ => by split; exacts [rfl, trivial]

public theorem Prog.within_cutAt {p : Prices Ω Ξ} {n : ℕ} (h : t.CallsWithin p n) :
    (cutAt ar c T m t).CallsWithin p n :=
  Within.bind (n := 0) ((within_map (f := Prod.fst)).1 (by rwa [map_fst_weigh])) fun _ => by
    split; exacts [trivial, ⟨le_rfl, nofun⟩]

theorem Prog.classical_cutAt (h : t.Classical) : (cutAt ar c T m t).Classical :=
  .bind ((classical_map (f := Prod.fst)).1 (by rwa [map_fst_weigh])) fun _ => by split <;> trivial

/-- If no path costs more than `T`, nothing is cut. -/
public theorem Prog.cutAt_eq (h : ∀ es l, t.Path es l → c + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ T) :
    cutAt ar c T m t = t.map fun l => l.1.result m := by
  conv_rhs => rw [← map_fst_weigh (p := Eff.charge ar.prices) 0 t, map_map, ← bind_done_comp]
  refine bind_congr_path fun es l p => ite_eq_left ?_
  obtain ⟨p, weight⟩ := path_weigh.1 p
  simpa [weight] using h es _ p

end

/-- The output of a run in time `T`: `m` bits, on the paths that cost at most `T`. -/
@[expose] public noncomputable def Prog.timed (P : Prog Ω Ξ) (ar : Arity Ω Ξ) (ps : List ℕ) (w T : ℕ)
    (input : List Word) (m : ℕ) : Comp ar.qsig (BitVec m) :=
  cutAt ar (P.length + w + (ps.map wt).sum) T m (P.tree ar.qsig w 0 (.start ps input) T)

variable (P : Prog Ω Ξ) (ar) (ps : List ℕ) (w T : ℕ) (input : List Word) (m : ℕ)

public theorem Prog.scoped_timed : Scoped w (P.timed ar ps w T input m) := scoped_cutAt (scoped_tree T)

public theorem Prog.within_timed : (P.timed ar ps w T input m).CallsWithin (fun _ => 1) T := within_cutAt within_tree

variable {P} in
public theorem Prog.Classical.timed (h : P.Classical) : Comp.Classical (P.timed ar ps w T input m) :=
  classical_cutAt (h.tree T)

end

/-- The branches that have halted in time are those of `timed`. -/
theorem Prog.run_eq_branches (P : Prog Ω Ξ) (ps : List ℕ) (w T : ℕ) (input : List Word) (m : ℕ) :
    (((P.runOn ar O R ps w T input m).filter (·.halted)).map fun o => (o.out, o.weight, o.side)) =
      (branches O R (P.timed ar ps w T input m) ⟨w, .basis 0⟩ []).map fun r => (r.1, r.2.1.qs.trace.re, r.2.2) := by
  have := congrArg (List.flatMap fun r =>
      if P.length + w + (ps.map wt).sum + r.2.1 ≤ T then [(r.1.result m, r.2.2.1.qs.trace.re, r.2.2.2)] else [])
    (exec_eq_weigh (O := O) (R := R) (x := []) (c := .root P 0 id w (.start ps input)) (K := ⟨w, .basis 0⟩)
      Control.wellFormed_start T 0)
  simp only [List.flatMap_map, Nat.zero_add, ← Nat.add_assoc] at this
  rw [timed, cutAt, branches_bind, List.map_flatMap]
  refine .trans ?_ (this.trans (congrArg (List.flatMap · _) (funext fun r => by split <;> rfl)))
  rw [runOn]
  induction exec ar O R T _ with
  | nil => rfl
  | cons r l ih =>
    by_cases h : r.1.Final <;> by_cases h' : P.length + w + (ps.map wt).sum + r.2.own ≤ T <;>
      simpa [outcome, h, h'] using ih

/-- The payoff of the halted branches, when it reads the output and the transcript. -/
public theorem Prog.haltedPayoff_run_eq_sum (P : Prog Ω Ξ) (ps : List ℕ) (w T : ℕ) (input : List Word) (m : ℕ)
    (pay : BitVec m → Transcript ar → ℝ) :
    haltedPayoff (fun o => pay o.out o.side) (P.runOn ar O R ps w T input m) =
      ((branches O R (P.timed ar ps w T input m) ⟨w, .basis 0⟩ []).map fun r =>
        r.2.1.qs.trace.re * pay r.1 r.2.2).sum := by
  have := congrArg (List.map fun r => r.2.1 * pay r.1 r.2.2) (P.run_eq_branches (O := O) (R := R) ps w T input m)
  simp only [List.map_map, Function.comp_def] at this
  have idle : ∀ o ∈ P.runOn ar O R ps w T input m, o.halted = false → o.weight = 0 :=
    List.forall_mem_map.2 fun _ _ h => ite_eq_right (Bool.eq_false_iff.1 h)
  rw [← this, haltedPayoff]
  generalize P.runOn ar O R ps w T input m = l at idle
  induction l with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.1 idle
    cases h : o.halted <;> simp [h, h₁, ih h₂]

/-- The result of a classical program against an oracle that does not read the transcript. -/
public theorem Prog.result_eq {ar : Arity Ω Empty} {O : Oracle ar}
    {F : (o : Ω) → BitVec (ar.inLen o) → BitVec (ar.outLen o)} (hO : ∀ o t q, O o t q = F o q) {P : Prog Ω Empty}
    (hP : P.Classical) (ps : List ℕ) (input : List Word) (m T : ℕ) :
    P.result ar O ps input m T = (eval (Θ := ar.qsig) F (P.timed ar ps 0 T input m)).getD 0 := by
  have := congrArg (fun l => l.head?.map (·.1)) (P.run_eq_branches (O := O) (R := nofun) ps 0 T input m)
  obtain ⟨r, -, one⟩ := exec_classical (c := .root P 0 id 0 (.start ps input)) (K := ⟨0, .basis 0⟩) O
    Control.wellFormed_start hP.root [] T
  simp only [List.head?_map, Option.map_map, Function.comp_def] at this
  rw [← head?_branches hO (hP.timed ..) ⟨0, .basis 0⟩ [], ← this, result, run_eq_runOn]
  obtain ⟨o, e, h⟩ : ∃ o, (∀ R, P.runOn ar O R ps 0 T input m = [o]) ∧ (o.halted = false → o.out = 0) :=
    ⟨_, fun R => congrArg (List.map _) (one R), fun h => ite_eq_right (Bool.eq_false_iff.1 h)⟩
  cases e' : o.halted <;> simp [e, e', h]

/-! ## The output of a program -/

namespace Prog

omit [DecidableEq Ω] [DecidableEq Ξ]

variable {P : Prog Ω Ξ} {ps : List ℕ} {w T : ℕ} {input : List Word}

/-- The output of `P` on `w` qubits from parameters `ps` and `input`: `m` bits, within the fuel. -/
@[expose] public noncomputable def output (P : Prog Ω Ξ) (Θ : QSig Ω Ξ) (ps : List ℕ) (w fuel : ℕ)
    (input : List Word) (m : ℕ) : Comp Θ (BitVec m) :=
  (P.tree Θ w 0 (.start ps input) fuel).map fun l => l.1.result m

public theorem Classical.output (h : P.Classical) (Θ : QSig Ω Ξ) (ps : List ℕ) (w fuel : ℕ) (input : List Word)
    (m : ℕ) : Comp.Classical (P.output Θ ps w fuel input m) :=
  classical_map.2 (h.tree fuel)

public theorem scoped_output (P : Prog Ω Ξ) (Θ : QSig Ω Ξ) (ps : List ℕ) (w fuel : ℕ) (input : List Word) (m : ℕ) :
    Scoped w (P.output Θ ps w fuel input m) :=
  scopedFrom_map.2 (scoped_tree fuel)

public theorem within_output (P : Prog Ω Ξ) (Θ : QSig Ω Ξ) (ps : List ℕ) (w fuel : ℕ) (input : List Word) (m : ℕ) :
    (P.output Θ ps w fuel input m).CallsWithin (fun _ => 1) fuel :=
  within_map.2 within_tree

public theorem Runs.output_eq {Θ : QSig Ω Ξ} {l : List Word} {m N : ℕ} {t : Comp Θ (BitVec m)} (hT : N ≤ T)
    (h : P.Runs Θ w 0 (.start ps l) t fun a D κ => a = D.result m ∧ P.length + κ.steps ≤ N) :
    P.output Θ ps w T l m = t :=
  h.map_tree_eq (f := (·.result m)) hT

/-- If no path costs more than `T`, nothing is cut. -/
public theorem timed_eq (h : ∀ es l, (P.tree ar.qsig w 0 (.start ps input) T).Path es l →
    P.length + w + (ps.map wt).sum + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ T) (m : ℕ) :
    P.timed ar ps w T input m = P.output ar.qsig ps w T input m :=
  cutAt_eq h

end Prog

end Crypto
