/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Resources
import Crypto.Machine.Paths
import Crypto.Machine.Runs

/-! # Programs as black boxes

`Prog.Computes` says which computation a program performs on each input and how long it takes when its oracle calls are
charged at arbitrary prices. It is what a host needs to know of its guest, and what is known of the host in turn. -/

namespace Crypto

open ITree Crypto.Comp

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ}

namespace Prog

/-- On `Inp` the program returns `m` words as `t` does, in time `T p` when calls cost `p`. The `weight` says whether
idle coherent calls are free (`Eff.count`) or cost their price, as in the time of a run (`Eff.charge`). -/
public structure Computes (P : Prog Ω Ξ) (Θ : QSig Ω Ξ) (ps : List ℕ) (w : ℕ) {m : ℕ}
    (t : List Word → Comp Θ (Fin m → Word)) (T : Prices Ω Ξ → ℕ) (Inp : List Word → Prop := fun _ => True)
    (weight : Prices Ω Ξ → Eff Ω Ξ → ℕ := Eff.count) : Prop where
  width_le : ∀ p, w ≤ T p
  runs : ∀ p input, Inp input → P.Runs Θ w 0 (.start ps input) (weigh (weight p) 0 (t input))
    fun x D κ => x.1 = D.words m ∧ P.length + w + (ps.map wt).sum + κ.steps + x.2 ≤ T p

/-- The run with the weight of its path; the steps include those of the calls. -/
public theorem Runs.weighed {P : Prog Ω Ξ} {w pc : ℕ} {C : Store} {t : Comp Θ α} {R : α → Store → Cost → Prop}
    (h : P.Runs Θ w pc C t R) (c : Eff Ω Ξ → ℕ) : P.Runs Θ w pc C (weigh c 0 t) fun r D κ => R r.1 D κ ∧
      ∃ es, t.Path es r.1 ∧ r.2 = Trace.weight c es ∧ Trace.weight (Eff.charge Θ.callSteps) es ≤ κ.steps := by
  obtain ⟨total, f, run⟩ := runs_iff.1 h
  refine runs_iff.2 ⟨all_weigh.2 total, f, (run.trans (rel_weigh c 0 t)).of_path ?_⟩
  rintro es l r machine weighed ⟨_, ⟨κ, hκ, result⟩, rfl, -⟩
  obtain ⟨path, weight⟩ := path_weigh.1 weighed
  exact ⟨κ, hκ, result, es, path, weight.trans (Nat.zero_add _), (weight_callSteps_le machine).trans hκ.1⟩

/-- Calls that cost at most `x` times their steps cost at most `x` times the steps of the run. -/
public theorem Runs.weigh_le {P : Prog Ω Ξ} {w pc : ℕ} {C : Store} {t : Comp Θ α} {R : α → Store → Cost → Prop}
    (h : P.Runs Θ w pc C t R) {c : Prices Ω Ξ} {x : ℕ} (hc : ∀ o, c o ≤ x * Θ.callSteps o) :
    P.Runs Θ w pc C (weigh (Eff.count c) 0 t) fun r D κ => R r.1 D κ ∧ r.2 ≤ x * κ.steps := by
  have calls := Trace.weight_le_mul (Θ := Θ) (p := Eff.count c) (p' := Eff.charge Θ.callSteps) (x := x) fun e => by
    cases e <;> first | exact hc _ | exact Nat.zero_le _
  exact (h.weighed _).mono fun r D κ ⟨result, es, _, weight, steps⟩ =>
    ⟨result, weight.trans_le ((calls es).trans (Nat.mul_le_mul_left x steps))⟩

/-- The first `m` words of the result, within the fuel. -/
@[expose] public noncomputable def outputWords (P : Prog Ω Ξ) (Θ : QSig Ω Ξ) (ps : List ℕ) (w fuel m : ℕ)
    (input : List Word) : Comp Θ (Fin m → Word) :=
  (P.tree Θ w 0 (.start ps input) fuel).map fun l => l.1.words m

variable {P : Prog Ω Ξ} {ps : List ℕ} {w m : ℕ} {t : List Word → Comp Θ (Fin m → Word)} {T : Prices Ω Ξ → ℕ}
  {Inp : List Word → Prop}

public theorem map_outputWords {fuel b : ℕ} (hb : words b ≤ m) (input : List Word) :
    (P.outputWords Θ ps w fuel m input).map (bitsOfWords b) = P.output Θ ps w fuel input b := by
  simp [outputWords, output, Store.bitsOfWords_words _ hb]

/-- A program known by a bound along the paths of its run. -/
public theorem Computes.of_all {fuel : ℕ} (hw : ∀ p, w ≤ T p) (h : ∀ p l, Inp l →
    (P.tree Θ w 0 (.start ps l) fuel).All fun es r =>
      P.length + w + (ps.map wt).sum + r.2.steps + Trace.weight (Eff.count p) es ≤ T p) (m : ℕ) :
    P.Computes Θ ps w (P.outputWords Θ ps w fuel m) T Inp := by
  refine ⟨hw, fun p l hl => ?_⟩
  rw [outputWords, weigh_map]
  refine .map (((runs_tree (h p l hl).total).weighed (Eff.count p)).mono ?_)
  rintro ⟨_, calls⟩ D κ ⟨rfl, es, path, rfl, -⟩
  exact ⟨rfl, (h p l hl).path path⟩

namespace Computes

variable {weight : Prices Ω Ξ → Eff Ω Ξ → ℕ} (h : P.Computes Θ ps w t T Inp weight) {input : List Word} (hi : Inp input)
include h hi

/-- With enough fuel the machine's computation is `t`. -/
public theorem outputWords_eq {fuel : ℕ} {p : Prices Ω Ξ} (hT : T p ≤ fuel + w) :
    P.outputWords Θ ps w fuel m input = t input :=
  map_fst_weigh (p := weight p) 0 (t input) ▸ (((h.runs p input hi).rel_tree fun _ _ _ _ _ r => by omega).mono
    fun _ _ ⟨_, _, r⟩ => r.1.symm).map_eq

public theorem output_eq {fuel b : ℕ} {p : Prices Ω Ξ} (hT : T p ≤ fuel) (hb : words b ≤ m) :
    P.output Θ ps w fuel input b = (t input).map (bitsOfWords b) := by
  rw [← h.outputWords_eq hi (le_add_right hT), map_outputWords hb]

public theorem total : (t input).Total := by
  rw [← map_fst_weigh (p := weight 0) 0 (t input)]; exact all_map.2 (h.runs 0 input hi).total

public theorem classical (hP : P.Classical) : (t input).Classical :=
  h.outputWords_eq hi (p := 0) le_self_add ▸ classical_map.2 (hP.tree _)

end Computes

variable [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ}

/-- In a time that the program keeps to, a run puts out what `t` does. -/
public theorem Computes.timed_eq {t : List Word → Comp ar.qsig (Fin m → Word)} {weight}
    (h : P.Computes ar.qsig ps w t T Inp weight) {time b : ℕ} (hW : P.Within ar ps w time Inp) {input : List Word}
    (hi : Inp input) {p : Prices Ω Ξ} (hT : T p ≤ time) (hb : words b ≤ m) :
    P.timed ar ps w time input b = (t input).map (bitsOfWords b) :=
  (hW.timed_eq hi le_rfl b).trans (h.output_eq hi hT hb)

/-- A program makes no more counted calls than the computation that it computes. -/
public theorem Computes.counted [Fintype Ω] [Fintype Ξ] {q : ℕ} {t : List Word → Comp ar.qsig (Fin m → Word)}
    {counted : Ω → Bool} (h : P.Computes ar.qsig ps w t T) (calls : ∀ l, (t l).CallsLe (ar.counting counted) q) :
    P.Counted ar ps w q counted := by
  refine (atHalt_iff fun _ _ => id).2 fun l _ fuel es r p => (ar.sum_counts counted es).trans_le ?_
  have all := h.outputWords_eq trivial (le_add_right (le_max_right fuel (T 0))) ▸ calls l
  exact (all_map.1 all).path (path_tree_mono p (le_max_left ..))

/-! ## With idle calls charged -/

namespace Computes

section
omit [DecidableEq Ω] [DecidableEq Ξ]
variable (h : P.Computes Θ ps w t T Inp Eff.charge)
include h

/-- A bound on the time with idle coherent calls charged is one without. -/
public theorem count : P.Computes Θ ps w t T Inp := by
  refine ⟨h.width_le, fun p l hl => ?_⟩
  have rel (t : Comp Θ (Fin m → Word)) (k k') (le : k' ≤ k) :
      Rel (fun a b => a.1 = b.1 ∧ b.2 ≤ a.2) (weigh (Eff.charge p) k t) (weigh (Eff.count p) k' t) := by
    induction t generalizing k k' with
    | done => exact .done ⟨rfl, le⟩
    | ask e _ _ ih => exact .ask fun r => ih r _ _ (Nat.add_le_add le (Eff.count_le_charge p e))
  exact ((h.runs p l hl).rel (rel _ 0 0 le_rfl)).mono fun _ _ _ ⟨_, ⟨e, le⟩, h⟩ => ⟨e ▸ h.1, by omega⟩

end

variable {t : List Word → Comp ar.qsig (Fin m → Word)} (h : P.Computes ar.qsig ps w t T Inp Eff.charge)
include h

public theorem within : P.Within ar ps w (T ar.prices) Inp :=
  within_of_runs (h.runs ar.prices) fun _ _ _ _ _ _ path h => by have := (path_weigh.1 path).2; omega

/-- At any later time the program has halted with the output of `t`. -/
public theorem «at» {T' : ℕ} (hT : T ar.prices ≤ T') : P.Within ar ps w T' Inp ∧
    ∀ l, Inp l → ∀ b, words b ≤ m → P.output ar.qsig ps w T' l b = (t l).map (bitsOfWords b) :=
  ⟨h.within.mono hT, fun _ hl _ short => h.output_eq hl hT short⟩

end Computes

end Prog

end Crypto
