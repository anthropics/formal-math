/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Certificates
public import Crypto.Machine.Runs
import Crypto.Machine.Footprint
import Crypto.Machine.Gauge
import Crypto.Machine.Paths

/-! # Space is at most time: a run adds at most one word a step to the footprint of its start -/

namespace Crypto.Prog

open Crypto.Comp ITree

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ}

theorem gauge_fp : Gauge (·.fp) 1 where
  atom u C := by exact_mod_cast (fp_act C u).trans_eq (by simp)
  write C v ws := by exact_mod_cast (fp_mem C v ws).trans_eq (by simp)
  bit C _ _ := by exact_mod_cast fp_regs C ..
  guest C v ℓ lv := by exact_mod_cast (fp_guest C v ℓ lv).trans_eq (by simp)

theorem Control.fp_le_pot (c : Control Ω Ξ Unit) : c.fp ≤ c.pot (·.fp) 1 := by
  simp only [Control.fp, Control.pot, Nat.cast_add, Nat.cast_one, one_mul, Nat.cast_list_sum, List.map_map]
  exact add_le_add le_rfl (List.sum_le_sum fun _ _ => Nat.cast_le.2 (Nat.le_add_right ..))

/-- The peak of a run that starts with a transition of `n` steps from `c` to `c'`. -/
theorem Control.peak_le {base n s k : ℕ} {c c' : Control Ω Ξ Unit} {es} (step : (c.next Θ base).Path es (c', n))
    (rest : s ≤ c'.pot (·.fp) 1 + k) : (max c.fp s : ℕ) ≤ c.pot (·.fp) 1 + (n + k : ℕ) := by
  rw [Nat.mono_cast.map_max]
  exact max_le (le_add_right c.fp_le_pot) (rest.trans (by grw [(gauge_fp.next c).path step]; simp [add_assoc]))

variable {P : Prog Ω Ξ} {w pc : ℕ} {C : Store}

/-- On the paths of the computation of a program. -/
public theorem space_le_of_path_tree {f es l} (p : (P.tree Θ w pc C f).Path es l) : l.2.space ≤ C.fp + l.2.steps := by
  have all := Control.path_tree_induction (motive := fun _ c _ l => l.2.space ≤ c.pot (·.fp) 1 + l.2.steps)
    (fun _ c _ => le_add_right c.fp_le_pot) (fun _ _ _ _ _ _ _ step _ ih => Control.peak_le step ih) p
  simpa [← Nat.cast_add] using all

/-- For a relation that reads the steps only. -/
public theorem Runs.with_space {t : Comp Θ α} {R : α → Store → ℕ → Prop} {tot}
    (h : P.Runs Θ w pc C t (fun a D κ => R a D κ.steps) tot) :
    P.Runs Θ w pc C t (fun a D κ => R a D κ.steps ∧ κ.space ≤ C.fp + κ.steps) tot :=
  Control.Runs.of_path h fun _ _ l _ p _ ⟨κ, le, r⟩ => ⟨⟨κ.steps, l.2.space⟩, ⟨le.1, le_rfl⟩, r,
    (space_le_of_path_tree p).trans (Nat.add_le_add_left le.1 _)⟩

variable [DecidableEq Ω] [DecidableEq Ξ] {ar : Arity Ω Ξ} {O : Oracle ar} {R : QOracle ar}

theorem space_le_pot {base fuel : ℕ} {c : Control Ω Ξ Unit} {K : QBank} {x} (h : c.WellFormed False base K.W) :
    ∀ r ∈ exec ar O R fuel (c.cfg K x), r.2.space ≤ c.pot (·.fp) 1 + r.2.own := by
  induction fuel generalizing c K x with
  | zero => exact List.forall_mem_singleton.2 (le_add_right c.fp_le_pot)
  | succ fuel ih =>
    simp only [exec, List.forall_mem_flatMap, List.forall_mem_map]
    intro first hfirst rest hrest
    obtain ⟨_, c', n, K', x', path, e, formed, own, space⟩ := path_of_mem_step h hfirst
    have peak := Control.peak_le path (ih formed rest (e ▸ hrest))
    show ((max (max c.fp first.2.space) rest.2.space : ℕ) : ℕ∞) ≤ _ + (0 + first.2.own + rest.2.own : ℕ)
    rw [space, Nat.max_zero]
    exact peak.trans (add_le_add_right (Nat.cast_le.2 (by omega)) _)

/-- On every branch of the machine, halted or not. -/
public theorem space_le_of_mem_exec {fuel : ℕ} {win : ℕ → ℕ} {K : QBank} {x r}
    (hr : r ∈ exec ar O R fuel ((Control.root P pc win w C).cfg K x)) : r.2.space ≤ C.fp + r.2.own := by
  simpa [← Nat.cast_add] using space_le_pot Control.wellFormed_start r hr

/-- The time of a program bounds its space. -/
public theorem Within.spaceWithin {ps : List ℕ} {T : ℕ} {Inp : List Word → Prop} (h : P.Within ar ps w T Inp) :
    P.SpaceWithin ar ps w T Inp := by
  refine atHalt_of_onRuns (T := T) (fun _ _ => id) fun O R input hi r hr => ⟨(h O R input hi r hr).1, ?_⟩
  refine le_trans ?_ (h O R input hi r hr).2
  obtain ⟨_, branch, rfl⟩ := List.mem_map.1 hr
  have := space_le_of_mem_exec (P := P) branch
  have := fp_start ps input
  dsimp only [outcome]; omega

end Crypto.Prog
