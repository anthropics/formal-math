/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Hosting.Servers
import CryptoConsistency.Deterministic.Sure
import Crypto.Spec.Solves

/-! # A function that is computed surely is computed without the coin

The host answers every toss by the word 0. -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog Hosting
open scoped PolyBd

variable {m : LenExpr} {G : Prog (Adjoin Empty) Empty} {c : ℕ} {f : (n : ℕ) → BitVec n → BitVec (m.eval n)}

variable (m G) in
/-- Run `G` with the coin at 0, and put out `m` bits. -/
public abbrev withoutCoin : Prog Empty Empty :=
  (served { bits := m } (fun _ => true) coinArity.emb G Arity.empty.emb fun _ => zeroWord).assemble

variable (m) in
/-- This is one host program with its guest plugged in. -/
public theorem exists_plug_eq_withoutCoin :
    ∃ H : HostProgram (Adjoin Empty) Empty Empty Empty, ∀ G, H.plug G = withoutCoin m G :=
  exists_hostProgram ..

/-- It is classical if the guest is. -/
public theorem classical_withoutCoin (cl : G.Classical) : (withoutCoin m G).Classical :=
  classical_served cl fun _ => rfl

/-- The host takes polynomial time and puts out the strings of the function. -/
public theorem outputs_withoutCoin (cl : G.Classical)
    (h : G.Solves (fun n => .compute toWords (f n)) (fun n => { time := poly c n }) 1) :
    ∃ d, (∀ n, (withoutCoin m G).Within .empty [n] 0 (poly d n)) ∧
      ∀ x, Machine.Outputs (withoutCoin m G) x (strFn m f x) (poly d x.length) := by
  obtain ⟨B, hB, served⟩ := tracks_served { bits := m } _ coinArity.emb G Arity.empty.emb (fun _ => zeroWord) (.poly c)
    (.const (wt 0 + 1))
  let t n l := metered .steps coinArity.qsig G n (m.eval n) (poly c n) (poly c n) (readWords (memOf l) 0 (words n))
  obtain ⟨d, time, out⟩ := exists_outputs_of_tracks (P := withoutCoin m G) m.polyBd hB
    (t := fun n l => (simulate (answeredBy fun | none, _ => .done 0) 0 (t n l) ()).map (·.1))
    (fun n l => all_map.2 (all_simulate (I := fun _ => True) (fun | none, _, _, _ => .done trivial) nofun
      (show (t n l).Total from all_bind.2 (((h.uses n).time.all_tree trivial).mono fun _ _ short =>
        (ite_eq_left short.1).symm ▸ .done trivial)) 0 trivial).total)
    fun _ _ => served rfl rfl shaped_empty shaped_coin rfl delivers_metered fun | none, _, _, _ => delivers_zeroWord
  refine ⟨d, time, fun x => out x _ ?_⟩
  have value := simulate_metered (Θ := noOracle) (μ := .steps) cl (fun | none, _, _ => rfl) fun r hr =>
    have ⟨halted, win⟩ := run_of_sure cl (h.success _ (.ofBoolListLE x)) nofun r hr
    ⟨halted, (exists_path_of_halted hr halted).1, winScore_eq_one.1 win⟩
  simp only [t, readWords_input]
  exact congrArg (map _) ((congrArg (fun a => simulate (answeredBy a) ..) (funext fun | none => rfl)).trans value)

end Crypto.Complexity
