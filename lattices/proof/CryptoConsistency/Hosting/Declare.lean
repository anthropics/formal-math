/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Hosting.Call

/-! # The length of a result is declared

The trusted `run` reads a given number of bits; a string function tells its length in a register. -/

namespace Crypto.Complexity

open ITree Asm Hosting
open Prog hiding Runs
open scoped PolyBd

/-- Run `P` and declare the length of its result. -/
public abbrev Hosting.declaring (X : Lengths) (P : Prog Empty Empty) : Code Empty Empty :=
  host X.load point (fun _ => true) Arity.empty.emb .same .qsame P

/-- At level `n i` the host puts out the result of the run in any time up to `T i`. -/
public theorem Hosting.tracks_declaring (X : Lengths) (P : Prog Empty Empty) {n T : ℕ → ℕ} (hn : PolyBd n)
    (hT : PolyBd T) : ∃ B, PolyBd B ∧ ∀ i l {t}, t ≤ T i → (declaring X P).assemble.Tracks .steps noOracle 0 0
      (.start [n i] l)
      (P.timed .empty [X.level.eval (n i)] 0 t (readWords (memOf l) 0 (X.input.eval (n i))) (X.bits.eval (n i))) Puts
      (B i) :=
  ⟨_, polyBd_hostBound _ _ hn (X.polyBd_loadCost.comp hn) hT (.const 0), fun _ _ _ le => map_id _ ▸
    tracks_relay (ar := .empty) (prepares_load X _ _) shaped_empty rfl concludes_point
      (by rintro _ rfl; exact delivers_timed.mono_bound le)⟩

/-- The result of a classical program that runs in polynomial time is a polynomial-time string function, whatever level
it is told, however many words of the input it is given, and however many bits are read. -/
public theorem polyTimeStr_result {C : Prog Empty Empty} {T : ℕ → ℕ} (ℓ lv b : LenExpr) (cl : C.Classical)
    (hT : PolyBd T) (within : ∀ n, C.Within .empty [lv.eval n] 0 (T n)) {O : Oracle .empty} :
    Machine.PolyTimeStr fun x => bitList (C.result .empty O [lv.eval x.length]
      (readWords (memOf (inputWords x)) 0 (ℓ.eval x.length)) (b.eval x.length) (T x.length)) := by
  let X : Lengths := { input := ℓ, level := lv, bits := b }
  obtain ⟨B, hB, run⟩ := tracks_declaring X C .var hT
  obtain ⟨d, time, out⟩ := exists_outputs_of_tracks b.polyBd hB (fun n _ => (within n).total_timed trivial _)
    fun n l => run n l le_rfl
  exact ⟨(declaring X C).assemble, d, classical_host X.classical_load cl nofun trivial,
    fun n => uses_time_iff.2 (time n), fun x => out x _ ((within _).timed_eq_done cl trivial)⟩

end Crypto.Complexity
