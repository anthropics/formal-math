/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sampler.Gather
public import QL.Close.Words.Asked
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists

/-! # The calls of the algorithms of Propositions 7.4 and 7.5 -/

public section

namespace QL.Alg

variable {S : Interface} {β : Type} {t : Alg S β}

theorem Lists.callsAre {l} (h : t.Lists l) : t.CallsAre l := fun seen a run =>
  have same : (⟨fun q seen _ => seen = [q], fun _ seen _ => seen = []⟩ : Display S S.Query) = .queries ⊤ := by
    simp [Display.queries]
  h seen a (same ▸ run)

end QL.Alg

namespace QL.Sampler

open Alg

variable {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ)

/-- All `m n` samples are taken. -/
theorem calls_gather {place : List ℕ} (H : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (n : ℕ) :
    (gather place G X H sSq n).Lists (.replicate (m * n) (formDraw G X H sSq)) := by
  have considered (l y) : (consider place H⁻¹ sSq l y).Lists [] := .first .step fun _ => .first .step fun _ => .step
  have samples := Lists.forEach (l := List.range (m * n)) (s := [])
    fun _ l => (Lists.ask (S := drawSig) (q := formDraw G X H sSq)).first (considered l)
  rw [← List.map_eq_flatMap, List.map_const', List.length_range] at samples
  exact .step_bind (samples.first fun _ => .step)

private theorem lists_shape (ε : ℚ) :
    (shape G X ε).Lists (.replicate (m * blockLen m ε) (shapeDraw G X (widthSq m))) :=
  .step_bind (.step_bind (calls_gather G X _ _ _))

/-- PAPER. Proof of Proposition 7.4, Step 1: the samples. -/
theorem calls_shape {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ) :
    (shape G X ε).CallsAre (.replicate (m * blockLen m ε) (formDraw G X (ratM G) (widthSq m))) :=
  (lists_shape G X ε).callsAre

/-- The samples of a round in the proof of Proposition 7.5. -/
theorem calls_round (even : Bool) (I) (ε lSq : ℚ) : (roundBy even G I ε (X, lSq)).CallsAre
    (.replicate (m * blockLen m ε) (shapeDraw ((factorOf even m lSq : ℤ) • G) X (widthSq m))) :=
  Lists.callsAre <| .step_bind <| (lists_shape _ X ε).first fun
    | none => .pure
    | some _ => .step_bind .pure

end QL.Sampler
