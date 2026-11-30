/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Desk
public import QLStatement.P01.Lemmas.Descent.Messages
import QL.Machine.Runs.Markov
import QL.P01.RankTwoQueryBits
public import QL.Poly.Basic
import QL.P01.Zero.Trusted.Approx

/-! # The length of a rank-two program is at most its time -/

public section

namespace QL

open Crypto Filter Topology
open scoped ENNReal

/-- The steps of a run include the length of the program. -/
theorem OracleLaw.LasVegas.length_le {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar}
    {P : Prog Ω Empty} {ps input} {N : ℝ≥0∞} (h : K.LasVegas P ps input N) : P.length ≤ N := by
  have classical := h.terminates.classical
  have limit := ENNReal.Tendsto.const_mul (a := P.length) ((OracleLaw.terminates_iff (m := 0)).1 h.terminates)
    (.inl one_ne_zero)
  refine (mul_one _).ge.trans (le_of_tendsto' limit fun T => le_trans ?_ (h.steps T))
  rw [← OracleLaw.mean_mul, OracleLaw.mean_classical classical, OracleLaw.mean_classical classical]
  refine ENNReal.tsum_le_tsum fun t =>
    mul_le_mul_right (iSup_mono fun O => iSup₂_mono fun r hr => iSup_mono fun _ => ?_) _
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 hr
  exact (mul_one _).trans_le (Nat.cast_le.2 ((Nat.le_add_right ..).trans (Nat.le_add_right ..)))

namespace Part3

open Common ModuleLattices _root_.QL.RankTwo

/-- There is a short input for the rank-two oracle. -/
theorem exists_short_query : ∃ᵈ c : ℕ, ∀ k, ∃ q : Query (EN k), bitSize q ≤ (2 * 2 ^ k) ^ c := by
  obtain ⟨c, written⟩ := exists_length_le
  refine ⟨12 * c, fun k => ?_⟩
  let P : Descent.Par := ⟨1, 0, ⟨0, by simp⟩, le_rfl⟩
  have bits := (P.isQuery_query (0 : EN k) fun j => by
    simp [show coord (0 : EN k) j = 0 by simpa using coord_natCast_mul (k := k) 0 0 j]).bits_le_of_eq (n := 0) rfl
  refine ⟨_, (written k _).trans ((Nat.pow_le_pow_left (bits.trans ?_) c).trans_eq (pow_mul ..).symm)⟩
  calc _ = 2 ^ 10 * (2 ^ k) ^ 2 := by ring
    _ ≤ 2 ^ 12 * (2 ^ k) ^ 12 := by gcongr <;> omega
    _ = _ := (mul_pow ..).symm

/-- If `B` takes `t` steps on some input, then `t` may stand for the length of `B`. -/
theorem _root_.QL.Common.SolvesByLetters.absorb {α β γ : Type} [Enc α] [Enc β] [Enc γ] {B P} {q : γ} {x : α}
    {L L' : OracleClass sampSig.Query sampSig.Answer} {u ok} {good : β → Prop} {t N : ℝ≥0∞}
    (time : VegasByLetters B q L' u t) (h : SolvesByLetters P x L L' u ok good (B.length + N)) :
    SolvesByLetters P x L L' u ok good (t + N) :=
  ⟨h.classical, h.sure, fun K speaks kept =>
    (h.steps K speaks kept).mono (add_le_add_left (time K speaks kept).length_le _)⟩

end Part3

end QL
