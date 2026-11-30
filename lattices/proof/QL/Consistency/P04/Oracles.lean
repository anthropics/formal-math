/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Runs.History
import QL.P04.Explore.Proof
public import QL.P04.Printed.State

/-! # Paper 4: the hypotheses on oracles, states and bases can be met, for all parameters -/

public section

namespace QL.P04

open Matrix Real
open scoped MatrixOrder

variable (P : Par)

/-- The hypotheses of `FineTheorem` and `Theorem_6_3` on the choices and on the oracle. -/
theorem Par.exists_serves (est : Scale ℝ P.n → PMF ℚ) :
    ∃ (ch : Choices ℝ P.n) (K : _), ch.Fine ∧ P.Serves est ch K := by
  obtain ⟨ch, coarse, total⟩ := exists_choices P
  choose a ha using total
  exact ⟨ch, Sum.rec est fun q => .pure (a q), coarse.toFine, fun _ _ => rfl,
    fun q _ h => PMF.eq_of_mem_support_pure h ▸ ha q⟩

variable {P} {B : Matrix (Fin P.n) (Fin P.n) ℝ}

/-- The first state meets the hypotheses of `pe_stop` and `rg_no_exact`, and represents a state as in
`Printed.IsState.flat`. -/
theorem State.exists_ready (hB : IsUnit B.det) : ∃ s : State ℝ P.n, s.real.Ready B ∧ s.l = P.k ∧
    ∃ L H Φ, Printed.Coords (L := L) B H s.real Φ ∧ Printed.IsState B H Φ := by
  obtain ⟨ch, coarse, total⟩ := exists_choices P
  obtain ⟨S, hS⟩ := total (.inr (.inl ⟨_, (State.top P).N⟩))
  let _ : Enc ℝ := ⟨fun _ => .nil⟩
  have chosen : (State.top P).choose.Out ch { State.top P with S } := by exact ⟨S, hS, Alg.out_step.2 rfl⟩
  obtain ⟨ready, level⟩ := State.ready_top coarse.toFine hB _ chosen
  exact ⟨_, ready, level, ready.toValid.exists_printed⟩

/-- The answers in `pe_stop` and `rg_no_exact` can be given to every query: accurate estimates, choices, and a
step 3 that does not return YES (Lemma 7.4). -/
theorem Par.exists_answers (O : Oracle P.Query) : ∃ ch : Choices ℝ P.n, ch.Coarse P 1 0 ∧
    ∀ q, ∃ a, ((P.accurate (𝕜 := ℝ) O).add ch).add (P.candSome (𝕜 := ℝ)) q a := by
  obtain ⟨ch, coarse, total⟩ := exists_choices P
  refine ⟨ch, coarse, ?_⟩
  rintro ((x | q) | x)
  · obtain ⟨a, near⟩ := exists_rat_near (P.accept O x.F (re x.H)) (ε := (2 * P.eps : ℝ))
      (mul_pos two_pos (Rat.cast_pos.2 Par.eps_pos))
    exact ⟨a, fun _ => (abs_sub_comm ..).trans_le near.le⟩
  · exact total q
  by_cases drawable : P.Drawable x
  · have likely := (lem_high drawable.dims drawable.psd drawable.primal).1
    obtain ⟨v, good⟩ := MeasureTheory.nonempty_of_measureReal_ne_zero (lt_of_lt_of_le (by norm_num) likely).ne'
    exact ⟨some v, fun _ e => Option.some.inj e ▸ good, fun _ => nofun⟩
  · exact ⟨none, nofun, fun h => absurd h drawable⟩

/-- `Returns` is not void: if every query has an answer, there is an output. -/
theorem Returns.exists_out {S : Interface} {α : Type} {t : Alg S α} {ans : AllowedAnswers S} {Q : α → Prop}
    (h : Returns t ans Q) (total : ∀ q, ∃ a, ans q a) : ∃ a, t.Out ans a ∧ Q a := by
  obtain ⟨⟨N, ends⟩, output⟩ := h
  choose answer allowed using total
  let 𝒪 : S.Oracle := fun _ q => .pure (answer q)
  have answers h q : 𝒪 h q ∈ Laws.on ans q := fun _ ha => PMF.eq_of_mem_support_pure ha ▸ allowed q
  by_contra! none
  have stopped : (t.run 𝒪 (N + 1) [] 0).toOuterMeasure {x | x.out = .none} = 1 := by
    refine (PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun x hx => Option.eq_none_iff_forall_ne_some.2 fun a ha => ?_
    have out : t.Out ans a := (Alg.out_of_run answers hx ha).mono fun _ a ⟨_, law, ne⟩ => law a ne
    exact none a out (output a out)
  have rounds := Alg.stopped_mul_le_cost (t := t) (O := 𝒪) (n := N + 1) (h := []) (r := 0) 0 1
  have few : ∑' x, t.run 𝒪 (N + 1) [] 0 x * x.cost 0 1 0 ≤ N := PMF.tsum_mul_le fun x hx => by
    have le : x.rounds ≤ N := (Nat.le_add_left ..).trans (ends 𝒪 (fun h q _ => answers h q) _ x hx)
    obtain ⟨_ | _, _, _⟩ := x <;> simpa [Run.cost] using le
  rw [stopped, one_mul, mul_one] at rounds
  exact N.not_succ_le_self (mod_cast rounds.trans few)

/-- A multiple of `H` is an operator as in Lemma 5.2 (`Par.Ok.samples_drawn`), for all bases. -/
private theorem Par.kept_smul {ι : Type} [Fintype ι] [DecidableEq ι] (F : Fam P.n ι) {H : Matrix ι ι ℝ}
    (hH : H.PosDef) : P.Kept F H ((P.n / (2 * π)) • H) :=
  have pos : 0 < P.n / (2 * π) := by have := P.two_le_n; positivity
  ⟨hH.smul pos, fun _ _ => (sch_smul _ pos.ne').ge⟩

variable (P) in
/-- The hypotheses of `samples_drawn` on the bases and operators, with the blocks `k` and `k - 1`, the latter of full
rank. -/
theorem Par.exists_adm : ∃ (F : Fam P.n (Fin (P.n + 1))) (H Ω : Matrix _ _ ℝ), F.Valid P.k ∧ (∃ t, F.lev t = P.k) ∧
    (∀ i : Fin P.n, F.lev i.succ = P.k - 1) ∧ H.PosDef ∧ P.Adm F H ∧ P.Kept F H Ω := by
  have lower : P.k - 1 < P.k := Nat.sub_one_lt (Nat.one_le_iff_ne_zero.1 P.one_le_k)
  let F : Fam P.n (Fin (P.n + 1)) := ⟨Fin.cons P.k fun _ => P.k - 1, Fin.val, Fin.cons 0 (Pi.single · 1)⟩
  let c : ℝ := P.low (P.k - 1) ^ 2 + 1
  have pos : 0 < c := by positivity
  have posDef : (c • (1 : Matrix (Fin (P.n + 1)) _ ℝ)).PosDef := PosDef.one.smul pos
  refine ⟨F, _, _, ⟨?_, ?_, fun _ _ _ => Fin.ext, F.u, ?_⟩, ⟨0, rfl⟩, fun _ => rfl, posDef, fun i hi a => ?_,
    P.kept_smul F posDef⟩
  · exact Fin.cases le_rfl fun _ => lower.le
  · intro a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [F, lower.ne]
  · intro a b
    cases a using Fin.cases <;> cases b using Fin.cases <;> simp [F, lower.ne, Pi.single_apply, eq_comm]
  · obtain rfl : P.k - 1 = i := by
      obtain ⟨a, rfl⟩ := a
      cases a using Fin.cases
      exacts [absurd hi (lt_irrefl _), rfl]
    rw [sch_smul _ pos.ne', sch, inv_one, submatrix_one _ Subtype.val_injective, inv_one]
    refine le_sqrt_of_sq_le (le_distSq fun u hu => ?_)
    have own : (Pi.single a 1 + u : _ → ℝ) a = 1 := by simp [hu a]
    have long : 1 ≤ (Pi.single a 1 + u : _ → ℝ) ⬝ᵥ (Pi.single a 1 + u) :=
      le_of_eq_of_le (by rw [own, mul_one]) (Finset.single_le_sum (fun b _ => mul_self_nonneg _) (Finset.mem_univ a))
    rw [quad_apply, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [sq_nonneg (P.low (P.k - 1) : ℝ)]

end QL.P04
