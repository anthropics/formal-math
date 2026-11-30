/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Basic
public import PaperDetails.Common.Alg.Logged
import QL.Text.Alg.Law.Coupled
import QL.Text.Alg.Law.Weights
import QL.Prob.Coupling.Pmf

/-! # The coupling of the logs of two procedures (P02 Fact A.1 (c)) -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α : Type} {O O' : ∀ q, PMF (S.Answer q)} {t : Alg S α} {μ ν : PMF α} {e : ℝ}

theorem wp_logged {E : Fn S} {ans} (hE : E.Good ans) (τ) (f : α → ℝ≥0∞) (l) :
    (t.logged l).wp E τ (fun z => f z.1) = t.wp E τ f := by
  induction t generalizing l with
  | pure | note | ask => rfl
  | bind t k ih ih' => rw [logged, wp_bind, wp_bind, ← ih _ l]; exact congrArg _ (funext fun p => ih' ..)
  | loop b s ih =>
    refine le_antisymm (le_iInf₂ fun X hX => wp_loop_le (fun p => X p.1) (fun p => le_of_eq_of_le ?_ (hX p.1)) (s, l))
      (le_iInf₂ fun X hX =>
        (wp_loop_le (fun s => ⨅ l, X (s, l)) (fun s => le_iInf fun l => le_trans ?_ (hX (s, l))) s).trans
        (iInf_le _ l))
    · rw [← ih p.1 _ p.2, wp_bind]
      congr 2
      funext ⟨r, m⟩
      cases r <;> rfl
    · rw [← ih s _ l, wp_bind]
      refine add_le_add_right (wp_mono hE ?_) _
      rintro ⟨_ | _, m⟩ -
      exacts [iInf_le _ m, le_rfl]

theorem Law.logged (h : t.Dist (.one O) μ) : ∃ μ', (t.logged []).Dist (.one O) μ' ∧ μ'.map Prod.fst = μ := by
  obtain ⟨μ', law⟩ := Ends.lawful (O := O) ((wp_logged (Laws.good _ 0) 0 (fun _ => 1) []).ge.trans' h.ends)
  exact ⟨μ', law, (law.map Prod.fst).unique fun f => (wp_logged (Laws.good _ 0) 0 f []).trans (h f)⟩

/-- P02 Fact A.1 (c). Both procedures are given by the text `t`: the earlier choices determine the query `q` that
describes the next choice, whose conditional distribution is `O q` in the first procedure and `O' q` in the second. If
the sum of the distances over the choices of a run is at most `e` (in the mean), then all choices, and the outputs,
agree except with probability `e`: the runs are coupled call by call, each call by a maximal coupling. -/
theorem Law.exists_coupling (h : t.Dist (.one O) μ) (h' : t.Dist (.one O') ν) (he : 0 ≤ e)
    (le : t.wp ((Laws.one O).fn fun q => .ofReal ((O q).totalVariation (O' q))) 0 0 ≤ .ofReal e) :
    ∃ γ : PMF ((α × History S) × α × History S), (t.logged []).Dist (.one O) (γ.map Prod.fst) ∧
      (t.logged []).Dist (.one O') (γ.map Prod.snd) ∧ γ.map (·.1.1) = μ ∧ γ.map (·.2.1) = ν ∧
        γ.prob {z | z.1 ≠ z.2} ≤ e := by
  obtain ⟨μ', d, rfl⟩ := h.logged
  obtain ⟨ν', d', rfl⟩ := h'.logged
  choose γ fst snd differ using fun q => PMF.Coupled.of_tv (O q) (O' q)
  obtain ⟨Γ, -, rfl, rfl, total⟩ := d.coupledRuns fst snd
    (fun q => (PMF.ofReal_pr ..).ge.trans (ENNReal.ofReal_le_ofReal (differ q))) d'
  refine ⟨Γ, d, d', (PMF.map_comp ..).symm, (PMF.map_comp ..).symm, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff he, PMF.ofReal_pr]
  exact total.trans ((wp_logged (Laws.good _ _) 0 0 []).trans_le le)

/-- The outputs of the two procedures. -/
theorem Law.tv_le_of_coupling (h : t.Dist (.one O) μ) (h' : t.Dist (.one O') ν) (he : 0 ≤ e)
    (le : t.wp ((Laws.one O).fn fun q => .ofReal ((O q).totalVariation (O' q))) 0 0 ≤ .ofReal e) :
    μ.totalVariation ν ≤ e := by
  obtain ⟨γ, -, -, rfl, rfl, H⟩ := h.exists_coupling h' he le
  exact (γ.tv_map_map_le ..).trans ((γ.pr_mono fun z (hz : _ ≠ _) e => hz (congrArg Prod.fst e)).trans H)

end QL.Alg
