/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Pi
import QL.Prob.Tail.Growth

/-! # Independent samples span a space -/

public section

namespace PMF

open QL Expect Module Submodule

/-- If each sample lies in a given proper subspace with probability at most `q`, then `n t` independent samples fail to
span the space, of dimension `n`, with probability at most `n q^t`. -/
theorem pr_pi_span_ne_top_le {α K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {v : α → V} {q : ℝ} {t m : ℕ} (μ : Fin m → PMF α) (hq : 0 ≤ q)
    (h : ∀ i (W : Submodule K V), W ≠ ⊤ → (μ i).prob {a | v a ∈ W} ≤ q) (hm : finrank K V * t ≤ m) :
    (pi μ).prob {x | span K (Set.range fun i => v (x i)) ≠ ⊤} ≤ finrank K V * q ^ t := by
  have spans {m} (μ : Fin m → PMF α) (W : Submodule K V) :
      (pi μ).map (fun x => W ⊔ span K (Set.range fun i => v (x i))) =
      (List.ofFn μ).foldlM (fun W ν => ν.map fun a => W ⊔ K ∙ v a) W := by
    induction m generalizing W with
    | zero => simp [pmf]
    | succ m ih =>
      simp only [pi_succ, List.ofFn_succ, pmf, ← ih, Fin.range_fin_succ, span_insert, sup_assoc]
      rfl
  have blocks := pr_rounds_lt_blocks (I := ⊤) (len := fun W : Submodule K V => finrank K W) (l := List.ofFn μ)
    (k := fun ν W => (ν.map fun a => W ⊔ K ∙ v a).lex) (s := ⊥) ENNReal.ofReal_ne_top
    (fun ν hν W _ => grows_lex (p := 1 - q) (fun W' hW' => ?_) fun lt => ?_) trivial (Nat.le_add_left ..)
    (hm.trans_eq List.length_ofFn.symm)
  · rw [← lex_foldlM, pr_lex, ← spans, pr_map, sub_sub_cancel, ← ENNReal.ofReal_pow hq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at blocks
    exact (pr_mono _ fun x hx => finrank_lt (by simpa using hx)).trans blocks
  · obtain ⟨a, -, rfl⟩ := (mem_support_map_iff ..).1 hW'
    exact ⟨trivial, finrank_mono le_sup_left⟩
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hν
    have proper : W ≠ ⊤ := by
      rintro rfl
      simp at lt
    rw [pr_map]
    refine le_trans (by linarith [h i W proper, (μ i).pr_compl {a | v a ∈ W}]) (pr_mono _ (A := {a | v a ∈ W}ᶜ) ?_)
    exact fun a ha => (finrank_sup_span_singleton ha).ge

end PMF
