/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Worst
public import QL.Machine.Value.Mean
public import Crypto.Machine.Exec
import Crypto.Machine.Paths
import Crypto.Words.Memory

/-! # Runs that are cut off, and their price -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Store Control)
open scoped ENNReal

variable {Ω Ξ ω : Type} {Θ : QSig Ω Ξ}

/-- What is seen of a run that is cut off: the last store if the run has ended, and the cost. -/
@[expose] noncomputable def seenOf (l : Control Ω Ξ Unit × Cost) : Option Store × Cost :=
  (if l.1.Final then some l.1.C else none, l.2)

variable (Θ) in
/-- The run on fuel above `w` qubits, so seen. -/
@[expose] noncomputable def ptree (w n : ℕ) (c : Control Ω Ξ Unit) : Comp Θ (Option Store × Cost) :=
  (c.cut Θ w n).map seenOf

section Ptree

variable {c : Control Ω Ξ Unit} {w : ℕ}

theorem ptree_final (h : c.Final) (n : ℕ) : ptree Θ w n c = .done (some c.C, ⟨0, c.fp⟩) := by
  simp [ptree, Control.cut_final h, seenOf, h]

theorem ptree_zero (h : ¬c.Final) : ptree Θ w 0 c = .done (none, ⟨0, c.fp⟩) := by simp [ptree, Control.cut, seenOf, h]

theorem ptree_succ (n : ℕ) : ptree Θ w (n + 1) c =
    (c.next Θ w).bind fun r => (ptree Θ w n r.1).map fun l => (l.1, ⟨r.2, c.fp⟩ + l.2) := by
  simp [ptree, Control.cut, seenOf]

/-- Every path ends, and a run that has not ended has used its fuel. -/
theorem all_ptree (c : Control Ω Ξ Unit) (n : ℕ) : (ptree Θ w n c).All fun _ l => l.1 = none → n ≤ l.2.steps :=
  all_map.2 (Control.steps_cut.mono fun _ _ h none => h.1 (by simpa [seenOf] using none))

/-- The ended runs are those of `tree`. -/
theorem tree_eq_ptree (c : Control Ω Ξ Unit) (n : ℕ) :
    c.tree Θ w n = (ptree Θ w n c).bind fun l => l.1.elim abort fun D => .done (D, l.2) := by
  rw [Control.tree_eq_cut, ptree, bind_map]
  exact congrArg _ (funext fun l => by by_cases final : l.1.Final <;> simp [seenOf, final])

/-- The paths of `tree` are the paths of the cut run that end in a store. -/
theorem path_tree_iff {n es l} : (c.tree Θ w n).Path es l ↔ (ptree Θ w n c).Path es (some l.1, l.2) := by
  simp [Control.path_tree_iff_cut, ptree, path_map, seenOf, eq_comm]

theorem mem_branches_ptree {ar : Arity Ω Empty} {O : Crypto.Oracle ar} {n j : ℕ} {c : Control Ω Empty Unit} {R B x b}
    (hb : b ∈ branches O R (ptree ar.qsig 0 n c) B x) (ended : b.1.1.isSome) :
    b ∈ branches O R (ptree ar.qsig 0 (n + j) c) B x := by
  simp only [ptree, Control.cut_add, branches_bind, branches_map, List.mem_map, List.mem_flatMap] at hb ⊢
  obtain ⟨b, hb, rfl⟩ := hb
  have final : b.1.1.Final := by simpa [seenOf] using ended
  have last := Control.fp_le_cut.path (path_of_mem_branches hb).choose_spec.1
  refine ⟨b, ⟨b, hb, ((b.1.1, ⟨0, b.1.1.fp⟩), b.2), by simp [Control.cut_final final, branches], ?_⟩, rfl⟩
  simp [Prod.ext_iff, Cost.ext_iff, last]

end Ptree

/-- The bits `l` lie in the memory from the address `a` on. -/
@[expose] def Shows (mem : ℕ → Word) (a : ℕ) (l : List Bool) : Prop :=
  ∀ j < l.length, (mem (a + j / 64)).getLsbD (j % 64) = l.getD j false

theorem Shows.getLsbD_eq {mem : ℕ → Word} {a j m : ℕ} {l : List Bool} (h : Shows mem a l) (hj : j < m)
    (hl : j < l.length) :
    (readBits mem a m).getLsbD j = l.getD j false := (getLsbD_readBits _ _ _ _ hj).trans (h j hl)

/-- `τ` for each step and `post` of the last store; infinite if more than `M` words have been used. -/
@[expose] noncomputable def payOn (M : ℕ∞) (τ : ℝ≥0∞) (post : Store → ω → ℝ≥0∞) (l : Option Store × Cost) (μ : ω) :
    ℝ≥0∞ := ⨅ _ : l.2.space ≤ M, τ * l.2.steps + l.1.elim 0 fun D => post D μ

/-- What the last store of a whole program is worth. -/
noncomputable abbrev shownBy (F : List Bool → ω → ℝ≥0∞) (D : Store) (μ : ω) : ℝ≥0∞ :=
  ⨅ (o) (_ : Shows D.mem (D.aregs 0) o), F o μ

/-- `τ` for each step and `F` of the output. -/
@[expose] noncomputable def pay (M : ℕ∞) (τ : ℝ≥0∞) (F : List Bool → ω → ℝ≥0∞) : Option Store × Cost → ω → ℝ≥0∞ :=
  payOn M τ (shownBy F)

/-- At every time the value of the run on `w` qubits is at most `B`. -/
@[expose] def Priced (P : Prog Ω Ξ) (ps : List ℕ) (input : List Word) (M : ℕ∞) (V : FnT (effSig Θ) ω) (τ : ℝ≥0∞)
    (F : List Bool → ω → ℝ≥0∞) (μ : ω) (B : ℝ≥0∞) (w : ℕ := 0) : Prop :=
  ∀ n, val V (ptree Θ w n (.root P 0 id w (.start ps input))) (pay M τ F) μ ≤ B

variable {V : FnT (effSig Θ) ω} {τ c B B' : ℝ≥0∞} {μ : ω} {M : ℕ∞} {F F' : List Bool → ω → ℝ≥0∞} {l : Option Store ×
    Cost}

theorem pay_lt (h : pay M τ F l μ < c) :
    l.2.space ≤ M ∧ τ * l.2.steps + l.1.elim 0 (shownBy F · μ) < c :=
  (iInf_lt_iff.1 h).elim fun h h' => ⟨h, h'⟩

theorem le_pay : τ * l.2.steps + l.1.elim 0 (shownBy F · μ) ≤ pay M τ F l μ := le_iInf fun _ => le_rfl

theorem pay_mono (h : ∀ l μ, F l μ ≤ F' l μ) : pay M τ F l μ ≤ pay M τ F' l μ := by
  refine iInf_mono fun _ => add_le_add le_rfl ?_
  obtain ⟨_ | D, _⟩ := l
  exacts [le_rfl, iInf₂_mono fun _ _ => h ..]

variable {P : Prog Ω Ξ} {ps : List ℕ} {input : List Word}

theorem Priced.mono (h : Priced P ps input M V τ F μ B) (e : B ≤ B') : Priced P ps input M V τ F μ B' :=
  fun n => (h n).trans e

theorem Priced.anti (h : Priced P ps input M V τ F' μ B) (hV : V.Good ⊤) (e : ∀ l μ, F l μ ≤ F' l μ) :
    Priced P ps input M V τ F μ B :=
  fun n => (val_mono hV (fun _ _ _ _ => pay_mono e) μ).trans (h n)

theorem Priced.one {κ : ℕ} (h : Priced P [κ, 0] input M V τ F μ B) : Priced P [κ] input M V τ F μ B := by
  unfold Priced at h ⊢
  rwa [← Prog.Store.start_append_zero]

/-- Prices in another unit. -/
theorem Priced.scale {ν nx} {c : ℝ≥0∞} (h : Priced P ps input M (lin (Θ := Θ) ν nx) (c * τ) (fun l μ => c * F l μ) μ B)
    (h₀ : c ≠ 0) (h₁ : c ≠ ⊤) : Priced P ps input M (lin (Θ := Θ) ν nx) τ F μ (c⁻¹ * B) := fun n => by
  rw [← one_mul (val ..), ← ENNReal.inv_mul_cancel h₀ h₁, mul_assoc, ← averages_lin.val_mul]
  refine mul_le_mul_right ((val_mono good_lin (fun _ ⟨o, k⟩ _ μ => le_iInf fun sp => ?_) μ).trans (h n)) _
  refine (mul_le_mul_right (iInf_le _ sp) c).trans ?_
  rw [mul_add, mul_assoc]
  refine add_le_add_right ?_ _
  cases o with
  | none => exact (mul_zero c).le
  | some D => exact le_iInf₂ fun o ho => mul_le_mul_right (iInf₂_le o ho) c

/-! ## Programs without coherent names -/

/-- The run of `P` on fuel `n`. -/
noncomputable abbrev cutRun (ar : Arity Ω Empty) (P : Prog Ω Empty) (ps : List ℕ) (w n : ℕ) (input : List Word) :
    Comp ar.qsig (Option Prog.Store × Cost) := ptree ar.qsig w n (.root P 0 id w (.start ps input))

variable {ar : Arity Ω Empty} {P : Prog Ω Empty} {w n p : ℕ}

theorem classical_cutRun (hP : P.classical) : (cutRun ar P ps w n input).Classical :=
  classical_map.2 ((Prog.Classical.root hP).cut n)

/-- A call is paid by a step. -/
theorem weight_le_steps (hp : ∀ o, ar.price o ≤ p) (c : Control Ω Empty Unit) (n : ℕ) :
    (ptree ar.qsig w n c).All fun es l => Trace.weight (Eff.charge ar.prices) es ≤ p * l.2.steps := by
  refine all_map.2 (Control.steps_cut.mono fun es _ h => le_trans ?_ (Nat.mul_le_mul_left p h.2))
  refine Trace.weight_le_mul (fun e => ?_) es
  cases e
  case call o => exact (hp o).trans (Nat.le_mul_of_pos_right p (Nat.succ_pos _))
  case qcall o | idle o => exact o.elim
  all_goals exact Nat.zero_le _

theorem Priced.pay_le {F : List Bool → Unit → ℝ≥0∞}
    (h : Priced P ps input M (worst ar.qsig) τ F () B w) {es l}
    (path : (cutRun ar P ps w n input).Path es l) : pay M τ F l () ≤ B := (le_val_worst path).trans (h n)

end QL.Tape
