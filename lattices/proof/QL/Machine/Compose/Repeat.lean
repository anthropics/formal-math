/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Compose.Value
import Crypto.Asm.Within
import Crypto.Lang.Program.Sound

/-! # A code is run again until it raises a flag -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp ITree Asm Asm.Code
open Prog (Store Control awt wt)

variable {Ω Ξ ω S : Type} {Θ : QSig Ω Ξ} {V : FnT (effSig Θ) ω} {τ B : ℝ≥0∞} {μ : ω} {F : List Bool → ω → ℝ≥0∞}

/-- Rounds: what a round does, when it can be carried out, what it costs. -/
structure Sys (Θ : QSig Ω Ξ) (S : Type) : Type where
  turn : S → Comp Θ (S ⊕ List Bool)
  ok : S → Prop
  cost : S → ℕ

namespace Sys

variable (Y : Sys Θ S)

/-- The value of the first `n` rounds. -/
@[expose] noncomputable def T (V : FnT (effSig Θ) ω) (τ : ℝ≥0∞) (F : List Bool → ω → ℝ≥0∞) : ℕ → S → ω → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, s, μ => ⨅ _ : Y.ok s, τ * Y.cost s + val V (Y.turn s) (Sum.elim (T V τ F n) F) μ

/-- A bound that one round passes on holds of all rounds. -/
theorem T_le_of_round {P : ω → Prop} (round : ∀ s μ g, P μ → (∀ s μ, P μ → g s μ ≤ B) →
    Y.ok s ∧ τ * Y.cost s + val V (Y.turn s) (Sum.elim g F) μ ≤ B) (n s μ) (hμ : P μ) : Y.T V τ F n s μ ≤ B := by
  induction n generalizing s μ with
  | zero => exact zero_le
  | succ n ih => exact iInf_le_of_le (round s μ _ hμ ih).1 (round s μ _ hμ ih).2

/-- Cheaper rounds, of which the first leaves `e` steps for the start. -/
theorem add_T_le (hV : V.Good ⊤) {k : S → ℕ} {τ' : ℝ≥0∞} (le : ∀ s, τ * k s ≤ τ' * Y.cost s) (F n s μ) {e : ℕ}
    (first : Y.ok s → τ * (e + k s : ℕ) ≤ τ' * Y.cost s) :
    τ * e + { Y with cost := k }.T V τ F n s μ ≤ Y.T V τ' F (n + 1) s μ := by
  induction n generalizing s μ e with
  | zero =>
    exact le_iInf fun ok => le_add_right ((add_zero _).trans_le (le_trans (by gcongr; exact le_self_add) (first ok)))
  | succ n ih =>
    refine le_iInf fun ok => (add_le_add_right (iInf_le _ ok) _).trans ?_
    rw [← add_assoc, ← mul_add, ← Nat.cast_add]
    refine add_le_add (first ok) (val_mono hV ?_ μ)
    rintro _ (s | l) _ μ
    exacts [le_add_self.trans (ih s μ (e := 0) fun _ => by simpa using le s), le_rfl]

end Sys

/-- Run `c` until the word at the address in register 0 is not zero; the result begins after that word, which is read
into the data register `flag`. -/
@[expose] def again (flag : ℕ) (c : Code Ω Ξ) : Code Ω Ξ :=
  doWhile (c ;; atom (.ld flag (.reg 0))) (.zero flag) ;; atom (.aadd 0 (.lit 1))

/-- The test of a data register has no literal. -/
theorem overhead_doWhile (d : ℕ) (c : Code Ω Ξ) : (doWhile c (.zero d)).overhead = c.overhead + 1 := by
  have pool : (doWhile c (.zero d)).pool = c.pool := Std.Commutative.comm (op := (· ∪ ·)) _ ∅
  simp only [overhead, pool, Code.length, Test.size]
  omega

theorem overhead_again (flag : ℕ) (c : Code Ω Ξ) : (again flag c).overhead ≤ c.overhead + 5 := by
  have read : (atom (.ld flag (.reg 0)) : Code Ω Ξ).overhead = 1 := rfl
  have point : (atom (.aadd 0 (.lit 1)) : Code Ω Ξ).overhead ≤ 3 :=
    show 1 + 2 * (DOp.pool (.lit 1)).length ≤ 3 by decide +kernel
  have round := overhead_seq_le c (atom (.ld flag (.reg 0)))
  refine (overhead_seq_le ..).trans ?_
  rw [overhead_doWhile]
  omega

/-- After a round: the word at register 0 is zero and `I` holds, or it is not and the output follows it. -/
@[expose] def After (I : S → Store → Prop) : S ⊕ List Bool → Store → Prop
  | .inl s, D => I s D ∧ D.mem (D.aregs 0) = 0
  | .inr l, D => D.mem (D.aregs 0) ≠ 0 ∧ Shows D.mem (D.aregs 0 + 1) l

variable {Y : Sys Θ S} {I : S → Store → Prop} {flag w : ℕ} {c : Code Ω Ξ} {Z : Invariant} {C : Store} {s : S}

/-- The loop. The body carries out a round, leaves three steps of its cost, and ends with `Ends`. -/
theorem value_again (hV : V.Good ⊤) {Ends : Store → Prop} (first : I s C)
    (stable : ∀ s D x, I s D → I s (D.setReg flag x))
    (read : ∀ D, Z.Holds D → Z.Holds ((Atom.ld flag (.reg 0)).lower.act D))
    (point : ∀ D E x, Ends E → decode D = E.setReg flag x → Z.Holds D → Z.Holds ((Atom.aadd 0 (.lit 1)).lower.act D))
    (body : ∀ s D X μ, Y.ok s → I s D → ∃ k : ℕ, k + 3 ≤ Y.cost s ∧ c.Value Z V τ w D
      (fun E μ => ⨅ (r) (_ : After I r E ∧ Ends E), Sum.elim X F r μ) μ (τ * k + val V (Y.turn s) (Sum.elim X F) μ))
    (hB : ∀ n, Y.T V τ F n s μ ≤ B) : (again flag c).Value Z V τ w C (shownBy F) μ B := by
  refine .seq_least (.loop hV (fun n D μ => ⨅ (s) (_ : I s D), Y.T V τ F n s μ) (fun _ _ _ => nofun)
    (fun n D μ _ => ⟨⨅ (s) (_ : I s D), Y.T V τ F (n + 1) s μ, by simp, .of_iInf₂ fun s hs => .of_iInf fun ok => ?_⟩)
    fun n _ => (iInf₂_le s first).trans (hB n))
  obtain ⟨k, few, round⟩ := body s D (Y.T V τ F n) μ ok hs
  refine .le (.seq ((round.later hV 3).mono (fun E μ => ?_) le_rfl) fun E μ => .atom_of_keeps hV _ fun D _ => read D) ?_
  · simp only [ENNReal.add_iInf]
    refine le_iInf₂ fun r ⟨after, ends⟩ => ?_
    have three : τ * 3 = τ * (1 : ℕ) + (τ * (1 : ℕ) + τ * (1 : ℕ)) := by push_cast; ring
    rw [three, add_assoc, add_assoc]
    refine add_le_add_right (add_le_add_right ?_ _) _
    rcases r with s' | o
    · rw [ite_eq_left (by simpa using after.2)]
      exact le_add_left (iInf₂_le s' (stable _ _ _ after.1))
    · rw [ite_eq_right (by simpa using after.1)]
      exact (Value.least_le (.atom_of_keeps hV _ fun D shown => point D E _ ends shown)).trans
        (add_le_add_right (iInf₂_le o (by simpa using after.2)) _)
  · rw [← add_assoc, ← mul_add]
    exact add_le_add_left (mul_le_mul_right (by norm_cast; omega) _) _

/-- The loop, for a body that halts on every path and leaves three steps of `k s`; nothing is claimed of the space. -/
private theorem value_again_of_runs (hV : V.Good ⊤) {M p} {k : S → ℕ} (sub : (again flag c).pool ⊆ p) (first : I s C)
    (stable : ∀ s D x, I s D → I s (D.setReg flag x))
    (body : ∀ s D, Y.ok s → I s D → c.Runs Θ 0 M w D (Y.turn s) fun r E n => After I r E ∧ n + 3 ≤ k s) :
    (again flag c).Value (.anySpace p) V τ w C (shownBy F) μ (⨆ n, { Y with cost := k }.T V τ F n s μ) :=
  have three {s D} (ok : Y.ok s) (hD : I s D) : 3 ≤ k s :=
    have ⟨_, _, _, _, few⟩ := (body s D ok hD).exists_post
    le_of_add_le_right few
  value_again hV (Y := { Y with cost := k }) (Ends := ⊤) first stable (fun _ hD => Pool.Loaded.setReg hD ..)
    (fun _ _ _ _ _ hD => (Pool.Loaded.atom hD (Pool.union_subset.1 sub).2).2.2)
    (fun s D _ _ ok hD => ⟨k s - 3, (Nat.sub_add_cancel (three ok hD)).le, .of_runs hV ((body s D ok hD).mono
      fun r _ _ h => ⟨Nat.le_sub_of_add_le h.2, fun _ => iInf₂_le r ⟨h.1, trivial⟩⟩)⟩)
    (le_iSup _)

/-- If `R` steps for each unit of the cost of a round leave `e` steps, the first round pays `e` steps for the start. -/
private theorem add_rounds_le (hV : V.Good ⊤) {R e : ℕ} (first : Y.ok s → e ≤ R * Y.cost s)
    (hB : ∀ n, Y.T V (τ * R) F n s μ ≤ B) :
    τ * e + ⨆ n, { Y with cost s := R * Y.cost s - e }.T V τ F n s μ ≤ B := by
  rw [ENNReal.add_iSup]
  refine iSup_le fun n => (Y.add_T_le hV (fun s => ?_) F n s μ fun ok => ?_).trans (hB _) <;>
    rw [mul_assoc, ← Nat.cast_mul]
  · exact mul_le_mul_right (Nat.cast_le.2 (Nat.sub_le ..)) τ
  · rw [Nat.add_sub_cancel' (first ok)]

/-- The program, for a body that halts on every path within `R` steps for each unit of the cost of the round; nothing is
claimed of the space. -/
theorem priced_again (hV : V.Good ⊤) {ps input M} {R : ℕ} (few : ps.length ≤ 4) (first : I s (.start ps input))
    (stable : ∀ s D x, I s D → I s (D.setReg flag x))
    (body : ∀ s D, Y.ok s → I s D → c.Runs Θ 0 M w D (Y.turn s) fun r E k =>
      After I r E ∧ (again flag c).pool.length + k + 3 ≤ R * Y.cost s) (hB : ∀ n, Y.T V (τ * R) F n s μ ≤ B) :
    Priced (again flag c).assemble ps input ⊤ V τ F μ B w := by
  have value := value_again_of_runs hV (τ := τ) (F := F) (μ := μ) (Pool.subset_refl _)
    (k := fun s => R * Y.cost s - (again flag c).pool.length) first stable
    fun s D ok hD => (body s D ok hD).mono fun _ _ _ h => ⟨h.1, by omega⟩
  refine ((value.assemble hV (decode_start few _) fun _ _ => le_rfl).mono
    (add_rounds_le hV (fun ok => ?_) hB)).priced hV
  obtain ⟨_, _, _, -, few⟩ := (body s _ ok first).exists_post
  omega

/-- The same after a code `pre` without effects, which takes `N` steps. -/
theorem priced_seq_again (hV : V.Good ⊤) {ps input M M'} {R N : ℕ} {pre : Code Ω Ξ} (few : ps.length ≤ 4)
    (first : pre.Runs Θ 0 M' w (.start ps input) (.done ()) fun _ E k => I s E ∧ k ≤ N)
    (stable : ∀ s D x, I s D → I s (D.setReg flag x))
    (body : ∀ s D, Y.ok s → I s D → c.Runs Θ 0 M w D (Y.turn s) fun r E k =>
      After I r E ∧ (pre ;; again flag c).pool.length + N + k + 3 ≤ R * Y.cost s)
    (hB : ∀ n, Y.T V (τ * R) F n s μ ≤ B) : Priced (pre ;; again flag c).assemble ps input ⊤ V τ F μ B w := by
  let p := (pre ;; again flag c).pool
  let rounds (μ) := ⨆ n, { Y with cost s := R * Y.cost s - (p.length + N) }.T V τ F n s μ
  have value : (pre ;; again flag c).Value (.anySpace p) V τ w (.start ps input) (shownBy F) μ (τ * N + rounds μ) :=
    .seq (mid := fun E μ => ⨅ _ : I s E, rounds μ)
      (.of_runs hV (X := fun _ => rounds) (first.mono fun _ _ _ h => ⟨h.2, fun _ => iInf_le _ h.1⟩))
      fun _ _ => .of_iInf fun ready => value_again_of_runs hV (Pool.union_subset.1 (Pool.subset_refl _)).2 ready stable
        fun s D ok hD => (body s D ok hD).mono fun _ _ _ h => ⟨h.1, Nat.le_sub_of_add_le' (Nat.add_assoc .. ▸ h.2)⟩
  refine ((value.assemble hV (decode_start few _) fun _ _ => le_rfl).mono ?_).priced hV
  rw [← add_assoc, ← mul_add, ← Nat.cast_add]
  refine add_rounds_le hV (fun ok => ?_) hB
  obtain ⟨_, _, _, ready, -⟩ := first.exists_post
  obtain ⟨_, _, _, -, few⟩ := (body s _ ok ready).exists_post
  omega

end QL.Tape
