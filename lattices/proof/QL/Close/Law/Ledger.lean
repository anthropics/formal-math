/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Wp
import QL.Close.Words.Shown

/-! # Weights of the points of a run

The clause `Executes` speaks of single branches. A ledger gives each point of a run its probability. If the calls
and the records of a text are weighed as `E` says, the whole text is weighed as `t.wp E 0` says. -/

public section

open scoped ENNReal

namespace QL.Consistency

variable {E N α β σ : Type}

/-- Each term of the first sum that is not zero lies below a term of its own in the second. -/
theorem tsum_le_of_cover {ι κ : Type} {F : ι → ℝ≥0∞} {G : κ → ℝ≥0∞} (φ : κ → ι)
    (cover : ∀ i, F i = 0 ∨ ∃ k, φ k = i ∧ F i ≤ G k) : ∑' i, F i ≤ ∑' k, G k := by
  refine (ENNReal.tsum_le_tsum fun i => ?_).trans_eq (ENNReal.tsum_fiberwise G φ)
  obtain zero | ⟨k, e, le⟩ := cover i
  exacts [zero.trans_le zero_le, le.trans (ENNReal.le_tsum (f := fun b : φ ⁻¹' {i} => G b) ⟨k, e⟩)]

/-- The expectation of `g`, if `R v a` says that the point `v`, of weight `W v`, is reached with the value `a`. -/
@[expose] noncomputable def total (W : N → ℝ≥0∞) (R : N → α → Prop) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' p : N × α, ⨆ _ : R p.1 p.2, W p.1 * g p.2

section
variable {W : N → ℝ≥0∞} {R : N → α → Prop} {g : α → ℝ≥0∞} {u : N}

theorem total_mono {R'} (h : ∀ v a, R v a → R' v a) : total W R g ≤ total W R' g :=
  ENNReal.tsum_le_tsum fun _ => iSup_le fun r => le_iSup_of_le (h _ _ r) le_rfl

/-- One point, one value. -/
theorem total_le_of_eq {a : α} (h : ∀ v b, R v b → v = u ∧ b = a) : total W R g ≤ W u * g a := by
  refine (tsum_le_of_cover (G := fun _ : Unit => W u * g a) (fun _ => (u, a)) fun ⟨v, b⟩ => ?_).trans_eq (by simp)
  by_cases r : R v b
  · obtain ⟨rfl, rfl⟩ := h _ _ r
    exact .inr ⟨(), rfl, by simp⟩
  · simp [r]

/-- One part after the other. -/
theorem total_seq {R' : N → α → N → β → Prop} {Q : N → β → Prop} {f : β → ℝ≥0∞}
    (h : ∀ v b, Q v b → ∃ v₁ a, R v₁ a ∧ R' v₁ a v b) (le : ∀ v a, R v a → total W (R' v a) f ≤ W v * g a) :
    total W Q f ≤ total W R g := by
  refine (tsum_le_of_cover (G := fun k : (N × α) × N × β => ⨆ _ : R k.1.1 k.1.2, ⨆ _ : R' k.1.1 k.1.2 k.2.1 k.2.2,
    W k.2.1 * f k.2.2) (·.2) fun p => ?_).trans ?_
  · by_cases r : Q p.1 p.2
    · obtain ⟨v₁, a, first, rest⟩ := h _ _ r
      exact .inr ⟨((v₁, a), p), rfl, by simp [first, rest]⟩
    · simp [r]
  · rw [ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun p => ?_
    by_cases r : R p.1 p.2
    · simpa only [r, iSup_true, total] using le _ _ r
    · simp [r]

/-- A bound for all stages is a bound for their union. -/
theorem total_le_of_stages {Rn : ℕ → N → α → Prop} (grows : ∀ n v a, Rn n v a → Rn (n + 1) v a)
    (h : ∀ v a, R v a → ∃ n, Rn n v a) {c} (le : ∀ n, total W (Rn n) g ≤ c) : total W R g ≤ c := by
  have mono (p : N × α) : Monotone fun n => ⨆ _ : Rn n p.1 p.2, W p.1 * g p.2 :=
    monotone_nat_of_le_succ fun _ => iSup_le fun r => le_iSup_of_le (grows _ _ _ r) le_rfl
  refine ENNReal.tsum_eq_iSup_sum.trans_le (iSup_le fun s => ?_)
  refine (Finset.sum_le_sum fun p _ => iSup_le fun r => ?_).trans
    ((ENNReal.finsetSum_iSup_of_monotone (s := s) mono).trans_le (iSup_le fun n => ?_))
  · exact have ⟨n, h⟩ := h _ _ r; le_iSup_of_le n (le_iSup_of_le h le_rfl)
  · exact (ENNReal.sum_le_tsum s).trans (le n)

end

/-- The lists of events that are seen at the beginning of a run lead to points, which have weights. -/
structure Ledger (E N : Type) where
  Seen : List E → Prop
  point : List E → N
  weight : N → ℝ≥0∞
  earlier : ∀ l l', Seen (l ++ l') → Seen l
  finite : ∀ v, weight v ≠ ⊤
  fades : ∀ l l', weight (point l) = 0 → weight (point (l ++ l')) = 0

namespace Ledger

variable (Λ : Ledger E N)

/-- An execution in `B` leads from `u` to `v` and returns `a`. -/
@[expose] def Leads (B : Behavior E α) (u v : N) (a : α) : Prop :=
  ∃ past l, Λ.Seen (past ++ l) ∧ Λ.point past = u ∧ Λ.point (past ++ l) = v ∧ B l (some a)

/-- From each point on, an expectation over the value of `B` is at most `F`. -/
@[expose] def Weighs (B : Behavior E α) (F : (α → ℝ≥0∞) → ℝ≥0∞) : Prop :=
  ∀ u g, total Λ.weight (Λ.Leads B u) g ≤ Λ.weight u * F g

variable {Λ} {B : Behavior E α} {u : N} {g : α → ℝ≥0∞}

/-- Bounds may be taken together. -/
theorem total_le_iInf {ι : Sort*} {c : ι → ℝ≥0∞} (h : ∀ i, total Λ.weight (Λ.Leads B u) g ≤ Λ.weight u * c i) :
    total Λ.weight (Λ.Leads B u) g ≤ Λ.weight u * ⨅ i, c i := by
  by_cases zero : Λ.weight u = 0
  · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun p => ENNReal.iSup_eq_zero.2 ?_)) zero_le
    rintro ⟨past, l, -, rfl, e, -⟩
    rw [← e, Λ.fades _ _ zero, zero_mul]
  · exact ENNReal.mul_iInf_of_ne zero (Λ.finite u) ▸ le_iInf h

/-- At most `n` rounds. -/
private def Within (B : σ → N → N → σ ⊕ α → Prop) : ℕ → σ ⊕ α → N → N → α → Prop
  | _, .inr a, u, v, b => v = u ∧ b = a
  | 0, .inl _, _, _, _ => False
  | n + 1, .inl s, u, v, b => ∃ v₁ y, B s u v₁ y ∧ Within B n y v₁ v b

private theorem Within.succ {B : σ → N → N → σ ⊕ α → Prop} {n y u v b} (h : Within B n y u v b) :
    Within B (n + 1) y u v b := by
  induction n generalizing y u with
  | zero => cases y; exacts [h.elim, h]
  | succ n ih =>
    cases y
    · exact have ⟨_, _, first, rest⟩ := h; ⟨_, _, first, ih rest⟩
    · exact h

private theorem total_rounds {B : σ → Behavior E (σ ⊕ α)} {X : σ → ℝ≥0∞}
    (body : ∀ s u, total Λ.weight (Λ.Leads (B s) u) (Sum.elim X g) ≤ Λ.weight u * X s) (s) :
    total Λ.weight (Λ.Leads (.Rounds B s) u) g ≤ Λ.weight u * X s := by
  have within n y u : total Λ.weight (Within (fun s => Λ.Leads (B s)) n y u) g ≤ Λ.weight u * Sum.elim X g y := by
    induction n generalizing y u with
    | zero => cases y; exacts [by simp [total, Within], total_le_of_eq fun _ _ => id]
    | succ n ih =>
      cases y
      exacts [(total_seq (fun _ _ => id) fun v y _ => ih y v).trans (body ..), total_le_of_eq fun _ _ => id]
  refine total_le_of_stages (fun _ _ _ => Within.succ) ?_ fun n => within n (.inl s) u
  rintro _ a ⟨past, l, seen, rfl, rfl, run⟩
  generalize e : some a = o at run
  induction run generalizing past with
  | within | ended => cases e
  | last one => cases e; exact ⟨1, _, _, ⟨past, _, seen, rfl, rfl, one⟩, rfl, rfl⟩
  | more one _ rest =>
    rw [← List.append_assoc] at seen ⊢
    exact have ⟨n, h⟩ := rest _ seen e; ⟨n + 1, _, _, ⟨past, _, Λ.earlier _ _ seen, rfl, rfl, one⟩, h⟩

/-- If calls and records are weighed, so is the text. -/
theorem Weighs.shown {S : Interface} {D : Display S E} {F : Fn S} (call : ∀ q, Λ.Weighs (D.call q) (F q))
    (note : ∀ v, Λ.Weighs (D.note v) (· ())) (t : Alg S α) : Λ.Weighs (t.Shown D) (t.wp F 0) := by
  induction t with
  | pure a =>
    refine fun u g => total_le_of_eq ?_
    rintro _ _ ⟨_, _, -, rfl, rfl, run⟩
    obtain ⟨rfl, rfl⟩ := Alg.shown_pure.1 run
    exact ⟨by simp, rfl⟩
  | ask q => exact call q
  | note v => exact note v
  | bind t k ih ih' =>
    refine fun u g => (total_seq (R' := fun v a => Λ.Leads ((k a).Shown D) v) ?_ fun v a _ => ih' a v g).trans (ih ..)
    rintro _ b ⟨past, _, seen, rfl, rfl, run⟩
    obtain ⟨_, a, _, first, rest, rfl⟩ := Alg.shown_bind.1 run
    rw [← List.append_assoc] at seen ⊢
    exact ⟨_, a, ⟨past, _, Λ.earlier _ _ seen, rfl, rfl, first⟩, _, _, seen, rfl, rfl, rest⟩
  | loop b s ih =>
    exact fun u g => total_le_iInf fun X => total_le_iInf fun hX => total_rounds
      (fun s u => (ih s u _).trans (mul_le_mul_right (le_add_self.trans (hX s)) _)) s

end Ledger

end QL.Consistency
