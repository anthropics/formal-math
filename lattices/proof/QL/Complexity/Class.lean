/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Sizes.Total
public import QL.Run.Party.Runs.Plays
public import QLStatement.Base.Model.Complexity
import QL.Close.Short.FP
import QL.Close.Short.ToPoly
public import QL.Host.Stacks.Plain

/-! # The trusted class `InNP`: named programs, verifiers -/

public section

namespace QL

open Machine

namespace Promise

variable {α γ : Type} [Enc α] [Enc γ]
  {A : Promise α} {C : Promise γ}

/-- An instance that satisfies the promise is given. -/
abbrev ctx (A : Promise α) : Ctx := .given fun x : A.Instances => x.1

/-- The string of a witness of size at most `m x` is short enough to be guessed. -/
theorem exists_length_prefixCode_le {m : A.Instances → ℕ} (hm : PBd A.ctx m) :
    ∃ᵈ c : ℕ, ∀ (x : A.Instances) (w : BinaryTree),
    w.size ≤ m x → w.prefixCode.length ≤ (bitSize x.1 + 2) ^ c := by
  obtain ⟨c, hc⟩ := ((PBd.const 2).mul hm).exists_le
  refine ⟨c, fun x w hw => ?_⟩
  calc w.prefixCode.length ≤ 2 * m x := by have := w.length_prefixCode; omega
    _ ≤ (leafCount x.1 + 2) ^ c := hc x
    _ ≤ (bitSize x.1 + 2) ^ c := Nat.pow_le_pow_left (leafCount_add_two_le x.1) c

/-! ## Named programs -/

section
variable {α : Type} [Enc α] {A : Promise α} {V : Crypto.Prog Empty Empty} {C c : ℕ}

theorem InNPBy.mono {c' : ℕ} (h : A.InNPBy V C c) (le : c ≤ c') : A.InNPBy V C c' :=
  ⟨h.time, fun x hx => (h.complete x hx).imp fun _ w => ⟨w.1.trans (Nat.pow_le_pow_right (by omega) le), w.2⟩, h.sound⟩

/-- The pairs that `V` accepts and those that it rejects form a problem in P. -/
theorem InNPBy.inNP (h : A.InNPBy V C c) : A.InNP := by
  classical
  have never (p : α × List Bool) (rejects : Maps V C p false) (accepts : Maps V C p true) : False :=
    have shorter := List.prefix_of_prefix_length_le (rejects _ _ (gives_wordsOf p)).2
      (accepts _ _ (gives_wordsOf p)).2
    absurd (shorter (by decide)) (by decide)
  refine ⟨⟨(Maps V C · true), (Maps V C · false)⟩, c, ⟨h.complete, fun x hx w _ => h.sound x hx w⟩,
    fun p => decide (Maps V C p.1 true), ⟨V, C, h.time, fun p => ?_⟩,
    fun p => ⟨decide_eq_true, fun rejects => decide_eq_false (never _ rejects)⟩⟩
  change Maps V C p.1 (decide (Maps V C p.1 true))
  by_cases accepts : Maps V C p.1 true
  · rwa [decide_eq_true accepts]
  · rw [decide_eq_false accepts]
    exact p.2.resolve_left accepts

end

end Promise

/-! ## Verifiers that execute a text -/

open Promise

section
variable {α β : Type} [Enc α] [Enc β] {A : Promise α} {W : α → Type} [∀ x, Enc (W x)] [∀ x, Dec (W x)]
  {R : ∀ x, W x → Prop} {t : ∀ x, W x → Alg noInterface Bool} {m : A.Instances → ℕ}

/-- The machine of a verifier that computes `y x` from the input `x`, reads the witness and executes a text. -/
theorem exists_checker_after {y : α → β} (hy : Poly (.of α) y)
    (hd : PolyDec ((Ctx.of α).ext (fun _ => β) (y · = ·)) fun p => W p.1)
    (time : Brisk (((Ctx.of α).ext (fun _ => β) (y · = ·)).all fun p => W p.1) (fun _ => ⊤) fun p => t p.1.1 p.2.1)
    (sure : ∀ x w, (t x w).Sure ⊤ fun b => b = true ↔ R x w) (hm : PBd A.ctx m)
    (yes : ∀ x, A.yes x.1 → ∃ w, leafCount w ≤ m x ∧ R x.1 w) (no : ∀ x, A.no x → ∀ w, ¬R x w) :
    ∃ᵈ (s : Source) (C₀ : ℕ) (c : ℕ), ∀ C, C₀ ≤ C →
      A.InNPBy s.plain C c ∧ ∀ x, (∀ w, MapsBy s.plain C (x, bitsOf w) (t x w)) ∧
        (A.yes x → ∃ w : W x, bitSize w ≤ (bitSize x + 2) ^ c ∧ Maps s.plain C (x, bitsOf w) true) := by
  classical
  have pair := Poly.given (x := fun p : α × List Bool => p)
  have le := (Ctx.Le.call pair.fst).cut (P := (y · = ·)) (hy.call pair.fst) fun _ => rfl
  obtain ⟨s, C₀, executes⟩ := Feas.exists_fp (f := fun p : α × List Bool => decide (R p.1 (dec (BinaryTree.parse p.2))))
    (time.le (le.cut (hd.feed le pair.snd.val_parse) fun _ => trivial))
    fun p => (sure _ _).mono fun b iff => Bool.eq_iff_iff.2 (iff.trans decide_eq_true_iff.symm)
  obtain ⟨c, short⟩ := Promise.exists_length_prefixCode_le hm
  refine ⟨s, C₀, c, fun C hC => ?_⟩
  have accepts x (h : A.yes x) : ∃ w : W x, bitSize w ≤ (bitSize x + 2) ^ c ∧ Maps s.plain C (x, bitsOf w) true := by
    obtain ⟨w, small, passes⟩ := yes ⟨x, .inl h⟩ h
    refine ⟨w, (congrArg List.length (bitsOf_eq w)).trans_le (short ⟨x, .inl h⟩ _ small), ?_⟩
    simpa [bitsOf_eq, passes] using (executes C hC).1.2 (x, (enc w).prefixCode)
  refine ⟨⟨(executes C hC).1.1, fun x h => ?_, fun x h w => ?_⟩, fun x => ⟨fun w => ?_, accepts x⟩⟩
  · obtain ⟨w, found⟩ := accepts x h
    exact ⟨_, found⟩
  · simpa [no x h] using (executes C hC).1.2 (x, w)
  · simpa [bitsOf_eq] using (executes C hC).2 (x, (enc w).prefixCode)

/-- The same, if nothing is computed in advance. -/
theorem exists_checker (hd : PolyDec (.of α) W) (time : Brisk ((Ctx.of α).all W) (fun _ => ⊤) fun p => t p.1 p.2.1)
    (sure : ∀ x w, (t x w).Sure ⊤ fun b => b = true ↔ R x w) (hm : PBd A.ctx m)
    (yes : ∀ x, A.yes x.1 → ∃ w, leafCount w ≤ m x ∧ R x.1 w) (no : ∀ x, A.no x → ∀ w, ¬R x w) :
    ∃ᵈ (s : Source) (C₀ : ℕ) (c : ℕ), ∀ C, C₀ ≤ C →
      A.InNPBy s.plain C c ∧ ∀ x, (∀ w, MapsBy s.plain C (x, bitsOf w) (t x w)) ∧
        (A.yes x → ∃ w : W x, bitSize w ≤ (bitSize x + 2) ^ c ∧ Maps s.plain C (x, bitsOf w) true) :=
  exists_checker_after (.const ()) (hd.le Ctx.Le.refl.ext.under) (time.le Ctx.Le.refl.ext.under) sure hm yes no

end

/-- A string is read as the object that it spells, and as a non-member `d` if there is none. -/
theorem exists_reader {α : Type} [Enc α] [Dec α] {L : α → Prop} (h : PolyDec (.of (List Bool)) fun _ => α) (d : α)
    (hd : ¬L d) : ∃ φ : List Bool → α,
      Poly (.of (List Bool)) φ ∧ ((ofLanguage fun s => ∃ x, L x ∧ s = bitsOf x) = ofLanguage fun s => L (φ s)) ∧
        ∀ x, φ (bitsOf x) = x := by
  have read := h.app Poly.self.val_parse
  refine ⟨fun s => if bitsOf (dec (BinaryTree.parse s) : α) = s then dec (BinaryTree.parse s) else d,
    .resize (.ite' (read.bitsOf.eq .self) read (.const d)) ((PBd.sz.max (.const (leafCount d))).of_le fun s => ?_),
    congrArg ofLanguage (funext fun s => propext ⟨?_, fun member => ?_⟩), fun x => by simp [bitsOf_eq]⟩
  · split_ifs with spelt
    · exact le_max_of_le_left ((leafCount_le_length_bitsOf _).trans (spelt.symm ▸ (length_lt_leafCount s).le))
    · exact le_max_right ..
  · rintro ⟨x, hx, rfl⟩
    simpa [bitsOf_eq] using hx
  · dsimp only at member
    split at member
    · exact ⟨_, member, Eq.symm ‹_›⟩
    · exact (hd member).elim

end QL
