/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Tab
public import QL.Run.Short.Tactic
public import QL.Text.Alg.Loops.Attempts
public import QL.Text.Alg.Loops.Counter
public import QL.Data.Index.Fun

/-! # The rules for one call after another -/

public section

namespace QL.Feas

open Alg

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α β γ : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} {space : Space}

/-- The outputs so far form a small list, if each is small. -/
private theorem small_outputs {l : ∀ i, List (α i)} {P : ∀ i, β i → Prop} (hl : Poly Γ l) (small : Small Γ β P) :
    Small Γ (fun i => List (β i)) fun i acc => ∃ u v, l i = u ++ v ∧ acc.length ≤ u.length ∧ ∀ y ∈ acc, P i y := by
  refine (small.list hl.leafCount).mono fun i acc ⟨u, v, e, short, all⟩ => ⟨short.trans ?_, all⟩
  exact le_trans (by simp [e]) (length_lt_leafCount (l i)).le

@[poly] theorem mapA {l : ∀ i, List (α i)} {f : ∀ i, α i → Alg (S i) (β i)} (hl : Poly Γ l)
    (hf : Feas (Γ.ext α fun i x => x ∈ l i) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    Feas Γ ans fun i => Alg.mapA (l i) (f i) := by
  refine forEach (fun i u acc => acc.length ≤ u.length ∧ ∀ y ∈ acc, ∃ x, ∃ _ : x ∈ l i, (f i x).Out (ans i) y)
    (fun _ => by simp) ?_ (small_outputs hl ((Small.mem hl).bind hf.small)) hl .nil (bind ?_ (pure (by poly)))
  · rintro i u x v s e ⟨short, outs⟩ _ ⟨y, o, rfl⟩
    exact ⟨by simp [short], List.forall_mem_append.2 ⟨outs, by simpa using ⟨x, by simp [e], o⟩⟩⟩
  · refine feed (f := f) hf Ctx.Le.refl.ext (.resize_small (.fst .var) (Small.mem hl).weaken ?_) ?_ <;>
      rintro ⟨_, _, _, _, e, -⟩ <;> simp [e]

theorem collect {n : Γ.ι → ℕ} {f : ∀ i, ℕ → Alg (S i) (β i)} (hn : Poly Γ n) (bd : PBd Γ n)
    (hf : Feas (Γ.ext (fun _ => ℕ) fun i c => c < n i) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    Feas Γ ans fun i => Alg.collect (n i) (f i) := by
  have hc : Small Γ (fun _ => ℕ) fun i c => c < n i := (Small.nat_le hn).mono fun _ _ => le_of_lt
  let Inv i (s : ℕ × List (β i)) := s.1 ≤ n i ∧ s.2.length = s.1 ∧ ∀ b ∈ s.2, ∃ c, ∃ _ : c < n i, (f i c).Out (ans i) b
  have small : Small Γ (fun i => ℕ × List (β i)) Inv :=
    ((Small.nat_le hn).prod ((hc.bind (β := β) hf.small).list bd)).mono
      fun _ _ ⟨le, length, outs⟩ => ⟨le, length.trans_le le, outs⟩
  refine loop_measure Inv (fun i s => n i - s.1) (by poly)
    (.ite (by poly) (.bind ?_ (.pure (by poly))) (.pure (by poly)))
    small bd (fun _ => ⟨Nat.zero_le _, rfl, nofun⟩) fun i => ?_
  · exact hf.feed Ctx.Le.refl.ext⁺ (.resize_small (.fst (.weakenSub .var)) hc.weaken⁺ fun p => p.2) fun p => p.2
  rintro ⟨c, l⟩ s' ⟨-, length, outs⟩ o
  rw [out_ite] at o
  split at o
  · obtain ⟨b, o, ⟨⟩⟩ := o
    exact ⟨⟨‹_›, congrArg (· + 1) length, List.forall_mem_cons.2 ⟨⟨c, ‹_›, o⟩, outs⟩⟩, Nat.sub_succ_lt_self _ _ ‹_›⟩
  · cases o

@[poly] theorem collect_unary {n : Γ.ι → ℕ} {f : ∀ i, ℕ → Alg (S i) (β i)} (hn : PolyU Γ n)
    (hf : Feas (Γ.ext (fun _ => ℕ) fun i c => c < n i) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    Feas Γ ans fun i => Alg.collect (n i) (f i) := collect hn.toPoly hn.bd hf

variable {t : ∀ i, Alg (S i) (Option (α i))}

@[poly] theorem tries {N : Γ.ι → ℕ} (hN : PolyU Γ N) (h : Feas Γ ans t) :
    Feas Γ ans fun i => Alg.tries (N i) (t i) := by
  refine bind (forEachUntil (fun _ _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
    .unit (.list_replicate hN .unit) .unit (h.weaken.bind (pure ?_))) (pure ?_)
  · exact .option_elim .var (.inl .unit) (.inr .var)
  · exact (Poly.sumCases (f := fun _ _ => none) (g := fun _ => some) .var .none (.some .var)).congr
      fun ⟨_, r, _⟩ => by cases r <;> rfl

@[poly] theorem mapTry {l : ∀ i, List (β i)} {f : ∀ i, β i → Alg (S i) (Option (γ i))} (hl : Poly Γ l)
    (hf : Feas (Γ.ext β fun i x => x ∈ l i) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    Feas Γ ans fun i => Alg.mapTry (l i) (f i) := by
  have small : Small Γ γ fun i y => ∃ x ∈ l i, (f i x).Out (ans i) (some y) :=
    ((Small.mem hl).bind hf.small).of_leafCount_le fun i y ⟨x, hx, o⟩ => ⟨some y, ⟨x, hx, o⟩, Nat.le_add_left ..⟩
  refine bind (forEachUntil (fun i u acc => acc.length ≤ u.length ∧ ∀ y ∈ acc, ∃ x ∈ l i, (f i x).Out (ans i) (some y))
    (fun _ => by simp) ?_ (small_outputs hl small) hl .nil (bind ?_ (pure (by poly)))) (pure ?_)
  · rintro i u x v s _ e ⟨short, outs⟩ ⟨_ | y, o, ⟨⟩⟩
    exact ⟨by simp [short], List.forall_mem_append.2 ⟨outs, by simpa using ⟨x, by simp [e], o⟩⟩⟩
  · refine feed (f := f) hf Ctx.Le.refl.ext (.resize_small (.fst .var) (Small.mem hl).weaken ?_) ?_ <;>
      rintro ⟨_, _, _, _, e, -⟩ <;> simp [e]
  · exact (Poly.sumCases (f := fun _ => some) (g := fun _ _ => none) .var (.some .var) .none).congr
      fun ⟨_, r, _⟩ => by cases r <;> rfl

@[poly] theorem andThen {k : ∀ i, α i → Alg (S i) (Option (γ i))} (h : Feas Γ ans t)
    (hk : Feas (Γ.ext α fun i a => (t i).Out (ans i) (some a)) (fun p => ans p.1) fun p => k p.1 p.2.1) :
    Feas Γ ans fun i => (t i).andThen (k i) :=
  h.bind (option_elim .var (pure .none) (feed (f := k) hk Ctx.Le.refl.ext⁺ .var fun p => p.2.2 ▸ p.1.2.2))

@[poly] theorem tab {J : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enumeration (J i)]
    [∀ i, DecidableEq (J i)] {f : ∀ i, J i → Alg (S i) (β i)} (hJ : PolyEnum Γ J)
    (hf : Feas (Γ.all J) (fun p => ans p.1) fun p => f p.1 p.2.1) : Feas Γ ans fun i => Alg.tab (f i) := by
  refine bind (mapA hJ (feed (f := f) hf Ctx.Le.refl.ext .var fun _ => trivial)) ?_
  refine congr (pure ?_) fun p => by rw [dite_eq_left (length_of_out_mapA p.2.2)]
  exact Poly.pairs.1 ((hJ.weaken.list_zip .var).congr fun p => List.ext_getElem
    (by simp [length_of_out_mapA p.2.2, Enumeration.card]) fun k _ _ => by simp [Enumeration.nodup.idxOf_getElem])

open Classical in
@[poly] theorem whether {line} {R : Γ.ι → Prop} {t e : ∀ i, Alg (S i) (β i)} (hR : Poly Γ R)
    (ht : Feas (Γ.sub R) (fun p => ans p.1) fun p => t p.1)
    (he : Feas (Γ.sub fun i => ¬R i) (fun p => ans p.1) fun p => e p.1) :
    Feas Γ ans fun i => Alg.whether line (R i) (t i) (e i) := .step_test hR ht he

end QL.Feas
