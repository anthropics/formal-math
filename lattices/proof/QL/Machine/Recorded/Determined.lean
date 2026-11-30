/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Strays
public import QL.Tactic.Small

/-! # The exchanges of a run determine the output of the text

In `ByLetters` and `AsksInBits` the output is read from `m` bits, for every `m`, if it is shorter. This asks something
because the exchanges of a run determine the output of the text. -/

public section

namespace QL.Machine

open Crypto Common

variable {Ω α σ : Type} {ar : Arity Ω Empty} {S : Interface}

/-- The exchanges determine where an execution ends and what it returns. -/
@[expose] def Firm (B : Behavior (Sight ar) α) : Prop :=
  ∀ ⦃l l' a b⦄, B l (some a) → B l' (some b) → ∀ ⦃r r'⦄,
    exchanges (l.map (·.1)) ++ r = exchanges (l'.map (·.1)) ++ r' →
      a = b ∧ exchanges (l.map (·.1)) = exchanges (l'.map (·.1))

private theorem exchanges_append (l l' : List (Sight ar)) :
    exchanges ((l ++ l').map (·.1)) = exchanges (l.map (·.1)) ++ exchanges (l'.map (·.1)) := by
  simp [exchanges]

private theorem exchanges_idle {l : List (Sight ar)} (idle : Idle l) : exchanges (l.map (·.1)) = [] :=
  List.filterMap_eq_nil_iff.2 <| List.forall_mem_map.2 fun e member => by
    obtain ⟨_, _, is | is⟩ := idle e member <;> rw [is]

private theorem Firm.framed {B : Behavior (Sight ar) α} (h : Firm B) : Firm B.framed := by
  rintro _ _ a b ⟨_, l, rfl, idle, shown⟩ ⟨_, l', rfl, idle', shown'⟩ r r'
  simpa only [exchanges_append, exchanges_idle idle, exchanges_idle idle', List.nil_append]
    using h shown shown' (r := r) (r' := r')

private theorem Firm.rounds {B : σ → Behavior (Sight ar) (σ ⊕ α)} (h : ∀ s, Firm (B s)) (s : σ) :
    Firm (Behavior.Rounds B s) := by
  intro l l' a b rounds rounds'
  generalize returns : some a = o at rounds
  induction rounds generalizing l' with
  | within | ended => cases returns
  | last shown =>
    cases returns
    cases rounds' with
    | last shown' => exact fun _ _ same => (h _ shown shown' same).imp_left Sum.inr.inj
    | more shown' => exact fun _ _ same => nomatch (h _ shown shown' (by simpa [exchanges] using same)).1
  | more shown _ ih =>
    intro r r' same
    cases rounds' with
    | last shown' => cases (h _ shown shown' (by simpa [exchanges] using same)).1
    | more shown' later' =>
      simp only [exchanges_append, List.append_assoc] at same ⊢
      obtain ⟨⟨⟩, first⟩ := h _ shown shown' same
      rw [first] at same ⊢
      exact (ih later' returns (List.append_cancel_left same)).imp_right (congrArg _)

/-- If this holds of the calls and the records, it holds of every text. -/
theorem firm_shown {D : Display S (Sight ar)} (calls : ∀ q, Firm (D.call q)) (notes : ∀ v, Firm (D.note v))
    (t : Alg S α) : Firm (t.Shown D) := by
  induction t with
  | pure a =>
    rintro _ _ _ _ ⟨rfl, is⟩ ⟨rfl, is'⟩ _ _ _
    exact ⟨(is _ rfl).trans (is' _ rfl).symm, rfl⟩
  | ask q => exact calls q
  | note v => exact notes v
  | loop body s ih => exact .rounds ih s
  | bind t k first rest =>
    rintro _ _ a b (⟨-, ⟨⟩⟩ | ⟨l, x, m, shown, later, rfl⟩) (⟨-, ⟨⟩⟩ | ⟨l', x', m', shown', later', rfl⟩) r r' same
    simp only [exchanges_append, List.append_assoc] at same ⊢
    obtain ⟨rfl, head⟩ := first shown shown' same
    rw [head] at same ⊢
    exact (rest x later later' (List.append_cancel_left same)).imp_right (congrArg _)

private theorem exchanges_eq {l : List (Sight ar)} {β : Type} {xs : List β} {f}
    (h : l.map (·.1) = xs.map fun x => .call (f x)) : exchanges (l.map (·.1)) = xs.map f := by
  simp [h, exchanges, List.filterMap_map]

/-- The exchanges with coin and oracle determine the output of a text. -/
theorem firm_askDisplay {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (bd : I → ℕ) (W : ℕ)
    (t : Alg (Ask I O) α) : Firm (t.Shown (askDisplay bd W)) := by
  refine firm_shown (fun q => ?_) (fun v => Firm.framed ?_) t
  · obtain n | x := q <;> refine Firm.framed ?_
    · rintro l l' a b ⟨xs, calls, -, bits⟩ ⟨xs', calls', -, bits'⟩ r r' same
      have length := congrArg List.length (bits a rfl)
      have length' := congrArg List.length (bits' b rfl)
      rw [exchanges_eq calls, exchanges_eq calls'] at same ⊢
      have equal := List.append_inj_left same (by simp at length length' ⊢; omega)
      obtain rfl : xs = xs' := List.map_injective_iff.2 (fun _ _ e => by simpa using e) equal
      exact ⟨List.ofFn_injective ((bits a rfl).symm.trans (bits' b rfl)), rfl⟩
    · rintro l l' a b (⟨-, ⟨⟩⟩ | ⟨y, ⟨q, w, -, read, call⟩, is⟩)
        (⟨-, ⟨⟩⟩ | ⟨y', ⟨q', w', -, read', call'⟩, is'⟩) r r' same
      obtain rfl := is a rfl
      obtain rfl := is' b rfl
      simp only [call, call', exchanges, List.filterMap_cons, List.filterMap_nil] at same ⊢
      obtain ⟨⟨⟩, -⟩ := List.cons.inj same
      exact ⟨Option.ext fun z => (read.2 z).trans (read'.2 z).symm, rfl⟩
  · rintro l l' _ _ (⟨-, ⟨⟩⟩ | ⟨_, records, -⟩) (⟨-, ⟨⟩⟩ | ⟨_, records', -⟩) r r' -
    exact ⟨rfl, by rw [records, records']⟩

end QL.Machine
