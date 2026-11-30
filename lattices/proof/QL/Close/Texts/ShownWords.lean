/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Short.WordView
public import QL.Close.Texts.Bits
import QL.Data.Index.Words

/-! # What texts on words show -/

public section

namespace QL

open Crypto Alg Machine Behavior

variable {S : Interface} {E α β : Type}

private theorem of_map {D : Display S E} {t : Alg S α} {l} {f : α → β} {o : Option β}
    (h : (t.bind fun a => .pure (f a)).Shown D l o) :
    ∃ o', t.Shown D l o' ∧ ∀ b ∈ o, ∃ a ∈ o', b = f a := by
  obtain ⟨run, rfl⟩ | ⟨_, a, _, run, ⟨rfl, out⟩, rfl⟩ := h
  exacts [⟨_, run, nofun⟩, ⟨_, by simpa using run, fun b hb => ⟨a, rfl, out b hb⟩⟩]

variable {W : ℕ} {N : BinaryTree → Behavior (Sight (oracleAndCoin W)) Unit} {l : List (Sight (oracleAndCoin W))}

private theorem shown_tosses {v : List ℕ} {acc o} (h : (forEach v acc fun _ l => (ask (S := bitSig) none).bind
      fun w => .pure (l ++ [w.headD false])).Shown ⟨bitCall W, N⟩ l o) :
    ∃ xs : List Word, l.map (·.1) = xs.map (fun x => .call ⟨none, (0 : BitVec 0), x⟩) ∧ xs.length ≤ v.length ∧
      ∀ r ∈ o, xs.length = v.length ∧ r = acc ++ xs.map (·.getLsbD 0) := by
  induction v generalizing acc l with
  | nil =>
    cases h with
    | within one | ended one => exact ⟨[], by simp [one.1], le_rfl, nofun⟩
    | last one => exact ⟨[], by simp [one.1], le_rfl, by simpa using one.2 _ rfl⟩
    | more one => cases one.2 _ rfl
  | cons y v ih =>
    have round {l o} (one : (((ask (S := bitSig) none).bind fun w => .pure (acc ++ [w.headD false])).bind
        fun s => .pure (Sum.inl (v, s) : _ ⊕ List Bool)).Shown ⟨bitCall W, N⟩ l o) : l = [] ∧ o = none ∨ ∃ a : Word,
          l.map (·.1) = [.call ⟨none, (0 : BitVec 0), a⟩] ∧ ∀ z ∈ o, z = .inl (v, acc ++ [a.getLsbD 0]) := by
      obtain ⟨o₁, one, out₁⟩ := of_map one
      obtain ⟨o₂, ⟨rfl, rfl⟩ | ⟨_, ⟨a, rfl, seen⟩, same⟩, out₂⟩ := of_map one
      · exact .inl ⟨rfl, by cases o <;> cases o₁ <;> simp_all⟩
      · refine .inr ⟨a, seen, fun z hz => ?_⟩
        obtain ⟨s, hs, rfl⟩ := out₁ z hz
        obtain ⟨w, hw, rfl⟩ := out₂ s hs
        rw [same w hw, headD_bitList]
    cases h with
    | within one =>
      obtain ⟨rfl, -⟩ | ⟨a, seen, -⟩ := round one
      exacts [⟨[], rfl, by simp, nofun⟩, ⟨[a], seen, by simp, nofun⟩]
    | last one | ended one => obtain ⟨-, ⟨⟩⟩ | ⟨_, -, out⟩ := round one; cases out _ rfl
    | more one rest =>
      obtain ⟨-, ⟨⟩⟩ | ⟨a, seen, out⟩ := round one
      cases out _ rfl
      obtain ⟨xs, seen', len, out⟩ := ih (acc := acc ++ [a.getLsbD 0]) (by exact rest)
      exact ⟨a :: xs, by simp [seen, seen'], by simpa, fun r hr => by simpa using out r hr⟩

theorem shown_flips {n o} (h : (flips n).Shown ⟨bitCall W, N⟩ l o) : Display.coin.call n l o := by
  obtain ⟨o', run, out⟩ := of_map h
  obtain ⟨xs, seen, len, bits⟩ := shown_tosses run
  refine ⟨[], l, rfl, idle_nil, xs, seen, by simpa using len, fun a ha => ?_⟩
  obtain ⟨r, hr, rfl⟩ := out a ha
  obtain ⟨full, rfl⟩ := bits r hr
  exact List.ext_getElem (by simpa using full) fun i h₁ _ => by
    simp [List.getElem?_eq_getElem (show i < xs.length by simpa using h₁)]

/-- A query and the reading of the answer. -/
theorem shown_query {I : Type} {O : I → Type} [Enc I] {x : I} {f : List Bool → O x} {read : ∀ x, BitVec W → O x → Prop}
    {o} (h : ((ask (S := bitSig) (some (enc x).prefixCode)).bind fun l => .pure (f l)).Shown ⟨bitCall W, N⟩ l o)
    (fits : (enc x).prefixCode.length ≤ W) (hf : ∀ a, read x a (f (bitList a))) : (Display.oracle read).call x l o := by
  obtain ⟨o', ⟨rfl, rfl⟩ | ⟨_, ⟨a, rfl, seen⟩, same⟩, out⟩ := of_map h
  · exact to_framed (.inl ⟨rfl, by cases o <;> simp_all⟩)
  · refine to_framed (.inr ⟨_, ⟨_, a, ⟨fits, rfl⟩, hf a, seen⟩, fun b hb => ?_⟩)
    obtain ⟨y, hy, rfl⟩ := out b hb
    rw [same y hy]

theorem Common.shown_inWords {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [∀ x, Dec (O x)] {bd : I → ℕ} {q o}
    (h : (Common.inWords (O := O) bd q).Shown ⟨bitCall W, N⟩ l o)
    (fits : ∀ x, q = .inr x → (enc x).prefixCode.length ≤ W ∧ 2 * bd x ≤ W) :
    (Common.askDisplay bd W).call q l o := by
  cases q with
  | inl n => exact shown_flips h
  | inr x =>
    exact shown_query (O := fun x => Option (O x))
      (read := fun x a o => 2 * bd x ≤ W ∧ ∀ y, o = some y ↔ Common.Holds a y ∧ (enc y).size ≤ bd x) h (fits x rfl).1
      fun a => ⟨(fits x rfl).2, fun y => Common.readUp_eq_some⟩

end QL
