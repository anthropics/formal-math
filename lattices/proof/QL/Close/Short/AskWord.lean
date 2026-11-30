/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Read.Decode
public import QL.Close.Short.WordView
import QL.Host.Device.Formats

/-! # A query on words and the reading of its answer -/

public section

namespace QL

open Alg Machine

variable {W : ℕ} {α : Type} {allowed : BitVec W → BitVec W → Prop} {law : BitVec W → Set (PMF (BitVec W))}

/-- A longer word that begins with the same bits says the same. -/
theorem Says.widen {β : Type} [Enc β] {y : β} {m m' : ℕ} {r : BitVec m} {r' : BitVec m'} (h : Says r y) (le : m ≤ m')
    (same : ∀ i < m, r.getLsbD i = r'.getLsbD i) : Says r' y := by
  refine h.trans (List.prefix_iff_getElem.2 ⟨by simpa using le, fun i hi => ?_⟩)
  simpa only [List.getElem_ofFn] using same i (by simpa using hi)

/-- The string `l` is put to the oracle, and the answer is read from the word that comes back. -/
theorem sure_word {l : List Bool} {read : List Bool → α} {P : α → Prop}
    (h : ∀ a, allowed (Common.word W l) a → P (read (bitList a))) :
    ((ask (S := bitSig) (some l)).bind fun r => .pure (read r)).Sure (bitAns allowed) P := by
  rintro _ ⟨_, ⟨a, rfl, ha⟩, rfl⟩
  exact h a ha

/-- It has a law in `L q` if the word has a law in `law`. -/
theorem wp_word_le {S : Interface} {L : Laws S} {q : S.Query} {l : List Bool} {read : List Bool → S.Answer q} {p p' τ f}
    (h : ∀ μ ∈ law (Common.word W l), μ.map (fun a => read (bitList a)) ∈ L q) (price : p (some l) ≤ p' q) :
    ((ask (S := bitSig) (some l)).bind fun r => .pure (read r)).wp ((bitLaws law).fn p) τ f ≤ L.fn p' q f := by
  refine (wp_bind ..).trans_le ((wp_ask ..).trans_le ((Laws.fn_le ?_).trans (add_le_add_left price _)))
  rintro _ ⟨μ, hμ, rfl⟩
  refine le_trans (le_of_eq ?_) (le_iSup₂_of_le _ (h μ hμ) le_rfl)
  rw [PMF.tsum_map_mul, PMF.tsum_map_mul]
  rfl

end QL
