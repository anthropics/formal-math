/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Party.Bridge
import QL.Prob.Test.Planted

/-! # A test from decryption -/

public section

namespace QL

open Cryptography Crypto Filter

/-- A test that is given the public key distinguishes the two plaintexts as well as decryption does. -/
theorem Cryptography.exists_test_of_decrypts {K S C : Type} [Finite C] (keys : PMF (K × S)) (enc : K → Bool → PMF C)
    (dec : S → C → Bool) : let wrong b := (keys.bind fun k => (enc k.1 b).map (dec k.2)).prob {b}ᶜ
    let view b := keys.bind fun k => (enc k.1 b).map (k.1, ·)
    ∃ f : K × C → Bool, 1 - wrong false - wrong true ≤ acceptProbability ((view true).map f) -
      acceptProbability ((view false).map f) := by
  choose g best using fun pk => Finite.exists_max fun g : C → Bool =>
    acceptProbability ((enc pk true).map g) - acceptProbability ((enc pk false).map g)
  refine ⟨fun x => g x.1 x.2, ?_⟩
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, acc_bind_sub, PMF.pr_compl]
  refine le_trans (le_of_eq ?_) (PMF.ex_le_ex fun k _ => best k.1 (dec k.2))
  rw [← acc_bind_sub, ← acceptProbability, show ({false} : Set Bool) = {true}ᶜ by ext; simp, PMF.pr_compl,
    ← acceptProbability]
  ring

end QL
