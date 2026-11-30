/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Classes
public import Crypto.Machine.Certificates

/-! # The names of the programs that decide languages: a coin, an oracle for a language, or both

Every name has price 1. A coin takes no query and returns a word; an oracle returns a bit. -/

namespace Crypto.Complexity

variable {Ω Ξ : Type}

/-- The coin alone. -/
public abbrev coinArity : Arity (Adjoin Empty) Empty := Arity.empty.withCoin

/-- The coin and the oracle with queries of `w` bits. -/
public abbrev guestArity (w : ℕ) : Arity (Adjoin Unit) Unit := (askArity w).withCoin

/-! ## Prices -/

/-- The coin has price 1. -/
public theorem prices_coin : coinArity.prices = 1 := funext fun | .inl none => rfl

/-- The oracle has price 1, asked classically or coherently. -/
public theorem prices_ask {w : ℕ} : (askArity w).prices = 1 := funext fun | .inl _ | .inr _ => rfl

/-- The coin and the oracle have price 1. -/
public theorem prices_guest {w : ℕ} : (guestArity w).prices = 1 :=
  funext fun | .inl none | .inl (some _) | .inr _ => rfl

/-! ## Widths -/

/-- The names marked `coin` return a word, the others a bit for a query of `w` bits. -/
@[expose] public def Shaped (ar : Arity Ω Ξ) (coin : Ω → Bool) (w : ℕ) : Prop :=
  ∀ o, ar.inLen o = (if coin o then 0 else w) ∧ ar.outLen o = if coin o then wordBits else 1

/-- Without names there is no condition. -/
public theorem shaped_empty {w : ℕ} : Shaped Arity.empty (fun _ => true) w := nofun

/-- The coin is a coin. -/
public theorem shaped_coin {w : ℕ} : Shaped coinArity (fun _ => true) w := fun | none => ⟨rfl, rfl⟩

/-- The oracle is no coin. -/
public theorem shaped_ask {w : ℕ} : Shaped (askArity w) (fun _ => false) w := fun _ => ⟨rfl, rfl⟩

/-- Of the coin and the oracle, the adjoined name is the coin. -/
public theorem shaped_guest {w : ℕ} : Shaped (guestArity w) Option.isNone w := fun | none | some _ => ⟨rfl, rfl⟩

end Crypto.Complexity
