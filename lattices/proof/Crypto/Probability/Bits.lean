/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Probability.Uniform
public import Crypto.Words.Vector
import Batteries.Data.BitVec.Lemmas
public import CryptoDefs.Foundations

/-! # Random words and random bits

Distinct entries of a uniform family are uniform; random words are random bits, and conversely. -/

namespace Crypto.IsUniform

open Function

/-- A uniform family, read at distinct places. -/
public theorem restrict {ι κ β : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype β] [Nonempty β]
    {e : ι → κ} (he : Injective e) : IsUniform fun (f : κ → β) (i : ι) => f (e i) :=
  (of_bijective (Equiv.arrowCongr (Equiv.ofInjective e he).symm (.refl β)).bijective).comp
    (fst.comp (of_bijective (Equiv.piEquivPiSubtypeProd (· ∈ Set.range e) fun _ => β).bijective))

variable {a : ℕ}

/-- Words are determined by their bits, and all bits occur. -/
def wordBitsEquiv (a : ℕ) : (Fin a → Word) ≃ (Fin a × Fin 64 → Bool) where
  toFun c p := (c p.1).getLsbD p.2
  invFun z j := .ofFnLE fun i : Fin 64 => z (j, i)
  left_inv c := words_ext fun j i hi => by simp [hi]
  right_inv z := funext fun p => by simp

/-- The lowest bits of random words are random bits. -/
public theorem lowBits : IsUniform fun (c : Fin a → Word) (j : Fin a) => (c j).getLsbD 0 :=
  (restrict (e := fun j => (j, (0 : Fin 64))) fun _ _ h => congrArg Prod.fst h).comp
    (of_bijective (wordBitsEquiv a).bijective)

/-- Words made of distinct random bits are random words. -/
public theorem ofBits {κ : Type} [Fintype κ] [DecidableEq κ] {e : Fin a × Fin 64 → κ} (he : Injective e) :
    IsUniform fun (r : κ → Bool) (j : Fin a) => (.ofFnLE fun i : Fin 64 => r (e (j, i)) : Word) :=
  comp (f := fun (r : κ → Bool) p => r (e p)) (of_bijective (wordBitsEquiv a).symm.bijective) (restrict he)

end Crypto.IsUniform
