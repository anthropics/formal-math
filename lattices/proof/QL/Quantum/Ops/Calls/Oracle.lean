/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Format.Reading
public import QL.Quantum.Ops.Calls.Law

/-! # Boxes as oracles for written queries -/

public section

namespace QL

open Common

variable {a o : ℕ} {I : Type} {O : I → Type}

/-- The first `n` bits of a list, padded by zeros. -/
@[expose] def padTo (n : ℕ) (l : List Bool) : Fin n → Bool := fun k => l.getD k false

/-- The box as an oracle: the query is written at the beginning of the input register. -/
@[expose] noncomputable def HBox.orc (β : HBox a o) (I : Type) (O : I → Type) [Enc I] [∀ x, Enc (O x)] :
    RandomFunction I O := fun x =>
  if (bitsOf x).length ≤ a then (β.law (padTo a (bitsOf x))).map fun y => reading (.ofFn y) else .pure none

/-- The box as a test: the answer is the first output bit. -/
@[expose] noncomputable def HBox.test (β : HBox a o) (I : Type) [Enc I] : RandomFunction I fun _ => Bool := fun x =>
  if (bitsOf x).length ≤ a then (β.law (padTo a (bitsOf x))).map fun y => (List.ofFn y).head? else .pure none

theorem HBox.Emb.orc {β β' : HBox a o} {e} (h : β.Emb β' e) [Enc I] [∀ x, Enc (O x)] : β'.orc I O = β.orc I O :=
  funext fun _ => by simp only [HBox.orc, h.law]

theorem HBox.Emb.test {β β' : HBox a o} {e} (h : β.Emb β' e) [Enc I] : β'.test I = β.test I :=
  funext fun _ => by simp only [HBox.test, h.law]

theorem ofFn_padTo {n : ℕ} {l : List Bool} (h : l.length ≤ n) :
    List.ofFn (padTo n l) = l ++ .replicate (n - l.length) false :=
  List.ext_getElem (by simp; omega) fun i _ _ => by grind [padTo]

theorem ofFn_padTo_ofFn {n m : ℕ} (le : n ≤ m) {y : Fin m → Bool} :
    List.ofFn (padTo n (.ofFn y)) = (List.ofFn y).take n :=
  List.ext_getElem (by simp [le]) fun k hk _ => by simp [padTo, (List.length_ofFn ▸ hk).trans_le le]

theorem padTo_ofFn {n : ℕ} (x : Fin n → Bool) : padTo n (.ofFn x) = x :=
  funext fun k => by simp [padTo]

theorem padTo_ofFn_padTo {n m : ℕ} (h : n ≤ m) (x : Fin n → Bool) : padTo n (.ofFn (padTo m (.ofFn x))) = x :=
  funext fun k => by simp [padTo, k.2.trans_le h]

end QL
