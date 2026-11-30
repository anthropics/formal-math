/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import QLStatement.Base.Data.Tree
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import PaperDetails.Common.Code

/-! TRUSTED. Beyond `PaperDefs/Common/Encodings` and `PaperDetails/Common/Code`: the order of codes, Gaussian
integers, further injective codes. -/

public section

namespace QL

section

variable {α : Type} [Enc α]

/-- The order of the encodings. -/
@[expose] def encLe (a b : α) : Prop := enc a ≤ enc b

instance : DecidableRel (encLe (α := α)) := fun a b => inferInstanceAs (Decidable (enc a ≤ enc b))

/-- The elements of a finite set, in the order of their encodings. -/
@[expose] noncomputable def elems (s : Finset α) : List α := s.toList.insertionSort encLe

/-- The first element of a set. -/
@[expose] noncomputable def first? (s : Finset α) : Option α := (elems s).head?

end

instance encGaussianInt : Enc GaussianInt := ⟨fun z => enc (z.re, z.im)⟩

/-! ## The encodings determine the objects -/

variable {α : Type} [Enc α] [Enc.Injective α]

instance : Enc.Injective BinaryTree := ⟨fun _ _ h => h⟩

instance : Enc.Injective (Multiset α) := ⟨fun s t h => by
  have sorted : (s.map enc).sort (· ≤ ·) = (t.map enc).sort (· ≤ ·) := Enc.Injective.inj h
  refine Multiset.map_injective Enc.Injective.inj ?_
  rw [← (s.map enc).sort_eq (· ≤ ·), sorted, Multiset.sort_eq]⟩

instance : Enc.Injective (Finset α) := ⟨fun _ _ h => Finset.val_injective (Enc.Injective.inj (α := Multiset α) h)⟩

end QL
