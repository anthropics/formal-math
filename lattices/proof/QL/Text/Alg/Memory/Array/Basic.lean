/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Keeper.Carried

/-! # Texts with an array -/

public section

namespace QL

variable {S : Interface} {α : Type}

@[simp] theorem Alg.unmarked_get {i : ℕ} : (.get i : Alg (S ⊞ arrSig α) _).Unmarked := trivial

@[simp] theorem Alg.unmarked_set {i : ℕ} {a : α} : (.set i a : Alg (S ⊞ arrSig α) _).Unmarked := trivial

instance [Enc α] : Enc (ArrQ α) := ⟨fun | .get i => enc (i, (none : Option α)) | .set i a => enc (i, some a)⟩

@[instance_reducible] instance [Enc α] : InterfaceCode (arrSig α) :=
  ⟨enc, fun | .get _ => inferInstanceAs (Enc (Option α)) | .set .. => inferInstanceAs (Enc Unit)⟩

/-- The cells hold objects with `ok`. -/
@[expose] def arrAns (ok : α → Prop) : AllowedAnswers (arrSig α)
  | .get _, o => ∀ a ∈ o, ok a
  | .set .., _ => True

/-- The cell lies below `R`, and what is written has `ok`. -/
@[expose] def ArrQ.Within (ok : α → Prop) (R : ℕ) : ArrQ α → Prop
  | .get i => i < R
  | .set i a => i < R ∧ ok a

theorem ArrQ.Within.mono {ok : α → Prop} {R : ℕ} {q : ArrQ α} {ok' R'} (h : q.Within ok R) (fine : ∀ a, ok a → ok' a)
    (le : R ≤ R') : q.Within ok' R' := by
  cases q
  exacts [h.trans_le le, ⟨h.1.trans_le le, fine _ h.2⟩]

/-- Only the array is asked, within the bounds. -/
abbrev WithinCells (ok : α → Prop) (R : ℕ) : (S ⊞ arrSig α).Query → Prop := Sum.elim (fun _ => False) (·.Within ok R)

/-- All cells hold objects with `ok`. -/
@[expose] def Arr.All (ok : α → Prop) (m : Arr α) : Prop := ∀ w, ∀ a ∈ m w, ok a

theorem Arr.All.update {ok : α → Prop} {m : Arr α} (h : m.All ok) {a} (ha : ok a) (n) :
    Arr.All ok (Function.update m n (some a)) := by
  intro w b hb
  obtain rfl | ne := eq_or_ne w n
  · exact (by simpa using hb : a = b) ▸ ha
  · exact h w b (by simpa [ne] using hb)

/-- The cells hold objects with `ok` as long as only such objects are written. -/
theorem ArrQ.Within.keeps {ok : α → Prop} {R : ℕ} {m : Arr α} : ∀ {q : ArrQ α}, q.Within ok R → m.All ok →
    arrAns ok q (array q m).1 ∧ (array q m).2.All ok
  | .get i, _, all => ⟨all i, all⟩
  | .set i _, h, all => ⟨trivial, all.update h.2 i⟩

/-- The condition on the operations of an array, whatever it holds. -/
abbrev within (ok : α → Prop) (R : ℕ) : ArrQ α → Arr α → Prop := fun q _ => q.Within ok R

theorem Keeper.Runs.get {pre : ArrQ α → Arr α → Prop} {m : Arr α} {i n : ℕ} (p : pre (.get i) m) :
    array.Runs pre (.get i : Alg (S ⊞ arrSig α) _) m (m i) m (n + 1) :=
  .ask (δ := array) p

theorem Keeper.Runs.set {pre : ArrQ α → Arr α → Prop} {m : Arr α} {i n : ℕ} {a : α} (p : pre (.set i a) m) :
    array.Runs pre (.set i a : Alg (S ⊞ arrSig α) _) m () (Function.update m i (some a)) (n + 1) := .ask (δ := array) p

end QL
