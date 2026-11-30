/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Staged.QStg

/-! # Emptied work registers are removed from the output register -/

public section

namespace QL

open Staged

/-- A register for a string and for work, written anew: a string `t` beside emptied work registers stands alone, in
the shorter form `drop t` if `put` restores it. -/
@[expose] def Cleared (A B : Type) (_drop _put : BinaryTree → BinaryTree := id) : Type := Option A × B

variable {drop put : BinaryTree → BinaryTree}

open Classical in
noncomputable instance Cleared.written {A B : Type} [Enc A] [Enc B] [Zero B] : Enc (Cleared A B drop put) :=
  ⟨fun z : Option A × B => if z.1 ≠ none ∧ z.2 = 0 ∧ put (drop (enc z.1).tl) = (enc z.1).tl then drop (enc z.1).tl
    else .nil ⫶ enc z⟩

section
variable {A B : Type} [Enc A] [Enc B] [Zero B]

theorem Cleared.enc_some {l : A} (h : put (drop (enc l)) = enc l) :
    enc (α := Cleared A B drop put) (some l, 0) = drop (enc l) := ite_eq_left ⟨nofun, rfl, h⟩

open Classical in
/-- The register is read back, if no string begins like an empty list. -/
private theorem Cleared.back (long : ∀ l : A, (drop (enc l)).hd ≠ .nil) (z : Option A × B) :
    let t := enc (α := Cleared A B drop put) z
    (if t.hd = .nil then t.tl else ((.nil ⫶ .nil) ⫶ put t) ⫶ enc (0 : B)) = enc z := by
  by_cases alone : z.1 ≠ none ∧ z.2 = 0 ∧ put (drop (enc z.1).tl) = (enc z.1).tl
  · obtain ⟨_ | l, _⟩ := z
    · exact (alone.1 rfl).elim
    obtain ⟨-, rfl, (restored : put (drop (enc l)) = enc l)⟩ := alone
    simp only [enc_some restored, restored]
    exact ite_eq_right (long l)
  · have other : enc (α := Cleared A B drop put) z = .nil ⫶ enc z := ite_eq_right alone
    simp only [other]
    exact ite_eq_left rfl

theorem Cleared.injective [Enc.Injective A] [Enc.Injective B] (long : ∀ l : A, (drop (enc l)).hd ≠ .nil) :
    Enc.Injective (Cleared A B drop put) := ⟨fun z z' same => by
  have first := back (put := put) long z
  simp only [same] at first
  exact Enc.Injective.inj (α := Option A × B) (first.symm.trans (back long z'))⟩

end

theorem Cleared.hd_ne_nil {r : ℕ} {α β : Type} [Enc α] [Enc β] (hr : 1 ≤ r) (l : (Fin r → α) × β) :
    (enc l).hd ≠ .nil := by
  have some : (⟨0, hr⟩ : Fin r) ∈ Enumeration.list := Enumeration.complete _
  change enc (Enumeration.list.map fun i => (⟨i, l.1 i⟩ : Σ _ : Fin r, _)) ≠ _
  obtain ⟨a, rest, same⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem some)
  rw [same]
  nofun

theorem Staged.mat_seq_map_id {A B : Type} (U : Staged A B) : (U ⨾ .map id).mat = U.mat := by
  ext b a
  refine (finsum_eq_single _ b fun b' hb => ?_).trans ?_ <;> simp [Staged.map, *, Ne.symm]

/-- The work registers are emptied by one further reversible step. -/
theorem QStg.cleared [Extra] {Q : QCtx} {A B : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)]
    [∀ j, Enc.Injective (A j)] [∀ j, Enc.Injective (B j)] [∀ j, Zero (B j)] {O : ∀ j, Option (A j) × B j → Prop}
    {U : ∀ j, Staged Unit (Option (A j) × B j)} (hQ : Q.Ok) (h : QStg Q False ⊤ O U)
    (zero : Poly Q.all fun j => (0 : B j)) (long : ∀ j (l : A j), (drop (enc l)).hd ≠ .nil)
    (hdrop : ∀ {Γ : Ctx} {t : Γ.ι → BinaryTree}, Poly Γ t → Poly Γ fun i => drop (t i))
    (hput : ∀ {Γ : Ctx} {t : Γ.ι → BinaryTree}, Poly Γ t → Poly Γ fun i => put (t i)) :
    QStg Q False ⊤ (B := fun j => Cleared (A j) (B j) drop put) O fun j => U j ⨾ .map id := by
  classical
  have inj j := Cleared.injective (B := B j) (put := put) (long j)
  have work : Poly (Q.all.ext _ O) fun p => (0 : B p.1) := zero.weaken
  have register : Poly (Q.all.ext _ O) fun p => p.2.1 := .var
  have short : Poly (Q.all.ext _ O) fun p => drop (enc p.2.1.1).tl := hdrop (by poly)
  have restored := hput short
  have tree : Poly (Q.all.ext _ O) fun p => if p.2.1.1 ≠ none ∧ p.2.1.2 = 0 ∧
      put (drop (enc p.2.1.1).tl) = (enc p.2.1.1).tl then drop (enc p.2.1.1).tl else .nil ⫶ enc p.2.1 := by poly
  have forward : Poly (Q.all.ext _ O) fun p => (id p.2.1 : Cleared (A p.1) (B p.1) drop put) :=
    tree.of_enc fun _ => rfl
  have small := (h.tgt.small.image (β := fun j => Cleared (A j) (B j) drop put) forward).mono
    fun _ z o => ⟨z, o, rfl⟩
  refine h.seq (.map (B := fun j => Cleared (A j) (B j) drop put) hQ h.tgt (.of_small small) (fun _ => id) forward
    ?_ (fun _ _ _ => rfl) (fun _ _ => id) False.elim)
  have read {Γ : Ctx} {t u : Γ.ι → BinaryTree} (ht : Poly Γ t) (hu : Poly Γ u) :
      Poly Γ fun i => if (t i).hd = .nil then (t i).tl else ((.nil ⫶ .nil) ⫶ put (t i)) ⫶ u i := by
    have restored := hput ht
    poly
  exact (read Poly.var.enc zero.weaken.enc).of_enc fun p => Cleared.back (long p.1) p.2.1

end QL
