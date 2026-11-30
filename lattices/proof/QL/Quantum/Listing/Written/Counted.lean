/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Counted
public import QL.Quantum.Stages.Count
import QL.Quantum.Listing.Written.Gates
import QL.Given.Interp.Coin
public import QLStatement.Base.Model.Lawful

/-! # Lists of linear operations apply the operator of the staged circuit; copies of named circuits among gates -/

public section

namespace QL

open Matrix

/-- The copies of a named circuit can be counted along the segments. -/
theorem Compiles.exists_counting {P Λ X : Type} {H : Hardware P Λ} {p : P} {A B : X → Type}
    {D : ∀ x, Staged (A x) (B x)} {lay : Layout Λ A} {lay' : Layout Λ B} (h : Compiles H p D lay lay') (name : ℕ) :
    ∃ n, Compiles (H.counting name) (p, n) D lay lay' := by
  induction h with
  | step h => exact ⟨0, .step ⟨rfl, h⟩⟩
  | holds h => exact ⟨0, .holds ⟨rfl, h⟩⟩
  | only h => exact ⟨0, .only ⟨rfl, h⟩⟩
  | measured h => exact ⟨0, .measured ⟨rfl, h⟩⟩
  | seq _ _ ih ih' => exact ⟨_, ih.choose_spec.seq ih'.choose_spec⟩
  | ctl _ ih => exact ⟨_, ih.choose_spec.ctl⟩
  | named _ ih => exact ⟨_, ih.choose_spec.named⟩
  | guarded _ src tgt ih => exact ⟨_, ih.choose_spec.guarded src tgt⟩
  | settled settles _ src tgt reached ih => exact ⟨_, ih.choose_spec.settled settles src tgt reached⟩
  | @before p _ _ _ _ _ _ _ _ h _ ih => exact ⟨_, .before (H := H.counting name) (p := (p, 0)) ⟨rfl, h⟩ ih.choose_spec⟩
  | @after _ q _ _ _ _ _ _ _ _ h ih => exact ⟨_, ih.choose_spec.after (q := (q, 0)) ⟨rfl, h⟩⟩
  | occurring φ inj _ src tgt ih => exact ⟨_, ih.choose_spec.occurring φ inj src tgt⟩

/-- The numbers may be forgotten. -/
theorem Compiles.uncounted {P Λ X : Type} {H : Hardware P Λ} {name : ℕ} {p : P × ℕ} {A B : X → Type}
    {D : ∀ x, Staged (A x) (B x)} {lay : Layout Λ A} {lay' : Layout Λ B} (h : Compiles (H.counting name) p D lay lay') :
    Compiles H p.1 D lay lay' :=
  h.replace (H' := H) (f := Prod.fst) (see := id) (ok := ⊤) trivial (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => rfl)
    (fun _ => And.right) And.right And.right id (.inr fun _ h => .measured h.2)

section
variable {n : ℕ} {G Λ X : Type} {run : G → (Λ → ℂ) → Λ → ℂ} {bits : Λ → BitVec n} {T} {l : List G} {A B : X → Type}
  {lay : Layout Λ A} {lay' : Layout Λ B}

/-- The segments together map the place of `a` to the combination of the places of the `b` that the operator gives. -/
theorem Compiles.exists_sum [DecidableEq Λ] (linear : ∀ g, IsLinearMap ℂ (run g)) {D : ∀ x, Staged (A x) (B x)}
    (h : Compiles (Hardware.inOrder run bits T) l D lay lay') {x a y} (start : lay ⟨x, a⟩ = some y) :
    ∃ (F : Finset (B x)) (z : B x → Λ), (∀ b, (D x).mat b a ≠ 0 → b ∈ F) ∧ (∀ b ∈ F, lay' ⟨x, b⟩ = some (z b)) ∧
      l.foldl (fun ψ g => run g ψ) (Pi.single y 1) = ∑ b ∈ F, (D x).mat b a • Pi.single (z b) 1 := by
  let O : Acts G Λ Empty := .lax (fun g => (linear g).mk' _) (fun _ => []) nofun ⊤
  have tagged {u : Option Λ} {y} : u.map ((), ·) = some y ↔ u = some y.2 := by cases u <;> simp [Prod.ext_iff]
  have step {l X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
      (h : (Hardware.inOrder run bits T).applies l U lay lay') :
      Acts.Spreads (O.run l) U (fun a => (lay a).map ((), ·)) fun b => (lay' b).map ((), ·) := fun x a y hy => by
    simpa only [tagged, O.run_eq_foldl, Amp.ket_eq] using! h.2 x a _ (tagged.1 hy)
  have spread := Acts.Spreads.of_compiles ((), ·) rfl (fun _ _ => rfl) step step And.left And.left h x a ((), y)
    (tagged.2 start)
  simpa only [tagged, O.run_eq_foldl, Amp.ket_eq] using! spread

open Crypto.Quantum in
/-- A basis state that occurs is followed by one that occurs, if the operations are unitary. -/
theorem Compiles.goes_on [Fintype Λ] [DecidableEq Λ] {op : G → Matrix Λ Λ ℂ} {D : ∀ x, Staged (A x) (B x)}
    (h : Compiles (Hardware.inOrder (fun g ψ => op g *ᵥ ψ) bits T) l D lay lay')
    (unitary : ∀ g ∈ l, Ket.IsUnitary (op g)) {x a} (occurs : (lay ⟨x, a⟩).isSome) : ∃ b, (lay' ⟨x, b⟩).isSome := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 occurs
  obtain ⟨F, z, -, places, run⟩ := h.exists_sum (fun _ => (mulVecLin _).isLinear) hy
  have length := Ket.nsq_foldl unitary
  obtain rfl | ⟨b, hb⟩ := F.eq_empty_or_nonempty
  · simpa [nsq] using (congrArg nsq run).symm.trans ((length _).trans (Ket.nsq_ket y))
  · exact ⟨b, Option.isSome_of_mem (places b hb)⟩

end

namespace Placed

variable {w : ℕ} {G X : Type} [Gates G] [Gates.Matrices G] {A B : X → Type}
  {lay : Layout (BitVec w) A} {lay' : Layout (BitVec w) B} [Gates.Lawful G]

/-- However the gates fall into segments, the number of copies is that of a branch of the staged circuit. -/
theorem between {name : ℕ} {p : List (Placed w G) × ℕ} {D : ∀ x, Staged (A x) (B x)}
    (h : Compiles ((hardware w G).counting name) p D lay lay') {x a} (occurs : (lay ⟨x, a⟩).isSome) :
    (D x).least name ≤ p.2 ∧ p.2 ≤ (D x).count name := by
  induction h with
  | step h | holds h | only h | measured h => exact ⟨zero_le, by simp [h.1]⟩
  | seq first _ ih ih' =>
    obtain ⟨_, next⟩ := first.uncounted.goes_on (fun g _ => g.isUnitary) occurs
    exact ⟨(add_le_add (ih occurs).1 (ih' next).1).trans_eq (Nat.cast_add ..).symm,
      (Nat.cast_add ..).trans_le (add_le_add (ih occurs).2 (ih' next).2)⟩
  | @ctl _ _ _ _ _ D _ _ _ ih =>
    have branch := ih (x := ⟨x, a.1⟩) occurs
    exact ⟨(iInf_le _ a.1).trans branch.1, branch.2.trans (le_iSup (fun k => (D x k).count name) a.1)⟩
  | named _ ih =>
    simp only [Hardware.counting, Staged.least, Staged.count, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact ⟨add_le_add_right (ih occurs).1 _, add_le_add_right (ih occurs).2 _⟩
  | guarded _ _ _ ih => exact ih occurs
  | settled _ _ src _ _ ih => exact ih ((src _).resolve_right (Option.isSome_iff_ne_none.1 occurs) ▸ occurs)
  | before first _ ih =>
    obtain ⟨_, next⟩ := (Compiles.step first.2).goes_on (fun g _ => g.isUnitary) occurs
    simpa [Hardware.counting, first.1] using ih next
  | after _ last ih => simpa [Hardware.counting, last.1] using ih occurs
  | occurring φ _ _ src _ ih =>
    obtain ⟨_, rfl⟩ : x ∈ Set.range φ := by_contra fun off => by simp [src ⟨x, a⟩ off] at occurs
    exact ih occurs

variable {D : ∀ x, Staged (A x) (B x)} {name N : ℕ}

theorem contain {ok : ℕ → Prop} (h : ∀ x (n : ℕ), (D x).least name ≤ n → n ≤ (D x).count name → ok n) :
    Contain G D name ok := fun _ _ _ _ _ _ ⟨⟨_, _⟩, occurs⟩ compiles =>
  have ⟨n, counted⟩ := compiles.exists_counting name
  ⟨n, h _ n (between counted occurs).1 (between counted occurs).2, counted⟩

theorem contain_le (h : ∀ x, (D x).count name ≤ N) : Contain G D name (· ≤ N) :=
  contain fun x _ _ le => Nat.cast_le.1 (le.trans (h x))

end Placed

/-- The program and the first note determine the list. -/
theorem Common.InTurn.unique {P : Crypto.Prog Empty Empty} {T : ℝ} {s : BinaryTree} {l l' : List BinaryTree}
    (h : InTurn P T s l) (h' : InTurn P T s l') : l = l' := by
  induction h generalizing l' with
  | stop last =>
    cases h' with
    | stop => rfl
    | next run => cases DeterministicTime.unique last run
  | next run _ _ ih =>
    cases h' with
    | stop last => cases DeterministicTime.unique last run
    | next run' _ rest =>
      cases DeterministicTime.unique run run'
      rw [ih rest]

end QL
