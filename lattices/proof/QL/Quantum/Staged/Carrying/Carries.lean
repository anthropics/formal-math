/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Carrying.Long
import QL.Quantum.Stages.Rules.Mat

/-! # Rules for lists of steps that carry out staged circuits -/

public section

namespace QL

open QL.BinaryTree Matrix Ins Staged

/-! ## Cells that hold nothing but bits of what is kept (P01 Convention A.9) -/

section
variable {I J K L M : Type} {π : J → I} {A B C : J → Type} {P P' : ∀ j, A j → Prop}

/-! ### Families of bits -/

/-- Among the inputs `j` with the same parameters `π j` and the basis states `a` that occur, each bit `f j a k` is one
of the bits `v j a`, always the same one, or it is constant. -/
@[expose] def BitsOf (π : J → I) (P : ∀ j, A j → Prop) (f : ∀ j, A j → K → Bool) (v : ∀ j, A j → L → Bool) : Prop :=
  ∀ i k, (∃ l, ∀ j a, π j = i → P j a → f j a k = v j a l) ∨ ∃ b, ∀ j a, π j = i → P j a → f j a k = b

namespace BitsOf

variable {f f' : ∀ j, A j → K → Bool} {v : ∀ j, A j → L → Bool} {u : ∀ j, A j → M → Bool}

theorem of_index (σ : I → K → L) (h : ∀ j a, P j a → ∀ k, f j a k = v j a (σ (π j) k)) : BitsOf π P f v :=
  fun i k => .inl ⟨σ i k, fun j a e o => e ▸ h j a o k⟩

theorem of_const (b : I → K → Bool) (h : ∀ j a, P j a → ∀ k, f j a k = b (π j) k) : BitsOf π P f v :=
  fun i k => .inr ⟨b i k, fun j a e o => e ▸ h j a o k⟩

theorem refl : BitsOf π P f f := of_index (fun _ k => k) fun _ _ _ _ => rfl

theorem trans (h : BitsOf π P f v) (h' : BitsOf π P v u) : BitsOf π P f u := fun i k => by
  obtain ⟨l, held⟩ | const := h i k
  · exact (h' i l).imp (.imp fun _ e j a hj o => (held j a hj o).trans (e j a hj o))
      (.imp fun _ e j a hj o => (held j a hj o).trans (e j a hj o))
  · exact .inr const

theorem congr (h : BitsOf π P f v) (e : ∀ j a, P j a → f' j a = f j a) : BitsOf π P f' v :=
  (of_index (fun _ k => k) fun j a o => congrFun (e j a o)).trans h

/-- Other inputs and basis states, which stand for some of those considered so far. -/
theorem pullOn {I' J' : Type} {π' : J' → I'} {A' : J' → Type} {P' : ∀ j, A' j → Prop} {f' : ∀ j, A' j → K → Bool}
    {v' : ∀ j, A' j → L → Bool} (h : BitsOf π P f v) {R : I' → Prop} (φ : ∀ i, R i → I)
    (H : ∀ j' a', P' j' a' → ∃ r j a, π j = φ (π' j') r ∧ P j a ∧ f' j' a' = f j a ∧ v' j' a' = v j a) :
    BitsOf π' P' f' v' := fun i k => by
  by_cases r : R i
  · refine (h (φ i r) k).imp (.imp fun _ e => ?_) (.imp fun _ e => ?_) <;> rintro j' a' rfl o <;>
      obtain ⟨_, j, a, par, occurs, same, same'⟩ := H j' a' o <;> simp only [same, same', e j a par occurs]
  · exact .inr ⟨false, fun j' a' e o => absurd (e ▸ (H j' a' o).1) r⟩

theorem pull {I' J' : Type} {π' : J' → I'} {A' : J' → Type} {P' : ∀ j, A' j → Prop} {f' : ∀ j, A' j → K → Bool}
    {v' : ∀ j, A' j → L → Bool} (h : BitsOf π P f v) (φ : I' → I)
    (H : ∀ j' a', P' j' a' → ∃ j a, π j = φ (π' j') ∧ P j a ∧ f' j' a' = f j a ∧ v' j' a' = v j a) :
    BitsOf π' P' f' v' := h.pullOn (R := ⊤) (fun i _ => φ i) fun j' a' o => ⟨trivial, H j' a' o⟩

theorem mono (h : BitsOf π P f v) (le : ∀ j a, P' j a → P j a) : BitsOf π P' f v :=
  h.pull id fun j a o => ⟨j, a, rfl, le j a o, rfl, rfl⟩

/-- The parameters are considered one at a time. -/
theorem of_par (h : ∀ i, BitsOf π (fun j a => π j = i ∧ P j a) f v) : BitsOf π P f v :=
  fun i k => (h i i k).imp (.imp fun _ e j a hj o => e j a hj ⟨hj, o⟩) (.imp fun _ e j a hj o => e j a hj ⟨hj, o⟩)

/-- A case distinction on the parameters. -/
theorem cases (R : I → Prop) (h : BitsOf π (fun j a => R (π j) ∧ P j a) f v)
    (h' : BitsOf π (fun j a => ¬R (π j) ∧ P j a) f v) : BitsOf π P f v := of_par fun i => by
  by_cases r : R i
  exacts [h.mono fun _ _ o => ⟨o.1 ▸ r, o.2⟩, h'.mono fun _ _ o => ⟨o.1 ▸ r, o.2⟩]

/-- The stage number `n (π j)` of a sequence. -/
theorem at_stage {A : J → ℕ → Type} {P : ∀ j l, A j l → Prop} {f : ∀ j l, A j l → K → Bool}
    {v : ∀ j l, A j l → L → Bool} {n : I → ℕ} (h : ∀ l, BitsOf π (fun j a => l ≤ n (π j) ∧ P j l a) (f · l) (v · l)) :
    BitsOf π (fun j => P j (n (π j))) (fun j => f j _) fun j => v j _ := fun i k => by
  refine (h (n i) i k).imp (.imp fun _ e => ?_) (.imp fun _ e => ?_) <;> rintro j a rfl o <;>
    exact e j a rfl ⟨le_rfl, o⟩

/-- Each bit by itself: for given parameters it is a bit of a family `g` whose bits are bits of `v`. -/
theorem of_each (h : ∀ i k, ∃ (M : Type) (g : ∀ j, A j → M → Bool) (m : M),
    BitsOf π (fun j a => π j = i ∧ P j a) g v ∧ ∀ j a, π j = i → P j a → f j a k = g j a m) : BitsOf π P f v :=
  fun i k => by
    obtain ⟨_, g, m, bits, e⟩ := h i k
    exact (bits i m).imp (.imp fun _ e' j a hj o => (e j a hj o).trans (e' j a hj ⟨hj, o⟩))
      (.imp fun _ e' j a hj o => (e j a hj o).trans (e' j a hj ⟨hj, o⟩))

/-! #### Two families side by side -/

section
variable {v v' : ∀ j, A j → List Bool × ℕ → Bool}

theorem left (h : BitsOf π P f v) : BitsOf π P f fun j a => Trial.both (v j a) (v' j a) :=
  h.trans (of_index (fun _ p => (false :: p.1, p.2)) fun _ _ _ _ => rfl)

theorem right (h : BitsOf π P f v') : BitsOf π P f fun j a => Trial.both (v j a) (v' j a) :=
  h.trans (of_index (fun _ p => (true :: p.1, p.2)) fun _ _ _ _ => rfl)

theorem both (h : BitsOf π P v u) (h' : BitsOf π P v' u) : BitsOf π P (fun j a => Trial.both (v j a) (v' j a)) u :=
  fun i ⟨path, k⟩ => match path with
    | [] => .inr ⟨false, fun _ _ _ _ => rfl⟩
    | false :: path => h i (path, k)
    | true :: path => h' i (path, k)

end

/-! #### Parts of a tree -/

variable {t t' : ∀ j, A j → BinaryTree}

theorem part (path : I → List Bool) (h : ∀ j a, P j a → t j a = (t' j a).subtree (path (π j))) :
    BitsOf π P (fun j a => (t j a).bitAt) fun j a => (t' j a).bitAt :=
  of_index (fun i p => (path i ++ p.1, p.2)) fun j a o p => by rw [h j a o, bitAt, bitAt, subtree_append]

theorem subtree (h : BitsOf π P (fun j a => (t j a).bitAt) v) (path : I → List Bool) :
    BitsOf π P (fun j a => ((t j a).subtree (path (π j))).bitAt) v := (part path fun _ _ _ => rfl).trans h

theorem fst [∀ j, Enc (B j)] [∀ j, Enc (C j)] {b : ∀ j, A j → B j × C j}
    (h : BitsOf π P (fun j a => (enc (b j a)).bitAt) v) : BitsOf π P (fun j a => (enc (b j a).1).bitAt) v :=
  h.subtree fun _ => [false]

theorem snd [∀ j, Enc (B j)] [∀ j, Enc (C j)] {b : ∀ j, A j → B j × C j}
    (h : BitsOf π P (fun j a => (enc (b j a)).bitAt) v) : BitsOf π P (fun j a => (enc (b j a).2).bitAt) v :=
  h.subtree fun _ => [true]

private theorem subtree_entry {X : Type} [Enc X] (l : List X) {k : ℕ} (hk : k < l.length) :
    (enc l).subtree (.replicate k true ++ [false]) = enc l[k] := by
  induction l generalizing k with
  | nil => exact absurd hk nofun
  | cons a l ih => exact k.casesOn (fun _ => rfl) (fun k hk => ih (Nat.lt_of_succ_lt_succ hk)) hk

/-- The entries of a tuple. -/
theorem apply [∀ j, Enc (B j)] {n : I → ℕ} {x : ∀ j, A j → Fin (n (π j)) → B j}
    (h : BitsOf π P (fun j a => (enc (x j a)).bitAt) v) (k : ℕ) :
    BitsOf (fun j : {j // k < n (π j)} => π j) (P ·) (fun j a => (enc (x j a ⟨k, j.2⟩)).bitAt) (v ·) := by
  refine ((h.subtree fun _ => .replicate k true ++ [false]).subtree fun _ => [true]).pull id
    fun j a o => ⟨j, a, rfl, o, ?_, rfl⟩
  have entry := subtree_entry (k := k) (Enumeration.list.map fun i => (⟨i, x j a i⟩ : Σ _ : Fin (n (π j)), B j))
    (by simpa [Enumeration.list] using j.2)
  simp only [Enumeration.list, List.getElem_map, List.getElem_finRange] at entry
  exact (congrArg (fun t : BinaryTree => (t.subtree [true]).bitAt) entry).symm

theorem entry [∀ j, Enc (B j)] {n : I → ℕ} {x : ∀ j, A j → ℕ → B j}
    (h : BitsOf π P (fun j a => (enc fun k : Fin (n (π j)) => x j a k).bitAt) v) (k : ℕ) :
    BitsOf π (fun j a => k < n (π j) ∧ P j a) (fun j a => (enc (x j a k)).bitAt) v :=
  (h.apply k).pull id fun j a o => ⟨⟨j, o.1⟩, a, rfl, o.2, rfl, rfl⟩

/-- A tree that depends on the parameters only. -/
theorem of_fixed (s : I → BinaryTree) (h : ∀ j a, P j a → t j a = s (π j)) : BitsOf π P (fun j a => (t j a).bitAt) v :=
  of_const (fun i => (s i).bitAt) fun j a o _ => by rw [h j a o]

end BitsOf

/-! ### Cells -/

namespace Lay

/-- The bit number `s.2.2` of the cell `s.2.1` on the trash (`s.1`) or among the work cells; cells that are not used are
blank. -/
@[expose] def bits {A : Type} (α : Lay A) (a : A) : Bool × ℕ × ℕ → Bool
  | (false, c, k) => if c < α.w then α.work a c k else false
  | (true, c, k) => if c < α.g then α.trash a c k else false

/-- The cells hold bits of `v` and nothing else, at the same places for all inputs with the same parameters. -/
abbrev Tidy (π : J → I) (α : ∀ j, Lay (A j)) (P : ∀ j, A j → Prop) (v : ∀ j, A j → L → Bool) : Prop :=
  BitsOf π P (fun j => (α j).bits) v

/-- A site holds a bit of the cells, at a place that does not depend on the layout, or it lies on a local tape. -/
theorem seat_cases (s : Site) : (∃ c, ∀ {A : Type} (α : Lay A) T a, α.seat T a s = α.bits a c) ∨
    ∀ {A : Type} (α : Lay A) T a a', α.seat T a s = α.seat T a' s := by
  obtain ⟨⟨_ | _ | _, c⟩, i⟩ := s
  exacts [.inr fun _ _ _ _ => rfl, .inl ⟨(false, c, i), by simp [seat, bits]⟩,
      .inl ⟨(true, c, i), by simp [seat, bits]⟩]

namespace Tidy

variable {α γ : ∀ j, Lay (A j)} {β : ∀ j, Lay (B j)} {κ : ∀ j, Lay (C j)} {v : ∀ j, A j → L → Bool} {w g n : I → ℕ}
  {b : ∀ j, A j → B j} {c : ∀ j, A j → C j}

/-- No cell is used. -/
theorem empty (h : ∀ j, (α j).w = 0 ∧ (α j).g = 0) : Tidy π α P v :=
  .of_const (fun _ _ => false) fun j _ _ ⟨z, _, _⟩ => by cases z <;> simp [bits, h j]

theorem cell [∀ j, Enc (C j)] (h : BitsOf π P (fun j a => (enc (c j a)).bitAt) v) :
    Tidy π (fun j => Lay.cell.comap (c j)) P v := .of_each fun i ⟨z, m, k⟩ => by
  by_cases here : z = false ∧ m = 0
  · exact ⟨_, _, ([], k), h.mono fun _ _ => And.right, fun _ _ _ _ => by obtain ⟨rfl, rfl⟩ := here; rfl⟩
  · refine ⟨_, fun _ _ _ => false, (), .of_const (fun _ _ => false) fun _ _ _ _ => rfl, fun _ _ _ _ => ?_⟩
    cases z <;> simp_all [bits, comap, Lay.cell]

theorem junk [∀ j, Enc (C j)] (h : BitsOf π P (fun j a => (enc (c j a)).bitAt) v) :
    Tidy π (fun j => Lay.junk.comap (c j)) P v := .of_each fun i ⟨z, m, k⟩ => by
  by_cases here : z = true ∧ m = 0
  · exact ⟨_, _, ([], k), h.mono fun _ _ => And.right, fun _ _ _ _ => by obtain ⟨rfl, rfl⟩ := here; rfl⟩
  · refine ⟨_, fun _ _ _ => false, (), .of_const (fun _ _ => false) fun _ _ _ _ => rfl, fun _ _ _ _ => ?_⟩
    cases z <;> simp_all [bits, comap, Lay.junk]

/-- Side by side; the size of the first depends on the parameters only. -/
theorem prod (h : Tidy π (fun j => (β j).comap (b j)) P v) (h' : Tidy π (fun j => (κ j).comap (c j)) P v)
    (size : ∀ j a, P j a → (β j).w = w (π j) ∧ (β j).g = g (π j)) :
    Tidy π (fun j => ((β j).prod (κ j)).comap fun a => (b j a, c j a)) P v := .of_each fun i ⟨z, m, k⟩ => by
  by_cases first : m < bif z then g i else w i
  · refine ⟨_, _, (z, m, k), h.mono fun _ _ => And.right, ?_⟩
    rintro j a rfl o
    replace size := size j a o
    cases z <;> simp_all [bits, comap, Lay.prod, Nat.lt_add_right]
  · refine ⟨_, _, (z, m - bif z then g i else w i, k), h'.mono fun _ _ => And.right, ?_⟩
    rintro j a rfl o
    cases z <;> simp only [bits, comap, Lay.prod, size j a o, Bool.cond_false, Bool.cond_true] at first ⊢ <;> grind

theorem shed [∀ j, Enc (C j)] (hγ : Tidy π γ P v) (h : BitsOf π P (fun j a => (enc (c j a)).bitAt) v)
    (size : ∀ j a, P j a → (γ j).w = 0 ∧ (γ j).g = g (π j)) : Tidy π (fun j => (γ j).shed (c j)) P v :=
  prod (b := fun _ a => a) (w := 0) hγ (junk h) size

/-- Blocks side by side. -/
theorem pi {b : ∀ j, A j → Fin (n (π j)) → B j} (size : ∀ j, (β j).w = w (π j) ∧ (β j).g = g (π j))
    (h : ∀ m, Tidy (fun j : {j // m < n (π j)} => π j) (fun j => (β j).comap (b j · ⟨m, j.2⟩)) (P ·) (v ·)) :
    Tidy π (fun j => ((β j).pi (n (π j))).comap (b j)) P v := fun i ⟨z, m, k⟩ => by
  let d := bif z then g i else w i
  by_cases inside : m < n i * d
  · have pos : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at inside
    have block : m / d < n i := (Nat.div_lt_iff_lt_mul pos).2 inside
    have rest := Nat.mod_lt m pos
    refine (h (m / d) i (z, m % d, k)).imp (.imp fun _ e => ?_) (.imp fun _ e => ?_) <;> rintro j a rfl o <;>
      refine .trans ?_ (e ⟨j, block⟩ a rfl o) <;> cases z <;>
      simp only [bits, comap, Lay.pi, size j, d, Bool.cond_false, Bool.cond_true] at inside rest ⊢ <;>
      simp only [inside, rest, ite_true] <;> exact congrFun (dite_eq_left block) k
  · refine .inr ⟨false, ?_⟩
    rintro j a rfl -
    cases z <;> simp_all [bits, comap, Lay.pi, d]

theorem dropped (h : Tidy π α P v) (size : ∀ j a, P j a → (α j).g = g (π j)) :
    Tidy π (fun j => (α j).dropped) P v :=
  .of_each fun i ⟨z, m, k⟩ => by
    cases z
    · exact ⟨_, fun _ _ _ => false, (), .of_const (fun _ _ => false) fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    refine ⟨_, _, if m < g i then (true, m, k) else (false, m - g i, k), h.mono fun _ _ => And.right, ?_⟩
    rintro j a rfl o
    by_cases old : m < g (π j) <;> simp only [bits, Lay.dropped, size j a o, old, ite_true, ite_false] <;> grind

/-- First `x.1` and then a block that depends on it. -/
theorem pile {D : ∀ j, A j → Type} {δ : ∀ j a, Lay (D j a)} {O : ∀ j, (Σ a, D j a) → Prop} {g' : I → ℕ}
    {v : ∀ j, (Σ a, D j a) → L → Bool} (h : Tidy π (fun j => (γ j).comap Sigma.fst) O v)
    (h' : BitsOf π O (fun j x => (δ j x.1).bits x.2) v)
    (size : ∀ j x, O j x → (γ j).g = g (π j) ∧ (δ j x.1).g = g' (π j)) :
    Tidy π (fun j => (γ j).pile (g' (π j)) (δ j)) O v :=
  .of_each fun i ⟨z, m, k⟩ => by
    cases z
    · exact ⟨_, fun _ _ _ => false, (), .of_const (fun _ _ => false) fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    by_cases first : m < g i
    · refine ⟨_, _, (true, m, k), h.mono fun _ _ => And.right, ?_⟩
      rintro j a rfl o
      simp [bits, comap, Lay.pile, size j a o, first, Nat.lt_add_right]
    · refine ⟨_, _, (true, m - g i, k), h'.mono fun _ _ => And.right, ?_⟩
      rintro j a rfl o
      simp only [bits, Lay.pile, size j a o]
      grind

/-- The cells of a first circuit, those of a second one, and the value `c` that the first hands to the second. -/
theorem next [∀ j, Enc (C j)] {D : ∀ j, A j → Type} {δ : ∀ j a, Lay (D j a)} {O : ∀ j, (Σ a, D j a) → Prop} {g' : I → ℕ}
    {u : ∀ j, A j → List Bool × ℕ → Bool} {u' : ∀ j, (Σ a, D j a) → List Bool × ℕ → Bool}
    (hc : BitsOf π P (fun j a => (enc (c j a)).bitAt) u) (hγ : Tidy π γ P u)
    (hδ : BitsOf π O (fun j x => (δ j x.1).bits x.2) u') (first : ∀ j x, O j x → P j x.1)
    (size : ∀ j x, O j x → (γ j).g = g (π j) ∧ (δ j x.1).g = g' (π j)) :
    Tidy π (fun j => ((γ j).pile (g' (π j)) (δ j)).shed fun x => c j x.1) O fun j x => Trial.both (u j x.1) (u' j x) :=
  have earlier {K : Type} {f : ∀ j, A j → K → Bool} (h : BitsOf π P f u) :
      BitsOf π O (fun j x => f j x.1) fun j x => Trial.both (u j x.1) (u' j x) :=
    .left (h.pull id fun j x o => ⟨j, x.1, rfl, first j x o, rfl, rfl⟩)
  shed (g := g + g') (pile (earlier hγ) hδ.right size) (earlier hc)
    fun j x o => ⟨rfl, congrArg (· + _) (size j x o).1⟩

end Tidy

/-- The bits of all cells, as a family. -/
@[expose] def spelt {A : Type} (α : Lay A) (a : A) (p : List Bool × ℕ) : Bool :=
  α.bits a (p.1.headD false, p.1.tail.length, p.2)

theorem tidy_spelt (α : ∀ j, Lay (A j)) : Tidy π α P fun j => (α j).spelt :=
  .of_index (fun _ s => (s.1 :: .replicate s.2.1 false, s.2.2)) fun _ _ _ _ => by simp [spelt]

end Lay

end

/-! ## The rules -/

/-- On the basis states that occur, `a` lies as `f a` does, but for blank work cells at the end. -/
@[expose] def Lay.AgreeOn {A B : Type} (α : Lay A) (P : A → Prop) (β : Lay B) (f : A → B) : Prop :=
  (α.comap (Subtype.val (p := P))).Agree β fun a => f a.1

theorem Lay.Agree.on {A B : Type} {α : Lay A} {β : Lay B} {f : A → B} (h : α.Agree β f) (P : A → Prop) :
    α.AgreeOn P β f := ⟨h.g, fun _ => h.work _, fun _ => h.trash _⟩

theorem Lay.InjOn.mono {A : Type} {α : Lay A} {P R : A → Prop} (h : α.InjOn P) (le : ∀ a, R a → P a) : α.InjOn R :=
  fun a b e e' => Subtype.ext (Subtype.mk.inj (h ⟨a.1, le _ a.2⟩ ⟨b.1, le _ b.2⟩ e e'))

theorem Lay.InjOn.prod {A B : Type} {α : Lay A} {β : Lay B} {P R} (h : α.InjOn P) (h' : β.InjOn R) :
    (α.prod β).InjOn fun x => P x.1 ∧ R x.2 :=
  (Lay.Inj.prod h h').comap (f := fun x : {x : A × B // P x.1 ∧ R x.2} => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩))
    fun _ _ e => Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))

theorem Lay.InjOn.pi {A : Type} {α : Lay A} {P} (h : α.InjOn P) (n : ℕ) : (α.pi n).InjOn fun x => ∀ i, P (x i) :=
  (Lay.Inj.pi h n).comap (f := fun (x : {x : Fin n → A // ∀ i, P (x i)}) i => ⟨x.1 i, x.2 i⟩)
    fun _ _ e => Subtype.ext (funext fun i => congrArg (· i |>.1) e)

theorem Lay.InjOn.mark {A C : Type} [Enc C] {γ : Lay A} {P} (h : γ.InjOn P) (c : A → C) : (Lay.mark c γ).InjOn P :=
  Lay.Inj.mark h fun a => c a.1

theorem Lay.InjOn.front {A C : Type} {γ : Lay A} {P} (h : γ.InjOn P) (κ : Lay C) (c : A → C) :
    (Lay.front κ c γ).InjOn P := fun _ _ e e' => Lay.right_of_prod h (x := (c _, _)) (y := (c _, _)) e e'

theorem Lay.InjOn.shed {A C : Type} [Enc C] {γ : Lay A} {P} (h : γ.InjOn P) (c : A → C) : (γ.shed c).InjOn P :=
  Lay.Inj.shed h fun a => c a.1

theorem Lay.AgreeOn.seat_eq {A B : Type} {α : Lay A} {P} {β : Lay B} {f : A → B} (agree : α.AgreeOn P β f) (T) {a}
    (ha : P a) : α.seat T a = β.seat T (f a) := Lay.Agree.seat_eq agree T ⟨a, ha⟩

variable [Extra]

/-- A circuit without measurements is carried out by the operations without measurements. -/
theorem Compiles.mute {rev : Prop} {X Γ : Type} {A B : X → Type} {C : ∀ k, Staged (A k) (B k)} {q lay lay'}
    (h : Compiles (Op.ops.hardware Γ rev) q C lay lay') (quiet : ∀ k, (C k).Quiet) :
    Compiles (Op.ops.hardware Γ rev) (Op.ops.adj (Op.ops.adj q)) C lay lay' := by
  have one {q X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
      (h : Op.ops.Applies (Θ := Γ) q U lay lay') : Op.ops.Applies (Op.ops.adj (Op.ops.adj q)) U lay lay' :=
    ⟨h.apart, Op.run_adj_adj q ▸ h.run, fun _ _ _ => Op.plain_adj _⟩
  have back (q : List Op) w (off : ∀ o ∈ q, ¬o.Writes w) : ∀ o ∈ Op.ops.adj q, ¬o.Writes w := fun o ho hit =>
    have ⟨o', mem, undone⟩ := List.mem_flatMap.1 ho
    off o' (List.mem_reverse.1 mem) (Op.ops.writes_inv _ rfl o' o undone w hit)
  refine (h.quiet quiet).replace (H' := Op.ops.hardware Γ rev) (f := fun q => Op.ops.adj (Op.ops.adj q)) (see := id)
    (ok := ⊤) trivial (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ => (congrArg _ (Acts.adj_append ..)).trans
        (Acts.adj_append ..))
    (fun _ h => ⟨one h.1, fun r => one (h.2 r)⟩) (fun h => h.1 ▸ h) (fun h => h.1 ▸ h) id
    (.inr fun _ h => .of_isEmpty h.1) (guards := fun _ h => ?_)
  rintro _ ⟨⟩
  exact (h _ rfl).comap (fun w off => back _ w (back _ w off)) fun a y hy => ⟨a, y, hy, rfl, rfl⟩

namespace Carries

variable {rev : Prop} {l l' : List Ins} {e : ℕ} {S S' : ℕ∞} {X : Type} {inp : X → BinaryTree} {A B K : X → Type}
  {α α' : ∀ k, Lay (A k)} {β β' : ∀ k, Lay (B k)} {γ : ∀ k, Lay (K k)} {P P₁ : ∀ k, A k → Prop}
  {P' P₁' : ∀ k, B k → Prop} {R : ∀ k, K k → Prop} {C C₁ : ∀ k, Staged (A k) (B k)}

/-- The inverse circuit. -/
theorem adj (H : Carries True l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩)
    (hS : S' = ⊤ ∨ S' = S ∧ ∀ k, (α k).g = (β k).g) :
    Carries True (Ins.adj l) e S' inp fun k => ⟨β k, P' k, α k, P k, (C k).adj⟩ := by
  refine intro (fun k => (H.box k).adj (hS.imp_right (.imp_right (· k)))) H.tgt H.src fun φ y₀ _ hg => ?_
  have back := (H.run φ _ hg).adj Op.run_adj_adj
  rwa [(H.box _).keeps.adj_trace, (H.box _).last] at back

variable [Sockets]

/-- The same segments carry out another circuit. -/
theorem imp {rev' : Prop} (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩)
    (h : ∀ {X' Γ : Type} (φ : X' → X) {q lay lay'}, Compiles (Op.ops.hardware Γ rev) q (fun k => C (φ k)) lay lay' →
      Compiles (Op.ops.hardware Γ rev') q (fun k => C₁ (φ k)) lay lay') :
    Carries rev' l e S inp fun k => ⟨α k, P k, β k, P' k, C₁ k⟩ :=
  ⟨H.box, H.src, H.tgt, fun φ g hg _ _ ψ τ inj => h (fun x => φ (ψ x)) (H.run φ g hg _ _ ψ τ inj)⟩

/-- The measurements are omitted. -/
theorem mute (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) (quiet : ∀ k, (C k).Quiet) :
    Carries rev (l.map Ins.mute) e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩ :=
  ⟨fun k => (H.box k).mute, H.src, H.tgt,
    fun φ g hg _ _ ψ τ inj => trace_mute ▸ (H.run φ g hg _ _ ψ τ inj).mute fun _ => quiet _⟩

/-- One of the circuits. -/
theorem compiles (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) (k) :
    Compiles (Op.ops.hardware Unit rev) (trace l (α k).g) (fun _ : Unit => C k)
      ((Lay.seats α P ([inp ·])).places (fun _ => k) id) ((Lay.seats β P' ([inp ·])).places (fun _ => k) id) :=
  H.run (fun _ : Unit => k) _ (fun _ => rfl) _ _ id id fun _ _ _ => rfl

/-- The steps apply the operator of the circuit. -/
theorem act (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) (k) {a} (ha : P k a) :
    ∃ F : Finset (B k), (∀ b, (C k).mat b a ≠ 0 → b ∈ F) ∧ (∀ b ∈ F, P' k b) ∧
      Ins.run l (α k).g (.ket ((α k).seat (tapes [inp k]) a)) =
        ∑ b ∈ F, (C k).mat b a • .ket ((β k).seat (tapes [inp k]) b) := by
  obtain ⟨F, z, supp, mem, run⟩ := (Acts.fuse_forward (H.compiles k)).run () a _
    (congrArg (Option.map _) (Lay.mem_seats.2 ⟨ha, rfl⟩))
  have seated b (hb : b ∈ F) : P' k b ∧ z b = (β k).seat (tapes [inp k]) b := by
    obtain ⟨_, hy, same⟩ := Option.map_eq_some_iff.1 (mem b hb)
    exact Lay.mem_seats.1 ((Prod.mk.inj same).2 ▸ hy)
  exact ⟨F, supp, fun b hb => (seated b hb).1, run.trans (Finset.sum_congr rfl fun b hb => by rw [(seated b hb).2])⟩

/-- The steps are reversible, so no basis state is lost. -/
theorem exists_ne (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) (k) {a} (ha : P k a) :
    ∃ b, (C k).mat b a ≠ 0 := by
  obtain ⟨_, -, -, run⟩ := H.act k ha
  by_contra! zero
  have back := (H.box k).keeps.run_adj_run (.ket ((α k).seat (tapes [inp k]) a))
  rw [show Ins.run l _ _ = _ from run] at back
  simpa [zero, Amp.ket] using back.symm

section Step

variable [∀ k, Fintype (B k)] {U : ∀ k, Matrix (B k) (A k) ℂ}

/-- Steps that apply an operator carry out a circuit of one stage. -/
theorem ofImpl (I : ∀ k, LImpl l (inp k) e S (α k) (β k) (U k)) (plain : ∀ k, A k → observe ∉ l)
    (src : ∀ k, (α k).Inj) (tgt : ∀ k, (β k).Inj) :
    Carries False l e S inp fun k => ⟨α k, ⊤, β k, ⊤, .step (U k)⟩ := by
  refine ⟨fun k => (I k).box, fun k => (src k).injOn _, fun k => (tgt k).injOn _, fun φ g hg _ _ ψ τ inj => .step
    ⟨⟨(Lay.apart fun _ => (tgt _).injOn _).inj inj, fun k x z hz => ?_,
      fun _ x _ => plain_trace.2 (plain _ x.2)⟩, nofun⟩⟩
  obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
  obtain ⟨-, rfl⟩ := Lay.mem_seats.1 hy
  exact ⟨.univ, _, by simp, fun b _ => congrArg (Option.map _) (Lay.mem_seats.2 ⟨trivial, rfl⟩), hg _ ▸ (I _).act x⟩

/-- Steps that carry out a circuit apply its operator. -/
theorem impl (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) (k)
    (all : ∀ a, P k a := by exact fun _ => trivial) :
    LImpl l (inp k) e S (α k) (β k) (C k).mat :=
  { box := H.box k
    act := fun a =>
      have ⟨F, supp, _, run⟩ := H.act k (all a)
      run.trans (Finset.sum_subset F.subset_univ fun b _ off => by rw [not_not.1 (mt (supp b) off), zero_smul]) }

omit [∀ k, Fintype (B k)] in
/-- Steps that carry out one stage measure nothing. -/
theorem plain (H : Carries False l e S inp fun k => ⟨α k, ⊤, β k, ⊤, .step (U k)⟩) (k) (a : A k) : observe ∉ l :=
  plain_trace.1 ((Acts.of_step Op.run_adj_adj (H.compiles k) (fun _ => trivial) (fun _ _ => H.exists_ne k trivial)
    nofun).1.plain trivial ⟨(), a⟩ (by simp [Seats.places]))

end Step

theorem seq {E : ∀ k, Staged (B k) (K k)} (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩)
    (H' : Carries rev l' e S inp fun k => ⟨β k, P' k, γ k, R k, E k⟩) :
    Carries rev (l ++ l') e S inp fun k => ⟨α k, P k, γ k, R k, C k ⨾ E k⟩ := by
  refine intro (fun k => (H.box k).append (H'.box k)) H.src H'.tgt fun φ y₀ hg _ => ?_
  rw [trace_append]
  exact (H.run φ _ hg).seq (H'.run φ _ fun y => (H.box _).last.symm.trans (congrArg _ (hg y)))

/-- The registers are moved before the circuit. -/
theorem before (H : Carries rev l e S inp fun k => ⟨α k, P k, α' k, P₁ k, .map id⟩)
    (H' : Carries rev l' e S inp fun k => ⟨α' k, P₁ k, β k, P' k, C k⟩) :
    Carries rev (l ++ l') e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩ := (H.seq H').imp fun _ _ _ _ => .id_seq

/-- The registers are moved after the circuit. -/
theorem after (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩)
    (H' : Carries rev l' e S inp fun k => ⟨β k, P' k, β' k, P₁' k, .map id⟩) :
    Carries rev (l ++ l') e S inp fun k => ⟨α k, P k, β' k, P₁' k, C k⟩ := (H.seq H').imp fun _ _ _ _ => .seq_id

/-- A classical step. -/
theorem map {f : ∀ k, A k → B k} (box : ∀ k, LBox l e S (α k).w (α k).g (β k).w (β k).g)
    (plain : observe ∉ l) (src : ∀ k, (α k).InjOn (P k)) (tgt : ∀ k, (β k).InjOn (P' k))
    (maps : ∀ k a, P k a → P' k (f k a)) (run : ∀ k x, P k x →
      Ins.run l (α k).g (.ket ((α k).seat (tapes [inp k]) x)) = .ket ((β k).seat (tapes [inp k]) (f k x)))
    (back : rev → ∀ k b, P' k b → ∃ a, P k a ∧ ∀ a', f k a' = b ↔ a' = a) :
    Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, .map (f k)⟩ := by
  refine intro box src tgt fun φ y₀ hg _ => .map ((box (φ y₀)).keeps.takes plain (Lay.apart fun _ => src _)
    (Lay.apart fun _ => tgt _) (fun k x z hz => ?_) fun r k b hb => by simpa using back r _ b (by simpa using hb))
  obtain ⟨hx, rfl⟩ := Lay.mem_seats.1 hz
  exact ⟨_, Lay.mem_seats.2 ⟨maps _ _ hx, rfl⟩, hg k ▸ run _ _ hx⟩

/-- The same cells, read as members of another type; the steps do nothing. -/
theorem recast {f : ∀ k, A k → B k} (hl : l = [] ∨ l = [gates []]) (le : ∀ k, (α k).w ≤ e ∧ (β k).w ≤ e)
    (agree : ∀ k, (α k).AgreeOn (P k) (β k) (f k)) (src : ∀ k, (α k).InjOn (P k)) (tgt : ∀ k, (β k).InjOn (P' k))
    (maps : ∀ k a, P k a → P' k (f k a)) (back : rev → ∀ k b, P' k b → ∃ a, P k a ∧ ∀ a', f k a' = b ↔ a' = a) :
    Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, .map (f k)⟩ := by
  refine map (fun k => (agree k).g ▸ .still (by obtain rfl | rfl := hl <;> simp [Inside]) (le k).1 (le k).2)
    (by obtain rfl | rfl := hl <;> simp) src tgt maps (fun k a ha => ?_) back
  rw [(agree k).seat_eq _ ha]
  obtain rfl | rfl := hl <;> rfl

/-- An empty step is put in front. -/
theorem skip (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) :
    Carries rev (gates [] :: l) e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩ :=
  (recast (.inr rfl) (fun k => ⟨(H.box k).src, (H.box k).src⟩) (fun _ => (Lay.Agree.comap ..).on _) H.src H.src
    (fun _ _ => id) fun _ _ b hb => ⟨b, hb, fun _ => .rfl⟩).before H

/-- The work cell `c` holds a value from the place `s` on. -/
theorem holds {v : ∀ k, A k → BinaryTree} (c s : ℕ) (le : ∀ k, c < (α k).w ∧ (α k).w ≤ e)
    (src : ∀ k, (α k).InjOn (P k))
    (h : ∀ k a, P k a → ∃ t : BinaryTree, t.At s (v k a) ∧ (α k).work a c = Lay.code t) :
    Carries rev [] e S inp fun k => ⟨α k, P k, α k, P k, .holds (v k)⟩ := by
  refine ⟨fun k => .still nofun (le k).2 (le k).2, src, src, fun φ g hg => .holds
    (r := fun i => some ((.work, c), s + i)) ⟨by rintro i _ ⟨⟩; nofun, Lined.straight_of fun _ => ⟨rfl, rfl⟩⟩
    (fun _ _ _ e e' => by simpa using e.trans e'.symm) (Lay.apart fun _ => src _) fun k x z hz i lt => ?_⟩
  obtain ⟨hx, rfl⟩ := Lay.mem_seats.1 hz
  obtain ⟨t, part, code⟩ := h _ _ hx
  exact .trans (by simp [Op.ops, Lay.seat, (le _).1, code, Lay.code]) (part i lt)

/-- The first two cells hold `c a`; the second is put on the trash and measured. -/
theorem measured [∀ k, Enc (K k)] {c : ∀ k, A k → K k} (two : 2 ≤ e) (flat : ∀ k, (α k).w = 0)
    (inj : ∀ k, (α k).InjOn (P k)) : Carries False ([swap (some 1) 1, swap none 1] ++ [observe]) e S inp fun k =>
      ⟨.front (Lay.cell.prod .cell) (fun a => (c k a, c k a)) (α k), P k, .mark (c k) ((α k).shed (c k)), P k,
        .measured fun a => enc (c k a)⟩ := by
  classical
  have src k := (inj k).front (Lay.cell.prod .cell) fun a => (c k a, c k a)
  have tgt k := ((inj k).shed (c k)).mark (c k)
  have box k : LBox ([swap (some 1) 1, swap none 1] ++ [observe]) e S (1 + 1 + (α k).w) (0 + 0 + (α k).g)
      (1 + ((α k).w + 0)) (0 + ((α k).g + 1)) :=
    ⟨by rw [flat]; omega, by rw [flat]; omega, by simp [Inside]; omega, by simp [Ins.next], .of_forall (by simp)⟩
  refine ⟨box, src, tgt, fun φ g hg => ?_⟩
  have height k : (α (φ k)).g = g := (Nat.zero_add _).symm.trans (hg k)
  rw [trace_append]
  refine fun _ _ ψ τ inj => .id_seq (.seq (Acts.Enacts.map (Keeps.moves (e := 2) (by simp [Inside]) (by simp)
    (fun _ => src _) (fun _ => tgt _) fun k x _ => ?_) _ _ ψ τ inj) (.measured (.inr ⟨not_false,
      .idle ((Lay.apart fun _ => tgt _).inj inj), _, ⟨_, rfl, rfl⟩, fun x z hz i => ?_⟩)))
  · simp only [run_swap_ket, run_nil]
    refine congrArg _ (funext fun ⟨⟨w, n⟩, i⟩ => ?_)
    have := congrFun Lay.code_nil i
    cases w <;>
      dsimp only [Prod.map, Lay.front, Lay.mark, Lay.shed, Lay.comap, Lay.prod, Lay.cell, Lay.junk] <;>
      simp [Equiv.swap_apply_def, Ins.cell, Lay.seat, flat, height] <;> grind [Lay.seat, lay, tapes, Lay.code]
  · obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨-, rfl⟩ := Lay.mem_seats.1 hy
    dsimp only [Lay.mark, Lay.shed, Lay.comap, Lay.prod, Lay.cell, Lay.junk]
    simp [Op.ops, Lay.seat, height, Lay.code]

/-- The cells hold the bits `v a` and bits `u a` that are the same for all `a` that are alike, and nothing else. -/
theorem only {M : Type} {v : ∀ k, A k → List Bool × ℕ → Bool} {alike : ∀ k, A k → A k → Prop} {u : ∀ k, A k → M → Bool}
    (le : ∀ k, (α k).w ≤ e) (src : ∀ k, (α k).InjOn (P k)) (same : ∀ k a a', alike k a a' → u k a = u k a')
    (h : Lay.Tidy (fun _ => ()) α P fun k a => Sum.elim (v k a) (u k a)) :
    Carries rev [] e S inp fun k => ⟨α k, P k, α k, P k, .only (v k) (alike k)⟩ := by
  refine ⟨fun k => .still nofun (le k) (le k), src, src, fun φ g hg _ _ ψ τ inj => .only
    ⟨rfl, (Lay.apart fun _ => src _).inj inj, fun s => ?_, ?_⟩⟩
  · let place := (Lay.seats (fun k => α (φ k)) (fun k => P (φ k)) fun k => [inp (φ k)]).places ψ τ
    have mem {x z} (hz : z ∈ place x) : P _ x.2 ∧ z.2 = (α _).seat (tapes [inp (φ (ψ x.1))]) x.2 := by
      obtain ⟨_, hy, rfl⟩ := Option.map_eq_some_iff.1 hz
      exact Lay.mem_seats.1 hy
    have idle (bit : ∀ k x x', alike k x x' → P _ x → P _ x' →
        (α k).seat (tapes [inp k]) x s = (α k).seat (tapes [inp k]) x' s) :
        ∀ x x', Sigma.Lex ⊥ (fun k => alike (φ (ψ k))) x x' → ∀ z ∈ place x, ∀ z' ∈ place x', z.2 s = z'.2 s := by
      rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨x, x', near⟩) _ hz _ hz'
      rw [(mem hz).2, (mem hz').2]
      exact bit _ x x' near (mem hz).1 (mem hz').1
    obtain ⟨c, cell⟩ | outside := Lay.seat_cases s
    · obtain ⟨q | m, held⟩ | ⟨b, const⟩ := h () c
      · exact .inl ⟨q, fun x _ hz => by rw [(mem hz).2]; exact (cell ..).trans (held _ _ rfl (mem hz).1)⟩
      · refine .inr (idle fun k x x' near occ occ' => ?_)
        simp only [cell, held _ _ rfl occ, held _ _ rfl occ', same _ _ _ near, Sum.elim_inr]
      · exact .inr (idle fun k x x' _ occ occ' => by simp only [cell, const _ _ rfl occ, const _ _ rfl occ'])
    · exact .inr (idle fun k x x' _ _ _ => outside ..)
  · rintro _ _ (⟨_, _, ⟨⟩⟩ | _) _ hy _ hy'
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy'
    exact ⟨rfl, trivial⟩

/-- After the circuit only the basis states of nonzero amplitude occur. -/
theorem settled (H : Carries False l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩) (le : ∀ k b, P₁' k b → P' k b)
    (reach : ∀ k a b, P k a → (C k).mat b a ≠ 0 → P₁' k b) :
    Carries False l e S inp fun k => ⟨α k, P k, β k, P₁' k, .settled (C k)⟩ :=
  ⟨H.box, H.src, fun k => (H.tgt k).mono (le k), fun φ g hg => (H.run φ g hg).settled
    (fun k b => by by_cases hb : P₁' _ b <;> simp [Lay.seated, hb, le])
    fun k x b hx ne _ => by simpa using reach _ x b (by simpa using hx) ne⟩

end Carries

end QL
