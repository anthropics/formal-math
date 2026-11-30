/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Logic
import QL.Comb.List.Fold

/-! # Polynomial time: folds, iterations, recursions along lists -/

public section

namespace QL

variable {Γ : Ctx} {α β σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (σ i)] {s : ∀ i, σ i}
  {l l' : ∀ i, List (α i)} {m n : Γ.ι → ℕ}

namespace Poly

/-! ## Folds -/

section
variable {l : ∀ i, List (β i)}

/-- A fold with an invariant of the part `u` of the list that has been read and the state. -/
theorem foldl_inv' {f : ∀ i, σ i → β i → σ i} (I : ∀ i, List (β i) → σ i → Prop) (hl : Poly Γ l)
    (hn : PBd Γ fun i => (l i).length) (hs : Poly Γ s) (h₀ : ∀ i, I i [] (s i))
    (hI : ∀ i u y v x, l i = u ++ y :: v → I i u x → I i (u ++ [y]) (f i x y))
    (small : Small Γ σ fun i x => ∃ u, u <+: l i ∧ I i u x)
    (hf : Poly (Γ.ext (fun i => σ i × β i) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ I i u p.1)
      fun p => f p.1 p.2.1.1 p.2.1.2) : Poly Γ fun i => (l i).foldl (f i) (s i) := by
  have inv i {u v} := List.foldl_prefix_induction (u := u) (v := v) (I i) (h₀ i) (hI i)
  refine foldl_of_length hl hn hs (hf.extMono₂ ?_) (small.mono ?_)
  · exact fun i p ⟨u, v, split, state⟩ => ⟨u, v, split, state ▸ inv i split⟩
  · exact fun i x ⟨u, v, split, state⟩ => ⟨u, ⟨v, split.symm⟩, state ▸ inv i split⟩

theorem foldl_inv {f : ∀ i, σ i → β i → σ i} (I : ∀ i, List (β i) → σ i → Prop) (hl : Poly Γ l)
    (hs : Poly Γ s) (h₀ : ∀ i, I i [] (s i))
    (hI : ∀ i u y v x, l i = u ++ y :: v → I i u x → I i (u ++ [y]) (f i x y))
    (small : Small Γ σ fun i x => ∃ u, u <+: l i ∧ I i u x)
    (hf : Poly (Γ.ext (fun i => σ i × β i) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ I i u p.1)
      fun p => f p.1 p.2.1.1 p.2.1.2) : Poly Γ fun i => (l i).foldl (f i) (s i) :=
  foldl_inv' I hl (.length hl) hs h₀ hI small hf

/-- A fold whose state grows by at most `m i` in each step. -/
theorem foldl_add {f : ∀ i, σ i → β i → σ i} (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun i => σ i × β i) fun i p => p.2 ∈ l i) fun p => f p.1 p.2.1.1 p.2.1.2) (hm : PBd Γ m)
    (h : ∀ i x, ∀ y ∈ l i, QL.leafCount (f i x y) ≤ QL.leafCount x + m i) :
    Poly Γ fun i => (l i).foldl (f i) (s i) := by
  have bound : PBd Γ fun i => leafCount (s i) + (l i).length * m i := by poly
  refine foldl_inv (fun i u x => leafCount x ≤ leafCount (s i) + u.length * m i) hl hs (by simp)
    (fun i u y v x split le => ?_) (.of_le bound fun i x ⟨u, hu, le⟩ => ?_)
    (hf.extMono₂ fun i p ⟨u, v, split, _⟩ => by simp [split])
  · grw [h i x y (by simp [split]), le]
    simp [add_mul, add_assoc]
  · grw [le, hu.length_le]

/-- A fold whose state grows by at most the size of the member that is read. -/
theorem foldl_grow {f : ∀ i, σ i → β i → σ i} (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun i => σ i × β i) fun i p => p.2 ∈ l i) fun p => f p.1 p.2.1.1 p.2.1.2)
    (h : ∀ i x y, QL.leafCount (f i x y) ≤ QL.leafCount x + QL.leafCount y) :
    Poly Γ fun i => (l i).foldl (f i) (s i) := by
  have bound : PBd Γ fun i => leafCount (s i) + leafCount (l i) := by poly
  refine foldl_inv (fun i u x => leafCount x + 1 ≤ leafCount (s i) + leafCount u) hl hs (by simp [QL.leafCount])
    (fun i u y v x _ le => ?_) (.of_le bound fun i x ⟨u, hu, le⟩ => ?_)
    (hf.extMono₂ fun i p ⟨u, v, split, _⟩ => by simp [split])
  · have step := h i x y
    have append := leafCount_append u [y]
    simp [QL.leafCount] at *
    omega
  · have prefix_le := leafCount_le_of_sublist hu.sublist
    omega

end

theorem list_reverseAux (hl : Poly Γ l) (hl' : Poly Γ l') : Poly Γ fun i => (l i).reverse ++ l' i :=
  (foldl_grow (f := fun _ x y => y :: x) hl hl' (by poly) fun _ _ _ => (add_comm ..).le).congr
    fun _ => List.foldl_flip_cons_eq_append'

@[poly] theorem list_reverse (hl : Poly Γ l) : Poly Γ fun i => (l i).reverse :=
  ((hl.list_reverseAux nil).congr (by simp)).resize (hl.leafCount.of_le fun i => (leafCount_perm (l i).reverse_perm).le)

/-- The number of rounds has a bound of its own. -/
private theorem list_reverse_of_length (hl : Poly Γ l) (hn : PBd Γ fun i => (l i).length) :
    Poly Γ fun i => (l i).reverse := by
  have reverse_eq i (u : List (α i)) : u.foldl (fun x y => y :: x) [] = u.reverse := by simp
  refine (foldl_of_length (f := fun _ x y => y :: x) hl hn nil (by poly) (.of_le hl.leafCount ?_)).congr
    fun i => reverse_eq i _
  rintro i _ ⟨u, v, split, rfl⟩
  rw [reverse_eq, leafCount_perm u.reverse_perm, split]
  exact leafCount_le_of_sublist (List.sublist_append_left ..)

section
variable {l : ∀ i, List (β i)} {f : ∀ i, β i → σ i → σ i}

theorem foldr' (hl : Poly Γ l) (hn : PBd Γ fun i => (l i).length) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun i => β i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ p.2 = v.foldr (f i) (s i))
      fun p => f p.1 p.2.1.1 p.2.1.2)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ x = v.foldr (f i) (s i)) :
    Poly Γ fun i => (l i).foldr (f i) (s i) := by
  refine (foldl_of_length (f := fun i x y => f i y x) (hl.list_reverse_of_length hn) (hn.of_le (by simp)) hs
    (hf.extSwap fun i p ⟨u, v, split, state⟩ => ?_) (small.mono fun i x ⟨u, v, split, state⟩ => ?_)).congr (by simp)
  all_goals exact ⟨v.reverse, u.reverse, by simpa using split, by simpa using state⟩

@[poly] theorem foldr (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun i => β i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ p.2 = v.foldr (f i) (s i))
      fun p => f p.1 p.2.1.1 p.2.1.2)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ x = v.foldr (f i) (s i)) :
    Poly Γ fun i => (l i).foldr (f i) (s i) := foldr' hl (.length hl) hs hf small

theorem foldr_add (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun i => β i × σ i) fun i p => p.1 ∈ l i) fun p => f p.1 p.2.1.1 p.2.1.2) (hm : PBd Γ m)
    (h : ∀ i x, ∀ y ∈ l i, QL.leafCount (f i y x) ≤ QL.leafCount x + m i) : Poly Γ fun i => (l i).foldr (f i) (s i) :=
  (foldl_add (f := fun i x y => f i y x) hl.list_reverse hs (hf.extSwap fun _ _ => List.mem_reverse.1) hm
    fun i x y hy => h i x y (List.mem_reverse.1 hy)).congr (by simp)

theorem foldr_grow (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun i => β i × σ i) fun i p => p.1 ∈ l i) fun p => f p.1 p.2.1.1 p.2.1.2)
    (h : ∀ i x y, QL.leafCount (f i y x) ≤ QL.leafCount x + QL.leafCount y) : Poly Γ fun i => (l i).foldr (f i) (s i) :=
  (foldl_grow (f := fun i x y => f i y x) hl.list_reverse hs (hf.extSwap fun _ _ => List.mem_reverse.1) h).congr
    (by simp)

end

/-! ## All states of a fold -/

private theorem foldl_record {σ β : Type} (f : σ → β → σ) (l : List β) (x : σ) (w : List σ) :
    (fun p => p.1 :: p.2) (l.foldl (fun p y => (f p.1 y, p.1 :: p.2)) (x, w)) = (l.scanl f x).reverse ++ w := by
  induction l generalizing x w <;> simp_all

/-- The invariant is as in `foldl_inv'`. -/
theorem scanl_inv {f : ∀ i, σ i → α i → σ i} (I : ∀ i, List (α i) → σ i → Prop) (hl : Poly Γ l)
    (hn : PBd Γ fun i => (l i).length) (hs : Poly Γ s) (h₀ : ∀ i, I i [] (s i))
    (hI : ∀ i u y v x, l i = u ++ y :: v → I i u x → I i (u ++ [y]) (f i x y))
    (small : Small Γ σ fun i x => ∃ u, u <+: l i ∧ I i u x)
    (hf : Poly (Γ.ext (fun i => σ i × α i) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ I i u p.1)
      fun p => f p.1 p.2.1.1 p.2.1.2) : Poly Γ fun i => (l i).scanl (f i) (s i) := by
  let J i (u : List (α i)) (p : σ i × List (σ i)) :=
    I i u p.1 ∧ p.2.length ≤ u.length ∧ ∀ x ∈ p.2, ∃ u, u <+: l i ∧ I i u x
  let Δ := Γ.ext (fun i => (σ i × List (σ i)) × α i) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ J i u p.1
  have state : Poly Δ fun p => p.2.1.1.1 :=
    var.fst.fst.resize_small small.weaken fun ⟨_, _, u, _, split, now, _⟩ => ⟨u, ⟨_, split.symm⟩, now⟩
  have next := hf.feed (f := fun i (p : σ i × α i) => f i p.1 p.2) Ctx.Le.refl.ext (state.mk var.snd)
    fun ⟨_, _, u, v, split, now, _⟩ => ⟨u, v, split, now⟩
  have recorded := foldl_inv' (f := fun i p y => (f i p.1 y, p.1 :: p.2)) J hl hn (hs.mk nil) (by simpa [J] using h₀)
    (fun i u y v p split ⟨now, length, past⟩ => ⟨hI i u y v _ split now, by simpa using length,
      List.forall_mem_cons.2 ⟨⟨u, ⟨_, split.symm⟩, now⟩, past⟩⟩)
    ((small.prod (small.list hn)).mono fun i p ⟨u, initial, now, length, past⟩ =>
      ⟨⟨u, initial, now⟩, length.trans initial.length_le, past⟩)
    (next.mk (state.cons var.fst.snd))
  exact (recorded.fst.cons recorded.snd).list_reverse.congr fun i => by
    simpa using congrArg List.reverse (foldl_record (f i) (l i) (s i) [])

/-- With the hypotheses of `foldl_of_length`. -/
theorem scanl {f : ∀ i, σ i → α i → σ i} (hl : Poly Γ l) (hn : PBd Γ fun i => (l i).length) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun i => σ i × α i) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ p.1 = u.foldl (f i) (s i))
      fun p => f p.1 p.2.1.1 p.2.1.2)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ x = u.foldl (f i) (s i)) :
    Poly Γ fun i => (l i).scanl (f i) (s i) :=
  scanl_inv (fun i u x => x = u.foldl (f i) (s i)) hl hn hs (fun _ => rfl) (fun _ _ _ _ _ _ e => by simp [e])
    (small.mono fun _ _ ⟨u, ⟨v, split⟩, e⟩ => ⟨u, v, split.symm, e⟩) hf

/-! ## Recursions whose time is the sum of the times for the members -/

/-- A recursion `g` along a list; its values at the final segments have the property `I`. -/
theorem listRec_sum {l : ∀ i, List (β i)} {I : ∀ i, σ i → Prop} {g : ∀ i, List (β i) → σ i}
    (f : ∀ i, β i → σ i → σ i) (hl : Poly Γ l)
    (start : Poly Γ fun i => g i []) (step : ∀ i y v, g i (y :: v) = f i y (g i v)) (small : Small Γ σ I)
    (inv : ∀ i v, v <:+ l i → I i (g i v))
    (hf : Poly ((Γ.ext β fun i y => y ∈ l i).ext (fun p => σ p.1) fun p => I p.1) fun p => f p.1.1 p.1.2.1 p.2.1) :
    Poly Γ fun i => g i (l i) := by
  have fold i (u : List (β i)) : u.foldl (fun x y => f i y x) (g i []) = g i u.reverse := by
    rw [← u.reverse_reverse, List.foldl_reverse, u.reverse.reverse_reverse]
    induction u.reverse <;> simp [*]
  have member : ((Γ.ext β fun i y => y ∈ (l i).reverse).ext (fun p => σ p.1) fun p => I p.1).Le
      (Γ.ext β fun i y => y ∈ l i) fun p => ⟨p.1.1, p.1.2.1, List.mem_reverse.1 p.1.2.2⟩ :=
    Ctx.Le.refl.ext.ext.cut var.weaken _
  refine (foldl_sum (f := fun i x y => f i y x) hl.list_reverse start small (fun i u v split => ?_)
    (hf.le (member.cut var fun p => p.2.2) :)).congr fun i => by rw [fold, List.reverse_reverse]
  rw [fold]
  exact inv i _ ⟨_, (List.reverse_eq_append_iff.1 split).symm⟩

/-- A recursion `g` along a list that selects some of its members. -/
theorem listRec_sublist {g : ∀ i, List (α i) → List (α i)} (f : ∀ i, α i → List (α i) → List (α i))
    (hl : Poly Γ l) (start : ∀ i, g i [] = []) (step : ∀ i y v, g i (y :: v) = f i y (g i v))
    (sub : ∀ i v, (g i v).Sublist v)
    (hf : Poly ((Γ.ext α fun i y => y ∈ l i).ext (fun p => List (α p.1)) fun p x => x.Sublist (l p.1))
      fun p => f p.1.1 p.1.2.1 p.2.1) : Poly Γ fun i => g i (l i) :=
  listRec_sum f hl (nil.congr fun i => (start i).symm) step (.sublist hl) (fun i v hv => (sub i v).trans hv.sublist) hf

/-! ## Iterations -/

theorem un_units (hn : PolyU Γ n) : Poly Γ fun i => List.replicate (n i) () :=
  hn.of_enc fun _ => (enc_replicate_unit _).symm

@[poly] theorem un_n {u : Γ.ι → UnaryNumber} (h : Poly Γ u) : PolyU Γ fun i => (u i).n := h

@[poly low] theorem un_succ (hn : PolyU Γ n) : PolyU Γ fun i => n i + 1 := (PolyT.const .nil).cons hn

@[poly] theorem iterate {f : ∀ i, σ i → σ i} (hn : PolyU Γ n) (hs : Poly Γ s)
    (hf : Poly (Γ.ext σ fun i x => ∃ j < n i, x = (f i)^[j] (s i)) fun p => f p.1 p.2.1)
    (small : Small Γ σ fun i x => ∃ j ≤ n i, x = (f i)^[j] (s i)) : Poly Γ fun i => (f i)^[n i] (s i) := by
  have length_eq {i} {u v : List Unit} (split : List.replicate (n i) () = u ++ v) : n i = u.length + v.length := by
    simpa using congrArg List.length split
  refine (foldl (f := fun i x _ => f i x) hn.un_units hs
    (hf.feed Ctx.Le.refl.ext (var.fst.resize_small small.weaken fun p => ?_) fun p => ?_)
    (small.mono fun i x ⟨u, v, split, state⟩ => ?_)).congr fun _ => by simp [List.foldl_const]
  on_goal 3 => exact ⟨u.length, by simp [length_eq split], List.foldl_const .. ▸ state⟩
  all_goals
    obtain ⟨u, v, split, state⟩ := p.2.2
    exact ⟨u.length, by simp [length_eq split], List.foldl_const .. ▸ state⟩

/-- A sequence of states, each computed from its number (in unary) and the state before. -/
theorem seq (S : ∀ i, ℕ → σ i) (f : ∀ i, ℕ → σ i → σ i) (hn : PolyU Γ n) (hs : Poly Γ fun i => S i 0)
    (hS : ∀ i, ∀ j < n i, S i (j + 1) = f i j (S i j))
    (hf : Poly (Γ.ext (fun i => UnaryNumber × σ i) fun i p => p.1.n < n i ∧ p.2 = S i p.1.n) fun p =>
      f p.1 p.2.1.1.n p.2.1.2) (small : Small Γ σ fun i x => ∃ j ≤ n i, x = S i j) : Poly Γ fun i => S i (n i) := by
  let step i (p : UnaryNumber × σ i) : UnaryNumber × σ i := (⟨p.1.n + 1⟩, f i p.1.n p.2)
  have state i j (hj : j ≤ n i) : (step i)^[j] (⟨0⟩, S i 0) = (⟨j⟩, S i j) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih (by omega), hS i j hj]
  have numbered : Poly Γ fun i => (step i)^[n i] (⟨0⟩, S i 0) := by
    refine iterate hn (by poly) (mk var.fst.un_succ (extMono₂ (f := fun i (u : UnaryNumber) => f i u.n) hf ?_))
      (((Small.un hn.bd).prod small).mono ?_)
    · rintro i _ ⟨j, hj, rfl⟩
      rw [state i j hj.le]
      exact ⟨hj, rfl⟩
    · rintro i _ ⟨j, hj, rfl⟩
      rw [state i j hj]
      exact ⟨hj, j, hj, rfl⟩
  exact (numbered.snd.congr fun i => by rw [state i _ le_rfl]).resize_small small fun _ => ⟨_, le_rfl, rfl⟩

section
variable {f : ∀ i, σ i → σ i}

/-- An iteration with an invariant of the number of steps done and the state. -/
theorem iterate_inv (I : ∀ i, ℕ → σ i → Prop) (hn : PolyU Γ n) (hs : Poly Γ s)
    (h₀ : ∀ i, I i 0 (s i)) (hI : ∀ i, ∀ j < n i, ∀ x, I i j x → I i (j + 1) (f i x))
    (small : Small Γ σ fun i x => ∃ j ≤ n i, I i j x)
    (hf : Poly (Γ.ext σ fun i x => ∃ j < n i, I i j x) fun p => f p.1 p.2.1) : Poly Γ fun i => (f i)^[n i] (s i) := by
  have inv i j (hj : j ≤ n i) : I i j ((f i)^[j] (s i)) := by
    induction j with
    | zero => exact h₀ i
    | succ j ih => exact Function.iterate_succ_apply' .. ▸ hI i j hj _ (ih (by omega))
  refine iterate hn hs (hf.extMono ?_) (small.mono ?_)
  · exact fun i x ⟨j, hj, state⟩ => ⟨j, hj, state ▸ inv i j hj.le⟩
  · exact fun i x ⟨j, hj, state⟩ => ⟨j, hj, state ▸ inv i j hj⟩

/-- An iteration whose state grows by at most `m i` in each step. -/
theorem iterate_add (hn : PolyU Γ n) (hs : Poly Γ s)
    (hf : Poly (Γ.ext σ fun _ _ => True) fun p => f p.1 p.2.1) (hm : PBd Γ m)
    (h : ∀ i x, QL.leafCount (f i x) ≤ QL.leafCount x + m i) : Poly Γ fun i => (f i)^[n i] (s i) :=
  iterate hn hs (hf.extMono fun _ _ _ => trivial) (.iterate_add hn.bd hs hm h)

/-- An iteration up to the first state that passes a test; the number of steps need not be computed. -/
theorem iterate_first {s' : ∀ i, σ i} (T : ∀ i, σ i → Prop) (hn : PBd Γ n) (hs : Poly Γ s)
    (h : ∀ i, ∃ j ≤ n i, T i ((f i)^[j] (s i)))
    (h' : ∀ i, ∀ j ≤ n i, T i ((f i)^[j] (s i)) → (∀ k < j, ¬T i ((f i)^[k] (s i))) → (f i)^[j] (s i) = s' i)
    (hT : Poly (Γ.ext σ fun i x => ∃ j ≤ n i, x = (f i)^[j] (s i)) fun p => T p.1 p.2.1)
    (hf : Poly (Γ.ext σ fun i x => (∃ j ≤ n i, x = (f i)^[j] (s i)) ∧ ¬T i x) fun p => f p.1 p.2.1)
    (small : Small Γ σ fun i x => ∃ j ≤ n i, x = (f i)^[j] (s i)) : Poly Γ s' := by
  classical
  let first i := Nat.find (h i)
  have first_le i : first i ≤ n i := (Nat.find_spec (h i)).1
  have passes i : T i ((f i)^[first i] (s i)) := (Nat.find_spec (h i)).2
  have fails i j (hj : j < first i) : ¬T i ((f i)^[j] (s i)) := fun hT =>
    Nat.find_min (h i) hj ⟨hj.le.trans (first_le i), hT⟩
  refine loop (fun i x => if T i x then .inr x else .inl (f i x)) (fun i j => (f i)^[j] (s i)) (hn.of_le first_le) hs
    (fun i j hj => ⟨j, hj.trans (first_le i), rfl⟩) small (fun i j hj => ?_) (fun i => ?_) (hT.ite (by poly) (inl ?_))
  · rw [ite_eq_right (fails i j hj), Function.iterate_succ_apply']
  · rw [ite_eq_left (passes i), h' i _ (first_le i) (passes i) (fails i)]
  · exact hf.feed Ctx.Le.refl.ext⁺ var.weakenSub fun p => ⟨p.1.2.2, p.2⟩

/-- An iteration that stands still from the first state that passes the test, and has reached it after `n i` steps. -/
theorem iterate_rest {s' : ∀ i, σ i} (T : ∀ i, σ i → Prop) (hn : PBd Γ n) (hs : Poly Γ s)
    (last : ∀ i, (f i)^[n i] (s i) = s' i) (passes : ∀ i, T i (s' i)) (rest : ∀ i x, T i x → f i x = x)
    (hT : Poly (Γ.ext σ fun i x => ∃ j ≤ n i, x = (f i)^[j] (s i)) fun p => T p.1 p.2.1)
    (hf : Poly (Γ.ext σ fun i x => (∃ j ≤ n i, x = (f i)^[j] (s i)) ∧ ¬T i x) fun p => f p.1 p.2.1)
    (small : Small Γ σ fun i x => ∃ j ≤ n i, x = (f i)^[j] (s i)) : Poly Γ s' := by
  refine iterate_first T hn hs (fun i => ⟨_, le_rfl, last i ▸ passes i⟩) (fun i j hj early _ => ?_) hT hf small
  rw [← last i, ← Nat.sub_add_cancel hj, Function.iterate_add_apply, Function.iterate_fixed (rest i _ early)]

end

end Poly

end QL
