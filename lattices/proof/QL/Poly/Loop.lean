/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Given.Family

/-! # Loops in polynomial time -/

public section

namespace QL

open QL.BinaryTree

namespace Poly

variable {Γ : Ctx} {α β σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (σ i)] {a : ∀ i, α i}

/-- A loop: the states `S i j`, `j ≤ n i`, are small, and `b` leads from one to the next and then to `a i`. -/
theorem loop {I : ∀ i, σ i → Prop} (b : ∀ i, σ i → σ i ⊕ α i) (S : ∀ i, ℕ → σ i) {n : Γ.ι → ℕ} (hn : PBd Γ n)
    (h₀ : Poly Γ fun i => S i 0) (hI : ∀ i, ∀ j ≤ n i, I i (S i j)) (hs : Small Γ σ I)
    (hS : ∀ i, ∀ j < n i, b i (S i j) = .inl (S i (j + 1))) (he : ∀ i, b i (S i (n i)) = .inr (a i))
    (hb : Poly (Γ.ext σ I) fun p => b p.1 p.2.1) : Poly Γ a := by
  obtain ⟨_, _, start_time, start⟩ := Computes.inp.cons h₀.1
  obtain ⟨c, _, step_time, step⟩ := hb.1
  obtain ⟨t, ht, step_le⟩ := step_time.of_ext hs
  obtain ⟨_, size, size_le⟩ := hb.2.of_ext hs
  let body := comp (pair .id c) (pair (comp .snd .fst) (pair (comp .fst .fst) (comp .snd .snd)))
  have round i j (hj : j ≤ n i) : Eval body (Γ.inp i ⫶ QL.enc (S i j))
      ((QL.enc (b i (S i j))).hd ⫶ Γ.inp i ⫶ (QL.enc (b i (S i j))).tl) (t i + 20) :=
    ((Eval.id.pair ((step ⟨i, _, hI i j hj⟩).mono (step_le ..))).comp
      (.pair (.comp .snd .fst) (.pair (.comp .fst .fst) (.comp .snd .snd)))).mono (by omega)
  have run i : Eval (.loop body) (Γ.inp i ⫶ QL.enc (S i 0)) (Γ.inp i ⫶ QL.enc (a i)) ((n i + 1) * (t i + 20 + 3)) :=
    .loop (S := fun j => Γ.inp i ⫶ QL.enc (S i j)) (a := .nil) (b := .nil)
      (fun j hj => by simpa only [hS i j hj] using! round i j hj.le) (by simpa only [he i] using! round i _ le_rfl)
  have run_time := (hn.add (.const 1)).mul ((ht.add (.const 20)).add (.const 3))
  refine ⟨⟨_, _, (start_time.add ((run_time.add (.const 1)).add (.const 1))).add (.const 1),
    fun i => (start i).comp ((run i).comp .snd)⟩, size.of_le fun i => ?_⟩
  have last : QL.leafCount (b i (S i (n i))) ≤ _ := size_le i _ (hI i _ le_rfl)
  exact (Nat.le_add_left ..).trans (he i ▸ last :)

theorem foldl_of_length {l : ∀ i, List (β i)} {s : ∀ i, σ i} {f : ∀ i, σ i → β i → σ i} (hl : Poly Γ l)
    (hn : PBd Γ fun i => (l i).length) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun i => σ i × β i) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ p.1 = u.foldl (f i) (s i))
      fun p => f p.1 p.2.1.1 p.2.1.2)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ x = u.foldl (f i) (s i)) :
    Poly Γ fun i => (l i).foldl (f i) (s i) := by
  obtain ⟨m, hm, small⟩ := small
  refine resize ?_ (hm.of_le fun i => small i _ ⟨_, [], by simp, rfl⟩)
  refine loop (σ := fun i => List (β i) × σ i) (I := fun i p => ∃ u, l i = u ++ p.1 ∧ p.2 = u.foldl (f i) (s i))
    (fun i p => p.1.casesOn (.inr p.2) fun y r => .inl (r, f i p.2 y))
    (fun i j => ((l i).drop j, ((l i).take j).foldl (f i) (s i))) hn (hl.mk hs)
      (fun i j _ => ⟨_, (List.take_append_drop ..).symm, rfl⟩)
    ⟨_, hl.leafCount.add hm, fun i p ⟨u, e, e'⟩ => ?_⟩ (fun i j hj => ?_) (fun i => by simp)
    (listCases (fst var) (inr (snd var.weakenSub)) (inl (mk (snd var) ?_)))
  · have := leafCount_append u p.1
    have := (enc u).size_pos
    exact Nat.add_le_add (by rw [e]; unfold QL.leafCount at *; omega) (small i _ ⟨u, _, e, e'⟩)
  · rw [List.drop_eq_getElem_cons hj, List.take_succ_eq_append_getElem hj, List.foldl_append]; rfl
  · refine hf.feed₂ Ctx.Le.refl.ext.ext ((snd var.weaken).resize (hm.weaken.weaken.of_le fun p => ?_))
      ((fst var).resize (hl.leafCount.weaken.weaken.of_le fun p => ?_)) fun p => ?_ <;> obtain ⟨u, e, e'⟩ := p.1.2.2
    exacts [small _ _ ⟨u, _, e, e'⟩, leafCount_le_of_mem (by simp [e, p.2.2]), ⟨u, _, p.2.2 ▸ e, e'⟩]

theorem foldl {l : ∀ i, List (β i)} {s : ∀ i, σ i} {f : ∀ i, σ i → β i → σ i} (hl : Poly Γ l) (hs : Poly Γ s)
    (hf : Poly (Γ.ext (fun i => σ i × β i) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ p.1 = u.foldl (f i) (s i))
      fun p => f p.1 p.2.1.1 p.2.1.2)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ x = u.foldl (f i) (s i)) :
    Poly Γ fun i => (l i).foldl (f i) (s i) :=
  foldl_of_length hl (hl.leafCount.of_le fun _ => (length_lt_leafCount _).le) hs hf small

/-- A fold whose time is the sum of the times for the members. -/
theorem foldl_sum {l : ∀ i, List (β i)} {s : ∀ i, σ i} {I : ∀ i, σ i → Prop} {f : ∀ i, σ i → β i → σ i}
    (hl : Poly Γ l) (hs : Poly Γ s) (small : Small Γ σ I)
    (inv : ∀ i u v, l i = u ++ v → I i (u.foldl (f i) (s i)))
    (hf : Poly ((Γ.ext β fun i y => y ∈ l i).ext (fun p => σ p.1) fun p => I p.1) fun p => f p.1.1 p.2.1 p.1.2.1) :
    Poly Γ fun i => (l i).foldl (f i) (s i) := by
  classical
  obtain ⟨_, _, start_time, start⟩ := Computes.inp.cons (hl.mk hs).1
  obtain ⟨c, _, step_time, step⟩ := hf.1
  obtain ⟨m, hm, step_le⟩ := step_time.of_ext small.weaken
  let cost i (y : β i) := (if h : y ∈ l i then m ⟨i, y, h⟩ else 0) + 63
  have hcost : PBd (Γ.ext β fun i y => y ∈ l i) fun p => cost p.1 p.2.1 :=
    (hm.add (.const 63)).of_le fun p => by simp only [cost, p.2.2, dite_true, le_refl]
  let view := pair (comp .snd .fst) .id
  let stop := pair (quote (.nil ⫶ .nil)) (comp .snd .snd)
  let argument := pair (pair .fst (comp .snd (comp .fst .fst))) (comp .snd .snd)
  let advance := pair (quote .nil) (pair .fst (pair (comp .snd (comp .fst .snd)) (comp argument c)))
  have run_view {x v t} : Eval view (x ⫶ v ⫶ t) (v ⫶ x ⫶ v ⫶ t) 7 := (Eval.snd.comp .fst).pair .id
  have run_stop {x v t} : Eval stop (x ⫶ v ⫶ t) ((.nil ⫶ .nil) ⫶ t) 7 := Eval.quote.pair (.comp .snd .snd)
  have run_argument {x y v t} : Eval argument (x ⫶ (y ⫶ v) ⫶ t) ((x ⫶ y) ⫶ t) 15 :=
    (Eval.fst.pair (.comp .snd (.comp .fst .fst))).pair (.comp .snd .snd)
  have run_advance {x y v t t' k} (h : Eval c ((x ⫶ y) ⫶ t) t' k) :
      Eval advance (x ⫶ (y ⫶ v) ⫶ t) (.nil ⫶ x ⫶ v ⫶ t') (k + 32) :=
    (Eval.quote.pair (.pair .fst (.pair (.comp .snd (.comp .fst .snd)) (run_argument.comp h)))).mono (by omega)
  have run i (v : List (β i)) : ∀ u, l i = u ++ v →
      Eval (.loop (comp view (.cond stop advance))) (Γ.inp i ⫶ QL.enc v ⫶ QL.enc (u.foldl (f i) (s i)))
        (QL.enc ((l i).foldl (f i) (s i))) ((v.map (cost i)).sum + 63) := by
    induction v with
    | nil =>
      intro u split
      rw [split, List.append_nil]
      exact (run_view.comp (.cond_nil run_stop)).loop_stop.mono (by simp)
    | cons y v ih =>
      intro u split
      have hy : y ∈ l i := by simp [split]
      have this_step := (step ⟨⟨i, y, hy⟩, _, inv i u _ split⟩).mono (step_le ..)
      have later_steps := ih (u ++ [y]) (by simp [split])
      rw [List.foldl_append] at later_steps
      refine ((run_view.comp (.cond_cons (run_advance this_step))).loop_go later_steps).mono ?_
      simp only [List.map_cons, List.sum_cons, cost, hy, dite_true]
      omega
  exact ⟨⟨_, _, (start_time.add ((hcost.sum_mem hl.leafCount).add (.const 63))).add (.const 1),
    fun i => (start i).comp (run i _ [] rfl)⟩, small.leafCount_le fun i => inv i _ [] (by simp)⟩

end Poly

end QL
