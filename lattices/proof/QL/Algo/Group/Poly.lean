/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Group.Chain
public import QL.Run.Texts.Course
public import QL.Data.Algebra.Group
import QL.Data.Sizes.Rules

/-! # Groups of permutations: the methods take polynomial time -/

public section

namespace QL

namespace PermGroup

open Equiv Sims

open scoped Pointwise in
/-- The action on finite sets. -/
instance {ι : Type} {G X : ι → Type} [∀ i, Enc (G i)] [∀ i, Enc (X i)] [∀ i, Enc.Injective (X i)]
    [∀ i, DecidableEq (X i)] [∀ i, SMul (G i) (X i)] [PSMul G X] : PSMul G fun i => Finset (X i) :=
  have h := Poly.famVar (β := fun i => G i × Finset (X i))
  ⟨h.snd.finset_smul (h.fst.weaken.group_smul .var)⟩

theorem Acts.of_all {J : Type} {I : List J} (all : ∀ x, x ∈ I) (K : Subgroup (Perm J)) : Acts K I :=
  ⟨fun _ _ _ _ => all _, fun _ _ h => Equiv.ext fun x => h x (all x)⟩

theorem acts_perm {J : Type} [Enumeration J] (K : Subgroup (Perm J)) : Acts K (Enumeration.list : List J) :=
  .of_all Enumeration.complete K

variable {Γ : Ctx} {X Y : Γ.ι → Type} [∀ i, Enc (X i)] [∀ i, Enc (Y i)] {Ω : ∀ i, List (X i)} {N : Γ.ι → ℕ}
  {y : ∀ i, Y i}

derive_poly union

/-! ## Permutations of `J`; `X` and `Y` are sets on which they act -/

variable {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
  {S : ∀ i, List (Perm (J i))} {g g' : ∀ i, Perm (J i)} (hJ : PolyEnum Γ J) (hS : Poly Γ S)
include hJ

omit [∀ i, Enc.Injective (J i)] in
/-- A permutation is as long as the list of the points, wherever it comes from. -/
theorem poly_perm (hg : Poly Γ g) : Poly Γ g := hg.resize_small (.perm hJ) fun _ => trivial

@[poly high] theorem poly_perm_mul (hg : Poly Γ g) (hg' : Poly Γ g') : Poly Γ fun i => g i * g' i :=
  poly_perm hJ (by poly)

@[poly high] theorem poly_perm_inv (hg : Poly Γ g) : Poly Γ fun i => (g i)⁻¹ := poly_perm hJ (poly_perm hJ hg).group_inv

omit [∀ i, Enc.Injective (J i)] in
@[poly high] theorem poly_perm_smul [∀ i, SMul (Perm (J i)) (Y i)] [PSMul (fun i => Perm (J i)) Y] (hg : Poly Γ g)
    (hy : Poly Γ y) : Poly Γ fun i => g i • y i := (poly_perm hJ hg).group_smul hy

include hS

/-! ## The algorithm of Schreier and Sims -/

section
variable {Z : Γ.ι → Interface} [∀ i, InterfaceCode (Z i)] {ans : ∀ i, AllowedAnswers (Z i)} {ok w} {n : Γ.ι → ℕ}

section
variable {L : ∀ i, ℕ → Subgroup (Perm (J i))}
  (hL : Poly (Γ.all fun i => ℕ × Perm (J i)) fun p => p.2.1.2 ∈ L p.1 p.2.1.1)
omit hS
include hL

open Classical in
private theorem course_filter {C : ∀ i, List (List (Perm (J i)))} {g : ∀ i, Perm (J i)} (hC : Poly Γ C)
    (hg : Poly Γ g) :
    Course Γ ans ok w (fun i => Text.filter (L i) (C i) (g i)) (fun i => sift (L i) (C i) 0 (g i)) n := by
  refine .loop (a := fun i => (0, g i)) (v := fun i s => (C i)[s.1]?.elim (.inr (s.1, 1)) fun c =>
      (c.find? fun h => h⁻¹ * s.2 ∈ L i s.1).elim (.inr s) fun h => .inl (s.1 + 1, h⁻¹ * s.2))
    (fun i s => sift (L i) ((C i).drop s.1) s.1 s.2) (fun i s => s.1 ≤ (C i).length) (fun i s => (C i).length - s.1)
    (by poly) (((Small.nat_le hC.list_length).prod (.perm hJ)).mono fun _ _ h => ⟨h, trivial⟩) (.length hC)
    (fun _ => Nat.zero_le _) (fun i s s' _ e => ?_) (fun i s _ => ?_) ?_
  · rcases level : (C i)[s.1]? with _ | c <;> rw [level] at e
    · cases e
    have inside := (List.getElem?_eq_some_iff.1 level).1
    rw [Option.elim_some] at e
    rcases found : c.find? fun h => h⁻¹ * s.2 ∈ L i s.1 with _ | h <;> rw [found] at e <;> cases e
    exact ⟨inside, by omega⟩
  · rcases level : (C i)[s.1]? with _ | c
    · rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 level)]
      rfl
    · obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 level
      rw [List.drop_eq_getElem_cons inside, sift, Option.elim_some]
      cases List.find? .. <;> rfl
  · enter s hs inside
    refine .option_elim (by poly) (.pure (by poly)) ?_
    enter c hc level
    refine .step_share (hc.list_find? ?_) ?_
    · have level : Poly (Γ.ext _ fun i h => h ∈ c i) fun p => ((s p.1).1, p.2.1⁻¹ * (s p.1).2) := by poly
      exact (hL.feed (f := fun i (x : ℕ × Perm (J i)) => x.2 ∈ L i x.1) Ctx.Le.refl.ext level fun _ => trivial).decide
    keep found
    refine .option_elim found (.pure (by poly)) ?_
    enter h hh known
    exact .last (.step (by poly)) fun rest => .pure (by poly)

open Classical in
theorem course_table {d : Γ.ι → ℕ} {A : ∀ i, List (Perm (J i))} (hd : PolyU Γ d) (hA : Poly Γ A)
    (few : PBd Γ fun i => room (d i) (L i) (gen (A i))) (ends : ∀ i, term (d i) (L i) (gen (A i)) = ⊥) :
    Course Γ ans ok w (fun i => Text.schreierSims (L i) (d i) (A i)) (fun i => table (L i) (d i) (A i)) n := by
  have finite i : Finite (J i) := by classical exact (Fintype.ofList _ Enumeration.complete).finite
  let T i := room (d i) (L i) (gen (A i))
  let most i := weight (T i) (.replicate (d i) [1], A i)
  have bound : PBd Γ most := ((few.mul (((PBd.const 2).mul few).add (.const 1))).add (.length hA)).of_le fun i =>
    Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
  have perms := Small.perm hJ
  refine .loop (a := fun i => (.replicate (d i) [1], A i)) (v := fun i => round (L i)) (fun i => run (L i) (T i))
    (fun i s => Reached (L i) (d i) (A i) s ∧ weight (T i) s ≤ most i) (fun i => weight (T i)) (by poly) ?small bound
    (fun i => ⟨.start (ends i), le_rfl⟩)
    (fun i s s' h e => have ⟨next, lt⟩ := h.1.more e; ⟨⟨next, lt.le.trans h.2⟩, lt⟩) (fun i s h => h.1.run_eq) ?round
  case small =>
    refine (((perms.list few).list hd.bd).prod (perms.list bound)).mono fun i s ⟨h, le⟩ =>
      ⟨⟨h.length.le, fun c hc => ⟨?_, fun _ _ => trivial⟩⟩, (Nat.le_add_left ..).trans le, fun _ _ => trivial⟩
    exact (List.sublist_flatten_of_mem hc).length_le.trans (h.length ▸ h.sound.length_le)
  case round =>
    enter s hs reached
    refine .step_share hs ?_
    keep hs
    refine .option_elim (by poly) (.pure (by poly)) ?_
    enter g hg first
    refine .first (course_filter hJ hL hs.fst hg) ?_
    keep p
    refine .ite (by poly) (.pure (by poly)) ?_
    enter new
    let found i := sift (L i) (s i).1 0 (g i)
    refine .step_share ((hs.fst.list_mapIdx (f := fun i j c => if (found i).1 = j then c ++ [(found i).2] else c)
      (by poly)).congr fun _ => List.ext_getElem (by simp) (by simp [List.getElem_modify, found])) ?_
    keep added
    exact .last (.step (by poly)) fun rest => .pure (by poly)

end

variable [∀ i, MulAction (Perm (J i)) (X i)] [∀ i, Enc.Injective (X i)] [PSMul (fun i => Perm (J i)) X]

omit hS [∀ i, Enc.Injective (J i)] in
private theorem poly_stabilizers {x : ∀ i, List (X i)} (hx : Poly Γ x) :
    Poly (Γ.all fun i => ℕ × Perm (J i)) fun p => p.2.1.2 ∈ stabilizers (x p.1) p.2.1.1 := by
  classical
  have test : Poly (Γ.all fun i => ℕ × Perm (J i))
      fun p => ((x p.1)[p.2.1.1]?.elim true fun a => decide (p.2.1.2 • a = a)) = true := by poly
  exact test.congr fun p => by cases e : (x p.1)[p.2.1.1]? <;> simp [stabilizers, e]

omit hS in
@[poly] theorem poly_compose [∀ i, DecidableEq (X i)] {C : ∀ i, List (List (Perm (J i)))}
    {f : ∀ i, List (X i × X i)} (hC : Poly Γ C) (hf : Poly Γ f) : Poly Γ fun i => compose (C i) (f i) :=
  .foldl (by poly) (Poly.perm_one hJ).some (by poly) ((Small.perm hJ).option.mono fun _ _ _ _ _ => trivial)

variable (hΩ : Poly Γ Ω)
include hΩ

/-- The chain of stabilizers of points with short orbits. -/
theorem course_chain (faithful : ∀ i, ∀ g ∈ gen (S i), (∀ x ∈ Ω i, g • x = x) → g = 1) (hN : PBd Γ N)
    (short : ∀ i, ∀ x ∈ Ω i, (MulAction.orbit (gen (S i)) x).encard ≤ N i) : Course Γ ans ok w
      (fun i => Text.schreierSims (stabilizers (Ω i)) (Ω i).length (S i)) (fun i => chain (Ω i) (S i)) n :=
  course_table hJ (poly_stabilizers hJ hΩ) hΩ.un_length hS
    (((PBd.length hΩ).mul hN).of_le fun i => Sims.room_le (short i)) fun i => term_eq_bot (faithful i)

/-- [HBD17, Exercise 2.1 (b)]: the time is polynomial in the index. -/
theorem course_prepend {H : ∀ i, Subgroup (Perm (J i))} (acts : ∀ i, Acts (gen (S i)) (Ω i))
    (hH : Poly (Γ.all fun i => Perm (J i)) fun p => p.2.1 ∈ H p.1) (few : PBd Γ fun i => (H i).relIndex (gen (S i))) :
    Course Γ ans ok w (fun i => Text.schreierSims (prepend (H i) (stabilizers (Ω i))) ((Ω i).length + 1) (S i))
      (fun i => table (prepend (H i) (stabilizers (Ω i))) ((Ω i).length + 1) (S i)) n := by
  let L i := stabilizers (G := Perm (J i)) (Ω i)
  have first : Poly (Γ.all fun i => ℕ × Perm (J i)) fun p => p.2.1.2 ∈ H p.1 := by poly
  have later := (poly_stabilizers hJ hΩ).feed (f := fun i (x : ℕ × Perm (J i)) => x.2 ∈ L i x.1)
    (x := fun p : (Γ.all fun i => ℕ × Perm (J i)).ι => (p.2.1.1 - 1, p.2.1.2)) Ctx.Le.refl.ext
      (by poly) fun _ => trivial
  have test : Poly (Γ.all fun i => ℕ × Perm (J i))
      fun p => if p.2.1.1 = 0 then p.2.1.2 ∈ H p.1 else p.2.1.2 ∈ L p.1 (p.2.1.1 - 1) := by poly
  exact course_table (L := fun i => prepend (H i) (L i)) hJ (test.congr fun ⟨_, (j, _), _⟩ => by cases j <;> rfl)
    hΩ.un_length.un_succ hS ((few.add ((PBd.length hΩ).pow 2)).of_le fun i =>
      Nat.add_le_add_left ((acts i).mono inf_le_left).room_le _)
    fun i => term_eq_bot ((acts i).mono inf_le_left).faithful

end

end PermGroup

end QL
