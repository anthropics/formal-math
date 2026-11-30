/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Index.Equiv
public import QL.Comb.List.Choices
public import QL.Comb.List.Sublists

/-! # Polynomial time: all functions between index types, all sublists -/

public section

namespace QL

variable {Γ : Ctx} {J α : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc (α i)] {n : Γ.ι → ℕ}

namespace PolyEnum

variable [∀ i, Enc.Injective (J i)] {L : ∀ i, J i → Type} [∀ i j, Enumeration (L i j)] [∀ i j, Enc (L i j)]
  {P : ∀ i, (∀ j, L i j) → Prop} {d : ∀ i j, L i j}

open Classical Poly in
/-- The values are chosen index by index; after each index only the functions with `P` are kept. -/
private theorem filter_pi (hL : PolyEnum (Γ.all J) fun p => L p.1 p.2.1) (hd : Poly Γ d)
    (hP : Poly (Γ.all fun i => ∀ j, L i j) fun p => P p.1 p.2.1)
    (closed : ∀ i f, P i f → ∀ u, u <+: Enumeration.list → P i fun j => if j ∈ u then f j else d i j)
    (h : PBd Γ fun i => Nat.card {f // P i f}) :
    Poly Γ fun i => (Enumeration.list : List (∀ j, L i j)).filter (P i) := by
  have hJ : PolyEnum Γ J := hd.enum_of_fun
  have few : Small Γ (fun i => List (∀ j, L i j)) fun i S => S.Nodup ∧ ∀ g ∈ S, P i g := by
    refine ((Small.dpi hJ (.mem (hJ.sigma hL))).list h).mono fun i S ⟨nodup, pass⟩ =>
      ⟨?_, fun _ _ _ => Enumeration.complete _⟩
    have : Finite (∀ j, L i j) := (Fintype.ofList _ Enumeration.complete).finite
    simpa using Nat.card_le_card_of_injective (fun k : Fin S.length => (⟨S.get k, pass _ (S.get_mem k)⟩ : {f // P i f}))
      fun k k' e => List.nodup_iff_injective_get.1 nodup (congrArg Subtype.val e)
  refine (foldl_inv (f := fun i => piStep (P i)) (s := fun i => [d i].filter (P i))
    (fun i u S => S.Nodup ∧ ∀ g ∈ S, P i g ∧ ∀ j ∉ u, g j = d i j) hJ (by poly) (fun i => ?_)
    (fun i u j v S split ⟨nodup, members⟩ => ?_) (few.mono fun i S ⟨_, _, nodup, members⟩ => ?_)
    (by poly [piStep])).congr fun i => ?_
  · exact ⟨(List.nodup_singleton _).filter _, by simp +contextual⟩
  · have new : j ∉ u := fun hj => (List.nodup_append.1 (split ▸ Enumeration.nodup)).2.2 j hj j (by simp) rfl
    refine ⟨nodup_piStep _ nodup fun g hg => (members g hg).2 j new, fun g' hg' => ?_⟩
    obtain ⟨changed, pass⟩ := List.mem_filter.1 hg'
    obtain ⟨g, hg, b, -, rfl⟩ : ∃ g ∈ S, ∃ b ∈ Enumeration.list, Function.update g j b = g' := by simpa using changed
    refine ⟨of_decide_eq_true pass, fun k hk => ?_⟩
    rw [List.mem_append, List.mem_singleton, not_or] at hk
    rw [Function.update_of_ne hk.2, (members g hg).2 k hk.1]
  · exact ⟨nodup, fun g hg => (members g hg).1⟩
  · rw [foldl_piStep _ Enumeration.nodup (by simpa using fun f hf => closed i f hf)]
    simp [piChanges]
    rfl

/-- If every `L i j` has a first element, these make up the function to start from; else there is no function. -/
@[poly] theorem pi (hJ : PolyEnum Γ J) (hL : PolyEnum (Γ.all J) fun p => L p.1 p.2.1)
    (h : PBd Γ fun i => Nat.card (∀ j, L i j)) : PolyEnum Γ fun i => ∀ j, L i j := by
  classical
  let R i := ∀ j, (Enumeration.list : List (L i j)) ≠ []
  have values : PolyEnum ((Γ.sub R).all fun p => J p.1) fun p => L p.1.1 p.2.1 := by poly
  have inhabited : PolyEnum (Γ.sub R) fun p => ∀ j, L p.1 j := by
    refine (filter_pi (Γ := Γ.sub R) (P := fun _ _ => True) (d := fun p j => Enumeration.list.head (p.2 j)) values
      (.lam hJ.weakenSub values.list_head) (.const _) (by simp) (h.weakenSub.of_le (by simp))).congr ?_
    simp
  refine (Poly.ite (R := R) (b := fun _ => Enumeration.list) (b' := fun _ => []) (.forall_enum hJ hL.list_eq_nil.not)
    inhabited .nil).congr fun i => ?_
  refine ite_eq_left_iff.2 fun empty => (List.eq_nil_iff_forall_not_mem.2 fun f _ => empty fun j => ?_).symm
  exact List.ne_nil_of_mem (Enumeration.complete (f j))

end PolyEnum

theorem Poly.filter_sublists' {l : ∀ i, List (α i)} (hl : Poly Γ l) (hn : Poly Γ n)
    (h : PBd Γ fun i => ((l i).sublists'.filter (·.length ≤ n i)).length) :
    Poly Γ fun i => (l i).sublists'.filter (·.length ≤ n i) := by
  let step i (a : α i) (T : List (List (α i))) := T ++ (T.map (a :: ·)).filter (·.length ≤ n i)
  have fold i (v : List (α i)) : v.foldr (step i) [[]] = v.sublists'.filter (·.length ≤ n i) := by
    induction v with
    | nil => simp
    | cons a v ih => rw [List.foldr_cons, ih, List.filter_sublists'_cons]
  refine (foldr hl (by poly) (by unfold step; poly) (((Small.sublist hl).list h).mono ?_)).congr fun i => fold i _
  rintro i _ ⟨u, v, split, rfl⟩
  rw [fold, split]
  refine ⟨((List.sublist_append_right u v).sublists'.filter _).length_le, fun w hw => ?_⟩
  exact (List.mem_sublists'.1 (List.mem_of_mem_filter hw)).trans (List.sublist_append_right ..)

end QL
