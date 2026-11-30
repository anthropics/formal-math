/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Rules.Texts
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
public import QL.Run.Long.Rules.Cases
public import QL.Run.Long.Paced.Loops
import QL.Comb.List.Fold
import QL.Comb.List.Basic

/-! # Long lists: one pass

Where a rule has a body, its cost `c i x` depends on the member `x`. -/

public section

namespace QL.Lng

open Tape

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T n : Γ.ι → ℕ} {α β γ σ : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (β i)] [∀ i, Enc (γ i)] [∀ i, Enc (σ i)] {P : ∀ i, α i → Prop}
  {l : ∀ i, List (α i)} {l' : ∀ i, List (β i)}

theorem fit_length (h : Lng Γ V T M l) : Fit Γ (fun i => T i) fun i => (l i).length :=
  h.size.of_le fun _ => (length_lt_leafCount _).le

theorem log2_length (h : Lng Γ V T M l) (lg : PBd Γ fun i => (T i).log2) : PBd Γ fun i => (l i).length.log2 :=
  h.fit_length.log2 lg

theorem fitM_length (h : Lng Γ V T M l) : Fit Γ M fun i => (l i).length :=
  h.sizeM.of_le fun _ => (length_lt_leafCount _).le

/-- A hidden object that is short is handed to the small machine. -/
theorem unhide {c : ∀ i, α i → ℕ} {f : ∀ i, α i → β i} (small : Small Γ α P)
    (hf : Lng (Γ.ext α P) (fun p => V p.1) (fun p => c p.1 p.2.1) (fun p => M p.1) fun p => f p.1 p.2.1) :
    Lng (Γ.hid α P) (fun p => enc p.2.1.val :: V p.1) (fun p => c p.1 p.2.1.val) (fun p => M p.1)
      fun p => f p.1 p.2.1.val :=
  Big.unhide (S := fun _ => noInterface) (ans := fun _ => ⊤) (f := fun i x => .charge (c i x) (f i x)) small hf

/-! ## One pass -/

/-- ONE PASS over a list: `S i u` is the state and `O i u` the output after the members `u`. -/
theorem pass {S : ∀ i, List (α i) → σ i} {O : ∀ i, List (α i) → List (γ i)} (o : ∀ i, List (α i) → α i → List (γ i))
    (c : ∀ i, List (α i) → α i → ℕ) (hl : Lng Γ V T M l) (hs : Lng Γ V T M fun i => S i []) (h₀ : ∀ i, O i [] = [])
    (hO : ∀ i u x, u ++ [x] <+: l i → O i (u ++ [x]) = O i u ++ o i u x)
    (hf : Lng (Γ.hid (fun i => List (α i) × α i) fun i x => x.1 ++ [x.2] <+: l i)
      (fun p => enc p.2.1.val.2 :: enc (S p.1 p.2.1.val.1) :: V p.1) (fun p => c p.1 p.2.1.val.1 p.2.1.val.2)
      (fun p => M p.1) fun p => (S p.1 (p.2.1.val.1 ++ [p.2.1.val.2]), o p.1 p.2.1.val.1 p.2.1.val.2))
    (hT : Fit Γ (fun i => T i) fun i => ((l i).mapIdx fun j x => c i ((l i).take j) x).sum)
    (hM : Fit Γ M fun i => leafCount (O i (l i))) : Lng Γ V T M fun i => (O i (l i), S i (l i)) := by
  let Member i := As fun p : List (α i) × α i => enc p.2
  let members i : List (Member i) := (l i).zipIdx.map fun p => ⟨(l i).take p.2, p.1⟩
  let I i (u : List (Member i)) (p : σ i × List (γ i)) := p = (S i ((l i).take u.length), O i ((l i).take u.length))
  let round i (x : Member i) (_ : σ i) : Alg noInterface ((σ i × List (γ i)) ⊕ Unit) :=
    .pure (.inl (S i (x.val.1 ++ [x.val.2]), o i x.val.1 x.val.2))
  have place {i} {u v : List (Member i)} {x : Member i} (e : members i = u ++ x :: v) :
      x.val.1 = (l i).take u.length ∧ x.val.1 ++ [x.val.2] = (l i).take (u.length + 1) := by
    have found : (members i)[u.length]? = .some x := by simp [e]
    simp only [members, List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Option.map_eq_some_iff] at found
    obtain ⟨y, hy, rfl⟩ := found
    simp [List.take_add_one, hy]
  have next i u x v p (e : members i = u ++ x :: v) (h : I i u p) :
      I i (u ++ [x]) (S i (x.val.1 ++ [x.val.2]), p.2 ++ o i x.val.1 x.val.2) := by
    simp only [I, h, List.length_append, List.length_singleton, ← (place e).2, ← (place e).1]
    rw [hO i _ _ ((place e).2 ▸ List.take_prefix ..)]
  have grows i j (hj : j ≤ (l i).length) : O i ((l i).take j) <+: O i ((l i).take (l i).length) :=
    Nat.decreasingInduction (fun j hj ih => .trans ⟨_, by
      rw [← hO i _ (l i)[j] (by simp [List.take_prefix]), List.take_append_getElem]⟩ ih) List.prefix_rfl hj
  have body := (Paced.long (S := fun _ => noInterface) (ans := fun _ => ⊤) (hf.inl (β := fun _ => Unit))).le
    (Ctx.Le.refl.ext.hide
      (Δ := Γ.hid _ fun i (p : Member i × σ i) => ∃ u v w, members i = u ++ p.1 :: v ∧ I i u (p.2, w))
      (fun p => p.2.1.val.1.val) fun p => have ⟨_, _, _, e, _⟩ := p.2.2; (place e).2 ▸ List.take_prefix ..)
  have listed : Lng Γ V T M members :=
    hl.of_enc fun i => (congrArg enc (List.zipIdx_map_fst 0 _)).symm.trans (enc_map_congr fun _ _ => rfl)
  have room : FitAll Γ M _ fun i w => ∃ u x, u <+: members i ∧ I i u (x, w) := by
    refine .of_fit hM ?_
    rintro i _ ⟨u, _, ⟨v, e⟩, ⟨⟩⟩
    have short := congrArg List.length e
    simpa using leafCount_le_of_sublist (grows i u.length (by simp [members] at short; omega)).sublist
  have rounds := Paced.gatherUntil (ans := fun _ => ⊤) (f := round) I (fun i x => c i x.val.1 x.val.2)
    (by simp [I, h₀]) (by rintro i u x v p _ e h ⟨⟩; exact next i u x v p e h) listed hs
    (body.congrV fun p => have ⟨_, _, _, e, h⟩ := p.2.2
      congrArg (_ :: enc · :: _) ((congrArg _ (place e).1).trans (Prod.mk.inj h).1.symm))
    (hT.of_le fun i => by simp [members, List.mapIdx_eq_zipIdx_map, Function.comp_def]) room
  have whole := rounds.toLng_plain (a := fun i => .inl (S i (l i), O i (l i))) (fun i => ?result)
    fun _ => by rintro ⟨_ | _, _⟩ <;> simp [round, Alg.appUntil]
  case result =>
    refine (Alg.Sure.forEachUntil (P := fun _ => False) (I i) (by simp [I, h₀]) ?_).mono ?_
    · rintro u x v p e h _ ⟨_, ⟨⟩, rfl⟩
      exact next i u x v p e h
    · rintro (_ | _) h
      exacts [by simpa [I, members] using h, h.elim]
  have parts : Lng Γ V T M fun i => (S i (l i), O i (l i)) := whole.toVal.val_tl.of_enc fun _ => rfl
  exact parts.once fun parts => parts.snd.mk parts.fst

theorem flatMap {f : ∀ i, α i → List (β i)} (c : ∀ i, α i → ℕ) (hl : Lng Γ V T M l)
    (hf : Lng (Γ.hid α fun i x => x ∈ l i) (fun p => enc p.2.1.val :: V p.1) (fun p => c p.1 p.2.1.val) (fun p => M p.1)
      fun p => f p.1 p.2.1.val) (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum)
    (hM : Fit Γ M fun i => leafCount ((l i).flatMap (f i))) : Lng Γ V T M fun i => (l i).flatMap (f i) := by
  obtain ⟨K, hK, time⟩ := hf.size.of_hid
  have size i : leafCount ((l i).flatMap (f i)) ≤ K i * (((l i).map (c i)).sum + (l i).length) + 1 := by
    have each x (hx : x ∈ l i) : leafCount (f i x) ≤ K i * (c i x + 1) := by exact_mod_cast time ⟨i, ⟨x⟩, hx⟩
    refine (leafCount_flatten_le _).trans ?_
    rw [leafCount_list, List.map_map]
    exact Nat.succ_le_succ ((List.sum_le_sum each).trans_eq (by simp [List.sum_map_mul_left, List.sum_map_add]))
  have body := hf.le (Ctx.Le.refl.ext.hide (Δ := Γ.hid (fun i => List (α i) × α i) fun i x => x.1 ++ [x.2] <+: l i)
    (fun p => p.2.1.val.2) fun p => p.2.2.subset (by simp))
  exact (pass (S := fun _ _ => ()) (O := fun i u => u.flatMap (f i)) (fun i _ => f i) (fun i _ => c i) hl (const ())
    (fun _ => rfl) (by simp) ((const ()).mk (body.vars [0] 2)) (hT.of_le fun _ => by simp [List.mapIdx_const])
    hM).fst.refit (((hT.add hl.fit_length).mul hK).succ.of_le size) hM

theorem map {f : ∀ i, α i → β i} (c : ∀ i, α i → ℕ) (hl : Lng Γ V T M l)
    (hf : Lng (Γ.hid α fun i x => x ∈ l i) (fun p => enc p.2.1.val :: V p.1) (fun p => c p.1 p.2.1.val) (fun p => M p.1)
      fun p => f p.1 p.2.1.val) (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum)
    (hM : Fit Γ M fun i => leafCount ((l i).map (f i))) : Lng Γ V T M fun i => (l i).map (f i) :=
  (flatMap (f := fun i x => [f i x]) c hl (hf.cons nil) hT (hM.of_le fun _ => by rw [← List.map_eq_flatMap])).congr
    fun _ => List.map_eq_flatMap.symm

/-- The member of a long list that a rule has bound. -/
theorem mem {c : (Γ.hid α fun i x => x ∈ l i).ι → ℕ} (hl : Lng Γ V T M l) :
    Lng (Γ.hid α fun i x => x ∈ l i) (fun p => enc p.2.1.val :: V p.1) (fun p => leafCount p.2.1.val + c p)
    (fun p => M p.1)
      fun p => p.2.1.val :=
  var (.of_nat_le fun _ => by omega) (hl.sizeM.weaken.of_le fun p => leafCount_le_of_mem p.2.2)

private theorem fit_sum (c : ∀ i, α i → ℕ) (hl : Lng Γ V T M l)
    (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum) :
    Fit Γ (fun i => T i) fun i => ((l i).map fun x => leafCount x + c i x).sum :=
  (hl.size.add hT).of_le fun i => by rw [List.sum_map_add, leafCount_list]; omega

/-- Reading the member is free. -/
theorem flatMap_read {f : ∀ i, α i → List (β i)} (c : ∀ i, α i → ℕ) (hl : Lng Γ V T M l)
    (hf : Lng (Γ.hid α fun i x => x ∈ l i) (fun p => enc p.2.1.val :: V p.1)
      (fun p => leafCount p.2.1.val + c p.1 p.2.1.val) (fun p => M p.1) fun p => f p.1 p.2.1.val)
      (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum)
    (hM : Fit Γ M fun i => leafCount ((l i).flatMap (f i))) : Lng Γ V T M fun i => (l i).flatMap (f i) :=
  flatMap (fun i x => leafCount x + c i x) hl hf (fit_sum c hl hT) hM

@[inherit_doc flatMap_read]
theorem map_read {f : ∀ i, α i → β i} (c : ∀ i, α i → ℕ) (hl : Lng Γ V T M l)
    (hf : Lng (Γ.hid α fun i x => x ∈ l i) (fun p => enc p.2.1.val :: V p.1)
      (fun p => leafCount p.2.1.val + c p.1 p.2.1.val) (fun p => M p.1) fun p => f p.1 p.2.1.val)
      (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum)
    (hM : Fit Γ M fun i => leafCount ((l i).map (f i))) : Lng Γ V T M fun i => (l i).map (f i) :=
  map (fun i x => leafCount x + c i x) hl hf (fit_sum c hl hT) hM

/-- Each member is rewritten in linear time. -/
theorem map_linear {f : ∀ i, α i → β i} (hl : Lng Γ V T M l)
    (hf : Lng (Γ.hid α fun i x => x ∈ l i) (fun p => enc p.2.1.val :: V p.1) (fun p => leafCount p.2.1.val + 0)
      (fun p => M p.1) (fun p => p.2.1.val) →
      Lng (Γ.hid α fun i x => x ∈ l i) (fun p => enc p.2.1.val :: V p.1) (fun p => leafCount p.2.1.val + 0)
        (fun p => M p.1) fun p => f p.1 p.2.1.val) : Lng Γ V T M fun i => (l i).map (f i) := by
  have body := hf (hl.mem (c := fun _ => 0))
  obtain ⟨K, hK, time⟩ := body.size.of_hid
  refine map_read (fun _ _ => 0) hl body .sum_map_zero (((hl.sizeM.add hl.fitM_length).mul hK).succ.of_le fun i => ?_)
  have each x (hx : x ∈ l i) : leafCount (f i x) ≤ K i * (leafCount x + 1) := by exact_mod_cast time ⟨i, ⟨x⟩, hx⟩
  rw [leafCount_list, List.map_map, leafCount_list]
  refine Nat.succ_le_succ ((List.sum_le_sum each).trans ?_)
  simp [List.sum_map_mul_left, List.sum_map_add, Nat.mul_le_mul_left]

theorem map_fst {l : ∀ i, List (α i × β i)} (hl : Lng Γ V T M l) : Lng Γ V T M fun i => (l i).map Prod.fst :=
  have le i : leafCount ((l i).map Prod.fst) ≤ leafCount (l i) := leafCount_map_le fun _ => Nat.le_add_right ..
  (map_read (fun _ _ => 0) hl hl.mem.fst .sum_map_zero (hl.sizeM.of_le le)).refit_le hl le

/-- The test is computed in time `c`; members may be long. -/
theorem filter {q : ∀ i, α i → Bool} (c : ∀ i, α i → ℕ) (hl : Lng Γ V T M l)
    (hq : Lng (Γ.hid α fun i x => x ∈ l i) (fun p => enc p.2.1.val :: V p.1) (fun p => c p.1 p.2.1.val) (fun p => M p.1)
      fun p => q p.1 p.2.1.val) (hT : Fit Γ (fun i => T i) fun i => ((l i).map (c i)).sum) :
    Lng Γ V T M fun i => (l i).filter (q i) :=
  have test := (hq.mono_le fun p => Nat.le_add_left _ (leafCount p.2.1.val)).eq_true
  have room := hl.sizeM.of_le fun i => List.flatMap_ite (q i) _ ▸ leafCount_le_of_sublist List.filter_sublist
  ((flatMap_read c hl (test.either (hl.mem.cons nil) nil) hT room).congr fun _ => List.flatMap_ite ..).refit_le hl
    fun _ => leafCount_le_of_sublist List.filter_sublist

theorem flatten {L : ∀ i, List (List (α i))} (h : Lng Γ V T M L) : Lng Γ V T M fun i => (L i).flatten :=
  ((flatMap_read (f := fun _ x => x) (fun _ _ => 0) h h.mem .sum_map_zero
    (h.sizeM.of_le fun _ => List.flatMap_id' ▸ leafCount_flatten_le _)).congr fun _ => List.flatMap_id').refit_le h
      fun _ => leafCount_flatten_le _

theorem append {l' : ∀ i, List (α i)} (h : Lng Γ V T M l) (h' : Lng Γ V T M l') : Lng Γ V T M fun i => l i ++ l' i :=
  have fits {A} (h : Fit Γ A fun i => leafCount (l i)) (h' : Fit Γ A fun i => leafCount (l' i)) :
      Fit Γ A fun i => leafCount (l i ++ l' i) :=
        (h.add h').of_le fun _ => (Nat.le_succ _).trans_eq (leafCount_append ..)
  ((h.cons (h'.cons nil)).flatten.congr fun _ => by simp).refit (fits h.size h'.size) (fits h.sizeM h'.sizeM)

theorem reverse (h : Lng Γ V T M l) : Lng Γ V T M fun i => (l i).reverse := h.share (reverse_var h.size h.sizeM)

omit [∀ i, Enc (α i)] in
/-- The time of a pass whose rounds are charged nothing. -/
theorem fit_idle : Fit Γ (fun i => T i) fun i => ((l i).mapIdx fun _ _ => 0).sum :=
  (Fit.const 0).of_le fun _ => by simp [List.mapIdx_const]

theorem length (h : Lng Γ V T M l) (lg : PBd Γ fun i => (l i).length.log2) : Lng Γ V T M fun i => (l i).length := by
  have short : PBd (Γ.hid (fun i => List (α i) × α i) fun i x => x.1 ++ [x.2] <+: l i) fun p =>
      leafCount p.2.1.val.1.length := lg.weaken.leafCount_of_log2 fun p => le_trans (by simp) p.2.2.length_le
  refine (pass (S := fun _ u => u.length) (O := fun _ _ => ([] : List Unit)) (fun _ _ _ => []) (fun _ _ _ => 0) h
    (const 0) (fun _ => rfl) (fun _ _ _ _ => rfl) (mk ?_ nil).tail fit_idle (.const 1)).snd.refit_short
      (lg.leafCount_of_log2 fun _ => le_rfl)
  exact ((var_short short).app (f := fun _ k => k + 1) short Poly.var.nat_succ).congr (by simp)

/-- The members before or after the place `n`. -/
private theorem cut (after : Bool) (h : Lng Γ V T M l) (hn : Poly Γ n) :
    Lng Γ V T M fun i => bif after then (l i).drop (n i) else (l i).take (n i) := by
  let Δ := Γ.hid (fun i => List (α i) × α i) fun i x => x.1 ++ [x.2] <+: l i
  have short : PBd Δ fun p => leafCount (n p.1 - p.2.1.val.1.length) :=
    (Small.nat_le hn).weaken.leafCount_le fun _ => Nat.sub_le ..
  let W (p : Δ.ι) := enc p.2.1.val.2 :: enc (n p.1 - p.2.1.val.1.length) :: V p.1
  have member : Lng Δ W (fun p => leafCount p.2.1.val.2) (fun p => M p.1) fun p => p.2.1.val.2 :=
    var .refl (h.sizeM.weaken.of_le fun p => leafCount_le_of_mem (p.2.2.subset (by simp)))
  have body : Lng Δ W (fun p => leafCount p.2.1.val.2) (fun p => M p.1) fun p => (n p.1 - p.2.1.val.1.length - 1,
      if decide (n p.1 - p.2.1.val.1.length = 0) = after then [p.2.1.val.2] else []) := by
    refine (var_short short).tail.given short fun left => (small (left.nat_sub (.const 1))).mk ?_
    exact (small (left.nat_eq_zero.decide.eq (.const after))).either (member.weaken.cons nil) nil
  have part i : leafCount (bif after then (l i).drop (n i) else (l i).take (n i)) ≤ leafCount (l i) := by
    cases after
    exacts [leafCount_le_of_sublist (List.take_sublist ..), leafCount_le_of_sublist (List.drop_sublist ..)]
  refine (pass (S := fun i u => n i - u.length) (O := fun i u => bif after then u.drop (n i) else u.take (n i))
    (fun i u x => if decide (n i - u.length = 0) = after then [x] else []) (fun _ _ => leafCount) h (small hn) (by simp)
    (fun i u x _ => ?_) (body.congr fun _ => by simp [Nat.sub_sub])
    (h.size.of_le fun _ => by simp [List.mapIdx_const, leafCount_list])
      (h.sizeM.of_le part)).fst.refit_le h part
  cases after <;> by_cases e : n i - u.length = 0 <;> simp [e, List.take_append, List.drop_append] <;> omega

theorem take (h : Lng Γ V T M l) (hn : Poly Γ n) : Lng Γ V T M fun i => (l i).take (n i) := cut false h hn

theorem drop (h : Lng Γ V T M l) (hn : Poly Γ n) : Lng Γ V T M fun i => (l i).drop (n i) := cut true h hn

end QL.Lng
