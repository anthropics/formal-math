/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Library.Lists.Tables
import QL.Run.Long.Rules.Shared
public import QL.Run.Long.Rules.Basic
import QL.Data.Basic.Prefix

/-! # Long data: rulers

A ruler is a number in unary. Lists are cut and counted by rulers and no position in a list is written down, so that
the time has no factor for the logarithm of the length. -/

public section

namespace QL

section
variable {α : Type}

/-- A list that is cut or filled up with `x` to the length `n`. -/
theorem take_append_replicate (l : List α) (x : α) (n : ℕ) :
    (l ++ .replicate n x).take n = (List.range n).map (l.getD · x) := by
  refine List.ext_getElem (by simp) fun j _ _ => ?_
  simp only [List.getElem_take, List.getElem_append, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  split <;> simp_all

end

namespace Lng

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T m n : Γ.ι → ℕ} {α : Γ.ι → Type} [∀ i, Enc (α i)]
  {l : ∀ i, List (α i)} {x : ∀ i, α i}

theorem leafCount_unary_le (k : ℕ) : leafCount (QL.unary k) ≤ 2 * (k + 1) := by
  simp [QL.unary, leafCount_list, show leafCount () = 1 from rfl, Nat.mul_comm]

theorem strokes (h : Lng Γ V T M l) : Lng Γ V T M fun i => QL.unary (l i).length :=
  (h.map_linear (f := fun _ _ => ()) fun _ => const ()).congr fun _ => List.map_const'

theorem unary_add (hm : Lng Γ V T M fun i => QL.unary (m i)) (hn : Lng Γ V T M fun i => QL.unary (n i)) :
    Lng Γ V T M fun i => QL.unary (m i + n i) :=
  (hm.append hn).congr fun _ => List.replicate_append_replicate

/-- Every `c`-th stroke leaves a stroke. -/
theorem unary_divMod (c : ℕ) (hn : Lng Γ V T M fun i => QL.unary (n i)) (pos : 0 < c := by decide) :
    Lng Γ V T M fun i => (QL.unary (n i / c), n i % c) := by
  have stroke (k : ℕ) : QL.unary ((k + 1) / c) = QL.unary (k / c) ++ if (k % c + 1) % c = 0 then [()] else [] := by
    rw [Nat.succ_div, Nat.mod_add_mod]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split <;> simp [QL.unary, List.replicate_succ']
  have short {Δ : Ctx} {k : Δ.ι → ℕ} : PBd Δ fun p => leafCount (k p % c) :=
    (Small.nat_le (.const c)).leafCount_le fun _ => (Nat.mod_lt _ pos).le
  refine (pass (S := fun _ u => u.length % c) (O := fun _ u => QL.unary (u.length / c))
    (fun _ u _ => if (u.length % c + 1) % c = 0 then [()] else []) (fun _ _ _ => 0) hn (const _) (by simp [QL.unary])
    (fun _ u _ _ => by simpa using stroke u.length) (tail ?_) fit_idle
    ((hn.fitM_length.succ.mul (.const 2)).of_le fun _ => (leafCount_unary_le _).trans ?_)).congr (by simp)
  · exact ((var_short short).app (f := fun _ r => ((r + 1) % c, if (r + 1) % c = 0 then [()] else [])) short
      (by poly)).congr fun _ => by simp
  · gcongr
    exact Nat.div_le_self ..

theorem unary_div (c : ℕ) (hn : Lng Γ V T M fun i => QL.unary (n i)) (pos : 0 < c := by decide) :
    Lng Γ V T M fun i => QL.unary (n i / c) := (hn.unary_divMod c pos).fst

private theorem map_fst_zip_unary {δ : Type} (l : List δ) (n : ℕ) : (l.zip (QL.unary n)).map Prod.fst = l.take n := by
  induction l generalizing n with
  | nil => simp
  | cons x l ih => cases n <;> simp [QL.unary, List.replicate_succ, ← ih]

theorem takeBy (h : Lng Γ V T M l) (hn : Lng Γ V T M fun i => QL.unary (n i)) :
    Lng Γ V T M fun i => (l i).take (n i) :=
  (h.zip hn).map_fst.congr fun _ => map_fst_zip_unary ..

/-- The members that are marked. -/
private theorem chosen {marks : Γ.ι → List Bool} (h : Lng Γ V T M l) (hm : Lng Γ V T M marks) :
    Lng Γ V T M fun i => (((l i).zip (marks i)).filter (·.2)).map Prod.fst :=
  have marked := h.zip hm
  (marked.filter (q := fun _ p => p.2) (fun _ p => leafCount p + 0) marked.mem.snd
    (marked.size.of_le fun _ => (Nat.le_succ _).trans_eq (leafCount_list _).symm)).map_fst

/-- The members from the place `n` on are marked. -/
private theorem filter_marked {δ : Type} (l : List δ) (n : ℕ) {k : ℕ} (hk : l.length ≤ k) :
    ((l.zip (.replicate n false ++ .replicate k true)).filter (·.2)).map Prod.fst = l.drop n := by
  induction l generalizing n k with
  | nil => simp
  | cons x l ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.succ_pos _ |>.trans_le hk)
    have rest : l.length ≤ k := Nat.le_of_succ_le_succ hk
    cases n with
    | zero => simpa [List.replicate_succ] using ih 0 rest
    | succ n => simpa [List.replicate_succ (n := n)] using ih n (rest.trans k.le_succ)

theorem dropBy (h : Lng Γ V T M l) (hn : Lng Γ V T M fun i => QL.unary (n i)) :
    Lng Γ V T M fun i => (l i).drop (n i) := h.once fun h =>
  have marks := (hn.tail.map_small .unit (f := fun _ _ => false) (.const _)).append
    (h.strokes.map_small .unit (f := fun _ _ => true) (.const _))
  (h.chosen marks).congr fun i => by simpa [QL.unary] using filter_marked (l i) (n i) le_rfl

/-- The string is cut or filled up with `x` to the length `n`. -/
theorem fillBy (h : Lng Γ V T M l) (hx : Poly Γ x) (hn : Lng Γ V T M fun i => QL.unary (n i)) :
    Lng Γ V T M fun i => (l i ++ .replicate (n i) (x i)).take (n i) := hn.once fun hn =>
  ((h.tail.append (hn.map_small .unit (f := fun i _ => x i) hx.weaken)).takeBy hn).congr fun _ => by simp [QL.unary]

theorem dropLast (h : Lng Γ V T M l) : Lng Γ V T M fun i => (l i).dropLast :=
  h.reverse.list_tail.reverse.congr fun _ => by simp

end Lng

end QL
