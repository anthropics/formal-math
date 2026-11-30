/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Resample
import QL.Comb.List.Blocks
public import Mathlib.Data.List.SplitLengths
public import QLStatement.Base.Data.Chunks

/-! # An independent experiment for each member of a list: `mapM` -/

public section

namespace PMF

variable {α β γ : Type} (f : α → PMF β) (l : List α)

@[pmf] theorem mapM_cons (a : α) (l : List α) : (a :: l).mapM f = (f a).bind fun b => (l.mapM f).map (b :: ·) :=
  List.mapM_cons

@[pmf] theorem mapM_append (l' : List α) : (l ++ l').mapM f = (l.mapM f).bind fun u => (l'.mapM f).map (u ++ ·) :=
  List.mapM_append

@[pmf] theorem mapM_map (g : γ → α) (l : List γ) : (l.map g).mapM f = l.mapM fun c => f (g c) := List.mapM_map

theorem bind_mapM (g : β → PMF γ) : (l.mapM f).bind (·.mapM g) = l.mapM fun a => (f a).bind g := by
  induction l with
  | nil => simp [pmf]
  | cons a l ih => simp only [← ih, pmf, bind_comm (l.mapM f)]

theorem map_mapM (g : β → γ) : (l.mapM f).map (List.map g) = l.mapM fun a => (f a).map g := by
  induction l with
  | nil => simp [pmf]
  | cons a l ih => simp [← ih, pmf]

theorem mapM_ofFn {n : ℕ} (e : Fin n → α) (f : α → PMF β) :
    (List.ofFn e).mapM f = (pi fun k => f (e k)).map List.ofFn := by
  induction n with
  | zero => simp [pmf, pi_of_isEmpty _ isEmptyElim]
  | succ n ih => simp [pmf, ih, pi_succ, Fin.tail_def]

theorem mapM_eq_pi : l.mapM f = (pi fun i : Fin l.length => f l[i]).map List.ofFn := by
  rw [← mapM_ofFn]; simp

theorem mapM_range (f : ℕ → PMF β) (n : ℕ) : (List.range n).mapM f = (pi fun j : Fin n => f j).map List.ofFn := by
  rw [← mapM_ofFn, show List.ofFn Fin.val = List.range n from List.ext_getElem (by simp) (by simp)]

variable {f l} {u : List β}

theorem mem_support_mapM : u ∈ (l.mapM f).support ↔ List.Forall₂ (fun a b => b ∈ (f a).support) l u := by
  induction l generalizing u with
  | nil => simp [pmf]
  | cons a l ih =>
    simp only [pmf, mem_support_bind_iff, mem_support_map_iff, ih, List.forall₂_cons_left_iff, eq_comm (a := u)]
    grind

theorem length_of_mem_support_mapM (h : u ∈ (l.mapM f).support) : u.length = l.length :=
  (mem_support_mapM.1 h).length_eq.symm

theorem exists_of_mem_support_mapM (h : u ∈ (l.mapM f).support) {b} (hb : b ∈ u) : ∃ a ∈ l, b ∈ (f a).support := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  exact ⟨_, List.get_mem .., (mem_support_mapM.1 h).get (length_of_mem_support_mapM h ▸ hi) hi⟩

/-- The first `n` samples and the others are independent. -/
theorem bind_mapM_take_drop (n : ℕ) (g : List β → List β → PMF γ) :
    ((l.mapM f).bind fun u => g (u.take n) (u.drop n)) =
      ((l.take n).mapM f).bind fun u => ((l.drop n).mapM f).bind (g u) := by
  induction l generalizing n g with
  | nil => simp [pmf]
  | cons a l ih =>
    cases n with
    | zero => simp [pmf]
    | succ n => simpa [pmf] using congrArg _ (funext fun b => ih n fun u => g (b :: u))

theorem map_take_mapM (n : ℕ) : (l.mapM f).map (·.take n) = (l.take n).mapM f := by
  simpa only [pmf] using bind_mapM_take_drop (f := f) (l := l) n fun u _ => pure u

/-- A list of samples is cut into pieces. -/
theorem map_splitLengths_mapM (ns : List ℕ) :
    (l.mapM f).map ns.splitLengths = (ns.splitLengths l).mapM (·.mapM f) := by
  induction ns generalizing l with
  | nil => exact map_const ..
  | cons n ns ih =>
    rw [funext fun u => List.splitLengths_cons u ns n]
    simp only [List.splitLengths_cons, pmf, ← ih]
    exact bind_mapM_take_drop (f := f) (l := l) n fun u v => pure (u :: ns.splitLengths v)

theorem map_chunks_mapM (m k : ℕ) : (l.mapM f).map (List.chunks m k) = (List.chunks m k l).mapM (·.mapM f) := by
  simp only [List.chunks_eq_splitLengths, map_splitLengths_mapM]

end PMF
