/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Array.Basic
public import QL.Text.Alg.Ask.Check

/-! # One memory for all arrays of a run

A text may claim what a cell holds or what it has computed; a claim has to be true in the run, and on the machine it is
a read whose answer is not used. -/

public section

open scoped ENNReal

namespace QL

open Alg Keeper

/-- An access, with a claim about the answer that is not sent. -/
@[expose, reducible] def claimSig : Interface :=
  ⟨Σ q : ArrQ BinaryTree, (arrSig BinaryTree).Answer q → Prop, fun q => (arrSig BinaryTree).Answer q.1⟩

@[instance_reducible] instance : InterfaceCode claimSig :=
  ⟨fun q => enc q.1, fun q => InterfaceCode.a (S := arrSig BinaryTree) q.1⟩

/-- Accesses and checks. -/
abbrev cellSig : Interface := claimSig ⊞ checkSig

/-- The claims are true. -/
@[expose] def cellAns : AllowedAnswers cellSig := AllowedAnswers.add (fun q a => q.2 a) checkAns

/-- The memory. -/
@[expose] def cells : Keeper cellSig (Arr BinaryTree)
  | .inl q, m => array q.1 m
  | .inr _, m => ((), m)

/-- The access keeps to `R` cells and objects of size `w`, and the claim is true. -/
@[expose] def Fits (w R : ℕ) : cellSig.Query → Arr BinaryTree → Prop
  | .inl q, m => q.1.Within (·.size ≤ w) R ∧ q.2 (array q.1 m).1
  | .inr p, _ => p

/-- What is claimed to be read has size at most `w`. -/
@[expose] def Narrow (w : ℕ) : cellSig.Query → Prop
  | .inl q => ∀ a, q.2 a → arrAns (·.size ≤ w) q.1 a
  | .inr _ => True

theorem Fits.ans {w R q m} (h : Fits w R q m) : cellAns q (cells q m).1 := by
  cases q
  exacts [h.2, h]

theorem Fits.mono {w w' R R' q m} (h : Fits w R q m) (hw : w ≤ w') (hR : R ≤ R') : Fits w' R' q m := by
  cases q
  exacts [⟨h.1.mono (fun _ le => le.trans hw) hR, h.2⟩, h]

theorem Narrow.mono {w w' q} (h : Narrow w q) (hw : w ≤ w') : Narrow w' q := by
  rcases q with ⟨_ | _, _⟩ | _
  exacts [fun a claim v e => (h a claim v e).trans hw, fun _ _ => trivial, trivial]

/-! ## A text on the memory that acts as a given text -/

section
variable {S S' : Interface} {α β : Type} {ans : AllowedAnswers S} {w w' R R' : ℕ} {t : Alg (S ⊞ cellSig) α}
  {u : Alg S α}

attribute [local instance] Marking.beside

variable (ans w R t u) in
/-- Whatever the memory holds at the start, the run of `t` is worth no more than that of `u`. -/
@[expose] def Cheaper : Prop := ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (E : FnT S ω) f m μ, E.Good ans →
  t.wp ((cells.fnOn (Fits w R) E).price 0) 0 (fun a ν => f a ν.2) (m, μ) ≤ u.wp E 0 f μ

/-- The text `t` does what `u` does, in `R` cells of size `w`; both texts are known to have the same outputs,
and `u` has no more events. -/
structure ActsAs (ans : AllowedAnswers S) (w R : ℕ) (t : Alg (S ⊞ cellSig) α) (u : Alg S α) : Prop where
  le : Cheaper ans w R t u
  narrow : t.Asks (ans.add cellAns) (Sum.elim ⊤ (Narrow w))
  sure : t.Sure (ans.add cellAns) (u.Out ans)
  onto : u.Sure ans (t.Out (ans.add cellAns))
  slow : ∀ g, u.wp ((Laws.on ans).fn 1) 1 g ≤ t.wp ((Laws.on (ans.add cellAns)).fn 1) 1 g

theorem good_cells {ω : Type} {E : FnT S ω} (hE : E.Good ans) :
    ((cells.fnOn (Fits w R) E).price 0).Good (ans.add cellAns) := (good_fnOn hE fun _ _ => Fits.ans).price 0

namespace ActsAs

theorem mono (h : ActsAs ans w R t u) (hw : w ≤ w') (hR : R ≤ R') : ActsAs ans w' R' t u where
  le ω m E f s μ hE := by
    refine (wp_mono_fn_apply (good_cells hE) le_rfl ?_ _).trans (h.le ω m E f s μ hE)
    rintro (q | q) - g ν
    exacts [le_rfl, add_le_add_right (le_iInf fun fits => iInf_le _ (fits.mono hw hR)) _]
  narrow := h.narrow.mono fun
    | .inl _, _ => trivial
    | .inr _, narrow => Narrow.mono narrow hw
  sure := h.sure
  onto := h.onto
  slow := h.slow

theorem bind {k : α → Alg (S ⊞ cellSig) β} {k' : α → Alg S β} (h : ActsAs ans w R t u)
    (h' : ∀ a, u.Out ans a → ActsAs ans w R (k a) (k' a)) : ActsAs ans w R (t.bind k) (u.bind k') where
  le ω m E f s μ hE :=
    (wp_mono_apply (good_cells hE) (fun a o ν => (h' a (h.sure a o)).le ω m E f ν.1 ν.2 hE) _).trans
      (h.le ω m E (fun a => (k' a).wp E 0 f) s μ hE)
  narrow := h.narrow.bind fun a o => (h' a (h.sure a o)).narrow
  sure := fun _ ⟨a, o, o'⟩ => ⟨a, h.sure a o, (h' a (h.sure a o)).sure _ o'⟩
  onto := fun _ ⟨a, o, o'⟩ => ⟨a, h.onto a o, (h' a o).onto _ o'⟩
  slow g := (wp_mono (good_on ..) fun a o => (h' a o).slow g).trans (h.slow _)

/-- The calls of `t₀` are answered by texts on the memory. -/
theorem subst {t₀ : Alg S' α} {h : ∀ q : S'.Query, Alg (S ⊞ cellSig) (S'.Answer q)}
    {g : ∀ q : S'.Query, Alg S (S'.Answer q)}
    (calls : ∀ q, t₀.Asked (fun q => (g q).Out ans) q → ActsAs ans w R (h q) (g q)) :
    ActsAs ans w R (t₀.subst h) (t₀.subst g) where
  le ω m E f s μ hE := by
    rw [wp_subst (h := g)]
    refine wp_subst_marked (R := fun ν' ν => ν'.2 = ν) ?_ (hE.subst _) le_rfl ?_ ?_ rfl
    · rintro v x' x le ⟨s, ν⟩ _ rfl
      exact Marking.mono_apply v (fun ξ => le (s, ξ) ξ rfl) ν
    · rintro q o f' f le ⟨s, ν⟩ _ rfl
      exact (wp_mono_apply (good_cells hE) (fun a o' ξ => le a ((calls q o).sure a o') ξ _ rfl) _).trans
        ((calls q o).le ω m E f s ν hE)
    · rintro a - _ _ rfl
      exact le_rfl
  narrow := .subst_asked (fun q o => (calls q o).sure) fun q o => (calls q o).narrow
  sure := fun a o => out_subst.2 ((mono_of_asked fun q o => (calls q o).sure).1 a (out_subst.1 o))
  onto := fun a o => out_subst.2 ((mono_of_asked_both fun q o _ => (calls q o).onto).1 a (out_subst.1 o))
  slow g := by
    rw [wp_subst, wp_subst]
    exact wp_mono_fn ((good_on ..).subst _) le_rfl fun q o =>
      (calls q ((mono_of_asked fun q o => (calls q o).sure).2 q o)).slow

/-- A text that does not use the memory. -/
theorem inl : ActsAs ans w R u.inl u := by
  have call (q : S.Query) : ActsAs ans w R (ask (S := S ⊞ cellSig) (.inl q)) (ask q) :=
    ⟨fun _ _ _ _ _ _ _ => (zero_add _).le, .ask trivial, fun _ => id, fun _ => id, fun _ => le_rfl⟩
  simpa only [subst_ask, Alg.inl] using subst (t₀ := u) fun q _ => call q

end ActsAs

/-- The claim that `p` holds. -/
abbrev Alg.claim (p : Prop) : Alg (S ⊞ cellSig) Unit := ask (S := S ⊞ cellSig) (.inr (.inr p))

/-- The output is claimed to be an output of `u`; the events of `u` are paid at the start. -/
@[expose] def sealed (ans : AllowedAnswers S) (n : ℕ) (t : Alg (S ⊞ cellSig) α) (u : Alg S α) : Alg (S ⊞ cellSig) α :=
  after n (t.bind fun a => (claim (u.Out ans a)).bind fun _ => .pure a)

theorem Cheaper.sealed {n : ℕ} (le : Cheaper ans w R t u)
    (narrow : t.Asks (ans.add cellAns) (Sum.elim ⊤ (Narrow w))) (onto : u.Sure ans (t.Out (ans.add cellAns)))
    (rounds : u.events (.on ans) ≤ n) : ActsAs ans w R (sealed ans n t u) u where
  le ω m E f s μ hE := (wp_after_apply ..).trans_le <| (congrArg (· + _) (mul_zero _)).trans_le <|
    (zero_add _).trans_le <|
    (le ω m E (fun a ν => 0 + ⨅ _ : u.Out ans a, f a ν) s μ hE).trans
      (wp_mono_apply (g := f) hE (fun a o ν => (zero_add _).trans_le (iInf_le _ o)) μ)
  narrow q o := (narrow.bind fun _ _ => (Asks.ask trivial).bind fun _ _ => .pure) q (asked_after.1 o)
  sure := fun _ o => by
    obtain ⟨_, -, _, out, rfl⟩ := out_after.1 o
    exact out
  onto := fun a o => out_after.2 ⟨a, onto a o, (), o, rfl⟩
  slow g := by
    rw [QL.sealed, wp_after, mul_one, add_comm]
    refine (wp_le_add (g := 0) (good_on ..) fun a o => ?_).trans (add_le_add_right (rounds.trans le_self_add) _)
    refine (Out.le_wp_on ?_).trans le_self_add
    exact ⟨a, onto a o, (), o, rfl⟩

end

end QL
