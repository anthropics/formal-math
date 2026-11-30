/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Texts.Course
public import QL.Run.Long.Library.Beads.Sort
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Library.Lists.Tables
public import QL.Run.Long.Paced.Calls

/-! # Deterministic texts on long data: the value and the time in one judgment -/

public section

namespace QL

open Alg

/-- One program carries out `t i` on the long objects `V i` in time `(T i + 1) · poly` and memory `(M i + 1) · poly`;
`t i` returns `a i`, and its calls are made on queries in `ok i` whose weights add up to at most `c i`. -/
structure Steady (Γ : Ctx) (V : Γ.ι → List BinaryTree) (T : Γ.ι → ℕ) (M : Γ.ι → ℕ∞) {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)]
    [∀ i, SigBig (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)] (ans : ∀ i, AllowedAnswers (S i))
      (ok : ∀ i, (S i).Query → Prop)
    (w : ∀ i, (S i).Query → ℕ) (t : ∀ i, Alg (S i) (β i)) (a : ∀ i, β i) (c : Γ.ι → ℕ) : Prop where
  paced : Paced Γ V T M ans t
  yields : ∀ i, Yields (ans i) (ok i) (w i) (t i) (a i) (c i)

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T D : Γ.ι → ℕ} {S : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ok : ∀ i, (S i).Query → Prop} {w : ∀ i, (S i).Query → ℕ}
  {t : ∀ i, Alg (S i) (β i)} {a : ∀ i, α i} {b b' : ∀ i, β i} {g : ∀ i, γ i} {c c' : Γ.ι → ℕ}
  {l : ∀ i, List (α i)}

namespace Steady

theorem congr (h : Steady Γ V T M ans ok w t b c) (e : ∀ i, b i = b' i) : Steady Γ V T M ans ok w t b' c := funext e ▸ h

theorem light (h : Steady Γ V T M ans ok w t b c) (le : ∀ i, c i ≤ c' i) : Steady Γ V T M ans ok w t b c' :=
  ⟨h.paced, fun i => (h.yields i).mono (le i)⟩

local_rules [le, cond, dite, ite] Steady

/-- The output is not longer than the time. -/
theorem size (h : Steady Γ V T M ans ok w t b c) : Fit Γ (fun i => T i) fun i => leafCount (b i) :=
  h.paced.size.fit fun i => (h.yields i).out

/-- The output fits into the memory. -/
theorem sizeM (h : Steady Γ V T M ans ok w t b c) : Fit Γ M fun i => leafCount (b i) :=
  h.paced.fitAll.fit fun i => (h.yields i).out

/-- A text on short data that makes no call. -/
theorem course (h : Course Γ ans (fun _ _ => False) w t b c) : Steady Γ V T M ans ok w t b c' :=
  ⟨.feas h.brisk fun i => (h.yields i).asks.mono nofun, fun i => (h.yields i).silent⟩

theorem long (h : Lng Γ V T M b) : Steady Γ V T M ans ok w (fun i => .pure (b i)) b c := ⟨.long h, fun _ => .pure⟩

/-- A marked line whose value is long. -/
theorem stepLong {line} (h : Lng Γ V T M b) : Steady Γ V T M ans ok w (fun i => .step line (b i)) b c :=
  ⟨.stepLong line h, fun _ => .step⟩

/-- The output of the first text is a long object. -/
theorem bind {k : ∀ i, β i → Alg (S i) (γ i)} (h : Steady Γ V T M ans ok w t b c)
    (hk : Lng Γ (fun i => enc (b i) :: V i) T M b →
      Steady Γ (fun i => enc (b i) :: V i) T M ans ok w (fun i => k i (b i)) g c') :
    Steady Γ V T M ans ok w (fun i => (t i).bind (k i)) g fun i => c i + c' i := by
  replace hk := hk (.var h.size h.sizeM)
  refine ⟨h.paced.bind ?_, fun i => (h.yields i).bind (hk.yields i)⟩
  have known (p : (Γ.hid β fun i => (t i).Out (ans i)).ι) : b p.1 = p.2.1.val := ((h.yields _).sure _ p.2.2).symm
  exact ((hk.paced.le Ctx.Le.refl.ext).congrV fun p => by rw [known p]).congr fun p => by rw [known p]

/-- The output of the first text is short. -/
theorem bindSmall {k : ∀ i, β i → Alg (S i) (γ i)} (h : Steady Γ V T M ans ok w t b c)
    (short : PBd Γ fun i => leafCount (b i))
    (hk : Poly (Γ.ext β fun i x => x = b i) (fun p => b p.1) →
      Steady (Γ.ext β fun i x => x = b i) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) (fun p => ans p.1)
        (fun p => ok p.1) (fun p => w p.1) (fun p => k p.1 (b p.1)) (fun p => g p.1) fun p => c' p.1) :
    Steady Γ V T M ans ok w (fun i => (t i).bind (k i)) g fun i => c i + c' i := by
  replace hk := hk (Poly.var.congr fun p => p.2.2)
  refine ⟨h.paced.bindSmall ((Small.of_leafCount short).mono fun i => (h.yields i).sure) ?_,
    fun i => (h.yields i).bind (hk.yields ⟨i, _, rfl⟩)⟩
  exact (hk.paced.le (Ctx.Le.refl.ext.cut .var fun p => (h.yields _).sure _ p.2.2)).congr
    fun p => congrArg (k p.1) ((h.yields _).sure _ p.2.2).symm

/-- A short object is computed from long ones and handed to the small machine. -/
theorem given (ha : Bead Γ V T M a)
    (h : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) →
      Steady (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) (fun p => ans p.1)
        (fun p => ok p.1) (fun p => w p.1) (fun p => t p.1) (fun p => b p.1) fun p => c p.1) :
    Steady Γ V T M ans ok w t b c :=
  have h := h (Poly.var.congr fun p => p.2.2)
  ⟨.load (f := fun i _ => t i) ha.lng ha.short h.paced, fun i => h.yields ⟨i, _, rfl⟩⟩

/-- A loop over a long list of short members with a short state. The round for `x` takes the time `D i x`. -/
theorem forEach' {s : ∀ i, β i} {f : ∀ i, α i → β i → Alg (S i) (β i)} {v : ∀ i, β i → α i → β i} {D : ∀ i, α i → ℕ}
    {d : ∀ i, β i → α i → ℕ} (hl : Beads Γ V T M l) (hs : Poly Γ s)
    (small : Small Γ β fun i y => ∃ u, u <+: l i ∧ y = u.foldl (v i) (s i))
    (hf : Steady (Γ.ext (fun i => α i × β i) fun i q => ∃ u r, l i = u ++ q.1 :: r ∧ q.2 = u.foldl (v i) (s i))
      (fun q => V q.1) (fun q => D q.1 q.2.1.1) (fun q => M q.1) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => f q.1 q.2.1.1 q.2.1.2) (fun q => v q.1 q.2.1.2 q.2.1.1) fun q => d q.1 q.2.1.2 q.2.1.1)
    (hT : Fit Γ (fun i => T i) fun i => ((l i).map (D i)).sum) :
    Steady Γ V T M ans ok w (fun i => forEach (l i) (s i) (f i)) (fun i => (l i).foldl (v i) (s i))
      fun i => foldCost (v i) (d i) (s i) (l i) := by
  refine ⟨.forEachSmall (fun i u y => y = u.foldl (v i) (s i)) D (fun _ => rfl) (fun i u x r y e hy z out => ?_) hl.lng
    hs ((hl.small.prod small).mono ?_) hf.paced hT,
    fun i => .forEach fun u x r e => hf.yields ⟨i, (x, _), u, r, e, rfl⟩⟩
  · subst hy
    exact ((hf.yields ⟨i, (x, _), u, r, e, rfl⟩).sure z out).trans (List.foldl_concat ..).symm
  · rintro i ⟨x, y⟩ ⟨u, r, e, hy⟩
    exact ⟨by simp [e], u, ⟨_, e.symm⟩, hy⟩

variable {Q : Γ.ι → Type} {A : ∀ i, Q i → Type} [∀ i, Enc (Q i)] [∀ i q, Enc (A i q)]

/-- A call with a long query and a long answer. -/
theorem call {ans : ∀ i, AllowedAnswers (S i ⊞ bigSig (Q i) (A i))} {ok w} {q : ∀ i, Q i} {x : ∀ i, A i (q i)}
    (hq : Lng Γ V T M q) (h : ∀ i, ok i (.inr (q i))) (one : ∀ i y, ans i (.inr (q i)) y ↔ y = x i)
    (time : Fit Γ (fun i => T i) fun i => leafCount (x i)) (room : Fit Γ M fun i => leafCount (x i)) :
    Steady Γ V T M (β := fun i => A i (q i)) ans ok w (fun i => ask (S := S i ⊞ bigSig (Q i) (A i)) (.inr (q i))) x
      fun i => w i (.inr (q i)) :=
  ⟨.call hq (.of_fit time fun i y hy => (one i y).1 hy ▸ le_rfl) (.of_fit room fun i y hy => (one i y).1 hy ▸ le_rfl),
    fun i => .ask (h i) (one i)⟩

end Steady

end QL
