/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Texts.Unroll
public import QL.Data.Ring.Sum
public import QL.Poly.Tactic.Reuse.Keep
import QL.Run.Short.Lists

/-! # Texts whose oracles may have several answers: the property of the output and the time in one judgment -/

public section

namespace QL

open Alg

theorem biUnion_eq_foldr {α : Type} [DecidableEq α] (l : List (Finset α)) :
    l.toFinset.biUnion id = l.foldr (· ∪ ·) ∅ := by
  induction l <;> simp_all

section
variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} {ans : ∀ i, AllowedAnswers (S i)}
  {pace : Pace}

/-- There is no situation. -/
theorem Feas.of_empty {space : Space} {_ : ∀ i, Enc (β i)} {t : ∀ i, Alg (S i) (β i)} (empty : Γ.ι → False) :
    Feas Γ ans t :=
  (Feas.pure (a := fun i => (empty i).elim) ((PolyT.const .nil).congr fun i => (empty i).elim)).congr
    fun i => (empty i).elim

/-- A text without calls among oracles. -/
theorem Feas.compute [∀ i, Enc (β i)] {t : ∀ i, Alg noInterface (β i)} (h : Feas Γ (fun _ => ⊤) t) :
    Feas Γ ans fun i => compute (t i) :=
  h.subst (.of_empty fun p => Empty.elim p.2.1) (fun _ q => q.elim) fun _ q => q.elim

end

/-- One program carries out `t i` in polynomial time; the output has the property `P i`, and the calls are made on
queries in `ok i` whose weights add up to at most `c i`. -/
structure BriskCosts (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
    (ans : ∀ i, AllowedAnswers (S i)) (ok : ∀ i, (S i).Query → Prop) (w : ∀ i, (S i).Query → ℕ) (c : Γ.ι → ℕ)
      (P : ∀ i, β i → Prop)
    (t : ∀ i, Alg (S i) (β i)) : Prop where
  brisk : Brisk Γ ans t
  costs : ∀ i, Costs (ans i) (ok i) (w i) 0 (t i) (c i) (P i)

variable {Γ : Ctx} {S R : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (R i)] {α β γ : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {ans : ∀ i, AllowedAnswers (S i)} {ok : ∀ i, (S i).Query → Prop}
  {w : ∀ i, (S i).Query → ℕ} {t : ∀ i, Alg (S i) (β i)} {a : ∀ i, α i} {b : ∀ i, β i} {c c' : Γ.ι → ℕ}
  {P P' : ∀ i, β i → Prop} {Q : ∀ i, γ i → Prop} {l : ∀ i, List (α i)} {k : ∀ i, β i → Alg (S i) (γ i)}

namespace BriskCosts

theorem mono (h : BriskCosts Γ ans ok w c P t) (le : ∀ i, c i ≤ c' i) : BriskCosts Γ ans ok w c' P t :=
  ⟨h.brisk, fun i => (h.costs i).le (le i)⟩

theorem imp (h : BriskCosts Γ ans ok w c P t) (hP : ∀ i y, P i y → P' i y) : BriskCosts Γ ans ok w c P' t :=
  ⟨h.brisk, fun i => (h.costs i).imp (hP i)⟩

theorem weaken_ok {ok'} (h : BriskCosts Γ ans ok w c P t) (le : ∀ i q, ok i q → ok' i q) :
    BriskCosts Γ ans ok' w c P t := ⟨h.brisk, fun i => (h.costs i).weaken (le i)⟩

local_rules [le, cond, ite, option_elim] BriskCosts

/-- A member of a nonempty set is taken. -/
theorem first? {s : ∀ i, Finset (α i)} {f : ∀ i, α i → Alg (S i) (β i)} (hs : Poly Γ s) (ne : ∀ i, (s i).Nonempty)
    (hf : BriskCosts (Γ.ext α fun i x => x ∈ s i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => c q.1)
      (fun q => P q.1) fun q => f q.1 q.2.1) : BriskCosts Γ ans ok w c P fun i => (first? (s i)).elim (t i) (f i) :=
  have some (p : (Γ.sub fun i => QL.first? (s i) = none).ι) : False := (ne p.1).ne_empty (first?_eq_none.1 p.2)
  option_elim hs.first? ⟨.of_empty some, fun p => (some p).elim⟩
    (hf.le (Ctx.Le.refl.ext.cut .var fun p => mem_of_first? p.2.2))

/-- A better bound for the size of the output. -/
theorem resize (h : BriskCosts Γ ans ok w c P t) (small : Small Γ β P) : BriskCosts Γ ans ok w c P t :=
  ⟨h.brisk.resize_sure small fun i => (h.costs i).sure, h.costs⟩

theorem pure (h : Poly Γ b) (hP : ∀ i, P i (b i)) : BriskCosts Γ ans ok w c P fun i => .pure (b i) :=
  ⟨.pure h, fun i => .pure (hP i)⟩

theorem step {line} (h : Poly Γ b) (hP : ∀ i, P i (b i)) : BriskCosts Γ ans ok w c P fun i => .step line (b i) :=
  ⟨.step line h, fun i => .step (hP i)⟩

theorem ask {q : ∀ i, (S i).Query} (hq : PolyT Γ fun i => InterfaceCode.q (q i)) (h : ∀ i, ok i (q i))
    (small : Small Γ (fun i => (S i).Answer (q i)) fun i => ans i (q i)) :
    BriskCosts Γ ans ok w (fun i => w i (q i)) (fun i => ans i (q i)) fun i => .ask (q i) :=
  ⟨.ask hq small, fun i => .call (h i)⟩

theorem bind (h : BriskCosts Γ ans ok w c P t)
    (hk : BriskCosts (Γ.ext β P) (fun p => ans p.1) (fun p => ok p.1) (fun p => w p.1) (fun p => c' p.1)
      (fun p => Q p.1) fun p => k p.1 p.2.1) :
    BriskCosts Γ ans ok w (fun i => c i + c' i) Q fun i => (t i).bind (k i) :=
  ⟨h.brisk.bind (hk.brisk.extMono fun i => (h.costs i).sure),
    fun i => (h.costs i).bind fun y hy => hk.costs ⟨i, y, hy⟩⟩

/-- The second text makes no call that weighs. -/
theorem last (h : BriskCosts Γ ans ok w c P t)
    (hk : BriskCosts (Γ.ext β P) (fun p => ans p.1) (fun p => ok p.1) (fun p => w p.1) (fun _ => 0)
      (fun p => Q p.1) fun p => k p.1 p.2.1) : BriskCosts Γ ans ok w c Q fun i => (t i).bind (k i) :=
  h.bind (c' := fun _ => 0) hk

/-- The first text has the value `b`, which is known to the second. -/
theorem bind_eq (h : BriskCosts Γ ans ok w c (fun i y => y = b i) t)
    (hk : Poly (Γ.ext β fun i x => x = b i) (fun p => b p.1) → BriskCosts (Γ.ext β fun i x => x = b i)
      (fun p => ans p.1) (fun p => ok p.1) (fun p => w p.1) (fun p => c' p.1) (fun p => Q p.1) fun p => k p.1 (b p.1)) :
    BriskCosts Γ ans ok w (fun i => c i + c' i) Q fun i => (t i).bind (k i) :=
  h.bind (funext (fun p : (Γ.ext β fun i x => x = b i).ι => congrArg (k p.1) p.2.2) ▸
    hk (Poly.var.congr fun p => p.2.2))

/-- A marked line, then the rest. -/
theorem step_let {line} (h : Poly Γ b)
    (hk : BriskCosts (Γ.ext β fun i x => x = b i) (fun p => ans p.1) (fun p => ok p.1) (fun p => w p.1) (fun p => c p.1)
      (fun p => Q p.1) fun p => k p.1 p.2.1) : BriskCosts Γ ans ok w c Q fun i => (Alg.step line (b i)).bind (k i) :=
  ((step (P := fun i x => x = b i) h fun _ => rfl).bind hk).mono fun _ => (Nat.zero_add _).le

local_rules [step_share] BriskCosts

section
variable {f : ∀ i, α i → Alg (S i) (β i)} {P : ∀ i, α i → β i → Prop} (hl : Poly Γ l)
include hl

/-- The calls for the member `x` weigh `d i x`. -/
theorem mapA_sum {d : ∀ i, α i → ℕ}
    (hf : BriskCosts (Γ.ext α fun i x => x ∈ l i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => d q.1 q.2.1) (fun q => P q.1 q.2.1) fun q => f q.1 q.2.1) :
    BriskCosts Γ ans ok w (fun i => ((l i).map (d i)).sum) (fun i => List.Forall₂ (P i) (l i))
      fun i => mapA (l i) (f i) := ⟨.mapA hl hf.brisk, fun i => .mapA_sum (d i) fun x hx => hf.costs ⟨i, x, hx⟩⟩

theorem mapA (hf : BriskCosts (Γ.ext α fun i x => x ∈ l i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => c q.1) (fun q => P q.1 q.2.1) fun q => f q.1 q.2.1) :
    BriskCosts Γ ans ok w (fun i => (l i).length * c i) (fun i => List.Forall₂ (P i) (l i)) fun i => mapA (l i) (f i) :=
  (mapA_sum (d := fun i _ => c i) hl hf).mono (by simp)

end

section
variable [∀ i, DecidableEq (β i)] [∀ i, Enc.Injective (β i)] {f : ∀ i, α i → Alg (S i) (Finset (β i))}
  {v : ∀ i, α i → Finset (β i)}

theorem unionOver {d : ∀ i, α i → ℕ} {U : ∀ i, Finset (β i)} (hl : Poly Γ l)
    (hf : BriskCosts (Γ.ext α fun i x => x ∈ l i) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => d q.1 q.2.1) (fun q y => y = v q.1 q.2.1) fun q => f q.1 q.2.1)
    (mem : ∀ i y, y ∈ U i ↔ ∃ x ∈ l i, y ∈ v i x) :
    BriskCosts Γ ans ok w (fun i => ((l i).map (d i)).sum) (fun i V => V = U i) fun i => unionOver (l i) (f i) := by
  refine (mapA_sum (P := fun i x y => y = v i x) hl hf).last (pure
    ((Poly.var.list_toFinset.finset_biUnion (f := fun _ => id) .var).congr fun _ => biUnion_eq_foldr _)
    fun ⟨i, _, all⟩ => ?_)
  obtain rfl := all.eq_map
  ext
  simp [← biUnion_eq_foldr, mem]

/-- The union of the sets that are computed for the members of `s`. -/
theorem biUnion {s : ∀ i, Finset (α i)} (hs : Poly Γ s)
    (hf : BriskCosts (Γ.ext α fun i x => x ∈ elems (s i)) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1)
      (fun q => c q.1) (fun q y => y = v q.1 q.2.1) fun q => f q.1 q.2.1) :
    BriskCosts Γ ans ok w (fun i => (s i).card * c i) (fun i U => U = (s i).biUnion (v i))
      fun i => Alg.unionOver (elems (s i)) (f i) :=
  (unionOver (d := fun i _ => c i) hs.finset_elems hf (by simp)).mono (by simp)

end

/-- A round keeps `I` and lowers `m`, or it ends the loop with `P`. -/
theorem loop {body : ∀ i, α i → Alg (S i) (α i ⊕ β i)} (I : ∀ i, α i → Prop) (m : ∀ i, α i → ℕ) (hs : Poly Γ a)
    (small : Small Γ α I) (hm : PBd Γ fun i => m i (a i)) (start : ∀ i, I i (a i))
    (hb : BriskCosts (Γ.ext α I) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => c q.1)
      (fun q => Sum.elim (fun s => I q.1 s ∧ m q.1 s < m q.1 q.2.1) (P q.1)) fun q => body q.1 q.2.1) :
    BriskCosts Γ ans ok w (fun i => (m i (a i) + 1) * c i) P fun i => .loop (body i) (a i) :=
  ⟨.loop_measure I m hs hb.brisk small hm start fun i s _ h => (hb.costs ⟨i, s, h⟩).sure _,
    fun i => .loop_measure (I i) (m i) (start i) fun s h => hb.costs ⟨i, s, h⟩⟩

/-- `c i` calls weigh `c i * c' i` if each weighs `c' i`. -/
theorem scale (h : BriskCosts Γ ans ok (fun _ _ => 1) c P t) :
    BriskCosts Γ ans ok (fun i _ => c' i) (fun i => c i * c' i) P t :=
  ⟨h.brisk, fun i => (h.costs i).scale (fun _ _ => (one_mul _).ge) zero_le⟩

variable {cor : ∀ i, AllowedAnswers (R i)} {good : ∀ i, (R i).Query → Prop}

/-- The calls are carried out by the texts `u i q`. -/
theorem subst {v : ∀ i, (R i).Query → ℕ} {t : ∀ i, Alg (R i) (β i)} {u : ∀ i q, Alg (S i) ((R i).Answer q)}
    (h : BriskCosts Γ cor good v c P t)
    (hu : BriskCosts (Γ.query R good) (fun q => ans q.1) (fun q => ok q.1) (fun q => w q.1) (fun q => v q.1 q.2.1)
      (fun q => cor q.1 q.2.1) fun q => u q.1 q.2.1) (event : ∀ i q, (u i q).Event) :
    BriskCosts Γ ans ok w c P fun i => (t i).subst (u i) :=
  ⟨h.brisk.subst (hu.brisk.extMono fun i => (h.costs i).asks)
    (fun i q asked => (hu.costs ⟨i, q, (h.costs i).asks q asked⟩).sure) event,
    fun i => (h.costs i).subst fun q hq => hu.costs ⟨i, q, hq⟩⟩

/-- Recursion on short data, for a text that calls nothing but itself: the calls go down in rank and weigh less than
the query. -/
theorem recurse {body : ∀ i q, Alg (S i ⊞ R i) ((R i).Answer q)} (rank v d : ∀ i, (R i).Query → ℕ) {m D : Γ.ι → ℕ}
    (hb : BriskCosts (Γ.query R good) (fun q => (ans q.1).add (cor q.1))
      (fun q => Sum.elim (fun _ => False) fun x => good q.1 x ∧ rank q.1 x < rank q.1 q.2.1)
      (fun q => Sum.elim 0 (v q.1)) (fun q => d q.1 q.2.1) (fun q => cor q.1 q.2.1) fun q => body q.1 q.2.1)
    (light : ∀ i q, good i q → d i q < v i q) (hm : PBd Γ m) (small : ∀ i q, good i q → (InterfaceCode.q q).size ≤ m i)
    {x : ∀ i, (R i).Query} (hx : PolyT Γ fun i => InterfaceCode.q (x i)) (ox : ∀ i, good i (x i)) (hD : PBd Γ D)
    (deep : ∀ i, rank i (x i) < D i) (hv : PBd Γ fun i => v i (x i)) :
    BriskCosts Γ ans ok w c (fun i => cor i (x i)) fun i => recurse (R i) (body i) (D i) (x i) := by
  refine ⟨.recurse v (fun i q hq => (hb.costs ⟨i, q, hq⟩).toAbides)
    hb.brisk hm small (fun _ i q hq => ?_) hx ox hD deep hv, fun i => .of_silent
      (Spends.recurse (L := .on (ans i)) (p := 0) (τ := 0) (T := v i)
        (fun q hq => (hb.costs ⟨i, q, hq⟩).le (light i q hq).le) (ox i) (deep i)).toAbides⟩
  exact (add_le_add_left (hb.costs ⟨i, q, hq⟩).total _).trans (by exact_mod_cast light i q hq)

end BriskCosts

/-- `keep h ← run`: the next part of the text is carried out as `run : Course ..` says, without calls that weigh, and
from then on `h` reads its value. -/
macro "keep " h:ident " ← " run:term : tactic => `(tactic| (refine .first $run ?_; keep $h))

end QL
