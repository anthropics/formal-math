/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Comb.List.Basic
import QL.Run.Long.Library.Lists.Tables
import QL.Run.Texts.Unroll
import QL.Run.Long.Rules.Shared
public import QL.Run.Long.Rules.Basic

/-! # Long data: divide and conquer, halving of lists -/

public section

namespace QL

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T D : Γ.ι → ℕ} {α β Q A : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (β i)] [∀ i, Enc (Q i)] [∀ i, Enc (A i)] {l : ∀ i, List (α i)}

/-- The work at a node `q` of a recursion with two children `L q`, `R q`, in time `τ q`. -/
structure NodeSteps (Γ : Ctx) (M : Γ.ι → ℕ∞) {Q A : Γ.ι → Type} [∀ i, Enc (Q i)] [∀ i, Enc (A i)] (f : ∀ i, Q i → A i)
    (ok stop : ∀ i, Q i → Prop) (L R : ∀ i, Q i → Q i) (τ : ∀ i, Q i → ℕ) : Prop where
  /-- Whether the node is a leaf. -/
  test : Lng (Γ.hid Q ok) (fun p => [enc p.2.1.val]) (fun p => τ p.1 p.2.1.val) (fun p => M p.1)
    fun p => stop p.1 p.2.1.val
  /-- The value at a leaf. -/
  base : Lng (Γ.hid Q fun i q => ok i q ∧ stop i q) (fun p => [enc p.2.1.val]) (fun p => τ p.1 p.2.1.val)
    (fun p => M p.1) fun p => f p.1 p.2.1.val
  /-- The first child. -/
  left : Lng (Γ.hid Q fun i q => ok i q ∧ ¬stop i q) (fun p => [enc p.2.1.val]) (fun p => τ p.1 p.2.1.val)
    (fun p => M p.1) fun p => L p.1 p.2.1.val
  /-- The second child; the value at the first child is known. -/
  right : Lng (Γ.hid Q fun i q => ok i q ∧ ¬stop i q) (fun p => [enc (f p.1 (L p.1 p.2.1.val)), enc p.2.1.val])
    (fun p => τ p.1 p.2.1.val) (fun p => M p.1) fun p => R p.1 p.2.1.val
  /-- The value from the values at the children. -/
  glue : Lng (Γ.hid Q fun i q => ok i q ∧ ¬stop i q)
    (fun p => [enc (f p.1 (R p.1 p.2.1.val)), enc (f p.1 (L p.1 p.2.1.val)), enc p.2.1.val])
    (fun p => τ p.1 p.2.1.val) (fun p => M p.1) fun p => f p.1 p.2.1.val

namespace NodeSteps

open Alg

variable {f : ∀ i, Q i → A i} {ok stop : ∀ i, Q i → Prop} {L R : ∀ i, Q i → Q i} {τ : ∀ i, Q i → ℕ} {x : ∀ i, Q i}

/-- The weight of a node of depth `d` with the time `t`. -/
private def weight (d t : ℕ) : ℕ := (d + 1) * (3 * (t - 1)) + 2

private theorem lt_weight {d t : ℕ} (pos : 0 < t) : t < weight d t := by
  rw [weight, add_one_mul]
  omega

private theorem weight_add {d d₁ d₂ t t₁ t₂ : ℕ} (h₁ : d₁ < d) (h₂ : d₂ < d) (pos₁ : 0 < t₁) (pos₂ : 0 < t₂)
    (long : 2 < t) (split : t₁ + t₂ ≤ t + 1) : t + (weight d₁ t₁ + weight d₂ t₂) < weight d t := by
  have first : (d₁ + 1) * (3 * (t₁ - 1)) ≤ d * (3 * (t₁ - 1)) := Nat.mul_le_mul_right _ h₁
  have second : (d₂ + 1) * (3 * (t₂ - 1)) ≤ d * (3 * (t₂ - 1)) := Nat.mul_le_mul_right _ h₂
  have both : d * (3 * (t₁ - 1)) + d * (3 * (t₂ - 1)) ≤ d * (3 * (t - 1)) := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  simp only [weight, add_one_mul d]
  omega

omit [∀ i, Enc (Q i)] in
/-- A case of the nodes. -/
private theorem le_case {P : ∀ i, Q i → Prop} : ((Γ.hid Q ok).sub fun p => P p.1 p.2.1.val).Le
    (Γ.hid Q fun i q => ok i q ∧ P i q) fun p => ⟨p.1.1, ⟨p.1.2.1.val⟩, p.1.2.2, p.2⟩ :=
  Ctx.Le.refl.ext.sub.hide ..

/-- The values fit into the time and the memory of their nodes. -/
private theorem sizes (h : NodeSteps Γ M f ok stop L R τ) :
    (Fit (Γ.hid Q ok) (fun p => τ p.1 p.2.1.val) fun p => leafCount (f p.1 p.2.1.val)) ∧
      Fit (Γ.hid Q ok) (fun p => M p.1) fun p => leafCount (f p.1 p.2.1.val) :=
  ⟨.cases (fun p => em (stop p.1 p.2.1.val)) (h.base.size.le le_case) (h.glue.size.le le_case),
    .cases (fun p => em (stop p.1 p.2.1.val)) (h.base.sizeM.le le_case) (h.glue.sizeM.le le_case)⟩

/-- Divide and conquer. The weight `wt q` pays for the work at `q` and for the weights of its children. -/
theorem divide (h : NodeSteps Γ M f ok stop L R τ) (rank wt : ∀ i, Q i → ℕ) (hD : PBd Γ D)
    (le : ∀ i q, ok i q → rank i q < D i)
    (children : ∀ i q, ok i q → ¬stop i q → ∀ q', q' = L i q ∨ q' = R i q →
      ok i q' ∧ rank i q' < rank i q ∧ τ i q' ≤ τ i q)
    (pays : ∀ i q, ok i q → τ i q < wt i q ∧ (¬stop i q → τ i q + (wt i (L i q) + wt i (R i q)) < wt i q))
    (hx : Lng Γ V T M x) (ox : ∀ i, ok i (x i)) (hT : Fit Γ (fun i => T i) fun i => wt i (x i)) :
    Lng Γ V T M fun i => f i (x i) := by
  classical
  have ⟨time, room⟩ := h.sizes
  let calls i : Interface := noInterface ⊞ bigSig (Q i) fun _ => A i
  let values i : AllowedAnswers (calls i) := AllowedAnswers.add ⊤ (graph (S := bigSig (Q i) fun _ => A i) (f i))
  let body i q : Alg (calls i) (A i) := if stop i q then .pure (f i q) else
    (ask (S := calls i) (.inr (L i q))).bind fun _ => (ask (S := calls i) (.inr (R i q))).bind fun _ => .pure (f i q)
  let Inner := Γ.hid Q fun i q => ok i q ∧ ¬stop i q
  have call {y : ∀ p : Inner.ι, Q p.1} {W} (hy : Lng Inner W (fun p => τ _ p.2.1.val) (fun p => M p.1) y)
      (child : ∀ p, y p = L _ p.2.1.val ∨ y p = R _ p.2.1.val) {k : ∀ p : Inner.ι, Alg (calls p.1) (A p.1)}
      (rest : Paced Inner (fun p => enc (f _ (y p)) :: W p) (fun p => τ _ p.2.1.val) (fun p => M p.1)
        (fun p => values p.1) k) :
      Paced Inner W (fun p => τ _ p.2.1.val) (fun p => M p.1) (fun p => values p.1) fun p =>
        (ask (S := calls p.1) (.inr (y p))).bind fun _ => k p := by
    have good (p : Inner.ι) := children _ _ p.2.2.1 p.2.2.2 _ (child p)
    have there : Inner.Le (Γ.hid Q ok) _ := Ctx.Le.refl.ext.hide y fun p => (good p).1
    have read : Fit Inner (fun p => τ _ p.2.1.val) fun p => leafCount (f _ (y p)) :=
      (time.le there).mono_le fun p => Nat.cast_le.2 (good p).2.2
    refine (Paced.call (Γ := Inner) (S := fun _ => noInterface) (A := fun p _ => A p.1) (ans := fun p => values p.1) hy
      (.of_fit read fun _ _ (e : _ = _) => e ▸ le_rfl)
      (.of_fit (room.le there) fun _ _ (e : _ = _) => e ▸ le_rfl)).bind ?_
    exact rest.weaken.congrV fun p => congrArg (enc · :: W p.1) (Eq.symm p.2.2)
  have inner := call h.left (fun _ => .inl rfl) (call h.right (fun _ => .inr rfl) (.long h.glue))
  have run i q (good : ok i q) : Yields (values i) (Sum.elim ⊥ fun q' => ok i q' ∧ rank i q' < rank i q)
      (Sum.elim 0 (wt i)) (body i q) (f i q) (wt i q - (τ i q + 1)) := by
    unfold body
    split_ifs with leaf
    · exact .pure
    · have asks q' (child : q' = L i q ∨ q' = R i q) := Yields.ask (ans := values i) (q := .inr q') (x := f i q')
        (ok := Sum.elim ⊥ fun q' => ok i q' ∧ rank i q' < rank i q) (w := Sum.elim 0 (wt i))
        ⟨(children i q good leaf q' child).1, (children i q good leaf q' child).2.1⟩ fun _ => .rfl
      have second := (asks _ (.inr rfl)).bind (k := fun _ => .pure (f i q)) (.pure (c := 0))
      refine ((asks _ (.inl rfl)).bind second).mono ?_
      exact Nat.le_sub_of_add_le' ((Nat.add_right_comm ..).trans_le ((pays i q good).2 leaf))
  have levels := Paced.fix (body := body) rank wt τ hD le
    (.iteLong h.test (.long (h.base.le le_case)) (inner.le le_case))
    (fun i q good _ asked => (run i q good).asks _ asked)
    (fun i q good => (run i q good).sure) fun i q good => (add_le_add_right (run i q good).total _).trans
      (by exact_mod_cast (Nat.add_sub_cancel' (pays i q good).1).le)
  have plain i k : ∀ q, (unroll (body i) k q).Unmarked := by
    induction k with
    | zero => exact fun _ _ => trivial
    | succ k ih => exact fun q => .answer (by unfold body; split_ifs <;> simp) ih
  exact (Paced.share hx ((levels.le (Ctx.Le.refl.hide x ox)).monoT hT).only).toLng_plain (fun i =>
    (Yields.recurse (fun q good => (run i q good).mono (Nat.sub_le ..)) nofun (ox i) (le i _ (ox i))).sure)
    fun i => plain i ..

/-- The children are half as long, and the time is additive. -/
theorem divide_halves (h : NodeSteps Γ M f ok stop L R τ) (len : ∀ i, Q i → ℕ) (hD : PBd Γ D)
    (le : ∀ i q, ok i q → len i q ≤ 2 ^ D i) (long : ∀ i q, len i q < τ i q)
    (more : ∀ i q, ok i q → ¬stop i q → 1 < len i q)
    (children : ∀ i q, ok i q → ¬stop i q → ∀ q', q' = L i q ∨ q' = R i q → ok i q' ∧ len i q' ≤ (len i q + 1) / 2)
    (split : ∀ i q, ok i q → ¬stop i q → τ i (L i q) + τ i (R i q) ≤ τ i q + 1)
    (hx : Lng Γ V T M x) (ox : ∀ i, ok i (x i)) (hT : Fit Γ (fun i => T i) fun i => τ i (x i)) :
    Lng Γ V T M fun i => f i (x i) := by
  have depth i q (good : ok i q) : Nat.clog 2 (len i q) ≤ D i := (Nat.clog_le_iff_le_pow one_lt_two).2 (le i q good)
  have pos i q : 0 < τ i q := Nat.zero_lt_of_lt (long i q)
  have down i q (good : ok i q) (inner : ¬stop i q) q' (child : q' = L i q ∨ q' = R i q) :
      Nat.clog 2 (len i q') < Nat.clog 2 (len i q) := by
    rw [Nat.clog_of_two_le one_lt_two (more i q good inner)]
    exact Nat.lt_succ_of_le (Nat.clog_mono_right _ (children i q good inner q' child).2)
  refine h.divide (fun i q => Nat.clog 2 (len i q)) (fun i q => weight (Nat.clog 2 (len i q)) (τ i q))
    (hD.add (.const 1)) (fun i q good => Nat.lt_succ_of_le (depth i q good)) ?children
    (fun i q good => ⟨lt_weight (pos i q), fun inner => ?pays⟩) hx ox
    ((((hT.mul (.const 3)).mul (hD.add (.const 1))).add (.const 2)).of_le fun i => ?total)
  case children =>
    refine fun i q good inner q' child => ⟨(children i q good inner q' child).1, down i q good inner q' child, ?_⟩
    have both : τ i (L i q) + τ i (R i q) ≤ τ i q + 1 := split i q good inner
    have first : 0 < τ i (L i q) := pos ..
    have second : 0 < τ i (R i q) := pos ..
    obtain rfl | rfl := child <;> omega
  case pays =>
    exact weight_add (down i q good inner _ (.inl rfl)) (down i q good inner _ (.inr rfl)) (pos ..) (pos ..)
      ((Nat.succ_le_of_lt (more i q good inner)).trans_lt (long i q)) (split i q good inner)
  case total => exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.succ_le_succ (depth i _ (ox i))) (by omega)) 2

end NodeSteps

private theorem Lng.halves (h : Lng Γ V T M l) (lg : PBd Γ fun i => (l i).length.log2) :
    (Lng Γ V T M fun i => (l i).length ≤ 1) ∧ (Lng Γ V T M fun i => (l i).firstHalf) ∧
      Lng Γ V T M fun i => (l i).secondHalf :=
  have len := h.length lg
  have short := lg.leafCount_of_log2 fun _ => le_rfl
  ⟨len.app (f := fun _ n => n ≤ 1) short (by poly),
    len.load (f := fun i n => (l i).take ((n + 1) / 2)) short (h.weaken.take (by poly)),
    len.load (f := fun i n => (l i).drop ((n + 1) / 2)) short (h.weaken.drop (by poly))⟩

/-- `f q` is computed from its values at the two halves of `q` in time `τ q`, which is additive. -/
theorem Lng.halve {f : ∀ i, List (α i) → β i} (τ : ∀ i, List (α i) → ℕ) (hl : Lng Γ V T M l)
    (lg : PBd Γ fun i => (l i).length.log2) (read : ∀ i q, leafCount q ≤ τ i q)
    (add : ∀ i u v, τ i u + τ i v ≤ τ i (u ++ v) + 1) (hT : Fit Γ (fun i => T i) fun i => τ i (l i))
    (base : Lng (Γ.hid (fun i => List (α i)) fun i q => q <:+: l i ∧ q.length ≤ 1) (fun p => [enc p.2.1.val])
      (fun p => τ p.1 p.2.1.val) (fun p => M p.1) fun p => f p.1 p.2.1.val)
    (glue : Lng (Γ.hid (fun i => List (α i)) fun i q => q <:+: l i ∧ ¬q.length ≤ 1)
      (fun p => [enc (f p.1 p.2.1.val.secondHalf), enc (f p.1 p.2.1.val.firstHalf)])
      (fun p => τ p.1 p.2.1.val) (fun p => M p.1) fun p => f p.1 p.2.1.val) : Lng Γ V T M fun i => f i (l i) := by
  have cut {P : ∀ i, List (α i) → Prop} (sub : ∀ i q, P i q → q <:+: l i) :=
    halves (Γ := Γ.hid _ P) (V := fun p => [enc p.2.1.val]) (T := fun p => τ p.1 p.2.1.val) (l := fun p => p.2.1.val)
      (var (.of_nat_le fun p => (read ..).trans (Nat.le_succ _))
        (hl.sizeM.weaken.of_le fun p => leafCount_le_of_sublist (sub _ _ p.2.2).sublist))
      (lg.weaken.log2_mono fun p => (sub _ _ p.2.2).length_le)
  have steps : NodeSteps Γ M f (fun i q => q <:+: l i) (fun _ q => q.length ≤ 1) (fun _ => List.firstHalf)
      (fun _ => List.secondHalf) τ :=
    { test := (cut fun _ _ => id).1
      base
      left := (cut fun _ _ => And.left).2.1
      right := (cut fun _ _ => And.left).2.2.tail
      glue := glue.pick [0, 1] (by decide) fun _ => .cons rfl (.cons rfl .nil) }
  refine steps.divide_halves (fun _ => List.length) (lg.add (.const 1))
    (fun _ _ part => part.length_le.trans Nat.lt_log2_self.le) (fun i q => (length_lt_leafCount q).trans_le (read i q))
    (fun _ _ _ => not_le.1) ?_ (fun i q _ _ => by simpa using add i q.firstHalf q.secondHalf) hl
    (fun _ => List.infix_rfl) hT
  rintro i q part - _ (rfl | rfl)
  · exact ⟨(q.take_prefix _).isInfix.trans part, List.length_take_le ..⟩
  · exact ⟨(q.drop_suffix _).isInfix.trans part, List.length_secondHalf_le q⟩

end QL
