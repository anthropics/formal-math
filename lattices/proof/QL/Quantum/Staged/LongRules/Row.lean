/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Stream.Rules.Moves
public import QL.Quantum.Staged.LongRules.Basic
import QL.Quantum.Uniform.Rules
import QL.Quantum.Stages.Rules.Mat

/-! # Long rows of cells: operations on two places that are computed from the number of the step -/

public section

namespace QL

open Matrix Staged

namespace Lay

variable {A B X : Type} {n : ℕ} {x : A → ℕ → X} {γ : Lay A}

/-- `n` work cells that hold `x a 0, x a 1, …`, above the trash of `γ`. -/
@[expose] def row [Enc X] (n : ℕ) (x : A → ℕ → X) (γ : Lay A) : Lay A :=
  ⟨n, γ.g, fun a k => code (enc (x a k)), γ.trash⟩

theorem InjOn.row [Enc X] {O : A → Prop} (inj : γ.InjOn O) (flat : γ.w = 0) : (row n x γ).InjOn O :=
  fun a a' _ trash => inj a a' (by simp [comap, flat]) trash

/-- `c a` is put on top of the trash as `κ` says. -/
@[expose] def leave (γ : Lay A) (κ : Lay B) (c : A → B) : Lay A := (γ.prod κ).comap fun a => (a, c a)

theorem leave_flat {κ : Lay B} {c : A → B} {O : A → Prop} (hκ : κ.w = 0) (h : γ.w = 0 ∧ γ.InjOn O) :
    (γ.leave κ c).w = 0 ∧ (γ.leave κ c).InjOn O :=
  ⟨by simp [leave, comap, prod, h.1, hκ], fun a a' _ trash => h.2 a a' (by simp [comap, h.1]) fun k (hk : k < γ.g) => by
    simpa [leave, comap, prod, hk] using trash k (Nat.lt_add_right _ hk)⟩

theorem Tidy.leave {I J L : Type} {π : J → I} {A B : J → Type} {γ : ∀ j, Lay (A j)} {κ : ∀ j, Lay (B j)}
    {c : ∀ j, A j → B j} {O : ∀ j, A j → Prop} {v : ∀ j, A j → L → Bool} {g : I → ℕ} (hγ : Tidy π γ O v)
    (hκ : Tidy π (fun j => (κ j).comap (c j)) O v) (size : ∀ j a, O j a → (γ j).w = 0 ∧ (γ j).g = g (π j)) :
    Tidy π (fun j => (γ j).leave (κ j) (c j)) O v := prod (b := fun _ a => a) (w := 0) hγ hκ size

/-- The row as `i` cells, a block `μ` of `o` cells, which may have put cells on the trash, and the other cells. -/
private theorem same_split [Enc X] {i o : ℕ} {μ : Lay B} {a : A} {b : B} {y : A → ℕ → X} {γ' : Lay A} (le : i + o ≤ n)
    (w : μ.w = o) (g : γ'.g = γ.g + μ.g) (outside : ∀ k, k < i ∨ i + o ≤ k → y a k = x a k)
    (inside : ∀ k < o, μ.work b k = code (enc (y a (i + k))))
    (trash : ∀ k < γ'.g, γ'.trash a k = if k < γ.g then γ.trash a k else μ.trash b (k - γ.g)) :
    (row n y γ').Same a (((row i x γ).comap fun _ : Unit => a).prod
      (μ.prod (row (n - (i + o)) (fun _ k => x a (i + o + k)) unit))) ((), b, ()) := by
  refine ⟨g, fun _ k _ => congrArg₂ and (decide_eq_decide.2 ?_) (congrFun ?_ _), fun _ k hk => ?_⟩
  · simp only [row, prod, comap, w]
    omega
  · simp only [row, prod, comap, w]
    split_ifs with left middle
    · rw [outside k (.inl left)]
    · rw [inside _ middle, Nat.add_sub_cancel' (by omega)]
    · rw [outside k (.inr (by omega)), show i + o + (k - i - o) = k by omega]
  · change k < γ'.g at hk
    simp only [row, prod, comap, trash k hk]
    split_ifs <;> first | rfl | omega

end Lay

/-- The contents of the places `i` and `j` are replaced. -/
@[expose] def replaced {X : Type} (F : X × X → X × X) (i j : ℕ) (x : ℕ → X) : ℕ → X :=
  Function.update (Function.update x i (F (x i, x j)).1) j (F (x i, x j)).2

section
variable {A X : Type} (F : ℕ → X × X → X × X) (i o : ℕ → ℕ)

/-- The contents after `s` steps; step `s` applies `F s` to the places `i s` and `i s + o s + 1`. -/
@[expose] def evolve (x : ℕ → X) : ℕ → ℕ → X
  | 0 => x
  | s + 1 => replaced (F s) (i s) (i s + o s + 1) (evolve x s)

variable (x : A → ℕ → X)

/-- After step `s` its two places are held. -/
abbrev Row.bothHeld [Enc X] (s : ℕ) : Staged A A :=
  (holds fun a => enc (evolve F i o (x a) (s + 1) (i s))) ⨾
    holds fun a => enc (evolve F i o (x a) (s + 1) (i s + o s + 1))

/-- The trash after `s` steps, each of which leaves `κ` of the old contents of its two places. -/
@[expose] def Lay.history (γ : Lay A) (κ : Lay (X × X)) : ℕ → Lay A
  | 0 => γ
  | s + 1 => (history γ κ s).leave κ fun a => (evolve F i o (x a) s (i s), evolve F i o (x a) s (i s + o s + 1))

variable {F i o x} {κ : Lay (X × X)} {γ : Lay A}

theorem Lay.history_flat {O : A → Prop} (hκ : κ.w = 0) (h : γ.w = 0 ∧ γ.InjOn O) :
    ∀ s, (γ.history F i o x κ s).w = 0 ∧ (γ.history F i o x κ s).InjOn O
  | 0 => h
  | s + 1 => leave_flat hκ (history_flat hκ h s)

/-- Steps that leave nothing. -/
theorem Lay.history_unit : ∀ s, (γ.history F i o x (unit.comap fun _ => ()) s).g = γ.g ∧
    ∀ a, ∀ k < γ.g, (γ.history F i o x (unit.comap fun _ => ()) s).trash a k = γ.trash a k
  | 0 => ⟨rfl, fun _ _ _ => rfl⟩
  | s + 1 => ⟨(history_unit s).1, fun a k hk =>
    (ite_eq_left ((history_unit s).1 ▸ hk)).trans ((history_unit s).2 a k hk)⟩

variable {m S : ℕ} {y z : ℕ → X} (below : ∀ s < S, i s + o s + 1 < m)
include below

/-- The places from `m` on are idle. -/
theorem evolve_piecewise {s} (hs : s ≤ S) : evolve F i o (fun k => if k < m then y k else z k) s =
    fun k => if k < m then evolve F i o y s k else z k := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have := below s hs
    funext k
    simp only [evolve, ih (Nat.le_of_succ_le hs), replaced, Function.update_apply]
    grind

theorem Lay.history_piecewise {u : A → ℕ → X} {s} (hs : s ≤ S) :
    γ.history F i o (fun a k => if k < m then x a k else u a k) κ s = γ.history F i o x κ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have := below s hs
    simp only [history, ih (Nat.le_of_succ_le hs), evolve_piecewise below (Nat.le_of_succ_le hs), this,
      show i s < m by omega, ite_true]

end

/-- A pass over the pairs of places `k` and `k + o + 1`. -/
theorem evolve_far {X : Type} (F : X × X → X × X) (x : ℕ → X) {o s : ℕ} (hs : s ≤ o + 1) (k : ℕ) :
    evolve (fun _ => F) id (fun _ => o) x s k = if k < s then (F (x k, x (k + o + 1))).1
      else if o + 1 ≤ k ∧ k < o + 1 + s then (F (x (k - (o + 1)), x k)).2 else x k := by
  induction s generalizing k with
  | zero => simp [evolve]
  | succ s ih =>
    simp only [evolve, replaced, Function.update_apply, ih (Nat.le_of_succ_le hs), id]
    grind

private theorem swap_near (i o : ℕ) :
    Equiv.swap (i + 1) (i + o + 1) i = i ∧ Equiv.swap (i + 1) (i + o + 1) (i + 1) = i + o + 1 :=
  ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_left ..⟩

private theorem replaced_swap {X : Type} (F : X × X → X × X) (i o : ℕ) (x : ℕ → X) :
    replaced F i (i + 1) (x ∘ Equiv.swap (i + 1) (i + o + 1)) =
      replaced F i (i + o + 1) x ∘ Equiv.swap (i + 1) (i + o + 1) := funext fun k => by
  simp only [replaced, Function.comp, Function.update_apply, Equiv.swap_apply_def]
  grind

/-- The pairs of short contents to which `F` is applied and whose replacements are short. -/
abbrev Pairs {X : Type} (P : X → Prop) (ok : X × X → Prop) (F : X × X → X × X) : Type :=
  {d : {x // P x} × {x // P x} // ok (d.1, d.2) ∧ P (F (d.1, d.2)).1 ∧ P (F (d.1, d.2)).2}

variable [Extra]
  {rev : Prop} {Q : QCtx} {N n e i o : Q.par.ι → ℕ} {R : Q.par.ι → ℕ∞} {T X : Q.all.ι → Type} [∀ j, Enc (X j)]
  [∀ j, Enc.Injective (X j)] {P : ∀ j, X j → Prop} {O : ∀ j, T j → Prop} {x y : ∀ j, T j → ℕ → X j}
  {γ γ' : ∀ j, Lay (T j)}

/-- Rows of `n` cells are moved. -/
private abbrev RowWalk (rev : Prop) (Q : QCtx) (N : Q.par.ι → ℕ) (R : Q.par.ι → ℕ∞) (e n : Q.par.ι → ℕ)
    {T X : Q.all.ι → Type} [∀ j, Enc (X j)] (O : ∀ j, T j → Prop) (x : ∀ j, T j → ℕ → X j) (γ : ∀ j, Lay (T j))
    (y : ∀ j, T j → ℕ → X j) (γ' : ∀ j, Lay (T j)) : Prop :=
  LStg Q rev N R e (fun j => .row (n (Q.π j)) (x j) (γ j)) O (fun j => .row (n (Q.π j)) (y j) (γ' j)) O
    fun _ => .map id

open Classical in
/-- A uniform circuit replaces the contents `d` of two cells by `F d` and leaves `κ d` on the trash. -/
abbrev TwoCells (Q : QCtx) {X : Q.all.ι → Type} [∀ j, Enc (X j)] (P : ∀ j, X j → Prop) [∀ j, Fintype {x // P j x}]
    (ok : ∀ j, X j × X j → Prop) (F : ∀ j, X j × X j → X j × X j) (κ : ∀ j, Lay (X j × X j)) : Prop :=
  LOp Q (fun _ => 2) (fun _ => 0) (fun _ => 2)
    (fun j => (Lay.cell.prod .cell).comap fun d : Pairs (P j) (ok j) (F j) => (d.1.1.1, d.1.2.1))
    (fun j => ((κ j).prod (Lay.cell.prod .cell)).comap fun d : Pairs (P j) (ok j) (F j) =>
      ((d.1.1.1, d.1.2.1), F j (d.1.1, d.1.2))) fun _ => 1

namespace TwoCells

variable (hQ : Q.Fine) (hP : Q.Reg fun j => {x // P j x}) [∀ j, Fintype {x // P j x}] {ok : ∀ j, X j × X j → Prop}
  {F : ∀ j, X j × X j → X j × X j}
include hQ hP

omit hQ hP [∀ j, Enc.Injective (X j)] in
theorem weakenPar {κ : ∀ j, Lay (X j × X j)} (h : TwoCells Q P ok F κ) {K : Q.par.ι → Type} [∀ i, Enc (K i)]
    {R : ∀ i, K i → Prop} :
    TwoCells (Q.extPar K R) (fun j => P j.1) (fun j => ok j.1) (fun j => F j.1) fun j => κ j.1 := by
  classical
  exact LJob.weakenPar h

open Classical in
/-- The contents are joined in one cell, and the new ones are parted. What is left on the trash is `k d`, laid as `κ₀`;
`k d` and `F d` determine `d`. -/
private theorem through {κ : ∀ j, Lay (X j × X j)} {K : Q.all.ι → Type} [∀ j, Fintype (K j)] (κ₀ : ∀ j, Lay (K j))
    [∀ j, (κ₀ j).Faithful] (k : ∀ j, Pairs (P j) (ok j) (F j) → K j) (flat : ∀ j, (κ₀ j).w = 0)
    (left : ∀ j, ((κ j).comap fun d : Pairs (P j) (ok j) (F j) => (d.1.1.1, d.1.2.1)) = (κ₀ j).comap (k j))
    (inj : ∀ j, Function.Injective fun d => (k j d, F j (d.1.1, d.1.2)))
    (h : LOp Q (fun _ => 2) (fun _ => 0) (fun _ => 2) (fun j => (.cell : Lay (Pairs (P j) (ok j) (F j))))
      (fun j => ((κ j).prod .cell).comap fun d : Pairs (P j) (ok j) (F j) => ((d.1.1.1, d.1.2.1), F j (d.1.1, d.1.2)))
      fun _ => 1) : TwoCells Q P ok F κ := by
  let D j := Pairs (P j) (ok j) (F j)
  let f j (d : D j) : {x // P j x} × {x // P j x} := (⟨_, d.2.2.1⟩, ⟨_, d.2.2.2⟩)
  have joined : LOp Q (fun _ => 2) (fun _ => 0) (fun _ => 2)
      (fun j => (Lay.cell.prod .cell).comap fun d : D j => (d.1.1.1, d.1.2.1)) (fun j => .cell) fun _ => 1 :=
    LJob.restrict ((LOpX.join hQ hP hP).mono (fun _ => le_rfl) (fun _ => zero_le) fun _ => le_rfl)
      (fun _ => Subtype.val) (fun _ => Subtype.val_injective) (fun _ => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
      (fun _ => ⟨rfl, fun _ _ _ => rfl, nofun⟩) (fun _ => le_rfl) fun _ => one_le_two
  have parted := ((LOpX.split hQ hP hP).under (γ := κ₀) flat).mono
    (N' := fun _ => 2) (fun _ => le_rfl) (fun _ => zero_le) fun _ => le_rfl
  have w j : (κ j).w = (κ₀ j).w := congrArg Lay.w (left j)
  have g j : (κ j).g = (κ₀ j).g := congrArg Lay.g (left j)
  have trash j (d : D j) : (κ j).trash (d.1.1.1, d.1.2.1) = (κ₀ j).trash (k j d) := congrArg (·.trash d) (left j)
  refine (joined.relay h).relay (LJob.restrict (parted.congr fun _ => one_kronecker_one) (fun j d => (k j d, f j d))
    (fun j _ _ e => inj j (congrArg (Prod.map id (Prod.map Subtype.val Subtype.val)) e)) (fun j => ?_) (fun j => ?_)
    h.tgt_le fun j => (congrArg (· + 2) ((w j).trans (flat j))).le)
  all_goals
    refine ⟨congrArg (· + _) (g j), fun _ _ _ => ?_, fun _ _ _ => ?_⟩ <;>
      simp only [Lay.comap, Lay.prod, w, g, trash, flat, Nat.not_lt_zero, ite_false] <;> rfl

/-- The old contents are put on the trash. -/
theorem replacing (hF : Poly (Q.all.ext (fun j => X j × X j) ok) fun p => F p.1 p.2.1) :
    TwoCells Q P ok F fun _ => .junk := by
  classical
  let D j := Pairs (P j) (ok j) (F j)
  have reg : Q.Reg D := have ⟨_, hm, le⟩ := hP.prod hP; .of_le hm fun j d _ => le j d.1 trivial
  have pair : Poly (Q.on D) fun p => (p.2.1.1.1.1, p.2.1.1.2.1) := Poly.var.of_enc fun _ => rfl
  have computed := LOpX.remark (N := fun _ => 2) (S := fun _ => 0) (c := fun _ => id)
    (f := fun j d => F j (d.1.1, d.1.2)) (δ := fun _ => .unit) (d := fun j (_ : D j) => ()) hQ reg
    (hF.feed (f := F) Ctx.Le.refl.ext pair fun p => p.2.1.2.1) (fun _ => rfl) (.const 2) fun _ => le_rfl
  exact through hQ hP (fun j => .junk (A := D j)) (fun _ => id) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ e => congrArg Prod.fst e) (computed.restrict (fun _ => id) (fun _ => Function.injective_id)
    (fun _ => by lay_agree)
    (fun _ => ⟨rfl, fun _ k _ => by cases k <;> rfl, fun _ k (hk : k < 1) => by obtain rfl := Nat.lt_one_iff.1 hk; rfl⟩)
    (fun _ => one_le_two) fun _ => one_le_two)

variable {b : ∀ j, X j} (hb : Poly Q.all b) (blank : ∀ j, P j (b j))
include hb blank

/-- The content of the first cell is copied to the second, which holds `b`. -/
theorem copying : TwoCells Q P (fun j d => d.2 = b j) (fun _ d => (d.1, d.1)) fun _ => Lay.unit.comap fun _ => () := by
  classical
  let D j := Pairs (P j) (fun d => d.2 = b j) fun d => (d.1, d.1)
  have reg : Q.Reg D := have ⟨_, hm, le⟩ := hP.prod hP; .of_le hm fun j d _ => le j d.1 trivial
  have pair : Poly (Q.on D) fun p => p.2.1.1 := Poly.var.of_enc fun _ => rfl
  have copied := QOp.funMatrix hQ.ok reg (hP.prod hP) (f := fun j d => (d.1.1, d.1.1))
    (fun j d => ⟨(d.1, ⟨_, blank j⟩), rfl, d.1.2, d.1.2⟩) (pair.fst.mk pair.fst)
    ((Poly.var.fst.mk hb.weaken).of_enc fun _ => rfl) fun _ d => Subtype.ext (Prod.ext rfl (Subtype.ext d.2.1.symm))
  have inj j : Function.Injective fun d : D j => (d.1.1, d.1.1) := fun d d' e =>
    Subtype.ext (Prod.ext (congrArg Prod.fst e :) (Subtype.ext (d.2.1.trans d'.2.1.symm)))
  exact through hQ hP (fun _ => .unit) (fun _ _ => ()) (fun _ => rfl) (fun _ => rfl)
    (fun j _ _ e => inj j (Prod.ext (Subtype.ext (congrArg (·.2.1) e)) (Subtype.ext (congrArg (·.2.1) e))))
    (((LOpX.small hQ copied).fit (p := 0) (fun _ => le_rfl) (fun _ => le_rfl)
    (.const 2) fun _ => one_le_two).onto inj (fun _ => by lay_agree) fun _ => one_le_two)

/-- The content of the second cell replaces that of the first, which is put on the trash. -/
theorem moving : TwoCells Q P ⊤ (fun j d => (d.2, b j)) fun _ => Lay.junk.comap Prod.fst := by
  classical
  let D j := Pairs (P j) ⊤ fun d => (d.2, b j)
  let f j (d : D j) : ({x // P j x} × {x // P j x}) × {x // P j x} := ((d.1.2, ⟨_, blank j⟩), d.1.1)
  have reg : Q.Reg D := have ⟨_, hm, le⟩ := hP.prod hP; .of_le hm fun j d _ => le j d.1 trivial
  have pair : Poly (Q.on D) fun p => p.2.1.1 := Poly.var.of_enc fun _ => rfl
  have moved := QOp.funMatrix hQ.ok reg ((hP.prod hP).prod hP) (f := f)
    (fun j d => ⟨(d.2, d.1.1), trivial, d.1.1.2, blank j⟩) (((pair.snd.mk hb.weaken).mk pair.fst).of_enc fun _ => rfl)
    ((Poly.var.snd.mk Poly.var.fst.fst).of_enc fun _ => rfl) fun _ _ => rfl
  have inj j : (f j).Injective := fun d d' e =>
    Subtype.ext (Prod.ext (congrArg Prod.snd e) (congrArg (·.1.1) e))
  have shed := ((LOpX.small hQ moved).widen (.const 2) fun _ => one_le_two).relay (LOpX.shed hQ (hP.prod hP) hP)
  exact through hQ hP (fun _ => .junk) (fun _ d => d.1.1) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ e => Subtype.ext (Prod.ext (congrArg (·.1) e) (Subtype.ext (congrArg (·.2.1) e))))
    (.onto (shed.mono (fun _ => le_rfl) (fun _ => zero_le_two) fun _ => le_rfl) inj
    (fun _ => ⟨rfl, fun _ k _ => by cases k <;> rfl, fun _ k (hk : k < 1) => by obtain rfl := Nat.lt_one_iff.1 hk; rfl⟩)
    fun _ => one_le_two)

end TwoCells

namespace RowWalk

variable (hQ : Q.Fine) (he : Poly Q.par e) (wide : ∀ p, n p ≤ e p) (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).InjOn (O j))
include he wide hγ

omit [∀ (j : Q.all.ι), Enc.Injective (X j)] in
/-- A move on a block of `o` cells inside the row. -/
private theorem within {B : Q.all.ι → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] {μ μ' : ∀ j, Lay (B j)}
    {m : ∀ j t, O j t → B j} (h : LOp Q N R o μ μ' fun _ => 1) (hi : Poly Q.par i)
    (hγ' : ∀ j, (γ' j).w = 0 ∧ (γ' j).InjOn (O j))
    (le : ∀ p, i p + o p ≤ n p) (w : ∀ j, (μ j).w = o (Q.π j) ∧ (μ' j).w = o (Q.π j))
    (g : ∀ j, (μ j).g = 0 ∧ (γ' j).g = (γ j).g + (μ' j).g)
    (outside : ∀ j t k, k < i (Q.π j) ∨ i (Q.π j) + o (Q.π j) ≤ k → y j t k = x j t k)
    (src : ∀ j t ht, ∀ k < o (Q.π j), (μ j).work (m j t ht) k = Lay.code (enc (x j t (i (Q.π j) + k))))
    (tgt : ∀ j t ht, ∀ k < o (Q.π j), (μ' j).work (m j t ht) k = Lay.code (enc (y j t (i (Q.π j) + k))))
    (trash : ∀ j t ht, ∀ k < (γ' j).g,
      (γ' j).trash t k = if k < (γ j).g then (γ j).trash t k else (μ' j).trash (m j t ht) (k - (γ j).g)) :
    RowWalk rev Q N R e n O x γ y γ' := by
  have ⟨q, l, hq, u, I⟩ := h.prog
  refine ⟨h.fine, he, _, _, hq.add (.const 3), u.mute.lift 0 hi, fun p => .grow (m := q p + (0 : Reach).pace) ?_
      (by omega)⟩
  replace I j := (Carries.impl (I p) j).mute
  refine Carries.map (fun ⟨j, e⟩ => ?_) (mt Ins.observe_mem_onto.1 Ins.observe_not_mem_mute)
    (fun j => (hγ j).2.row (hγ j).1) (fun j => (hγ' j).2.row (hγ' j).1) (fun _ _ => id)
    (fun ⟨j, e⟩ t ht => ?_) (fun _ _ t ht => ⟨t, ht, fun _ => .rfl⟩) <;> subst e
  · have far := (I ⟨j, rfl⟩).box.onto (f := (i (Q.π j) + ·)) 0 (γ j).g
      (fun c hc => (Nat.add_lt_add_left hc _).trans_le ((le _).trans (wide _))) (wide _) (wide _)
    simpa only [(g j).1, ← (g j).2, Nat.add_zero] using! far
  · let rest : Lay Unit :=
      .row (n (Q.π j) - (i (Q.π j) + o (Q.π j))) (fun _ k => x j t (i (Q.π j) + o (Q.π j) + k)) .unit
    have run := (((I ⟨j, rfl⟩).first (γ := rest) (w j).1 (w j).2 rfl le_rfl).second
      (γ := (Lay.row (i (Q.π j)) (x j) (γ j)).comap fun _ : Unit => t) rfl).act ((), m j t ht, ())
    have start := (Lay.same_split (γ := γ j) (γ' := γ j) (le _) (w j).1 (by rw [(g j).1]; rfl) (fun _ _ => rfl)
      (src j t ht) fun _ hk => (ite_eq_left hk).symm).seat_eq (tapes [Q.all.inp j]) ()
    have stop := (Lay.same_split (le _) (w j).2 (g j).2 (outside j t) (tgt j t ht) (trash j t ht)).seat_eq
      (tapes [Q.all.inp j]) ()
    rw [Lay.seat_comap] at start stop
    simp only [mat_step, one_kronecker_one, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at run
    rw [start, id, stop, ← run]
    simp [Lay.row, Lay.prod, Lay.comap, Lay.unit, rest, (g j).1]

include hQ in
omit [∀ (j : Q.all.ι), Enc.Injective (X j)] in
/-- Two cells are exchanged. -/
private theorem exchange (hi : Poly Q.par i) (ho : Poly Q.par o) (lt : ∀ p, i p < n p ∧ o p < n p) :
    RowWalk rev Q N R e n O x γ (fun j t => x j t ∘ Equiv.swap (i (Q.π j)) (o (Q.π j))) γ := by
  have up {z} (hz : Poly Q.par z) := (Unfolds.swapAt (Z := fun _ => 0) (N := N) hz.some).lift 1 (o := fun _ => 0)
  refine ⟨hQ, he, _, fun p => Ins.exchange (i p) (o p), .const 9, ((Unfolds.swapAt hi.some).seq ((up ho).seq
    ((up hi).seq (.swapAt ho.some)))).congr (by simp [Ins.onto, Ins.exchange]), fun p => Carries.map (fun ⟨j, e⟩ => ?_)
      (by simp [Ins.exchange]) (fun j => (hγ j).2.row (hγ j).1) (fun j => (hγ j).2.row (hγ j).1) (fun _ _ => id)
      (fun ⟨j, e⟩ t _ => ?_) fun _ _ t ht => ⟨t, ht, fun _ => .rfl⟩⟩
  all_goals subst e
  · exact .still (by simp [Ins.exchange, Ins.Inside, (lt _).1.trans_le (wide _), (lt _).2.trans_le (wide _)]) (wide _)
      (wide _)
  refine (Ins.run_exchange _ _ _ fun _ => rfl).trans (congrArg _ (funext fun ⟨⟨z, c⟩, k⟩ => ?_))
  have := lt (Q.π j)
  cases z <;> simp only [Function.comp, Prod.map, Equiv.swap_apply_def, id_eq] <;> split_ifs <;>
    simp_all [Lay.seat, Lay.row, Equiv.swap_apply_of_ne_of_ne] <;> rfl

variable [∀ j, Fintype {x // P j x}]

section
variable {okay : ∀ j, X j × X j → Prop} {F : ∀ j, X j × X j → X j × X j} {κ : ∀ j, Lay (X j × X j)}
  (two : TwoCells Q P okay F κ) (flat : ∀ j, (κ j).w = 0)
include two flat

omit [∀ j, Enc.Injective (X j)] in
/-- The cells `i` and `i + 1`. -/
private theorem adjacent (hi : Poly Q.par i) (lt : ∀ p, i p + 2 ≤ n p) (ok : ∀ j t, O j t → ∀ k, P j (x j t k))
    (ok' : ∀ j t, O j t → ∀ k, P j (replaced (F j) (i (Q.π j)) (i (Q.π j) + 1) (x j t) k))
    (applies : ∀ j t, O j t → okay j (x j t (i (Q.π j)), x j t (i (Q.π j) + 1))) :
    RowWalk rev Q N R e n O x γ (fun j t => replaced (F j) (i (Q.π j)) (i (Q.π j) + 1) (x j t))
      fun j => (γ j).leave (κ j) fun t => (x j t (i (Q.π j)), x j t (i (Q.π j) + 1)) := by
  classical
  refine within he wide hγ (o := fun _ => 2) (B := fun j => Pairs (P j) (okay j) (F j))
    (m := fun j t ht => ⟨(⟨_, ok j t ht (i (Q.π j))⟩, ⟨_, ok j t ht (i (Q.π j) + 1)⟩), applies j t ht,
      by simpa [replaced] using ok' j t ht (i (Q.π j)), by simpa [replaced] using ok' j t ht (i (Q.π j) + 1)⟩)
    (two.fit (p := 2) (fun _ => le_rfl) (fun _ => zero_le) (.const 2) fun _ => le_rfl) hi
    (fun j => Lay.leave_flat (flat j) (hγ j)) lt (fun j => ⟨rfl, congrArg (· + 2) (flat j)⟩) (fun _ => ⟨rfl, rfl⟩)
    (fun j t k hk => ?_) (fun j t _ k hk => ?_) (fun j t _ k hk => ?_) fun j t _ k hk => ?_
  · rw [replaced, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · interval_cases k <;> rfl
  · interval_cases k <;> simp [replaced, Lay.comap, Lay.prod, Lay.cell, flat]
  · change k < (γ j).g + (κ j).g at hk
    simp only [Lay.leave, Lay.comap, Lay.prod]
    split_ifs <;> first | rfl | omega

include hQ in
omit [∀ j, Enc.Injective (X j)] in
/-- The places `i` and `i + o + 1`; afterward they are held. -/
private theorem apart (hi : Poly Q.par i) (ho : Poly Q.par o) (lt : ∀ p, i p + o p + 1 < n p)
    (ok : ∀ j t, O j t → ∀ k, P j (x j t k))
    (ok' : ∀ j t, O j t → ∀ k, P j (replaced (F j) (i (Q.π j)) (i (Q.π j) + o (Q.π j) + 1) (x j t) k))
    (applies : ∀ j t, O j t → okay j (x j t (i (Q.π j)), x j t (i (Q.π j) + o (Q.π j) + 1))) :
    let y j t := replaced (F j) (i (Q.π j)) (i (Q.π j) + o (Q.π j) + 1) (x j t)
    LStg Q rev N R e (fun j => .row (n (Q.π j)) (x j) (γ j)) O (fun j => .row (n (Q.π j)) (y j)
        ((γ j).leave (κ j) fun t => (x j t (i (Q.π j)), x j t (i (Q.π j) + o (Q.π j) + 1)))) O
      fun j => (holds fun t => enc (y j t (i (Q.π j)))) ⨾ holds fun t => enc (y j t (i (Q.π j) + o (Q.π j) + 1)) := by
  intro y
  have far := (hi.nat_add ho).nat_succ
  have both p : i p + 1 < n p ∧ i p + o p + 1 < n p := by have := lt p; omega
  have left := fun j => Lay.leave_flat (c := fun t => (x j t (i (Q.π j)), x j t (i (Q.π j) + o (Q.π j) + 1))) (flat j)
      (hγ j)
  have done := adjacent (rev := rev) (N := N) (R := R)
    (x := fun j t => x j t ∘ Equiv.swap (i (Q.π j) + 1) (i (Q.π j) + o (Q.π j) + 1)) he wide hγ two flat hi
    (both · |>.1) (fun j t ht _ => ok j t ht _) (fun j t ht _ => replaced_swap .. ▸ ok' j t ht _)
    fun j t ht => by simpa only [Function.comp_apply, swap_near] using applies j t ht
  simp only [replaced_swap, Function.comp_apply, swap_near] at done
  have back := exchange (rev := rev) (N := N) (R := R)
    (x := fun j t => y j t ∘ Equiv.swap (i (Q.π j) + 1) (i (Q.π j) + o (Q.π j) + 1)) hQ he wide left hi.nat_succ far
        both
  simp only [Function.comp_assoc, ← Equiv.coe_trans, Equiv.swap_swap, Equiv.coe_refl, Function.comp_id] at back
  have shown (c : Q.par.ι → ℕ) (lt : ∀ p, c p < n p) := LStgX.holds (rev := rev) (Z := fun _ => 0) (H := fun _ => 0)
    (N := N) (S := R) (P := O) (α := fun j => .row (n (Q.π j)) (y j) _) hQ he c 0
    (fun j => ⟨lt _, wide _, (left j).2.row (left j).1⟩) fun _ _ _ => ⟨_, .refl, rfl⟩
  have forth := exchange (rev := rev) (N := N) (R := R) (O := O) (x := x) hQ he wide hγ hi.nat_succ far both
  exact ((shown i fun p => Nat.lt_of_succ_lt (both p).1).seq (shown _ lt)).before ((done.before forth).after back)

end

end RowWalk

namespace LStgX

section
variable {S : Q.par.ι → ℕ} {i o : Q.par.ι → ℕ → ℕ} {F : ∀ j, ℕ → X j × X j → X j × X j}
  (hQ : Q.Fine) (he : Poly Q.par e) (hS : Poly Q.par S) (wide : ∀ p, n p ≤ e p)
  {okay : ∀ j, ℕ → X j × X j → Prop} {κ : ∀ j, Lay (X j × X j)} [∀ j, Fintype {x // P j x}]
  (first : Poly (Q.par.ext (fun _ => ℕ) fun _ _ => True) fun p => i p.1 p.2.1)
  (gap : Poly (Q.par.ext (fun _ => ℕ) fun _ _ => True) fun p => o p.1 p.2.1)
  (rule : TwoCells (Q.extPar (fun _ => ℕ) fun p s => s < S p) (fun j => P j.1) (fun j => okay j.1 j.2.1)
    (fun j => F j.1 j.2.1) fun j => κ j.1) (flatκ : ∀ j, (κ j).w = 0)
  (lt : ∀ p, ∀ s < S p, i p s + o p s + 1 < n p)
  (short : ∀ j t, O j t → ∀ s ≤ S (Q.π j), ∀ k, P j (evolve (F j) (i (Q.π j)) (o (Q.π j)) (x j t) s k))
  (applies : ∀ j t, O j t → ∀ s < S (Q.π j), okay j s (evolve (F j) (i (Q.π j)) (o (Q.π j)) (x j t) s (i (Q.π j) s),
    evolve (F j) (i (Q.π j)) (o (Q.π j)) (x j t) s (i (Q.π j) s + o (Q.π j) s + 1)))
  (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).InjOn (O j))

include hQ he hS wide first gap rule flatκ lt short applies hγ in
omit [∀ j, Enc.Injective (X j)] in
/-- `S` steps, the number being given in binary; after each step its two places are held. -/
theorem steps :
    LStg Q rev S R e (fun j => .row (n (Q.π j)) (x j) (γ j)) O
      (fun j => .row (n (Q.π j)) (fun t => evolve (F j) (i (Q.π j)) (o (Q.π j)) (x j t) (S (Q.π j)))
        ((γ j).history (F j) (i (Q.π j)) (o (Q.π j)) (x j) (κ j) (S (Q.π j)))) O
      fun j => .iter (S := fun _ => T j) (Row.bothHeld (F j) (i (Q.π j)) (o (Q.π j)) (x j)) (S (Q.π j)) := by
  let Q' := Q.extPar (fun _ => ℕ) fun p s => s < S p
  let y j s t := evolve (F j) (i (Q.π j)) (o (Q.π j)) (x j t) s
  let δ j := (γ j).history (F j) (i (Q.π j)) (o (Q.π j)) (x j) (κ j)
  have flat j s : (δ j s).w = 0 ∧ (δ j s).InjOn (O j) := Lay.history_flat (flatκ j) (hγ j) s
  have done := RowWalk.apart (rev := rev) (N := fun _ => 0) (R := fun p => R p.1) (Q := Q') (F := fun j => F j.1 j.2.1)
    (x := fun j => y j.1 j.2.1) (hQ.extPar ..) he.weaken (fun _ => wide _) (fun j => flat j.1 j.2.1) rule
    (fun j => flatκ j.1) (first.le Ctx.Le.refl.all) (gap.le Ctx.Le.refl.all) (fun p => lt _ _ p.2.2)
    (fun j t ht => short j.1 t ht _ j.2.2.le) (fun j t ht => short j.1 t ht _ j.2.2) fun j t ht =>
        applies j.1 t ht _ j.2.2
  simpa using! LStgX.iterBig (τ := fun j s => .row (n (Q.π j)) (y j s) (δ j s)) (O := fun j _ => O j)
    (N' := fun _ _ => 0) (V := fun j => Row.bothHeld (F j) (i (Q.π j)) (o (Q.π j)) (x j)) hQ hS he
    (fun j => ⟨wide _, (flat j 0).2.row (flat j 0).1⟩) done

end

open Ins in
private theorem forward_undo {l l' : List Ins} {s s' : ℕ∞} {x e : ℕ} (finite : s ≠ ⊤) (hl : Forward s l x)
    (hl' : Forward s l' x) (keeps : Keeps e l' x) (same : last l x = last l' x)
    (short : ((l ++ Ins.adj l').length : ℕ∞) ≤ s') (plain : observe ∉ l) : Forward s' (l ++ Ins.adj l') x := by
  refine .of_le_last (fun u ⟨r, eq⟩ => ?_) short fun mem => (List.mem_append.1 mem).elim plain observe_not_mem_adj
  obtain ⟨w, rfl, -⟩ | ⟨w, rfl, rest⟩ := List.append_eq_append_iff.1 eq
  · exact ((hl _ (ENat.natCast_toNat finite).ge).le_last (List.prefix_append ..)).1
  · rw [last_append, same, keeps.last_prefix_adj ⟨r, rest.symm⟩]
    exact ((hl' _ (ENat.natCast_toNat finite).ge).le_last (List.take_prefix ..)).1

/-- A circuit and the inverse of another one that starts on the same trash: the head on the trash goes back by at most
the number of operations. -/
theorem undo {A B : Q.all.ι → Type} {α α' : ∀ j, Lay (A j)} {β : ∀ j, Lay (B j)} {P P₁ P'}
    {C C' : ∀ j, Staged (A j) (B j)}
    (h : LStg Q False N R e α P β P' C) (h' : LStg Q True N R e α' P₁ β P' C') (finite : ∀ i, R i ≠ ⊤)
    (level : ∀ j, (α j).g = (α' j).g) (quiet : ∀ j, (C j).Quiet) :
    LStg Q False N (fun i => (N i + 1 : ℕ)) e α P α' P₁ fun j => C j ⨾ (C' j).adj := by
  obtain ⟨q, l, hq, u, I⟩ := h.prog
  obtain ⟨q', l', hq', u', I'⟩ := h'.prog
  replace I i := Carries.mute (I i) fun j => quiet j
  replace u := u.mute
  replace hq := hq.add (.const 2)
  have both := u.seq u'.adj
  refine ⟨h.fine, h.win, _, _, (hq.add (hq'.add (.const 1))).add (.const 1), both, fun i => ?_⟩
  have whole := Carries.seq (Carries.mono (I i) le_top) ((Carries.adj (I' i) (.inl rfl)).imp
    (C₁ := fun j : Q.Over i => (C' j).adj) fun _ _ _ _ c => c.forget False.elim)
  refine { whole with box j := { whole.box j with forward := ?_ } }
  have times (z : ℕ) : R i * z ≠ ⊤ := WithTop.mul_ne_top (finite i) (ENat.natCast_ne_top z)
  have first := (I i).box j
  have second := (I' i).box j
  refine forward_undo (s := R i * (q i + 2 + q' i + 1 : ℕ)) (times _)
    (first.forward.mono (mul_le_mul_right (Nat.cast_le.2 (by simp only [Reach.zero_pace]; omega)) _))
    (level j ▸ second.forward.mono (mul_le_mul_right (Nat.cast_le.2 (by simp)) _)) (level j ▸ second.keeps)
    (first.last.trans (level j ▸ second.last).symm) ?_ Ins.observe_not_mem_mute
  have := both.length_le i
  norm_cast
  exact this.trans (Nat.mul_le_mul_left _ (by omega))

end LStgX

end QL
