/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Growth
public import Crypto.Lang.Measured

/-! # The closed-form bounds hold -/

namespace Crypto

open NatPoly Asm

variable {x a : ℕ} {p : NatPoly}

theorem words_le_div (h : a ≤ p.eval x) : words a ≤ (p.div 64).eval x := by
  have := h.trans (le_mul_div (k := 64) (by decide)); simp only [words, wordBits]; omega

theorem LenExpr.eval_le_valPoly (e : LenExpr) (h : a ≤ p.eval x) : e.eval a ≤ (e.valPoly p).eval x := by
  induction e with
  | sub _ _ ih => exact (Nat.sub_le ..).trans ih
  | log2 _ ih => exact (Nat.log2_le_self _).trans ih
  | div _ _ ih => exact div_le ih
  | nextPow2 e ih =>
    refine ((nextPow2 .var).eval_le_peak _).trans ?_
    simp only [peak, Magnitude.num_nat, valPoly, eval_add, NatPoly.eval_mul, eval_C]; gcongr
  | _ => simp only [eval, valPoly, eval_add, NatPoly.eval_mul, eval_pow, eval_C, le_refl, h] <;> gcongr

/-! ## The measures of expressions, computed from bounds, are bounds -/

/-- `a` is at most `p` at `x`. -/
def Le (x a : ℕ) (p : NatPoly) : Prop := a ≤ p.eval x

namespace Le

variable {b n : ℕ} {q : NatPoly}

theorem num : Le x (Magnitude.num a) (Magnitude.num a) := le_rfl
theorem pred (h : Le x a p) : Le x (Magnitude.pred a) (Magnitude.pred p) := (Nat.sub_le ..).trans h
theorem add (h : Le x a p) (h' : Le x b q) : Le x (a + b) (p + q) := (Nat.add_le_add h h').trans_eq eval_add.symm
theorem mul (h : Le x a p) (h' : Le x b q) : Le x (a * b) (p * q) := (Nat.mul_le_mul h h').trans_eq eval_mul.symm
theorem max (h : Le x a p) (h' : Le x b q) : Le x (max a b) (max p q) := max_le_eval h h'
theorem min (h : Le x a p) : Le x (min a b) (min p q) := min_le_of_left_le h
theorem pow (h : Le x a p) : Le x (Magnitude.pow a n) (Magnitude.pow p n) :=
  (Nat.pow_le_pow_left h n).trans_eq eval_pow.symm
theorem cond {c} (h : Le x a p) (h' : Le x b q) : Le x (bif c then a else b) (bif c then p else q) := by
  cases c <;> assumption

end Le

/-- Proves `Le` between two terms of the same form. -/
local macro "same_form" : tactic => `(tactic| repeat' first
  | assumption | exact .num | apply Le.max | apply Le.add | apply Le.mul | apply Le.cond | apply Le.min | apply Le.pow
  | apply Le.pred | apply_assumption)

theorem LenExpr.peak_le (e : LenExpr) (h : Le x a p) : Le x (e.peak a) (e.peak p) := by
  induction e <;> simp only [peak] <;> same_form

namespace Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W Γ R' W' : Ctx} {Q Q' : List Shape} {k : Kind} {s t : Shape} {n : ℕ}
  (L : Majorants)

/-- The measures of a piece of program are within `g` at `x`; arithmetic on addresses counts `u`. -/
structure Growth.Majorizes (g : Growth) (x u : ℕ) (ops : ℕ∞) (calls peak stack ancillas : ℕ) : Prop where
  ops : ops ≤ (g.work.eval x * u : ℕ)
  calls : calls ≤ g.work.eval x
  peak : peak ≤ g.peak.eval x
  stack : stack ≤ g.space.eval x
  ancillas : ancillas ≤ g.space.eval x

/-- The conditions under which the bounds hold, all addends being at most `N`. -/
structure Growth.Holds (g : Growth) (x N : ℕ) : Prop where
  given : ∀ y ∈ g.given, y ≤ x
  addend : g.addend.eval x ≤ N

theorem Growth.Holds.parts {f g h N} (H : (join f g h).Holds x N) : g.Holds x N ∧ h.Holds x N :=
  ⟨⟨fun _ m => H.given _ (List.mem_append_left _ m), le_eval_max.1.trans H.addend⟩,
    fun _ m => H.given _ (List.mem_append_right _ m), le_eval_max.2.trans H.addend⟩

theorem Growth.Holds.scope {g h N} (H : (scope g h).Holds x N) : g.Holds x N ∧ h.Holds x N :=
  Holds.parts (f := (· + ·)) ⟨H.given, H.addend⟩

namespace Growth.Majorizes

variable {g h : Growth} {u a c c' p p' s s' n n' : ℕ} {o o' : ℕ∞}

theorem add (H : g.Majorizes x u o c p s n) (H' : h.Majorizes x u o' c' p' s' n') :
    (g.join (· + ·) h).Majorizes x u (o + o') (c + c') (max p p') (max s s') (max n n') :=
  ⟨(add_le_add H.ops H'.ops).trans_eq (by simp [join, add_mul]),
    (Nat.add_le_add H.calls H'.calls).trans_eq eval_add.symm, max_le_eval H.peak H'.peak, max_le_eval H.stack H'.stack,
    max_le_eval H.ancillas H'.ancillas⟩

theorem sup (H : g.Majorizes x u o c p s n) (H' : h.Majorizes x u o' c' p' s' n') :
    (g.join max h).Majorizes x u (max o o') (max c c') (max p p') (max s s') (max n n') :=
  ⟨max_le (H.ops.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ le_eval_max.1)))
      (H'.ops.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ le_eval_max.2))), max_le_eval H.calls H'.calls,
    max_le_eval H.peak H'.peak, max_le_eval H.stack H'.stack, max_le_eval H.ancillas H'.ancillas⟩

theorem rounds (H : g.Majorizes x u o c p s n) {i : ℕ} {m : NatPoly} (hi : i ≤ m.eval x) :
    Majorizes { g with work := m * g.work } x u (i * o) (i * c) p s n :=
  ⟨(mul_le_mul' (Nat.cast_le.2 hi) H.ops).trans_eq (by simp [mul_assoc]),
    (Nat.mul_le_mul hi H.calls).trans_eq eval_mul.symm, H.peak, H.stack, H.ancillas⟩

theorem scope (H : h.Majorizes x u o c p' s n) (ha : a ≤ g.work.eval x * u) (hp : p ≤ g.peak.eval x)
    (hs : s' ≤ g.space.eval x + s := by exact Nat.le_add_left ..)
    (hn : n' ≤ g.space.eval x + n := by exact Nat.le_add_left ..) :
    (g.scope h).Majorizes x u (a + o) c (max p p') s' n' :=
  ⟨(add_le_add (Nat.cast_le.2 ha) H.ops).trans_eq (by simp [Growth.scope, join, add_mul]),
    H.calls.trans (by simp [Growth.scope, join]), max_le_eval hp H.peak,
    hs.trans ((Nat.add_le_add_left H.stack _).trans_eq eval_add.symm),
    hn.trans ((Nat.add_le_add_left H.ancillas _).trans_eq eval_add.symm)⟩

end Growth.Majorizes

/-- The demand over the numbers is within the demand over their bounds. -/
structure Demand.Below (x : ℕ) (d : Demand ℕ) (d' : Demand NatPoly) : Prop where
  size : d.size = d'.size
  peak : Le x d.peak d'.peak
  addend : Le x d.addend d'.addend

theorem Demand.Below.join {l : ∀ {β}, (Demand ℕ → β) → List β} {l' : ∀ {β}, (Demand NatPoly → β) → List β}
    (h : ∀ {β γ f g} {r : β → γ → Prop}, (∀ {d d'}, Below x d d' → r (f d) (g d')) → List.Forall₂ r (l f) (l' g)) :
    (join l).Below x (join l') :=
  have largest {s t} (h : List.Forall₂ (Le x) s t) : Le x (s.foldr max 0) (t.foldr max (C 0)) := by
    induction h with
    | nil => exact .num
    | cons h _ ih => exact h.max ih
  ⟨congrArg _ (List.forall₂_eq_eq_eq ▸ h (·.1) :), largest (h (·.2)), largest (h (·.3))⟩

theorem Demand.Below.ops_le {d d'} {N e : ℕ} {q z w} (h : Below x d d') (H : (d'.growth q z w).Holds x N)
    (extra : Le x e q) : d.work.ops + e ≤ (d'.growth q z w).work.eval x * addendOps N := by
  rw [eval_add, Nat.add_mul, ← h.size]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (addendOps_mono (h.addend.trans H.addend)))
    (extra.trans (Nat.le_mul_of_pos_right _ (addendOps_pos N)))

section Bounds

variable {L} (hR : R.Below L.R x) (hW : W.Below L.W x)

include hR hW

theorem Ref.num_le (v : Ref R W k) : k.num ≤ (v.major L).eval x := by cases v; exacts [hR .., hW ..]

theorem Ix.eval_close_le (e : Ix R W) : e.close.eval (R := []) (W := []) () () ≤ (e.val L).eval x := by
  induction e with
  | lit | idx | word => rfl
  | nat v => exact v.num_le hR hW
  | add _ _ ih ih' => exact (Nat.add_le_add ih ih').trans_eq eval_add.symm
  | mul _ _ ih ih' => exact (Nat.mul_le_mul ih ih').trans_eq eval_mul.symm
  | sub _ _ ih | diff _ _ ih => exact (Nat.sub_le ..).trans ih
  | div _ _ ih => exact (Nat.div_le_self ..).trans ih
  | mod _ _ ih => exact (Nat.mod_le ..).trans ih
  | small _ ih => exact ih
  | len e _ ih => exact e.eval_le_valPoly ih

theorem Sz.le_val (z : Sz R W n) : n ≤ (z.e.val L).eval x := z.isSize.2.2.ge.trans (z.e.eval_close_le hR hW)

theorem Ix.ub_le (e : Ix R W) : Le x e.ub (e.ub L.numbers) := by
  have var {k} (v : Ref R W k) : Le x k.num (v.major L) := v.num_le hR hW
  induction e <;> simp only [ub]
  case len e _ ih => exact e.peak_le ih
  case nat v => exact var v
  case idx v => exact (var v).pred
  all_goals same_form

theorem Ix.le (e : Ix R W) : Le x e.peak (e.peak L.numbers) ∧ ∀ b, Le x (e.addend b) (e.addend b L.numbers) := by
  have var {k} (v : Ref R W k) : Le x k.num (v.major L) := v.num_le hR hW
  have ub := Ix.ub_le hR hW
  refine ⟨?_, fun b => ?_⟩
  · induction e <;> simp only [peak]
    case len e _ ih => exact (e.peak_le (ub _)).max ih
    case nat v | idx v => exact var v
    all_goals same_form
  · induction e generalizing b <;> simp only [addend]
    case len e _ ih => exact e.peak_le (ih _)
    case nat v => exact (var v).cond .num
    case idx v => exact (var v).pred.cond .num
    all_goals same_form

theorem Stride.addend_le (z : Stride R W n s) {i : ℕ} (h : Le x i p) : Le x (z.addend i) (z.addend p L.numbers) := by
  refine .max ?_ (h.max ((z.z.e.le hR hW).2 _))
  cases e : z.small
  exacts [h.mul (z.z.le_val hR hW), (z.fits e).le.trans_eq eval_C.symm]

theorem Path.le {k₀ : Kind} (p : Path R W k₀ k) : p.demand.Below x (p.demand L.numbers) := by
  induction p with
  | nil => exact ⟨rfl, .num, .num⟩
  | snoc _ st ih =>
    suffices st.demand.Below x (st.demand L.numbers) from
      ⟨congrArg (· + 1) (congrArg₂ _ ih.1 this.1), ih.2.max this.2, ih.3.add this.3⟩
    cases st with
    | fst | iso | sized => exact ⟨rfl, .num, .num⟩
    | snd z => exact ⟨rfl, (z.e.le hR hW).1, (z.e.le hR hW).2 _⟩
    | elem i z | slice _ i z =>
      exact ⟨rfl, (i.e.le hR hW).1.max (z.z.e.le hR hW).1, z.addend_le hR hW ((i.e.le hR hW).2 _)⟩

theorem Path.address_le {k₀ : Kind} (p : Path R W k₀ k) : p.address.Below x (p.address L.numbers) :=
  ⟨congrArg (2 * ·) (p.le hR hW).1, (p.le hR hW).2, (p.le hR hW).3⟩

theorem Src.le (p : Src R W k) : p.demand.Below x (p.demand L.numbers) := by
  cases p <;> first | exact Path.le hR hW _ | exact ⟨rfl, .num, .num⟩

theorem WExp.le (e : WExp R W) : e.demand.Below x (e.demand L.numbers) := by
  induction e with
  | get p => have := p.le hR hW; exact ⟨congrArg (· + 1) this.1, this.2, this.3⟩
  | ix e => exact ⟨rfl, (e.e.le hR hW).1, (e.e.le hR hW).2 _⟩
  | op _ _ _ ih ih' => exact ⟨congrArg (· + 1) (congrArg₂ _ ih.1 ih'.1), ih.2.max ih'.2, ih.3.max ih'.3⟩

theorem Cond.le (c : Cond R W) : c.demand.Below x (c.demand L.numbers) := by
  induction c with
  | zero e => have := e.le hR hW; exact ⟨congrArg (2 * · + 1) this.1, this.2, this.3⟩
  | eq a b | lt a b =>
    exact ⟨rfl, (a.e.le hR hW).1.max (b.e.le hR hW).1, ((a.e.le hR hW).2 _).max ((b.e.le hR hW).2 _)⟩
  | not _ ih => exact ih

theorem Exp.le (e : Exp R W k) : e.demand.Below x (e.demand L.numbers) := by
  cases e <;> first | exact WExp.le hR hW _ | exact ⟨rfl, (Ix.le hR hW _).1, (Ix.le hR hW _).2 _⟩

theorem Exp.fill_le (e : Exp R W k) : Le x (e.fill a) (e.fill a L.numbers) := by
  cases e <;> first | exact .num | exact .mul (Sz.le_val hR hW _) .num

omit hR hW in
theorem Args.forall₂_toList {κ β γ : Type} {B : κ → Type 1} {Γ : List κ} (σ : Args B Γ) {f : ∀ {k}, B k → β}
    {g : ∀ {k}, B k → γ} {P : β → γ → Prop} (h : ∀ k (a : B k), P (f a) (g a)) :
    List.Forall₂ P (σ.toList f) (σ.toList g) := by
  induction σ
  exacts [.nil, .cons (h ..) ‹_›]

theorem LoopArgs.le (σ : LoopArgs R W Q n R' W' Q') {m m'} (h : Demand.Below x m m') :
    (σ.before m).Below x (σ.before m' L.numbers) ∧ σ.during.Below x (σ.during L.numbers) := by
  have walk {k₀ k} (a : Walk R W n k₀ k) :
      (a.demand m).Below x (a.demand m' L.numbers) ∧ a.perRound.Below x (a.perRound L.numbers) := by
    cases a with
    | fix q => exact ⟨q.le hR hW, rfl, .num, .num⟩
    | cur _ q z =>
      have hq := q.le hR hW; have hz := z.z.e.le hR hW
      exact ⟨⟨congrArg₂ (fun a b => a + (_ + b + 3)) hq.1 h.1, hq.2.max hz.1,
        hq.3.add (z.addend_le hR hW h.3)⟩, rfl, .num, hz.2 _⟩
  have read {k} (a : ReadArg R W n k) :
      (a.demand m).Below x (a.demand m' L.numbers) ∧ a.perRound.Below x (a.perRound L.numbers) := by
    cases a
    exacts [⟨Src.le hR hW _, rfl, .num, .num⟩, walk _, walk _, ⟨⟨congrArg (· + 5) h.1, h.2, h.3⟩, rfl, .num, .num⟩]
  constructor <;> refine .join fun H => List.rel_append (List.rel_append ?_ ?_) ?_ <;>
    refine Args.forall₂_toList _ fun _ a => H ?_ <;> simp only [read, walk]

theorem Exp.declareWork_le (e : Exp R W k) {N : ℕ} (H : (e.growth L).Holds x N) :
    e.declareWork.ops ≤ (e.growth L).work.eval x * addendOps N :=
  Demand.Below.ops_le ⟨rfl, (e.le hR hW).2, (e.le hR hW).3⟩ H (e.fill_le hR hW)

omit hR hW in
theorem Place.num_le {M : List NatPoly} (h : Γ.Below M x) (p : Place R W Γ k) : k.num ≤ (M.getD p.v.ix 0).eval x := by
  obtain ⟨v, _ | _⟩ := p; exacts [h .., Nat.zero_le _]

omit hR hW in
theorem PlaceArg.num_le {M : List NatPoly} (h : Γ.Below M x) (a : PlaceArg R W Γ n k) :
    k.num ≤ (M.getD a.v.ix 0).eval x := by
  obtain ⟨v, p | _⟩ := a; exacts [Place.num_le h ⟨v, p⟩, Nat.zero_le _]

theorem Src.num_le (p : Src R W k) (h : ∀ y ∈ p.given, y ≤ x) : k.num ≤ (p.major L).eval x := by
  cases p
  exacts [Place.num_le hR _, Place.num_le hW _, Nat.zero_le _, by simpa [given, major] using h, le_rfl]

theorem Exp.num_le (e : Exp R W k) (h : ∀ y ∈ e.given, y ≤ x) : k.num ≤ (e.major L).eval x := by
  cases e
  exacts [le_rfl, by simpa [given, major] using h, Sz.le_val hR hW _, le_rfl]

theorem Exp.stack_le (e : Exp R W k) : e.stack ≤ (e.room L).eval x := by
  cases e <;> first | exact Sz.le_val hR hW _ | exact le_rfl

theorem Path.size_le {k₀ : Kind} (p : Path R W k₀ k) (h : ∀ y ∈ (p.count L).2, y ≤ x) :
    k.size ≤ (p.count L).1.eval x := by
  unfold count at *; split
  exacts [Sz.le_val hR hW _, by simpa using h]

omit hR hW in
theorem Args.below_toList {B : Kind → Type 1} (σ : Args B Γ) {g : ∀ {k}, B k → NatPoly}
    (h : ∀ k (v : Var Γ k), k.num ≤ (g (σ.get v)).eval x) : Γ.Below (σ.toList g) x :=
  fun _ v => by simpa [σ.getElem?_toList] using h _ v

end Bounds

variable {N : ℕ}

theorem Args.forall_get {B : Kind → Type 1} (σ : Args B Γ) {f : ∀ {k}, B k → List ℕ∞}
    (h : ∀ y ∈ (σ.toList f).flatten, y ≤ x) (v : Var Γ k) : ∀ y ∈ f (σ.get v), y ≤ x :=
  fun y hy => h y (List.mem_flatten.2 ⟨_, σ.mem_toList.2 ⟨_, v, rfl⟩, hy⟩)

namespace Stmt

/-- The bounds hold wherever their conditions do. -/
abbrev Covered (S : Stmt Θ R W Q) (x N : ℕ) : Prop :=
  ∀ ⦃L : Majorants⦄, R.Below L.R x → W.Below L.W x → (S.growth L).Holds x N →
    (S.growth L).Majorizes x (addendOps N) S.ops (S.calls 1) S.peak S.stack S.ancillas

theorem covered_each {c : Sz R W n} {σ : LoopArgs R W Q n R' W' Q'} {a} {s : Stmt Θ R' W' Q'} (ih : s.Covered x N)
    (stop) : (each c σ a s stop).Covered x N := by
  intro L hR hW H
  have hn := c.le_val hR hW; have hc := c.e.le hR hW
  have ⟨before, during⟩ := σ.le hR hW (m := ⟨_, false, _, _⟩) (m' := ⟨c.e.ops, false, _, _⟩) ⟨rfl, hn, hc.2 true⟩
  have setup : (σ.setup c).Below x (σ.setup c L.numbers) :=
    ⟨congrArg (fun n => 4 * (n + _) + 1) before.1, Le.max hn (hc.1.max before.2), (hc.2 _).max before.3⟩
  have loop : ((each c σ a s).growth L).Holds x N := by
    simp only [growth, Majorants.force_eq] at H ⊢
    cases stop; exacts [H, H.scope.2]
  simp only [growth, Majorants.force_eq] at H loop ⊢
  have hR' := σ.r.below_toList (g := ReadArg.major L (c.e.val L)) fun _ v => by
    have := σ.r.forall_get loop.scope.1.given v
    generalize σ.r.get v = a at this
    cases a; exacts [Src.num_le hR hW _ this, PlaceArg.num_le hR _, PlaceArg.num_le hW _, hn]
  have hW' := σ.w.below_toList (g := fun a => L.W.getD a.v.ix 0) fun _ _ => PlaceArg.num_le hW _
  have round : (σ.round c).Below x (σ.round c L.numbers) := ⟨setup.1, .num, Le.num.max during.3⟩
  have body := Growth.Holds.scope ⟨loop.scope.2.given, loop.scope.2.addend⟩
  have h : Growth.Majorizes _ x (addendOps N) (each c σ a s).ops (n * s.calls 1)
      (max (σ.setup c).peak (max 0 s.peak)) s.stack s.ancillas :=
    (((ih (L := ⟨_, _⟩) hR' hW' body.2).scope (round.ops_le body.1 le_rfl) (Nat.zero_le _)
      (Nat.le_add_left s.stack _) (Nat.le_add_left s.ancillas _)).rounds hn).scope
        (setup.ops_le loop.scope.1 le_rfl) setup.2
  rw [Nat.zero_max] at h
  obtain _ | t := stop
  · exact h
  · have test := t.le (L := ⟨_, _⟩) hR' hW'
    refine h.scope ?_ test.2
    have := Nat.mul_le_mul hn (Nat.mul_le_mul_left t.demand.size (addendOps_mono (test.3.trans H.scope.1.addend)))
    have := addendOps_pos N
    simp only [Cond.exitWork, Demand.work, Work.block_ops, eval_add, eval_mul, eval_C, Nat.add_mul, Nat.mul_assoc]
    omega

theorem covered (S : Stmt Θ R W Q) : S.Covered x N := by
  intro L hR hW H
  induction S generalizing L with
  | skip => exact ⟨zero_le, le_rfl, le_rfl, le_rfl, le_rfl⟩
  | seq s t ih ih' => exact (ih hR hW H.parts.1).add (ih' hR hW H.parts.2)
  | set p e =>
    have h := p.path.le hR hW; have h' := e.le hR hW
    exact ⟨Nat.cast_le.2 (Demand.Below.ops_le ⟨congrArg e.storeSize h.1, h.2.max h'.2, h.3.add h'.3⟩ H
      (e.fill_le hR hW)), Nat.zero_le _, h.2.max h'.2, le_rfl, le_rfl⟩
  | ite c s t ih ih' =>
    have := c.le hR hW
    exact ((ih hR hW H.scope.2.parts.1).sup (ih' hR hW H.scope.2.parts.2)).scope
      (this.ops_le H.scope.1 le_rfl) this.2
  | narrow z s t ih ih' =>
    have := (belowCond z).le hR hW
    exact ((ih (L := ⟨_ :: _, _⟩) (fun | _, .z => z.le_val hR hW | _, .s v => by simpa using hR _ v.s) hW
      H.scope.2.parts.1).sup (ih' hR hW H.scope.2.parts.2)).scope
      (this.ops_le H.scope.1 le_rfl) this.2
  | letR e s ih =>
    exact .scope (ih (L := ⟨e.major L :: L.R, L.W⟩)
      (fun | _, .z => e.num_le hR hW H.scope.1.given | _, .s v => hR _ v) hW H.scope.2)
      (e.declareWork_le hR hW H.scope.1) (e.le hR hW).2 (Nat.add_le_add_right (e.stack_le hR hW) _)
  | letW e s ih =>
    exact .scope (ih (L := ⟨L.R, e.major L :: L.W⟩) hR
      (fun | _, .z => e.num_le hR hW H.scope.1.given | _, .s v => hW _ v) H.scope.2)
      (e.declareWork_le hR hW H.scope.1) (e.le hR hW).2 (Nat.add_le_add_right (e.stack_le hR hW) _)
  | invoke σ _ s ih =>
    simp only [growth, Majorants.force_eq] at H ⊢
    have := (σ.once.le hR hW (m := ⟨1, true, 1, 1⟩) (m' := ⟨1, true, C 1, C 1⟩) ⟨rfl, .num, .num⟩).1
    have setup : σ.setup.Below x (σ.setup L.numbers) := ⟨congrArg (2 * ·) this.1, this.2, Le.num.max this.3⟩
    exact .scope (ih (L := ⟨_, _⟩) (σ.r.below_toList fun _ v => Src.num_le hR hW _ (σ.r.forall_get H.scope.1.given v))
      (σ.w.below_toList fun _ _ => Place.num_le hW _) H.scope.2) (setup.ops_le H.scope.1 le_rfl) setup.2
  | each _ _ _ _ _ ih => exact covered_each @ih _ hR hW H
  | gate _ q =>
    have := Demand.Below.join (l := fun f => (List.ofFn q).map (f <| ·.path.demand))
      (l' := fun f => (List.ofFn q).map (f <| ·.path.demand L.numbers)) fun H => List.forall₂_map_left_iff.2 <|
        List.forall₂_map_right_iff.2 <| List.forall₂_same.2 fun a _ => H (a.path.le hR hW)
    exact ⟨Nat.cast_le.2 (Demand.Below.ops_le ⟨congrArg (2 * ·) this.1, this.2, this.3⟩ H .num), Nat.zero_le _, this.2,
      le_rfl, le_rfl⟩
  | measure p q =>
    have hp := p.path.le hR hW; have hq := q.path.address_le hR hW
    have store : p.path.outcome.Below x (p.path.outcome L.numbers) :=
      ⟨congrArg (fun n => 2 * (n + 1) + 1) hp.1, hp.2, hp.3⟩
    exact ⟨Nat.cast_le.2 ((Nat.add_le_add (hq.ops_le H.scope.2 .num) (store.ops_le H.scope.1 le_rfl)).trans_eq
      (by rw [← Nat.add_mul, Nat.add_comm, ← eval_add]; rfl)), Nat.zero_le _, hp.2.max hq.2, le_rfl, le_rfl⟩
  | call o p ha hb za zb =>
    subst ha hb
    have h := p.path.address_le hR hW
    exact ⟨Nat.cast_le.2 (h.ops_le H (.add (.add (words_le_div (za.le_val hR hW))
      (words_le_div (zb.le_val hR hW))) .num)), by simp [growth, calls]; omega, h.2, le_rfl, le_rfl⟩
  | qcall o q e =>
    have h := q.path.address_le hR hW
    have := words_le_div (e.ge.trans (q.path.size_le hR hW H.given))
    have : words (Θ.a o) + words (Θ.b o) ≤ words (Θ.block o) + 1 := by simp only [words, wordBits, QSig.block]; omega
    exact ⟨Nat.cast_le.2 (h.ops_le H (by simp only [Le, eval_add, eval_C, Work.copyFree_ops]; omega)),
      by simp [growth, calls]; omega, h.2, le_rfl, le_rfl⟩
  | fresh s z _ _ t ih =>
    have hz := z.e.le hR hW; have hs := z.le_val hR hW
    exact .scope (ih hR hW H.scope.2) (Demand.Below.ops_le ⟨rfl, hz.1, hz.2 _⟩ H.scope.1
      (.add .num (.mul .num (words_le_div hs)))) hz.1 (hn := Nat.add_le_add_right hs _)
  | prim P =>
    have h := H.given
    simp only [growth, List.forall_mem_cons, Nat.cast_le] at h
    exact ⟨h.1.trans (by simpa [growth] using mod_cast Nat.le_mul_of_pos_right x (addendOps_pos N)),
      by simp [growth, calls, h], by simp [growth, peak, h], by simp [growth, stack, h], by simp [growth, ancillas, h]⟩

end Stmt

/-- The measures in closed form. -/
theorem Stmt.bounded_growth (S : Stmt Θ R W Q) {L : Majorants} (hR : R.Below L.R x) (hW : W.Below L.W x)
    (given : ∀ y ∈ (S.growth L).given, y ≤ x) :
    let g := S.growth L
    S.Measured (g.work.eval x * addendOps (g.addend.eval x)) (g.work.eval x) (g.peak.eval x) (g.space.eval x)
      (g.space.eval x) :=
  have h := S.covered hR hW ⟨given, le_rfl⟩
  ⟨h.ops, h.calls, h.peak, h.stack, h.ancillas⟩

/-- The bounds that the tests on the polynomials give. -/
public theorem Stmt.Measured.of_growth {S : Stmt Θ R W Q} {c s d e f : ℕ} (hx : 1 ≤ x) (L : Majorants)
    (hR : R.Below L.R x) (hW : W.Below L.W x) (h : (S.growth L).work.under c (d + 1) &&
      (S.growth L).extent.under (2 ^ 65) (e + 1) && (S.growth L).space.under s (f + 1) && (S.growth L).given.isEmpty) :
    S.Measured (4 * c * x ^ (d + e)) (c * x ^ d) (2 ^ 65 * x ^ e) (s * x ^ f) (s * x ^ f) := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨work, extent⟩, space⟩, given⟩ := h
  obtain ⟨ops, calls, peak, stack, ancillas⟩ := S.bounded_growth hR hW (given ▸ nofun)
  replace work := eval_le_of_under hx work
  replace extent := eval_le_of_under hx extent
  replace space := eval_le_of_under hx space
  have addend : addendOps ((S.growth L).addend.eval x) ≤ 4 * x ^ e := by
    have := le_eval_max.2.trans extent
    have pos : 1 ≤ x ^ e := Nat.one_le_pow _ _ hx
    rw [addendOps_def]
    omega
  exact ⟨ops.trans (Nat.cast_le.2 ((Nat.mul_le_mul work addend).trans_eq (by ring))), calls.trans work,
    peak.trans (le_eval_max.1.trans extent), stack.trans space, ancillas.trans space⟩

end Lang

end Crypto
