/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Array.Basic
public import QL.Run.Short.Sim.Plain
public import QL.Poly.Machine.Interpreter
public import QL.Text.Alg.Memory.Keeper.Beside
public import QL.Text.Alg.Records.Shown

/-! # The runs of an interpreted program as a valuation

A program is run by the interpreter. What its configurations are worth is again a `World`, with a state beside that of
the oracles. -/

public section

open scoped ENNReal

namespace QL.Tape

open QL.BinaryTree

/-- The stack ends with the instruction to stop, which holds the input `x` so that its cells are counted. -/
private inductive Ends (x : BinaryTree) : BinaryTree → Prop
  | stop : Ends x (stopC ⫶ x)
  | more {c l} : Ends x l → Ends x (c ⫶ l)

private theorem Ends.mem {x l} (h : Ends x l) : x ∈ l.subs := by
  induction h with
  | stop => exact mem_right (self_mem_subs _)
  | more _ ih => exact mem_right ih

private theorem Ends.tail {x c l : BinaryTree} (h : Ends x (c ⫶ l)) (hc : c.Goes) : Ends x l := by
  cases h
  exacts [absurd hc (by decide), ‹_›]

private theorem Ends.next {x c l : BinaryTree} (h : Ends x l) (v) : Ends x (next v c l).2 := by
  unfold BinaryTree.next
  split <;> (try split) <;> first | exact h | exact h.more | exact h.more.more

private theorem Ends.fresh {space : Space} {x v l j} (h : Ends x l) (fits : dag (v ⫶ l) ≤ Space.bound (dag x + j)) :
    Fresh x (v ⫶ l) j := (Space.le_bound.1 fits).imp_right fun fits => by
  have := Finset.card_sdiff_add_card_eq_card (subs_subset (mem_right (a := v) h.mem))
  unfold New dag at *
  omega

/-- Runs of more than `N` steps are cut. -/
@[expose, reducible] noncomputable def World.upTo {ω : Type} (W : World ω) (N : ℕ) : World ω :=
  have cut {n v k σ μ c} {F : ℕ → ℝ≥0∞} (mono : ∀ j, F j ≤ F (j + 1)) (h : ∀ j, W.T (j + 1) v k σ μ ≤ c + F j) :
      W.T (min (n + 1) N) v k σ μ ≤ c + F (min n N) := by
    cases N with
    | zero => simp [W.zero]
    | succ N => exact Nat.succ_min_succ .. ▸ (h _).trans (add_le_add_right (monotone_nat_of_le_succ mono (by omega)) _)
  { W with
    T n := W.T (min n N)
    zero v k σ μ := by simp [W.zero]
    mono n v k σ μ := monotone_nat_of_le_succ (W.mono · v k σ μ) (by omega)
    step _ v c k σ μ hc e d := cut (W.mono · _ _ σ μ) (W.step · v c k σ μ hc e d)
    note _ v k σ μ d e := cut (fun j => W.marking.mono_apply v (W.mono j _ _ σ) μ) (W.note · v k σ μ d e)
    push _ j y k σ μ lt low d := cut (W.mono · _ _ _ μ) (W.push · j y k σ μ lt low d)
    pop _ j k σ μ lt d := cut (W.mono · _ _ _ μ) (W.pop · j k σ μ lt d)
    stamp _ v k σ μ wide d := cut (fun j => W.marking.mono_apply v (W.mono j _ _ σ) μ) (W.stamp · v k σ μ wide d) }

/-- On `κ ⫶ x ⫶ r` the interpreter `I` runs `c` on `x`, its calls being instructions `circ`, in the state
`(κ ⫶ x) ⫶ r`. -/
@[expose] def entering (I c : BinaryTree) : BinaryTree := comp (pair (pair (pair fst (comp snd fst)) (comp snd snd))
  (comp snd (comp fst (pair (pair (quote circ) .id) (pair (quote c) (pair (quote stopC) .id)))))) I

/-- The program `entering I c₀` is started on `κ ⫶ x ⫶ r₀`. `rep p v l τ r τ'`: in the state `p` the configuration `v`,
`l` with the stacks `τ` is held beside `(κ ⫶ x) ⫶ r` and above the stacks `τ'`. There is room for `cap` cells of the
configuration, `R` cells of `r` and `m` cells of the handlers beside the cells of the input. -/
structure Inside [Space] (σ : Type) {ω : Type} (W : World ω) (I c₀ κ x r₀ k : BinaryTree) (s cap R m : ℕ) : Type where
  rep : σ → BinaryTree → BinaryTree → St → BinaryTree → St → Prop
  base : W.Room (κ ⫶ x ⫶ r₀) (entering I c₀ ⫶ k) (30 * s + 2 * cap + R + m + I.size + 600)
  small : ∀ {p v l τ r τ'}, rep p v l τ r τ' → New x r R
  step : ∀ {p v c l τ r τ'}, c.Own → rep p v (c ⫶ l) τ r τ' → rep p (next v c l).1 (next v c l).2 τ r τ'

/-- The handler has the instruction `c` carried out by the machine below. -/
structure Passes (trap : BinaryTree → BinaryTree) (go : (x v c : BinaryTree) → BinaryTree)
    (back : (x v c l r : BinaryTree) → BinaryTree) (c : BinaryTree) : Prop where
  known : c.Goes := by decide
  trapped : trap c ≠ nil := by decide
  enter : ∀ x v, go x v c = c ⫶ v := by intros; rfl
  leave : ∀ x v l r, back x v c l r = x ⫶ r ⫶ l := by intros; rfl

namespace Inside

variable {space : Space} {σ ω : Type} {W : World ω} {trap : BinaryTree → BinaryTree}
  {go : (x v c : BinaryTree) → BinaryTree}
  {back : (x v c l r : BinaryTree) → BinaryTree} {out : (x v : BinaryTree) → BinaryTree}
  {I c₀ κ x₀ r₀ k v c l x : BinaryTree} {s cap R m n : ℕ} {B : Inside σ W I c₀ κ x₀ r₀ k s cap R m} {τ τ' : St}
  {μ : σ × ω} {z : ℝ≥0∞}

private theorem room {p} (h : B.rep p v l τ x τ') (fresh : Fresh x₀ (v ⫶ l) cap) :
    W.Room (((κ ⫶ x₀) ⫶ x) ⫶ v ⫶ l) (I ⫶ k) (30 * s + (cap + 1 + m)) :=
  have input : x₀ ∈ ((κ ⫶ x₀ ⫶ r₀) ⫶ entering I c₀ ⫶ k).subs := mem_left (mem_right (mem_left (by simp)))
  B.base.fresh (fresh.imp fun new => ((((New.mem (mem_left (mem_left (by simp)))).cons (.mem input)).cons
    ((B.small h).up input)).cons (new.up input)).cons ((New.size ..).cons (.mem (mem_right (mem_right (by simp))))))
    (by omega)

variable (B) in
/-- The run of the interpreter, for any way to hold the configuration. -/
noncomputable def T (n : ℕ) (v l : BinaryTree) (τ : St) (μ : σ × ω) : ℝ≥0∞ :=
  ⨆ (_ : Ends x₀ l) (x) (τ') (_ : B.rep μ.1 v l τ x τ'),
    if dag (v ⫶ l) ≤ Space.bound (dag x₀ + cap) ∨ n = 0 then W.T n (((κ ⫶ x₀) ⫶ x) ⫶ v ⫶ l) (I ⫶ k) τ' μ.2 else ⊤

private theorem le_T (ends : Ends x₀ l) (h : B.rep μ.1 v l τ x τ') :
    W.T n (((κ ⫶ x₀) ⫶ x) ⫶ v ⫶ l) (I ⫶ k) τ' μ.2 ≤ B.T n v l τ μ :=
  le_iSup₂_of_le ends x (le_iSup₂_of_le τ' h (by split <;> simp))

private theorem T_le (fits : dag (v ⫶ l) ≤ Space.bound (dag x₀ + cap)) (h : Ends x₀ l → ∀ x τ', B.rep μ.1 v l τ x τ' →
      W.Room (((κ ⫶ x₀) ⫶ x) ⫶ v ⫶ l) (I ⫶ k) (30 * s + (cap + 1 + m)) →
      W.T n (((κ ⫶ x₀) ⫶ x) ⫶ v ⫶ l) (I ⫶ k) τ' μ.2 ≤ z) : B.T n v l τ μ ≤ z :=
  iSup₂_le fun ends x => iSup₂_le fun τ' e =>
    (ite_eq_left (.inl fits)).trans_le (h ends x τ' e (room e (ends.fresh fits)))

theorem zero : B.T 0 v l τ μ = 0 := by simp [T, W.zero]

theorem mono : B.T n v l τ μ ≤ B.T (n + 1) v l τ μ := iSup₂_mono fun _ x => iSup₂_mono fun τ' _ => by
  by_cases fits : dag (v ⫶ l) ≤ Space.bound (dag x₀ + cap) <;> simp [fits, W.mono]

theorem start (h : B.rep μ.1 (circ ⫶ x₀) (c₀ ⫶ stopC ⫶ x₀) τ r₀ τ') :
    W.T n (κ ⫶ x₀ ⫶ r₀) (entering I c₀ ⫶ k) τ' μ.2 ≤ (40 : ℕ) * W.τ + B.T n (circ ⫶ x₀) (c₀ ⫶ stopC ⫶ x₀) τ μ :=
  (W.steps (((Eval.pair (.pair (.pair .fst (.comp .snd .fst)) (.comp .snd .snd)) (.comp .snd (.comp .fst
    (.pair (.pair .quote .id) (.pair .quote (.pair .quote .id)))))).andThen ..).mono (by omega)) B.base (by omega)
      ..).trans (add_le_add_right (le_T (.more .stop) h) _)

/-- The room at the start. -/
theorem room_start {ω₁ j} {V : World ω₁} (le : c.size + j + 40 ≤ cap)
    (cells : V.cap = Space.bound (dag x₀ + cap) := by rfl) (record : V.most = cap := by rfl) :
    V.Room (circ ⫶ x₀) (c ⫶ stopC ⫶ x₀) j := by
  have := (((New.size x₀ circ).cons .refl).cons ((New.size _ c).cons ((New.size _ stopC).cons .refl))).dag_le
  refine ⟨cells ▸ Space.le_bound.2 (.inr ?_), record ▸ Nat.cast_le.2 (by omega), fun free => by
    simp [cells, Space.bound, free]⟩
  simp [circ, stopC] at this ⊢
  omega

variable (H : Interprets trap go back out I s)
include H

private theorem first {y w k' ν j} (h : Steps (s - 1) (next y I k).1 (next y I k).2 w k')
    (near : W.Room y (I ⫶ k) (30 * s + j)) : W.T (n + 1) y (I ⫶ k) τ' ν ≤ s * W.τ + W.T n w k' τ' ν := by
  have pos := H.pos
  grw [W.step n _ I k τ' ν H.plain.1 H.plain.2 near.fits,
    W.steps h (near.new (New.step ..) (n := 14 * s) (by omega)) (by omega), ← add_assoc, ← one_add_mul]
  exact add_le_add_left (mul_le_mul_left (by norm_cast; omega) _) _

/-- An instruction that the interpreter carries out. -/
theorem own (own : trap c = nil) (hc : c.Own) (fits : dag (v ⫶ c ⫶ l) ≤ Space.bound (dag x₀ + cap)) :
    B.T (n + 1) v (c ⫶ l) τ μ ≤ s * W.τ + B.T n (next v c l).1 (next v c l).2 τ μ := T_le fits fun ends x τ' e near =>
  (first H (H.rest _ v c l k (by omega) own) near).trans
    (add_le_add_right (le_T ((ends.tail (by omega)).next v) (B.step hc e)) _)

/-- What is known when the handler has named the program and argument `y` and the stack `K` lies below it: there is
room, also for a result `r` with few cells of its own, and the run goes on if `back r` is a configuration on `l`. -/
structure Handed (B : Inside σ W I c₀ κ x₀ r₀ k s cap R m) (y l K : BinaryTree) (back : BinaryTree → BinaryTree) :
    Prop where
  near : W.Room y.tl (y.hd ⫶ K) (14 * s + cap + m)
  leave : ∀ r, Steps s r K (back r) (I ⫶ k)
  room : ∀ r j i, New x₀ r j → j + i ≤ 14 * s + cap + m → W.Room r K i
  after : ∀ {n r a p τ x τ' ν}, B.rep p a l τ x τ' → back r = ((κ ⫶ x₀) ⫶ x) ⫶ a ⫶ l →
    (New x₀ a cap → New x₀ r (cap + m)) → W.T n r K τ' ν ≤ s * W.τ + B.T n a l τ (p, ν)

/-- An instruction that goes to the handler. -/
theorem hand_succ (hc : c.Goes) (trapped : trap c ≠ nil) (fits : dag (v ⫶ c ⫶ l) ≤ Space.bound (dag x₀ + cap))
    (h : ∀ x τ' K, B.rep μ.1 v (c ⫶ l) τ x τ' → B.Handed (go ((κ ⫶ x₀) ⫶ x) v c) l K (back ((κ ⫶ x₀) ⫶ x) v c l) →
      W.T n (go ((κ ⫶ x₀) ⫶ x) v c).tl ((go ((κ ⫶ x₀) ⫶ x) v c).hd ⫶ K) τ' μ.2 ≤ z) :
    B.T (n + 1) v (c ⫶ l) τ μ ≤ s * W.τ + z := T_le fits fun ends x τ' e near => by
  obtain ⟨R, enter, leave⟩ := H.hand _ v c l k hc trapped
  have new := (New.step ..).trans enter.new
  have pos := H.pos
  have room r j i (fresh : Fresh x₀ r j) (le : j + i ≤ 14 * s + cap + m) : W.Room r R i :=
    near.fresh (fresh.imp fun e => (e.up (mem_left (mem_right (mem_right ends.mem)))).cons
      (new.trans (.mem (mem_right (mem_right (self_mem_subs _)))))) (by omega)
  refine (first H enter near).trans (add_le_add_right (h x τ' R e
    ⟨near.new new (by omega), leave, fun r j i e => room r j i (.inr e), ?_⟩) _)
  intro n r a p τ x' τ' ν kept next new
  have rest := ends.tail hc
  by_cases short : dag (a ⫶ l) ≤ Space.bound (dag x₀ + cap)
  · exact (W.steps (next ▸ leave r) (room r _ (14 * s)
      ((rest.fresh short).imp fun e => new (e.trans (.mem (mem_left (by simp))))) (by omega)) le_rfl ..).trans
      (add_le_add_right (le_T (μ := (p, ν)) rest kept) _)
  · cases n with
    | zero => simp [W.zero]
    | succ => exact le_add_left (le_iSup₂_of_le rest x' (le_iSup₂_of_le τ' kept (by simp [short])))

@[inherit_doc hand_succ]
theorem hand (hc : c.Goes) (trapped : trap c ≠ nil) (fits : dag (v ⫶ c ⫶ l) ≤ Space.bound (dag x₀ + cap))
    (h : ∀ x τ' K, B.rep μ.1 v (c ⫶ l) τ x τ' → B.Handed (go ((κ ⫶ x₀) ⫶ x) v c) l K (back ((κ ⫶ x₀) ⫶ x) v c l) →
      W.T n (go ((κ ⫶ x₀) ⫶ x) v c).tl ((go ((κ ⫶ x₀) ⫶ x) v c).hd ⫶ K) τ' μ.2 ≤ z) :
    B.T n v (c ⫶ l) τ μ ≤ s * W.τ + z := by
  cases n
  exacts [zero.trans_le zero_le, hand_succ H hc trapped fits fun x τ' R e r => (W.mono ..).trans (h x τ' R e r)]

theorem stop (fits : v.size + 20 ≤ cap)
    (h : ∀ x τ', B.rep μ.1 v (stopC ⫶ x₀) τ x τ' → W.T n (out ((κ ⫶ x₀) ⫶ x) v) k τ' μ.2 ≤ z) :
    B.T n v (stopC ⫶ x₀) τ μ ≤ s * W.τ + z :=
  T_le (Space.le_bound.2 (.inr (((New.size _ v).cons ((New.size _ stopC).cons .refl)).dag_le.trans
    (by simp [stopC]; omega))))
    fun _ x τ' e near => (W.steps (H.stop _ v _ k) near (by omega) ..).trans (add_le_add_right (h x τ' e) _)

/-! ## Instructions that are passed on -/

private theorem pass (P : Passes trap go back c) (fits : dag (v ⫶ c ⫶ l) ≤ Space.bound (dag x₀ + cap))
    (h : ∀ x τ' R, B.rep μ.1 v (c ⫶ l) τ x τ' → W.Room v (c ⫶ R) (cap + m) →
      (∀ {n a τ τ' ν}, B.rep μ.1 a l τ x τ' → W.T n a R τ' ν ≤ s * W.τ + B.T n a l τ (μ.1, ν)) →
      W.T n v (c ⫶ R) τ' μ.2 ≤ z) : B.T n v (c ⫶ l) τ μ ≤ s * W.τ + z :=
  hand H P.known P.trapped fits fun x τ' R e r => by
    have near := r.near
    rw [P.enter] at near ⊢
    exact h x τ' R e (near.mono (by omega)) fun e => r.after e (P.leave ..) (·.mono le_self_add)

omit H in
private theorem twice {j : ℕ} {y : ℝ≥0∞} (pos : 1 ≤ j) :
    s * W.τ + (j * W.τ + (s * W.τ + y)) ≤ j * ((2 * s + 1 : ℕ) * W.τ) + y := by
  rw [← add_assoc, ← add_assoc, ← add_mul, ← add_mul, ← mul_assoc]
  exact add_le_add_left (mul_le_mul_left (by norm_cast; nlinarith) _) _

theorem note (P : Passes trap go back noteC) {v : BinaryTree}
    (keep : ∀ x τ', B.rep μ.1 (enc v.prefixCode) (noteC ⫶ l) τ x τ' → B.rep μ.1 nil l τ x τ')
    (fits : dag (enc v.prefixCode ⫶ noteC ⫶ l) ≤ Space.bound (dag x₀ + cap)) (cheap : noteCost v ≤ cap) :
    B.T (n + 1) (enc v.prefixCode) (noteC ⫶ l) τ μ ≤
      noteCost v * ((2 * s + 1 : ℕ) * W.τ) + (W.marking.beside σ).mark v (B.T n nil l τ) μ :=
  (pass H P fits fun x τ' R e near after =>
    have near := near.mono (n := noteCost v) (by omega)
    (W.note n v R τ' μ.2 (mod_cast near.1) near.2.1).trans (add_le_add_right
      (W.marking.le v _ _ _ (fun _ => after (keep x τ' e)) μ.2) _)).trans (twice (by simp [noteCost]))

variable (B) in
/-- The valuation for programs that neither use stacks nor record; a step costs `y`. -/
@[expose, reducible] noncomputable def world (plain : ∀ c : BinaryTree, c.Own → c.Quiet → trap c = nil)
    (y : ℝ≥0∞) (hy : s * W.τ ≤ y) : World (σ × ω) where
  T := B.T
  τ := y
  cap := Space.bound (dag x₀ + cap)
  most := cap
  marking := .forbid
  zero _ _ _ _ := zero
  mono _ _ _ _ _ := mono
  step _ _ c _ _ _ hc e fits := (own H (plain c hc e) hc fits).trans (add_le_add_left hy _)
  note _ _ _ _ _ _ _ := le_top.trans_eq (add_top _).symm

end Inside

end QL.Tape
