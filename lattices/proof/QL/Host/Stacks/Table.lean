/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Heap.Program
public import QL.Host.Stacks.Rounds
public import QL.Host.Oblivious.Round

/-! # The machine with stacks as a table of rules

The small machine runs on the heap; its orders to the host are the names that it calls. -/

public section

open scoped ENNReal

namespace QL.Tape

open QL.BinaryTree Machine Pointer

/-- `nil` if the value of `e` is the given tree, in a configuration other than `nil`. -/
@[expose] def isEx : BinaryTree → TreeEx → TreeEx
  | .nil, e => e
  | a ⫶ b, e => .ifNil e .self (.ifNil (isEx a (.hd e)) (isEx b (.tl e)) .self)

theorem rows_isEx (t : BinaryTree) {e : TreeEx} (h : e.rows = 0) : (isEx t e).rows = 0 := by
  induction t generalizing e <;> simp_all [isEx, TreeEx.rows]

theorem eval_isEx {y : BinaryTree} (hy : y ≠ nil) (t : BinaryTree) (e : TreeEx) :
    (isEx t e).eval y = nil ↔ e.eval y = t := by
  induction t generalizing e with
  | nil => rfl
  | cons a b iha ihb => cases h : e.eval y <;> simp [isEx, TreeEx.eval, h, hy, iha, ihb, ite_eq_iff]

/-- The actions on the stacks `0, …, w` that the host carries out on an order. -/
@[expose] def orders (w : ℕ) : List Act := [.ext false, .ext true, .stamp] ++
  (List.range (w + 1)).flatMap fun j => [.push j none, .push j (some false), .push j (some true), .pop j]

theorem length_orders (w : ℕ) : (orders w).length = 4 * w + 7 := by simp [orders]; omega

/-- The names of the small machine. -/
abbrev Order (w : ℕ) : Type := {a // a ∈ orders w}

theorem card_order {w : ℕ} : Fintype.card (Order w) ≤ 4 * w + 7 :=
  (Fintype.card_of_subtype (orders w).toFinset (by simp)).trans_le
    ((List.toFinset_card_le _).trans_eq (length_orders w))

/-- The instruction and the value in which an action is ordered. -/
@[expose] def Act.key : Act → BinaryTree
  | .push j s => pushC ⫶ enc (j, s)
  | .pop j => popC ⫶ enc j
  | .ext b => extC ⫶ enc b
  | _ => stampC ⫶ nil

/-- The value after the action. -/
@[expose] def Act.back : Act → Sym → BinaryTree
  | .pop _, s => enc s
  | _, _ => nil

variable {w : ℕ}

/-- The action is ordered, and the run goes on below the instruction. -/
@[expose] def Order.rule (a : Order w) : Rule (Order w) where
  test := .ifNil (isEx a.1.key.hd (.hd (.tl .self))) (isEx a.1.key.tl (.hd .self)) .self
  name := a
  next s := .cons (.quote (a.1.back s)) (.tl (.tl .self))

/-- A step of the machine itself, at an instruction for which `e` is `nil`. -/
@[expose] def ownRule (e next : TreeEx) : Rule (Order w) :=
  ⟨.ifNil (.tl .self) .self (.ifNil asksEx e .self), none, fun _ => next⟩

/-- The rules: a step, the opening of a marked instruction, the orders. -/
@[expose] def table (w : ℕ) : List (Rule (Order w)) :=
  ownRule markEx stepEx :: ownRule .nil openEx :: (orders w).attach.map Order.rule

theorem rows_table : ∀ r ∈ table w, r.test.rows = 0 ∧ ∀ s, (r.next s).rows ≤ 14 := by
  simp only [table, List.forall_mem_cons, List.forall_mem_map]
  refine ⟨⟨rfl, fun _ => rows_stepEx.le⟩, ⟨rfl, fun _ => (by decide : openEx.rows ≤ 14)⟩, fun a _ => ⟨?_, fun s => ?_⟩⟩
  · simp [Order.rule, TreeEx.rows, rows_isEx _ (e := .hd (.tl .self)) rfl, rows_isEx _ (e := .hd .self) rfl]
  · have back : (TreeEx.quote (a.1.back s)).rows ≤ 13 := by
      obtain ⟨_ | _ | _ | _ | _ | _, -⟩ := a <;> rcases s with _ | _ | _ <;> simp only [Act.back] <;> decide
    exact Nat.succ_le_succ back

variable {v k c : BinaryTree} {a : Act} {nx : Sym → BinaryTree × BinaryTree}

private theorem test_rule (o : Order w) : o.rule.test.eval (v ⫶ k) = nil ↔ k.hd = o.1.key.hd ∧ v = o.1.key.tl := by
  simp [Order.rule, TreeEx.eval, ite_eq_iff, eval_isEx]

private theorem key_inj {a b : Order w} (hd : a.1.key.hd = b.1.key.hd) (tl : a.1.key.tl = b.1.key.tl) : a = b := by
  have given (o : Order w) : o.1 ≠ .stay ∧ o.1 ≠ .halt := by
    constructor <;> intro e <;> simpa [orders, e] using o.2
  have := given a
  have := given b
  refine Subtype.ext ?_
  generalize a.1 = x, b.1 = y at *
  cases x <;> cases y <;> simp_all [Act.key, pushC, popC, extC, stampC, ofUnary_zero, ofUnary_succ, enc_inj]

private theorem pick_order (o : Order w) (k : BinaryTree) :
    pick (table w) (o.1.key.tl ⫶ o.1.key.hd ⫶ k) = some o.rule := by
  have foreign : asksEx.eval (o.1.key.tl ⫶ o.1.key.hd ⫶ k) ≠ nil := by
    rw [Ne, eval_asksEx]
    obtain ⟨_ | _ | _ | _ | _ | _, -⟩ := o <;> simp [Act.key, pushC, popC, extC, stampC]
  have some : (pick ((orders w).attach.map Order.rule) (o.1.key.tl ⫶ o.1.key.hd ⫶ k)).isSome :=
    List.find?_isSome.2 ⟨o.rule, List.mem_map_of_mem (List.mem_attach ..), by simp [test_rule]⟩
  obtain ⟨r, found⟩ := Option.isSome_iff_exists.1 some
  obtain ⟨o', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
  have holds := List.find?_some found
  have same := (test_rule o').1 (of_decide_eq_true holds)
  obtain rfl := key_inj same.1 same.2
  rw [pick, table, List.find?_cons_of_neg (by simp [ownRule, TreeEx.eval, foreign]),
    List.find?_cons_of_neg (by simp [ownRule, TreeEx.eval, foreign])]
  exact found

/-- The table does what the machine does. -/
theorem Does.pick (h : Does w v k a nx) : a = .halt ∧ pick (table w) (v ⫶ k) = none ∨
    ∃ r, pick (table w) (v ⫶ k) = some r ∧ (∀ s, (r.next s).eval (v ⫶ k) = (nx s).1 ⫶ (nx s).2) ∧
      (a = .stay ∧ r.name = none ∨ ∃ mem, r.name = some ⟨a, mem⟩) := by
  have order (a : Act) (mem : a ∈ orders w) (k) : ∃ r, Pointer.pick (table w) (a.key.tl ⫶ a.key.hd ⫶ k) = some r ∧
      (∀ s, (r.next s).eval (a.key.tl ⫶ a.key.hd ⫶ k) = a.back s ⫶ k) ∧
      (a = .stay ∧ r.name = none ∨ ∃ mem, r.name = some ⟨a, mem⟩) :=
    ⟨_, pick_order ⟨a, mem⟩ k, fun _ => by simp [Order.rule, TreeEx.eval], .inr ⟨mem, rfl⟩⟩
  cases h with
  | halt =>
    refine .inl ⟨rfl, List.find?_eq_none.2 ?_⟩
    simp only [table, List.forall_mem_cons, List.forall_mem_map, decide_eq_true_eq, test_rule]
    refine ⟨nofun, nofun, ?_⟩
    rintro ⟨_ | _ | _ | _ | _ | _, _⟩ - ⟨⟨⟩, -⟩
  | step _ k hc plain =>
    exact .inr ⟨ownRule markEx stepEx, List.find?_cons_of_pos (by simp [ownRule, TreeEx.eval, eval_asksEx, markEx, *]),
      fun _ => eval_stepEx .., .inl ⟨rfl, rfl⟩⟩
  | note _ k hc marked =>
    refine .inr ⟨ownRule .nil openEx, ?_, fun _ => rfl, .inl ⟨rfl, rfl⟩⟩
    simp [Pointer.pick, table, ownRule, TreeEx.eval, eval_asksEx, markEx, *]
  | push s k hj => exact .inr (order (.push _ s) (by rcases s with _ | _ | _ <;> simp [orders, hj]) k)
  | pop k hj => exact .inr (order (.pop _) (by simp [orders, hj]) k)
  | ext b k => exact .inr (order (.ext b) (by cases b <;> simp [orders]) k)
  | stamp k => exact .inr (order .stamp (by simp [orders]) k)

theorem heard_symW (s : Sym) : heard (symW s) = s := by rcases s with _ | _ | _ <;> decide

variable {ω : Type} (O : FnT outerSig ω) (x : ℝ≥0∞) (w) (Y : ℕ∞)

/-- What an action is worth on the stacks, if `x` is paid for each unit of its cost. -/
@[expose] noncomputable def Act.worth (a : Act) (G : (St × Sym) ⊕ List Bool × St → ω → ℝ≥0∞) (ν : St × ω) : ℝ≥0∞ :=
  ⨅ _ : a.Ok ν.1 w Y, x * a.cost ν.1 + a.value O ν.1 G ν.2

/-- The orders; the answer is the symbol that comes back. -/
@[expose] noncomputable def ordered : FnT (callSig (asks (Order w))) (St × ω) := fun q f =>
  q.1.1.worth w O x Y (Sum.elim (fun p μ => f (symW p.2) (p.1, μ)) ⊤)

variable {O x w Y}

theorem good_ordered (hO : O.Good ⊤) : (ordered w O x Y).Good ⊤ := .of_apply fun q f g c le ν => by
  simp only [ordered, Act.worth, ENNReal.add_iInf, add_left_comm c]
  exact iInf_mono fun _ => add_le_add_right (Act.value_le hO
    (Sum.rec (fun _ _ => le _ trivial _) fun _ _ => le_top.trans_eq (add_top c).symm) _ _) _

variable {y s τ : ℝ≥0∞} {cap : ℕ} {F : List Bool × St → ω → ℝ≥0∞} {σ : St} {μ : ω}

/-- The turns of the small machine and the orders are worth no more than the rounds; the first round leaves `s`. -/
theorem turns_le_rounds (hO : O.Good ⊤) (price : s + (y + x) ≤ τ) (n : ℕ) :
    s + turns (table w) (ordered w O x Y) y cap (Act.halt.worth w O x Y (Sum.elim ⊤ F)) n (v ⫶ k) (σ, μ) ≤
      rounds O τ w cap Y F (n + 1) v k σ μ := by
  induction n generalizing v k σ μ s with
  | zero =>
    refine le_iInf fun _ => le_add_right ((add_zero s).trans_le (le_self_add.trans (price.trans ?_)))
    exact le_mul_of_one_le_right' (Nat.one_le_cast.2 (Act.cost_pos ..))
  | succ n ih =>
    refine le_iInf fun ⟨small, a, nx, does, ok⟩ => ?_
    have once (z : ℝ≥0∞) : z ≤ z * a.cost σ := le_mul_of_one_le_right' (Nat.one_le_cast.2 (a.cost_pos σ))
    have paid : s + (y + x * a.cost σ) ≤ τ * a.cost σ := by grw [← price, add_mul, add_mul, ← once, ← once y]
    replace ih v k σ μ := le_add_self.trans (ih (v := v) (k := k) (σ := σ) (μ := μ) price)
    rw [does.plan_eq, turns, iInf_pos small, turn]
    obtain ⟨rfl, none⟩ | ⟨r, picked, next, ⟨rfl, own⟩ | ⟨mem, named⟩⟩ := does.pick
    · grw [none, Option.elim_none, Act.worth, iInf_pos ok, ← add_assoc y, ← add_assoc, paid]
      rfl
    · grw [picked, Option.elim_some, own, Option.elim_none, next, ih, ← paid, ← add_assoc, ← le_self_add (a := y)]
      rfl
    · simp only [picked, Option.elim_some, named, ordered, Act.worth, iInf_pos ok, next, heard_symW]
      grw [← add_assoc y, ← add_assoc, paid]
      refine add_le_add_right ?_ _
      cases a
      case ext => exact hO.mono_apply _ (fun _ _ _ => iInf_mono fun _ => ih ..) μ
      case stamp => exact hO.mono_apply _ (fun _ _ _ => ih ..) μ
      case halt => simp [orders] at mem
      all_goals exact ih ..

end QL.Tape
