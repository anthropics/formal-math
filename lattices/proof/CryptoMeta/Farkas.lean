/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-! # Certificates of infeasibility for polynomial inequalities over the naturals

An inequality between sums of monomials is refuted by adding multiples of hypotheses and dividing with rounding. The
operations are written with recursors, so that the kernel checks a refutation by one short evaluation. -/

namespace Crypto.Farkas

/-- The values of the variables. -/
public abbrev Ctx : Type := Lean.RArray Nat

/-- The value of variable `i`; an abbreviation, since the kernel unfolds these first. -/
public noncomputable abbrev Ctx.val (ρ : Ctx) (i : Nat) : Nat :=
  Lean.RArray.rec (fun x => x) (fun p _ _ l r => (Nat.ble p i).rec l r) ρ

/-- Polynomial expressions. -/
public inductive Expr : Type where
  | num (n : Nat)
  | var (i : Nat)
  | add (a b : Expr)
  | mul (a b : Expr)

/-- The value. -/
public noncomputable abbrev Expr.eval (ρ : Ctx) (e : Expr) : Nat :=
  Expr.rec (fun n => n) (fun i => ρ.val i) (fun _ _ a b => Nat.add a b) (fun _ _ a b => Nat.mul a b) e

/-- A product of variables. -/
public inductive Mon : Type where
  | one
  | mul (i : Nat) (m : Mon)

namespace Mon

/-- The value. -/
@[expose] public noncomputable def eval (ρ : Ctx) (m : Mon) : Nat := Mon.rec 1 (fun i _ v => ρ.val i * v) m

/-- Multiplication by a variable, keeping the variables in order. -/
@[expose] public noncomputable def insert (i : Nat) (m : Mon) : Mon :=
  Mon.rec (mul i one) (fun j m m' => Bool.rec (mul j m') (mul i (mul j m)) (Nat.ble i j)) m

/-- The same variables in the same order. -/
@[expose] public noncomputable def beq (m : Mon) : Mon → Bool :=
  Mon.rec (fun m' => Mon.rec true (fun _ _ _ => false) m')
    (fun i _ f m' => Mon.rec false (fun j m' _ => Bool.rec false (f m') (Nat.beq i j)) m') m

variable {ρ : Ctx}

theorem eval_insert (i : Nat) (m : Mon) : (m.insert i).eval ρ = ρ.val i * m.eval ρ := by
  induction m with
  | one => rfl
  | mul j m ih =>
    change eval ρ (Bool.rec (mul j (m.insert i)) (mul i (mul j m)) (Nat.ble i j)) = _
    cases Nat.ble i j
    · exact (congrArg (ρ.val j * ·) ih).trans (Nat.mul_left_comm ..)
    · rfl

theorem eq_of_beq {m m' : Mon} (h : m.beq m' = true) : m = m' := by
  induction m generalizing m' with
  | one => cases m' <;> first | rfl | exact nomatch h
  | mul i m ih =>
    cases m' with
    | one => exact nomatch h
    | mul j m' =>
      change Bool.rec false (m.beq m') (Nat.beq i j) = true at h
      cases e : Nat.beq i j <;> rw [e] at h
      · exact nomatch h
      · rw [Nat.eq_of_beq_eq_true e, ih h]

end Mon

/-- An inequality, as the coefficients of each monomial on the left and on the right. -/
public inductive Ineq : Type where
  | const (l r : Nat)
  | term (m : Mon) (l r : Nat) (p : Ineq)

namespace Ineq

/-- The left side. -/
@[expose] public noncomputable def lhs (ρ : Ctx) (p : Ineq) : Nat :=
  Ineq.rec (fun l _ => l) (fun m l _ _ v => l * m.eval ρ + v) p

/-- The right side. -/
@[expose] public noncomputable def rhs (ρ : Ctx) (p : Ineq) : Nat :=
  Ineq.rec (fun _ r => r) (fun m _ r _ v => r * m.eval ρ + v) p

/-- It holds. -/
public structure Holds (ρ : Ctx) (p : Ineq) : Prop where
  le : p.lhs ρ ≤ p.rhs ρ

/-- With multiples of `m` added to both sides. -/
@[expose] public noncomputable def insert (m : Mon) (l r : Nat) (p : Ineq) : Ineq :=
  Ineq.rec (fun l' r' => Mon.rec (const (Nat.add l l') (Nat.add r r')) (fun _ _ _ => term m l r (const l' r')) m)
    (fun m' l' r' p p' => Bool.rec (term m' l' r' p') (term m' (Nat.add l l') (Nat.add r r') p) (m.beq m')) p

/-- `k • p + q` -/
@[expose] public noncomputable def addMul (k : Nat) (p q : Ineq) : Ineq :=
  Ineq.rec (fun l r => q.insert .one (Nat.mul k l) (Nat.mul k r))
    (fun m l r _ p' => p'.insert m (Nat.mul k l) (Nat.mul k r)) p

/-- Divided by `g + 1`, the constant being rounded. -/
@[expose] public noncomputable def div (g : Nat) (p : Ineq) : Ineq :=
  Ineq.rec (fun l r => const (Nat.div (Nat.add (Nat.sub l r) g) g.succ) (Nat.div (Nat.sub r l) g.succ))
    (fun m l r _ p' => term m (Nat.div (Nat.sub l r) g.succ) (Nat.div (Nat.add (Nat.sub r l) g) g.succ) p') p

/-- Multiplied by a variable. -/
@[expose] public noncomputable def mul (i : Nat) (p : Ineq) : Ineq :=
  Ineq.rec (fun l r => term (.mul i .one) l r (const 0 0)) (fun m l r _ p' => term (m.insert i) l r p') p

/-- The left side is visibly the larger. -/
@[expose] public noncomputable def absurd (p : Ineq) : Bool :=
  Ineq.rec (fun l r => Nat.ble r.succ l) (fun _ l r _ b => Bool.rec false b (Nat.ble r l)) p

variable {ρ : Ctx} {p q : Ineq} {m : Mon} {k l r g : Nat}

theorem sides_insert : (p.insert m l r).lhs ρ = l * m.eval ρ + p.lhs ρ ∧
    (p.insert m l r).rhs ρ = r * m.eval ρ + p.rhs ρ := by
  induction p with
  | const => cases m <;> simp [insert, lhs, rhs, Mon.eval]
  | term m' l' r' p ih =>
    change lhs ρ (Bool.rec (term m' l' r' (p.insert m l r)) (term m' (l + l') (r + r') p) (m.beq m')) = _ ∧
      rhs ρ (Bool.rec (term m' l' r' (p.insert m l r)) (term m' (l + l') (r + r') p) (m.beq m')) = _
    cases e : m.beq m'
    · exact ⟨(congrArg _ ih.1).trans (Nat.add_left_comm ..), (congrArg _ ih.2).trans (Nat.add_left_comm ..)⟩
    · cases Mon.eq_of_beq e
      exact ⟨(congrArg (· + _) (Nat.add_mul ..)).trans (Nat.add_assoc ..),
        (congrArg (· + _) (Nat.add_mul ..)).trans (Nat.add_assoc ..)⟩

theorem sides_addMul : (addMul k p q).lhs ρ = k * p.lhs ρ + q.lhs ρ ∧ (addMul k p q).rhs ρ = k * p.rhs ρ + q.rhs ρ := by
  induction p with
  | const l r =>
    have := sides_insert (ρ := ρ) (p := q) (m := .one) (l := k * l) (r := k * r)
    rwa [Mon.eval, Nat.mul_one, Nat.mul_one] at this
  | term m l r p ih =>
    refine ⟨sides_insert.1.trans ?_, sides_insert.2.trans ?_⟩
    · exact (congrArg _ ih.1).trans (by simp [lhs, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc])
    · exact (congrArg _ ih.2).trans (by simp [rhs, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc])

theorem div_le {a b : Nat} (h : (g + 1) * a + p.lhs ρ ≤ (g + 1) * b + p.rhs ρ) :
    a + (p.div g).lhs ρ ≤ b + (p.div g).rhs ρ := by
  have down (x : Nat) := Nat.mul_div_le x (g + 1)
  have up (x : Nat) : x < (g + 1) * (x / (g + 1)) + (g + 1) := Nat.lt_mul_div_succ x g.succ_pos
  induction p generalizing a b with
  | const l r =>
    have := down (l - r + g); have := up (r - l)
    have (h : l ≤ r) : (g + 1) * ((l - r + g) / (g + 1)) = 0 := by rw [Nat.div_eq_of_lt (by omega), Nat.mul_zero]
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := g + 1) ?_)
    change (g + 1) * a + l ≤ (g + 1) * b + r at h
    change (g + 1) * (a + (l - r + g) / (g + 1)) < (g + 1) * (b + (r - l) / (g + 1) + 1)
    simp only [Nat.mul_add (g + 1), Nat.mul_one]; omega
  | term m l r p ih =>
    have := down (l - r); have := up (r - l + g)
    have := Nat.mul_le_mul_right (m.eval ρ)
      (show (g + 1) * ((l - r) / (g + 1)) + r ≤ (g + 1) * ((r - l + g) / (g + 1)) + l by omega)
    change (g + 1) * a + (l * _ + p.lhs ρ) ≤ (g + 1) * b + (r * _ + p.rhs ρ) at h
    refine Nat.add_assoc .. ▸ Nat.add_assoc .. ▸
      ih (a := a + (l - r) / (g + 1) * m.eval ρ) (b := b + (r - l + g) / (g + 1) * m.eval ρ) ?_
    simp only [Nat.mul_add (g + 1), Nat.add_mul (_ * _), Nat.mul_assoc] at *; omega

theorem sides_mul {i : Nat} : (p.mul i).lhs ρ = ρ.val i * p.lhs ρ ∧ (p.mul i).rhs ρ = ρ.val i * p.rhs ρ := by
  induction p with
  | const => simp [mul, lhs, rhs, Mon.eval, Nat.mul_comm]
  | term m l r p ih =>
    exact ⟨(congrArg (_ + ·) ih.1).trans (by simp [lhs, Mon.eval_insert, Nat.mul_add, Nat.mul_left_comm]),
      (congrArg (_ + ·) ih.2).trans (by simp [rhs, Mon.eval_insert, Nat.mul_add, Nat.mul_left_comm])⟩

theorem rhs_lt_lhs (h : p.absurd = true) : p.rhs ρ < p.lhs ρ := by
  induction p with
  | const => exact Nat.le_of_ble_eq_true h
  | term m l r p ih =>
    change Bool.rec false p.absurd (Nat.ble r l) = true at h
    cases e : Nat.ble r l <;> rw [e] at h
    · exact nomatch h
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true e)) (ih h)

end Ineq

/-- Pass each monomial of `k * m * e` with its coefficient to `f`. -/
@[expose] public noncomputable def Expr.expand (e : Expr) :
    (f : Mon → Nat → Ineq → Ineq) → (m : Mon) → (k : Nat) → Ineq → Ineq :=
  Expr.rec (fun n f m k => f m (Nat.mul k n)) (fun i f m => f (m.insert i))
    (fun _ _ a b f m k p => a f m k (b f m k p)) (fun _ _ a b f => a (b f)) e

theorem Expr.side_expand {ρ : Ctx} {side : Ineq → Nat} (e : Expr) {f} {c : Nat}
    (h : ∀ m k p, side (f m k p) = c * (k * m.eval ρ) + side p) (m k p) :
    side (e.expand f m k p) = c * e.eval ρ * (k * m.eval ρ) + side p := by
  induction e generalizing f c m k p with
  | num n => exact (h ..).trans (by simp only [eval, Nat.mul_eq]; ac_rfl)
  | var i => exact (h ..).trans (by simp only [eval, Mon.eval_insert]; ac_rfl)
  | add a b iha ihb =>
    exact (iha h ..).trans ((congrArg _ (ihb h ..)).trans (by simp [eval, Nat.mul_add, Nat.add_mul, Nat.add_assoc]))
  | mul a b iha ihb => exact (iha (ihb h) ..).trans (by simp [eval, Nat.mul_comm, Nat.mul_left_comm])

/-- `a + c ≤ b` -/
@[expose] public noncomputable def Ineq.le (a : Expr) (c : Nat) (b : Expr) : Ineq :=
  a.expand (fun m k => insert m k 0) .one 1 (b.expand (fun m k => insert m 0 k) .one 1 (const c 0))

namespace Ineq.Holds

variable (ρ : Ctx)

theorem of_add_le {a b : Expr} {c : Nat} (h : a.eval ρ + c ≤ b.eval ρ) : Holds ρ (.le a c b) := by
  constructor
  rw [Ineq.le, a.side_expand (ρ := ρ) (side := lhs ρ) (c := 1), b.side_expand (ρ := ρ) (side := lhs ρ) (c := 0),
    a.side_expand (ρ := ρ) (side := rhs ρ) (c := 0), b.side_expand (ρ := ρ) (side := rhs ρ) (c := 1)]
  · simpa [lhs, rhs, Mon.eval] using h
  all_goals simp [sides_insert]

public theorem of_le (a b : Expr) (h : a.eval ρ ≤ b.eval ρ) : Holds ρ (.le a 0 b) := of_add_le ρ h

public theorem of_lt (a b : Expr) (h : a.eval ρ < b.eval ρ) : Holds ρ (.le a 1 b) := of_add_le ρ h

public theorem add (k : Nat) (p : Ineq) (k' : Nat) (q : Ineq) (hp : Holds ρ p) (hq : Holds ρ q) :
    Holds ρ (addMul k p (addMul k' q (const 0 0))) :=
  ⟨by simp only [sides_addMul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hp.le) (Nat.add_le_add_right (Nat.mul_le_mul_left _ hq.le) _)⟩

public theorem add_one (k : Nat) (p q : Ineq) (hp : Holds ρ p) (hq : Holds ρ q) : Holds ρ (addMul k p q) :=
  ⟨by simp only [sides_addMul]; exact Nat.add_le_add (Nat.mul_le_mul_left _ hp.le) hq.le⟩

public theorem div (g : Nat) (p : Ineq) (hp : Holds ρ p) : Holds ρ (p.div g) :=
  ⟨by simpa using div_le (a := 0) (b := 0) (by simpa using hp.le)⟩

public theorem mul (i : Nat) (p : Ineq) (hp : Holds ρ p) : Holds ρ (p.mul i) :=
  ⟨by simp only [sides_mul]; exact Nat.mul_le_mul_left _ hp.le⟩

public theorem false (p : Ineq) (hp : Holds ρ p) (h : p.absurd = true) : False :=
  Nat.not_lt.2 hp.le (rhs_lt_lhs h)

end Ineq.Holds

end Crypto.Farkas
