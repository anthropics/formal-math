/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Rat.Cast.OfScientific
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import QL.Tactic.Kernel.Strict
import Crypto.Util.ByRecursor

/-! # Identities of polynomials, checked by evaluation: terms, normal forms, soundness

The kernel computes the normal forms. So a monomial is a number, which is multiplied and compared in one step, and
the functions on terms are applications of recursors. Core's normal form `Expr.toPoly_k` of the same expressions is
slower, in Lean's kernel and in an independent one. -/

public section

namespace QL.Reflect

open Crypto
open Lean.Grind.CommRing (Expr denoteInt_eq)

/-- Terms of rings and fields, over numbered atoms. -/
inductive Term where
  | zero | one
  | nat (k : ℕ)
  | atom (i : ℕ)
  | add (a b : Term) | mul (a b : Term)
  | pow (a : Term) (k : ℕ)
  | neg (a : Term) | sub (a b : Term)
  | div (a b : Term) | inv (a : Term)
  | decimal (m e : ℕ)

variable {α : Type*}

/-- The operations beyond those of semirings. -/
structure Ops (α : Type*) where
  neg : α → α
  sub : α → α → α
  div : α → α → α
  inv : α → α
  decimal : ℕ → ℕ → α

/-- None of them. -/
abbrev Ops.semiring [Zero α] : Ops α := ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩

/-- Those of rings. -/
abbrev Ops.ring [Ring α] : Ops α := ⟨Neg.neg, HSub.hSub, fun _ _ => 0, fun _ => 0, fun _ _ => 0⟩

/-- Those of fields. -/
abbrev Ops.field [Field α] : Ops α := ⟨Neg.neg, HSub.hSub, HDiv.hDiv, Inv.inv, (OfScientific.ofScientific · true ·)⟩

by_recursor eager
/-- The value of a term. -/
@[expose, reducible] def Term.eval [CommSemiring α] (o : Ops α) (ρ : Lean.RArray α) : Term → α
  | zero => 0
  | one => 1
  | nat k => k
  | atom i => ρ.get i
  | add a b => a.eval o ρ + b.eval o ρ
  | mul a b => a.eval o ρ * b.eval o ρ
  | pow a k => a.eval o ρ ^ k
  | neg a => o.neg (a.eval o ρ)
  | sub a b => o.sub (a.eval o ρ) (b.eval o ρ)
  | div a b => o.div (a.eval o ρ) (b.eval o ρ)
  | inv a => o.inv (a.eval o ρ)
  | decimal m e => o.decimal m e

/-- A numerator and a denominator; the denominator zero stands for a term that is not read. -/
abbrev Fraction := Expr × ℕ

/-- A sum or a difference. -/
@[expose] def Fraction.combine (f : Expr → Expr → Expr) (a b : Fraction) : Fraction :=
  bif Nat.beq a.2 b.2 then (f a.1 b.1, a.2) else (f (a.1.mul (.natCast b.2)) (b.1.mul (.natCast a.2)), a.2 * b.2)

/-- A product. -/
@[expose] def Fraction.mul (a b : Fraction) : Fraction := (a.1.mul b.1, a.2 * b.2)

/-- A power; the denominator zero stays. -/
@[expose] def Fraction.pow (a : Fraction) (k : ℕ) : Fraction := (a.1.pow k, bif Nat.beq a.2 0 then 0 else a.2 ^ k)

/-- The negative. -/
@[expose] def Fraction.neg (a : Fraction) : Fraction := (a.1.neg, a.2)

/-- The inverse of the atom `i` is the variable `gap + 1 + i`. Both numbers are to be primes, and many primes stay prime
if `30030 = 2 · 3 · 5 · 7 · 11 · 13` is added. -/
@[expose] def gap : ℕ := 30029

by_recursor
/-- The term and its inverse as fractions. -/
@[expose] def Term.fractions : Term → Fraction × Fraction
  | zero => ((.natCast 0, 1), (.natCast 0, 1))
  | one => ((.natCast 1, 1), (.natCast 1, 1))
  | nat k => ((.natCast k, 1), (.natCast 1, k))
  | atom i => ((.var i, bif i.ble gap then 1 else 0), (.var (gap + 1 + i), 1))
  | add a b => (a.fractions.1.combine .add b.fractions.1, (.natCast 0, 0))
  | mul a b => (a.fractions.1.mul b.fractions.1, a.fractions.2.mul b.fractions.2)
  | pow a k => (a.fractions.1.pow k, a.fractions.2.pow k)
  | neg a => (a.fractions.1.neg, a.fractions.2.neg)
  | sub a b => (a.fractions.1.combine .sub b.fractions.1, (.natCast 0, 0))
  | div a b => (a.fractions.1.mul b.fractions.2, a.fractions.2.mul b.fractions.1)
  | inv a => (a.fractions.2, a.fractions.1)
  | decimal m e => ((.natCast m, 10 ^ e), (.natCast (10 ^ e), m))

by_recursor
/-- The same term for `grind`; division is not read. -/
@[expose] def Term.expr : Term → Expr
  | one => .natCast 1
  | nat k => .natCast k
  | atom i => .var i
  | add a b => a.expr.add b.expr
  | mul a b => a.expr.mul b.expr
  | pow a k => a.expr.pow k
  | neg a => a.expr.neg
  | sub a b => a.expr.sub b.expr
  | zero | div .. | inv _ | decimal .. => .natCast 0

/-- A polynomial: monomials in increasing order, with their coefficients. A monomial is a product of primes, one prime
for each variable. -/
inductive Sum where
  | nil
  | cons (m : ℕ) (c : ℤ) (p : Sum)

/-- `cons m c p` with `c` evaluated; `p` if `c` is zero. -/
@[expose] noncomputable def Sum.push (m : ℕ) (c : ℤ) (p : Sum) : Sum :=
  strictInt c fun c => (Int.beq' c 0).rec (.cons m c p) p

/-- The sum of two polynomials. -/
@[expose] noncomputable def Sum.add (p : Sum) : Sum → Sum :=
  p.rec (fun q => q) fun m c p addP q =>
    q.rec (.cons m c p) fun n d q addQ =>
      (Nat.beq m n).rec ((Nat.ble m n).rec (.cons n d addQ) (.cons m c (addP (.cons n d q))))
        (.push m (c.add d) (addP q))

by_recursor
/-- The product with a term. -/
@[expose] noncomputable def Sum.scale (m : ℕ) (c : ℤ) : Sum → Sum
  | nil => nil
  | cons n d p => strict (m.mul n) fun k => push k (c.mul d) (p.scale m c)

by_recursor
/-- The product of two polynomials. -/
@[expose] noncomputable def Sum.mul (q : Sum) : Sum → Sum
  | nil => nil
  | cons m c p => (q.scale m c).add (q.mul p)

by_recursor
/-- A power. -/
@[expose] noncomputable def Sum.pow (p : Sum) : ℕ → Sum
  | 0 => cons 1 1 nil
  | k + 1 => (p.pow k).mul p

by_recursor
/-- Whether the polynomial has no terms. -/
@[expose] def Sum.isNil : Sum → Bool
  | nil => true
  | cons .. => false

/-- The product of the primes below 256. -/
@[expose] def small : ℕ :=
  64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230

/-- A test that only primes pass. -/
@[expose] def prime (p : ℕ) : Bool := Nat.blt 1 p && Nat.blt p 65536 && Nat.beq (p.gcd small) 1

private theorem prime_of_test {p : ℕ} (h : prime p) : p.Prime := by
  simp only [prime, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  have shares : ∀ m < 256, 2 ≤ m → ¬m.Coprime small := by decide +kernel
  exact Nat.prime_def_le_sqrt.2 ⟨h.1.1, fun m two le dvd =>
    shares m (le.trans_lt (Nat.sqrt_lt.2 h.1.2)) two (Nat.Coprime.coprime_dvd_left dvd h.2)⟩

by_recursor
/-- The normal form. -/
@[expose] noncomputable def normal : Expr → Sum
  | .num c | .intCast c => .push 1 c .nil
  | .natCast k => .push 1 (.ofNat k) .nil
  | .var p => .cons p 1 .nil
  | .neg a => (normal a).scale 1 (.negSucc 0)
  | .add a b => (normal a).add (normal b)
  | .sub a b => (normal a).add ((normal b).scale 1 (.negSucc 0))
  | .mul a b => (normal b).mul (normal a)
  | .pow a k => (normal a).pow k

by_recursor
/-- Whether all variables are numbered by primes. -/
@[expose] def numbered : Expr → Bool
  | .num _ | .natCast _ | .intCast _ => true
  | .var p => prime p
  | .neg a | .pow a _ => numbered a
  | .add a b | .sub a b | .mul a b => numbered a && numbered b

/-- Whether the two terms have the same normal form. -/
@[expose] noncomputable def same (a b : Expr) : Bool := numbered (a.sub b) && (normal (a.sub b)).isNil

section Sound

variable [CommRing α] (ρ : Lean.RArray α)

private noncomputable def monomial (m : ℕ) : α := if m = 0 then 0 else m.factorization.prod fun p k => ρ.get p ^ k

private theorem monomial_one : monomial ρ 1 = 1 := by simp [monomial]

private theorem monomial_prime {p : ℕ} (h : p.Prime) : monomial ρ p = ρ.get p := by
  simp [monomial, h.ne_zero, h.factorization]

private theorem monomial_mul (m n : ℕ) : monomial ρ (m * n) = monomial ρ m * monomial ρ n := by
  by_cases hm : m = 0
  · simp [monomial, hm]
  by_cases hn : n = 0
  · simp [monomial, hn]
  simp [monomial, hm, hn, Nat.factorization_mul hm hn, Finsupp.prod_add_index', pow_add]

private noncomputable def Sum.value : Sum → α
  | .nil => 0
  | .cons m c p => c * monomial ρ m + p.value

private theorem Sum.value_push (m : ℕ) (c : ℤ) (p : Sum) : (push m c p).value ρ = c * monomial ρ m + p.value ρ := by
  rw [push, strictInt_eq]
  cases e : Int.beq' c 0
  · rfl
  · simp [Int.beq'_eq .. ▸ e]

private theorem Sum.value_add (p q : Sum) : (p.add q).value ρ = p.value ρ + q.value ρ := by
  induction p generalizing q with
  | nil => exact (zero_add _).symm
  | cons m c p addP =>
    induction q with
    | nil => exact (add_zero _).symm
    | cons n d q addQ =>
      change value ρ ((Nat.beq m n).rec ((Nat.ble m n).rec (.cons n d ((Sum.cons m c p).add q))
        (.cons m c (p.add (.cons n d q)))) (push m (c + d) (p.add q))) = _
      cases e : Nat.beq m n
      · cases Nat.ble m n
        · simp only [value, addQ]; ring
        · simp only [value, addP]; ring
      · obtain rfl := Nat.eq_of_beq_eq_true e
        simp only [value_push, value, addP, Int.cast_add]; ring

private theorem Sum.value_scale (m : ℕ) (c : ℤ) (p : Sum) : (p.scale m c).value ρ = c * monomial ρ m * p.value ρ := by
  induction p with
  | nil => exact (mul_zero _).symm
  | cons n d p ih =>
    simp only [scale, strict_eq, value_push, value, ih, Int.mul_def, Nat.mul_eq, Int.cast_mul, monomial_mul]; ring

private theorem Sum.value_mul (q p : Sum) : (q.mul p).value ρ = p.value ρ * q.value ρ := by
  induction p with
  | nil => exact (zero_mul _).symm
  | cons m c p ih => simp only [mul, value_add, value_scale, value, ih]; ring

private theorem Sum.value_pow (p : Sum) (k : ℕ) : (p.pow k).value ρ = p.value ρ ^ k := by
  induction k with
  | zero => simp [pow, value, monomial_one]
  | succ k ih => rw [pow, value_mul, ih, pow_succ']

private theorem value_normal (e : Expr) (h : numbered e) : (normal e).value ρ = e.denote ρ := by
  have const (c : ℤ) : (Sum.push 1 c .nil).value ρ = c := by simp [Sum.value_push, monomial_one, Sum.value]
  have neg (p : Sum) : (p.scale 1 (.negSucc 0)).value ρ = -p.value ρ := by simp [Sum.value_scale, monomial_one]
  induction e with
  | num k => exact (const k).trans (denoteInt_eq k).symm
  | natCast k => exact (const k).trans (Int.cast_natCast k)
  | intCast k => exact const k
  | var p => exact (add_zero _).trans (by rw [Int.cast_one, one_mul, monomial_prime ρ (prime_of_test h)]; rfl)
  | neg a ha => exact (neg _).trans (congrArg (- ·) (ha h))
  | add a b ha hb =>
    have h := Bool.and_eq_true_iff.1 h
    exact (Sum.value_add ..).trans (congrArg₂ (· + ·) (ha h.1) (hb h.2))
  | sub a b ha hb =>
    refine (Sum.value_add ..).trans ?_
    rw [neg, ← sub_eq_add_neg]
    exact congrArg₂ (· - ·) (ha (Bool.and_eq_true_iff.1 h).1) (hb (Bool.and_eq_true_iff.1 h).2)
  | mul a b ha hb =>
    have h := Bool.and_eq_true_iff.1 h
    exact (Sum.value_mul ..).trans (congrArg₂ (· * ·) (ha h.1) (hb h.2))
  | pow a k ha => exact (Sum.value_pow ..).trans (congrArg (· ^ k) (ha h))

theorem denote_eq_of_same {a b : Expr} (h : same a b) : a.denote ρ = b.denote ρ := by
  have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 h
  have := value_normal ρ _ h₁
  cases e : normal (a.sub b) with
  | nil => exact sub_eq_zero.1 (this.symm.trans (congrArg (Sum.value ρ) e))
  | cons => rw [e] at h₂; cases h₂

end Sound

theorem Term.denote_expr [CommRing α] (ρ : Lean.RArray α) (t : Term) :
    t.expr.denote ρ = t.eval .ring ρ := by
  induction t with
  | zero | div | inv | decimal => exact Nat.cast_zero
  | one => exact Nat.cast_one
  | nat | atom => rfl
  | add _ _ ha hb => exact congrArg₂ (· + ·) ha hb
  | mul _ _ ha hb => exact congrArg₂ (· * ·) ha hb
  | sub _ _ ha hb => exact congrArg₂ (· - ·) ha hb
  | pow _ k ha => exact congrArg (· ^ k) ha
  | neg _ ha => exact congrArg (- ·) ha

theorem ring_eq [CommRing α] (ρ : Lean.RArray α) (a b : Term) (h : same a.expr b.expr) :
    a.eval .ring ρ = b.eval .ring ρ := by
  rw [← Term.denote_expr, ← Term.denote_expr, denote_eq_of_same ρ h]

/-- The array with the entry `f x` at `k i` for the entry `x` at `i`. -/
def remap {β : Type*} (k : ℕ → ℕ) (f : α → β) : Lean.RArray α → Lean.RArray β
  | .leaf x => .leaf (f x)
  | .branch p l r => .branch (k p) (remap k f l) (remap k f r)

theorem get_remap {β : Type*} {k : ℕ → ℕ} (hk : ∀ p i, k p ≤ k i ↔ p ≤ i) (f : α → β) (ρ : Lean.RArray α) (i : ℕ) :
    (remap k f ρ).get (k i) = f (ρ.get i) := by
  induction ρ with
  | leaf => rfl
  | branch p l r hl hr =>
    have : Nat.ble (k p) (k i) = Nat.ble p i := by rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq, hk]
    simp only [remap, Lean.RArray.get, this] at *
    cases Nat.ble p i <;> assumption

by_recursor
/-- Whether the term has only sums, products and powers. -/
@[expose] def Term.plain : Term → Bool
  | zero | one | nat _ | atom _ => true
  | add a b | mul a b => a.plain && b.plain
  | pow a _ => a.plain
  | neg _ | sub .. | div .. | inv _ | decimal .. => false

theorem Term.map_eval {β : Type*} [CommSemiring α] [CommSemiring β] (φ : α →+* β) (o : Ops β) {ρ : Lean.RArray α}
    {σ : Lean.RArray β} (atoms : ∀ i, φ (ρ.get i) = σ.get i) (t : Term) (h : t.plain) :
    φ (t.eval .semiring ρ) = t.eval o σ := by
  induction t <;> simp_all [eval, plain]

/-- The identity holds for polynomials over `ℤ`, hence over `ℕ`, and is evaluated. -/
theorem semiring_eq [CommSemiring α] (ρ : Lean.RArray α) (a b : Term)
    (h : a.plain && b.plain && same a.expr b.expr) : a.eval .semiring ρ = b.eval .semiring ρ := by
  simp only [Bool.and_eq_true] at h
  have atom {R : Type} [CommSemiring R] (i : ℕ) :
      (remap id MvPolynomial.X ρ).get i = (.X (ρ.get i) : MvPolynomial α R) := get_remap (fun _ _ => .rfl) _ ρ i
  have integers := Term.map_eval (MvPolynomial.map (Nat.castRingHom ℤ)) .ring (ρ := remap id MvPolynomial.X ρ)
    (σ := remap id MvPolynomial.X ρ) fun i => by simp [atom]
  have values := Term.map_eval (MvPolynomial.eval₂Hom (Nat.castRingHom α) id) .semiring
    (ρ := remap id MvPolynomial.X ρ) (σ := ρ) fun i => by simp [atom]
  rw [← values a h.1.1, ← values b h.1.2, MvPolynomial.map_injective _ Nat.cast_injective
    ((integers a h.1.1).trans ((ring_eq _ a b h.2).trans (integers b h.1.2).symm))]

section Field

variable [Field α] [CharZero α] {ρ : Lean.RArray α} {a b : Fraction} {x y : α}

/-- The inverses of the atoms, at their numbers. -/
abbrev inverses : Lean.RArray α → Lean.RArray α := remap (gap + 1 + ·) (·⁻¹)

/-- The fraction has the value `x`, if it is read. -/
def Fraction.Is (ρ : Lean.RArray α) (a : Fraction) (x : α) : Prop := a.2 ≠ 0 → x = a.1.denote ρ / a.2

theorem Fraction.Is.combine {f : Expr → Expr → Expr} (op : α → α → α)
    (hf : ∀ a b, (f a b).denote ρ = op (a.denote ρ) (b.denote ρ)) (hop : ∀ x y z, op x y / z = op (x / z) (y / z))
    (ha : a.Is ρ x) (hb : b.Is ρ y) : (a.combine f b).Is ρ (op x y) := by
  unfold Fraction.combine
  cases e : Nat.beq a.2 b.2
  · intro h
    have ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    change _ = (f _ _).denote ρ / ((a.2 * b.2 : ℕ) : α)
    rw [hf, hop, ha h₁, hb h₂]
    change _ = op (a.1.denote ρ * (b.2 : α) / _) (b.1.denote ρ * (a.2 : α) / _)
    rw [Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 h₂), _root_.mul_comm (a.2 : α),
      mul_div_mul_right _ _ (Nat.cast_ne_zero.2 h₁)]
  · obtain e := Nat.eq_of_beq_eq_true e
    exact fun h => by rw [ha h, hb (e ▸ h), ← e, ← hop, ← hf]; rfl

omit [CharZero α] in
theorem Fraction.Is.mul (ha : a.Is ρ x) (hb : b.Is ρ y) : (a.mul b).Is ρ (x * y) := fun h =>
  have ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
  (congrArg₂ (· * ·) (ha h₁) (hb h₂)).trans
    ((div_mul_div_comm _ _ _ _).trans (congrArg (_ / ·) (Nat.cast_mul _ _).symm))

omit [CharZero α] in
theorem Fraction.Is.pow (ha : a.Is ρ x) (k : ℕ) : (a.pow k).Is ρ (x ^ k) := fun h => by
  have read : a.2 ≠ 0 := fun e => h (by simp [Fraction.pow, e])
  simp only [ha read, Fraction.pow, Bool.eq_false_iff.2 (mt Nat.eq_of_beq_eq_true read), Bool.cond_false, div_pow,
    Nat.cast_pow]
  rfl

omit [CharZero α] in
theorem Fraction.Is.neg (ha : a.Is ρ x) : a.neg.Is ρ (-x) := fun h =>
  (congrArg (- ·) (ha h)).trans (neg_div _ _).symm

omit [CharZero α] in
theorem Fraction.Is.of_eq (h : x = y) (ha : a.Is ρ y) : a.Is ρ x := h ▸ ha

theorem Term.fractions_is (ρ : Lean.RArray α) (t : Term) :
    t.fractions.1.Is (.branch (gap + 1) ρ (inverses ρ)) (t.eval .field ρ) ∧
      t.fractions.2.Is (.branch (gap + 1) ρ (inverses ρ)) (t.eval .field ρ)⁻¹ := by
  have casts (m n : ℕ) {x : α} (h : x = m / n) : Fraction.Is (.branch (gap + 1) ρ (inverses ρ)) (.natCast m, n) x :=
    fun _ => h
  induction t with
  | zero => exact ⟨casts 0 1 (by simp [eval]), casts 0 1 (by simp [eval])⟩
  | one => exact ⟨casts 1 1 (by simp [eval]), casts 1 1 (by simp [eval])⟩
  | nat k => exact ⟨casts k 1 (by simp [eval]), casts 1 k (by simp [eval])⟩
  | atom i =>
    refine ⟨fun h => ?_, fun _ => ?_⟩
    · have le : i.ble gap = true := by simpa [fractions, Bool.cond_eq_ite] using h
      have : Nat.ble (gap + 1) i = false := by simpa [← Bool.not_eq_true, Nat.ble_eq, Nat.lt_succ_iff] using le
      change ρ.get i = (Nat.ble (gap + 1) i).rec (ρ.get i) _ / ((bif i.ble gap then 1 else 0 : ℕ) : α)
      rw [this, le, Bool.cond_true, Nat.cast_one, div_one]
    · have : Nat.ble (gap + 1) (gap + 1 + i) = true := by simp [Nat.ble_eq]
      change (ρ.get i)⁻¹ = (Nat.ble (gap + 1) (gap + 1 + i)).rec _ ((inverses ρ).get (gap + 1 + i)) / ((1 : ℕ) : α)
      rw [this, get_remap (k := (gap + 1 + ·)) fun _ _ => Nat.add_le_add_iff_left, Nat.cast_one, div_one]
  | add a b ha hb => exact ⟨.combine (· + ·) (fun _ _ => rfl) add_div ha.1 hb.1, fun h => (h rfl).elim⟩
  | sub a b ha hb => exact ⟨.combine (· - ·) (fun _ _ => rfl) sub_div ha.1 hb.1, fun h => (h rfl).elim⟩
  | mul a b ha hb => exact ⟨ha.1.mul hb.1, .of_eq (mul_inv _ _) (ha.2.mul hb.2)⟩
  | pow a k ha => exact ⟨ha.1.pow k, .of_eq (inv_pow _ _).symm (ha.2.pow k)⟩
  | neg a ha => exact ⟨ha.1.neg, .of_eq inv_neg ha.2.neg⟩
  | div a b ha hb =>
    exact ⟨.of_eq (div_eq_mul_inv _ _) (ha.1.mul hb.2),
      .of_eq ((inv_div _ _).trans (div_eq_inv_mul _ _)) (ha.2.mul hb.1)⟩
  | inv a ha => exact ⟨ha.2, .of_eq (inv_inv _) ha.1⟩
  | decimal m e =>
    have value : (OfScientific.ofScientific m true e : α) = m / (10 ^ e : ℕ) := by
      rw [← NNRat.cast_ofScientific, NNRatCast.ofScientific_eq_ite]
      simp [NNRat.divNat_eq_div]
    exact ⟨casts _ _ value, casts _ _ ((congrArg _ value).trans (inv_div _ _))⟩

theorem field_eq (ρ : Lean.RArray α) (a b : Term)
    (h : !Nat.beq (a.fractions.1.2 * b.fractions.1.2) 0 &&
      same (a.fractions.1.1.mul (.natCast b.fractions.1.2)) (b.fractions.1.1.mul (.natCast a.fractions.1.2))) :
    a.eval .field ρ = b.eval .field ρ := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq, mul_eq_zero, not_or] at h
  rw [(a.fractions_is ρ).1 h.1.1, (b.fractions_is ρ).1 h.1.2,
    div_eq_div_iff (Nat.cast_ne_zero.2 h.1.1) (Nat.cast_ne_zero.2 h.1.2)]
  exact denote_eq_of_same _ h.2

end Field

end QL.Reflect
