/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Approx
public import QL.Num.Round.Powers
public import QL.Num.Rat.Root
public import QL.Num.Real.Error
public import QL.Num.Series.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Size

/-! # Real numbers given by formulas: procedures, arithmetic, sums and series

`app x k` is a rational number within `2^(-k)` of `x`. Instance search builds the procedure from the formula for `x`. -/

public noncomputable section

open Real Finset

namespace QL

theorem app_spec (x : ℝ) [h : HasApp x] (k : ℕ) : |app x k - x| ≤ 2⁻¹ ^ k := h.spec k

section
variable (x : ℝ) [HasApp x]

theorem appUp_spec (k : ℕ) : x ≤ appUp x k ∧ appUp x k ≤ x + 2 * 2⁻¹ ^ k := by
  obtain ⟨lower, upper⟩ := abs_le.1 (app_spec x k)
  unfold appUp
  push_cast
  constructor <;> linarith

theorem le_natCeil_appUp (k : ℕ) : x ≤ ⌈appUp x k⌉₊ := (appUp_spec x k).1.trans (Rat.cast_le_natCeil _)

variable {x} in
theorem natCeil_appUp_le (hx : 0 ≤ x) (k : ℕ) : ⌈appUp x k⌉₊ ≤ x + 2 * 2⁻¹ ^ k + 1 := by
  grw [Rat.natCeil_le_cast_add_one (mod_cast hx.trans (appUp_spec x k).1), (appUp_spec x k).2]

/-- The numerator of an approximation that is rounded to as many places as its precision says. -/
@[expose] def appScaled (k : ℕ) : ℤ := scaled (k + 1) (app x (k + 1))

theorem abs_appScaled_div_sub_le (k : ℕ) : |appScaled x k / 2 ^ (k + 1) - x| ≤ 2⁻¹ ^ k := by
  rw [appScaled, ← scaled_ratCast (K := ℝ)]
  exact abs_toPlaces_succ_sub_le (app_spec ..)

end

/-! ### Ways to build a procedure -/

namespace HasApp

variable {x y z : ℝ}

/-- The same number. -/
@[expose, implicit_reducible] def ofEq [HasApp x] (h : x = y) : HasApp y := ⟨app x, h ▸ app_spec x⟩

theorem app_ofEq [HasApp x] (h : x = y) : @app y (ofEq h) = app x := rfl

open Classical in
/-- A procedure that is valid under the condition `P`. -/
@[expose, implicit_reducible] def on (P : Prop) (a : ℕ → ℚ) (h : P → ∀ k, |a k - y| ≤ 2⁻¹ ^ k) : HasApp y where
  seq k := if P then a k else (exists_rat_near y (by positivity : (0 : ℝ) < 2⁻¹ ^ k)).choose
  spec k := by
    split
    · exact h ‹_› k
    · exact (abs_sub_comm ..).trans_le (exists_rat_near y (by positivity : (0 : ℝ) < 2⁻¹ ^ k)).choose_spec.le

/-- The same number under the condition `P`. -/
@[expose, implicit_reducible] def ofImp (P : Prop) [HasApp x] (h : P → x = y) : HasApp y :=
  on P (app x) fun hP => h hP ▸ app_spec x

/-- A limit. -/
@[expose, implicit_reducible] def lim (g : ℕ → ℝ) [∀ k, HasApp (g k)] (h : ∀ k, |g k - x| ≤ 2⁻¹ ^ k) : HasApp x where
  seq k := app (g (k + 1)) (k + 1)
  spec _ := abs_sub_le_half_pow (app_spec ..) (h _)

/-- The approximations are rounded, so that they stay short. -/
@[expose, implicit_reducible] def rounded (h : HasApp x) : HasApp x where
  seq k := toPlaces (k + 1) (app x (k + 1))
  spec k := by simpa [toPlaces_eq, appScaled] using abs_appScaled_div_sub_le x k

/-- The value of a function that is Lipschitz near the arguments. -/
theorem cont (x y : ℝ) [HasApp x] [HasApp y] (n : ℕ) (F : ℚ → ℚ → ℚ)
    (h : ∀ (a b : ℚ) ε, ε ≤ 2⁻¹ ^ n → |a - x| ≤ ε → |b - y| ≤ ε → |F a b - z| ≤ ε * 2 ^ n) (k : ℕ) :
    |F (app x (k + n)) (app y (k + n)) - z| ≤ 2⁻¹ ^ k :=
  (h _ _ _ (half_pow_le (by omega)) (app_spec ..) (app_spec ..)).trans_eq (half_pow_add ..)

/-- The value of a function that is given at the rational numbers; the argument is approximated to `p k` places. -/
theorem extend (x : ℝ) [HasApp x] (g : ℝ → ℝ) [∀ q : ℚ, HasApp (g q)] (p : ℕ → ℕ)
    (h : ∀ k a, |a - x| ≤ 2⁻¹ ^ p k → |g a - g x| ≤ 2⁻¹ ^ k) (k : ℕ) :
    |app (g (app x (p (k + 1)))) (k + 1) - g x| ≤ 2⁻¹ ^ k :=
  abs_sub_le_half_pow (app_spec ..) (h _ _ (app_spec ..))

/-! ### Rational numbers and arithmetic -/

instance ratCast (q : ℚ) : HasApp q := ⟨fun _ => q, by simp⟩

instance intCast (m : ℤ) : HasApp m := ofEq (Rat.cast_intCast m)

instance natCast (n : ℕ) : HasApp n := ofEq (Rat.cast_natCast n)

instance zero : HasApp 0 := ofEq Rat.cast_zero

instance one : HasApp 1 := ofEq Rat.cast_one

instance ofNat (c : ℕ) [c.AtLeastTwo] : HasApp ofNat(c) := natCast c

instance ofScientific (m : ℕ) (s : Bool) (e : ℕ) : HasApp (OfScientific.ofScientific m s e) :=
  ofEq (Rat.cast_ofScientific m s e)

instance dite (P : Prop) [Decidable P] (f : P → ℝ) (g : ¬P → ℝ) [∀ h, HasApp (f h)] [hg : ∀ h, HasApp (g h)] :
    HasApp (dite P f g) where
  seq k := if h : P then app (f h) k else app (g h) k
  spec k := by split <;> exact app_spec ..

section
variable (x y : ℝ) [HasApp x] [HasApp y]

instance ite (P : Prop) [Decidable P] : HasApp (if P then x else y) := dite P (fun _ => x) fun _ => y

instance add : HasApp (x + y) := ⟨_, cont x y 1 (· + ·) fun a b ε _ ha hb => by push_cast; grind⟩

instance neg : HasApp (-x) where
  seq k := -app x k
  spec k := by simpa [abs_sub_comm, neg_add_eq_sub] using app_spec x k

instance sub : HasApp (x - y) := ofEq (sub_eq_add_neg x y).symm

instance max : HasApp (max x y) where
  seq k := Max.max (app x k) (app y k)
  spec k := by
    push_cast
    exact (abs_max_sub_max_le_max ..).trans (max_le (app_spec x k) (app_spec y k))

instance min : HasApp (min x y) := ofEq (x := -Max.max (-x) (-y)) (by grind)

instance abs : HasApp |x| := max x (-x)

instance projIcc (h : x ≤ y) (z : ℝ) [HasApp z] : HasApp (Set.projIcc x y h z) := max x (Min.min y z)

end

end HasApp

/-! ### Bounds that are read off approximations -/

section
variable (x : ℝ) [HasApp x]

/-- `x ≤ natAbove x` -/
@[expose] def natAbove : ℕ := ⌈appUp x 0⌉₊

theorem le_natAbove : x ≤ natAbove x := le_natCeil_appUp x 0

theorem natAbove_le : natAbove x ≤ ⌈x⌉₊ + 2 :=
  Nat.ceil_le.2 (by rify; linarith [Nat.le_ceil x, (appUp_spec x 0).2.trans_eq (by rw [pow_zero, mul_one])])

/-- `|x| ≤ 2^(expAbove x)` -/
@[expose] def expAbove : ℕ := (natAbove |x|).size

theorem le_expAbove : |x| ≤ 2 ^ expAbove x := (le_natAbove _).trans (Nat.cast_le_two_pow_size _)

variable {x} in
theorem expAbove_le {m : ℕ} (h : |x| ≤ 2 ^ m) : expAbove x ≤ m + 3 := by
  have ceil_le : ⌈|x|⌉₊ ≤ 2 ^ m := Nat.ceil_le.2 (mod_cast h)
  exact Nat.size_le_succ (by grw [natAbove_le, ceil_le, pow_add]; have := m.one_le_two_pow; omega)

/-- `2^(-expBelow x) ≤ |x|` if `x ≠ 0` -/
@[expose] def expBelow : ℕ := sInf {j | 2 * 2⁻¹ ^ j ≤ |app x j|}

private theorem abs_le_abs_app_add (k : ℕ) : |x| ≤ |(app x k : ℝ)| + 2⁻¹ ^ k := by
  linarith [app_spec x k, abs_sub_abs_le_abs_sub x (app x k), abs_sub_comm x (app x k)]

variable {x}

theorem le_app_of_le {n : ℕ} (h : 2⁻¹ ^ n ≤ |x|) : 2 * 2⁻¹ ^ (n + 2) ≤ |app x (n + 2)| := by
  have pos : (0 : ℝ) < 2⁻¹ ^ (n + 2) := by positivity
  have four_mul : (2⁻¹ : ℝ) ^ n = 4 * 2⁻¹ ^ (n + 2) := by ring
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  linarith [abs_le_abs_app_add x (n + 2)]

theorem exists_le_app (h : x ≠ 0) : ∃ j, 2 * 2⁻¹ ^ j ≤ |app x j| :=
  have ⟨_, lt⟩ := exists_pow_lt_of_lt_one (abs_pos.2 h) two_inv_lt_one
  ⟨_, le_app_of_le lt.le⟩

theorem expBelow_le (h : x ≠ 0) : 2⁻¹ ^ expBelow x ≤ |x| := by
  have le_app : 2 * 2⁻¹ ^ expBelow x ≤ |app x (expBelow x)| := Nat.sInf_mem (exists_le_app h)
  rw [← Rat.cast_le (K := ℝ)] at le_app
  push_cast at le_app
  linarith [app_spec x (expBelow x), abs_sub_abs_le_abs_sub (app x (expBelow x) : ℝ) x]

end

/-! ### Products, quotients, roots -/

namespace HasApp

variable {x : ℝ}

section
variable (x y : ℝ) [HasApp x] [HasApp y]

instance mul : HasApp (x * y) :=
  rounded ⟨_, cont x y (expAbove x + expAbove y + 2) (· * ·) fun a b ε hε ha hb => by
    have x_le : |x| ≤ 2 ^ (expAbove x + expAbove y) := (le_expAbove x).trans (pow_le_pow_right₀ one_le_two (by omega))
    have y_le : |y| ≤ 2 ^ (expAbove x + expAbove y) := (le_expAbove y).trans (pow_le_pow_right₀ one_le_two (by omega))
    push_cast
    exact (norm_mul_sub_mul_le_mul (R := ℝ) ha hb (hε.trans (half_pow_le_one _)) x_le y_le
      (one_le_pow₀ one_le_two)).trans_eq (by ring)⟩

instance invRat (q : ℚ) : HasApp (q : ℝ)⁻¹ := ofEq (Rat.cast_inv q)

instance (priority := low) inv : HasApp x⁻¹ :=
  on (x ≠ 0) _ fun h => extend x (·⁻¹) (· + (expBelow x + expBelow x + 1)) fun k a near => by
    have small : 2 * 2⁻¹ ^ (k + (expBelow x + expBelow x + 1)) ≤ (2⁻¹ : ℝ) ^ expBelow x :=
      mul_half_pow_le (a := 1) (pow_one _).ge (by omega)
    refine (norm_inv_sub_inv_le (F := ℝ) near (by positivity) (expBelow_le h) small).trans_eq ?_
    simp only [inv_pow, pow_add]
    field

instance invNat (n : ℕ) : HasApp (n : ℝ)⁻¹ := invRat n

instance invOfNat (c : ℕ) [c.AtLeastTwo] : HasApp (ofNat(c) : ℝ)⁻¹ := invNat c

instance div (y : ℝ) [HasApp y⁻¹] : HasApp (x / y) := ofEq (div_eq_mul_inv x y).symm

instance sqrtRat (q : ℚ) : HasApp √q where
  seq k := (⌊q * 4 ^ k⌋₊.sqrt : ℚ) / 2 ^ k
  spec _ := toPlaces_sqrt .. ▸ abs_toPlaces_sub_le ..

instance (priority := low) sqrt : HasApp √x :=
  ⟨_, extend x (√·) (· * 2) fun _ _ near => abs_sqrt_sub_le (near.trans_eq (pow_mul ..)) (by positivity)⟩

end

/-! ### Sums, products, powers, maxima, series -/

variable {α : Type*} (s : Finset α) (f : α → ℝ) [∀ j, HasApp (f j)]

instance sum : HasApp (∑ j ∈ s, f j) where
  seq k := (∑ j ∈ s, appScaled (f j) (k + #s) : ℤ) / 2 ^ (k + #s + 1)
  spec k := by
    push_cast
    rw [sum_div]
    exact (norm_sum_sub_sum_le (E := ℝ) fun j _ => abs_appScaled_div_sub_le ..).trans
      (mul_half_pow_le (Nat.cast_le_two_pow _) (add_comm ..).le)

instance listSum (l : List α) : HasApp (l.map f).sum where
  seq k := ((l.map fun j => appScaled (f j) (k + l.length)).sum : ℤ) / 2 ^ (k + l.length + 1)
  spec k := by simpa [← Fin.sum_univ_fun_getElem, seq] using (sum univ fun j : Fin l.length => f l[j.1]).spec k

/-- A product whose factors are at most `2^e`. -/
@[expose, implicit_reducible] def prodLe (e : ℕ) (h : ∀ j ∈ s, |f j| ≤ 2 ^ e) : HasApp (∏ j ∈ s, f j) :=
  rounded ⟨fun k => ∏ j ∈ s, app (f j) (k + (e + 2) * #s), fun k => by
    push_cast
    refine (norm_prod_sub_prod_le_pow (R := ℝ) (fun j _ => app_spec ..) (by positivity) (half_pow_le_one _) h
      (one_le_pow₀ one_le_two)).trans_eq ?_
    rw [show (4 : ℝ) * 2 ^ e = 2 ^ (e + 2) by ring, ← pow_mul, half_pow_add]⟩

instance prod : HasApp (∏ j ∈ s, f j) :=
  prodLe s f (expAbove (∑ j ∈ s, |f j|)) fun _ hj =>
    (single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) hj).trans ((le_abs_self _).trans (le_expAbove _))

instance pow (x : ℝ) [HasApp x] (n : ℕ) : HasApp (x ^ n) :=
  haveI := prodLe (range n) (fun _ => x) (expAbove x) fun _ _ => le_expAbove x
  ofEq (pow_eq_prod_const x n).symm

/-- The sum of a series whose terms are at most `2^(-j)` from `n` on. -/
@[expose, implicit_reducible] def series (a : ℕ → ℝ) [∀ j, HasApp (a j)] (n : ℕ) (hs : HasSum a x)
    (h : ∀ j, n ≤ j → |a j| ≤ 2⁻¹ ^ j) : HasApp x :=
  lim (fun k => ∑ j ∈ range (n + k + 1), a j) (Real.abs_sum_range_sub_le hs h)

end HasApp

end QL
