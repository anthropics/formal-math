/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Muted
public import QL.Machine.Static.Par
import Mathlib.Data.Nat.Size

/-! # Programs that are told the parameters of the problem and compute their level -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Par

/-- The steps that the computation of `e` adds, its parts being at most `T`. -/
@[expose] def Par.cost (e : Par) (T : ℕ) : ℕ := (e.size + 1) * (140 * (T + 1) ^ 3)

open Asm Asm.Code in
/-- The level is computed from the parameters; then `c` runs. -/
theorem Par.runs_before {Ω Ξ α : Type} {Θ : QSig Ω Ξ} {e : Par} {ρ T N w p} {C : Prog.Store} {c : Asm.Code Ω Ξ}
    {t : Comp Θ α} {Q : α → Prog.Store → Prop} (hρ : ∀ i : Fin 4, C.aregs (i + 1) = ρ i) (h : e.Below ρ T)
    (hc : ∀ D : Prog.Store, D.aregs 1 = e.eval ρ → D.mem = C.mem →
      c.Runs Θ p ⊤ w D t fun x E k => Q x E ∧ c.overhead + k ≤ N) :
    (e.before c).Runs Θ p ⊤ w C t fun x E k => Q x E ∧ (e.before c).overhead + k ≤ N + e.cost T := by
  obtain ⟨D, n, run, hD, hn⟩ := e.reaches le_rfl hρ h
  refine .seq_pure ((Exec.seq (run.enlarge le_top) (.atom (by trivial))).runs le_rfl ?_)
  refine (hc ((Atom.acopy 1 (.reg 5)).act D) (by simp [hD]) (funext fun a => run.agree.mem a id)).mono
    fun _ _ _ h' => ⟨h'.1, ?_⟩
  have text : (e.before c).overhead ≤ e.size * 100 + 1 + c.overhead := e.overhead_before c
  have copy := awt_le h.eval_le
  have cube : T + 1 ≤ (T + 1) ^ 3 := Nat.le_self_pow (by decide) _
  have text_le : e.size * 100 ≤ e.size * (100 * (T + 1) ^ 3) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
  rw [Par.cost, show 140 * (T + 1) ^ 3 = 100 * (T + 1) ^ 3 + 40 * (T + 1) ^ 3 by omega, Nat.mul_add]
  simp [hD, Nat.add_mul]
  omega

/-- A pair of numbers as one number. -/
@[expose] def join (x y : ℕ) : ℕ := (x + y) ^ 2 + y

/-- The level for the parameters `n`, `κ`; both can be read off it. -/
@[expose] def level (K d c n κ : ℕ) : ℕ := join (K * (n + κ + 2) ^ d * 2 ^ (c * n.log2 ^ 2)) (join n κ)

/-- The rank `D + m` or `m`. -/
@[expose] def rankOf (both : Bool) (D m : ℕ) : ℕ := bif both then D + m else m

/-- The level for the parameters `n`, `κ` and the ranks `D`, `m`; all can be read off it. -/
@[expose] def levelAll (both : Bool) (K d c n κ D m : ℕ) : ℕ :=
  join (K * (n + κ + D + m + 2) ^ d * 2 ^ (c * (rankOf both D m ^ 2 * n.log2 + rankOf both D m ^ 4) ^ 2))
    (join (join n κ) (join D m))

theorem add_le_join (x y : ℕ) : x + y ≤ join x y := (Nat.le_self_pow (by decide) _).trans (Nat.le_add_right ..)

theorem le_join_right (x y : ℕ) : y ≤ join x y := Nat.le_add_left ..

namespace Par

variable {ρ : Fin 4 → ℕ} {T : ℕ} {x y : Par}

/-- `join` as an expression. -/
@[expose] def join (x y : Par) : Par := ((x.add y).mul (x.add y)).add y

@[simp] theorem eval_join : (x.join y).eval ρ = Machine.join (x.eval ρ) (y.eval ρ) := by
  simp [join, eval, Machine.join, sq]

theorem Below.join (hx : x.Below ρ T) (hy : y.Below ρ T) (h : Machine.join (x.eval ρ) (y.eval ρ) ≤ T) :
    (x.join y).Below ρ T :=
  have s : (x.add y).Below ρ T := ⟨hx, hy, (add_le_join ..).trans h⟩
  ⟨⟨s, s, (sq _).ge.trans ((Nat.le_add_right ..).trans h)⟩, hy, eval_join.trans_le h⟩

/-- `K (s + 2)^d 2^(c x²)` -/
@[expose] def quasi (K d c : ℕ) (s x : Par) : Par :=
  times K (((s.add (lit 2)).pow (num d)).mul ((lit 2).pow (times c (x.mul x))))

@[simp] theorem eval_quasi (K d c : ℕ) (s x : Par) :
    (quasi K d c s x).eval ρ = K * (s.eval ρ + 2) ^ d * 2 ^ (c * x.eval ρ ^ 2) := by
  simp [quasi, eval, sq, mul_assoc]

theorem below_quasi {K d c : ℕ} {s : Par} (hs : s.Below ρ T) (hs' : s.eval ρ + 2 ≤ T) (hc : c ≤ T)
    (hx : 0 < c → x.eval ρ ^ 2 ≤ T → x.Below ρ T) (h : (quasi K d c s x).eval ρ ≤ T) : (quasi K d c s x).Below ρ T := by
  have two : 2 ≤ T := by omega
  refine below_times two fun hK => ?_
  rw [eval_quasi, mul_assoc] at h
  have product : (s.eval ρ + 2) ^ d * 2 ^ (c * x.eval ρ ^ 2) ≤ T := (Nat.le_mul_of_pos_left _ hK).trans h
  have poly : (s.eval ρ + 2) ^ d ≤ T := (Nat.le_mul_of_pos_right _ (by positivity)).trans product
  have expo : 2 ^ (c * x.eval ρ ^ 2) ≤ T := (Nat.le_mul_of_pos_left _ (by positivity)).trans product
  have exponent : c * x.eval ρ ^ 2 ≤ T := Nat.lt_two_pow_self.le.trans expo
  have degree : d ≤ T := d.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (Nat.le_add_left 2 _) d).trans poly)
  have first : ((s.add (lit 2)).pow (num d)).Below ρ T :=
    ⟨⟨hs, two, hs'⟩, below_num degree two, Nat.succ_pos _, by simpa [eval] using poly⟩
  have inner : (times c (x.mul x)).Below ρ T := below_times two fun pos =>
    have square : x.eval ρ ^ 2 ≤ T := (Nat.le_mul_of_pos_left _ pos).trans exponent
    ⟨hc, ⟨hx pos square, hx pos square, sq (x.eval ρ) ▸ square⟩, by simpa [eval, sq] using exponent⟩
  have second : ((lit 2).pow (times c (x.mul x))).Below ρ T := ⟨two, inner, two_pos, by simpa [eval, sq] using expo⟩
  exact ⟨(Nat.le_mul_of_pos_right _ (by positivity)).trans h, ⟨first, second, by simpa [eval, sq] using product⟩,
    by simpa [eval, sq] using h⟩

/-- `level K d c` as an expression. -/
@[expose] def level (K d c : ℕ) : Par := (quasi K d c ((par 0).add (par 1)) (par 0).log2).join ((par 0).join (par 1))

theorem eval_level (K d c n κ : ℕ) : (level K d c).eval (params [n, κ]) = Machine.level K d c n κ := by
  simp [level, eval, params, Machine.level]

theorem below_level (K d c n κ : ℕ) : (level K d c).Below (params [n, κ]) (Machine.level K d c n κ + c + 2) := by
  have inner : n + κ ≤ Machine.join n κ := add_le_join n κ
  have value := eval_level K d c n κ
  rw [level, eval_join] at value
  have outer := value ▸ add_le_join ..
  have pair : ((par 0).join (par 1)).eval (params [n, κ]) = Machine.join n κ := by simp [eval, params]
  have p (i) : (par i).Below (params [n, κ]) (Machine.level K d c n κ + c + 2) := by
    fin_cases i <;> simp [Below, params] <;> omega
  exact .join (below_quasi ⟨p 0, p 1, by simp [eval, params]; omega⟩ (by simp [eval, params]; omega) (by omega)
    (fun _ _ => p 0) (by omega)) ((p 0).join (p 1) (by rw [← eval_join]; omega)) (by omega)

/-- `levelAll both K d c` as an expression. -/
@[expose] def levelAll (both : Bool) (K d c : ℕ) : Par :=
  let k := bif both then (par 2).add (par 3) else par 3
  (quasi K d c ((((par 0).add (par 1)).add (par 2)).add (par 3))
    (((k.mul k).mul (par 0).log2).add ((k.mul k).mul (k.mul k)))).join
    (((par 0).join (par 1)).join ((par 2).join (par 3)))

theorem eval_levelAll (both : Bool) (K d c n κ D m : ℕ) :
    (levelAll both K d c).eval (params [n, κ, D, m]) = Machine.levelAll both K d c n κ D m := by
  cases both <;> simp [levelAll, eval, params, Machine.levelAll, rankOf, pow_succ, mul_assoc]

theorem below_levelAll (both : Bool) (K d c n κ D m : ℕ) :
    (levelAll both K d c).Below (params [n, κ, D, m]) (Machine.levelAll both K d c n κ D m + c + 2) := by
  have left : n + κ ≤ Machine.join n κ := add_le_join n κ
  have right : D + m ≤ Machine.join D m := add_le_join D m
  have whole := add_le_join (Machine.join n κ) (Machine.join D m)
  have value := eval_levelAll both K d c n κ D m
  rw [levelAll, eval_join] at value
  have outer := value ▸ add_le_join ..
  have pairs : (((par 0).join (par 1)).join ((par 2).join (par 3))).eval (params [n, κ, D, m]) =
    Machine.join (Machine.join n κ) (Machine.join D m) := by simp [eval, params]
  have p (i) : (par i).Below (params [n, κ, D, m]) (Machine.levelAll both K d c n κ D m + c + 2) := by
    fin_cases i <;> simp [Below, params] <;> omega
  refine .join (below_quasi ?_ (by simp [eval, params]; omega) (by omega) (fun _ h => ?_) (by omega))
    (((p 0).join (p 1) ?_).join ((p 2).join (p 3) ?_) ?_) (by omega)
  · simp [Below, eval, params]
    omega
  · replace h := (Nat.le_self_pow two_ne_zero _).trans h
    have fourth := Nat.le_mul_self (rankOf both D m * rankOf both D m)
    cases both <;> simp [Below, eval, params, rankOf] at h fourth ⊢ <;> omega
  all_goals simp [eval, params]; omega

theorem size_level (K d c : ℕ) : (level K d c).size ≤ 8 * (K.size + d.size + c.size) + 90 := by
  simp only [level, join, quasi]
  grind [size, size_num, size_times]

theorem size_levelAll (both : Bool) (K d c : ℕ) :
    (levelAll both K d c).size ≤ 8 * (K.size + d.size + c.size) + 400 := by
  cases both <;> simp only [levelAll, join, quasi, cond] <;> grind [size, size_num, size_times]

/-- A power of two above `2 ^ b (e + 2) ^ (a + 1) + k`. -/
@[expose] def digit (k b a : ℕ) (e : Par) : Par :=
  (lit 2).pow (((((lit 2).pow (num b)).mul ((e.add (lit 2)).pow (num (a + 1)))).add (num k)).log2.add (lit 1))

/-- The value of `e` with that binary digit in front. -/
@[expose] def wide (k b a : ℕ) (e : Par) : Par := (digit k b a e).add e

/-- … and with two more digits: the number that a program is told whose device needs no further sizes. -/
@[expose] def short (k b a : ℕ) (e : Par) : Par := ((num 6).mul (digit k b a e)).add (wide k b a e)

theorem eval_digit (k b a : ℕ) (e : Par) :
    (digit k b a e).eval ρ = 2 ^ ((2 ^ b * (e.eval ρ + 2) ^ (a + 1) + k).log2 + 1) := by simp [digit, eval]

theorem eval_wide (k b a : ℕ) (e : Par) :
    (wide k b a e).eval ρ = 2 ^ ((2 ^ b * (e.eval ρ + 2) ^ (a + 1) + k).log2 + 1) + e.eval ρ := by
  rw [wide, eval, eval_digit]

theorem Below.wide {k b a : ℕ} {e : Par} (h : e.Below ρ T) (hT : (wide k b a e).eval ρ ≤ T) :
    (wide k b a e).Below ρ T := by
  have total := eval_wide k b a e ▸ hT
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ b * (e.eval ρ + 2) ^ (a + 1) := ⟨_, rfl⟩
  have above : X + k < 2 ^ ((X + k).log2 + 1) := Nat.lt_log2_self
  have digits : (X + k).log2 + 1 < 2 ^ ((X + k).log2 + 1) := Nat.lt_two_pow_self
  have factor : 2 ^ b ≤ X := hX ▸ Nat.le_mul_of_pos_right _ (by positivity)
  have power : (e.eval ρ + 2) ^ (a + 1) ≤ X := hX ▸ Nat.le_mul_of_pos_left _ b.two_pow_pos
  have degree : a + 1 ≤ (e.eval ρ + 2) ^ (a + 1) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _)
  have exponent : b < 2 ^ b := Nat.lt_two_pow_self
  rw [← hX] at total
  have two : 2 ≤ T := by omega
  have first : ((lit 2).pow (num b)).Below ρ T := ⟨two, below_num (by omega) two, two_pos, by simp [eval]; omega⟩
  have second : ((e.add (lit 2)).pow (num (a + 1))).Below ρ T :=
    ⟨⟨h, two, by simp [eval]; omega⟩, below_num (by omega) two, Nat.succ_pos _, by simp [eval]; omega⟩
  have sum : ((((lit 2).pow (num b)).mul ((e.add (lit 2)).pow (num (a + 1)))).add (num k)).Below ρ T :=
    ⟨⟨first, second, by simp [eval, ← hX]; omega⟩, below_num (by omega) two, by simp [eval, ← hX]; omega⟩
  have front : (digit k b a e).Below ρ T :=
    ⟨two, ⟨sum, one_le_two.trans two, by simp [eval, ← hX]; omega⟩, two_pos, by simp [eval, ← hX]; omega⟩
  exact ⟨front, h, hT⟩

theorem Below.short {k b a : ℕ} {e : Par} (h : e.Below ρ T) (hT : (short k b a e).eval ρ ≤ T) :
    (short k b a e).Below ρ T := by
  have value : 6 * (digit k b a e).eval ρ + (Par.wide k b a e).eval ρ ≤ T := by simpa [Par.short, eval] using hT
  have pos : 0 < (digit k b a e).eval ρ := by rw [eval_digit]; positivity
  have wide := h.wide (k := k) (b := b) (a := a) (by omega)
  exact ⟨⟨below_num (by omega) (by omega), wide.1, by rw [eval_num]; omega⟩, wide, hT⟩

theorem size_wide (k b a : ℕ) (e : Par) :
    (wide k b a e).size = 2 * e.size + 4 * (b.size + (a + 1).size + k.size) + 16 := by
  simp only [wide, digit, size, size_num]
  omega

theorem size_short (k b a : ℕ) (e : Par) :
    (short k b a e).size = 3 * e.size + 8 * (b.size + (a + 1).size + k.size) + 46 := by
  simp only [short, wide, digit, size, size_num, show Nat.size 6 = 3 from rfl]
  omega

end Par

/-- The number of rounds at the level `L`. -/
@[expose] def roundsAt (a : ℕ × ℕ) (L : ℕ) : ℕ := 2 ^ a.1 * (L + 2) ^ a.2

/-- The number of rounds that are made at the level `L`, if the code takes `k` rows. -/
@[expose] def roundsMade (k : ℕ) (a : ℕ × ℕ) (L : ℕ) : ℕ := 2 ^ ((2 ^ a.1 * (L + 2) ^ (a.2 + 1) + k).log2 + 1) + L

/-- The time at the level `L`, but for a coefficient. -/
@[expose] def timeAt (a : ℕ × ℕ) (L : ℕ) : ℕ := 2 ^ (24 * a.1) * (L + 2) ^ (24 * a.2 + 24)

theorem mul_timeAt_le (T : ℕ) (a : ℕ × ℕ) (L : ℕ) :
    T * timeAt a L ≤ 2 ^ (T.size + 24 * a.1) * (L + 2) ^ (24 * a.2 + 24) := by
  rw [timeAt, pow_add 2, mul_assoc]
  exact Nat.mul_le_mul_right _ T.lt_size_self.le

/-- The coefficient of the time, for a code of size `k` and an expression of size `s` with parts at most `L + c + 2`. -/
@[expose] def timeCoef (k : ℕ) (a : ℕ × ℕ) (s c : ℕ) : ℕ :=
  (2 ^ 204 * k + (3 * s + 8 * (a.1.size + (a.2 + 1).size + (3 * k + 5).size) + 47) * (140 * (c + 11) ^ 3)) *
    (6 * k + 12) ^ 24

namespace Device

variable {Ω : Type} {w : ℕ → ℕ} (D : Device Ω w) (c₀ : BinaryTree) (a : ℕ × ℕ) (e : Par)

/-- The code that computes its level `L` by `e` and runs `c₀` for at least `roundsAt a L` rounds. -/
@[expose] def parCode : Asm.Code Ω Empty := (Par.short (3 * textSize c₀ + 5) a.1 a.2 e).before (D.program c₀).code

theorem handsNone_parCode : (D.parCode c₀ a e).HandsNone :=
  avoids_before _ ((D.program c₀).avoids_code.mono nofun le_rfl)

instance {o} : Withheld o (D.parCode c₀ a e).assemble := .assemble ((D.handsNone_parCode ..).mono id le_top)

variable {c₀ a e} {c s L : ℕ} {ρ : Fin 4 → ℕ}

private theorem time_short {j k : ℕ} (hL : L < 2 ^ j) (hk : (Par.short k a.1 a.2 e).size ≤ s) :
    (D.program c₀).time (packed (j + 2) (j + 1) j L) 1 +
        (Par.short k a.1 a.2 e).cost (packed (j + 2) (j + 1) j L + c + 2) + 4 * (L + c + 2 + 1) <
      (2 ^ 204 * textSize c₀ + (s + 1) * (140 * (c + 11) ^ 3)) * (2 ^ j) ^ 24 := by
  have packs : Packs (j + 2) (j + 1) j L := ⟨hL, j.lt_succ_self, (j + 1).lt_succ_self⟩
  have small := packs.packed_lt
  have larger : L ≤ packed (j + 2) (j + 1) j L :=
    (Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..))
  have digits : j + 2 + 1 ≤ 4 * 2 ^ j := by have := j.lt_two_pow_self; omega
  have time := time_le (D := D) (c := c₀) packs
  rw [pow_add 2 j] at small time
  generalize packed (j + 2) (j + 1) j L = Λ, 2 ^ j = y at *
  have pow (i) (h : i ≤ 24 := by decide) : y ^ i ≤ y ^ 24 := Nat.pow_le_pow_right (by omega) h
  rw [Nat.add_mul _ _ (y ^ 24), Nat.add_assoc]
  refine Nat.add_lt_add_of_le_of_lt (time.trans ?_) ?_
  · calc _ ≤ 2 ^ 200 * textSize c₀ * (y ^ 19 * (y * 2 ^ 2 * (4 * y))) := by gcongr
      _ = 2 ^ 204 * textSize c₀ * y ^ 21 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (pow 21)
  · have parts : Λ + c + 2 + 1 + 1 ≤ (c + 11) * y := by nlinarith
    have told : 4 * (L + c + 2 + 1) < (s + 1) * (140 * (Λ + c + 2 + 1)) := by nlinarith
    calc _ ≤ (s + 1) * (140 * (Λ + c + 2 + 1) ^ 3) + 4 * (L + c + 2 + 1) := by rw [Par.cost]; gcongr
      _ < (s + 1) * (140 * ((Λ + c + 2 + 1) ^ 3 + (Λ + c + 2 + 1))) := by
          rw [mul_add 140, mul_add (s + 1)]; exact Nat.add_lt_add_left told _
      _ ≤ (s + 1) * (140 * (Λ + c + 2 + 1 + 1) ^ 3) := by
          gcongr
          generalize Λ + c + 2 + 1 = z
          nlinarith [Nat.zero_le (z ^ 2)]
      _ ≤ (s + 1) * (140 * ((c + 11) * y) ^ 3) := by gcongr
      _ = (s + 1) * (140 * (c + 11) ^ 3) * y ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (pow 3)

/-- The number that the program is told, and the time that it takes. -/
private theorem exists_level (hL : e.eval ρ = L) (hT : e.Below ρ (L + c + 2)) (hs : e.size ≤ s) :
    ∃ j Λ, Packs (j + 2) (j + 1) j L ∧ Λ = packed (j + 2) (j + 1) j L ∧ roundsAt a L + (3 * textSize c₀ + 5) ≤ 2 ^ j ∧
      (Par.short (3 * textSize c₀ + 5) a.1 a.2 e).eval ρ = Λ ∧
      (Par.short (3 * textSize c₀ + 5) a.1 a.2 e).Below ρ (Λ + c + 2) ∧
      (D.program c₀).time Λ 1 + (Par.short (3 * textSize c₀ + 5) a.1 a.2 e).cost (Λ + c + 2) + 4 * (L + c + 2 + 1) <
        timeCoef (textSize c₀) a s c * timeAt a L ∧
      2 ^ 204 * (2 ^ j) ^ 24 ≤ timeCoef (textSize c₀) a s c * timeAt a L ∧
      2 ^ j + L = roundsMade (3 * textSize c₀ + 5) a L := by
  obtain ⟨b, a⟩ := a
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ b * (L + 2) ^ (a + 1) := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = (X + (3 * textSize c₀ + 5)).log2 + 1 := ⟨_, rfl⟩
  have above : X + (3 * textSize c₀ + 5) < 2 ^ j := hj ▸ Nat.lt_log2_self
  have level : L + 2 ≤ X := hX ▸ (Nat.le_self_pow a.succ_ne_zero _).trans (Nat.le_mul_of_pos_left _ b.two_pow_pos)
  have rounds : roundsAt (b, a) L ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) a.le_succ)
  have below : 2 ^ j ≤ (6 * textSize c₀ + 12) * X := by
    have half := Nat.log2_self_le (n := X + (3 * textSize c₀ + 5)) (by omega)
    have text : textSize c₀ ≤ textSize c₀ * X := Nat.le_mul_of_pos_right _ (by omega)
    rw [hj, pow_succ, Nat.add_mul, Nat.mul_assoc]
    omega
  have packs : Packs (j + 2) (j + 1) j L := ⟨by omega, j.lt_succ_self, (j + 1).lt_succ_self⟩
  have value : (Par.short (3 * textSize c₀ + 5) b a e).eval ρ = packed (j + 2) (j + 1) j L := by
    rw [Par.short, eval, eval, eval_num, eval_wide, eval_digit, hL, ← hX, ← hj, packed, pow_add, pow_add]
    omega
  have larger : L ≤ packed (j + 2) (j + 1) j L :=
    (Nat.le_add_left ..).trans ((Nat.le_add_left ..).trans (Nat.le_add_left ..))
  have size : (Par.short (3 * textSize c₀ + 5) b a e).size ≤
      3 * s + 8 * (b.size + (a + 1).size + (3 * textSize c₀ + 5).size) + 46 := by rw [size_short]; omega
  have time := (D.time_short (c₀ := c₀) (a := (b, a)) (c := c) packs.low_lt size).trans_le
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below 24))
  have power : timeAt (b, a) L = X ^ 24 := by
    rw [timeAt, hX, mul_pow, ← pow_mul, ← pow_mul, mul_comm b, add_mul a, mul_comm a]
  rw [timeCoef, power, mul_assoc _ _ (X ^ 24), ← mul_pow]
  have text : 0 < textSize c₀ := textSize_pos c₀
  exact ⟨j, _, packs, rfl, by omega, value, .short (hT.mono (by omega)) (value.trans_le (by omega)), time,
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left below 24), by rw [hj, hX, roundsMade]⟩

/-- The level of the program, the number of its rounds, and its run from a store that holds the parameters. -/
theorem runs_par (hL : e.eval ρ = L) (hT : e.Below ρ (L + c + 2)) (hs : e.size ≤ s) :
    ∃ Λ, low.eval Λ = L ∧ (roundsAt a L + L + (3 * textSize c₀ + 5) ≤ mid.eval Λ ∧
        mid.eval Λ = roundsMade (3 * textSize c₀ + 5) a L) ∧
      (D.handler Λ).ancillas ≤ timeCoef (textSize c₀) a s c * timeAt a L ∧
      ∀ (C : Prog.Store) W, w (mid.eval Λ) ≤ W → (∀ i : Fin 4, C.aregs (i + 1) = ρ i) →
        (D.parCode c₀ a e).Runs (D.Θ (low.eval Λ)) (D.ar (low.eval Λ)).prices ⊤ W C
          (Comp.place id (w (mid.eval Λ)) W (D.den c₀ Λ C.mem)) fun x E k => x = E.words (mid.eval Λ) ∧
            (D.parCode c₀ a e).overhead + k + 4 * (L + c + 2 + 1) < timeCoef (textSize c₀) a s c * timeAt a L := by
  obtain ⟨j, Λ, packs, rfl, rounds, value, parts, time, large, made⟩ := D.exists_level (c₀ := c₀) (a := a) hL hT hs
  obtain ⟨-, -, mid, low⟩ := packs.eval
  refine ⟨_, low, ⟨by omega, mid.trans made⟩, (ancillas_handler packs).trans (le_trans ?_ large), fun C W hW hρ => ?_⟩
  · have qubits : (2 ^ j) ^ 6 * 2 ^ (j + 1) ≤ 2 * (2 ^ j) ^ 24 := by
      rw [pow_succ 2 j, ← mul_assoc, ← pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right j.two_pow_pos (by decide))
    omega
  · exact (runs_before hρ parts fun E hE mem => mem ▸ runs (hE.trans value) hW).mono
      fun _ _ _ h => ⟨h.1, (Nat.add_le_add_right h.2 _).trans_lt time⟩

/-- The program that is told `ps` makes its computation, on the qubits that the handler adds. -/
theorem makes_par [DecidableEq Ω] (D : Device Ω) {ps : List ℕ} {N : ℕ} (hps : Informed ps (L + c + 2))
    (hL : e.eval (params ps) = L) (hT : e.Below (params ps) (L + c + 2)) (hs : e.size ≤ s)
    (hN : timeCoef (textSize c₀) a s c * timeAt a L ≤ N) :
    ∃ Λ, low.eval Λ = L ∧ roundsAt a L + L + (3 * textSize c₀ + 5) ≤ mid.eval Λ ∧ (D.handler Λ).ancillas ≤ N ∧
      ∀ input q, (D.handler Λ).ancillas ≤ q →
        Makes (D.parCode c₀ a e).assemble ps input N q (D.den c₀ Λ (memOf input)) := by
  obtain ⟨Λ, rfl, rounds, small, run⟩ := D.runs_par (c₀ := c₀) (a := a) hL hT hs
  refine ⟨Λ, rfl, rounds.1, small.trans hN, fun input q hq =>
    .of_code hps.four (Nat.zero_add q ▸ qubitsWithin_den hq _ :)
      (((run _ 0 le_rfl (aregs_start ps input)).congr (Comp.place_zero ..)).mono fun _ _ _ h => ⟨h.1, ?_⟩)⟩
  have time := h.2
  have told := hps.words_le
  omega

/-- The program that is told `ps` makes the rounds, if its device renders the service. -/
theorem plays_par [DecidableEq Ω] (D : Device Ω) (echo : Bool) {S : Interface} [InterfaceCode S]
    {σ : Service (D.ar L) S} {ps : List ℕ} {N : ℕ} (hps : Informed ps (L + c + 2)) (hL : e.eval (params ps) = L)
    (hT : e.Below (params ps) (L + c + 2)) (hs : e.size ≤ s) (hN : timeCoef (textSize c₀) a s c * timeAt a L ≤ N)
    (serves : ∀ M R T K, roundsAt a L + L ≤ R → σ.RenderedBy (D.H L M R T K) ((), (), (), (), ()) 0 (400 * R + 400)) :
    ∃ n, roundsAt a L + L ≤ n ∧ ∀ input, Plays σ (silence ((D.noting echo).parCode c₀ a e).assemble)
      ps input N N n (start L input) (c₀ ⫶ BinaryTree.nil) ∧
      D.Noted echo (silence ((D.noting echo).parCode c₀ a e).assemble) ps input L n input c₀ := by
  obtain ⟨Λ, rfl, rounds, small, makes⟩ := (D.noting echo).makes_par (c₀ := c₀) (a := a) hps hL hT hs hN
  refine ⟨mid.eval Λ, by omega, fun input => ?_⟩
  have obeys := obeys_mute (c := c₀) (serves _ _ _ _ (by omega)) small (by omega) (μ := memOf input) (l := input)
    fun _ _ => rfl
  replace makes := makes input N small
  exact ⟨makes.silence.plays obeys, Λ, _, _, _, _, rfl, rfl, voices_silence _, by omega, fun _ _ => rfl, makes⟩

end Device

end QL.Machine
