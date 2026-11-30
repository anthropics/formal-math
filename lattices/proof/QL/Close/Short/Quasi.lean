/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Input

/-! # Programs that are told some numbers and run in quasi-polynomial time

Told `n` and `κ`, the time is `K (n + κ + 2)^d 2^(c lg² n)`; told also the ranks `D` and `m`, the exponent
grows with them. -/

public section

namespace QL.Machine

open Crypto (Word)

/-! ## Joined numbers -/

private theorem sqrt_join (x y : ℕ) : (join x y).sqrt = x + y := Nat.sqrt_add_eq' _ (by omega)

private theorem join_lt_sq (x y : ℕ) : join x y < (x + y + 1) ^ 2 := by
  rw [join, add_sq (x + y)]
  omega

theorem join_add_two_le_sq (x y : ℕ) : join x y + 2 ≤ (x + y + 2) ^ 2 := by
  rw [join, add_sq (x + y)]
  omega

theorem un_of_join {Γ : Ctx} {x y : Γ.ι → ℕ} (h : PolyU Γ fun i => join (x i) (y i)) : PolyU Γ x ∧ PolyU Γ y := by
  have root : PolyU Γ fun i => (join (x i) (y i)).sqrt := h.un_sqrt
  have hy : PolyU Γ y := (h.un_sub (root.un_mul root)).congr fun i => by
    simp only [sqrt_join]
    rw [join, sq, Nat.add_sub_cancel_left]
  exact ⟨(root.un_sub hy).congr fun i => by simp only [sqrt_join, Nat.add_sub_cancel], hy⟩

/-! ## The common shape `K s^d 2^e` -/

private theorem two_pow_le_shape {K : ℕ} (hK : 1 ≤ K) (s d e : ℕ) : 2 ^ e ≤ K * (s + 2) ^ d * 2 ^ e :=
  Nat.le_mul_of_pos_left _ (by positivity)

private theorem le_shape {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d) (s e : ℕ) : s ≤ K * s ^ d * 2 ^ e :=
  calc s ≤ s ^ d := Nat.le_self_pow (by omega) s
    _ ≤ K * s ^ d := Nat.le_mul_of_pos_left _ hK
    _ ≤ K * s ^ d * 2 ^ e := Nat.le_mul_of_pos_right _ e.two_pow_pos

/-- A power of `s + 2` is absorbed by raising `K` and `d`. -/
private theorem shape_add_pow_le (K s d e r : ℕ) :
    K * (s + 2) ^ d * 2 ^ e + (s + 2) ^ r ≤ (K + 1) * (s + 2) ^ (d + r) * 2 ^ e := by
  have power : (s + 2) ^ r ≤ (s + 2) ^ (d + r) * 2 ^ e :=
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)).trans (Nat.le_mul_of_pos_right _ e.two_pow_pos)
  rw [add_mul K, add_mul, one_mul]
  gcongr
  omega

/-! ## Told `n` and `κ` -/

/-- `K (n + κ + 2)^d 2^(c lg² n)` -/
@[expose] def quasi (K d c n κ : ℕ) : ℕ := K * (n + κ + 2) ^ d * 2 ^ (c * n.log2 ^ 2)

/-- The numbers `n`, `κ` with `R n κ` in unary and a string of bits are given; time is polynomial in `quasi` and the
length of the string. -/
@[expose, reducible] def told (K d c : ℕ) (R : ℕ → ℕ → Prop) : Ctx :=
  ⟨{p : ℕ × ℕ × List Bool // R p.1 p.2.1}, fun p => enc (UnaryNumber.mk p.1.1, UnaryNumber.mk p.1.2.1, p.1.2.2),
    fun p => quasi K d c p.1.1 p.1.2.1 + p.1.2.2.length⟩

section
variable {K d c : ℕ} {R : ℕ → ℕ → Prop}

theorem told_quasi : PBd (told K d c R) fun p => quasi K d c p.1.1 p.1.2.1 :=
  PBd.sz.of_le fun _ => Nat.le_add_right ..

private theorem told_add (hK : 1 ≤ K) (hd : 1 ≤ d) : PBd (told K d c R) fun p => p.1.1 + p.1.2.1 + 2 :=
  told_quasi.of_le fun _ => le_shape hK hd ..

theorem told_n (hK : 1 ≤ K) (hd : 1 ≤ d) : PolyU (told K d c R) fun p => p.1.1 :=
  ⟨Computes.inp.hd, (told_add hK hd).of_le fun p => by simp; omega⟩

theorem told_κ (hK : 1 ≤ K) (hd : 1 ≤ d) : PolyU (told K d c R) fun p => p.1.2.1 :=
  ⟨Computes.inp.tl.hd, (told_add hK hd).of_le fun p => by simp; omega⟩

theorem told_bits : Poly (told K d c R) fun p => p.1.2.2 :=
  ⟨Computes.inp.tl.tl, ((PBd.sz.mul (.const 2)).add (.const 1)).of_le fun p =>
    (leafCount_bits_le _).trans (by simp only; omega)⟩

end

theorem sq_quasi_le_level (K d c n κ : ℕ) : quasi K d c n κ ^ 2 ≤ level K d c n κ :=
  (Nat.pow_le_pow_left (Nat.le_add_right ..) 2).trans (Nat.le_add_right ..)

theorem quasi_le_level (K d c n κ : ℕ) : quasi K d c n κ ≤ level K d c n κ :=
  (Nat.le_self_pow two_ne_zero _).trans (sq_quasi_le_level ..)

private theorem level_add_two_le (K d c n κ : ℕ) : level K d c n κ + 2 ≤ quasi (K + 2) (d + 2) c n κ ^ 2 :=
  calc join (quasi K d c n κ) (join n κ) + 2 ≤ (quasi K d c n κ + (join n κ + 2)) ^ 2 := join_add_two_le_sq ..
    _ ≤ (quasi K d c n κ + (n + κ + 2) ^ 2) ^ 2 := by gcongr; exact join_add_two_le_sq ..
    _ ≤ quasi (K + 1) (d + 2) c n κ ^ 2 := by gcongr; exact shape_add_pow_le ..
    _ ≤ quasi (K + 2) (d + 2) c n κ ^ 2 := by
      unfold quasi
      gcongr
      omega

theorem level_pow_le (K d c e n κ : ℕ) :
    (level K d c n κ + 2) ^ e ≤ quasi ((K + 2) ^ (2 * e)) ((d + 2) * (2 * e)) (c * (2 * e)) n κ :=
  calc _ ≤ (quasi (K + 2) (d + 2) c n κ ^ 2) ^ e := Nat.pow_le_pow_left (level_add_two_le ..) e
    _ = _ := by simp only [quasi, mul_pow, ← pow_mul]; ring_nf

private theorem quasi_pow_le (x K e d c n κ : ℕ) : x * quasi (K ^ e) d c n κ ≤ quasi x (K.size * e + d) c n κ := by
  simp only [quasi, pow_add, mul_assoc, pow_mul]
  gcongr
  exact K.lt_size_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _)

theorem mul_timeAt_level_le (x K d c n κ : ℕ) (a : ℕ × ℕ) : x * timeAt a (level K d c n κ) ≤ quasi x
    (24 * a.1 + ((K + 2).size + (d + 2)) * (2 * (24 * a.2 + 24))) (c * (2 * (24 * a.2 + 24))) n κ := by
  set e := 2 * (24 * a.2 + 24)
  have power : (level K d c n κ + 2) ^ (24 * a.2 + 24) ≤ quasi 1 (((K + 2).size + (d + 2)) * e) (c * e) n κ :=
    calc _ ≤ 1 * quasi ((K + 2) ^ e) ((d + 2) * e) (c * e) n κ := (level_pow_le ..).trans_eq (one_mul _).symm
      _ ≤ _ := (quasi_pow_le ..).trans_eq (by rw [← add_mul])
  rw [quasi, one_mul] at power
  rw [timeAt, quasi, pow_add _ (24 * a.1), mul_assoc x, mul_assoc]
  gcongr
  omega

/-- At the level `level K' d' c'` the program knows `n`, `κ` and the bits of its input. -/
theorem top_le_told {K d c K' d' c' : ℕ} {R : ℕ → ℕ → Prop} (h : ∀ n κ, quasi K d c n κ ≤ level K' d' c' n κ) :
    (top (ι := {p : ℕ × ℕ × List Word // R p.1 p.2.1}) (fun i => level K' d' c' i.1.1 i.1.2.1) (·.1.2.2)).Le
      (told K d c R) fun i => ⟨(i.1.1, i.1.2.1, inputBits (level K' d' c' i.1.1 i.1.2.1) i.1.2.2), i.2⟩ := by
  let Γ := top (ι := {p : ℕ × ℕ × List Word // R p.1 p.2.1}) (fun i => level K' d' c' i.1.1 i.1.2.1) (·.1.2.2)
  have hL : PolyU Γ fun i => level K' d' c' i.1.1 i.1.2.1 := top_level
  obtain ⟨hn, hκ⟩ := un_of_join (un_of_join hL).2
  refine .of_sz (hn.mk (hκ.mk top_bits)).1 ((PBd.sz.add ((PBd.const 64).mul .sz)).of_le fun _ => ?_)
  exact Nat.add_le_add (h ..) (length_inputBits ..).le

/-! ## Told `n`, `κ` and the ranks `D`, `m` -/

/-- `K (n + κ + D + m + 2)^d 2^(c (k² lg n + k⁴)²)` for `k = rankOf both D m` -/
@[expose] def quasiAll (both : Bool) (K d c n κ D m : ℕ) : ℕ :=
  K * (n + κ + D + m + 2) ^ d * 2 ^ (c * (rankOf both D m ^ 2 * n.log2 + rankOf both D m ^ 4) ^ 2)

/-- The numbers `n`, `κ`, `D`, `m` in unary and a string of bits are given; time is polynomial in `quasiAll` and the
length of the string. -/
@[expose, reducible] def toldAll (both : Bool) (K d c : ℕ) {ι : Type} (n κ D m : ι → ℕ) : Ctx :=
  ⟨ι × List Bool, fun p => enc (UnaryNumber.mk (n p.1), UnaryNumber.mk (κ p.1), UnaryNumber.mk (D p.1),
    UnaryNumber.mk (m p.1), p.2),
    fun p => quasiAll both K d c (n p.1) (κ p.1) (D p.1) (m p.1) + p.2.length⟩

/-- The steps and further qubits of the program that runs `c₀` for `roundsAt a L` rounds at the level `L`. -/
@[expose] def timeAll (c₀ : BinaryTree) (a : ℕ × ℕ) (both : Bool) (K d c n κ D m : ℕ) : ℕ :=
  timeCoef (textSize c₀) a (8 * (K.size + d.size + c.size) + 400) c * timeAt a (levelAll both K d c n κ D m)

theorem sq_quasiAll_le (both : Bool) (K d c n κ D m : ℕ) :
    quasiAll both K d c n κ D m ^ 2 ≤ levelAll both K d c n κ D m :=
  (Nat.pow_le_pow_left (Nat.le_add_right ..) 2).trans (Nat.le_add_right ..)

theorem levelAll_le (both : Bool) (K d c n κ D m : ℕ) :
    levelAll both K d c n κ D m + 2 ≤ quasiAll both (K + 1) (d + 4) c n κ D m ^ 2 := by
  have pairs : join n κ + join D m + 2 ≤ (n + κ + D + m + 2) ^ 2 :=
    calc join n κ + join D m + 2 = (join n κ + 1) + (join D m + 1) := by ring
      _ ≤ (n + κ + 1) ^ 2 + (D + m + 1) ^ 2 := Nat.add_le_add (join_lt_sq n κ) (join_lt_sq D m)
      _ ≤ ((n + κ + 1) + (D + m + 1)) ^ 2 := by rw [add_sq (n + κ + 1) (D + m + 1)]; omega
      _ = (n + κ + D + m + 2) ^ 2 := by ring
  have numbers : join (join n κ) (join D m) + 2 ≤ (n + κ + D + m + 2) ^ 4 :=
    calc _ ≤ (join n κ + join D m + 2) ^ 2 := join_add_two_le_sq ..
      _ ≤ ((n + κ + D + m + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left pairs 2
      _ = _ := (pow_mul ..).symm
  calc join (quasiAll both K d c n κ D m) (join (join n κ) (join D m)) + 2
      ≤ (quasiAll both K d c n κ D m + (join (join n κ) (join D m) + 2)) ^ 2 := join_add_two_le_sq ..
    _ ≤ (quasiAll both K d c n κ D m + (n + κ + D + m + 2) ^ 4) ^ 2 := by gcongr
    _ ≤ _ := Nat.pow_le_pow_left (shape_add_pow_le ..) 2

theorem one_le_timeAll (c₀ : BinaryTree) (a : ℕ × ℕ) (both : Bool) (K d c n κ D m : ℕ) :
    1 ≤ timeAll c₀ a both K d c n κ D m := by
  unfold timeAll timeCoef timeAt
  exact Nat.succ_le_of_lt (by positivity)

variable {both : Bool} {K d c : ℕ} {ι : Type} {n κ D m : ι → ℕ}

theorem toldAll_pow (hK : 1 ≤ K) : PBd (toldAll both K d c n κ D m) fun p =>
    2 ^ (c * (rankOf both (D p.1) (m p.1) ^ 2 * (n p.1).log2 + rankOf both (D p.1) (m p.1) ^ 4) ^ 2) :=
  PBd.sz.of_le fun _ => (two_pow_le_shape hK ..).trans (Nat.le_add_right ..)

private theorem toldAll_add (hK : 1 ≤ K) (hd : 1 ≤ d) :
    PBd (toldAll both K d c n κ D m) fun p => n p.1 + κ p.1 + D p.1 + m p.1 + 2 :=
  PBd.sz.of_le fun _ => (le_shape hK hd ..).trans (Nat.le_add_right ..)

theorem toldAll_n (hK : 1 ≤ K) (hd : 1 ≤ d) : PolyU (toldAll both K d c n κ D m) fun p => n p.1 :=
  ⟨Computes.inp.hd, (toldAll_add hK hd).of_le fun p => by simp; omega⟩

theorem toldAll_κ (hK : 1 ≤ K) (hd : 1 ≤ d) : PolyU (toldAll both K d c n κ D m) fun p => κ p.1 :=
  ⟨Computes.inp.tl.hd, (toldAll_add hK hd).of_le fun p => by simp; omega⟩

theorem toldAll_D (hK : 1 ≤ K) (hd : 1 ≤ d) : PolyU (toldAll both K d c n κ D m) fun p => D p.1 :=
  ⟨Computes.inp.tl.tl.hd, (toldAll_add hK hd).of_le fun p => by simp; omega⟩

theorem toldAll_m (hK : 1 ≤ K) (hd : 1 ≤ d) : PolyU (toldAll both K d c n κ D m) fun p => m p.1 :=
  ⟨Computes.inp.tl.tl.tl.hd, (toldAll_add hK hd).of_le fun p => by simp; omega⟩

theorem toldAll_bits : Poly (toldAll both K d c n κ D m) fun p => p.2 :=
  ⟨Computes.inp.tl.tl.tl.tl, ((PBd.sz.mul (.const 2)).add (.const 1)).of_le fun p =>
    (leafCount_bits_le _).trans (by simp only; omega)⟩

/-- At the level `levelAll` the program knows the four numbers and the bits of its input. -/
theorem top_le_toldAll {K' d' c' : ℕ}
    (h : ∀ n κ D m, quasiAll both K d c n κ D m ≤ levelAll both K' d' c' n κ D m) :
    (top (ι := ι × List Word) (fun i => levelAll both K' d' c' (n i.1) (κ i.1) (D i.1) (m i.1)) (·.2)).Le
      (toldAll both K d c n κ D m)
      fun i => (i.1, inputBits (levelAll both K' d' c' (n i.1) (κ i.1) (D i.1) (m i.1)) i.2) := by
  let Γ := top (ι := ι × List Word) (fun i => levelAll both K' d' c' (n i.1) (κ i.1) (D i.1) (m i.1)) (·.2)
  have hL : PolyU Γ fun i => levelAll both K' d' c' (n i.1) (κ i.1) (D i.1) (m i.1) := top_level
  obtain ⟨hnκ, hDm⟩ := un_of_join (un_of_join hL).2
  obtain ⟨hn, hκ⟩ := un_of_join hnκ
  obtain ⟨hD, hm⟩ := un_of_join hDm
  refine .of_sz (hn.mk (hκ.mk (hD.mk (hm.mk top_bits)))).1 ((PBd.sz.add ((PBd.const 64).mul .sz)).of_le fun _ => ?_)
  exact Nat.add_le_add (h ..) (length_inputBits ..).le

end QL.Machine
