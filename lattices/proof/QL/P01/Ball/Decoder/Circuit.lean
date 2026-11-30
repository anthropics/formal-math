/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ball.Decoder.Shift
import QL.P01.LongCircuits.Trials
import QL.P01.DecoderCircuit.Sizes
import QL.LinAlg.Positive.Factor
import QL.Quantum.Staged.Long.Held
import QL.Data.Height.Integer
public import QL.P01.LongCircuits.Summands

/-! # The list decoders: inputs and bit lengths; the parts of Proposition 27.1 and Corollary 27.2 are in
`QL/P01/Ball/Fast`, the whole statements in `QL/P01/Ball/Written` -/

public section

namespace QL.Ball

open Matrix QL.Decoder QL.Sieve

variable {m : ℕ}

/-- The parameters `m`, `β`, `R₁²` and the input of Proposition 27.1 and Corollary 27.2. -/
structure Input (β : ℕ) (Rsq : ℚ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) : Prop where
  one_le : 1 ≤ m
  le : m ≤ β
  pos : 0 < Rsq
  bits_R : leafCount Rsq ≤ β
  bits : leafCount (G, W, t) ≤ β
  form : Matrix.PosDef G
  short : IsShortDual G W Rsq

/-- The same with a bound for the Gram-Schmidt norm only, which suffices for Steps 1, 3 and 4. -/
structure Data (β : ℕ) (Rsq : ℚ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) : Prop where
  one_le : 1 ≤ m
  le : m ≤ β
  pos : 0 < Rsq
  bits_R : leafCount Rsq ≤ β
  bits : leafCount (G, W, t) ≤ β
  form : Matrix.PosDef G
  short : IsGsDual G W Rsq

theorem Input.data {β : ℕ} {Rsq : ℚ} {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ} (h : Input β Rsq G W t) :
    Data β Rsq G W t := { h with short := h.short.isGsDual h.form }

/-- The parameter `τ`. -/
structure Slack (β : ℕ) (τ : ℚ) : Prop where
  pos : 0 < τ
  le : τ ≤ 1 / 2
  bits : leafCount τ ≤ β

theorem le_oneBits (m β : ℕ) : 18 * (β + 2) ≤ oneBits m β :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ m.succ_pos)

theorem _root_.QL.Poly.un_oneBits {Γ : Ctx} {m β : Γ.ι → ℕ} (hm : PolyU Γ m) (hβ : PolyU Γ β) :
    PolyU Γ fun i => oneBits (m i) (β i) :=
  (Poly.un_const _).un_mul (hm.un_succ.un_mul (hβ.un_add (.un_const 2)))

variable {β : ℕ} {τ Rsq : ℚ} {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ}

private theorem Slack.inv_le (hτ : Slack β τ) : 1 / τ ≤ 2 ^ β :=
  (one_div τ).trans_le (inv_le_two_pow_of_leafCount hτ.pos hτ.bits)

/-- Proof of 27.1, Step 2: `lg q ≤ poly(β)`. -/
theorem Slack.listDen_le (hτ : Slack β τ) (hβ : m ≤ β) (hR : leafCount Rsq ≤ β) :
    listDen m τ Rsq ≤ 2 * (2 ^ β) ^ 2 := by
  have rank_le : (m : ℚ) ≤ 2 ^ β := mod_cast hβ.trans Nat.lt_two_pow_self.le
  have norm_le : Rsq ≤ 2 ^ β := (le_abs_self _).trans (rat_abs_le_of_leafCount hR)
  have slack_ge : 1 ≤ 2 ^ β * τ := (div_le_iff₀ hτ.pos).1 hτ.inv_le
  refine (isLeast_listDen m hτ.pos Rsq).2 ⟨by positivity, ?_⟩
  calc 4 * m * Rsq ≤ 4 * 2 ^ β * 2 ^ β * 1 ^ 2 := by
        rw [one_pow, mul_one]
        exact (mul_le_mul_of_nonneg_left norm_le (by positivity)).trans (by gcongr)
    _ ≤ 4 * 2 ^ β * 2 ^ β * (2 ^ β * τ) ^ 2 := by gcongr
    _ = _ := by push_cast; ring

theorem leafCount_one_div_le (x : ℚ) : leafCount (1 / x) ≤ 4 * leafCount x := by
  have inverse := leafCount_rat_le_size x⁻¹
  have sizes := size_add_size_le x
  have den_pos := Nat.size_pos.2 x.pos
  rcases eq_or_ne x 0 with rfl | h
  · decide +kernel
  rw [Rat.num_inv, Rat.den_inv_of_ne_zero h, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 h), one_mul,
    Int.natAbs_natCast] at *
  rw [one_div]
  omega

/-- Proof of 27.1, Step 2: `R` has polynomially many bits. -/
private theorem leafCount_listBound_le (hR : leafCount Rsq ≤ β) (hτ : leafCount τ ≤ β) :
    leafCount (listBound τ Rsq) ≤ 2 ^ 10 * (β + 2) := by
  have inverse := leafCount_one_div_le τ
  have quarter := leafCount_one_div_le (4 * τ)
  have product := leafCount_rat_mul_lt 4 τ
  have sum := leafCount_rat_add_lt Rsq (1 / (4 * τ))
  have four : leafCount (4 : ℚ) ≤ 13 := by decide +kernel
  rw [listBound, max_def]
  split <;> omega

/-- The bit length of `J_j` and its full-rank set. -/
theorem Data.leafCount_lattice_le (h : Data β Rsq G W t) (hτ : Slack β τ) {j : ℕ} (hj : j < listDen m τ Rsq) :
    leafCount ((choice (listDen m τ Rsq) τ G W t).gram G W j, (choice (listDen m τ Rsq) τ G W t).dual G W j) ≤
      instBits m β :=
  (leafCount_gram_dual_le h.form h.short.det_ne (good_listDen t h.form h.short hτ.pos hτ.le) h.le h.bits
    ((hτ.listDen_le h.le h.bits_R).trans (by omega)) hτ.inv_le hj).trans (Nat.mul_le_mul_right _ (by norm_num))

/-- PAPER. Proposition 27.1, proof, Step 2: `β' ≥ m + 1` bounds the bit length of `R` and, for all `t` and `j`, that of
the lattice `J_j` with its full-rank set, as the circuit computes them. -/
theorem instBits_list {m β : ℕ} {τ Rsq : ℚ} {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ} (rank : 1 ≤ m) (le : m ≤ β)
    (pos : 0 < Rsq) (bits_R : leafCount Rsq ≤ β) (bits : leafCount (G, W, t) ≤ β) (form : Matrix.PosDef G)
    (short : IsShortDual G W Rsq) (τ_pos : 0 < τ) (τ_le : τ ≤ 1 / 2) (bits_τ : leafCount τ ≤ β) :
    m + 1 ≤ instBits m β ∧ leafCount (listBound τ Rsq) ≤ instBits m β ∧ ∀ j < listDen m τ Rsq, ∃ lattice,
      (choosing (listDen m τ Rsq) G τ W t fun H => H.latticeTrial G W j fun _ J χ => .returning (J, χ)).HasLaw
        (.pure lattice) ∧ leafCount lattice ≤ instBits m β := by
  have data := Input.data ⟨rank, le, pos, bits_R, bits, form, short⟩
  have room := le_instBits m β
  have bound := leafCount_listBound_le bits_R bits_τ
  exact ⟨by omega, by omega, fun j hj => ⟨_, hasLaw_choosing (Choice.hasLaw_latticeTrial (.returning _)),
    data.leafCount_lattice_le ⟨τ_pos, τ_le, bits_τ⟩ hj⟩⟩

/-- Theorem 5.2 applies to `J_j`, `r = m + 1`, `β'` and `R`. -/
theorem Input.unitsInput (h : Input β Rsq G W t) (hτ : Slack β τ) {j : ℕ} (hj : j < listDen m τ Rsq) :
    UnitsInput (instBits m β) (listBound τ Rsq) ((choice (listDen m τ Rsq) τ G W t).gram G W j)
      ((choice (listDen m τ Rsq) τ G W t).dual G W j) := by
  have hW := h.short.isGsDual h.form
  have good := good_listDen t h.form hW hτ.pos hτ.le
  obtain ⟨rank, bound, -⟩ :=
    instBits_list h.one_le h.le h.pos h.bits_R h.bits h.form h.short hτ.pos hτ.le hτ.bits
  exact ⟨by omega, rank, le_max_of_le_left ((le_div_iff₀ hτ.pos).2 (by linarith [hτ.le])),
    bound, h.data.leafCount_lattice_le hτ hj, good.isForm j h.form,
    good.isShortDual j h.form h.short (le_max_left ..) (le_max_right ..)⟩

section
variable (hG : Matrix.PosDef G) (hβ : m ≤ β) (bits : leafCount G ≤ β) (i j : Fin m)
include hG bits

private theorem abs_shift_le : |shift G i j| ≤ 2 ^ β := by
  have rank : (1 : ℚ) ≤ m := mod_cast i.pos
  have short : quad (ratM G) (shift G i) ≤ 2 ^ β :=
    calc _ ≤ 1 / (3 * m : ℚ) := (quad_shift_mem hG i).2
      _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      _ ≤ 2 ^ β := one_le_pow₀ one_le_two
  have inverse : (ratM G)⁻¹ j j ≤ 2 ^ β :=
    (le_of_abs_le (IntMatrix.abs_inv_le G j j)).trans (pow_le_pow_right₀ one_le_two bits)
  exact abs_le_of_sq_le_sq ((coord_sq_le_mul hG.map_intCast inverse short).trans_eq (sq _).symm) (by positivity)

include hβ

private theorem ceil_gsSq_le : ⌈4 * m * gsSq (ratM G) i⌉₊ ≤ 2 ^ (2 * β + 2) := by
  have rank : (m : ℚ) ≤ 2 ^ β := mod_cast hβ.trans Nat.lt_two_pow_self.le
  have pos : 0 < gsSq (ratM G) i := gsSq_pos hG.map_intCast i
  have norm : gsSq (ratM G) i ≤ 2 ^ β :=
    calc _ ≤ ratM G i i := gsSq_le_diag hG.map_intCast i
      _ ≤ |(G i i : ℚ)| := le_abs_self _
      _ ≤ 2 ^ leafCount (G i i) := mod_cast (abs_lt_two_pow_leafCount (G i i)).le
      _ ≤ 2 ^ β := pow_le_pow_right₀ one_le_two ((leafCount_entry_le G i i).trans bits)
  exact Nat.ceil_le.2 ((by gcongr : _ ≤ (4 * 2 ^ β * 2 ^ β : ℚ)).trans_eq (by push_cast; ring))

/-- The denominator divides `D_i` times a leading minor of `G`, by Cramer's rule. -/
private theorem den_shift_le : (shift G i j).den ≤ 2 ^ (3 * β + 5) := by
  have pos := gsSq_pos hG.map_intCast
  have ceil_le := ceil_gsSq_le hG hβ bits i
  have ceil_pos : 0 < ⌈4 * m * gsSq (ratM G) i⌉₊ := Nat.ceil_pos.2 (mul_pos (by have := i.pos; positivity) (pos i))
  have cramer := (gsDual_mul_det (fun k => (pos k).ne') (Pi.single j 1) i).symm
  have integral : bordered (G.map (Int.castRingHom ℚ)) i.2 i (Pi.single j 1) =
      (bordered G i.2 i (Pi.single j 1)).map (Int.castRingHom ℚ) := by
    ext a b
    simp [bordered, Pi.single_apply, apply_ite (Int.cast (R := ℚ))]
  have minor_ne : (lead (ratM G) i.2.le).det ≠ 0 := det_lead_ne_zero (fun k => (pos k).ne') _
  have minor_bits : leafCount (lead G i.2.le) ≤ β :=
    (leafCount_submatrix_fin_le G (Fin.castLE_injective _) (Fin.castLE_injective _)).trans bits
  have minor : (lead (ratM G) i.2.le).det = (lead G i.2.le).det := det_map_ringHom (Int.castRingHom ℚ) (lead G _)
  rw [integral, det_map_ringHom, eq_intCast, minor] at cramer
  rw [minor] at minor_ne
  rw [shift, Pi.smul_apply, invRoot, gsCoef_apply, smul_eq_mul]
  generalize sqrtUp _ = k
  generalize ⌈4 * m * gsSq (ratM G) i⌉₊ = c at *
  refine (IntMatrix.den_le_of_inv (G := lead G i.2.le) (d := 8 * c) (z := k * (bordered G i.2 i (Pi.single j 1)).det)
    (by positivity) ?_).trans ?_
  · rw [Int.cast_mul, cramer, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast]
    field_simp
  · grw [ceil_le, IntMatrix.max_det_le, minor_bits]
    exact le_of_eq (by ring)

end

/-- The coordinates of the targets `t + w` have polynomially many bits. -/
private theorem leafCount_shifts_le (hG : Matrix.PosDef G) (hβ : m ≤ β) (bits : leafCount (G, W, t) ≤ β) (k) :
    leafCount (G, W, t + shifts G k) ≤ oneBits m β := by
  change leafCount G + (leafCount W + leafCount t) ≤ β at bits
  have shift_le j : (shifts G k j).den ≤ 2 ^ (3 * β + 5) ∧ |shifts G k j| ≤ 2 ^ β := by
    rw [shifts, signed]
    split_ifs with h
    · have form_bits : leafCount G ≤ β := by omega
      have both := And.intro (den_shift_le hG hβ form_bits ⟨_, h⟩ j) (abs_shift_le hG form_bits ⟨_, h⟩ j)
      rcases neg_one_pow_eq_or ℤ k with sign | sign <;> simpa [sign] using both
    · simp [Nat.one_le_two_pow]
  have target_bits j : leafCount (t j) ≤ β := (leafCount_apply_le t j).trans (by omega)
  have den_le j : ((t + shifts G k) j).den ≤ 2 ^ (β + (3 * β + 5)) :=
    calc _ ≤ (t j).den * (shifts G k j).den := Nat.le_of_dvd (by positivity) (Rat.add_den_dvd ..)
      _ ≤ 2 ^ β * 2 ^ (3 * β + 5) := Nat.mul_le_mul (den_le_of_leafCount (target_bits j)) (shift_le j).1
      _ = _ := (pow_add ..).symm
  have abs_le j : |(t + shifts G k) j| ≤ 2 ^ (β + 1) :=
    calc _ ≤ |t j| + |shifts G k j| := abs_add_le ..
      _ ≤ 2 ^ β + 2 ^ β := add_le_add (rat_abs_le_of_leafCount (target_bits j)) (shift_le j).2
      _ = _ := by ring
  have entries := leafCount_fun_le (t + shifts G k) fun j => leafCount_rat_le_of_le (den_le j) (abs_le j)
  have indices := leafCount_enum_le t
  rw [Enumeration.card_fin] at *
  change leafCount G + (leafCount W + leafCount (t + shifts G k)) ≤ 18 * ((m + 1) * (β + 2))
  nlinarith

/-- Proof of 27.2, Step 2: Proposition 27.1 applies with `τ = 1/(10 m)` and `β'`. -/
theorem slack_oneBits (hm : 1 ≤ m) (hβ : m ≤ β) : Slack (oneBits m β) (1 / (10 * m)) := by
  have rank : (1 : ℚ) ≤ m := mod_cast hm
  have den_le : (1 / (10 * m) : ℚ).den ≤ 2 ^ (β + 4) := by
    have rank_le := hβ.trans Nat.lt_two_pow_self.le
    refine (Rat.den_le_of_mul_eq (d := 10 * m) (z := 1) (by omega) (by push_cast; field_simp)).trans ?_
    rw [pow_add]
    omega
  have abs_le : |(1 / (10 * m) : ℚ)| ≤ 2 ^ 0 := by
    rw [abs_of_pos (by positivity), pow_zero]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  have bits := leafCount_rat_le_of_le den_le abs_le
  have room := le_oneBits m β
  exact ⟨by positivity, one_div_le_one_div_of_le two_pos (by linarith), by omega⟩

/-- PAPER. Corollary 27.2, proof, Step 2: `β' ≥ β` bounds the bit lengths of `τ = 1/(10 m)` and of the inputs for the
targets `t + w`, where `w` runs through the shifts that `oneTrial` computes. -/
theorem oneBits_spec {m β : ℕ} {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ} (rank : 1 ≤ m) (le : m ≤ β)
    (form : Matrix.PosDef G) (bits : leafCount (G, W, t) ≤ β) :
    let D i := 8 * ⌈4 * m * gsSq (ratM G) i⌉₊
    let k i := sqrtUp (D i ^ 2 / (4 * m * gsSq (ratM G) i))
    let w i := (k i / D i : ℚ) • gsCoef (ratM G) i
    β ≤ oneBits m β ∧ leafCount (1 / (10 * m) : ℚ) ≤ oneBits m β ∧
      ∀ j, leafCount (G, W, t + signed w j) ≤ oneBits m β :=
  ⟨le_trans (by omega) (le_oneBits m β), (slack_oneBits rank le).bits, leafCount_shifts_le form le bits⟩

theorem Data.shifts (h : Data β Rsq G W t) (k) : Data (oneBits m β) Rsq G W (t + shifts G k) :=
  have ⟨room, _, targets⟩ := oneBits_spec h.one_le h.le h.form h.bits
  { h with le := h.le.trans room, bits_R := h.bits_R.trans room, bits := targets k }

/-- Proof of 27.2, Step 2: the input for the target `t + w`. -/
theorem Input.shifts (h : Input β Rsq G W t) (k) : Input (oneBits m β) Rsq G W (t + shifts G k) :=
  { h.data.shifts k with short := h.short }

end QL.Ball
