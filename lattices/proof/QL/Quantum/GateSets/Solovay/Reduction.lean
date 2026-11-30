/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Solovay.Phase
public import QL.Quantum.GateSets.Solovay.Poly
import QL.Data.Real.Fun
import QL.Data.Matrix.Det
public import QL.Num.Special.Circle

/-! # [vMW12] Section 4.3.1: Theorem 4.3 from Theorem 4.5

The gates and the operator are replaced by their phase shifts in `SU(d)`, the algorithm of Theorem 4.5 is run on these,
and the phases are dropped from the labels of its output. -/

public section

namespace QL.VMW12

open Complex Matrix
open scoped Real Matrix.Norms.L2Operator

variable {n G : Type} [Fintype n] [DecidableEq n]

/-! ### Approximations of the phase shifts -/

/-- The approximate polar angle of `z`, divided by `-d`, plus `j` times `2 π / d`. -/
@[expose] noncomputable def shiftAngle (d k j : ℕ) (z : QI) : ℝ :=
  (app (polarSum (2 * k + 2) z) k / -d : ℚ) + j * (2 * π / d)

noncomputable instance (d k j : ℕ) (z : QI) : HasApp (shiftAngle d k j z) := by
  delta shiftAngle
  infer_instance

/-- An approximation of the point of the unit circle with the angle `θ`. -/
@[expose] noncomputable def circlePoint (θ : ℝ) [HasApp θ] (k : ℕ) : QI := ⟨app (Real.cos θ) k, app (Real.sin θ) k⟩

/-- The matrix `Û^(j)`, to be accurate to `p` bits. -/
@[expose] noncomputable def approxShift (p j : ℕ) (A : Mat n) : Mat n :=
  circlePoint (shiftAngle (Fintype.card n) (p + 4) j A.det) (p + 4) • A

/-- The phase shift of `U` in `SU(d)` that `Û^(j)` approximates; the numbering depends on `Û`. -/
@[expose]
noncomputable def exactShift [Nonempty n] (A : Mat n) (j : ℕ) (U : unitaryGroup n ℂ) : specialUnitaryGroup n ℂ :=
  ⟨shift (angleNear U.1.det (polarAngle A.det)) j U, shift_mem U.2 (exp_angleNear (norm_det_of_mem U.2) _) j⟩

theorem exists_exactShift_eq [Nonempty n] (A : Mat n) (j : ℕ) (U : unitaryGroup n ℂ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (exactShift A j U).1 = c • U.1 := ⟨_, norm_exp_ofReal_mul_I _, rfl⟩

theorem norm_circlePoint_sub_le (θ : ℝ) [HasApp θ] (k : ℕ) : ‖(circlePoint θ k).toC - exp (θ * I)‖ ≤ 2 * 2⁻¹ ^ k :=
  (norm_sub_exp_le ..).trans ((add_le_add (app_spec ..) (app_spec ..)).trans_eq (two_mul _).symm)

theorem abs_shiftAngle_sub_le {d : ℕ} (hd : d ≠ 0) (k j : ℕ) {z : QI} (hz : ‖z.toC‖ ≤ 21 / 20) (τ : ℝ) :
    |shiftAngle d k j z - (-τ + 2 * π * j) / d| ≤ |τ - polarAngle z| + 2 * 2⁻¹ ^ k := by
  set α := app (polarSum (2 * k + 2) z) k with α_eq
  have α_near : |α - polarAngle z| ≤ 2⁻¹ ^ k + 2⁻¹ ^ k :=
    (abs_sub_le ..).trans (add_le_add (app_spec ..) (abs_polarSum_sub_le hz k))
  calc |shiftAngle d k j z - (-τ + 2 * π * j) / d| = |τ - α| / d := by
        rw [← Nat.abs_cast (R := ℝ) d, ← abs_div, Nat.abs_cast, shiftAngle, ← α_eq]
        push_cast
        ring_nf
    _ ≤ |τ - α| := div_le_self (abs_nonneg _) (mod_cast Nat.pos_of_ne_zero hd)
    _ ≤ |τ - polarAngle z| + |polarAngle z - α| := abs_sub_le ..
    _ ≤ |τ - polarAngle z| + 2 * 2⁻¹ ^ k := by rw [abs_sub_comm (polarAngle z), two_mul]; gcongr

section
variable [Nonempty n] {A : Mat n} {U : unitaryGroup n ℂ} {p : ℕ}

private theorem norm_toC_det_sub_le (h : ‖val A - U‖ ≤ 2⁻¹ ^ (p + 2 * Fintype.card n)) :
    ‖A.det.toC - U.1.det‖ ≤ 2⁻¹ ^ p := by
  have norm_le : ‖val A‖ ≤ 2 := norm_le_two_of_near U.2 (h.trans (half_pow_le_one _))
  calc ‖A.det.toC - U.1.det‖ = ‖(val A).det - U.1.det‖ := by rw [val, RingHom.map_det]
    _ ≤ Fintype.card n * ‖val A - U‖ * 2 ^ Fintype.card n := norm_det_sub_det_le U.2 one_le_two norm_le
    _ ≤ 2 ^ Fintype.card n * 2⁻¹ ^ (p + 2 * Fintype.card n) * 2 ^ Fintype.card n := by
        gcongr
        exact Nat.cast_le_two_pow _
    _ = 2⁻¹ ^ p := by
      simp only [inv_pow]
      field_simp
      ring

private theorem norm_toC_det_le (h : ‖val A - U‖ ≤ 2⁻¹ ^ (p + 7 + 2 * Fintype.card n)) : ‖A.det.toC‖ ≤ 21 / 20 := by
  linarith [norm_le_norm_add_norm_sub' A.det.toC U.1.det, norm_det_of_mem U.2, norm_toC_det_sub_le h,
    pow_add (2⁻¹ : ℝ) p 7, half_pow_le_one (K := ℝ) p]

/-- The matrix `Û^(j)` approximates a phase shift of `U` that lies in `SU(d)`. -/
theorem close_approxShift (h : ‖val A - U‖ ≤ 2⁻¹ ^ (p + 7 + 2 * Fintype.card n)) (j : ℕ) :
    Close (2⁻¹ ^ p) (approxShift p j A) (exactShift A j U) := by
  set τ := angleNear U.1.det (polarAngle A.det)
  set θ := shiftAngle (Fintype.card n) (p + 4) j A.det
  set x := (circlePoint θ (p + 4)).toC
  set c := exp (((-τ + 2 * π * j) / Fintype.card n : ℝ) * I)
  have le_one : (2⁻¹ : ℝ) ^ p ≤ 1 := half_pow_le_one p
  have det_near : ‖A.det.toC - U.1.det‖ ≤ 2⁻¹ ^ (p + 7) := norm_toC_det_sub_le h
  have angle_near : |τ - polarAngle A.det| ≤ 14 * 2⁻¹ ^ (p + 7) :=
    abs_angleNear_sub_polarAngle_le (norm_det_of_mem U.2) (by linarith [pow_add (2⁻¹ : ℝ) p 7]) det_near
  have phase_near : ‖x - c‖ ≤ 2⁻¹ ^ p / 2 :=
    calc ‖x - c‖ ≤ ‖x - exp (θ * I)‖ + ‖exp (θ * I) - c‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ 2 * 2⁻¹ ^ (p + 4) + (|τ - polarAngle A.det| + 2 * 2⁻¹ ^ (p + 4)) :=
          add_le_add (norm_circlePoint_sub_le ..)
            ((Complex.norm_exp_mul_I_sub_le ..).trans
              (abs_shiftAngle_sub_le Fintype.card_ne_zero _ _ (norm_toC_det_le h) τ))
      _ ≤ 2 * 2⁻¹ ^ (p + 4) + (14 * 2⁻¹ ^ (p + 7) + 2 * 2⁻¹ ^ (p + 4)) := by gcongr
      _ = 2⁻¹ ^ p / (64 / 23) := by ring
      _ ≤ 2⁻¹ ^ p / 2 := div_le_div_of_nonneg_left (by positivity) two_pos (by norm_num)
  have norm_x : ‖x‖ ≤ 2 := by linarith [norm_le_norm_add_norm_sub' x c, (norm_exp_ofReal_mul_I _ : ‖c‖ = 1)]
  calc ‖val (approxShift p j A) - c • U.1‖ = ‖x • (val A - U) + (x - c) • U.1‖ := by
        rw [approxShift, val_smul, smul_sub, sub_smul, sub_add_sub_cancel]
    _ ≤ ‖x‖ * ‖val A - U‖ + ‖x - c‖ := by
        simpa only [norm_smul, CStarRing.norm_coe_unitary, mul_one] using norm_add_le (x • (val A - U)) ((x - c) • U.1)
    _ ≤ 2 * 2⁻¹ ^ (p + 2) + 2⁻¹ ^ p / 2 := by gcongr; exact h.trans (half_pow_le (by omega))
    _ = 2⁻¹ ^ p := by ring

end

/-! ### Approximations of the products of the candidates -/

/-- The product of a word, truncated after each factor. -/
@[expose] def roughWord (p : ℕ) (gate : G → Mat n) (w : List G) : Mat n := w.foldl (fun A g => trunc p (gate g * A)) 1

/-- The number of bits that are kept in the products of candidates of at most `m` gates. -/
@[expose] def roughBits (d m : ℕ) : ℕ := 18 + 9 * lgDim d + m.size

theorem roughBits_le_inputBits (d m t : ℕ) : roughBits d m ≤ inputBits d m t := by
  have le_expo : ((9 + 8 * lgDim d : ℕ) : ℚ) ≤ expo d (depth d t) := by
    rw [expo]
    push_cast
    linarith [one_le_pow₀ (n := depth d t) (show (1 : ℚ) ≤ 3 / 2 by norm_num)]
  have le_ceil : 9 + 8 * lgDim d ≤ ⌈expo d (depth d t)⌉₊ := mod_cast le_expo.trans (Nat.le_ceil _)
  unfold roughBits inputBits trackBits fineBits
  omega

section
variable {gate : G → Mat n} {mat : G → specialUnitaryGroup n ℂ} {p : ℕ} {w : List G}

theorem close_roughWord (gates : ∀ g, Close (2⁻¹ ^ p) (gate g) (mat g)) (small : w.length * (3 * 2⁻¹ ^ p : ℝ) ≤ 1) :
    Close (w.length * (3 * 2⁻¹ ^ p)) (roughWord p gate w) (wordProd mat w) := by
  induction w using List.reverseRecOn with
  | nil => simpa [roughWord, wordProd] using close_one
  | append_singleton w g ih =>
    set δ : ℝ := w.length * (3 * 2⁻¹ ^ p)
    have length_eq : ((w ++ [g]).length * (3 * 2⁻¹ ^ p) : ℝ) = δ + 3 * 2⁻¹ ^ p := by simp [add_mul, δ]
    rw [length_eq] at small ⊢
    have δ_le : δ ≤ 1 := le_trans (le_add_of_nonneg_right (by positivity)) small
    have step := ((gates g).mul (ih δ_le)).trunc p
    rw [roughWord, List.foldl_concat, wordProd_append]
    refine (show Close _ _ (wordProd mat [g] * _) from wordProd_cons mat g [] ▸ (one_mul (mat g)).symm ▸ step).mono ?_
    calc _ ≤ 2⁻¹ ^ p + (2⁻¹ ^ p * (1 + 1) + δ) := by gcongr
      _ = δ + 3 * 2⁻¹ ^ p := by ring

theorem ht_roughWord (gates : ∀ g, Close (2⁻¹ ^ p) (gate g) (mat g)) (small : w.length * (3 * 2⁻¹ ^ p : ℝ) ≤ 1) :
    Ht (p + 1 + Nat.clog 2 (Fintype.card n) + 1) (roughWord p gate w) := by
  refine ht_of_den (fun j k => ?_) ((close_roughWord gates small).norm_le.trans (by linarith))
  obtain rfl | ⟨u, g, rfl⟩ := w.eq_nil_or_concat'
  · simpa [roughWord, one_apply] using Den.intCast (if j = k then 1 else 0)
  · rw [roughWord, List.foldl_concat]
    exact den_trunc ..

end

theorem mul_roughBits_le {d m k : ℕ} (h : k ≤ m) : k * (3 * 2⁻¹ ^ roughBits d m : ℝ) ≤ 2⁻¹ ^ (16 + 9 * lgDim d) :=
  calc k * (3 * 2⁻¹ ^ roughBits d m : ℝ) ≤ 2 ^ m.size * (4 * 2⁻¹ ^ roughBits d m) := by
        gcongr
        · exact_mod_cast h.trans m.lt_size_self.le
        · norm_num
    _ = 2⁻¹ ^ (16 + 9 * lgDim d) := by
      simp only [roughBits, inv_pow]
      field_simp
      ring

/-! ### The algorithm -/

/-- `f(2⁻ᵗ) = 2^(-phaseBits d m t)`: the accuracy of the given matrices. -/
@[expose] def phaseBits (d m t : ℕ) : ℕ := inputBits d m t + 7 + 2 * d

/-- `f(ε)` is at least `ε ^ 6 / (2 m)` times a number that depends only on `d`. -/
theorem phaseBits_le (d m t : ℕ) : phaseBits d m t ≤ 6 * t + m.size + (25 + 9 * lgDim d + 2 * d) := by
  have := inputBits_le d m t
  unfold phaseBits
  omega

/-- The labels of `S'`: a gate, the number of a phase shift, and whether the adjoint of this shift is meant. -/
abbrev Shifted (G : Type) : Type := G × ℕ × Bool

/-- A word over `S'` with the `j`-th shift of the first gate. -/
@[expose] def liftWord (j : ℕ) : List G → List (Shifted G)
  | [] => []
  | g :: w => (g, j, false) :: w.map (·, 0, false)

/-- What the algorithm knows of the set of gates: their labels, words of at most `bound` gates that come near every
operator up to a phase, the number `ε*`, the label of the adjoint of a gate and an approximation of each gate. -/
structure PhaseKit (n G : Type) where
  frame : Frame n
  labels : List G
  net : List (List G)
  bound : ℕ
  radius : ℚ
  adj : G → G
  gate : G → Mat n

namespace PhaseKit

variable (K : PhaseKit n G)

/-- The approximations of the gates of `S'`. -/
@[expose] noncomputable def shiftedGate (p : ℕ) (x : Shifted G) : Mat n :=
  if x.2.2 then (approxShift p x.2.1 (K.gate x.1))ᴴ else approxShift p x.2.1 (K.gate x.1)

/-- The label of the gate of `S` of which a gate of `S'` is a phase shift. -/
@[expose] def label (x : Shifted G) : G := if x.2.2 then K.adj x.1 else x.1

/-- The `d` phase shifts of each gate of `S`. -/
@[expose] def shifts : List (Shifted G) := K.labels.flatMap fun g => (List.range (Fintype.card n)).map (g, ·, false)

/-- The matrices `Û^(1), …, Û^(d)` for each gate `U` of `S`. -/
@[expose] noncomputable def table (p : ℕ) : List (Shifted G × Mat n) := K.shifts.map fun x => (x, K.shiftedGate p x)

/-- The candidates over `S'`. -/
@[expose]
def shiftedNet : List (List (Shifted G)) := K.net.flatMap fun w => (List.range (Fintype.card n)).map (liftWord · w)

/-- The set `S'`, described for the algorithm of Theorem 4.5 with gates that are accurate to `p` bits. -/
@[expose] noncomputable def special (p : ℕ) : Kit n (Shifted G) where
  frame := K.frame
  net := K.shiftedNet.map fun w => (w, roughWord (roughBits (Fintype.card n) K.bound) (K.shiftedGate p) w)
  radius := K.radius
  adj x := (x.1, x.2.1, !x.2.2)
  gate := K.shiftedGate p

/-- The algorithm of Theorem 4.3 with `ε = 2⁻ᵗ`. -/
@[expose] noncomputable def compile (t : ℕ) (A : Mat n) : List G :=
  let p := inputBits (Fintype.card n) K.bound t
  ((K.special p).compile t (approxShift p 0 A)).map K.label

/-- The kit describes the gates `mat g`: they are closed under adjoints, and the words of the net are nonempty, short
and come within `ε* / 3` of every operator up to a phase. -/
structure Valid (mat : G → unitaryGroup n ℂ) : Prop where
  frame : K.frame.Valid
  all : ∀ g, g ∈ K.labels
  adj : ∀ g, mat (K.adj g) = (mat g)⁻¹
  ne_nil : ∀ w ∈ K.net, w ≠ []
  short : ∀ w ∈ K.net, w.length ≤ K.bound
  dense : NetUpToPhase mat (K.radius / 3) K.net
  radius : K.radius + 3 * epsZero (Fintype.card n) / cConst (Fintype.card n) ≤ epsZero (Fintype.card n)

/-- The gates of `S'`. -/
@[expose]
noncomputable def shiftedMat [Nonempty n] (mat : G → unitaryGroup n ℂ) (x : Shifted G) : specialUnitaryGroup n ℂ :=
  if x.2.2 then (exactShift (K.gate x.1) x.2.1 (mat x.1))⁻¹ else exactShift (K.gate x.1) x.2.1 (mat x.1)

variable {K} {mat : G → unitaryGroup n ℂ} {p t : ℕ} {A : Mat n} {U : unitaryGroup n ℂ}

omit [DecidableEq n] in
theorem mem_shiftedNet {u : List (Shifted G)} :
    u ∈ K.shiftedNet ↔ ∃ w ∈ K.net, ∃ j < Fintype.card n, liftWord j w = u := by
  simp [shiftedNet]

private theorem length_liftWord (j : ℕ) (w : List G) : (liftWord j w).length = w.length := by
  cases w <;> simp [liftWord]

omit [Fintype n] [DecidableEq n] in
private theorem map_label_liftWord (j : ℕ) (w : List G) : (liftWord j w).map K.label = w := by
  cases w <;> simp [liftWord, label, Function.comp_def]

omit [DecidableEq n] in
private theorem shiftedNet_short (short : ∀ w ∈ K.net, w.length ≤ K.bound) :
    ∀ u ∈ K.shiftedNet, u.length ≤ K.bound := by
  simp only [mem_shiftedNet]
  rintro _ ⟨w, mem, j, -, rfl⟩
  exact length_liftWord j w ▸ short w mem

omit [DecidableEq n] in
private theorem mem_shifts_of_mem_shiftedNet (all : ∀ g, g ∈ K.labels) {x : Shifted G}
    (h : ∃ u ∈ K.shiftedNet, x ∈ u) : x ∈ K.shifts := by
  simp only [mem_shiftedNet] at h
  obtain ⟨_, ⟨_ | ⟨g, w⟩, -, j, lt, rfl⟩, mem⟩ := h
  · nomatch mem
  · obtain rfl | ⟨_, -, rfl⟩ : x = (g, j, false) ∨ ∃ g' ∈ w, (g', 0, false) = x := by simpa [liftWord] using mem
    · simp [shifts, all, lt]
    · simp [shifts, all, Nat.zero_lt_of_lt lt]

omit [DecidableEq n] in
private theorem le_card_of_mem_shifts {x : Shifted G} (h : x ∈ K.shifts) : x.2.1 ≤ Fintype.card n := by
  simp only [shifts, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨_, -, _, lt, rfl⟩ := h
  exact lt.le

private theorem lookup_table [DecidableEq G] {x : Shifted G} (h : x ∈ K.shifts) :
    ((K.table p).lookup x).getD 1 = K.shiftedGate p x := by
  unfold table
  generalize K.shifts = l at h
  induction l with
  | nil => nomatch h
  | cons y l ih =>
    obtain rfl | ne := eq_or_ne x y
    · simp
    · simpa [List.lookup_cons, beq_false_of_ne ne] using ih (by simpa [ne] using h)

/-- vMW12 Theorem 4.3, the length of the sequence, for any net: `polylog (1 / ε)`. -/
theorem length_compile_le (short : ∀ w ∈ K.net, w.length ≤ K.bound) :
    (K.compile t A).length ≤ 9 * (t + 1) ^ 6 * K.bound := by
  rw [compile, List.length_map]
  exact Kit.length_compile_le (List.forall_mem_map.2 (shiftedNet_short short))

variable [Nonempty n]

theorem close_shiftedGate (gates : ∀ g, ‖val (K.gate g) - mat g‖ ≤ 2⁻¹ ^ (p + 7 + 2 * Fintype.card n)) (x : Shifted G) :
    Close (2⁻¹ ^ p) (K.shiftedGate p x) (K.shiftedMat mat x) := by
  have close := close_approxShift (gates x.1) x.2.1
  unfold shiftedGate shiftedMat
  split
  exacts [close.conjTranspose, close]

/-- Each gate of `S'` is a global phase shift of a gate of `S`. -/
private theorem exists_shiftedMat_eq (adj : ∀ g, mat (K.adj g) = (mat g)⁻¹) (x : Shifted G) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (K.shiftedMat mat x).1 = c • (mat (K.label x)).1 := by
  obtain ⟨c, hc, shifted_eq⟩ := exists_exactShift_eq (K.gate x.1) x.2.1 (mat x.1)
  unfold shiftedMat label
  split
  · exact ⟨star c, (norm_star c).trans hc, by rw [adj]; exact (congrArg star shifted_eq).trans (star_smul ..)⟩
  · exact ⟨c, hc, shifted_eq⟩

private theorem exists_word_shiftedMat_eq (adj : ∀ g, mat (K.adj g) = (mat g)⁻¹) (u : List (Shifted G)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (wordProd (K.shiftedMat mat) u).1 = c • (wordProd mat (u.map K.label)).1 := by
  induction u with
  | nil => exact ⟨1, norm_one, (one_smul ..).symm⟩
  | cons x u ih =>
    obtain ⟨c, hc, rest⟩ := ih
    obtain ⟨c', hc', first⟩ := exists_shiftedMat_eq adj x
    refine ⟨c * c', by rw [norm_mul, hc, hc', one_mul], ?_⟩
    rw [List.map_cons, wordProd_cons, wordProd_cons, Submonoid.coe_mul, Submonoid.coe_mul, rest, first,
      smul_mul_smul_comm]

/-- The root of unity is multiplied to the first gate, which stays in `S'`. -/
private theorem word_liftWord {w : List G} (ne : w ≠ []) (j : ℕ) : (wordProd (K.shiftedMat mat) (liftWord j w)).1 =
    ee (j / Fintype.card n) • (wordProd (K.shiftedMat mat) (liftWord 0 w)).1 := by
  obtain _ | ⟨g, w⟩ := w
  · exact absurd rfl ne
  · rw [liftWord, liftWord, wordProd_cons, wordProd_cons, Submonoid.coe_mul, Submonoid.coe_mul, ← mul_smul_comm]
    exact congrArg _ (shift_eq_ee_smul ..)

/-- The candidates over `S'` come within `ε*` of every operator in `SU(d)`, without a phase. -/
private theorem Valid.special_dense (hK : K.Valid mat) (V : specialUnitaryGroup n ℂ) :
    ∃ u ∈ K.shiftedNet, Within K.radius V (wordProd (K.shiftedMat mat) u) := by
  obtain ⟨w, mem, c, hc, near⟩ := hK.dense V
  obtain ⟨c', hc', lifted⟩ := exists_word_shiftedMat_eq hK.adj (liftWord 0 w)
  have c'_ne : c' ≠ 0 := norm_ne_zero_iff.1 (hc' ▸ one_ne_zero)
  have near' : ‖V.1 - (c / c') • (wordProd (K.shiftedMat mat) (liftWord 0 w)).1‖ ≤ K.radius / 3 := by
    rwa [lifted, map_label_liftWord, smul_smul, div_mul_cancel₀ _ c'_ne]
  obtain ⟨j, lt, root_near⟩ := exists_root_smul_near V.2 (Subtype.prop _) (by rw [norm_div, hc, hc', div_one]) near'
  refine ⟨_, mem_shiftedNet.2 ⟨w, mem, j, lt, rfl⟩, ?_⟩
  rw [Within, word_liftWord (hK.ne_nil w mem)]
  exact root_near.trans_eq (by ring)

/-- The numbers `m`, `ε*` and the set `S'` are as required for Theorem 4.5. -/
theorem Valid.special (hK : K.Valid mat) (hp : roughBits (Fintype.card n) K.bound ≤ p)
    (gates : ∀ x, Close (2⁻¹ ^ p) (K.shiftedGate p x) (K.shiftedMat mat x)) :
    (K.special p).Valid (K.shiftedMat mat) K.bound where
  frame := hK.frame
  adj := fun (g, j, b) => by cases b <;> simp [PhaseKit.special, shiftedMat]
  short := List.forall_mem_map.2 (shiftedNet_short hK.short)
  hard := List.forall_mem_map.2 fun u mem => by
    have error_le := mul_roughBits_le (d := Fintype.card n) (shiftedNet_short hK.short u mem)
    have close := close_roughWord (fun x => (gates x).mono (half_pow_le hp))
      (error_le.trans (half_pow_le_one _))
    refine (close.trans error_le).trans_eq ?_
    simp only [epsZero, cConst, inv_pow]
    push_cast
    field_simp
    ring
  dense V := by
    obtain ⟨u, mem, within⟩ := hK.special_dense V
    exact ⟨_, List.mem_map_of_mem mem, within⟩
  radius := hK.radius

/-- vMW12 Theorem 4.3, the approximation, for any net: within `ε = 2⁻ᵗ` of `U` up to a global phase. -/
theorem near_compile (hK : K.Valid mat)
    (gates : ∀ g, ‖val (K.gate g) - mat g‖ ≤ 2⁻¹ ^ phaseBits (Fintype.card n) K.bound t)
    (hA : ‖val A - U‖ ≤ 2⁻¹ ^ phaseBits (Fintype.card n) K.bound t) :
    NearUpToPhase (2⁻¹ ^ t) U (wordProd mat (K.compile t A)).1 := by
  have shifted := close_shiftedGate gates
  have within := Kit.within_compile (hK.special (roughBits_le_inputBits ..) shifted) shifted (close_approxShift hA 0)
  obtain ⟨c, hc, projected⟩ := exists_word_shiftedMat_eq hK.adj
    ((K.special (inputBits (Fintype.card n) K.bound t)).compile t (approxShift _ 0 A))
  obtain ⟨c', hc', shifted_eq⟩ := exists_exactShift_eq A 0 U
  have c'_ne : c' ≠ 0 := norm_ne_zero_iff.1 (hc' ▸ one_ne_zero)
  rw [Within, projected, shifted_eq] at within
  refine ⟨c / c', by rw [norm_div, hc, hc', div_one], le_of_eq_of_le ?_ within⟩
  rw [← one_mul ‖U.1 - _‖, ← hc', ← norm_smul, smul_sub, smul_smul, mul_div_cancel₀ _ c'_ne, compile]

/-- The kit that tries all nonempty words of at most `m` gates, with the printed `ε* = ε₀ / c`. -/
@[expose] def ofWords (F : Frame n) (gates : List G) (m : ℕ) (adj : G → G) (gate : G → Mat n) : PhaseKit n G :=
  ⟨F, gates, allWords gates m, m, epsZero (Fintype.card n) / cConst (Fintype.card n), adj, gate⟩

end PhaseKit

/-- A finite universal set that is closed under adjoints has a valid kit. -/
theorem UniversalUpToPhase.exists_valid [Nontrivial n] {mat : G → unitaryGroup n ℂ} (h : UniversalUpToPhase mat)
    {F : Frame n} (hF : F.Valid) {adj : G → G} (hadj : ∀ g, mat (adj g) = (mat g)⁻¹) {gates : List G}
    (all : ∀ g, g ∈ gates) : ∃ m, ∀ gate, (PhaseKit.ofWords F gates m adj gate).Valid mat := by
  obtain ⟨pos, radius⟩ := radius_spec (Fintype.card n)
  obtain ⟨m, dense⟩ := h.exists_net hadj all (η := (epsZero (Fintype.card n) / cConst (Fintype.card n) : ℚ) / 3)
    (by positivity)
  exact ⟨m, fun gate => ⟨hF, all, hadj, fun w mem => (mem_allWords.1 mem).1, fun w mem => (mem_allWords.1 mem).2.1,
    dense, radius⟩⟩

/-! ### Time -/

section
variable {Γ : Ctx} {n G : Γ.ι → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Enumeration (n i)]
  [∀ i, Enc (n i)] [∀ i, Enc.Injective (n i)] [∀ i, Enc (G i)] {d k j p m t : Γ.ι → ℕ} {z : Γ.ι → QI}
  {A : ∀ i, Mat (n i)}

@[poly] theorem poly_rootCoeff (hj : PolyU Γ j) : Poly Γ fun i => rootCoeff (j i) := by
  have central : Poly Γ fun i => (j i).centralBinom :=
    .resize_small (by poly [Nat.centralBinom]) (.nat_le_two_pow (n := fun i => 2 * j i) (by poly)) fun _ =>
      Nat.choose_le_two_pow ..
  poly [rootCoeff]

theorem polyA_arcsinSum {x : Γ.ι → ℚ} (hk : PolyU Γ k) (hx : Poly Γ x) (small : ∀ i, |(x i : ℝ)| ≤ 3 / 4) :
    PolyA Γ fun i => app (arcsinSum (2 * k i + 2) (x i)) := by
  refine .sum_range (a := fun i j => (rootCoeff j * x i ^ (2 * j + 1) / (2 * j + 1) : ℚ)) (.ratCast (by poly)) (by poly)
    (.of_abs_le 2 fun i => ?_)
  have near := (abs_arcsinSum_sub_le (small i) (k i)).trans (half_pow_le_one _)
  have angle_le : |Real.arcsin (x i)| ≤ π / 2 := abs_le.2 (Real.arcsin_mem_Icc _)
  change |arcsinSum (2 * k i + 2) (x i)| ≤ _
  linarith [abs_sub_abs_le_abs_sub (arcsinSum (2 * k i + 2) (x i)) (Real.arcsin (x i)), Real.pi_le_four]

theorem polyA_polarSum (hk : PolyU Γ k) (hz : Poly Γ z) (near : ∀ i, ‖(z i).toC‖ ≤ 21 / 20) :
    PolyA Γ fun i => app (polarSum (2 * k i + 2) (z i)) := by
  have im := polyA_arcsinSum (Γ := Γ.sub fun i => |(z i).im| ≤ |(z i).re|) hk.weakenSub hz.weakenSub.qi_im fun q =>
    (abs_smaller_le (near q.1)).1 q.2
  have re := polyA_arcsinSum (Γ := Γ.sub fun i => ¬|(z i).im| ≤ |(z i).re|) hk.weakenSub hz.weakenSub.qi_re fun q =>
    (abs_smaller_le (near q.1)).2 q.2
  change PolyA Γ fun i => app (if |(z i).im| ≤ |(z i).re| then
    if 0 ≤ (z i).re then arcsinSum (2 * k i + 2) (z i).im else π - arcsinSum (2 * k i + 2) (z i).im
    else if 0 ≤ (z i).im then π / 2 - arcsinSum (2 * k i + 2) (z i).re
    else -(π / 2 - arcsinSum (2 * k i + 2) (z i).re))
  have quarter := (PolyA.pi.div (.invOfNat 2)).sub re
  exact .ite (by poly) (.ite (by poly) im.weakenSub (PolyA.pi.sub im).weakenSub)
    (.ite (by poly) quarter.weakenSub quarter.neg.weakenSub)

/-- The phase; the polar angle is computed once. -/
theorem poly_phase (hd : Poly Γ d) (hk : PolyU Γ k) (hj : Poly Γ j) (hz : Poly Γ z)
    (near : ∀ i, ‖(z i).toC‖ ≤ 21 / 20) : Poly Γ fun i => circlePoint (shiftAngle (d i) (k i) (j i) (z i)) (k i) := by
  refine hz.share fun hz => ((polyA_polarSum hk.weaken hz fun _ => near _).at hk.weaken).share fun polar => ?_
  have shift := (PolyA.ratCast (polar.rat_div hd.weaken.weaken.rat_natCast.rat_neg)).add
    ((PolyA.natCast hj.weaken⁺).mul ((PolyA.ofNat 2).mul_pi.div_natCast hd.weaken⁺))
  exact .qi_mk (shift.cos.at hk.weaken⁺) (shift.sin.at hk.weaken⁺)

theorem poly_approxShift {U : ∀ i, unitaryGroup (n i) ℂ} [∀ i, Nonempty (n i)] (hn : PolyEnum Γ n) (hp : PolyU Γ p)
    (hj : Poly Γ j) (hA : Poly Γ A) (near : ∀ i, ‖val (A i) - U i‖ ≤ 2⁻¹ ^ (p i + 7 + 2 * Fintype.card (n i))) :
    Poly Γ fun i => approxShift (p i) (j i) (A i) := by
  have phase := poly_phase hn.card.toPoly (hp.un_add (.un_const 4)) hj (.det (.const 1) hA) fun i =>
    norm_toC_det_le (near i)
  exact phase.share fun phase => .smul_matrix phase hA.weaken

@[poly] theorem un_roughBits (hd : Poly Γ d) (hm : Poly Γ m) : PolyU Γ fun i => roughBits (d i) (m i) := by
  have bound : PBd Γ fun i => 18 + 9 * lgDim (d i) + (m i).size := by poly
  exact Poly.resize_small (by poly [roughBits]) (.un bound) fun _ => le_rfl

@[poly] theorem un_phaseBits (hd : PolyU Γ d) (hm : Poly Γ m) (ht : PolyU Γ t) :
    PolyU Γ fun i => phaseBits (d i) (m i) (t i) := by
  exact Poly.resize_small (by poly [phaseBits]) (.un (by poly)) fun i => phaseBits_le (d i) (m i) (t i)

derive_poly liftWord

theorem poly_roughWord {gate : ∀ i, G i → Mat (n i)} {mat : ∀ i, G i → specialUnitaryGroup (n i) ℂ}
    {w : ∀ i, List (G i)} (hn : PolyEnum Γ n) (hp : PolyU Γ p)
    (hgate : Poly (Γ.ext G fun i g => g ∈ w i) fun q => gate q.1 q.2.1) (hw : Poly Γ w)
    (gates : ∀ i g, Close (2⁻¹ ^ p i) (gate i g) (mat i g)) (small : ∀ i, (w i).length * (3 * 2⁻¹ ^ p i : ℝ) ≤ 1) :
    Poly Γ fun i => roughWord (p i) (gate i) (w i) := by
  refine poly_foldl_gates (step := fun i X A => trunc (p i) (X * A))
    (m := fun i => p i + 1 + Nat.clog 2 (Fintype.card (n i)) + 1) hn hgate hw (by poly) (by poly) fun i u pre => ?_
  refine ht_roughWord (gates i) (le_trans ?_ (small i))
  gcongr
  exact pre.length_le

/-- The list of all words is computed in polynomial time if it is short, as for a constant `m`. -/
theorem poly_allWords {gates : ∀ i, List (G i)} (h : Poly Γ gates) (hm : PolyU Γ m)
    (count : PBd Γ fun i => ((gates i).length + 1) ^ m i) : Poly Γ fun i => allWords (gates i) (m i) := by
  refine .seq (fun i => allWords (gates i)) (fun i _ u => ([] :: u).flatMap fun w => (gates i).map (· :: w)) hm .nil
    (fun _ _ _ => rfl) (by poly) ((((Small.mem h).list hm.bd).list count).mono ?_)
  rintro i _ ⟨j, le, rfl⟩
  refine ⟨(length_allWords_lt ..).le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) le), fun w mem => ?_⟩
  exact (mem_allWords.1 mem).2.imp_left le.trans'

/-- The parts of a family of kits are computed in polynomial time. -/
structure PhaseKit.Given (Γ : Ctx) {n G : Γ.ι → Type} [∀ i, Enumeration (n i)] [∀ i, Enc (n i)] [∀ i, Enc (G i)]
    (K : ∀ i, PhaseKit (n i) (G i)) : Prop where
  frame : Poly Γ fun i => (K i).frame
  labels : Poly Γ fun i => (K i).labels
  net : Poly Γ fun i => (K i).net
  bound : Poly Γ fun i => (K i).bound
  radius : Poly Γ fun i => (K i).radius
  adj : Poly (Γ.all G) fun p => (K p.1).adj p.2.1
  gate : Poly (Γ.all G) fun p => (K p.1).gate p.2.1

namespace PhaseKit

/-- For a fixed finite set of gates everything but the approximations of the gates is hardcoded. -/
theorem Given.ofWords {n G : Type} [Fintype n] [Enumeration n] [Enc n] [Enumeration G] [Enc G] [Enc.Injective G]
    (F : Frame n) (m : ℕ) (adj : G → G) {gate : Γ.ι → G → Mat n} (hgate : Poly Γ gate) :
    Given Γ fun i => ofWords F Enumeration.list m adj (gate i) where
  frame := .const F
  labels := .const Enumeration.list
  net := poly_allWords (.const Enumeration.list) (.un_const m) (.const _)
  bound := .const m
  radius := .const (epsZero (Fintype.card n) / cConst (Fintype.card n))
  adj := (Poly.const adj).app .var
  gate := hgate.weaken.app .var

local_rules Given

variable [∀ i, Nonempty (n i)] {K : ∀ i, PhaseKit (n i) (G i)} {mat : ∀ i, G i → unitaryGroup (n i) ℂ}

omit [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] [∀ i, Enc.Injective (n i)] [∀ i, Nonempty (n i)] in
theorem Given.enum (hK : Given Γ K) : PolyEnum Γ n := enum_of_frame hK.frame

/-- The approximation of one phase shift of a gate. -/
private theorem Given.shiftedGate (hK : Given Γ K) (hp : PolyU Γ p)
    (gates : ∀ i g, ‖val ((K i).gate g) - mat i g‖ ≤ 2⁻¹ ^ (p i + 7 + 2 * Fintype.card (n i))) :
    Poly (Γ.ext (fun i => Shifted (G i)) fun i x => x ∈ (K i).shifts) fun q => (K q.1).shiftedGate (p q.1) q.2.1 := by
  have hn := hK.enum
  let Δ := Γ.ext (fun i => Shifted (G i)) fun i x => x ∈ (K i).shifts
  have number : Poly Δ fun q => q.2.1.2.1 :=
    Poly.var.snd.fst.resize_small (.nat_le hn.card.toPoly.weaken) fun q => le_card_of_mem_shifts q.2.2
  have shift : Poly Δ fun q => approxShift (p q.1) q.2.1.2.1 ((K q.1).gate q.2.1.1) :=
    poly_approxShift hn.weaken hp.weaken number (by poly) fun q => gates ..
  exact shift.share fun shift => by poly [PhaseKit.shiftedGate]

variable [∀ i, Enc.Injective (G i)]

/-- The gates of `S'` are read from the table of their approximations, each of at most `b` bits. -/
theorem Given.special {b : Γ.ι → ℕ} (hK : Given Γ K) (valid : ∀ i, (K i).Valid (mat i))
    (le : ∀ i, roughBits (Fintype.card (n i)) (K i).bound ≤ p i)
    (gates : ∀ i g, ‖val ((K i).gate g) - mat i g‖ ≤ 2⁻¹ ^ (p i + 7 + 2 * Fintype.card (n i)))
    (table : Poly Γ fun i => (K i).table (p i)) (hb : PBd Γ b)
    (bits : ∀ i, ∀ x ∈ (K i).shifts, leafCount ((K i).shiftedGate (p i) x) ≤ b i) :
    Kit.Given Γ fun i => (K i).special (p i) := by
  classical
  have hn := hK.enum
  let Δ := Γ.ext (fun i => Shifted (G i)) fun i x => ∃ u ∈ (K i).shiftedNet, x ∈ u
  have listed (q : Δ.ι) : q.2.1 ∈ (K q.1).shifts := mem_shifts_of_mem_shiftedNet (valid q.1).all q.2.2
  have found : Poly Δ fun q => (((K q.1).table (p q.1)).lookup q.2.1).getD 1 :=
    (Poly.var.list_lookup table.weaken).option_getD (.matrix_one (.const 1) hn.weaken)
  have gate : Poly Δ fun q => (K q.1).shiftedGate (p q.1) q.2.1 :=
    (found.congr fun q => lookup_table (listed q)).resize (hb.weaken.of_le fun q => bits _ _ (listed q))
  have net : Poly Γ fun i => (K i).shiftedNet := by poly [shiftedNet]
  refine { hK with
    gate := gate.extMono fun i x => by simp [PhaseKit.special]
    adj := .mk (.fst .var) (.mk (.fst (.snd .var)) (.bool_not (.snd (.snd .var))))
    net := net.list_map (.mk .var ?_) }
  refine poly_roughWord (by poly) (by poly)
    (gate.feed (f := fun i => (K i).shiftedGate (p i)) Ctx.Le.refl.ext⁺ .var fun q => ⟨_, q.1.2.2, q.2.2⟩) .var
    (fun q x => (close_shiftedGate (gates q.1) x).mono (half_pow_le (le q.1))) fun q => ?_
  exact (mul_roughBits_le (shiftedNet_short (valid q.1).short _ q.2.2)).trans (half_pow_le_one _)

/-- vMW12 Theorem 4.3, the time, for any net: `polylog (1 / ε)`. The approximations of the gates of `S'` and the
hardcoded data are computed once, before the recursion. -/
theorem poly_compile {U : ∀ i, unitaryGroup (n i) ℂ} (hK : Given Γ K) (ht : PolyU Γ t) (hA : Poly Γ A)
    (valid : ∀ i, (K i).Valid (mat i))
    (gates : ∀ i g, ‖val ((K i).gate g) - mat i g‖ ≤ 2⁻¹ ^ phaseBits (Fintype.card (n i)) (K i).bound (t i))
    (near : ∀ i, ‖val (A i) - U i‖ ≤ 2⁻¹ ^ phaseBits (Fintype.card (n i)) (K i).bound (t i)) :
    Poly Γ fun i => (K i).compile (t i) (A i) := by
  have hn := hK.enum
  have bits : PolyU Γ fun i => inputBits (Fintype.card (n i)) (K i).bound (t i) := by poly
  have shifted i := close_shiftedGate (gates i)
  have shifts : Poly Γ fun i => (K i).shifts := by poly [PhaseKit.shifts]
  have each := hK.shiftedGate bits gates
  obtain ⟨b, hb, each_le⟩ := (Small.mem shifts).image
    (f := fun i => (K i).shiftedGate (inputBits (Fintype.card (n i)) (K i).bound (t i))) each
  have table : Poly Γ fun i => (K i).table (inputBits (Fintype.card (n i)) (K i).bound (t i)) :=
    shifts.list_map (.mk .var each)
  have target := poly_approxShift hn bits (.const 0) hA near
  refine .list_map (table.share fun held => ?_) (by poly [label])
  have given := hK.weaken.special (fun q => valid q.1) (fun _ => roughBits_le_inputBits ..) (fun q => gates q.1)
    (held.resize table.leafCount.weaken) hb.weaken fun q x hx => each_le q.1 _ ⟨x, hx, rfl⟩
  refine (given.frame.mk (given.radius.mk given.net)).share fun parts => ?_
  have kit : Kit.Given _ _ := { given.weaken with
    frame := parts.fst.resize given.frame.leafCount.weaken
    radius := parts.snd.fst.resize given.radius.leafCount.weaken
    net := parts.snd.snd.resize given.net.leafCount.weaken }
  exact Kit.poly_compile kit ht.weaken⁺ target.weaken⁺
    (fun q => (valid q.1.1).special (roughBits_le_inputBits ..) (shifted q.1.1)) (fun q => shifted q.1.1) fun q =>
      close_approxShift (near q.1.1) 0

end PhaseKit

end

/-- The inputs are as promised in Theorem 4.3: within `2⁻ᵖ` of the gates and of `U`. -/
structure Approximates (p : ℕ) (mat : G → unitaryGroup n ℂ) (gate : G → Mat n) (U : unitaryGroup n ℂ) (A : Mat n) :
    Prop where
  gates : ∀ g, ‖val (gate g) - mat g‖ ≤ 2⁻¹ ^ p
  target : ‖val A - U‖ ≤ 2⁻¹ ^ p

/-- CONSISTENCY, for comparison with the text: the four facts that the callers use (`exists_valid`, `length_compile_le`,
`near_compile`, `poly_compile`) make up [vMW12] Theorem 4.3 for `d ≥ 2` with a frame (`Frame.walsh`: all powers of two),
without the bound on space, which no paper uses. `m` is hardcoded; `f(2⁻ᵗ) = 2^(-phaseBits d m t)` depends on it, since
line 9 multiplies `m` gates. -/
theorem solovay_kitaev [Nontrivial n] [Enumeration n] [Enc n] [Enc.Injective n] [Enumeration G] [Enc G]
    [Enc.Injective G] {F : Frame n} (hF : F.Valid) {mat : G → unitaryGroup n ℂ} {adj : G → G}
    (hadj : ∀ g, mat (adj g) = (mat g)⁻¹) (universal : UniversalUpToPhase mat) : ∃ m,
      (∀ t gate U A, Approximates (phaseBits (Fintype.card n) m t) mat gate U A →
        ((PhaseKit.ofWords F Enumeration.list m adj gate).compile t A).length ≤ 9 * (t + 1) ^ 6 * m ∧
        NearUpToPhase (2⁻¹ ^ t) U (wordProd mat ((PhaseKit.ofWords F Enumeration.list m adj gate).compile t A)).1) ∧
      ∀ (Γ : Ctx) (t : Γ.ι → ℕ) (gate : Γ.ι → G → Mat n) (U : Γ.ι → unitaryGroup n ℂ) (A : Γ.ι → Mat n),
        PolyU Γ t → Poly Γ gate → Poly Γ A →
        (∀ i, Approximates (phaseBits (Fintype.card n) m (t i)) mat (gate i) (U i) (A i)) →
        Poly Γ fun i => (PhaseKit.ofWords F Enumeration.list m adj (gate i)).compile (t i) (A i) := by
  obtain ⟨m, valid⟩ := universal.exists_valid hF hadj Enumeration.complete
  refine ⟨m, fun t gate U A input => ⟨?_, ?_⟩, fun Γ t gate U A ht hgate hA input => ?_⟩
  · exact PhaseKit.length_compile_le (valid gate).short
  · exact PhaseKit.near_compile (valid gate) input.gates input.target
  · exact PhaseKit.poly_compile (.ofWords F m adj hgate) ht hA (fun i => valid _) (fun i => (input i).gates)
      fun i => (input i).target

end QL.VMW12
