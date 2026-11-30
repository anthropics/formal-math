/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Texts.Ask
public import QLStatement.P04.Text.Machine
public import QL.P04.Machine.Steps
public import QL.Poly.Given.Held
public import QL.Poly.Tactic.Reuse.Keep
import QL.P04.Machine.Subgradient
import QL.P04.Machine.Rational
import QL.Data.Real.Radical
import QL.P04.Prelim.Lattice
import QL.Algo.Lattice.Rat.Reduce
import QL.LinAlg.Form.Rational
import QL.Analysis.Operator.DetTrace
public import QL.P04.State.State

/-! # Paper 4, Appendix A: the data, the operations and the machines -/

public section

namespace QL.P04

open Matrix Real MeasureTheory ProbabilityTheory Euclid
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal NNReal

/-! ## Appendix A: how the data are written; the parameters and the operations in polynomial time -/

/-- The bound for the bit length of an answer; answers are bits. -/
@[expose] def Par.bd (P : Par) : P.Asked → ℕ := fun _ => 8

section
variable {n : ℕ} {𝕜 : Type} [Enc 𝕜]

instance instEncScale : Enc (Scale 𝕜 n) := ⟨fun x => enc (x.r, x.F, x.out, x.H)⟩
instance : Enc (Cand ℚ n) := ⟨fun x => enc (x.f, x.Q, x.S)⟩

end

/-! ### The conditions that involve roots -/

/-- PAPER. P04, after Proposition A.1: `F² = 9 q² T²/n`. -/
theorem Par.F_sq (P : Par) : P.F ^ 2 = 9 * P.q ^ 2 * P.T ^ 2 / P.n := by
  rw [F, div_pow, sq_sqrt P.n.cast_nonneg]
  ring

/-- `√y < 2^a c` if and only if `y² < 2^(4a) c⁴`. -/
private theorem sqrt_lt_iff_pow_four {y a c : ℝ} (hc : 0 ≤ c) : √y < 2 ^ a * c ↔ √y ^ 4 < 2 ^ (4 * a) * c ^ 4 := by
  rw [← pow_lt_pow_iff_left₀ (sqrt_nonneg y) (by positivity) four_ne_zero, mul_pow, ← rpow_natCast (2 ^ a),
    ← rpow_mul zero_le_two, mul_comm a, Nat.cast_ofNat]

/-- PAPER. P04 Appendix A.3: the conditions that involve roots, for `β = √y`, in step 1 and step 2 of Algorithm 5.5, in
the first steps of Algorithms 6.2 and 7.14, and the condition `nd(Λ_l) ≤ γ`. -/
theorem Par.root_conditions (P : Par) :
    (∀ y, P.F ≤ √y ↔ P.F ^ 2 ≤ √y ^ 2) ∧
    (∀ l y, √y < P.low l ↔ √y ^ 4 < 2 ^ (-(P.n : ℝ) - 4) * (P.e l * P.γ) ^ 4) ∧
    (∀ y, √y < 2 ^ (-(P.n : ℝ) / 4) * P.γ ↔ √y ^ 4 < 2 ^ (-(P.n : ℝ)) * P.γ ^ 4) ∧
    ∀ (B : Matrix (Fin P.n) (Fin P.n) ℝ) (s : State ℝ P.n), s.Pre B →
      (s.ndl B ≤ P.γ ↔ (s.gram B).det ≤ P.γ ^ (2 * s.f)) := by
  refine ⟨fun y => (sq_le_sq₀ F_pos.le (sqrt_nonneg y)).symm, fun l y => ?_, fun y => ?_, fun B s hp => ?_⟩
  · rw [low, mul_assoc, sqrt_lt_iff_pow_four (by positivity)]
    ring_nf
  · rw [sqrt_lt_iff_pow_four P.γ.cast_nonneg]
    ring_nf
  · have : Nonempty (Fin s.f) := ⟨⟨0, hp.f_pos.1⟩⟩
    rw [← ndG_pow hp.posDef_gram, Fintype.card_fin, State.ndl,
      pow_le_pow_iff_left₀ (ndG_pos hp.posDef_gram).le P.γ.cast_nonneg (by have := hp.f_pos.1; omega)]

private theorem sqrt_pow_four (y : ℚ) : √(y : ℝ) ^ 4 = (max y 0 ^ 2 : ℚ) := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt']
  simp

namespace Par

variable (P : Par) {y : ℚ}

private theorem F_le_sqrt_iff : P.F ≤ √y ↔ 9 * P.q ^ 2 * P.T ^ 2 / P.n ≤ y := by
  have pos : (0 : ℝ) < 9 * P.q ^ 2 * P.T ^ 2 / P.n := by positivity
  rw [P.root_conditions.1, F_sq, sq_sqrt', le_max_iff, or_iff_left pos.not_ge, ← Rat.cast_le (K := ℝ)]
  simp

private theorem sqrt_lt_low_iff {l : ℕ} : √y < P.low l ↔ max y 0 ^ 2 < (P.e l * P.γ) ^ 4 / 2 ^ (P.n + 4) := by
  obtain ⟨-, low, -⟩ := P.root_conditions
  rw [low, sqrt_pow_four, ← neg_add', rpow_neg zero_le_two, ← div_eq_inv_mul]
  norm_cast

private theorem sqrt_lt_start_iff : √y < 2 ^ (-(P.n : ℝ) / 4) * P.γ ↔ max y 0 ^ 2 < P.γ ^ 4 / 2 ^ P.n := by
  obtain ⟨-, -, start, -⟩ := P.root_conditions
  rw [start, sqrt_pow_four, rpow_neg zero_le_two, ← div_eq_inv_mul, ← Rat.cast_lt (K := ℝ)]
  simp

end Par

/-! ### The numbers `g` and `M` -/

/-- `2 ^ lgUp x` is the least power of 2 with a property `p` that is equivalent to being at least `x`. -/
private theorem isLeast_pow_lgUp {x : ℝ} {p : ℕ → Prop} (hp : ∀ j : ℕ, p (2 ^ j) ↔ x ≤ 2 ^ j) :
    IsLeast {y : ℕ | (∃ j, y = 2 ^ j) ∧ p y} (2 ^ lgUp x) := by
  rw [lgUp_eq]
  refine ⟨⟨⟨_, rfl⟩, (hp _).2 (le_two_pow_ceilLog x)⟩, ?_⟩
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact Nat.pow_le_pow_right two_pos (ceilLog_le_iff.2 ((hp j).1 hj))

/-- The least power of 2 with the property `p` is `2^c`, if `p (2^j)` means `c ≤ j`. -/
private theorem eq_two_pow {p : ℕ → Prop} {y c : ℕ} (least : IsLeast {y : ℕ | (∃ j, y = 2 ^ j) ∧ p y} y)
    (hp : ∀ j, p (2 ^ j) ↔ c ≤ j) : y = 2 ^ c := by
  refine least.unique ⟨⟨⟨c, rfl⟩, (hp c).2 le_rfl⟩, ?_⟩
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact Nat.pow_le_pow_right two_pos ((hp j).1 hj)

namespace Par

variable (P : Par)

/-- PAPER. P04, after Proposition A.1: `g` is the least power of 2 with `g^(2k) α̂² n ≥ (8 T s)²`. -/
theorem isLeast_g :
    IsLeast {g : ℕ | (∃ j, g = 2 ^ j) ∧ (8 * P.T * P.s : ℚ) ^ 2 ≤ g ^ (2 * P.k) * P.ah ^ 2 * P.n} P.g := by
  refine isLeast_pow_lgUp fun j => ?_
  rw [one_div, rpow_inv_le_iff_of_pos (by positivity) (by positivity) k_pos, rpow_natCast, div_le_iff₀ (by positivity),
    ← sq_le_sq₀ (a := (8 * P.T * P.s : ℝ)) (by positivity) (by positivity), mul_pow _ (_ * √_), mul_pow _ √_,
    sq_sqrt n_pos.le, ← pow_mul, mul_comm P.k, ← mul_assoc, ← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

/-- PAPER. P04, after Proposition A.1: `M` is the least power of 2 with `4^M ≥ (16/α²)^(C₁ n k)`. -/
theorem isLeast_M : IsLeast {M : ℕ | (∃ j, M = 2 ^ j) ∧ (16 / P.α ^ 2) ^ (C₁ * P.n * P.k) ≤ 4 ^ M} P.M := by
  refine isLeast_pow_lgUp fun j => ?_
  have squares : (16 / P.α ^ 2) ^ (C₁ * P.n * P.k) = ((4 / P.α) ^ (C₁ * P.n * P.k)) ^ 2 := by
    rw [pow_right_comm, div_pow 4 _ 2]
    norm_num
  rw [squares, show (4 : ℝ) ^ 2 ^ j = (2 ^ 2 ^ j) ^ 2 by rw [pow_right_comm]; norm_num,
    sq_le_sq₀ (by positivity) (by positivity), ← rpow_natCast 2, ← logb_le_iff_le_rpow one_lt_two (by positivity),
    logb_pow]
  push_cast
  rfl

private theorem g_eq : P.g = 2 ^ Nat.clog (4 ^ P.k) ⌈((8 * P.T * P.s) ^ 2 / (P.ah ^ 2 * P.n) : ℚ)⌉₊ := by
  refine eq_two_pow P.isLeast_g fun j => ?_
  have n_pos : (0 : ℚ) < P.n := mod_cast two_pos.trans_le P.two_le_n
  have power : ((4 ^ P.k) ^ j : ℚ) = (2 ^ j) ^ (2 * P.k) := by
    rw [pow_right_comm 2, pow_mul]
    norm_num
  rw [Nat.clog_le_iff_le_pow (Nat.one_lt_pow (NeZero.ne _) (by norm_num)), Nat.ceil_le,
    div_le_iff₀ (by positivity [P.ah_pos]), ← mul_assoc]
  push_cast
  rw [power]

private theorem M_eq {a : ℚ} (sq : (a : ℝ) = P.α ^ 2) :
    P.M = 2 ^ Nat.clog 2 (Nat.clog 4 ⌈((16 / a) ^ (C₁ * P.n * P.k) : ℚ)⌉₊) := by
  refine eq_two_pow P.isLeast_M fun j => ?_
  rw [Nat.clog_le_iff_le_pow one_lt_two, Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le, ← Rat.cast_le (K := ℝ),
    ← sq]
  push_cast
  rfl

end Par

/-- The numbers that the distinguisher reads are given, `α` by `a = α²`. -/
structure Given (Γ : Ctx) (P : Γ.ι → Par) (a : Γ.ι → ℚ) : Prop where
  k : PolyU Γ fun i => (P i).k
  m : PolyU Γ fun i => (P i).m
  p : PolyU Γ fun i => (P i).p
  n : PolyU Γ fun i => (P i).n
  q : Poly Γ fun i => (P i).q
  sqr : Poly Γ a
  sq : ∀ i, (a i : ℝ) = (P i).α ^ 2
  rs : PolyU Γ fun i => (P i).rs

local_rules [le, weaken] Given

/-- So are the other numbers of the text after Proposition A.1; time is polynomial in `1/ε = 2^lg` and `m_*` too. The
numbers `h` and `W` are read in Section 7 only. -/
structure Told (Γ : Ctx) (P : Γ.ι → Par) (a : Γ.ι → ℚ) : Prop extends Given Γ P a where
  lg : PolyU Γ fun i => (P i).lg
  inv : PolyU Γ fun i => 2 ^ (P i).lg
  ms : PolyU Γ fun i => (P i).ms
  M : PolyU Γ fun i => (P i).M
  hh : PolyU Γ fun i => (P i).h
  W : PolyU Γ fun i => (P i).W
  T : PolyU Γ fun i => (P i).T
  s : PolyU Γ fun i => (P i).s
  ah : Poly Γ fun i => (P i).ah
  g : Poly Γ fun i => (P i).g

section
variable {Γ : Ctx} {P : Γ.ι → Par} {a : Γ.ι → ℚ}

/-! ### The parameters (text after Proposition A.1) -/

theorem Given.cs (h : Given Γ P a) : PolyU Γ fun i => (P i).cs := by poly [Par.cs]

private theorem polyU_pow_lgUp {x : Γ.ι → ℝ} (h : PolyU Γ fun i => ⌈x i⌉₊) : PolyU Γ fun i => 2 ^ lgUp (x i) :=
  (PolyU.pow_clog (.un_const 2) h).congr fun _ => by simp only [lgUp_eq, ceilLog_eq]

private theorem polyU_ceil_logb {x : Γ.ι → ℝ} (h : PolyRad Γ x) (pos : ∀ i, 0 < x i) :
    PolyU Γ fun i => ⌈logb 2 (x i)⌉₊ :=
  ((Poly.const 2).un_clog h.natCeil).congr fun i =>
    congrArg _ ((ceilLog_eq _).symm.trans (ceilLog_eq_ceil_logb (pos i)))

private theorem polyRad_α (ha : Poly Γ a) (sq : ∀ i, (a i : ℝ) = (P i).α ^ 2) : PolyRad Γ fun i => (P i).α :=
  .of_sq ha (fun i => (P i).α_pos.le) fun i => (sq i).symm

section
variable (hk : PolyU Γ fun i => (P i).k) (hn : PolyU Γ fun i => (P i).n) (ha : Poly Γ a)
  (sq : ∀ i, (a i : ℝ) = (P i).α ^ 2)
include hk hn ha sq

/-- `M` is found as the least power of 2 with `4^M ≥ (16/α²)^(C₁ n k)`. -/
theorem polyU_M : PolyU Γ fun i => (P i).M := by
  have bound : Poly Γ fun i => ⌈((16 / a i) ^ (C₁ * (P i).n * (P i).k) : ℚ)⌉₊ := by poly
  exact (PolyU.pow_clog (.un_const 2) ((Poly.const 4).un_clog bound)).congr fun i => by
    simp only [(P i).M_eq (sq i)]

theorem polyU_h : PolyU Γ fun i => (P i).h :=
  polyU_ceil_logb (by poly [polyRad_α])
    fun i => by positivity [(P i).α_pos, Par.n_pos (P := P i), Par.k_pos (P := P i)]

end

theorem polyU_W (hh : PolyU Γ fun i => (P i).h) : PolyU Γ fun i => (P i).W :=
  PolyU.pow_clog (.un_const 2) ((Poly.un_const C₂).un_mul (hh.un_pow 12))

namespace Given

variable (h : Given Γ P a)
include h

private theorem T (inv : PolyU Γ fun i => 2 ^ (P i).lg) (ms : PolyU Γ fun i => (P i).ms)
    (sharp : Poly Γ fun i => (P i).sharp) : PolyU Γ fun i => (P i).T := by
  have log : PolyU Γ fun i => Nat.clog 2 (8 * (P i).ms * 2 ^ (P i).lg) :=
    (Poly.const 2).un_clog (((Poly.const 8).nat_mul ms.toPoly).nat_mul inv.toPoly)
  have root : PolyU Γ fun i => ⌈√(Nat.clog 2 (8 * (P i).ms * 2 ^ (P i).lg))⌉₊ :=
    .of_le (PolyRad.natCast log.toPoly).sqrt.natCeil log fun i => Nat.ceil_le.2 (sqrt_natCast_le _)
  have log_n : PolyU Γ fun i => Nat.clog 2 (P i).n := (Poly.const 2).un_clog h.n.toPoly
  have plain : PolyU Γ fun i => 20 * (Nat.clog 2 (P i).n + 1) :=
    (Poly.un_const 20).un_mul (log_n.un_add (Poly.un_const 1))
  have sharper : Poly Γ fun i => ⌈√((200 * (Nat.clog 2 (P i).n + 1) : ℕ) : ℝ)⌉₊ :=
    (PolyRad.natCast ((Poly.un_const 200).un_mul (log_n.un_add (Poly.un_const 1))).toPoly).sqrt.natCeil
  have lead : PolyU Γ fun i => (P i).lead :=
    .of_le (.ite sharp.eq_true sharper.weakenSub plain.toPoly.weakenSub) plain fun _ => Par.lead_le.2
  refine polyU_pow_lgUp ((root.un_add lead).congr fun i => ?_)
  simp only [← Nat.ceil_add_natCast (sqrt_nonneg _), Par.T₁, add_comm]

private theorem s : PolyU Γ fun i => (P i).s := by
  have root : PolyRad Γ fun i => 3 * √((P i).k * (P i).n) :=
    PolyRad.ofNat.mul ((PolyRad.natCast h.k.toPoly).mul (.natCast h.n.toPoly)).sqrt
  refine polyU_pow_lgUp (.of_le root.natCeil ((Poly.un_const 3).un_mul (h.k.un_mul h.n)) fun i => Nat.ceil_le.2 ?_)
  grw [← Nat.cast_mul, sqrt_natCast_le, Nat.cast_mul 3, Nat.cast_ofNat]

private theorem ah : Poly Γ fun i => (P i).ah := by
  have log : PolyU Γ fun i => Nat.clog 2 ⌈(P i).α⁻¹⌉₊ := by poly [polyRad_α]
  refine ((Poly.const 2).rat_pow log).rat_inv.congr fun i => ?_
  simp [Par.ah, powBelow, Int.log_of_right_le_one _ (P i).α_lt.le]

/-- `g` is found as the least power of 2 with `g^(2k) α̂² n ≥ (8 T s)²`. -/
private theorem g (T : PolyU Γ fun i => (P i).T) (s : PolyU Γ fun i => (P i).s) (ah : Poly Γ fun i => (P i).ah) :
    Poly Γ fun i => (P i).g := by
  have bound : Poly Γ fun i => ⌈((8 * (P i).T * (P i).s) ^ 2 / ((P i).ah ^ 2 * (P i).n) : ℚ)⌉₊ := by poly
  exact ((Poly.const 2).nat_pow (((Poly.const 4).nat_pow h.k).un_clog bound)).congr fun i => (P i).g_eq.symm

/-- The numbers `1/ε`, `m_*`, `T`, `s`, `α̂` and `g` are computed once. -/
theorem prepared (lg : PolyU Γ fun i => (P i).lg) (inv : PolyU Γ fun i => 2 ^ (P i).lg)
    (ms : PolyU Γ fun i => (P i).ms) (sharp : Poly Γ fun i => (P i).sharp) (M : PolyU Γ fun i => (P i).M)
    (hh : PolyU Γ fun i => (P i).h) (W : PolyU Γ fun i => (P i).W) : Γ.After fun w => Told (Γ.on w) P a := by
  refine .next (inv.mk ms) fun u down₁ sizes => ?_
  have h := h.le down₁
  refine .next ((h.T sizes.fst sizes.snd (sharp.le down₁)).mk (h.s.mk h.ah)) fun v down₂ widths => ?_
  have h := h.le down₂
  refine .next (h.g widths.fst widths.snd.fst widths.snd.snd) fun w down₃ g => .now ?_
  have sizes := sizes.le (down₃.trans down₂)
  have widths := widths.le down₃
  have down := down₃.trans (down₂.trans down₁)
  exact ⟨h.le down₃, lg.le down, sizes.fst, sizes.snd, M.le down, hh.le down, W.le down, widths.fst,
    widths.snd.fst, widths.snd.snd, g⟩

end Given

/-! ### The parts of the data -/

section
variable {n : Γ.ι → ℕ} {s : ∀ i, State ℚ (n i)} {x : ∀ i, Scale ℚ (n i)}

theorem polyU_f (hs : Poly Γ s) : PolyU Γ fun i => (s i).f := by poly

theorem polyU_r (hs : Poly Γ s) : PolyU Γ fun i => (s i).r := by poly

theorem polyU_scale (hx : Poly Γ x) : PolyU Γ fun i => (x i).r := by poly

private theorem poly_H (hs : Poly Γ s) : Poly Γ fun i => (s i).H := by poly

@[poly] theorem poly_N (hs : Poly Γ s) : Poly Γ fun i => (s i).N := by
  have inverse : Poly Γ fun i => (s i).H⁻¹ := (poly_H hs).matrix_inv
  have block : Poly Γ fun i => (s i).H⁻¹.submatrix Sum.inl Sum.inl := by poly
  exact block.matrix_inv

derive_poly State.fam [Fam.cons]

@[poly] theorem poly_raised {Δ : ∀ i, Matrix (Fin (s i).f) (Fin (s i).f) ℚ} (hs : Poly Γ s) (hΔ : Poly Γ Δ) :
    Poly Γ fun i => (s i).raised (Δ i) := by
  poly [State.raised]

derive_poly State.noise given (𝕜 := ℚ)

@[poly] theorem poly_rebase {T : ∀ i, Matrix (Fin (s i).f) (Fin (s i).f) ℤ} (hs : Poly Γ s) (hT : Poly Γ T) :
    Poly Γ fun i => (s i).rebase (T i) := by
  have hf := polyU_f hs
  have hr := polyU_r hs
  have hu : Poly Γ fun i => (s i).u := by poly
  have basis : Poly Γ fun i => T i * Matrix.of (s i).u :=
    .lam (f := fun i j => T i j ᵥ* Matrix.of (s i).u) (.fin hf)
      (.vecMul (.const 1) (Poly.enum_of_fun (hu.weaken.app .var)) (hT.weaken.matrix_app .var) hu.weaken)
  poly [State.rebase]

theorem poly_restrict {j : Γ.ι → ℕ} (hs : Poly Γ s) (hj : Poly Γ j) (h : ∀ i, j i ≤ (s i).f) :
    Poly Γ fun i => (s i).restrict (h i) := by poly [State.restrict]

end

theorem polyU_cand {c : ∀ i, Cand ℚ (P i).n} (hc : Poly Γ c) : PolyU Γ fun i => (c i).f := by
  have rows : PBd Γ fun i => Fintype.card (Fin (P i).n × Fin (c i).f) := by poly
  refine .of_bd (by poly) (rows.of_le fun i => ?_)
  simpa using Nat.le_mul_of_pos_left _ (two_pos.trans_le (P i).two_le_n)

namespace Told

local_rules [le, weaken] Told

variable (h : Told Γ P a)
include h

theorem R : PolyU Γ fun i => (P i).R := by poly [Par.R]
theorem eps : Poly Γ fun i => (P i).eps := h.inv.toPoly.rat_natCast.rat_inv.congr fun _ => by simp [Par.eps]
theorem κ : Poly Γ fun i => (P i).κ := by poly [s, Par.κ]
theorem γ : Poly Γ fun i => (P i).γ := by poly [s, g, T, Par.γ]

theorem e {l : Γ.ι → ℕ} (hl : Poly Γ l) : Poly Γ fun i => (P i).e (l i) := by
  have top : Poly Γ fun i => (P i).ah * (P i).q / (P i).s :=
    (h.ah.rat_mul h.q.rat_natCast).rat_div h.s.toPoly.rat_natCast
  have divisor : Poly Γ fun i => (8 * (P i).T * (P i).s : ℚ) :=
    ((Poly.const 8).rat_mul h.T.toPoly.rat_natCast).rat_mul h.s.toPoly.rat_natCast
  exact .ite' (h.k.toPoly.nat_le hl) top
    ((top.rat_div divisor).rat_mul (h.g.rat_natCast.rat_pow (Poly.un_sub_nat (Poly.un_sub_nat h.k (.const 1)) hl)))

theorem σ {l : Γ.ι → ℕ} (hl : Poly Γ l) : Poly Γ fun i => (P i).σ (l i) := by poly [s, e, Par.σ]
theorem θf {l : Γ.ι → ℕ} (hl : Poly Γ l) : Poly Γ fun i => (P i).θf (l i) := by poly [Poly.un_sub_nat, M, Par.θf]
theorem θc {l : Γ.ι → ℕ} (hl : Poly Γ l) : Poly Γ fun i => (P i).θc (l i) := by poly [Poly.un_sub_nat, W, Par.θc]
theorem η {l : Γ.ι → ℕ} (hl : Poly Γ l) : Poly Γ fun i => (P i).η (l i) := by poly [θc, Par.η]

theorem largeRank : Poly Γ fun i => (P i).LargeRank := by
  have test : Poly Γ fun i => ((P i).ms / (P i).eps) ^ C₁ ≤ 2 ^ (P i).n :=
    ((h.ms.toPoly.rat_natCast.rat_div h.eps).rat_pow (Poly.un_const C₁)).rat_le ((Poly.const 2).rat_pow h.n)
  refine test.congr_iff fun i => ?_
  have pos : (0 : ℝ) < (P i).ms / (P i).eps := by positivity [Par.eps_pos (P := P i), Par.ms_pos (P := P i)]
  rw [Par.LargeRank, ← logb_pow, logb_le_iff_le_two_pow (pow_pos pos _)]
  norm_cast

/-! ### The operations (Appendix A.2) and the conditions (Appendix A.3) -/

variable {s : ∀ i, State ℚ (P i).n} {B : ∀ i, Matrix (Fin (P i).n) (Fin (P i).n) ℚ}
  {x : ∀ i, Matrix (Fin (P i).n) (Fin (s i).f) ℚ}

theorem top : Poly Γ fun i => (State.top (P i) : State ℚ (P i).n) := by
  poly [State.top, h.k, h.n, h.e h.k.toPoly]
  all_goals exact Poly.nil (α := fun _ => Unit)

theorem ext₀ (hs : Poly Γ s) (hx : Poly Γ x) : Poly Γ fun i => (s i).ext₀ (x i) := by
  have hl : Poly Γ fun i => (s i).l - 1 := by poly
  have he := h.e hl
  have hσ := h.σ hl
  have enum := (PolyEnum.fin h.n).sum (poly_H hs).enum_of_matrix
  have formed : Poly Γ fun i => shear ((s i).hat (x i)) := by
    simp only [State.hat, shear, Rat.cast_id]
    poly
  simp only [State.ext₀, Rat.cast_id]
  poly [h.n]

theorem ext (hB : Poly Γ B) (hs : Poly Γ s) (standard : Poly Γ fun i => (s i).ext₀ (x i)) :
    Poly Γ fun i => (s i).ext (B i) (x i) := by
  have enum := (poly_H hs).enum_of_matrix
  poly [State.ext, h.n]

/-- A descent raises diagonal block `l` and adjoins the new blocks (Appendix A.2, Operations). -/
theorem descend (hB : Poly Γ B) (hs : Poly Γ s) (hx : Poly Γ x) : Poly Γ fun i => (s i).descend (B i) (x i) := by
  have hf := polyU_f hs
  have hr := polyU_r hs
  have width : Poly Γ fun i => (P i).e ((s i).l - 1) := h.e (by poly)
  have cross : Poly Γ fun i => fromCols (((P i).e ((s i).l - 1) / (P i).s : ℚ) • (B i * x i * (s i).Sᵀ))
      (0 : Matrix (Fin (P i).n) (Fin (s i).r) ℚ) := by poly [h.n, h.s]
  have blocks : Poly Γ fun i => (s i).ext (B i) (x i) := by
    -- the product form of `H[x]` gives the bound for the size only; the blocks are what is computed
    refine Poly.resize ?_ (h.ext hB hs (h.ext₀ hs hx)).leafCount
    simp only [State.ext_eq, Rat.cast_id]
    poly [h.n, h.κ]
  poly [State.descend, Fam.comap, h.n, State.fam.poly hs]

theorem cut {f : Γ.ι → ℕ} {βsq : ∀ i, Fin (f i) → ℚ} (hβ : Poly Γ βsq) : PolyU Γ fun i => (P i).cut (βsq i) := by
  have bound : Poly Γ fun i => (9 * (P i).q ^ 2 * (P i).T ^ 2 / (P i).n : ℚ) := by poly [T]
  have enum := hβ.enum_of_fun
  have ex (i) : ∃ j : ℕ, ∀ l : Fin (f i), j ≤ l → (P i).F ≤ √(βsq i l) := ⟨f i, fun l h => absurd l.2 h.not_gt⟩
  have find_eq (i) : Nat.find (ex i) = (P i).cut (βsq i) :=
    le_antisymm (Nat.find_min' _ (Nat.sInf_mem (ex i))) (Nat.sInf_le (Nat.find_spec (ex i)))
  have test : Poly (Γ.all fun i => Fin (f i)) fun p => (P p.1).F ≤ √(βsq p.1 p.2.1) :=
    (bound.weaken.rat_le (by poly)).congr_iff fun p => (P p.1).F_le_sqrt_iff.symm
  refine (Poly.un_natFind (h := ex) (enum.un.bd.of_le fun i => (find_eq i).trans_le ((P i).cut_le _)) ?_).congr
    fun i => congrArg _ (find_eq i)
  poly

private theorem all_large {y : ∀ i, Fin (P i).n → ℚ} {c : Γ.ι → ℚ} (hy : Poly Γ y) (hc : Poly Γ c) :
    Poly Γ fun i => ∀ j, ¬max (y i j) 0 ^ 2 < c i := by poly [h.n]

theorem long (hB : Poly Γ B) (hu : ∀ i, IsUnit (B i).det) : Poly Γ fun i => (P i).Long (re (B i)) := by
  have gram : Poly Γ fun i => B i * (B i)ᵀ := by poly [h.n]
  have pos (i) : (re (B i * (B i)ᵀ)).PosDef :=
    re_mul_transpose (B i) (B i) ▸ posDef_mul_transpose (isUnit_det_re (hu i))
  have bound : Poly Γ fun i => ((P i).γ ^ 4 / 2 ^ (P i).n : ℚ) := by poly [γ]
  have ne (i j) : gsSq (B i * (B i)ᵀ) j ≠ 0 := (gsSq_pos (Matrix.posDef_map_ratCast_iff.1 (pos i)) j).ne'
  have norms : Poly Γ fun i => gsSq (B i * (B i)ᵀ) := gram.gsSq_fun ne
  exact (h.all_large norms bound).congr fun i => by
    simp only [Par.Long, ← re_mul_transpose, gsSq_re, ← Par.sqrt_lt_start_iff, not_lt]

omit h in
theorem lowTest {l : Γ.ι → ℕ} {y : Γ.ι → ℚ}
    (bound : Poly Γ fun i => (((P i).e (l i) * (P i).γ) ^ 4 / 2 ^ ((P i).n + 4) : ℚ)) (hy : Poly Γ y) :
    Poly Γ fun i => √(y i : ℝ) < (P i).low (l i) :=
  Poly.congr_iff (R := fun i => max (y i) 0 ^ 2 < _) (Poly.rat_lt (by poly) bound) fun i => (P i).sqrt_lt_low_iff.symm

theorem ndlTest (hB : Poly Γ B) (hs : Poly Γ s) (hv : ∀ i, (s i).real.Pre (re (B i))) :
    Poly Γ fun i => (s i).real.ndl (re (B i)) ≤ (P i).γ := by
  have hf := polyU_f hs
  let G (i) : Matrix (Fin (s i).f) (Fin (s i).f) ℚ := if (s i).l = (P i).k then .of fun _ _ => 1 else
    (Matrix.of (s i).u).map (Int.cast : ℤ → ℚ) * B i * ((Matrix.of (s i).u).map (Int.cast : ℤ → ℚ) * B i)ᵀ
  have hG : Poly Γ fun i => (G i).det := by
    have rows : Poly Γ fun i => (Matrix.of (s i).u).map (Int.cast : ℤ → ℚ) * B i := by poly
    have gram := Poly.mul_transpose (.const 1) rows
    simp only [G]
    poly
  have gram_eq (i) : (s i).real.gram (re (B i)) = re (G i) := by
    ext a b
    simp only [G, State.gram, Fam.gram, State.fam, Fam.cons, toBlocks₁₁, of_apply, Sum.elim_inl, ite_true]
    by_cases top : (s i).l = (P i).k <;> simp [top, re, Matrix.mul_apply, vecMul, dotProduct, mul_comm]
  have det_eq (i) : ((G i).det : ℝ) = ((s i).real.gram (re (B i))).det :=
    gram_eq i ▸ RingHom.map_det (algebraMap ℚ ℝ) _
  have test : Poly Γ fun i => (G i).det ≤ (P i).γ ^ (2 * (s i).f) := by poly [γ]
  refine test.congr_iff fun i => ?_
  obtain ⟨-, -, -, ndl_le⟩ := (P i).root_conditions
  rw [ndl_le _ _ (hv i), ← det_eq]
  norm_cast

theorem goodV {c : ∀ i, Cand ℚ (P i).n} {v : ∀ i, Matrix (Fin (P i).n) (Fin (c i).f) ℚ} (hc : Poly Γ c)
    (hv : Poly Γ v) : Poly Γ fun i => GoodV (P i).h (re (c i).Q) (re (c i).S) (re (v i)) := by
  have total : Poly Γ fun i => (c i).S.trace := by poly [h.n, polyU_cand hc]
  have test : Poly Γ fun i => 1 / 2 * (c i).S.trace ≤ vec (v i) ⬝ᵥ vec (v i) ∧
      quad (c i).Q (vec (v i)) ≤ 24 * (c i).S.trace ∧
      (((40 * (c i).f * (P i).h : ℚ) • (1 : Matrix _ _ ℚ) - (v i)ᵀ * v i).map (Rat.cast : ℚ → ℝ)).PosSemidef := by
    poly [vec, quad, h.n, polyU_cand hc, h.hh]
  refine test.congr_iff fun i => ?_
  rw [GoodV, GoodBy, ← le_sqrt (norm_nonneg _) (by positivity), ← transpose_mul_le_iff (sqrt_nonneg _),
    sq_sqrt (by positivity), le_iff, ← Rat.cast_le (K := ℝ), ← Rat.cast_le (K := ℝ)]
  refine and_congr ?_ (and_congr ?_ (iff_of_eq (congrArg _ ?_)))
  · simp [re, frobIp, vec, dotProduct, trace]
  · simp [re, quad_apply, vec, dotProduct, mulVec, trace]
  · ext a b
    simp [re, Matrix.mul_apply, one_apply, apply_ite]

end Told

end

/-! ### Appendices A.2 and A.3: the choices of the machines -/

section
@[instance_reducible] instance : InterfaceCode (redSig ℚ) := ⟨enc, fun x =>
    inferInstanceAs (Enc (Matrix (Fin x.1) (Fin x.1) ℤ))⟩
@[instance_reducible] instance : InterfaceCode (rootSig ℚ) := ⟨enc, fun x =>
    inferInstanceAs (Enc (Matrix (Fin x.1) (Fin x.1) ℚ))⟩
@[instance_reducible] instance : InterfaceCode (flatSig ℚ) := ⟨enc, fun x => inferInstanceAs (Enc (Fin x.1 → ℚ))⟩
@[instance_reducible] instance {n : ℕ} : InterfaceCode (dichSig ℚ n) :=
  ⟨enc, fun x => inferInstanceAs (Enc (Matrix (Fin x.1) (Fin x.1) ℚ ⊕ Op n x.1 ℚ))⟩
@[instance_reducible] instance {n : ℕ} : InterfaceCode (dualSig ℚ n) :=
  ⟨enc, fun _ => inferInstanceAs (Enc (Option (Matrix (Fin n) (Fin n) ℚ)))⟩
@[instance_reducible] instance {n : ℕ} : InterfaceCode (scaleSig ℚ n) := ⟨enc, fun _ => inferInstanceAs (Enc ℚ)⟩
@[instance_reducible] instance : InterfaceCode placeSig := ⟨enc, fun _ => inferInstanceAs (Enc ℕ)⟩

variable (P : Par) (ν : ℕ)

/-- `Fit` for `K = 1/ε ≤ n_*`: the operator `Q` is positive semidefinite, its trace is at most `K^9`, and the
precision `ν` is large. -/
abbrev Par.Modest {f : ℕ} (Q : Op P.n f ℚ) : Prop := Fit P.h ν (2 ^ P.lg) Q

/-- The queries for which the precision `ν` suffices. The cases, here and below, in the order of `pickSig`: reduced
basis, approximate square root, vector `z`, dichotomy, case (Dual), number `c` in `x = c v`, place in a list. -/
@[expose] def Par.Fits : (pickSig ℚ P.n).Query → Prop
  | .inl x => (re x.2).PosDef
  | .inr (.inl x) => ∃ y : ℕ, (1 / 2 ^ y : ℝ) • 1 ≤ re x.2 ∧ y + x.1 + 10 ≤ ν
  | .inr (.inr (.inl x)) => Indefinite P.n P.h ν (2 ^ P.lg) x.2.1 x.2.2
  | .inr (.inr (.inr (.inl x))) => P.Modest ν x.2
  | .inr (.inr (.inr (.inr (.inl x)))) => P.Modest ν x.2.1 ∧ Dual P.h (re x.2.1) (re x.2.2)
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => Prec P.n P.h ν (2 ^ P.lg) ∧ ∃ Q S : Op P.n x.1 ℝ,
      Dims P.n x.1 P.h ∧ Q.PosSemidef ∧ Primal P.h Q S ∧ GoodV P.h Q S (re x.2)
  | .inr (.inr (.inr (.inr (.inr (.inr _))))) => True

/-- The choices of the machines. -/
@[expose] def ratChoices : Choices ℚ P.n := fun q a => P.Fits ν q ∧ (pickHat P ν q).Out ⊤ a

/-- What holds of every matrix `v` that the machine draws. -/
@[expose] def drawAns (ν n : ℕ) :
    AllowedAnswers (drawSig ℚ n) := fun _ v => MDen (2 ^ (2 * (ν / 4))) v ∧ ∀ i j, |v i j| ≤ 2 ^ ν

variable {P ν} {f : ℕ}

theorem pickHat_event : ∀ q, (pickHat P ν q).Event
  | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _))) | .inr (.inr (.inr (.inr (.inl _))))
  | .inr (.inr (.inr (.inr (.inr (.inl _))))) | .inr (.inr (.inr (.inr (.inr (.inr _))))) => trivial

theorem root_rat (N : Matrix (Fin f) (Fin f) ℚ) :
    (pickRoot N).Sure (ratChoices P ν) fun S => IsRoot (re N) (re S) ∧ MDen (2 ^ ν) S :=
  fun _ ⟨⟨_, lower, le⟩, _, _, o⟩ => chooseRoot_sure lower le _ o

theorem entry_le {ι κ : Type} [Fintype κ] {A : Matrix ι κ ℚ} {y : ℕ} {i} (h : (re A * (re A)ᵀ) i i ≤ 2 ^ y) (j) :
    |A i j| ≤ 2 ^ y := by
  have : (A i j : ℝ) ^ 2 ≤ 2 ^ y := le_trans (by
    simpa [mul_apply, re, sq] using Finset.single_le_sum (f := fun j => (A i j : ℝ) * A i j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)) h
  exact_mod_cast abs_le_of_sq this

/-- The entries of a square root are at most `2^b` in absolute value, for the bit length `b` of the matrix. -/
private theorem IsRoot.abs_le {N S : Matrix (Fin f) (Fin f) ℚ} (h : IsRoot (re N) (re S)) (a b) :
    |S a b| ≤ 2 ^ leafCount N :=
  have diag_le : N a a ≤ 2 ^ leafCount N := (le_abs_self _).trans ((Ht.of_leafCount N).abs_le a a)
  entry_le ((diag_mono h.2 a).trans (by rw [re_apply]; exact_mod_cast diag_le)) b

theorem flat_rat (Θ : Matrix (Fin f) (Fin f) ℚ) (τ : ℚ) : (pickFlat Θ τ).Sure (ratChoices P ν) (IsFlat ν Θ τ) :=
  fun _ ⟨fit, o⟩ => chooseFlat_sure fit _ o

theorem scale_rat (v : Matrix (Fin P.n) (Fin f) ℚ) : (pickScale v).Sure (ratChoices P ν) fun c =>
    ((P.s : ℝ) / 9 ≤ ‖re (c • v)‖ ∧ ‖re (c • v)‖ ≤ P.s / 8) ∧ ∃ z : ℤ, c = z / 2 ^ (ν / 4) :=
  fun _ ⟨⟨hp, _, _, hd, hQ, hS, hv⟩, o⟩ => chooseScale_sure hp hd Par.s_pos hQ hS hv _ o

theorem ratChoices_fine : (ratChoices P ν).Fine where
  red G hG := by
    rintro _ ⟨-, o⟩
    obtain rfl := sure_lllText (Matrix.posDef_map_ratCast_iff.1 hG) _ o
    obtain ⟨unit, -, reduced⟩ := isReduced_lllRat hG
    rw [re_rowsGram] at reduced
    exact ⟨unit, reduced⟩
  root N _ := (root_rat N).mono fun _ => And.left
  flat Θ τ _ _ _ := (flat_rat Θ τ).mono fun _ h => ⟨h.ne_zero, h.flat⟩

theorem dual_rat (Q : Op P.n f ℚ) (Z : Matrix (Fin f) (Fin f) ℚ) : (pickDual Q Z).Sure (ratChoices P ν) fun o =>
    DualStep 0.8 P.eps P.h (re Q) (re Z) (o.map re) ∧ ∀ A ∈ o, MDen (2 ^ ν) A :=
  fun _ ⟨⟨hQ, hZ⟩, o⟩ => dualCase_sure hQ Par.eps_real.ge hZ _ o

theorem ratChoices_coarse : (ratChoices P ν).Coarse P 0.8 P.eps where
  toFine := ratChoices_fine
  dich _ _ _ _ h := dichotomy_sure h.1 _ h.2
  dual Q Z _ _ _ := (dual_rat Q Z).mono fun _ => And.left
  scale _ _ v _ _ _ _ := (scale_rat v).mono fun _ => And.left

end

section
variable {Γ : Ctx} {P : Γ.ι → Par} {a : Γ.ι → ℚ} {ν f : Γ.ι → ℕ} (h : Told Γ P a) (hν : PolyU Γ ν)

/-- A reduced basis. -/
@[poly] private theorem timed_red {x : ∀ _, (redSig ℚ).Query} (hx : Poly Γ x)
    (fit : ∀ i, (P i).Fits (ν i) (.inl (x i))) :
    Brisk Γ (fun _ => ⊤) fun i => pickHat (P i) (ν i) (.inl (x i)) :=
  feas_lllText hx.sigma_snd fun i => Matrix.posDef_map_ratCast_iff.1 (fit i)

/-- A place in a list. -/
@[poly] private theorem timed_place {x : Γ.ι → placeSig.Query} :
    Brisk Γ (fun _ => ⊤) fun i => pickHat (P i) (ν i) (.inr (.inr (.inr (.inr (.inr (.inr (x i))))))) :=
  .bind .tick (.pure (.const 0))

/-- The call for a choice has an answer that is as short as the output of the machine that makes this choice. -/
private theorem feas_pick_of {q : ∀ i, (pickSig ℚ (P i).n).Query} (hq : PolyT Γ fun i => InterfaceCode.q (q i))
    (timed : Brisk (Γ.sub fun i => (P i).Fits (ν i) (q i)) (fun _ => ⊤) fun p => pickHat (P p.1) (ν p.1) (q p.1)) :
    Feas Γ (fun i => ratChoices (P i) (ν i)) fun i => .ask (q i) :=
  .ask hq (Small.of_sub timed.feas.small)

derive_poly such [feas_pick_of, pickPlace] as Feas (ratChoices P ν)
  given fixed line, (𝕜 := ℚ), (n := P.n), (hp : Poly (Γ.ext α fun i x => x ∈ l i) fun q => p q.1 q.2.1)

include hν

/-- An approximate square root. -/
private theorem timed_root {x : ∀ _, (rootSig ℚ).Query} (hx : Poly Γ x)
    (fit : ∀ i, (P i).Fits (ν i) (.inr (.inl (x i)))) :
    Brisk Γ (fun _ => ⊤) fun i => pickHat (P i) (ν i) (.inr (.inl (x i))) :=
  .bind .tick (feas_chooseRoot hν.weaken hx.sigma_snd.weaken fun p =>
    (fit p.1).elim fun _ h => (PosDef.one.smul (by positivity)).of_le h.1)

/-- The vector `z` in step 4 of Algorithm 5.5. -/
@[poly] private theorem timed_flat {x : ∀ _, (flatSig ℚ).Query} (hx : Poly Γ x)
    (fit : ∀ i, (P i).Fits (ν i) (.inr (.inr (.inl (x i))))) :
    Brisk Γ (fun _ => ⊤) fun i => pickHat (P i) (ν i) (.inr (.inr (.inl (x i)))) :=
  feas_chooseFlat hν hx.sigma_snd.fst hx.sigma_snd.snd fit

include h

/-- The dichotomy. -/
@[poly] private theorem timed_dich {x : ∀ i, (dichSig ℚ (P i).n).Query} (hx : Poly Γ x)
    (fit : ∀ i, (P i).Fits (ν i) (.inr (.inr (.inr (.inl (x i)))))) :
    Brisk Γ (fun _ => ⊤) fun i => pickHat (P i) (ν i) (.inr (.inr (.inr (.inl (x i))))) :=
  feas_dichotomy h.n (.of_le hx.sigma_fst h.n fun i => (fit i).dims.le) h.hh hν hx.sigma_snd fit

/-- The case (Dual). -/
@[poly] private theorem timed_dual {x : ∀ i, (dualSig ℚ (P i).n).Query} (hx : Poly Γ x)
    (fit : ∀ i, (P i).Fits (ν i) (.inr (.inr (.inr (.inr (.inl (x i))))))) :
    Brisk Γ (fun _ => ⊤) fun i => pickHat (P i) (ν i) (.inr (.inr (.inr (.inr (.inl (x i)))))) :=
  feas_dualCase h.n h.hh h.eps hν hx.sigma_snd.fst hx.sigma_snd.snd (fun i => (fit i).1) fun i => (fit i).2

/-- The number `c` in `x = c v`. -/
@[poly]
private theorem timed_scale {x : ∀ i, (scaleSig ℚ (P i).n).Query} (hx : Poly Γ x)
    (fit : ∀ i, (P i).Fits (ν i) (.inr (.inr (.inr (.inr (.inr (.inl (x i)))))))) :
    Brisk Γ (fun _ => ⊤) fun i => pickHat (P i) (ν i) (.inr (.inr (.inr (.inr (.inr (.inl (x i))))))) := by
  choose prec _ _ dims _ _ good using fit
  exact feas_chooseScale (by poly) h.s.toPoly hν hx.sigma_snd prec dims good

/-- The choices are made in polynomial time. -/
theorem timed_pickHat {ok : ∀ i, (pickSig ℚ (P i).n).Query → Prop} (fit : ∀ i q, ok i q → (P i).Fits (ν i) q) :
    Brisk (Γ.query (fun i => pickSig ℚ (P i).n) ok) (fun _ => ⊤) fun p => pickHat (P p.1) (ν p.1) p.2.1 := by
  refine .query_add (T := fun _ => coinSig) (ans := fun _ => ⊤) (h := fun i => pickHat (P i) (ν i))
    (timed_red .var fun p => fit _ _ p.2.2) ?_
  refine .query_add (T := fun _ => coinSig) (ans := fun _ => ⊤) (h := fun i q => pickHat (P i) (ν i) (.inr q))
    (timed_root hν.weaken .var fun p => fit _ _ p.2.2) ?_
  refine .query_add (T := fun _ => coinSig) (ans := fun _ => ⊤) (h := fun i q => pickHat (P i) (ν i) (.inr (.inr q)))
    (timed_flat hν.weaken .var fun p => fit _ _ p.2.2) ?_
  refine .query_add (T := fun _ => coinSig) (ans := fun _ => ⊤)
    (h := fun i q => pickHat (P i) (ν i) (.inr (.inr (.inr q))))
    (timed_dich h.weaken hν.weaken .var fun p => fit _ _ p.2.2) ?_
  refine .query_add (T := fun _ => coinSig) (ans := fun _ => ⊤)
    (h := fun i q => pickHat (P i) (ν i) (.inr (.inr (.inr (.inr q)))))
    (timed_dual h.weaken hν.weaken .var fun p => fit _ _ p.2.2) ?_
  exact .query_add (T := fun _ => coinSig) (ans := fun _ => ⊤)
    (h := fun i q => pickHat (P i) (ν i) (.inr (.inr (.inr (.inr (.inr q))))))
    (timed_scale h.weaken hν.weaken .var fun p => fit _ _ p.2.2) timed_place

variable {G : ∀ i, Matrix (Fin (f i)) (Fin (f i)) ℚ} (hf : Poly Γ f)
include hf

omit h hν in
theorem feas_pickReduced (hG : Poly Γ G) : Feas Γ (fun i => ratChoices (P i) (ν i)) fun i => pickReduced (G i) := by
  poly [feas_pick_of, pickReduced]

omit h in
theorem feas_pickRoot (hG : Poly Γ G) :
    Feas Γ (fun i => ratChoices (P i) (ν i)) fun i => pickRoot (G i) :=
  .ask (by poly) ((Small.like hG (.rat hν.bd hG.leafCount)).mono fun i S out a b =>
      have root := root_rat (P := P i) (ν := ν i) (G i) S out
      ⟨root.2.den_le a b, root.1.abs_le a b⟩)

omit h in
theorem feas_pickFlat {τ : Γ.ι → ℚ} (hG : Poly Γ G) (hτ : Poly Γ τ) :
    Feas Γ (fun i => ratChoices (P i) (ν i)) fun i => pickFlat (G i) (τ i) := by poly [feas_pick_of, pickFlat]

derive_poly pickDich pickDual pickScale [feas_pick_of] as Feas (ratChoices P ν) given (𝕜 := ℚ), (n := P.n)

end

/-! ### Appendix A.5: the machine that estimates -/

/-- The distributions of the exact draws. -/
@[expose] noncomputable def luck : ∀ q, PMF (luckSig.Answer q)
  | .inl a => uniformBelow a
  | .inr x => integerGaussianAt √x.1 x.2

theorem Fam.mem_atList {n r : ℕ} {F : Fam n (Fin r)} {i b} : b ∈ F.atList i ↔ F.lev b = i := by simp [atList]

theorem Fam.length_atList {n r : ℕ} (F : Fam n (Fin r)) (i : ℕ) : (F.atList i).length = Nat.card (F.At i) := by
  rw [atList, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  congr 1
  ext
  simp

theorem Scale.U_apply {𝕜 : Type} {n : ℕ} {x : Scale 𝕜 n} {i : ℕ} {j : Fin n} {a} (h : (x.F.atList i)[j.1]? = some a) :
    x.U i j = x.F.u a := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  funext b
  simp [U, List.getElem?_append_left, lt]

theorem Scale.isUnit_U {𝕜 : Type} {n : ℕ} {x : Scale 𝕜 n} {i : ℕ} (h : x.F.CompletesAt x.out i) :
    IsUnit (x.U i).det := by
  have length : ((x.F.atList i).map x.F.u ++ x.out.at i).length = n := by simpa [Fam.length_atList] using h.1
  have row (v) (hv : v ∈ (x.F.atList i).map x.F.u ++ x.out.at i) : v ∈ rowSpan (x.U i) := by
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem hv
    exact Submodule.subset_span ⟨⟨j, length ▸ lt⟩, funext fun b => by simp [Scale.U, List.getElem?_eq_getElem lt]⟩
  have full : rowSpan (1 : Matrix (Fin n) (Fin n) ℤ) ≤ rowSpan (x.U i) := by
    refine le_top.trans (h.2 ▸ Submodule.span_le.2 ?_)
    rintro v (⟨a, ha, rfl⟩ | hv)
    · exact row _ (List.mem_append_left _ (List.mem_map_of_mem (Fam.mem_atList.2 ha)))
    · exact row _ (List.mem_append_right _ hv)
  obtain ⟨C, hC⟩ := span_row_le_iff.1 full
  exact isUnit_of_mul_isUnit_right (x := C.det) (by rw [← det_mul, hC, det_one]; exact isUnit_one)

variable (P : Par)

/-- What holds of every estimate. -/
@[expose] def Par.estAns : AllowedAnswers (estSig ℚ P.n) :=
  fun _ y => ∃ j ≤ 2 ^ (3 * P.lg), y = (j : ℕ) / 2 ^ (3 * P.lg)

theorem estAns_mem {P : Par} {x} {y : ℚ} (h : P.estAns x y) : 0 ≤ y ∧ y ≤ 1 := by
  obtain ⟨j, hj, rfl⟩ := h
  have le : (j : ℚ) ≤ 2 ^ (3 * P.lg) := mod_cast hj
  exact ⟨by positivity, div_le_one_of_le₀ le (by positivity)⟩

end QL.P04
