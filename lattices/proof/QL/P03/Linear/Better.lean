/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Linear.Tools
import QL.Close.Memory.Plug
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
public import QLStatement.P03.Better
public import QL.P03.Linear.Script
import QL.P03.Linear.Notions
import QL.P02.PartTwo.Reductions
import QL.P02.Quick
import QL.P03.Quick
import QL.Algo.Draw.Quick
import QL.Close.Short.ToPoly
import QL.Num.Logs.Basic

/-! # Paper 3, Theorem 21.2 -/

public section

namespace QL.P03

open QL.Common Alg Real P02.Five

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

/-! ## The numbers, for `c = κ` and `ε = 2/κ` -/

section
variable (κ n₀ n f j : ℕ)

/-- `f^(I) ≤ a lg n` -/
@[expose] def expF : ℕ := coefF κ (cMove κ) + κ + 2

variable {κ n₀ n f j}

theorem seqF_succ : seqF κ (cMove κ) n (j + 1) = nextF κ (cMove κ) n (seqF κ (cMove κ) n j) :=
  Function.iterate_succ_apply' ..

theorem clog_pow_eq (n k : ℕ) : Nat.clog 2 (n ^ k) = ⌈k * logb 2 n⌉₊ := by
  rw [clog_eq_ceil_logb, Nat.cast_pow, logb_pow]

theorem le_coefF : κ * (cMove κ + 1) ≤ coefF κ (cMove κ) := by
  unfold coefF
  rw [mul_assoc]
  omega

private theorem le_coefF_mul {x : ℝ} (hx : 0 ≤ x) :
    2 * κ ^ 3 * x + 4 * κ * cMove κ * x ≤ coefF κ (cMove κ) * x := by
  rw [← add_mul, coefF]
  push_cast
  gcongr
  exact le_add_of_nonneg_right zero_le_one

private theorem two_le_cMove (hκ : 2 ≤ κ) : (2 : ℝ) ≤ cMove κ :=
  mod_cast (Nat.le_add_left ..).trans (add_two_le_moveC hκ)

/-- `f^(i+1)` is the least integer that is at least the bound for `f''` with `f' = f^(i)`. -/
theorem nextF_eq (hκ : 1 ≤ κ) :
    nextF κ (cMove κ) n f = ⌈max ((1 - 1 / κ) * f + 2 * κ ^ 2 * logb 2 n) (4 * κ * cMove κ * logb 2 n)⌉₊ := by
  have κ_pos : (0 : ℝ) < κ := mod_cast hκ
  refine eq_of_forall_ge_iff fun m => ?_
  rw [nextF, max_le_iff, Nat.ceil_le, max_le_iff, clog_pow_eq, clog_pow_eq, Nat.ceil_le,
    Nat.div_le_iff_le_mul_add_pred hκ, add_comm ((κ - 1) * f), ← Nat.ceil_add_natCast (by positivity),
    Nat.add_sub_assoc hκ, Nat.add_le_add_iff_right, Nat.ceil_le]
  have scaled : κ * ((1 - 1 / κ) * f + 2 * κ ^ 2 * logb 2 n) = 2 * κ ^ 3 * logb 2 n + (κ - 1) * f := by
    field
  push_cast [Nat.cast_sub hκ]
  rw [← scaled, mul_le_mul_iff_right₀ κ_pos]

private theorem one_sub_inv_nonneg (hκ : 1 ≤ κ) : 0 ≤ 1 - 1 / (κ : ℝ) := by num

variable (hκ : 2 ≤ κ) (hn : largeF κ (cMove κ) n₀ ≤ n)
include hn

theorem thousand_le : 1000 ≤ n := le_trans (by unfold largeF; omega) hn

private theorem le_of_largeF_le : n₀ ≤ n := le_trans (by unfold largeF; omega) hn

@[sign] private theorem one_le_lg : 1 ≤ logb 2 n := one_le_logb_natCast (le_trans (by decide) (thousand_le hn))

theorem coefF_mul_le : coefF κ (cMove κ) * logb 2 n ≤ ((n + 1) / 2 : ℕ) := by
  have large := thousand_le hn
  have sq_le : (6 * coefF κ (cMove κ)) ^ 2 ≤ n := le_trans (by unfold largeF; nlinarith) hn
  have lg_le : logb 2 n ≤ 3 * √n := by logs
  have le_half : (n : ℝ) ≤ 2 * ((n + 1) / 2 : ℕ) := by exact_mod_cast (by omega)
  have : 6 * coefF κ (cMove κ) * logb 2 n ≤ √n * (3 * √n) := by gcongr; exact le_sqrt_of_sq_le (mod_cast sq_le)
  nlinarith [mul_self_sqrt n.cast_nonneg]

include hκ

theorem inStep_nextF (h : f ≤ (n + 1) / 2) : InStep κ n₀ (n, nextF κ (cMove κ) n f) := by
  have lg := one_le_lg hn
  have both : 2 * κ ^ 3 * logb 2 n + 4 * κ * cMove κ * logb 2 n ≤ ((n + 1) / 2 : ℕ) :=
    (le_coefF_mul (by linarith)).trans (coefF_mul_le hn)
  refine ⟨le_of_largeF_le hn, ?_, ?_⟩ <;> rw [nextF_eq (by omega)]
  · exact le_trans (by logs [two_le_cMove hκ]) ((le_max_right ..).trans (Nat.le_ceil _))
  · generalize (n + 1) / 2 = half at h both
    have small : 2 * κ ^ 2 * logb 2 n ≤ 1 / κ * half := by logs
    have shrunk : (1 - 1 / κ : ℝ) * f ≤ (1 - 1 / κ) * half := by gcongr; exact one_sub_inv_nonneg (by omega)
    exact Nat.ceil_le.2 (max_le (by linarith) (by logs))

/-- `c lg n ≤ f^(j) ≤ ⌈n/2⌉` -/
theorem inStep_seqF : InStep κ n₀ (n, seqF κ (cMove κ) n j) := by
  induction j with
  | zero =>
    refine ⟨le_of_largeF_le hn, le_trans ?_ (coefF_mul_le hn), le_rfl⟩
    gcongr
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans le_coefF
  | succ j ih => exact seqF_succ ▸ inStep_nextF hκ hn ih.2.2

theorem seqF_le : seqF κ (cMove κ) n j ≤ n := by
  have : seqF κ (cMove κ) n j ≤ (n + 1) / 2 := (inStep_seqF hκ hn).2.2
  have := thousand_le hn
  omega

/-- `f^(j) ≤ (1 - ε/2)^j n + O(lg n)` -/
private theorem seqF_le_geometric :
    seqF κ (cMove κ) n j ≤ (1 - 1 / κ : ℝ) ^ j * n + (coefF κ (cMove κ) * logb 2 n + κ + 1) := by
  have lg := one_le_lg hn
  have ratio := one_sub_inv_nonneg (κ := κ) (by omega)
  have coef : 2 * κ ^ 3 * logb 2 n + 4 * κ * cMove κ * logb 2 n ≤ coefF κ (cMove κ) * logb 2 n :=
    le_coefF_mul (by linarith)
  induction j with
  | zero => logs [seqF_le (j := 0) hκ hn]
  | succ j ih =>
    have gain : 2 * κ ^ 2 * logb 2 n + 1 ≤ 1 / κ * (coefF κ (cMove κ) * logb 2 n + κ + 1) := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      logs
    rw [seqF_succ, nextF_eq (by omega)]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [← max_add_add_right]
    refine max_le ?_ (by clear ih gain; logs)
    calc (1 - 1 / κ) * seqF κ (cMove κ) n j + 2 * κ ^ 2 * logb 2 n + 1
        ≤ (1 - 1 / κ) * ((1 - 1 / κ) ^ j * n + (coefF κ (cMove κ) * logb 2 n + κ + 1)) + 2 * κ ^ 2 * logb 2 n + 1 := by
          gcongr
      _ = (1 - 1 / κ) ^ (j + 1) * n + (1 - 1 / κ) * (coefF κ (cMove κ) * logb 2 n + κ + 1) +
        (2 * κ ^ 2 * logb 2 n + 1) := by ring
      _ ≤ (1 - 1 / κ) ^ (j + 1) * n + (coefF κ (cMove κ) * logb 2 n + κ + 1) := by linarith

/-- `c lg n ≤ f^(j) ≤ min {⌈n/2⌉, (1 - ε/2)^j n + O(lg n)}` -/
theorem seqF_mem : (seqF κ (cMove κ) n j : ℝ) ∈ Set.Icc (κ * logb 2 n)
    (min ((n + 1) / 2 : ℕ) ((1 - 1 / κ : ℝ) ^ j * n + (coefF κ (cMove κ) * logb 2 n + κ + 1))) :=
  have ⟨_, low, high⟩ := inStep_seqF (j := j) hκ hn
  ⟨low, le_min (mod_cast high) (seqF_le_geometric hκ hn)⟩

/-- `f^(I) = O(lg n)` for `I = O(log n)`. -/
theorem two_pow_seqF_le : (2 : ℝ) ^ seqF κ (cMove κ) n (stepsF κ n + 1) ≤ n ^ expF κ := by
  have lg := one_le_lg hn
  have large := thousand_le hn
  have decayed : (1 - 1 / κ : ℝ) ^ (stepsF κ n + 1) * n ≤ 1 := by logs [stepsF]
  rw [← le_logb_iff_two_pow_le (by positivity), logb_pow, expF]
  push_cast
  nlinarith [(seqF_mem (j := stepsF κ n + 1) hκ hn).2.trans (min_le_right ..)]

private theorem cMove_lt {N : ℕ} (low : n ≤ κ * N) : cMove κ < N := by
  have : κ * (cMove κ + 1) ≤ n := le_coefF.trans (le_trans (by unfold largeF; nlinarith) hn)
  exact Nat.le_of_mul_le_mul_left (this.trans low) (by omega)

variable {N g : ℕ} (low : n ≤ κ * N) (high : N ≤ κ * n)
include low high

/-- Proposition 20.4 applies. -/
theorem moveRange_liftedExp : MoveRange κ N n (liftedExp (cMove κ) N g) n (liftedExp (cMove κ) N g) := by
  have := thousand_le hn
  refine ⟨(cMove_lt hκ hn low).le, ?_, high, low, ⟨le_rfl, by linarith⟩, by omega, le_rfl⟩
  rw [liftedExp, Nat.cast_max, clog_pow_eq]
  exact le_max_of_le_right (Nat.le_ceil _)

/-- The bound for `f''`: `(1 + ε/2) (n/n₁) f₁ ≤ max {(1 - ε/2) f' + 2 c² lg n, 4 c C lg n}`. -/
theorem mul_liftedExp_le (hg : g ≤ (1 - 2 / κ : ℝ) * (N / n) * f + κ * logb 2 n) :
    (1 + 1 / κ : ℝ) * (n / N) * liftedExp (cMove κ) N g ≤
      max ((1 - 1 / κ) * f + 2 * κ ^ 2 * logb 2 n) (4 * κ * cMove κ * logb 2 n) := by
  have lg := one_le_lg hn
  have large := thousand_le hn
  have two_le : (2 : ℝ) ≤ κ := mod_cast hκ
  have N_pos : (0 : ℝ) < N := mod_cast (cMove_lt hκ hn low).pos
  have ratio_le : (n / N : ℝ) ≤ κ := (div_le_iff₀ N_pos).2 (mod_cast low)
  have inv_le : (1 / κ : ℝ) ≤ 1 / 2 := by gcongr
  have κ_le : κ ≤ n := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
    (le_coefF.trans (le_trans (by unfold largeF; nlinarith) hn))
  have lg_le : logb 2 N ≤ (2 : ℕ) * logb 2 n := by logs
  rw [liftedExp, Nat.cast_max, mul_max_of_nonneg _ _ (by positivity)]
  refine max_le_max ?_ ?_
  · calc (1 + 1 / κ : ℝ) * (n / N) * g ≤ (1 + 1 / κ) * (n / N) * ((1 - 2 / κ) * (N / n) * f + κ * logb 2 n) := by gcongr
      _ = (1 - 1 / κ) * f - 2 / κ ^ 2 * f + (1 + 1 / κ) * (n / N) * (κ * logb 2 n) := by field_simp; ring
      _ ≤ (1 - 1 / κ) * f - 0 + (1 + 1 / 2) * κ * (κ * logb 2 n) := by gcongr; positivity
      _ ≤ (1 - 1 / κ) * f + 2 * κ ^ 2 * logb 2 n := by nlinarith [show 0 ≤ κ ^ 2 * logb 2 n by positivity]
  · have ceil_le : (Nat.clog 2 (N ^ cMove κ) : ℝ) ≤ cMove κ * logb 2 N + 1 := by
      simpa [logb_pow] using (Real.clog_bounds 2 (N ^ cMove κ)).2.le
    calc (1 + 1 / κ : ℝ) * (n / N) * Nat.clog 2 (N ^ cMove κ)
        ≤ (1 + 1 / 2) * κ * (cMove κ * ((2 : ℕ) * logb 2 n) + 1) := by grw [ceil_le, lg_le, inv_le, ratio_le]
      _ ≤ 4 * κ * cMove κ * logb 2 n := by logs [two_le_cMove hκ]

end

/-! ## The hypothesis -/

/-- The ranks and exponents in the hypothesis of Theorem 21.2, for `c = κ` and `ε = 2/κ`. -/
structure Ranged (κ n₀ : ℕ) (N g : ℕ × ℕ → ℕ) : Prop where
  poly : Poly (.of {i // InStep κ n₀ i}) fun i => (N i, g i)
  low : ∀ i, InStep κ n₀ i → i.1 ≤ κ * N i
  high : ∀ i, InStep κ n₀ i → N i ≤ κ * i.1
  exp : ∀ i, InStep κ n₀ i → g i ≤ (1 - 2 / κ : ℝ) * (N i / i.1) * i.2 + κ * logb 2 i.1

theorem InStep.mono {c c' : ℝ} {n₀ i} (h : InStep c' n₀ i) (le : c ≤ c') : InStep c n₀ i :=
  ⟨h.1, (mul_le_mul_of_nonneg_right le (logb_natCast_nonneg _)).trans h.2.1, h.2.2⟩

/-- «We may decrease `ε`, increase `c`, and assume that both are rational.» -/
theorem ImprovesWith.ranged {ε c : ℝ} {κ n₀ C d : ℕ} {N g : ℕ × ℕ → ℕ} {M M'} (h : ImprovesWith G ε c n₀ N g M C M' d)
    (hc : 1 ≤ c) (hκ : c ≤ κ) (hε : 2 / κ ≤ ε) : Ranged κ n₀ N g := by
  have mul_le {x : ℝ} (hx : 0 ≤ x) : c * x ≤ κ * x := mul_le_mul_of_nonneg_right hκ hx
  have fewer : (Ctx.of {i // InStep κ n₀ i}).Le (.of {i // InStep c n₀ i}) fun i => ⟨i.1, i.2.mono hκ⟩ :=
    le_sub Poly.self.val _
  refine ⟨h.par.poly.le fewer, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
    obtain ⟨low, high, exp⟩ := h.range i (hi.mono hκ)
  · exact_mod_cast ((div_le_iff₀' (one_pos.trans_le hc)).1 low).trans (mul_le (N i).cast_nonneg)
  · exact_mod_cast high.trans (mul_le i.1.cast_nonneg)
  · exact exp.trans (add_le_add (by gcongr) (mul_le (logb_natCast_nonneg _)))

/-! ## One step of the iteration -/

variable {κ n₀ : ℕ} {N g : ℕ × ℕ → ℕ} {Γ : Ctx} {n f b j : Γ.ι → ℕ}

variable (κ n₀) in
/-- The numbers `n` and `f'`. -/
@[expose] def AtStep (z : UnaryNumber × UnaryNumber) : Prop :=
  largeF κ (cMove κ) n₀ ≤ z.1.n ∧ InStep κ n₀ (z.1.n, z.2.n)

theorem AtStep.f_le {z} (h : AtStep κ n₀ z) : z.2.n ≤ z.1.n := by
  have : z.2.n ≤ (z.1.n + 1) / 2 := h.2.2.2
  have := thousand_le h.1
  omega

theorem AtStep.leafCount_le {z} (h : AtStep κ n₀ z) : leafCount z + 2 ≤ 2 * z.1.n + 4 := by
  have : leafCount z = z.1.n + 1 + (z.2.n + 1) :=
    congrArg₂ (· + ·) (BinaryTree.size_ofUnary _) (BinaryTree.size_ofUnary _)
  have := h.f_le
  omega

/-- The exponent that the reduction returns is small, as `f' ≤ n'` and `c lg n' ≤ f'`. -/
theorem Ranged.exp_le (h : Ranged κ n₀ N g) {z} (hz : AtStep κ n₀ z) :
    g (z.1.n, z.2.n) ≤ N (z.1.n, z.2.n) + z.2.n := by
  have main : (1 - 2 / κ : ℝ) * (N (z.1.n, z.2.n) / z.1.n) * z.2.n ≤ N (z.1.n, z.2.n) := by
    logs [hz.f_le, thousand_le hz.1]
  exact_mod_cast (h.exp _ hz.2).trans (add_le_add main hz.2.2.1)

/-- The solver that a step is given, for inputs of size at most `φ₁(n) = (2 n + 4)^d`, whatever `f'` and `b`. -/
abbrev StepFrom (d : ℕ) (z : UnaryNumber × UnaryNumber) (V : QuantumCircuit G) : Prop :=
  ImplementsSolver V (SIVP z.1.n (2 ^ z.2.n)) ((2 * z.1.n + 4) ^ d)

variable (κ) in
/-- The solver that a step returns; it has the success probability of Proposition 20.4. -/
abbrev StepTo (z : UnaryNumber × UnaryNumber) (b : ℕ) (V : QuantumCircuit G) : Prop :=
  Implements V (SIVP z.1.n (2 ^ nextF κ (cMove κ) z.1.n z.2.n)) b (3 / 4) ∧ V.inputQubits = b

variable (κ n₀) in
/-- From `n`, `f'`, `b ≥ n` and `𝒱'` the text `t` computes the next solver `U`, with at most `poly · (1 + |𝒱'|)` gates,
in quasi-linear time. -/
abbrev Steps {X : Type} [Enc X] (given : Given G X) (d : ℕ)
    (t : ℕ → ℕ → ℕ → QuantumCircuit G → Alg (callSig X G) (QuantumCircuit G))
    (U : UnaryNumber × UnaryNumber → ℕ → QuantumCircuit G → QuantumCircuit G) : Prop :=
  Draft given (.of {z : (UnaryNumber × UnaryNumber) × UnaryNumber // AtStep κ n₀ z.1 ∧ z.1.1.n ≤ z.2.n})
    (fun z => StepFrom d z.1.1)
    (fun z => StepTo κ z.1.1 z.1.2.n) (fun z => t z.1.1.1.n z.1.1.2.n z.1.2.n) fun z => U z.1.1 z.1.2.n

private theorem AtStep.short {z} (h : AtStep κ n₀ z) {b : ℕ} (le : z.1.n ≤ b) : leafCount z ≤ 2 * b + 2 := by
  have := h.leafCount_le
  omega

/-- The rank of the solver that the reduction returns and the lifted exponent are computed from `n` and `f'`, by one
run of the given program. -/
private theorem Ranged.poly_lifted (h : Ranged κ n₀ N g) : Poly (.of (Subtype (AtStep κ n₀))) fun z =>
    (UnaryNumber.mk (N (z.1.1.n, z.1.2.n)),
      UnaryNumber.mk (liftedExp (cMove κ) (N (z.1.1.n, z.1.2.n)) (g (z.1.1.n, z.1.2.n)))) :=
  have hn : PolyU (.of (Subtype (AtStep κ n₀))) (·.1.1.n) := Poly.self.val.fst
  have hf : PolyU (.of (Subtype (AtStep κ n₀))) (·.1.2.n) := Poly.self.val.snd
  have target := h.poly.le (le_sub (hn.toPoly.mk hf.toPoly) (·.2.2))
  target.share fun target =>
    have hN := PolyU.of_bd target.fst (((PBd.const κ).mul hn.bd.weaken).of_le fun z => h.high _ z.1.2.2)
    have hg := PolyU.of_le target.snd (hN.un_add hf.weaken) fun z => h.exp_le z.1.2
    hN.mk (hg.un_max ((Poly.const 2).un_clog (hN.un_pow _).toPoly))

variable (κ) in
/-- Proposition 20.4 applies to the ranks `N`, `n` and the exponent `f` in `((N, f), n, b)`. -/
private abbrev Moves (w : (UnaryNumber × UnaryNumber) × UnaryNumber × UnaryNumber) : Prop :=
  2 ≤ w.2.1.n ∧ MoveRange κ w.1.1.n w.2.1.n w.1.2.n w.2.1.n w.1.2.n

variable [Gates.Lawful G] [Gates.Kitted G]

/-- Proposition 20.4 as one function of the numbers and the solver. -/
private theorem exists_moving [Circuits] [TurnsIn G] (hκ : 2 ≤ κ) :
    ∃ move : ℕ → ℕ → ℕ → ℕ → QuantumCircuit G → QuantumCircuit G,
    Lin (.of (Subtype (Moves κ)))
      (fun w V => ImplementsSolver V (SIVP w.1.1.1.n (2 ^ w.1.1.2.n)) (w.1.1.1.n ^ cMove κ))
      (fun w V => Implements V (SIVP w.1.2.1.n (2 ^ ((1 + 1 / κ) * (w.1.2.1.n / w.1.1.1.n) * w.1.1.2.n : ℝ))) w.1.2.2.n
        (3 / 4) ∧ V.inputQubits = w.1.2.2.n) (fun w => move w.1.1.1.n w.1.1.2.n w.1.2.1.n w.1.2.2.n) ∧
    ∀ N f n b V, Moves κ ((⟨N⟩, ⟨f⟩), ⟨n⟩, ⟨b⟩) → ImplementsSolver V (SIVP N (2 ^ f)) (N ^ cMove κ) →
      (move N f n b V).Made ((moveText (setup κ 0) cB κ (1 / κ) N n f n).box b) (shorten f (N ^ cMove κ) V) := by
  classical
  have numbers : Poly (.of (Subtype (Moves κ))) (·.1) := Poly.self.val
  obtain ⟨U, lin, made⟩ :=
    lin_move (G := G) numbers.snd.fst numbers.snd.snd hκ numbers.fst.fst numbers.fst.snd (·.2.1) (·.2.2)
  exact ⟨fun N f n b V => if e : Moves κ ((⟨N⟩, ⟨f⟩), ⟨n⟩, ⟨b⟩) then U ⟨_, e⟩ V else V,
    (congrArg (Lin _ _ _) (funext₂ fun (w : Subtype (Moves κ)) _ => dite_eq_left w.2)).mpr lin,
    fun N f n b V e hV => (congrArg (QuantumCircuit.Made · _ _) (dite_eq_left e)).mpr (made ⟨_, e⟩ V hV)⟩

/-- Proof of P03 Theorem 21.2, «One step of the iteration», for `c ≤ κ` and `ε ≥ 2/κ`: the text, which calls the given
reduction `M'`, writes the next solver in quasi-linear time; a program that executes it. -/
theorem ImprovesWith.exists_step [Circuits] [TurnsIn G] (hκ : 2 ≤ κ) {ε c : ℝ} {M M' : Crypto.Prog Empty Empty}
    {C d' : ℕ} (h : ImprovesWith G ε c n₀ N g M C M' d') (hc : 1 ≤ c) (le : c ≤ κ) (hε : 2 / κ ≤ ε) :
    ∃ᵈ (s : Tape.Source) (d : ℕ) (e : ℕ), 1 ≤ d ∧ ∃ given room move U, given.Spec M' ∧
      Steps (G := G) κ n₀ given d (stepText room (cMove κ) (fun i => (N i, g i)) move) U ∧
      ∀ n, largeF κ (cMove κ) n₀ ≤ n → StepRuns (G := G) room κ (cMove κ) n₀ d (fun i => (N i, g i)) move
        (e * (M'.length.size + 1)) M' (setup κ 0) cB κ (1 / κ) (s.detWith M') n := by
  have ranged := h.ranged hc le hε
  obtain ⟨given, room, U, called⟩ := h.red.exists_called
  let Δ := Ctx.of (Subtype (AtStep κ n₀))
  have hn : PolyU Δ (·.1.1.n) := Poly.self.val.fst
  have hf : PolyU Δ (·.1.2.n) := Poly.self.val.snd
  let par (z : UnaryNumber × UnaryNumber) :=
    (N (z.1.n, z.2.n), liftedExp (cMove κ) (N (z.1.n, z.2.n)) (g (z.1.n, z.2.n)))
  have numbers := ranged.poly_lifted
  have hN : PolyU Δ fun z => (par z.1).1 := numbers.fst
  have hf₁ : PolyU Δ fun z => (par z.1).2 := numbers.snd
  have bound := (hN.un_pow (cMove κ)).un_add (hn.toPoly.mk hf.toPoly).bitsOf.un_length
  obtain ⟨d₀, hd⟩ := ((bound.bd.add (.const 2)).pow d').exists_le
  let d := d₀ + 1
  obtain ⟨move, moving, made⟩ := exists_moving (G := G) hκ
  let Γ := Ctx.of {z : (UnaryNumber × UnaryNumber) × UnaryNumber // AtStep κ n₀ z.1 ∧ z.1.1.n ≤ z.2.n}
  have forget : Γ.Le Δ fun z => ⟨z.1.1, z.2.1⟩ := le_sub Poly.self.val.fst _
  have moves {z} (round : AtStep κ n₀ z) (b : UnaryNumber) : Moves κ ((⟨(par z).1⟩, ⟨(par z).2⟩), z.1, b) :=
    ⟨le_trans (by decide) (thousand_le round.1),
      moveRange_liftedExp hκ round.1 (ranged.low _ round.2) (ranged.high _ round.2)⟩
  have fed {z} (round : AtStep κ n₀ z) {V : QuantumCircuit G} (hV : StepFrom d z V) :
      ImplementsSolver V (SIVP z.1.n (2 ^ z.2.n)) (((par z).1 ^ cMove κ + bitSize (z.1.n, z.2.n) + 2) ^ d') :=
    hV.mono (.refl _) ((hd ⟨z, round⟩).trans ((Nat.pow_le_pow_left round.leafCount_le d₀).trans
      (Nat.pow_le_pow_right (by omega) d₀.le_succ)))
  have lifted (i : ℕ × ℕ) : (SIVP (N i) (2 ^ liftedExp (cMove κ) (N i) (g i))).Sub (SIVP (N i) (2 ^ g i)) :=
    sub_SIVP (pow_le_pow_right₀ one_le_two (le_max_left ..))
  have rounded {z} (round : AtStep κ n₀ z) : (SIVP z.1.n (2 ^ nextF κ (cMove κ) z.1.n z.2.n)).Sub
      (SIVP z.1.n (2 ^ ((1 + 1 / κ) * (z.1.n / (par z).1) * (par z).2 : ℝ))) := sub_SIVP (rpow_le_pow one_le_two
    ((mul_liftedExp_le hκ round.1 (ranged.low _ round.2) (ranged.high _ round.2) (ranged.exp _ round.2)).trans
      (nextF_eq (one_le_two.trans hκ) ▸ Nat.le_ceil _)))
  have hp := (numbers.share (b := fun z : Δ.ι => par z.1) fun numbers =>
    (PolyU.toPoly numbers.fst).mk (PolyU.toPoly numbers.snd)).le forget
  let next z b V := move (par z).1 (par z).2 z.1.n b (U (z.1.n, z.2.n) ((par z).1 ^ cMove κ + bitSize (z.1.n, z.2.n)) V)
  have whole : Steps κ n₀ given d (stepText room (cMove κ) (fun i => (N i, g i)) move) next := by
    refine Draft.known (Γ := Γ) [21, 2, 1] hp fun known => ?_
    have args : Poly (Γ.ext _ fun z x => x = par z.1.1) (·.1.1) := (Poly.self.val : Poly Γ (·.1)).weaken
    have hN' := PolyU.of_bd known.fst (hN.bd.le forget).weaken
    have hf' := PolyU.of_bd known.snd (hf₁.bd.le forget).weaken
    have first := called.rewrite ((PolyU.toPoly args.fst.fst).mk (PolyU.toPoly args.fst.snd)) (hN'.un_pow (cMove κ))
      fun y => y.1.2.1.2.mono le
    have second := moving.le (le_sub ((hN'.mk hf').mk (args.fst.fst.mk args.snd)) fun y => moves y.1.2.1 _)
      (fun _ _ => id) fun y _ hV => hV.imp_left (·.mono (rounded y.1.2.1) le_rfl le_rfl)
    exact (first.mono (fun y _ => fed y.1.2.1) fun _ _ hV => hV.mono (lifted _) le_rfl).bind (.step [21, 2, 2] second)
  obtain ⟨s, e, run, enacts⟩ := Draft.exists_writes (Pre := fun z _ => StepFrom d z) (Post := StepTo κ) whole
    (fun z mem => mem.1.short mem.2) called.spec
  refine ⟨s, d, e, Nat.le_add_left .., given, room, move, next, called.spec, whole, fun n large f b V mem le_b hV => ?_⟩
  have round : AtStep κ n₀ (⟨n⟩, ⟨f⟩) := ⟨large, mem⟩
  have returned := called.returns (n, f) _ V ⟨mem.mono le, Nat.le_add_left ..⟩ (fed round hV)
  exact ⟨(run _ le_rfl (⟨n⟩, ⟨f⟩) b V ⟨⟨round, le_b⟩, hV⟩).mono le_rfl le_rfl fun _ => .imp_left (·.1.solver),
    enacts ⟨(_, ⟨b⟩), round, le_b⟩ V hV, _, returned.mono le_rfl le_rfl fun V₁ h =>
      made _ _ _ _ V₁ (moves round _) (h.1.mono (lifted _) (Nat.le_add_right ..))⟩

/-! ## The iteration -/

private theorem poly_nextF (hn : PolyU Γ n) (hf : Poly Γ f) : Poly Γ fun i => nextF κ (cMove κ) (n i) (f i) := by
  poly [nextF]

theorem polyU_stepsF (hn : PolyU Γ n) : PolyU Γ fun i => stepsF κ (n i) := by poly [stepsF]

section
variable (hκ : 2 ≤ κ) (hn : PolyU Γ n) (large : ∀ i, largeF κ (cMove κ) n₀ ≤ n i)
include hκ hn large

theorem polyU_seqF (hj : PolyU Γ j) : PolyU Γ fun i => seqF κ (cMove κ) (n i) (j i) := by
  refine .of_le (.iterate hj (by poly) (by poly [nextF]) ?_) hn fun i => seqF_le hκ (large i)
  refine (Small.nat_le hn.toPoly).mono ?_
  rintro i _ ⟨_, _, rfl⟩
  exact seqF_le hκ (large i)

theorem narrow_seqF (hb : PolyU Γ b) (j : Γ.ι → ℕ) :
    Narrow Γ (fun i => SIVP (n i) (2 ^ seqF κ (cMove κ) (n i) (j i))) b fun i => 64 * (b i + n i) ^ 3 :=
  .of_fits hb hn fun i => fits_SIVP (pow_le_pow_right₀ one_le_two (seqF_le hκ (large i)))

end

variable (κ n₀) in
/-- The exponent of the factor of the last solver, which is exact for small `n`. -/
private noncomputable def lastF (n : ℕ) : ℕ :=
  if largeF κ (cMove κ) n₀ ≤ n then seqF κ (cMove κ) n (stepsF κ n + 1) else 0

private theorem polyU_lastF (hκ : 2 ≤ κ) (hn : PolyU Γ n) : PolyU Γ fun i => lastF κ n₀ (n i) :=
  (Poly.dite (f := fun i _ => UnaryNumber.mk (seqF κ (cMove κ) (n i) (stepsF κ (n i) + 1)))
    (g := fun _ _ => UnaryNumber.mk 0)
    ((Poly.const _).nat_le hn.toPoly) (polyU_seqF hκ hn.weakenSub (·.2) (polyU_stepsF hn.weakenSub).un_succ)
    (.const _)).congr fun _ => (apply_ite UnaryNumber.mk ..).symm

private theorem two_pow_lastF_le (hκ : 2 ≤ κ) {n : ℕ} (pos : 1 ≤ n) : (2 : ℝ) ^ lastF κ n₀ n ≤ n ^ expF κ := by
  unfold lastF
  split
  exacts [two_pow_seqF_le hκ ‹_›, (pow_zero _).trans_le (one_le_pow₀ (mod_cast pos))]

section
variable {d : ℕ} {given : Given G ((ℕ × ℕ) × List Unit × QuantumCircuit G)} {room : ℕ → ℕ → ℕ} {par : ℕ × ℕ → ℕ × ℕ}
  {move : ℕ → ℕ → ℕ → ℕ → QuantumCircuit G → QuantumCircuit G} {U : UnaryNumber × UnaryNumber → ℕ → QuantumCircuit G →
    QuantumCircuit G} {lll : UnaryNumber → QuantumCircuit G}

variable (κ d U lll) in
/-- The circuits `𝒱_i` for `i < I`. -/
@[expose] def stage (n : ℕ) : ℕ → QuantumCircuit G
  | 0 => shortenOutput n ((2 * n + 4) ^ d) (lll ⟨n⟩)
  | j + 1 => shortenOutput n ((2 * n + 4) ^ d) (U (⟨n⟩, ⟨seqF κ (cMove κ) n j⟩) ((2 * n + 4) ^ d) (stage n j))

variable (κ d U lll) in
/-- The circuit `𝒱_I`, for inputs of size at most `b`; here `I - 1 = stepsF κ n`. -/
@[expose] def lastStage (n b : ℕ) : QuantumCircuit G :=
  shortenOutput n b (U (⟨n⟩, ⟨seqF κ (cMove κ) n (stepsF κ n)⟩) b (stage κ d U lll n (stepsF κ n)))

private theorem length_gates_shortenOutput {G : Type} [Gates G] (n b : ℕ) (V : QuantumCircuit G) :
    (shortenOutput n b V).gates.length = V.gates.length :=
  (length_gates_trim _).trans QuantumCircuit.length_gates_resize

omit [Gates.Matrices G] [Enc G] [Gates.Lawful G] [Gates.Kitted G] in
/-- Each step multiplies `1 + |𝒱_i|` by at most `1 + m`. -/
private theorem gates_stage_le {n m : ℕ} (grows : ∀ j, (U (⟨n⟩, ⟨seqF κ (cMove κ) n j⟩) ((2 * n + 4) ^ d)
    (stage κ d U lll n j)).gates.length ≤ m * (1 + (stage κ d U lll n j).gates.length)) (j : ℕ) :
    1 + (stage κ d U lll n j).gates.length ≤ (1 + m) ^ j * (1 + (lll ⟨n⟩).gates.length) := by
  induction j with
  | zero => rw [stage, length_gates_shortenOutput, pow_zero, one_mul]
  | succ j ih =>
    grw [stage, length_gates_shortenOutput, grows j, pow_succ', mul_assoc, ← ih]
    nlinarith

private theorem poly_φ (hn : PolyU Γ n) : PolyU Γ fun i => (2 * n i + 4) ^ d :=
  (((Poly.un_const 2).un_mul hn).un_add (.un_const 4)).un_pow d

private theorem le_φ (one : 1 ≤ d) (n : ℕ) : n ≤ (2 * n + 4) ^ d :=
  le_trans (by omega) (Nat.le_self_pow (by omega) _)

private theorem acted_shorten (hκ : 2 ≤ κ) {line V} (hn : PolyU Γ n) (hb : PolyU Γ b)
    (large : ∀ i, largeF κ (cMove κ) n₀ ≤ n i)
    (pre : ∀ i, SolvesUpTo (V i) (SIVP (n i) (2 ^ seqF κ (cMove κ) (n i) (j i))) (b i) ∧ (V i).inputQubits = b i)
    (hV : Poly Γ V) : Acted given Γ (fun _ => []) (fun _ => 0)
      (fun i => .step line (shortenOutput (G := G) (n i) (b i) (V i))) fun i => shortenOutput (n i) (b i) (V i) :=
  .step _ ((narrow_seqF hκ hn large hb j).lin_output.quick .refl (.const 0) pre (.small hV))

variable (hκ : 2 ≤ κ) (step : Steps κ n₀ given d (stepText room (cMove κ) par move) U) (one : 1 ≤ d)
  (built : Built (G := G) (.of UnaryNumber)
    (fun n V => Implements V (SIVP n.n (2 ^ ((n.n + 1) / 2))) ((2 * n.n + 4) ^ d) 1 ∧ V.inputQubits = (2 * n.n + 4) ^ d)
      lll)
include hκ step one built

private theorem stage_spec {n : ℕ} (large : largeF κ (cMove κ) n₀ ≤ n) (j : ℕ) :
    ImplementsSolver (stage κ d U lll n j) (SIVP n (2 ^ seqF κ (cMove κ) n j)) ((2 * n + 4) ^ d) ∧
      Neat ((2 * n + 4) ^ d) (64 * ((2 * n + 4) ^ d + n) ^ 3) (stage κ d U lll n j) := by
  have cut j :=
    (narrow_seqF (Γ := .of Unit) hκ (.const (UnaryNumber.mk n)) (fun _ => large)
      (poly_φ (d := d) (.const (UnaryNumber.mk n)))
    fun _ => j).lin_output.post (G := G) ()
  induction j with
  | zero => exact cut 0 _ ((built.post ⟨n⟩).imp_left (·.solver.2))
  | succ j ih =>
    have next := step.post ⟨((⟨n⟩, ⟨_⟩), ⟨_⟩), ⟨large, inStep_seqF hκ large⟩, le_φ one n⟩ _ ih.1
    exact cut (j + 1) _ ⟨seqF_succ ▸ next.1.solver.2, next.2⟩

/-- Proof of P03 Theorem 21.2, «The iteration»: `1 + |𝒱_i| ≤ (2 φ₁(φ₁(n)))^i (1 + |𝒱₀|)` for `i < I`, and
`|𝒱_I| ≤ φ₁(b) (2 φ₁(φ₁(n)))^(I-1) (1 + |𝒱₀|)`. -/
theorem gates_le : ∃ᵈ e : ℕ, d ≤ e ∧ let φ₁ (x : ℕ) := (2 * x + 4) ^ e
    ∀ n, largeF κ (cMove κ) n₀ ≤ n →
      (∀ j, 1 + (stage κ d U lll n j).gates.length ≤ (2 * φ₁ (φ₁ n)) ^ j * (1 + (lll ⟨n⟩).gates.length)) ∧
      ∀ b, n ≤ b → (lastStage κ d U lll n b).gates.length ≤
        φ₁ b * (2 * φ₁ (φ₁ n)) ^ stepsF κ n * (1 + (lll ⟨n⟩).gates.length) := by
  obtain ⟨m, hm, gates⟩ := step.gates
  obtain ⟨e, m_le⟩ := hm.exists_le
  refine ⟨2 * e + d, Nat.le_add_left .., fun n large => ?_⟩
  have one_step (j b) (le : n ≤ b) : (U (⟨n⟩, ⟨seqF κ (cMove κ) n j⟩) b (stage κ d U lll n j)).gates.length ≤
      (2 * b + 4) ^ (2 * e + d) * (1 + (stage κ d U lll n j).gates.length) := by
    have mem : AtStep κ n₀ (⟨n⟩, ⟨seqF κ (cMove κ) n j⟩) := ⟨large, inStep_seqF hκ large⟩
    have parts : leafCount ((UnaryNumber.mk n, UnaryNumber.mk (seqF κ (cMove κ) n j)), UnaryNumber.mk b) =
        leafCount (UnaryNumber.mk n, UnaryNumber.mk (seqF κ (cMove κ) n j)) + (b + 1) :=
          congrArg (_ + ·) (BinaryTree.size_ofUnary b)
    have short : leafCount ((UnaryNumber.mk n, UnaryNumber.mk (seqF κ (cMove κ) n j)), UnaryNumber.mk b) + 2 ≤
        (2 * b + 4) ^ 2 := by
      nlinarith [mem.short le]
    refine (gates ⟨(_, ⟨b⟩), mem, le⟩ _ (stage_spec hκ step one built large j).1).trans (Nat.mul_le_mul_right _ ?_)
    calc _ ≤ (leafCount ((UnaryNumber.mk n, UnaryNumber.mk (seqF κ (cMove κ) n j)), UnaryNumber.mk b) + 2) ^ e :=
          m_le ⟨(_, ⟨b⟩), mem, le⟩
      _ ≤ ((2 * b + 4) ^ 2) ^ e := Nat.pow_le_pow_left short e
      _ ≤ (2 * b + 4) ^ (2 * e + d) := (pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))
  have factor_le : (2 * (2 * n + 4) ^ d + 4) ^ (2 * e + d) ≤ (2 * (2 * n + 4) ^ (2 * e + d) + 4) ^ (2 * e + d) := by
    gcongr; omega
  have pos : 1 ≤ (2 * (2 * n + 4) ^ (2 * e + d) + 4) ^ (2 * e + d) := Nat.one_le_pow _ _ (by omega)
  have before j := (gates_stage_le (κ := κ) (d := d) (U := U) (lll := lll)
    (fun j => (one_step j _ (le_φ one n)).trans (Nat.mul_le_mul_right _ factor_le)) j).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ((Nat.add_le_add_right pos _).trans_eq (two_mul _).symm) _))
  refine ⟨before, fun b le => ?_⟩
  rw [lastStage, length_gates_shortenOutput]
  exact (one_step _ b le).trans ((Nat.mul_le_mul_left _ (before _)).trans_eq (mul_assoc ..).symm)

/-- The size of `𝒱_i` is `O(|𝒱_i|)` plus a polynomial, hence `n^O(log n)`. -/
private theorem small_stage (hn : PolyU Γ n) (large : ∀ i, largeF κ (cMove κ) n₀ ≤ n i)
    (big : PBd Γ fun i => n i ^ (2 * κ * Nat.clog 2 (n i))) :
    Small Γ (fun _ => QuantumCircuit G) fun i W => ∃ j ≤ stepsF κ (n i), W = stage κ d U lll (n i) j := by
  obtain ⟨k, hk, gate⟩ := Gates.Bounded.exists_bound (G := G)
  obtain ⟨c, hc, bits⟩ := QuantumCircuit.exists_leafCount_le (G := G)
  let Δ := Ctx.of {n : UnaryNumber // largeF κ (cMove κ) n₀ ≤ n.n}
  have hm : PolyU Δ (·.1.n) := Poly.self.val
  obtain ⟨e, -, growth⟩ := gates_le hκ step one built
  have factor := (PBd.const 2).mul (poly_φ (d := e) (poly_φ (d := e) hm)).bd
  have neat {n} (large : largeF κ (cMove κ) n₀ ≤ n) j : (stage κ d U lll n j).size ≤
      ((2 * n + 4) ^ d + 64 * ((2 * n + 4) ^ d + n) ^ 3 + (k + 1)) * (1 + (stage κ d U lll n j).gates.length) := by
    refine ((stage_spec hκ step one built large j).2.size k fun g => (gate g).1).trans ?_
    generalize (2 * n + 4) ^ d + 64 * ((2 * n + 4) ^ d + n) ^ 3 = r
    nlinarith [Nat.zero_le (r * (stage κ d U lll n j).gates.length)]
  have forget : Γ.Le Δ fun i => ⟨⟨n i⟩, large i⟩ := le_sub hn large
  have time i : (Δ.sz ⟨⟨n i⟩, large i⟩ + 2) ^ stepsF κ (n i) ≤ n i ^ (2 * κ * Nat.clog 2 (n i)) := by
    rw [show Δ.sz ⟨⟨n i⟩, large i⟩ = n i + 1 from BinaryTree.size_ofUnary _]
    logs [stepsF, thousand_le (large i), n i + 1 + 2 ≤ n i ^ 2]
  have first : PBd Γ fun i => leafCount (lll ⟨n i⟩) := (built.lng.size.bd (.const 0)).le (Ctx.Le.call hn)
  have φ := (poly_φ (d := d) hn).bd
  have size := ((φ.add ((PBd.const 64).mul ((φ.add hn.bd).pow 3))).add (hk.add (.const 1))).mul
    ((factor.pow_via _ (big.of_le time)).mul ((PBd.const 1).add first))
  refine .of_le ((hc.mul (size.add (.const 1))).mul (size.add (.const 2))) ?_
  rintro i _ ⟨j, hj, rfl⟩
  refine (bits _).trans ?_
  grw [Nat.log2_le_self, neat (large i), (growth _ (large i)).1 j, length_gates_le, QuantumCircuit.size_le_leafCount,
    hj]

/-- One step is carried out. -/
private theorem acted_step {s : Γ.ι → ℕ × QuantumCircuit G} (hn : PolyU Γ n) (hb : PolyU Γ b) (hs : Poly Γ s)
    (large : ∀ i, largeF κ (cMove κ) n₀ ≤ n i) (le : ∀ i, n i ≤ b i)
    (e : ∀ i, s i = (seqF κ (cMove κ) (n i) (j i), stage κ d U lll (n i) (j i))) :
    Acted given Γ (fun _ => []) (fun _ => 0) (fun i => stepText room (cMove κ) par move (n i) (s i).1 (b i) (s i).2)
      (fun i => U (⟨n i⟩, ⟨(s i).1⟩) (b i) (s i).2) ∧
    ∀ i, Implements (U (⟨n i⟩, ⟨(s i).1⟩) (b i) (s i).2) (SIVP (n i) (2 ^ seqF κ (cMove κ) (n i) (j i + 1))) (b i)
      (3 / 4) ∧ (U (⟨n i⟩, ⟨(s i).1⟩) (b i) (s i).2).inputQubits = b i := by
  have pre i : (AtStep κ n₀ (⟨n i⟩, ⟨(s i).1⟩) ∧ n i ≤ b i) ∧ StepFrom d (⟨n i⟩, ⟨(s i).1⟩) (s i).2 :=
    e i ▸ ⟨⟨⟨large i, inStep_seqF hκ (large i)⟩, le i⟩, (stage_spec hκ step one built (large i) _).1⟩
  have hf : PolyU Γ fun i => (s i).1 := .of_le hs.fst hn fun i => (pre i).1.1.f_le
  refine ⟨step.acts (le_sub ((hn.mk hf).mk hb) fun i => (pre i).1) (.const 0) (fun i => (pre i).2)
    (.small hs.snd), fun i => ?_⟩
  have := step.post ⟨((⟨n i⟩, ⟨(s i).1⟩), ⟨b i⟩), (pre i).1⟩ _ (pre i).2
  rwa [seqF_succ, show seqF κ (cMove κ) (n i) (j i) = (s i).1 by rw [e]]

/-- The circuits `𝒱_i` are computed; the registers are shortened after each step. -/
private theorem acted_iteration (hn : PolyU Γ n) (hb : PolyU Γ b) (large : ∀ i, largeF κ (cMove κ) n₀ ≤ n i)
    (le : ∀ i, n i ≤ b i) (big : PBd Γ fun i => n i ^ (2 * κ * Nat.clog 2 (n i))) :
    Acted given Γ (fun _ => []) (fun _ => 0)
      (fun i => iteration room κ (cMove κ) par move ((2 * n i + 4) ^ d) (lll ⟨n i⟩) (n i) (b i))
      (fun i => lastStage κ d U lll (n i) (b i)) ∧ ∀ i, Implements (lastStage κ d U lll (n i) (b i))
        (SIVP (n i) (2 ^ seqF κ (cMove κ) (n i) (stepsF κ (n i) + 1))) (b i) (3 / 4) := by
  let S i j := (seqF κ (cMove κ) (n i) j, stage κ d U lll (n i) j)
  let next i (s : ℕ × QuantumCircuit G) (_ : ℕ) := (nextF κ (cMove κ) (n i) s.1,
    shortenOutput (n i) ((2 * n i + 4) ^ d) (U (⟨n i⟩, ⟨s.1⟩) ((2 * n i + 4) ^ d) s.2))
  have fold i (u : List ℕ) : u.foldl (next i) (S i 0) = S i u.length := by
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u _ ih =>
      rw [List.foldl_concat, ih, List.length_append]
      exact Prod.ext seqF_succ.symm rfl
  have short : Small Γ (fun _ => ℕ × QuantumCircuit G) fun i s =>
      ∃ u, u <+: .range (stepsF κ (n i)) ∧ s = u.foldl (next i) (S i 0) := by
    refine ((Small.nat_le hn.toPoly).prod (small_stage hκ step one built hn large big)).mono ?_
    rintro i _ ⟨u, pre, rfl⟩
    exact fold i u ▸ ⟨seqF_le hκ (large i), u.length, by simpa using pre.length_le, rfl⟩
  let last i := (List.range (stepsF κ (n i))).foldl (next i) (S i 0)
  have reached i : last i = S i (stepsF κ (n i)) := (fold i _).trans (by rw [List.length_range])
  refine ⟨Acted.congr (a := fun i => shortenOutput (n i) (b i) (U (⟨n i⟩, ⟨(last i).1⟩) (b i) (last i).2)) ?_
    (fun _ => rfl) fun i => by rw [reached, lastStage], fun i => ?_⟩
  · refine .first (.step _ (built.lng.le (.call hn))) fun start => .first (acted_shorten hκ (j := fun _ => 0)
      hn.weaken (poly_φ hn.weaken) (fun _ => large _) (fun _ => (built.post _).imp_left (·.solver.2)) start)
      fun start => ?_
    let Δ := (Γ.ext _ fun i V => V = lll ⟨n i⟩).ext _ fun p V => V = (S p.1 0).2
    refine .first (Δ := Δ) (a := fun p => last p.1.1) (.forEach (v := fun p : Δ.ι => next p.1.1)
      (polyU_stepsF hn).weaken.weaken.list_range
      (((hn.toPoly.nat_add (.const 1)).nat_div (.const 2)).weaken.weaken.mk start) short.weaken.weaken ?_)
      fun final => ?_
    · let R := Δ.ext (fun _ => ℕ × ℕ × QuantumCircuit G) fun p q =>
        ∃ u r, .range (stepsF κ (n p.1.1)) = u ++ q.1 :: r ∧ q.2 = u.foldl (next p.1.1) (S p.1.1 0)
      have hn' : PolyU R fun p => n p.1.1.1 := hn.weaken.weaken.weaken
      have state : Poly R (·.2.1.2) := Poly.var.snd
      obtain ⟨run, solved⟩ := acted_step hκ step one built (j := fun p : R.ι => p.2.2.choose.length) hn'
        (poly_φ hn') state (fun _ => large _) (fun _ => le_φ one _) fun p =>
          p.2.2.choose_spec.choose_spec.2.trans (fold ..)
      exact run.first fun hV => .first (.step _ (.small (poly_nextF hn'.weaken state.fst.weaken))) fun hf => .first
        (acted_shorten hκ hn'.weaken.weaken (poly_φ hn'.weaken.weaken) (fun _ => large _)
          (fun p => (solved p.1.1).imp_left (·.solver.2)) hV.weaken) fun hV' => .pure (.small (hf.weaken.mk hV'))
    · have hn' : PolyU (Δ.ext _ fun p s => s = last p.1.1) fun p => n p.1.1.1 := hn.weaken.weaken.weaken
      obtain ⟨run, solved⟩ := acted_step hκ step one built hn' hb.weaken.weaken.weaken final (fun _ => large _)
        (fun _ => le _) fun _ => reached _
      exact run.first fun hV => acted_shorten hκ hn'.weaken hb.weaken.weaken.weaken.weaken (fun _ => large _)
        (fun p => (solved p.1).imp_left (·.solver.2)) hV
  · have whole := step.post ⟨((⟨n i⟩, ⟨_⟩), ⟨b i⟩), ⟨large i, inStep_seqF hκ (large i)⟩, le i⟩ _
      (stage_spec hκ step one built (large i) (stepsF κ (n i))).1
    have cut := Implements.resize whole.1.2.1 (seqF_succ ▸ whole.1.2.2)
      ((narrow_seqF hκ hn large hb fun i => stepsF κ (n i) + 1).fit i)
    exact (congrArg (fun a => Implements (QuantumCircuit.resize _ a _).trim _ _ _) whole.2).mpr cut

/-- The solver that is handed over: the last circuit of the iteration, or an exact solver for small `n`. -/
private theorem exists_last (hn : PolyU Γ n) (hb : PolyU Γ b) (le : ∀ i, n i ≤ b i)
    (big : PBd Γ fun i => n i ^ (2 * κ * Nat.clog 2 (n i))) : ∃ t C, Acted given Γ (fun _ => []) (fun _ => 0) t C ∧
      ∀ i, Implements (C i) (SIVP (n i) (2 ^ lastF κ n₀ (n i) : ℚ)) (b i) (3 / 4) ∧
        (¬largeF κ (cMove κ) n₀ ≤ n i → ∃ V, t i = .pure V) ∧ (largeF κ (cMove κ) n₀ ≤ n i →
          t i = iteration room κ (cMove κ) par move ((2 * n i + 4) ^ d) (lll ⟨n i⟩) (n i) (b i)) := by
  obtain ⟨large, solves⟩ := acted_iteration (Γ := Γ.sub fun i => largeF κ (cMove κ) n₀ ≤ n i) hκ step one built
    hn.weakenSub hb.weakenSub (·.2) (fun z => le z.1) big.weakenSub
  obtain ⟨C', small⟩ := built_exact_sivp (G := G) (Γ := Γ.sub fun i => ¬largeF κ (cMove κ) n₀ ≤ n i) hn.weakenSub
    hb.weakenSub fun z => (not_le.1 z.2).le
  refine ⟨_, _, .dite (Δ := Γ) (x := fun i _ => lastStage κ d U lll (n i) (b i)) (x' := fun i e => C' ⟨i, e⟩)
    (u := fun i _ => iteration room κ (cMove κ) par move ((2 * n i + 4) ^ d) (lll ⟨n i⟩) (n i) (b i))
    (u' := fun i e => .pure (C' ⟨i, e⟩)) ((Poly.const _).nat_le hn.toPoly) large (.pure small.lng), fun i => ?_⟩
  by_cases e : largeF κ (cMove κ) n₀ ≤ n i
  · simp only [e, dite_true]
    exact ⟨by simpa [lastF, e] using solves ⟨i, e⟩, (absurd trivial ·), fun _ => trivial⟩
  · simp only [e, dite_false]
    exact ⟨(small.post ⟨i, e⟩).mono (sub_SIVP (mod_cast Nat.one_le_two_pow)) le_rfl (by norm_num),
      fun _ => ⟨_, rfl⟩, nofun⟩

end

/-! ## The algorithms -/

section
variable {ι : Type} {I J V W : ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (J i)] [∀ i, Enc (W i)]

/-- The program is given an instance. -/
abbrev Posed (A : ∀ i, Search (I i) fun _ => V i) : Ctx :=
  told (ι := Σ i, {x // (A i).IsInstance x}) (fun _ => 0) fun z => z.2.1

/-- The same, with time polynomial also in `u`. -/
abbrev PosedSlow (A : ∀ i, Search (I i) fun _ => V i) (u : ι → ℕ) : Ctx :=
  Tape.shown (ι := Σ i, {x // (A i).IsInstance x}) (fun z => z.2.1) fun z => u z.1 + leafCount z.2.1

private theorem poly_posedSlow {A : ∀ i, Search (I i) fun _ => V i} {u} : Poly (PosedSlow A u) fun z => z.2.1 :=
  ⟨.inp, PBd.sz.of_le fun _ => Nat.le_add_left ..⟩

private theorem le_posed {A : ∀ i, Search (I i) fun _ => V i} {φ : Γ.ι → (Posed A).ι} (h : Poly Γ fun j => (φ j).2.1) :
    Γ.Le (Posed A) φ := ((Poly.const (UnaryNumber.mk 0)).mk h).le_given

/-- CLOSING. The circuit is written by a text that calls `S`, handed over, and run for each query; its gates are
compiled to the gates of the machine. -/
theorem exists_qtime_after [∀ i, Enc (V i)] [∀ i, Enc.Injective (I i)] [∀ i, Enc.Injective (V i)] [∀ i, Dec (W i)]
    {X : Type} [Enc X] {A : ∀ i, Search (I i) fun _ => V i} {B : ∀ i, Search (J i) fun _ => W i} {u : ι → ℕ} {g r}
    {given : Given G X} {S} {Good : ℕ → (Posed A).ι → Alg (callSig X G) (QuantumCircuit G) → Prop} (spec : given.Spec S)
    (hu : PolyU (PosedSlow A u) fun z => u z.1) (h : Rdx (Posed A) (fun z => A z.1) (fun z => B z.1) g r)
    (hg : PolyU (Posed A) g) (hd : PolyDec (Posed A) fun z => W z.1) (total : ∀ i, (B i).Total)
    (built : ∀ k ≥ 1, ∃ t C, Acted given (PosedSlow A u) (fun _ => []) (fun _ => 0) t C ∧
      ∀ z, Implements (C z) (B z.1) ((bitSize z.2.1 + 2) ^ k) (3 / 4) ∧ Good k z (t z)) :
    ∃ᵈ (w : Tape.Source × Tape.Source) (s : MadeQ) (D : ℕ), ∃ k ≥ 1, ∀ i x (hx : (A i).IsInstance x),
      let P := w.1.onQ (w.2.detWith S) s.qalg
      QuantumTime P x ((u i + leafCount x + 2) ^ (D * (S.length.size + 1)) : ℕ) ((A i).IsSolution x) (2 / 3) ∧
      ∃ t, Good k ⟨i, x, hx⟩ t ∧ ∃ C : QuantumCircuit G,
        HandsOver P x s.qalg (x, C) (V i) (shownWith S t · (some C)) ∧ s.qalg.FollowsOver (2⁻¹ ^ bitSize x) C 0 (x, C)
          (.asking (solBd (g ⟨i, x, hx⟩)) (r ⟨i, x, hx⟩ x)) := by
  have hx : Poly (Posed A) fun z => z.2.1 := PolyT.tl Poly.given
  have fast : Fast (Posed A) (fun z => solBd (g z)) fun z => r z z.2.1 :=
    ⟨h.call .refl hx (·.2.2), polyU_solBd hg.weaken .var, hd.weaken⟩
  obtain ⟨n, hn, bound⟩ := exists_query_bound fast
  obtain ⟨k, hk⟩ := hn.exists_le
  have le_s (z : (Posed A).ι) : n z ≤ (bitSize z.2.1 + 2) ^ (2 * k + 1) :=
    have short : leafCount z.2.1 ≤ bitSize z.2.1 := leafCount_le_length_bitsOf _
    calc n z ≤ (1 + leafCount z.2.1 + 2) ^ k := hk z
      _ ≤ ((bitSize z.2.1 + 2) ^ 2) ^ k := Nat.pow_le_pow_left (by nlinarith) k
      _ ≤ _ := (pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  obtain ⟨t, C, writes, hC⟩ := built (2 * k + 1) (Nat.le_add_left ..)
  let Θ := told (fun _ => 0) fun z : (Posed A).ι => (z.2.1, C z)
  have handed : Poly Θ fun z => (z.2.1, C z) := PolyT.tl Poly.given
  let Δ := Θ.ext _ fun z D => D = C z
  have kept : Poly Δ fun j => C j.1 := Poly.var.congr fun j => j.2.2
  have known : Δ.Le (Posed A) (·.1) := le_posed handed.fst.weaken
  have runs := (fast.le known).hole kept.circuit_a kept.circuit_o
    fun j => (bound j.1).1.trans (Nat.cast_le.2 (le_s j.1))
  have once : HFast (Δ.all fun j => J j.1.1) (fun p => (C p.1.1).inputQubits) (fun p => (C p.1.1).outputQubits)
      (fun _ => 1)
      (fun _ => 1) fun p => Hole.ask (O := fun _ => W p.1.1.1) (C p.1.1).inputQubits (C p.1.1).outputQubits p.2.1 :=
    .runs kept.circuit_o.weaken (brisk_runOn kept.circuit_a.weaken kept.circuit_o.weaken .var
      (poly_readOut (hd.le known.ext.ext.under) .var)) (fun _ => asks_runOn _ _)
      fun _ => (total_runOn _ _).trans_eq Nat.cast_one.symm
  obtain ⟨_, -, events⟩ := once.events
  obtain ⟨P, returns⟩ := exists_returns (c := fun z => (bitSize z.2.1 + 2) ^ (2 * k + 1)) (x := fun z => (z.2.1, C z))
    (t := fun z => (r z z.2.1).subst (Hole.query (C z).inputQubits (C z).outputQubits (solBd (g z)))) runs (.const 1)
    handed.fst.bitsOf.un_length handed.snd fun z => (hC z).1.2.1
  obtain ⟨w, D, hands⟩ := writes.exists_qtime (δ := fun z => V z.1) poly_posedSlow.leafCount
    (hu.un_add poly_posedSlow.un_leafCount) spec (z := fun z D => (z.2.1, D)) (fun _ _ _ e => congrArg Prod.snd e)
    fun _ => id
  refine ⟨w, P, D * (P.C + P.e + 1), _, Nat.le_add_left .., fun i x hx =>
    (hands P.qalg ⟨i, x, hx⟩ _ _ ?_).imp_right fun handsOver => ⟨_, (hC ⟨i, x, hx⟩).2, _, handsOver,
      (returns ⟨i, x, hx⟩).2 _ (.asking _ _)⟩⟩
  refine (returns ⟨i, x, hx⟩).1 _ fun μ hμ => hμ.le_pr (by norm_num) ?_
  refine risk_via_all (fun q => ⟨_, events ⟨⟨⟨i, x, hx⟩, _, rfl⟩, q, trivial⟩⟩) fun 𝒪 noisy =>
    prob_le_of_short (total i)
    (fun q asked => ((bound ⟨i, x, hx⟩).2 q asked).trans (le_s _)) (fun 𝒪 solves => h.prob ⟨i, x, hx⟩ 𝒪 solves x hx)
    fun q hq short => ?_
  have near := (noisy q).tv_le (once.wf ⟨⟨⟨i, x, hx⟩, _, rfl⟩, q, trivial⟩)
    ((dist_runOn_orc (O := fun _ => W i) _ q).hole_once (asks_runOn _ q))
  have exact := (hC ⟨i, x, hx⟩).1.2.2 q hq short
  rw [QuantumCircuit.orc_box] at near
  have close : (B i).wins q _ ≤ (B i).wins q (𝒪 q) + tolerance :=
    (PMF.pr_le_add_tv ..).trans (add_le_add_right ((PMF.tv_comm ..).trans_le near) _)
  have room : (tolerance : ℝ) = 1 / 100 := rfl
  linarith

end

/-- A polynomial in `n^(k ⌈lg n⌉)` and the length of the input is `n^O(log n)` times a polynomial in the size. -/
private theorem QuasiSolves.of_pow {P} {n k D E : ℕ} {β : Type} [Enc β] {A : Search (RatMatrix n n) fun _ => β}
    (pos : 1 ≤ n) (hE : 2 * (k + 1) * D ≤ E)
    (h : ∀ B, A.IsInstance B → QuantumTime P B ((n ^ (k * Nat.clog 2 n) + leafCount B + 2) ^ D : ℕ) (A.IsSolution B)
      (2 / 3)) :
    QuasiSolves P E A := fun B hB => by
  refine (h B hB).mono (Nat.cast_le.2 ?_) (fun _ => id) le_rfl
  have one : 1 ≤ n ^ (k * Nat.clog 2 n) := Nat.one_le_pow _ _ pos
  have short : leafCount B ≤ bitSize B := leafCount_le_length_bitsOf B
  calc (n ^ (k * Nat.clog 2 n) + leafCount B + 2) ^ D ≤ ((n ^ (k * Nat.clog 2 n) * (bitSize B + 2)) ^ 2) ^ D :=
        Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_right (bitSize B + 2) one]) D
    _ ≤ _ := by logs

/-- A solution is computed without the oracle and recorded. -/
private theorem rdx_recorded {J V W : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enc (V i)] [∀ i, Enc (W i)]
    {A : ∀ i, Search (RatMatrix (n i) (n i)) fun _ => V i} {B : ∀ i, Search (J i) fun _ => W i} {g}
    {f : ∀ i, RatMatrix (n i) (n i) → V i} (hf : Poly (Γ.ext _ fun i => (A i).IsInstance) fun p => f p.1 p.2.1)
    (sol : ∀ i x, (A i).IsInstance x → (A i).IsSolution x (f i x)) :
    Rdx Γ A B g fun i x => .step [21, 2, 0] (some (f i x)) :=
  ⟨.step _ hf.some, fun _ _ _ _ => .step, (Reduction.pure (B := B) hf sol).wins, fun _ _ => id⟩

omit [Gates.Matrices G] [Gates.Lawful G] [Gates.Kitted G] in
/-- A first stage that only returns a circuit shows no event. -/
private theorem handsOver_of_pure {α γ β X : Type} [Enc α] [Enc γ] [Enc β] [Enc X] {P S Q} {x : α} {y : γ}
    {V V' : QuantumCircuit G} (h : HandsOver P x Q y β (shownWith (G := G) (X := X) S (.pure V) · (some V'))) :
    HandsOver P x Q y β :=
  fun B hB => (h B hB).imp fun _ => .imp_right (·.mono fun _ a _ ⟨l₁, l₂, e, first, rest⟩ output =>
    ⟨a, Behavior.to_loose ⟨l₁, l₂, e, (Alg.shown_pure.1 first).1, rest⟩, output⟩)

/-- SVP is solved with the help of the last solver, and exactly for small `n`. -/
private theorem rdx_svp_lastF (hκ : 2 ≤ κ) (hn : PolyU Γ n) (pos : ∀ i, 1 ≤ n i) :
    Rdx Γ (fun i => SVP (n i) (n i ^ (2 * expF κ + 7)))
    (fun i => SIVP (n i) (2 ^ lastF κ n₀ (n i) : ℚ)) (fun i => ceilLog (2 ^ lastF κ n₀ (n i) : ℚ)) fun i B =>
      if largeF κ (cMove κ) n₀ ≤ n i then svpSivp (2 ^ lastF κ n₀ (n i)) B
      else .step [21, 2, 0] (some (Mic08.exactSVP B)) := by
  refine .ite ((Poly.const _).nat_le hn.toPoly) ((rdx_svpSivp hn.weakenSub
    ((Poly.const 2).rat_pow (polyU_lastF hκ hn)).weakenSub (fun _ => one_le_pow₀ one_le_two)
    fun z => thousand_le z.2).mono (fun z => sub_SVP ?_) fun _ => .refl _) (rdx_recorded ?_ fun z B hB => ?_)
  · calc _ ≤ (n z.1 : ℝ) ^ 7 * (2 ^ lastF κ n₀ (n z.1) : ℚ) ^ 2 := hatG_le_pow (thousand_le z.2)
      _ ≤ n z.1 ^ 7 * (n z.1 ^ expF κ) ^ 2 := by push_cast; grw [two_pow_lastF_le hκ (pos _)]
      _ = n z.1 ^ (2 * expF κ + 7) := by ring
  · exact Mic08.poly_exactSVP hn.weakenSub.weaken hn.weakenSub.weaken
      (pbd_two_pow _ fun z => (not_le.1 z.1.2).le) .var fun z => z.2.2
  · exact (sub_SVP (one_le_pow₀ (mod_cast pos _)) B hB).2 _ (Mic08.exactSVP_sol hB (pos _))

/-- The same for SIVP. -/
private theorem rdx_sivp_lastF (hκ : 2 ≤ κ) (hn : PolyU Γ n) (pos : ∀ i, 1 ≤ n i) :
    Rdx Γ (fun i => SIVP (n i) (n i ^ (2 * expF κ + 7)))
    (fun i => SIVP (n i) (2 ^ lastF κ n₀ (n i) : ℚ)) (fun i => ceilLog (2 ^ lastF κ n₀ (n i) : ℚ)) fun i B =>
      if largeF κ (cMove κ) n₀ ≤ n i then query B else .step [21, 2, 0] (some (Mic08.exactSIVP B)) := by
  refine .ite ((Poly.const _).nat_le hn.toPoly) ((Rdx.refl
    (polyU_ceilLog ((Poly.const 2).rat_pow (polyU_lastF hκ hn)).weakenSub) fun _ =>
      fits_SIVP ratCast_le_two_pow_ceilLog).mono (fun z => sub_SIVP ?_) fun _ => .refl _)
        (rdx_recorded ?_ fun z B hB => ?_)
  · push_cast
    exact (two_pow_lastF_le hκ (pos _)).trans (pow_le_pow_right₀ (mod_cast pos _) (by omega))
  · exact Mic08.poly_exactSMP hn.weakenSub.weaken hn.weakenSub.weaken
      (pbd_two_pow _ fun z => (not_le.1 z.1.2).le) .var fun z => z.2.2
  · exact (sub_SIVP (one_le_pow₀ (mod_cast pos _)) B hB).2 _ (Mic08.exactSIVP_sol hB)

omit [Gates.Kitted G]
variable [Gates.Turned G]

/-- «The iteration»: the circuits are computed step by step, with calls of the reduction, and run. -/
theorem ImprovesWith.exists_qalg (hκ : 2 ≤ κ) {ε c : ℝ} {M M' : Crypto.Prog Empty Empty} {C d' : ℕ}
    (h : ImprovesWith G ε c n₀ N g M C M' d') (hc : 1 ≤ c) (le : c ≤ κ) (hε : 2 / κ ≤ ε) :
    ∃ᵈ (d : ℕ) (e : ℕ) (E : ℕ) (w : Tape.Source) (r₁ : Tape.Source × Tape.Source) (r₂ : Tape.Source × Tape.Source)
      (s : MadeQ × MadeQ), IteratedBy G κ (cMove κ) n₀ d (fun i => (N i, g i)) (e * (M'.length.size + 1)) M'
        cB cRound (2 * expF κ + 7) (E * (M'.length.size + 1)) w.detWith (fun A => r₁.1.onQ (r₁.2.detWith A) s.1.qalg)
        (fun A => r₂.1.onQ (r₂.2.detWith A) s.2.qalg) s.1.qalg s.2.qalg := by
  obtain ⟨_, _⟩ := exists_turnsIn G
  obtain ⟨w, d, e, one, given, room, move, U, spec, step, stepRuns⟩ := h.exists_step hκ hc le hε
  obtain ⟨lll, start⟩ := built_lll (G := G) (Γ := .of UnaryNumber) (n := (·.n)) Poly.self (poly_φ (d := d) Poly.self)
  have first := start.le .refl fun _ _ => And.left
  let a := 2 * expF κ + 7
  let u (n : {n : ℕ // 1 ≤ n}) := n.1 ^ (2 * κ * Nat.clog 2 n)
  let Γ := Posed (fun n : {n : ℕ // 1 ≤ n} => SIVP n.1 (n.1 ^ a))
  let Λ := PosedSlow (fun n : {n : ℕ // 1 ≤ n} => SIVP n.1 (n.1 ^ a)) u
  let Large (z : Γ.ι) := largeF κ (cMove κ) n₀ ≤ z.1.1
  let iterate (n : ℕ) := iteration room κ (cMove κ) (fun i => (N i, g i)) move ((2 * n + 4) ^ d) (lll ⟨n⟩) n
  let Good (k : ℕ) (z : Γ.ι) text :=
    (¬Large z → ∃ V, text = .pure V) ∧ (Large z → text = iterate z.1 ((bitSize z.2.1 + 2) ^ k))
  have input : Poly Γ _ := Poly.given
  have hn : PolyU Γ (·.1.1) := input.snd.enum_of_matrix.un
  have slow : Λ.Le Γ id := le_posed poly_posedSlow
  have rank : PolyU Λ (·.1.1) := hn.le slow
  have base : PolyU Λ fun z => u z.1 :=
    .of_bd (rank.toPoly.nat_pow ((Poly.un_const _).un_mul ((Poly.const 2).un_clog rank.toPoly)))
      (PBd.sz.of_le fun _ => Nat.le_add_right ..)
  have hg := polyU_ceilLog ((Poly.const 2).rat_pow (polyU_lastF (n₀ := n₀) hκ hn))
  have built k (hk : k ≥ 1) : ∃ t C, Acted given Λ (fun _ => []) (fun _ => 0) t C ∧
      ∀ z, Implements (C z) (SIVP z.1 (2 ^ lastF κ n₀ z.1 : ℚ)) ((bitSize z.2.1 + 2) ^ k) (3 / 4) ∧ Good k z (t z) := by
    have hs : PolyU Γ fun z => (bitSize z.2.1 + 2) ^ k := (input.snd.bitsOf.un_length.un_add (.un_const 2)).un_pow k
    have rank_le (z : Γ.ι) : z.1.1 ≤ (bitSize z.2.1 + 2) ^ k :=
      calc z.1.1 ≤ bitSize z.2.1 := (dim_le_leafCount z.2.1.row).trans (leafCount_le_length_bitsOf _)
        _ ≤ _ := (Nat.le_add_right ..).trans (Nat.le_self_pow (by omega) _)
    exact exists_last hκ step one first rank (hs.le slow) rank_le base.bd
  have dec : PolyDec Γ fun z => Family z.1 := polyDec_vecs (.fin hn) (.fin hn)
  have total (n : {n : ℕ // 1 ≤ n}) : (SIVP n (2 ^ lastF κ n₀ n : ℚ)).Total := total_SIVP (mod_cast Nat.one_le_two_pow)
  obtain ⟨r₁, s₁, D₁, k₁, pos₁, runs₁⟩ :=
    exists_qtime_after spec base (by exact rdx_sivp_lastF hκ hn (·.1.2)) hg dec total built
  obtain ⟨r₂, s₂, D₂, k₂, pos₂, runs₂⟩ := exists_qtime_after (A := fun n : {n : ℕ // 1 ≤ n} => SVP n.1 (n.1 ^ a))
    (B := fun n => SIVP n.1 (2 ^ lastF κ n₀ n : ℚ)) (u := u) (Good := Good) spec base
    (by exact rdx_svp_lastF hκ hn (·.1.2)) hg dec total built
  have exponent {D : ℕ} (le : D ≤ D₁ + D₂) :
      2 * (2 * κ + 1) * (D * (M'.length.size + 1)) ≤ 2 * (2 * κ + 1) * (D₁ + D₂) * (M'.length.size + 1) := by
    rw [mul_assoc _ (D₁ + D₂)]
    gcongr
  refine ⟨d, e, 2 * (2 * κ + 1) * (D₁ + D₂), w, r₁, r₂, (s₁, s₂),
    ⟨w.plugged_detWith, r₁.1.plugged_onQ .., r₂.1.plugged_onQ ..⟩,
    ⟨Draw.Reals.quick, P02.Rand.Logs.quick, P02.Reals.quick⟩,
    fun n hn => .of_pow hn (exponent (Nat.le_add_right ..)) fun B hB => (runs₁ ⟨n, hn⟩ B hB).1,
    fun n hn => .of_pow hn (exponent (Nat.le_add_left ..)) fun B hB => (runs₂ ⟨n, hn⟩ B hB).1,
    .of_common <| .of_setup (setup κ 0) rfl le_rfl le_rfl <| .intro (TurnsIn.gates (G := G)) TurnsIn.quick
      ⟨room, move, k₁, pos₁, k₂, pos₂,
      fun n => lll ⟨n⟩, fun n large =>
      ⟨le_φ one n, stepRuns n large, (start.post ⟨n⟩).1.1.solver, (start.post ⟨n⟩).2, fun B hB => ?_⟩⟩,
    inferInstance, inferInstance, ⟨quickExact_sivp, quickExact_svp⟩, fun n small B hB => ?_⟩
  · have pos : 1 ≤ n := le_trans (by decide) (thousand_le large)
    obtain ⟨-, _, good₁, run₁⟩ := runs₁ ⟨n, pos⟩ B hB
    obtain ⟨-, _, good₂, run₂⟩ := runs₂ ⟨n, pos⟩ B hB
    obtain rfl := good₁.2 large
    obtain rfl := good₂.2 large
    simp only [lastF, large, ite_true] at run₁ run₂
    exact ⟨run₁, run₂⟩
  · obtain ⟨-, _, good₁, V₁, hands₁, follows₁⟩ := runs₁ ⟨n, n.2⟩ B hB
    obtain ⟨-, _, good₂, V₂, hands₂, follows₂⟩ := runs₂ ⟨n, n.2⟩ B hB
    obtain ⟨_, rfl⟩ := good₁.1 small.not_ge
    obtain ⟨_, rfl⟩ := good₂.1 small.not_ge
    simp only [small.not_ge, ite_false] at follows₁ follows₂
    exact ⟨⟨V₁, _, handsOver_of_pure hands₁, follows₁⟩, V₂, _, handsOver_of_pure hands₂, follows₂⟩

/-- P03 Theorem 21.2. Non-vacuity: `eventually_inStep`, `improves_zero`. -/
theorem better : Better (QuasiLinearReduction G) := by
  rintro ε c hε - hc ⟨n₀, N, g, ⟨_, _, par⟩, range, _, _, red⟩
  obtain ⟨κ, two_le, c_le, ε_le⟩ := exists_level c (half_pos hε)
  obtain ⟨_, _, _, _, _, _, _, solve⟩ := (ImprovesWith.mk par range red).exists_qalg two_le hc c_le
    (by linarith [mul_one_div (2 : ℝ) κ])
  exact ⟨(2 * expF κ + 7 : ℕ), _, _, _, fun n hn => by
    simpa only [rpow_natCast] using And.intro (solve.sivp n hn) (solve.svp n hn)⟩

end QL.P03
