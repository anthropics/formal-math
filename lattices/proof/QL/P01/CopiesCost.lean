/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Inputs
public import QL.P01.Sieve.Group.Generators
import QL.Lattice.Gauss.Mass.Basic
public import QLStatement.P01.Side.Copies
public import QL.P01.Sampler.Calls
public import QL.Quantum.Stages.Count
import QL.Quantum.Stages.Purifies
import QL.P01.LongCircuits.SieveStages
import QL.P01.Part1.Remarks
import QL.P01.Pair.Prepare.Plain
import QL.P01.Sieve.Group.Params
import QL.P01.Stab.Conversion.Staged
import QL.Num.Logs.Basic

/-! # The number of copies of the class state (Section 8) -/

public section

namespace QL.Part1

open Real QL.Sieve F2 QL.Decoder QL.Sampler

/-- The number of applications of `Prep` in Algorithm 4.10 for `k = κ - 1`. -/
private theorem runCopies_eq (m : ℕ) : runCopies m = prepCount (m + 1) (decKappa m - 1) (decKappa m - 1 - 1) := by
  rw [prepCount_eq_sum, runCopies]
  obtain _ | k := decKappa m - 1 <;> rfl

/-- A natural number `n` with `2^p ≤ n^q` and `n^q < 2^p'` lies between `2^(p/q)` and `2^(p'/q)`. -/
private theorem mem_Ico (n p p' q : ℕ) {a b : ℝ} (h : q ≠ 0 ∧ 2 ^ p ≤ n ^ q ∧ n ^ q < 2 ^ p') (ha : a = p / q)
    (hb : b = p' / q) : (n : ℝ) ∈ Set.Ico (2 ^ a) (2 ^ b) := by
  rw [ha, hb, Set.mem_Ico, ← not_le, rpow_div_le_iff h.1 two_pos.le n.cast_nonneg _,
    rpow_div_le_iff h.1 two_pos.le n.cast_nonneg _, not_le]
  exact ⟨by exact_mod_cast h.2.1, by exact_mod_cast h.2.2⟩

/-! ## The circuits prepare these copies -/

section
open Staged

/-- Steps 1 and 2 of Theorem 5.2 are classical. -/
private theorem count_readTrial {r k name : ℕ} (G W : Matrix (Fin r) (Fin r) ℤ) (L : Fin r → Gamma G k) :
    (readTrial G W L).circuit.count name = 0 := by
  simp [readTrial, Trial.keeping, Trial.leaving, Trial.born, count, givenBy, projecting, splitting,
    count_appending_eq_zero]

variable [Means] [Elimination] {m β : ℕ} {ε : ℚ}

omit [Means] [Elimination] in
private theorem count_classAction {r k ν name : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {A} (g : Gamma G k) :
    (classAction (ν := ν) G k A g).count name = 0 := by
  simp [classAction, Stab.Action.beside]

omit [Elimination] in
private theorem count_prepCircuit {r name : ℕ} (R : ℚ) (d κ ε) (G W : Matrix (Fin r) (Fin r) ℤ) :
    (prepCircuit β R d κ ε G W).count name = 0 := by
  simp [prepCircuit, toStr, Staged.computing, Pair.classStagesBy, Pair.subtracting, count_each_eq_zero,
    count_superposition]

private theorem applies_unitsTrial {r : ℕ} (R : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) :
    let copies := prepCount r (parKappa r R - 1) (parKappa r R - 1 - 1)
    (unitsTrial β R G W).circuit.Applies 0 copies copies :=
  have run β d κ ε k basis := Trial.applies_before
    (applies_lifting (k := k) count_classAction (count_prepCircuit (β := β) R d κ ε G W) basis)
    fun L => .never (count_readTrial G W L)
  ⟨le_add_left (run ..).le_least, (zero_add _).trans_le (run ..).count_le⟩

/-- An execution contains no other execution. -/
private theorem applies_execution {r : ℕ} (R : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) :
    (unitsTrial β R G W).circuit.Applies 1 1 1 :=
  .once <| nonpos_iff_eq_zero.1 (Trial.applies_before
    (.never (count_lifting count_classAction (count_prepCircuit ..) one_ne_zero _))
    fun L => .never (count_readTrial G W L)).count_le

private theorem applies_runCopies (J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :
    (unitsTrial β (145 * m ^ 2) J χ).circuit.Applies 0 (runCopies m) (runCopies m) :=
  runCopies_eq m ▸ applies_unitsTrial (145 * m ^ 2) J χ

/-- PAPER. Section 8, numerical values: a single execution of the circuit of Theorem 5.2 in the decoder prepares
`runCopies m` copies of the class state (the name `0`), whatever the outcomes of its measurements. -/
theorem copies_unitsTrial {J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} {μ}
    (law : (unitsTrial β (145 * m ^ 2) J χ).HasLaw μ) :
    (unitsTrial β (145 * m ^ 2) J χ).circuit.least 0 = runCopies m ∧
      (unitsTrial β (145 * m ^ 2) J χ).circuit.count 0 = runCopies m := by
  obtain ⟨lower, upper⟩ := applies_runCopies (β := β) J χ
  have between := law.least_le_count (n := 0)
  exact ⟨(between.trans upper).antisymm lower, upper.antisymm (lower.trans between)⟩

variable {name : ℕ} {c c' : ℕ∞}

/-- The decoder executes the circuit of Theorem 5.2 `runs ε` times for each of the `q` lattices `J_j`. -/
private theorem applies_decoderTrial (run : ∀ J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      (unitsTrial (instBits m β) (145 * m ^ 2) J χ).circuit.Applies name c c')
    (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) :
    (decoderTrial β ε G W t).circuit.Applies name (den m * (Decoder.runs ε * c)) (den m * (Decoder.runs ε * c')) := by
  have points (H : Held m) (x L) : (H.candTrial x id L).circuit.Applies name 0 0 :=
    Trial.applies_knowing fun _ => Trial.applies_knowing fun _ => .never rfl
  have lattice (H : Held m) (j) : (H.latticeTrial G W j fun x J χ => (executions (Decoder.runs ε)
      (unitsTrial (instBits m β) (145 * m ^ 2) J χ)).bind (H.candTrial x id)).circuit.Applies name
        (Decoder.runs ε * c) (Decoder.runs ε * c') := by
    iterate 3 refine Trial.applies_knowing fun _ => ?_
    exact Trial.applies_before (Trial.applies_each fun _ => run ..) (points H _)
  iterate 6 refine Trial.applies_knowing fun _ => ?_
  exact Trial.applies_before (Trial.applies_each fun _ => lattice ..) fun _ => .never rfl

/-- PAPER. Section 8, numerical values: the decoder executes the circuit of Theorem 5.2 (the name `1`) `runs ε` times
for each of the `q` lattices `J_j`, and prepares no further copies of the class state (the name `0`). -/
theorem copies_decoderTrial {G W : Matrix (Fin m) (Fin m) ℤ} {t : Fin m → ℚ} {μ}
    (law : (decoderTrial β ε G W t).HasLaw μ) :
    let circuit := (decoderTrial β ε G W t).circuit
    let executions := den m * Decoder.runs ε
    circuit.least 1 = executions ∧ circuit.count 1 = executions ∧
      circuit.least 0 = (executions * runCopies m : ℕ) ∧ circuit.count 0 = (executions * runCopies m : ℕ) := by
  have exact {name c} (h : (decoderTrial β ε G W t).circuit.Applies name c c) :
      (decoderTrial β ε G W t).circuit.least name = c ∧ (decoderTrial β ε G W t).circuit.count name = c :=
    have between := law.least_le_count (n := name)
    ⟨(between.trans h.count_le).antisymm h.le_least, h.count_le.antisymm (h.le_least.trans between)⟩
  have executions := exact (applies_decoderTrial (applies_execution _) G W t)
  have copies := exact (applies_decoderTrial applies_runCopies G W t)
  push_cast [mul_assoc]
  exact ⟨by simpa using executions.1, by simpa using executions.2, copies⟩

/-- For a sample, the unitary circuit that belongs to the decoder and its inverse are applied once. -/
private theorem le_least_samplesTrial (q : Draw) (run : ∀ β (J χ : Matrix (Fin (q.m + 1)) (Fin (q.m + 1)) ℤ),
      c ≤ (unitsTrial β (145 * q.m ^ 2) J χ).circuit.least name)
    {F} (mem : F ∈ q.runs) :
    2 * (den q.m * (Decoder.runs (q.ε ^ 2 / 2 ^ 4) * c)) ≤ (F.R F.input).circuit.least name := by
  obtain ⟨draw, W, _, _, V, z, out, _, pur, rfl⟩ := mem
  have decoder : den q.m * (Decoder.runs (q.ε ^ 2 / 2 ^ 4) * c) ≤
      ⨅ r : (q.step (leafCount q)).Regs, (V ⟨q.data, draw, le_rfl⟩ r.1.second).least name :=
    le_iInf fun r => le_trans
      (by exact ((Trial.applies_compute (applies_decoderTrial (fun _ _ => ⟨run .., le_top⟩) ..)).before rfl).le_least)
      (Purifies.least_le pur ⟨_, _⟩ name)
  simp only [InputTrial.of, Trial.leaving, Regev.Step.trial, Trial.born, least, least_given, Regev.regev,
    Regev.Step.circuit, least_adj, least_onSnd, two_mul]
  exact le_iInf fun _ => le_add_left (le_add_left (add_le_add decoder
    (le_add_left (le_add_left (le_add_left (le_add_right decoder))))))

omit [Means] [Elimination] in
/-- PAPER. Section 8, numerical values: for the samples in the proof of Proposition 7.4 the decoder is applied with
`2⁻¹⁰` in place of `ε`, and so executes the circuit of Theorem 5.2 five times for each of the `q ≈ 2^21` lattices `J_j`
(`copies_decoderTrial`). -/
theorem decoder_1024 {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) :
    (formDraw G X H sSq).ε ^ 2 / 2 ^ 4 = 2 ^ (-10 : ℤ) ∧ Decoder.runs (2 ^ (-10 : ℤ)) = 5 ∧
      (den 1024 : ℝ) ∈ Set.Ico (2 ^ (20.5 : ℝ)) (2 ^ (20.6 : ℝ)) :=
  ⟨by norm_num [formDraw], by decide +kernel, mem_Ico _ 205 206 10 (by decide +kernel) (by norm_num) (by norm_num)⟩

/-- PAPER. Section 8, numerical values: for each sample in the proof of Proposition 7.4 the unitary circuit that is
obtained from the decoder and its inverse are applied (`Step.circuit`); there are at least `2 · q · 5` executions of the
circuit of Theorem 5.2 (the name `1`), and as many times `runCopies m` copies of the class state (the name `0`),
whatever the contents of the controls. -/
theorem copies_sample {G X : Matrix (Fin m) (Fin m) ℤ} {H : Matrix (Fin m) (Fin m) ℚ} {sSq : ℚ} {F}
    (mem : F ∈ (formDraw G X H sSq).runs) : (2 * (den m * 5) : ℕ) ≤ (F.R F.input).circuit.least 1 ∧
      (2 * (den m * 5) * runCopies m : ℕ) ≤ (F.R F.input).circuit.least 0 := by
  obtain ⟨error, five, -⟩ := decoder_1024 G X H sSq
  have executions := le_least_samplesTrial (name := 1) (c := 1) _ (fun _ _ _ => le_self_add) mem
  have copies := le_least_samplesTrial (formDraw G X H sSq) (fun _ J χ => (applies_runCopies J χ).le_least) mem
  rw [error, five] at executions copies
  exact ⟨executions.trans_eq' (by simp [formDraw]), copies.trans_eq' (by simp [formDraw, mul_assoc])⟩

end

/-! ## The exponent in the bound `N` -/

/-- PAPER. Section 8, the exponent: `N` is `w^κ` up to polynomial factors. -/
theorem copies_mem {r κ : ℕ} (hr : 1 ≤ r) (hκ : 2 ≤ κ) :
    let w := r ^ 2 + 1
    w ^ κ ≤ w * copies r κ ∧ w * copies r κ ≤ 2 * (κ + 3) * w ^ κ := by
  simp only [sq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hκ
  have digits : Nat.clog 2 (16 * (k + 2) * (r + 1)) ≤ 4 + (k + 2) + r := by
    rw [Nat.clog_le_iff_le_pow one_lt_two, pow_add, pow_add 2 4]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le) Nat.lt_two_pow_self
  have lower : r * r + 1 ≤ 2 * outcomes r (k + 2) := by unfold outcomes; nlinarith
  have upper : outcomes r (k + 2) ≤ (k + 2 + 3) * (r * r + 1) := by unfold outcomes; nlinarith
  rw [copies, Nat.add_sub_cancel, pow_add]
  constructor
  · nlinarith [Nat.mul_le_mul_left ((r * r + 1) ^ k * (r * r + 1)) lower]
  · nlinarith [Nat.mul_le_mul_left ((r * r + 1) ^ k * (r * r + 1)) upper]

variable {m : ℕ}

private theorem logb_sub_mem {x y : ℝ} {a b : ℕ} (hx : 0 < x) (lower : 2 ^ a * x ^ 2 ≤ y) (upper : y ≤ 2 ^ b * x ^ 2) :
    logb 2 y - 2 * logb 2 x ∈ Set.Icc (a : ℝ) b :=
  ⟨by logs, by logs⟩

/-- PAPER. Section 8, the exponent: the term `2 lg lg 4m` is due to the factor `d`: `lg d = 2 lg lg 4m + O(1)`. -/
theorem logb_decD (hm : 1 ≤ m) : logb 2 (decD m) - 2 * logb 2 (logb 2 (4 * m)) ∈ Set.Icc 7 10 := by
  have one_le : (1 : ℝ) ≤ m := mod_cast hm
  have lg_le : _ ≤ (decLam m : ℝ) := parLam_eq m.succ_pos (two_le_decoder hm) ▸ Nat.le_ceil _
  have upper := parLam_le_logb m.succ_pos (two_le_decoder hm) hm le_rfl (by gcongr; norm_num)
  push_cast at lg_le
  set L := logb 2 (4 * m)
  have two_le : 2 ≤ L := le_logb_of_two_pow_le (k := 2) (by linarith)
  have lower : 3 * L ≤ decLam m := by logs [L]
  refine logb_sub_mem (a := 7) (b := 10) (by positivity) ?_ ?_ <;>
  · push_cast [parD]
    nlinarith

/-- PAPER. Section 8, the exponent: `κ = 2 lg m + 2 lg lg 4m + O(1)`. -/
theorem decKappa_sub (hm : 1 ≤ m) : decKappa m - (2 * logb 2 m + 2 * logb 2 (logb 2 (4 * m))) ∈ Set.Icc 15 20 := by
  have one_le : (1 : ℚ) ≤ decD m := by logs [three_le_parLam (Nat.le_add_left 1 m) (two_le_decoder hm), decD, parD]
  obtain ⟨lower, upper⟩ := ceilLog_rat_bounds (q := 2 * decD m * (145 * m ^ 2)) (by nlinarith [two_le_decoder hm])
  have modulus : logb 2 (2 * decD m * (145 * m ^ 2) : ℚ) = logb 2 290 + logb 2 (decD m) + 2 * logb 2 m := by logs
  have constant : logb 2 290 ∈ Set.Icc (8 : ℝ) 9 := ⟨by logs, by logs⟩
  have factor := logb_decD hm
  rw [show ceilLog _ = decKappa m from ceilLog_eq _] at lower upper
  exact ⟨by linarith [constant.1, factor.1], by linarith [constant.2, factor.2]⟩

/-- PAPER. Section 8, the exponent: `lg w = 2 lg m + O(1)`. -/
theorem logb_w_sub (hm : 1 ≤ m) : logb 2 ((m + 1) ^ 2 + 1) - 2 * logb 2 m ∈ Set.Icc 0 3 := by
  have one_le : (1 : ℝ) ≤ m := mod_cast hm
  simpa using logb_sub_mem (x := m) (a := 0) (b := 3) (y := (m + 1) ^ 2 + 1) (by positivity)
    (by norm_num; nlinarith) (by norm_num; nlinarith)

/-- PAPER. Section 8, the exponent: a sample from a discrete Gaussian of width `s` and center `0` on a lattice of rank
`m` has norm at most `s √(2m)` with probability at least `1 - e⁻³`. -/
theorem le_pr_norm_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Submodule ℤ F} (h : Euclid.IsDiscreteLattice L) (hm : 1 ≤ latticeRank L) {s : ℝ} (hs : 0 < s) :
    1 - exp (-3) ≤ (latticeGaussian L s 0).prob {y | ‖(y : F)‖ ≤ s * √(2 * latticeRank L)} := by
  obtain ⟨b, hb⟩ := Euclid.exists_isBasis h
  have : NeZero (latticeRank L) := ⟨Nat.ne_of_gt hm⟩
  have long := pr_long_le (hb.posDef_gramWidth hs)
  have law := hb.pr_latticeGaussian hs 0 (‖·‖ ≤ s * √(2 * latticeRank L))
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at law
  rw [PMF.pr_compl, sub_le_comm] at long
  refine long.trans ((PMF.pr_mono _ fun z short => ?_).trans law.ge)
  rw [Set.mem_ofPred_eq, quad_gramWidth, Fintype.card_fin, div_le_iff₀' (by positivity)] at short
  exact le_of_sq_le_sq (short.trans_eq (by rw [mul_pow, sq_sqrt (by positivity)])) (by positivity)

/-- PAPER. Section 8, the exponent: `R` is of the order of `(12 m)²`; the width `s` in the proof of Proposition 7.4 is
of the order of `√m`, and the bound `s √(2m)` for the norm of a sample is of the order of `m`. -/
theorem orders (hm : 1 ≤ m) : 145 * (m : ℝ) ^ 2 / (12 * m) ^ 2 ∈ Set.Icc 1 2 ∧
    √(widthSq m) / √m ∈ Set.Icc (3 / 4) 5 ∧ √(widthSq m) * √(2 * m) / m ∈ Set.Icc (1 : ℝ) 6 := by
  have one_le : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have lower : 100 / 157 * m ≤ (widthSq m : ℝ) := by
    unfold widthSq
    refine le_trans ?_ (Nat.le_ceil _)
    nlinarith [sq_sqrt m.cast_nonneg, sqrt_nonneg (m : ℝ), sqrt_nonneg (17 : ℝ)]
  have upper : (2 * m * widthSq m : ℝ) ≤ (6 * m) ^ 2 := mod_cast two_mul_widthSq_le hm
  exact ⟨⟨by logs, by logs⟩, ⟨by logs, by logs [(outline_orders hm).2]⟩, by logs, by logs⟩

/-! ## Numerical values -/

/-- PAPER. Section 8, numerical values: for `m = 1024` (so `r = 1025`) the parameters are `λ = 40`, `d = 25600`,
`κ = 43`, and `N ≈ 2^841`. -/
theorem params_1024 : decLam 1024 = 40 ∧ decD 1024 = 25600 ∧ decKappa 1024 = 43 ∧
    (decN 1024 : ℝ) ∈ Set.Ico (2 ^ (841.1 : ℝ)) (2 ^ (841.2 : ℝ)) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    mem_Ico _ 8411 8412 10 (by decide +kernel) (by norm_num) (by norm_num)⟩

/-- The sum in the proof of Theorem 4.11, in closed form. -/
private theorem prepCount_eq {r k : ℕ} :
    ∀ j n, k = j + n + 1 → r * prepCount r k j + outcomes r (k + 1) * (r * r + 1) ^ n =
    (r + 1) * (outcomes r (k + 1) * (r * r + 1) ^ (k - 1))
  | 0, n, h => by rw [prepCount, show k - 1 = n by omega]; ring
  | j + 1, n, h => by rw [← prepCount_eq j (n + 1) (by omega), prepCount, show k - (j + 2) = n by omega]; ring

/-- PAPER. Section 8, numerical values: a single execution prepares about `N/2` copies. -/
theorem runCopies_mem (hm : 1 ≤ m) : decN m ≤ 2 * runCopies m ∧ (m + 1) * (2 * runCopies m) ≤ (m + 2) * decN m := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (two_le_parKappa (Nat.le_add_left 1 m) (two_le_decoder hm))
  have first := (Nat.le_add_right ..).trans (prepCount_eq_sum (r := m + 1) (k := k + 1) k).ge
  have closed := (Nat.le_add_right ..).trans (prepCount_eq (r := m + 1) (k := k + 1) k 0 rfl).le
  simp only [runCopies_eq, parN, copies, hk, show k + 2 - 1 = k + 1 from rfl, Nat.add_sub_cancel] at *
  constructor <;> nlinarith

/-- PAPER. Section 8, numerical values: for `m = 1024` these are `≈ 2^840` copies, while
`m^(4 lg m + 4 lg lg 4m) ≈ 2^543`; … -/
theorem copies_1024 : (runCopies 1024 : ℝ) ∈ Set.Ico (2 ^ (840.1 : ℝ)) (2 ^ (840.2 : ℝ)) ∧
    (1024 : ℝ) ^ (4 * logb 2 1024 + 4 * logb 2 (logb 2 (4 * 1024))) ∈ Set.Ico (2 ^ (543.3 : ℝ)) (2 ^ (543.4 : ℝ)) := by
  refine ⟨mem_Ico _ 8401 8402 10 (by decide +kernel) (by norm_num) (by norm_num), ?_⟩
  rw [show logb 2 (4 * 1024) = 12 by logs, show logb 2 1024 = 10 by logs]
  exact ⟨by logs, by logs⟩

/-- PAPER. Section 8, numerical values: … the remaining factor is absorbed into the factor `β^C` in (1.1). -/
theorem decN_le_TT {β : ℕ} (hm : 1 ≤ m) (hβ : m ≤ β) (two_le : 2 ≤ β) : (decN m : ℝ) ≤ IntLat.TT 240 m β := by
  have cube : 4 * m ≤ β ^ 3 := by nlinarith [Nat.mul_le_mul two_le two_le]
  refine (par_count m.succ_pos (two_le_decoder hm) hm le_rfl le_rfl).trans ?_
  rw [IntLat.TT, show 240 = 3 * 80 from rfl, pow_mul]
  gcongr
  exact_mod_cast cube

/-- PAPER. Section 8 and the Overview, Limitations: for `m = 1024` each execution of the circuit of Theorem 5.2 (the
name `1`) in the decoder prepares about `2^840` copies of the class state (the name `0`), whatever the outcomes are
(`copies_unitsTrial`); so the decoder prepares this number times the number of executions. -/
theorem decoderTrial_1024 [Means] [Elimination] (hm : m = 1024) {β : ℕ} {ε : ℚ} {G W : Matrix (Fin m) (Fin m) ℤ}
    {t : Fin m → ℚ} {μ} (law : (decoderTrial β ε G W t).HasLaw μ) :
    let circuit := (decoderTrial β ε G W t).circuit
    let executions := den m * Decoder.runs ε
    (runCopies m : ℝ) ∈ Set.Ico (2 ^ (840.1 : ℝ)) (2 ^ (840.2 : ℝ)) ∧
      circuit.least 1 = executions ∧ circuit.count 1 = executions ∧
      circuit.least 0 = (executions * runCopies m : ℕ) ∧ circuit.count 0 = (executions * runCopies m : ℕ) :=
  ⟨hm ▸ copies_1024.1, copies_decoderTrial law⟩

/-- PAPER. Section 8, numerical values: for `m = 1024` a round in the proof of Proposition 7.5 uses more than `2^15`
samples; hence its circuits contain at least about `2^39` executions of the circuit of Theorem 5.2 and prepare at least
`2^879` copies of class states. -/
theorem round_1024 [Means] [Elimination] (hm : m = 1024) (G X : Matrix (Fin m) (Fin m) ℤ) (lSq : ℚ) {ε : ℚ}
    (pos : 0 < ε) (le : ε ≤ 1 / 2) :
    let G' := (factorOf false m lSq : ℤ) • G
    let q := formDraw G' X (ratM G') (widthSq m)
    ∃ n > 2 ^ 15, (roundBy false G (ratM G)⁻¹ ε (X, lSq)).CallsAre (.replicate n q) ∧
      ∀ F ∈ q.runs, let circuit := (F.R F.input).circuit
        ∃ runs copies : ℕ, runs ≤ circuit.least 1 ∧ (2 : ℝ) ^ (38.9 : ℝ) ≤ (n * runs : ℕ) ∧
          copies ≤ circuit.least 0 ∧ 2 ^ 879 ≤ n * copies := by
  have block : blockLen 1024 (1 / 2) ≤ blockLen 1024 ε :=
    Nat.mul_le_mul_left _ (Nat.clog_mono_right _ (Nat.ceil_mono (by gcongr)))
  have samples := Nat.mul_le_mul_left 1024 block
  have executions : (2 : ℝ) ^ (38.9 : ℝ) ≤ (1024 * blockLen 1024 (1 / 2) * (2 * (den 1024 * 5)) : ℕ) :=
    (mem_Ico _ 389 390 10 (by decide +kernel) (by norm_num) rfl).1
  have copies : 2 ^ 879 ≤ 1024 * blockLen 1024 (1 / 2) * (2 * (den 1024 * 5) * runCopies 1024) := by decide +kernel
  refine ⟨_, ?_, calls_round G X false _ ε lSq, fun F mem =>
    ⟨_, _, (copies_sample mem).1, ?_, (copies_sample mem).2, ?_⟩⟩ <;> rw [hm]
  · exact lt_of_lt_of_le (by decide +kernel) samples
  · exact executions.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ samples))
  · exact copies.trans (Nat.mul_le_mul_right _ samples)

/-! ## Comparison with known running times -/

/-- PAPER. Section 8, comparison: for `m = 1024` the numbers `2^(0.146 m)` and `2^(0.1235 m)` are about `2^150` and
`2^126`; for `m = 9000` we have `N ≈ 2^1288` and `2^(0.146 m) = 2^1314`. -/
theorem known_times : round (0.146 * 1024 : ℝ) = 150 ∧ round (0.1235 * 1024 : ℝ) = 126 ∧
    (decN 9000 : ℝ) ∈ Set.Ico (2 ^ (1288.3 : ℝ)) (2 ^ (1288.4 : ℝ)) ∧ (0.146 * 9000 : ℝ) = 1314 :=
  ⟨by rw [round_eq, Int.floor_eq_iff]; norm_num, by rw [round_eq, Int.floor_eq_iff]; norm_num,
    mem_Ico _ 12883 12884 10 (by decide +kernel) (by norm_num) (by norm_num), by norm_num⟩

private theorem decKappa_mono {a : ℕ} (h : a ≤ m) : decKappa a ≤ decKappa m := by
  have : decD a ≤ decD m :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.clog_mono_right _ (Nat.ceil_mono (by gcongr))) _)
  exact Nat.clog_mono_right _ (Nat.ceil_mono (by gcongr))

private theorem decN_mono {a : ℕ} (h : a ≤ m) : decN a ≤ decN m := by
  have := decKappa_mono h
  have : Nat.clog 2 (16 * decKappa a * (a + 1 + 1)) ≤ Nat.clog 2 (16 * decKappa m * (m + 1 + 1)) :=
    Nat.clog_mono_right _ (by gcongr)
  simp only [parN, copies, outcomes]
  gcongr
  omega

/-- A property that holds on `[a, b)` whenever `T a b` holds on the union of the intervals of a chain. -/
private theorem of_chain {P : ℕ → Prop} {T : ℕ → ℕ → Prop} (h : ∀ a b m, T a b → a ≤ m → m < b → P m) :
    ∀ (l : List ℕ) (a : ℕ), List.IsChain T (a :: l) → a ≤ m → m < l.getLastD a → P m
  | [], _, _, h1, h2 => absurd h2 (not_lt.2 h1)
  | b :: l, a, c, h1, h2 => (lt_or_ge m b).elim (h a b m c.rel h1) fun hb =>
    of_chain h l b c.of_cons hb (by rwa [List.getLastD_cons] at h2)

set_option exponentiation.threshold 2000 in
/-- The bound `N < 2^(0.1235 m)` for large `m`, by Lemma 5.1. -/
private theorem decN_pow_lt (h : 2 ^ 18 ≤ m) : decN m ^ 2000 < 2 ^ (247 * m) := by
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 m = j + 18 := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le one_lt_two h)
  have lower : 2 ^ (j + 18) ≤ m := hj ▸ Nat.pow_log_le_self 2 (by omega)
  have upper : m + 1 ≤ 2 ^ (j + 19) := (hj ▸ Nat.lt_pow_succ_log_self one_lt_two m :)
  have digits : decLam m ≤ 3 * (j + 19) + 10 := parLam_le_of_le le_rfl (by gcongr; norm_num) upper
  have growth (j : ℕ) : 7 * (3 * (j + 19) + 10) ^ 2 * 2000 < 247 * 2 ^ (j + 18) := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [add_right_comm j 1 18, pow_succ 2]
      linarith [show (3 * (j + 1 + 19) + 10) ^ 2 ≤ 2 * (3 * (j + 19) + 10) ^ 2 by ring_nf; omega]
  have bound : decN m ≤ 2 ^ (7 * (3 * (j + 19) + 10) ^ 2) :=
    (parN_le (Nat.le_add_left ..) (two_le_decoder (by omega))).trans
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left digits 2)))
  exact (Nat.pow_le_pow_left bound 2000).trans_lt ((pow_mul 2 _ 2000).ge.trans_lt
    (Nat.pow_lt_pow_right one_lt_two ((growth j).trans_le (Nat.mul_le_mul_left _ lower))))

/-- The least `m` with fewer than `2^(p m / q)` copies is `t`: below `t` by the bound `N/2`, from `t` to `u` by
computation, from `u` on by the bound `N`. -/
private theorem lt_iff {p q t u : ℕ} {c : ℝ} (hc : c = p / q) (hq : q ≠ 0) (hp : 247 * q ≤ p * 2000) (l l' : List ℕ)
    (low : List.IsChain (fun a b => 2 ^ (p * (b - 1)) ≤ (decN a / 2) ^ q) (1 :: l) ∧ l.getLastD 1 = t)
    (mid : ∀ i < u - t, runCopies (t + i) ^ q < 2 ^ (p * (t + i)))
    (high : List.IsChain (fun a b => decN b ^ q < 2 ^ (p * a)) (u :: l') ∧ l'.getLastD u = 2 ^ 18) (hm : 1 ≤ m) :
    (runCopies m : ℝ) < 2 ^ (c * m) ↔ t ≤ m := by
  have le : runCopies m ≤ decN m := by nlinarith [(runCopies_mem hm).2]
  rw [hc, div_mul_eq_mul_div, ← Nat.cast_mul, ← not_le, rpow_div_le_iff hq two_pos.le (Nat.cast_nonneg _) _, not_le]
  norm_cast
  refine ⟨fun h => not_lt.1 fun hlt => h.not_ge (of_chain (P := fun m => 1 ≤ m → 2 ^ (p * m) ≤ runCopies m ^ q)
    (fun a b m c ha hb hm => ?_) l 1 low.1 hm (low.2 ▸ hlt) hm), fun h => ?_⟩
  · calc 2 ^ (p * m) ≤ 2 ^ (p * (b - 1)) := Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := c.trans (by gcongr; have := decN_mono ha; have := (runCopies_mem hm).1; omega)
  rcases lt_or_ge m u with hu | hu
  · simpa [h] using mid (m - t) (by omega)
  refine (Nat.pow_le_pow_left le q).trans_lt ?_
  rcases lt_or_ge m (2 ^ 18) with hv | hv
  · exact of_chain (P := fun m => decN m ^ q < 2 ^ (p * m)) (fun a b m c ha hb =>
      (Nat.pow_le_pow_left (decN_mono hb.le) q).trans_lt (c.trans_le (by gcongr))) l' u high.1 hu (high.2 ▸ hv)
  · refine lt_of_pow_lt_pow_left₀ 2000 (Nat.zero_le _) ?_
    calc _ = (decN m ^ 2000) ^ q := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < (2 ^ (247 * m)) ^ q := Nat.pow_lt_pow_left (decN_pow_lt hv) hq
      _ ≤ _ := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith)

/-- PAPER. Section 8, comparison: the number of copies for a single execution is below `2^(0.146 m)` only if `m` exceeds
about `8800`; precisely, if and only if `m ≥ 8795`. -/
theorem runCopies_lt_iff (hm : 1 ≤ m) : (runCopies m : ℝ) < 2 ^ (0.146 * m : ℝ) ↔ 8795 ≤ m :=
  lt_iff (p := 73) (q := 500) (u := 8803) (by norm_num) (by norm_num) (by norm_num)
    [261, 4182, 7746, 8672, 8782, 8794, 8795] [8806, 8830, 9000, 9900, 14000, 50000, 2 ^ 18]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hm

/-- PAPER. Section 8, comparison: it is below `2^(0.1235 m)` only if `m` exceeds about `10900`; precisely, if and only
if `m ≥ 10856`. -/
theorem runCopies_lt_iff' (hm : 1 ≤ m) : (runCopies m : ℝ) < 2 ^ (0.1235 * m : ℝ) ↔ 10856 ≤ m :=
  lt_iff (p := 247) (q := 2000) (u := 10865) (by norm_num) (by norm_num) (by norm_num)
    [308, 5091, 9373, 10471, 10814, 10851, 10855, 10856] [10870, 10910, 11250, 13000, 25000, 60000, 2 ^ 18]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hm

end QL.Part1
