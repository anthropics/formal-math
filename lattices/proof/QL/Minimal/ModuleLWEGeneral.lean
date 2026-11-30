/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Machine.Runs.Halting
import QL.Minimal.Rows
public import QL.Minimal.Executes
import Crypto.World.Weights
public import QL.P01.Main.Search

/-! # The minimal statement on search Module-LWE follows from Theorem 9.1 -/

namespace QL.Minimal.ModuleLWEGeneral

open Crypto MeasureTheory ProbabilityTheory Real Negacyclic

/-! ## Means over a uniform point -/

section Uniform
variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]

theorem integral_uniform (v : Ω → ℝ) : ∫ ω, v ω ∂uniformOn Set.univ = (∑ ω, v ω) / Fintype.card Ω := by
  rw [integral_fintype .of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [Measure.real, uniformOn_univ, div_eq_inv_mul]

/-- A value that is at least `1/2` outside a set of probability at most `ε` has a mean of at least `(1 - ε) / 2`. -/
theorem le_mean [Nonempty Ω] {v : Ω → ℝ} {bad : Set Ω} {ε : ℝ} (nonneg : ∀ ω, 0 ≤ v ω)
    (half : ∀ ω, ω ∉ bad → 1 / 2 ≤ v ω) (rare : (uniformOn Set.univ).real bad ≤ ε) :
    (1 - ε) / 2 ≤ (∑ ω, v ω) / Fintype.card Ω :=
  calc (1 - ε) / 2 ≤ (uniformOn Set.univ).real badᶜ * (1 / 2) := by
        rw [probReal_compl_eq_one_sub .of_discrete]
        linarith
    _ = ∫ ω, badᶜ.indicator (fun _ => 1 / 2) ω ∂uniformOn Set.univ := by
        rw [integral_indicator_const _ .of_discrete, smul_eq_mul]
    _ ≤ ∫ ω, v ω ∂uniformOn Set.univ := by
        refine integral_mono .of_finite .of_finite fun ω => ?_
        by_cases h : ω ∈ bad
        · simpa [h] using nonneg ω
        · simpa [h] using half ω h
    _ = _ := integral_uniform v

end Uniform

/-! ## The words -/

variable {n d m q : ℕ} {Seed : Type}

theorem fits_width : Fits (width q) q := by
  have : q < 2 ^ bitLen q := Nat.lt_log2_self
  exact ⟨Nat.le_add_left .., this.trans_le (Nat.pow_le_pow_right two_pos (by simp only [width, wordBits]; omega))⟩

/-- The instances. -/
abbrev Inst (n d m q : ℕ) (Seed : Type) : Type :=
  (Fin m → Fin d → Fin n → Fin q) × (Fin d → Fin n → Seed) × (Fin m → Fin n → Seed)

variable (χ : Seed → ℤ)

/-- The input as a word of Theorem 9.1. -/
def inputWord (x : Inst n d m q Seed) : InstanceWord (width q) d m n :=
  (modulusWord _ q, matrixWord _ x.1,
    spell _ fun i t => (negacyclicMulVec x.1 (fun j u => χ (x.2.1 j u)) i t + χ (x.2.2 i t)) % q)

theorem words_inputWord (x : Inst n d m q Seed) : (inputWord χ x).words = (problem n d m q χ).input x := rfl

/-- The coefficients that seeds stand for. -/
def coeffs {r : ℕ} (s : Fin r → Fin n → Seed) : Matrix (Fin r) (Fin n) ℤ := .of fun i t => χ (s i t)

theorem spells [NeZero n] [NeZero q] (x : Inst n d m q Seed) :
    (inputWord χ x).1.mat 0 0 = q ∧ (∀ i t, (inputWord χ x).2.1.mat i t = (rows x.1 i t : ℕ)) ∧
      IsModuleSample q (inputWord χ x).2.1.mat (coeffs χ x.2.1) (coeffs χ x.2.2) (inputWord χ x).2.2.mat := by
  have q_pos : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have residues := fits_width.mat_spell (q := q)
    (M := fun i t => (negacyclicMulVec x.1 (fun j u => χ (x.2.1 j u)) i t + χ (x.2.2 i t)) % q)
    fun _ _ => ⟨Int.emod_nonneg _ q_pos.ne', (Int.emod_lt_of_pos _ q_pos).le⟩
  refine ⟨fits_width.mat_modulusWord, fits_width.mat_matrixWord _, fun i => mem_span_iff.2 fun t => ?_⟩
  have product := fits_width.coef_mulVec x.1 (fun j u => χ (x.2.1 j u)) i t
  rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, inputWord, residues, coefficients_ofCoefficients,
    coefficients_ofCoefficients]
  exact product ▸ Int.dvd_emod_sub_self

/-! ## A uniform instance is a random instance of Theorem 9.1 -/

theorem rows_bijective : Function.Bijective (rows : (Fin m → Fin d → Fin n → Fin q) → _) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨rows_injective, by simp [← pow_mul, mul_comm, mul_left_comm]⟩

/-- The seeds of all coefficients. -/
def allSeeds (x : (Fin d → Fin n → Seed) × (Fin m → Fin n → Seed)) (p : (Fin d ⊕ Fin m) × Fin n) : Seed :=
  Sum.elim x.1 x.2 p.1 p.2

theorem allSeeds_bijective : Function.Bijective (allSeeds (d := d) (m := m) (n := n) (Seed := Seed)) :=
  ((Equiv.sumArrowEquivProdArrow ..).symm.trans (Equiv.curry ..).symm).bijective

theorem allCoeffs_coeffs (x : (Fin d → Fin n → Seed) × (Fin m → Fin n → Seed)) (p) :
    allCoeffs (coeffs χ x.1) (coeffs χ x.2) p = χ (allSeeds x p) := by
  obtain ⟨_ | _, _⟩ := p <;> rfl

variable [Fintype Seed] [Nonempty Seed] [MeasurableSpace Seed] [DiscreteMeasurableSpace Seed] [NeZero n] [NeZero q]

instance : DiscreteMeasurableSpace (Inst n d m q Seed) :=
  have : MeasurableSingletonClass (Inst n d m q Seed) := Prod.instMeasurableSingletonClass
  MeasurableSingletonClass.toDiscreteMeasurableSpace

theorem isRandomInstance {σ B : ℝ} (prime : q.Prime) (bounded : ∀ w, |(χ w : ℝ)| ≤ B * σ)
    (moment : Ex (uniform Seed) (fun w => (χ w : ℝ) ^ 2) ≤ σ ^ 2)
    (large : 2 * (10 * (log n + 2)) ^ (d + m) ≤ (q : ℝ) ^ ((d * m : ℝ) / (d + m)))
    (small : 3 * σ * √((d + m) * n) ≤ (q : ℝ) ^ ((m : ℝ) / (d + m))) :
    IsRandomInstance (uniformOn (Set.univ : Set (Inst n d m q Seed))) q σ B (inputWord χ) (fun x => rows x.1)
      (fun x => coeffs χ x.2.1) fun x => coeffs χ x.2.2 := by
  have seeds : HasLaw (fun x : Inst n d m q Seed => allSeeds x.2) (Measure.pi fun _ => uniformOn Set.univ)
      (uniformOn Set.univ) := by
    rw [← uniformOn_pi, Set.pi_univ, ← Set.univ_prod_univ, ← uniformOn_prod]
    exact HasLaw.comp ⟨.of_discrete, uniformOn_map_bijective allSeeds_bijective⟩ measurePreserving_snd.hasLaw
  have seed (p) : HasLaw (fun x : Inst n d m q Seed => allSeeds x.2 p) (uniformOn Set.univ) (uniformOn Set.univ) :=
    (measurePreserving_eval (fun _ => uniformOn Set.univ) p).hasLaw.comp seeds
  refine
    { prime, small
      large := ⟨_, .inl rfl, large⟩
      uniform := ?_
      measurable _ := .of_discrete
      independent := ?_
      bounded p := .of_forall fun x => allCoeffs_coeffs χ x.2 p ▸ bounded _
      moment p := ?_
      spells := spells χ }
  · rw [← Set.univ_prod_univ, ← uniformOn_prod]
    exact HasLaw.comp ⟨.of_discrete, uniformOn_map_bijective rows_bijective⟩ measurePreserving_fst.hasLaw
  · simp only [allCoeffs_coeffs]
    exact ((iIndepFun_iff_hasLaw_pi_pi seed).2 seeds).comp (fun _ => χ) fun _ => .of_discrete
  · simp only [allCoeffs_coeffs]
    refine ((seed p).integral_comp (f := fun w => (χ w : ℝ) ^ 2) .of_discrete).trans_le (le_of_eq_of_le ?_ moment)
    rw [integral_uniform]
    simp [Ex, uniform, Finset.mul_sum, div_eq_inv_mul]

/-! ## Time and success -/

omit [Fintype Seed] [Nonempty Seed] [MeasurableSpace Seed] [DiscreteMeasurableSpace Seed] [NeZero n] [NeZero q] in
/-- What `AllRanksTheorem` says of the program `P` and the constant `C`. -/
@[expose] public def Solves (P : Prog (Adjoin Empty) Empty) (C : ℕ) : Prop :=
  ∀ (x : Parameters) [NeZero x.q] (Seed : Type) [Fintype Seed] [Nonempty Seed] (χ : Seed → ℤ),
    x.Admissible → x.IsSampler χ →
      P.Uses Arity.empty.withCoin x.told { time := x.time C, qubits := x.time C } ∧
      (1 - x.badFraction) / 2 ≤ (problem x.n x.d x.m x.q χ).adv P x.told (x.time C)

omit [Fintype Seed] [Nonempty Seed] [MeasurableSpace Seed] [DiscreteMeasurableSpace Seed] [NeZero n] [NeZero q] in
/-- The first `1 + d` rows of a word that spells `(s, e)` win. -/
theorem wins_of_isKeyWord {κ : ℕ} {y : MatrixInMemory κ (1 + (d + m)) n} {s : Matrix (Fin d) (Fin n) ℤ}
    {e : Matrix (Fin m) (Fin n) ℤ} (h : IsKeyWord y s e) (j t) :
    read κ (y.setWidth (wordBits * κ * ((1 + d) * n))) (j.natAdd 1) t = s j t := by
  have entry := congrFun (congrFun h ((j.castAdd m).natAdd 1)) t
  simp only [MatrixInMemory.mat, Matrix.of_apply, Fin.append_right] at entry
  refine (congrArg BitVec.toInt ?_).trans (entry.trans (congrFun (Fin.append_left s e j) t))
  ext b hb
  have inside := Nat.mul_le_mul_left (wordBits * κ) (finProdFinEquiv (j.natAdd 1, t) : Fin ((1 + d) * n)).isLt
  rw [Nat.mul_succ] at inside
  simp only [blocks, BitVec.getElem_extractLsb', BitVec.getLsbD_setWidth]
  rw [decide_eq_true (by omega), Bool.true_and]
  rfl

variable {P : Prog Empty Empty} {N : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ} (h : SearchMLWE P N C)
include h

omit [NeZero n] in
/-- `log n ≤ lg n` -/
theorem steps_le {a κ : ℕ} (hκ : 1 ≤ κ) (hd : 1 ≤ d) (hm : 1 ≤ m) : N (2 ^ a) κ d m ≤
    2 ^ (C * ((d + m) ^ 2 * a + (d + m) ^ 4) ^ 2) * (wordBits * κ * (1 + m * d * 2 ^ a + m * 2 ^ a)) ^ C := by
  have log_le : log (2 ^ a : ℕ) ≤ a := by
    rw [Nat.cast_pow, log_pow]
    exact mul_le_of_le_one_right a.cast_nonneg ((log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
  have bits : instanceBits κ d m (2 ^ a) = wordBits * κ * (1 + m * d * 2 ^ a + m * 2 ^ a) := by
    simp only [instanceBits, matrixBits]
    ring
  rw [← bits, ← Nat.cast_le (α := ℝ)]
  refine (h.fast a κ d m hκ hd hm).trans ?_
  push_cast
  rw [← rpow_natCast 2 (C * _)]
  push_cast at log_le ⊢
  have : 0 ≤ log (2 ^ a) := log_nonneg (one_le_pow₀ one_le_two)
  gcongr
  exact one_le_two

/-- Theorem 9.1 gives the minimal statement, of the same program and constant. -/
theorem solves_of_searchMLWE : Solves P.withCoin C := by
  rintro ⟨a, d, m, q, σ, B⟩ _ Seed _ _ χ ⟨prime, hd, hm, hB, large, small⟩ ⟨bounded, moment⟩
  let n := 2 ^ a
  let T := Parameters.time ⟨a, d, m, q, σ, B⟩ C
  have time : N n (width q) d m ≤ T := steps_le h fits_width.pos hd hm
  refine ⟨(h.halts a _ d m T fits_width.pos hd hm time).uses_withCoin_qubits time _, le_trans ?_ (le_abs_self _)⟩
  let _ : MeasurableSpace Seed := ⊤
  have : DiscreteMeasurableSpace Seed := ⟨fun _ => trivial⟩
  have hσ : 0 ≤ σ := nonneg_of_mul_nonneg_right
    ((abs_nonneg _).trans (bounded (Classical.arbitrary _))) (one_pos.trans_le hB)
  have rare := h.correct a _ d m T fits_width.pos hd hm time _ _ q σ B hσ hB _ _ _ _
    (isRandomInstance χ prime bounded moment (by simpa only [Nat.cast_add] using large)
      (by simpa only [Nat.cast_add] using small))
  have value (x : Inst n d m q Seed) : (problem n d m q χ).value P.withCoin [n, width q, d, m] T x =
      outputWeight P [n, width q, d, m] T (inputWord χ x).words fun y : MatrixInMemory (width q) (1 + (d + m)) n =>
        ∀ j t, read (width q) (y.setWidth (wordBits * width q * ((1 + d) * n))) (j.natAdd 1) t = χ (x.2.1 j t) := by
    rw [words_inputWord]
    exact (value_winScore ..).trans (outputWeight_setWidth (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
      _)
  refine le_mean (fun x => value x ▸ outputWeight_nonneg _) (fun x good => ?_) rare
  refine le_of_le_of_eq ?_ (value x).symm
  refine (h.answers a _ d m T fits_width.pos hd hm time (inputWord χ x)
    ((spells χ x).1 ▸ mod_cast prime.two_le)).trans (List.sum_le_sum fun r hr => ?_)
  by_cases zero : r.weight = 0
  · simp [zero]
  refine mul_le_mul_of_nonneg_left ?_ (Prog.run_weight_nonneg _ _ _ _ _ _ _ _ r hr)
  by_cases failed : r.out = 0
  · dsimp only
    split_ifs <;> simp_all
  · have key := not_not.1 fun wrong => good ⟨r, hr, zero, failed, wrong⟩
    exact (ite_eq_left failed).trans_le (ite_eq_left (wins_of_isKeyWord key)).ge

omit h in
/-- A consequence of Theorem 9.1, whose full form is `QL.SearchMLWE`, by a program that executes `MLWE.search`.
Nothing is assumed. -/
public theorem exists_searcher :
    ∃ᵈ (P : Machine.Source) (C : ℕ), ExecutesSearchText P.long.withCoin ∧ Solves P.long.withCoin C :=
  have ⟨_, _, budgeted⟩ := exists_budgeted
  have ⟨P, _, C, search, runs⟩ := MLWE.exists_searchMLWE budgeted.certifies
  ⟨P, C, ⟨budgeted.choices, inferInstance, _, ModuleLattices.quickRadius, sameText_long P,
    fun a κ D m hD hm => (runs.consults a κ D m hD hm).queries budgeted (runs.room ..)⟩, solves_of_searchMLWE search⟩

end QL.Minimal.ModuleLWEGeneral
