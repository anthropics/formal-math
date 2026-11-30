/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P04.End.Moduli
import QL.P04.End.Regev
import QL.P04.Intro
import QL.P04.Reals
import QL.P04.Coarse.Coarse
import QL.P04.Witness
import QLStatement.P04.Reals
import QL.Extract.Closed
import QL.Named.Library.Short

/-! # Paper 4: the end theorems, of named programs -/

namespace QL.P04

open End Common

/-! ## The end theorems -/

/-- Nothing is assumed. P04 Theorem 6.3 and Theorem 7.15, in the model with real numbers; the choices can be made. -/
theorem reductions : FineTheorem ∧ CoarseTheorem ∧ ChoicesExist := ⟨fineTheorem, coarseTheorem, exists_choices⟩

/-- The program of Lemma 2.5, and the exponent of its time. -/
def shortProgram : Tape.Source × ℕ from lem_short
/-- Nothing is assumed. P04 Lemma 2.5. -/
theorem shortProgram_spec : LemShort shortProgram.1.det shortProgram.2 := by named

/-- The machine of Proposition A.1 for Algorithm 6.2. -/
def fineProgram : Tape.Source × ℕ from implements_fine
/-- Nothing is assumed. P04 Proposition A.1 for Theorem 6.3. -/
theorem fineProgram_spec :
    WithReals (ImplementsFine (asker fineProgram)) := by named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-- The machine of Proposition A.1 for Algorithm 7.14; Remark 7.17 holds of it too. -/
def coarseProgram : Tape.Source × ℕ from implements_coarse
/-- P04 Proposition A.1 for Theorem 7.15; only Remark 7.17 assumes `BostMultiplicativity`. -/
theorem coarseProgram_spec :
    WithReals (ImplementsCoarse (asker coarseProgram) ∧ ImplementsDense (asker coarseProgram)) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-- Nothing is assumed. P04 Proposition A.1: the time is polynomial in `m_*`, `1/ε` and the length of the input. -/
theorem implementation_time (x : Numbers) (h : x.Basic) (lg : ℕ) (rank : (x.par h lg).LargeRank) :
    ((x.par h lg).Fine →
      TimeAtMost (asker fineProgram) (11 * fineProgram.2) (· = x) fun _ => (x.par h lg).ms + 2 ^ lg) ∧
    ((x.par h lg).Coarse →
      TimeAtMost (asker coarseProgram) (11 * coarseProgram.2) (· = x) fun _ => (x.par h lg).ms + 2 ^ lg) :=
  ⟨fun hF => timeAtMost_implementation _ (hF.ok h.modulus rank),
    fun hC => timeAtMost_implementation _ (hC.ok h.modulus rank)⟩

/-- The program and the number `C` of Remark 7.16 for Theorem 1.2. -/
def generalMain : (Tape.Source × ℕ) × ℕ from general_main
/-- Nothing is assumed. P04 Remark 7.16 for Theorem 1.2, with a number of its own for the time. -/
theorem generalMain_spec :
    WithReals (GeneralMain (asker generalMain.1) generalMain.2) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-- The program and the number `C` of Remark 7.16 for Theorem 1.3. -/
def generalEasy : (Tape.Source × ℕ) × ℕ from general_easy
/-- Nothing is assumed. P04 Remark 7.16 for Theorem 1.3, with a number of its own for the time. -/
theorem generalEasy_spec :
    WithReals (GeneralEasy (asker generalEasy.1) generalEasy.2) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-- The program and the number `C` of Theorem 1.2 and, with `b = true`, of Remark 1.5. -/
def mainProgram (c : ℕ) (b : Bool) : (Tape.Source × ℕ) × ℕ from thm_main c b
/-- Nothing is assumed. P04 Theorem 1.2, with a number of its own for the time. -/
theorem mainProgram_spec (c : ℕ) (b : Bool) :
    WithReals (∀ c' : ℝ, c' ≤ c → ThmMain (asker (mainProgram c b).1) c' (mainProgram c b).2 b) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-- The program and the number `C` of Theorem 1.3 and, with `b = true`, of Remark 1.5. -/
def easyProgram (c : ℕ) (b : Bool) : (Tape.Source × ℕ) × ℕ from thm_easy c b
/-- Nothing is assumed. P04 Theorem 1.3, with a number of its own for the time. -/
theorem easyProgram_spec (c : ℕ) (b : Bool) :
    WithReals (∀ c' : ℝ, c' ≤ c → ThmEasy (asker (easyProgram c b).1) c' (easyProgram c b).2 b) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-- The programs and the number `C` of Theorem 1.3 and Corollary 8.4. -/
def sppProgram (c : ℕ) : (Tape.Source × ℕ) × (Tape.Source × ℕ) × ℕ from cor_spp c
/-- Nothing is assumed. P04 Corollary 8.4, with a number of its own for the time. -/
theorem sppProgram_spec (c : ℕ) :
    WithReals (∀ c' : ℝ, c' ≤ c → ThmEasy (asker (sppProgram c).1) c' (sppProgram c).2.2 ∧
      CorSpp (asker (sppProgram c).2.1) c' (sppProgram c).2.2) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-! ### The programs that are told a number for the time -/

/-- The program and the number `C` of Theorem 1.2. -/
def toldMain (c : ℕ) : Made × ℕ from told_main c
/-- Nothing is assumed. P04 Theorem 1.2, and Section 1.1 on the second reduction. -/
theorem toldMain_spec (c : ℕ) :
    WithReals (ToldMain (toldMain c).1.oalg c (toldMain c).2 ∧ ToldSecond (toldMain c).1.oalg c (toldMain c).2) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-- The program and the number `C` of Theorem 1.3. -/
def toldEasy (c : ℕ) : Made × ℕ from told_easy c
/-- Nothing is assumed. P04 Theorem 1.3. -/
theorem toldEasy_spec (c : ℕ) : WithReals (ToldEasy (toldEasy c).1.oalg c (toldEasy c).2) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-- The program and the number `C` of Corollary 8.4. -/
def toldSpp (c : ℕ) : Made × ℕ from told_spp c
/-- Nothing is assumed. P04 Corollary 8.4. -/
theorem toldSpp_spec (c : ℕ) : WithReals (ToldSpp (toldSpp c).1.oalg c (toldSpp c).2) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-! ### The printed forms with one number `C`, and the factors of the abstract -/

section
open Real

/-- Nothing is assumed. P04 Theorem 1.2 and Remark 1.5. -/
theorem mainProgram_oneNumber (c : ℕ) (b : Bool) :
    let P := asker (mainProgram c b).1
    let C := oneNumber P (mainProgram c b).2 (3 * c + 11)
    WithReals (∀ c' : ℝ, c' ≤ c → ThmMain P c' C b ∧ TimeAtMost P C (·.Bounded c') fun x => x.n * log x.n ^ x.k) :=
  have ⟨_, _, quick, H⟩ := mainProgram_spec c b
  ⟨_, _, quick, fun c' le => (H c' le).oneNumber le⟩

/-- Nothing is assumed. P04 Theorem 1.3 and Remark 1.5. -/
theorem easyProgram_oneNumber (c : ℕ) (b : Bool) :
    let P := asker (easyProgram c b).1
    let C := oneNumber P (easyProgram c b).2 (3 * c + 11)
    WithReals (∀ c' : ℝ, c' ≤ c → ThmEasy P c' C b ∧ TimeAtMost P C (·.Bounded c') fun x => x.n ^ x.k) :=
  have ⟨_, i, quick, H⟩ := easyProgram_spec c b
  ⟨_, i, quick, fun c' le => (H c' le).oneNumber le⟩

/-- Nothing is assumed. P04 Remark 7.16 for Theorem 1.2. -/
theorem generalMain_oneNumber :
    let P := asker generalMain.1
    let C := oneNumber P generalMain.2 11
    WithReals (GeneralMain P C ∧ TimeAtMost P C ⊤ fun x => exp x.lamCoarse) :=
  have ⟨_, _, quick, H⟩ := generalMain_spec
  ⟨_, _, quick, H.oneNumber⟩

/-- Nothing is assumed. P04 Remark 7.16 for Theorem 1.3. -/
theorem generalEasy_oneNumber :
    let P := asker generalEasy.1
    let C := oneNumber P generalEasy.2 11
    WithReals (GeneralEasy P C ∧ TimeAtMost P C ⊤ fun x => exp x.lamFine) :=
  have ⟨_, i, quick, H⟩ := generalEasy_spec
  ⟨_, i, quick, H.oneNumber⟩

/-- Nothing is assumed. P04 Theorem 1.3 and Corollary 8.4 with the same number `C`. The second program computes `d` from
the number `C₀ ≤ C`, which serves for the approximation factors. -/
theorem sppProgram_oneNumber (c : ℕ) :
    let P := asker (sppProgram c).1
    let P' := asker (sppProgram c).2.1
    let C₀ := (sppProgram c).2.2
    let C := oneNumber P' (oneNumber P C₀ (3 * c + 11)) (3 * c + 11)
    WithReals (∀ c' : ℝ, c' ≤ c → (ThmEasy P c' C₀ ∧ CorSpp P' c' C₀) ∧
      (ThmEasy P c' C ∧ TimeAtMost P C (·.Bounded c') fun x => x.n ^ x.k) ∧
      (∀ x : Numbers, x.Basic → x.Bounded c' → x.DecidesEta P' (C * x.factor (log x.n + √(x.k * log x.n)))) ∧
      TimeAtMost P' C (·.Bounded c') fun x => x.n ^ x.k) :=
  have ⟨_, i, quick, H⟩ := sppProgram_spec c
  ⟨_, i, quick, fun c' le => ⟨H c' le, (H c' le).2.oneNumber (H c' le).1 le⟩⟩

/-- Nothing is assumed. P04, the abstract: the second reduction. -/
theorem mainProgram_tilde (c : ℕ) (c' : ℝ) (le : c' ≤ c) :
    TildeMin (asker (mainProgram c false).1) (fun x => x.n * log x.n ^ x.k) c' (8 * (mainProgram c false).2) :=
  have ⟨_, _, _, H⟩ := mainProgram_spec c false
  (H c' le).tilde (Nat.cast_nonneg _)

/-- Nothing is assumed. P04, the abstract: the first reduction, for GapSVP and for `nd_min`. -/
theorem easyProgram_tilde (c : ℕ) (c' : ℝ) (le : c' ≤ c) :
    TildeMin (asker (easyProgram c false).1) (fun x => x.n ^ x.k) c' (8 * (easyProgram c false).2) ∧
      TildeDet (asker (easyProgram c false).1) c' (8 * (easyProgram c false).2) :=
  have ⟨_, _, _, H⟩ := easyProgram_spec c false
  (H c' le).tilde (Nat.cast_nonneg _)

end

/-- The oracle machine of Corollary 8.3, from the program for the parameters. Below `Moduli.start`, or if the numbers do
not fit, there is no output; for `n < 2^35` the oracle is never asked. -/
def moduliProgram (c c' c₀ : ℕ) (U : Crypto.Prog Empty Empty) (s : ℕ) : Made from @cor_moduli c c' c₀ U s
/-- Nothing is assumed. P04 Corollary 8.3, for all real `a > 0` and `a'` in place of `c` and `c'`. -/
theorem moduliProgram_spec (c c' c₀ : ℕ) (h : 1 ≤ c₀) (a a' : ℝ) (pos : 0 < a) (hc : ⌈a⌉₊ = c) (hc' : ⌈a'⌉₊ = c') :
    WithReals (CorModuli (fun U s => (moduliProgram c c' c₀ U s).oalg) a a' c₀ (Moduli.start c c' c₀)
      (Moduli.const c c' c₀)) := by
  named cor_moduli c c' c₀ a a' h using fun H =>
    ⟨_, inferInstance, quickReals, fun q m i b U s hU => H U s q m b pos hc hc' i hU⟩

/-- Nothing is assumed. P04 the abstract; after Corollary 1.4: polynomial moduli, in a dimension
`Θ(n² log n / log log n)`, within `n (log n)^(3/2 + δ)`, by an oracle machine. -/
theorem moduliProgram_delta (c c' c₀ : ℕ) {a a' δ : ℝ} (pos : 0 < a) (hc : ⌈a⌉₊ = c) (hc' : ⌈a'⌉₊ = c') (hδ : 0 < δ)
    (h : (1 + a) / δ < c₀) :
    ((fun n => (dim c₀ n : ℝ)) =Θ[.atTop] fun n : ℕ => n ^ 2 * (Real.log n / Real.log (Real.log n))) ∧
    WithReals (∃ n₁, ModuliBox (fun U s => (moduliProgram c c' c₀ U s).oalg) a a' c₀ n₁
      fun n => n * Real.log n ^ (3 / 2 + δ)) :=
  have h₀ : 1 ≤ c₀ := Nat.cast_pos.1 ((by positivity : 0 < (1 + a) / δ).trans h)
  have ⟨_, _, quick, H⟩ := moduliProgram_spec c c' c₀ h₀ a a' pos hc hc'
  ⟨dim_isTheta h₀, _, _, quick, moduliBox_delta H pos hδ h⟩

/-- Nothing is assumed. P04 Lemma 8.2: the scheme of Corollary 1.4 decrypts, in both parts. -/
theorem scheme_correct : LemEnc ∧ ∀ k ≥ 1, Correct (fun _ => k) ∧ Correct (growing k) := ⟨lemEnc, fun _ => wrong_le⟩

/-- Nothing is assumed. Oracles as in P04 Theorem 1.2 and Theorem 1.3 exist. -/
theorem oracles_exist : TestsExist := testsExist

/-- The machine of Lemma A.5. -/
def mapsProgram : MadeAfter from lem_maps
/-- Nothing is assumed. P04 Lemma A.5. -/
theorem mapsProgram_spec : WithReals (LemMaps mapsProgram.oalg) := by
  named using fun H => ⟨_, inferInstance, quickReals, H⟩

/-! ## Corollary 1.4

The programs are computable functions of the program of the adversary and of its exponents. -/

open Real

/-- The program of Corollary 1.4 (a), from the program of the adversary. -/
def fixedSolver (c k : ℕ) (V : Crypto.Prog Empty Empty) (t r : ℕ) : Made from @cor_enc_fixed c k V t r
/-- Nothing is assumed. P04 Corollary 1.4 (a). -/
theorem fixedSolver_spec (c k : ℕ) (h : 1 ≤ k) (c' : ℝ) (hc : ⌈c'⌉₊ = c) :
    WithReals (CorEncFixed (mainText false) (fun V t r => (fixedSolver c k V t r).oalg) (encStart c k) k c'
      (cFixed c k)) := by
  named cor_enc_fixed c k h using fun H => ⟨_, inferInstance, quickReals, fun A V t r hA => H V t r A hA c' hc⟩

/-- Nothing is assumed. P04 the abstract: the factor of Corollary 1.4 (a) is `n^(1 + 1/k + o(1))`. -/
theorem fixedSolver_little (c k : ℕ) (h : 1 ≤ k) (c' : ℝ) (hc : ⌈c'⌉₊ = c) :
    WithReals (∃ (n₁ : ℕ) (ε : ℕ → ℝ), Filter.Tendsto ε .atTop (nhds 0) ∧
      Secure (mainText false) (fun V t r => (fixedSolver c k V t r).oalg) n₁ (fun _ => k) c'
        fun n => n ^ (1 + 1 / k + ε n)) :=
  have ⟨_, _, quick, H⟩ := fixedSolver_spec c k h c' hc
  ⟨_, _, quick, secure_little H⟩

/-- Nothing is assumed. P04, the abstract: security unless GapSVP is easy within `n^(1 + 1/k + o(1))`. -/
theorem fixedSolver_unless (k : ℕ) (h : 1 ≤ k) :
    SecureUnless (fun c V t r => (fixedSolver c k V t r).oalg) (fun _ => k)
      {γ | ∃ ε : ℕ → ℝ, Filter.Tendsto ε .atTop (nhds 0) ∧ γ = fun n : ℕ => (n : ℝ) ^ (1 + 1 / k + ε n)} :=
  secureUnless fun c =>
    have ⟨_, _, _, n₁, ε, limit, H⟩ := fixedSolver_little c k h c (Nat.ceil_natCast c)
    ⟨_, _, ⟨ε, limit, rfl⟩, n₁, H⟩

/-- The program of Corollary 1.4 (b) and, with `b = true`, of Remark 1.5, from the program of the adversary. -/
def growingSolver (c c₀ : ℕ) (b : Bool) (V : Crypto.Prog Empty Empty) (t r : ℕ) : Made from
  @cor_enc_growing c c₀ b V t r
/-- Nothing is assumed. P04 Corollary 1.4 (b); with `b = true`, Remark 1.5. -/
theorem growingSolver_spec (c c₀ : ℕ) (h : 1 ≤ c₀) (b : Bool) (c' : ℝ) (hc : ⌈c'⌉₊ = c) :
    WithReals (CorEncGrowing (mainText b) (fun V t r => (growingSolver c c₀ b V t r).oalg) (encStart c c₀)
      c₀ c' (cGrowing c c₀) b) := by
  named cor_enc_growing c c₀ h b using fun H => ⟨_, inferInstance, quickReals, fun A V t r hA => H V t r A hA c' hc⟩

/-- Nothing is assumed. P04 the abstract: Corollary 1.4 (b) gives the factor `n (log n)^(3/2 + δ)`. -/
theorem growingSolver_delta (c c₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) (h : 1 / δ < c₀) (c' : ℝ) (hc : ⌈c'⌉₊ = c) :
    WithReals (∃ n₁, Secure (mainText false) (fun V t r => (growingSolver c c₀ false V t r).oalg) n₁ (growing c₀) c'
      fun n => n * log n ^ (3 / 2 + δ)) :=
  have ⟨_, _, quick, H⟩ := growingSolver_spec c c₀ (Nat.cast_pos.1 ((one_div_pos.2 hδ).trans h)) false c' hc
  ⟨_, _, quick, secure_delta H hδ h⟩

/-- Nothing is assumed. P04, the abstract: security unless GapSVP is easy within `n (log n)^(3/2 + δ)`, for
`k = Θ(log n / log log n)`. -/
theorem growingSolver_unless (c₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) (h : 1 / δ < c₀) :
    ((fun n => (growing c₀ n : ℝ)) =Θ[.atTop] fun n : ℕ => log n / log (log n)) ∧
    SecureUnless (fun c V t r => (growingSolver c c₀ false V t r).oalg) (growing c₀)
      {fun n : ℕ => n * log n ^ (3 / 2 + δ)} :=
  ⟨growing_isTheta (Nat.cast_pos.1 ((one_div_pos.2 hδ).trans h)), secureUnless fun c =>
    have ⟨_, _, _, n₁, H⟩ := growingSolver_delta c c₀ hδ h c (Nat.ceil_natCast c)
    ⟨_, _, rfl, n₁, H⟩⟩

/-- The program of Corollary 1.4 (a) by Theorem 1.3. -/
def easySolver (c k : ℕ) (V : Crypto.Prog Empty Empty) (t r : ℕ) : Made from @cor_enc_fixed_easy c k V t r
/-- Nothing is assumed. P04, after Lemma 8.2: part (a) of Corollary 1.4 also follows from Theorem 1.3. -/
theorem easySolver_spec (c k : ℕ) (h : 1 ≤ k) (c' : ℝ) (hc : ⌈c'⌉₊ = c) :
    WithReals (CorEncFixed (easyText false) (fun V t r => (easySolver c k V t r).oalg) (encStart c k) k c'
      (cFixedEasy c k)) := by
  named cor_enc_fixed_easy c k h using fun H => ⟨_, inferInstance, quickReals, fun A V t r hA => H V t r A hA c' hc⟩

/-- Nothing is assumed. P04 Remark 1.5: Theorems 1.2, 1.3 and Corollary 1.4 (b) with `√(ln n)` for `ln n`. -/
theorem sharp_spec (c c₀ : ℕ) (h : 1 ≤ c₀) :
    WithReals (∀ c' : ℝ, c' ≤ c → ThmMain (asker (mainProgram c true).1) c' (mainProgram c true).2 true) ∧
    WithReals (∀ c' : ℝ, c' ≤ c → ThmEasy (asker (easyProgram c true).1) c' (easyProgram c true).2 true) ∧
    ∀ c' : ℝ, ⌈c'⌉₊ = c → WithReals (CorEncGrowing (mainText true)
      (fun V t r => (growingSolver c c₀ true V t r).oalg) (encStart c c₀) c₀ c' (cGrowing c c₀) true) :=
  ⟨mainProgram_spec c true, easyProgram_spec c true, growingSolver_spec c c₀ h true⟩

/-! ## Table 1.1: the adversary is an oracle -/

/-- The reduction in the row for Corollary 1.4 (a). -/
def fixedReduction (c k : ℕ) : Made from table_fixed c k
/-- Nothing is assumed. P04 Table 1.1, the row for Corollary 1.4 (a). -/
theorem fixedReduction_spec (c k : ℕ) (h : 1 ≤ k) (c' : ℝ) (hc : ⌈c'⌉₊ = c) :
    WithReals (TableFixed (fixedReduction c k).oalg (encStart c k) k c' (cFixed c k)) := by
  named table_fixed c k h using fun H => ⟨_, inferInstance, quickReals, H c' hc⟩

/-- The reduction in the row for Corollary 1.4 (b) and, with `b = true`, for Remark 1.5. -/
def growingReduction (c c₀ : ℕ) (b : Bool) : Made from table_growing c c₀ b
/-- Nothing is assumed. P04 Table 1.1, the row for Corollary 1.4 (b); with `b = true`, Remark 1.5. -/
theorem growingReduction_spec (c c₀ : ℕ) (h : 1 ≤ c₀) (b : Bool) (c' : ℝ) (hc : ⌈c'⌉₊ = c) :
    WithReals (TableGrowing (growingReduction c c₀ b).oalg (encStart c c₀) c₀ c' (cGrowing c c₀) b) := by
  named table_growing c c₀ h b using fun H => ⟨_, inferInstance, quickReals, H c' hc⟩

end QL.P04

#named
