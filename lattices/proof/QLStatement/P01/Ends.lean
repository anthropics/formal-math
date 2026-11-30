/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Abstract
public import QLStatement.P01.Classical
public import QLStatement.P01.Performs
public import QLStatement.P01.Text.Two.Given

/-! TRUSTED. The statements of Part 2 of paper 1: what the programs compute, and that they execute the printed
algorithms. With the oracle `Supplier.paper` nothing is assumed: the programs run the circuits of Part 1. `Assuming` is
the form under the paper's hypothesis (Sampler). In the statements on ML-KEM and ML-DSA seeds are expanded into
uniform independent values (`MLKEM`, `MLDSA`). -/

public section

namespace QL.ModuleLattices.End

open Crypto Sampler

section
variable [Supplier]

section
variable [Settings] [denseTask.Method] [halfGapTask.Method] (δ : Decoder) (P V : Prog Empty Empty) (C : ℕ)

/-- Theorem B (a). -/
@[expose] def Decoding : Prop := ModuleLattices.Decoding P V C ∧ DecodingText P V

/-- Theorem B (b), with Proposition 13.5 (a) and the worst-case problem in the abstract. -/
@[expose] def SIVP : Prop := ModuleLattices.SIVP P C ∧ LS15.Covered P C ∧ LS15.AllRates P C ∧ SIVPText P δ

/-- Theorem B (c). -/
@[expose] def CVP : Prop := ModuleLattices.CVP P C ∧ CVPText P δ

/-- Theorem B (d). -/
@[expose] def DGS : Prop := ModuleLattices.DGS P C ∧ DGSText P δ

/-- Corollary 13.2 (a). -/
@[expose] def ShortVectors : Prop := ModuleLattices.ShortVectors P C ∧ ShortVectorsText P δ

/-- Corollary 13.2 (b). -/
@[expose] def CloseVector : Prop := ModuleLattices.CloseVector P C ∧ CloseVectorText P δ

/-- After Example 13.3, for the program `P₀` of Theorem B (c). -/
@[expose] def Bound (P₀ : Prog Empty Empty) (C₀ : ℕ) : Prop := BoundVerified P₀ C₀ P V C ∧ BoundText P V

/-- The radius `ϱ` that the algorithms of Theorem C compute. -/
@[expose] noncomputable def radius [MLWE.radiusTask.Method] (d m q : ℕ) (ωsq γ₀ η : ℚ) : ℝ :=
  √(MLWE.radiusTask.run (q, d, m, ωsq, γ₀, η) : ℚ)

/-- Theorem C (a), (b) for the matrix `-A A₁⁻¹`, (c), and Section 12.5 for `n ≥ 2^30`. -/
@[expose] def List [MLWE.radiusTask.Method] : Prop :=
  ListMLWE P C V radius ∧ KEM.FamiliesFrom30 P C ∧ KEM.IdentifiedFrom30 P C ∧ KEM.PublicKeysFrom30 P C ∧ ListText P V

/-- Theorem C (b), from the `m + d` samples. -/
@[expose] def Secret [MLWE.radiusTask.Method] : Prop := SecretMLWE P C V radius ∧ SecretText P V

/-- Theorem 9.1, and the sentence on it in the abstract. -/
@[expose] def NormalForm [MLWE.radiusTask.Method] : Prop :=
  SolvesNormalForm P C ∧ (∀ b, SolvesPlain P C b) ∧ NormalFormText P

/-- Theorem 9.1 on tables of words, for `PaperDefs/P01/Cases`. -/
@[expose] def Search [MLWE.radiusTask.Method] (N : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := SearchMLWE P N C ∧ SearchText P

/-- Theorem D (a), and the sentence on it in the abstract. -/
@[expose] def Solution : Prop := SIS.Solves P C ∧ NearMinkowski P C ∧ SolutionText P δ

/-- Theorem D (a) on tables of words, for `PaperDefs/P01/Cases` and paper 2. -/
@[expose] def SIS (N : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ModuleSIS P N C ∧ SISText P δ

/-- Corollary 13.8 with Theorem D (b). -/
@[expose] def Line : Prop := NTRULine P C ∧ LineText P

end

/-- A quantum program and the constant in its bounds. -/
structure Solver : Type 1 where
  P : Prog Empty Empty
  C : ℕ

/-- … with a classical program that verifies the output. -/
structure Verified : Type 1 extends Solver where
  V : Prog Empty Empty

/-- … with a bound for its steps. -/
structure Timed (T : Type) : Type 1 extends Solver where
  N : T

/-- A quantum program, a bound for its steps, and the constants of the bound `K S^d 2^(c lg² n)`. -/
structure Quasi : Type 1 where
  P : Prog Empty Empty
  N : ℕ → ℕ → ℕ
  (K d c : ℕ)

section
variable [Settings] [MLWE.radiusTask.Method]

/-- Beside the paper: Module-LWE, one key, by the algorithm of Theorem C (a). -/
@[expose] def ModuleKey (x : ℕ → ℕ → ℕ → Quasi) : Prop :=
  ModuleLWETheorem (x · · · |>.P) (x · · · |>.N) (x · · · |>.N) ∧ ModuleKeyText (x · · · |>.P)

/-- Beside the paper: Module-LWE, the list of all keys, by the algorithm of Theorem C (a). -/
@[expose] def ModuleList (x : ℕ → ℕ → ℚ → Quasi) : Prop :=
  ModuleLWEListTheorem (x · · · |>.P) (x · · · |>.N) (x · · · |>.N) ∧ ModuleListText (x · · · |>.P)

variable (x : ℕ → Quasi)

/-- Section 12.5, in the byte formats of FIPS 203: ML-KEM, keys; the parameter families, `n ≥ 2^29`. -/
@[expose] def KeysInFamilies : Prop :=
  KEM.KeyRecoveryInFamiliesFrom29 (x · |>.P) (x · |>.N) (x · |>.K) (x · |>.d) (x · |>.c) ∧
    KeyTextsInFamilies (x · |>.P)

/-- Section 12.5, in the byte formats of FIPS 203: ML-KEM, messages; the parameter families, `n ≥ 2^30`. -/
@[expose] def MessagesInFamilies : Prop :=
  KEM.MessageRecoveryInFamiliesFrom30 (x · |>.P) (x · |>.N) (x · |>.K) (x · |>.d) (x · |>.c) ∧
    MessageTextsInFamilies (x · |>.P)

/-- Section 12.5, in the byte formats of FIPS 204: ML-DSA, signing keys; the parameter families, `n ≥ 2^30`. -/
@[expose] def SigningKeysInFamilies : Prop :=
  DSA.KeyRecoveryInFamiliesFrom30 (x · |>.P) (x · |>.N) (x · |>.K) (x · |>.d) (x · |>.c) ∧
    SigningKeyTextsInFamilies (x · |>.P)

end

/-- The programs of Part 2. -/
structure Solvers : Type 1 where
  (filtration decoding bound list secret : Verified)
  answering : Common.PolyOracleProgram → Verified
  (sivp cvp dgs short close solution line normalForm : Solver)
  (search sis : Timed (ℕ → ℕ → ℕ → ℕ → ℕ))
  moduleKey : ℕ → ℕ → ℕ → Quasi
  moduleList : ℕ → ℕ → ℚ → Quasi
  (keys messages signingKeys : ℕ → Quasi)

/-- The theorems of Part 2 on quantum algorithms and, in the last five fields, statements that apply Theorem C (a) to
keys and messages. The programs run ONE algorithm of Corollary 9.9, that of the first
program, and ONE decoder `δ` in Theorem B (d); the numbers that several algorithms compute (Corollary 13.2, Theorems
B (c) and C (a)) are computed in one way. -/
structure Hold [Settings] [denseTask.Method] [halfGapTask.Method] (δ : Decoder) [MLWE.radiusTask.Method]
    (x : Solvers) : Prop where
  /-- these numbers are computed in polynomial time -/
  numbers : QuickDense ∧ QuickHalfGap ∧ QuickRadius
  /-- Theorem A (b), Corollary 24.8, Corollary 9.9 -/
  filtration : Filters x.filtration.P x.filtration.V x.filtration.C
  /-- Theorem D (b) -/
  rankTwo : RankTwo x.filtration.P x.filtration.V x.filtration.C
  /-- the abstract, ranks `k ≤ log^O(1) n` -/
  smallRanks : SmallRanks x.filtration.P x.sivp.P x.cvp.P x.filtration.C x.sivp.C x.cvp.C
  /-- Corollary 9.9 for the text, which answers the calls in Corollary 9.11 -/
  zeroError : FindHasZeroError
  /-- Corollary 9.11, for texts -/
  anyAlgorithm : AnyAlgorithm
  /-- Corollary 9.11, for programs -/
  answering : ∀ A, Answering (x.answering A).P (x.answering A).V (x.answering A).C A
  decoding : Decoding x.decoding.P x.decoding.V x.decoding.C
  sivp : SIVP δ x.sivp.P x.sivp.C
  cvp : CVP δ x.cvp.P x.cvp.C
  dgs : DGS δ x.dgs.P x.dgs.C
  short : ShortVectors δ x.short.P x.short.C
  close : CloseVector δ x.close.P x.close.C
  bound : Bound x.bound.P x.bound.V x.bound.C x.cvp.P x.cvp.C
  list : List x.list.P x.list.V x.list.C
  secret : Secret x.secret.P x.secret.V x.secret.C
  normalForm : NormalForm x.normalForm.P x.normalForm.C
  search : Search x.search.P x.search.C x.search.N
  solution : Solution δ x.solution.P x.solution.C
  sis : SIS δ x.sis.P x.sis.C x.sis.N
  line : Line x.line.P x.line.C
  /-- this field and the next: beside the paper -/
  moduleKey : ModuleKey x.moduleKey
  moduleList : ModuleList x.moduleList
  keysInFamilies : KeysInFamilies x.keys
  messagesInFamilies : MessagesInFamilies x.messages
  signingKeysInFamilies : SigningKeysInFamilies x.signingKeys

@[expose, inherit_doc Hold]
def All (x : Solvers) : Prop := ∃ (_ : Settings) (_ : denseTask.Method) (_ : halfGapTask.Method)
  (_ : MLWE.radiusTask.Method) (δ : Decoder), Hold δ x

end

/-- «ASSUME (SAMPLER)», (Sampler): for any two programs `A₀`, `A₁` as in (Sampler), the theorems hold of programs whose
sampling oracle executes `A₀` and `A₁`. -/
@[expose] def Assuming (x : Prog Empty Empty → Prog Empty Empty → ℕ → ℕ × ℕ → ℕ → Solvers) : Prop :=
  ∀ A₀ A₁ C e₀ e, IntLat.HypSampler A₀ A₁ C e₀ e → @All (.given e₀ e A₀ A₁) (x A₀ A₁ C e₀ e)

end QL.ModuleLattices.End
