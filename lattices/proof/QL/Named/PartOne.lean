/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Sampler
import QL.Named.Gates
import QL.Named.Library.Quantum
import QL.P01.PartOneEnd
import QL.P01.Part1.Written.Basic
import QL.P01.Qubits
import QL.P01.Ideal.Long
import QL.P01.Ball.Theorem
import QL.P01.Trace.Deviation
import QL.P01.Claims.SharpFirst
import QL.P01.Claims.Lattices.Ideals
import QL.Quantum.GateSets.Elementary
import QL.Close.Words.Long

/-! # Paper 1, Parts 1 and 4: the end theorems, of named programs -/

namespace QL.IntLat

open Crypto Long Sieve Sampler
open Named (Triple after)

/-! ## The main results of Part 1 -/

/-- The exponent of the length of the data in Corollary 1.5. -/
def dataLength : ℕ from exists_shortData
private theorem shortData_of_le : ∀ e ≥ dataLength, ShortData e := by named

/-- Corollary 1.5 (a): the data have `poly(β)` bits. -/
theorem shortData_named : ShortData dataLength := shortData_of_le _ le_rfl

/-! Steps, for every large enough bound; `copies_named` and `oneConstant_named` are the end theorems. -/

/-- The program of Theorem 1.1. -/
def rotator : Resumed × ℕ from thm_rotations
private theorem rotations_named : ∀ N, Allows rotator.2 N → ThmRotations rotator.1.prog N := by named

/-- The program of Theorem 1.4 (a). -/
def dualFinder : Resumed × ℕ from thm_shortDual
private theorem shortDual_named : ∀ N, Allows dualFinder.2 N → ThmShortDual dualFinder.1.prog N := by named

/-- The program of Theorem 1.4 (b). -/
def halfDecoder : Source × ℕ from thm_decoder
private theorem decoder_named : ∀ N, Allows halfDecoder.2 N → ThmDecoder halfDecoder.1.prog N := by named

/-- The program of Theorem 1.4 (c). -/
def gaussSampler : Triple Source from thm_sampler
private theorem sampler_named : ∀ N, Allows gaussSampler.C N → ThmSampler gaussSampler.1.prog N gaussSampler.e := by
  named

/-- The program of Theorem 1.4 (d). -/
def splitter : Source × ℕ from thm_summands
private theorem summands_named : ∀ N, Allows splitter.2 N → ThmSummands splitter.1.prog N := by named

/-- The constant for two programs, if data of at most `(l + 2)^e` bits are not counted for the second one. -/
def raised (C₀ C₁ e : ℕ) : ℕ := C₀ + C₁ * (e + 2)

/-- The constant of Corollary 1.5. -/
def samplerC : ℕ := raised dualFinder.2 gaussSampler.C dataLength

private theorem corSampler_named :
    ∀ N, Allows samplerC N → CorSampler dualFinder.1.prog gaussSampler.1.prog N dataLength gaussSampler.e :=
  have raise {C₀ C₁ e N} (h : Allows (raised C₀ C₁ e) N) : Allows (C₀ + C₁ * (e + 2)) N := h
  fun N h => cor_sampler shortDual_named shortData_named sampler_named N (raise h)

/-- Section 7.3, first sentence: steps and qubits are at most `(N(m + 1, 145 m²) + N(m, 144 m²)) β^C`. -/
theorem copies_named : let N (C m β : ℕ) : ℝ := (parN (m + 1) (145 * m ^ 2) + parN m (144 * m ^ 2)) * β ^ C
    ThmRotations rotator.1.prog (N rotator.2) ∧ ThmShortDual dualFinder.1.prog (N dualFinder.2) ∧
    ThmDecoder halfDecoder.1.prog (N halfDecoder.2) ∧
    ThmSampler gaussSampler.1.prog (N gaussSampler.C) gaussSampler.e ∧
    ThmSummands splitter.1.prog (N splitter.2) ∧
    CorSampler dualFinder.1.prog gaussSampler.1.prog (N samplerC) dataLength gaussSampler.e :=
  ⟨rotations_named _ (allows_copySum le_rfl), shortDual_named _ (allows_copySum le_rfl),
    decoder_named _ (allows_copySum le_rfl), sampler_named _ (allows_copySum le_rfl),
    summands_named _ (allows_copySum le_rfl), corSampler_named _ (allows_copySum le_rfl)⟩

/-- P01 abstract: widths at least `6 max(m, log(1/ε))^(1/2)`. -/
theorem samplesFromWidth_named :
    SamplesFromWidth dualFinder.1.prog gaussSampler.1.prog (TT (samplerC + 81)) dataLength gaussSampler.e :=
  (corSampler_named _ (allows_TT le_rfl)).samplesFromWidth

/-- Corollary 1.5 (b), last sentence, for every large constant, among them `constT`. -/
theorem sampler_conditionally {C : ℕ} (large : samplerC + 81 ≤ C) {m : ℕ} (hm : 1 ≤ m) {G : Matrix (Fin m) (Fin m) ℤ}
    {ε Sg c} (wide : IsWide G Sg ε) {H : Type} (past : PMF H) {χ : H → Matrix (Fin m) (Fin m) ℤ}
    (valid : ∀ x, IsInput G (χ x) ε) : Program.NearAfter gaussSampler.1.prog past (G, ε, Sg, c)
      (fun x => (G, χ x, ε, Sg, c)) (TT C m) id (gaussProb G Sg c) ε :=
  (corSampler_named _ (allows_TT large)).conditionally hm wide past valid

/-- The program of Proposition 7.3. -/
def widthSampler : Source × ℕ from prop_samples

/-- Proposition 7.3, the measurement. -/
theorem samples_named : PropSamples widthSampler.1.prog widthSampler.2 := by named

/-- The program of Proposition 7.4. -/
def dualHalver : Source × ℕ from prop_shape

/-- Proposition 7.4. -/
theorem shape_named : PropShape dualHalver.1.prog dualHalver.2 := by named

/-- The program of Proposition 7.5. -/
def dualShortener : Source × ℕ from prop_dual

/-- Proposition 7.5. -/
theorem dual_named : PropDual dualShortener.1.prog dualShortener.2 := by named

/-- The methods for what Parts 1 to 3 leave open, with which the theorems of `QL/Named` are stated, take polynomial
time. -/
theorem quickMethods_named : ModuleLattices.QuickMethods := ModuleLattices.quickMethods

/-! ## (Sampler) -/

/-- The programs `𝒜₀`, `𝒜₁` of (Sampler), the constant of their time and the exponents of their outputs. -/
def oraclePair : Resumed × Source × ℕ × ℕ × ℕ from hyp_sampler

/-- Lemma 9.6 (c). The constant `C` of the time also bounds the length of the stored output (`matBits_storedWords_le`);
`e₀` and `e` are the exponents of the lengths of the outputs of `𝒜₀` and `𝒜₁`. -/
theorem hypSampler_named :
    let 𝒜₀ := oraclePair.1.prog; let 𝒜₁ := oraclePair.2.1.prog
    let C := oraclePair.2.2.1; let e₀ := oraclePair.2.2.2.1; let e := oraclePair.2.2.2.2
    (RunsInstance 𝒜₀ 𝒜₁ C e₀ e ∧ e₀ < C) ∧ HypSampler 𝒜₀ 𝒜₁ C (0, e₀) e := by
  named

end QL.IntLat

/-! ## Theorem 26.1 -/

namespace QL.Ball

open Crypto IntLat
open QL.Named (after)

extract exists_narrowSamples

/-- The program that samples. It shares its constant with `circuitWriter table`. -/
def wideSampler (table : BinaryTree) : Long.Source × ℕ := after (after (@exists_narrowSamples.xdata table))

/-- The program that writes the unitary circuit; `table` holds words over the set of gates for the gates of the
machine. -/
def circuitWriter (table : BinaryTree) : Long.Printer from (@exists_narrowSamples table).1

/-- The program that lists the uniform part of this circuit. -/
def circuitLister (table : BinaryTree) : Tape.Source from (@exists_narrowSamples table).2.1

/-- The program that lists the points within distance one. -/
def pointLister : Long.Source × ℕ from exists_closeVectors
/-- Theorem 26.1 (a): `pointLister` carries out the algorithm, every constant being named. -/
theorem closeVectors_named : ∀ C ≥ pointLister.2, CloseVectors pointLister.1.prog C := by named

private theorem narrowSamples {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) : ∀ C ≥ (wideSampler table).2,
    NarrowSamples (wideSampler table).1.prog C 𝒢 (circuitWriter table).prog
      (circuitLister table).det := by named

/-- Theorem 26.1 (b): `wideSampler` carries out the algorithm and `circuitWriter` writes its unitary circuit, every
constant being named. -/
theorem narrowSamples_named : GateSet.OverElementary fun 𝒢 table => ∀ C ≥ (wideSampler table).2,
    NarrowSamples (wideSampler table).1.prog C 𝒢 (circuitWriter table).prog
      (circuitLister table).det :=
  .of_tables fun _ _ => narrowSamples

/-- Overview, Organization, Parts 1 and 4: decoding from the Gram matrix alone. -/
theorem fromGram_named : DecodesFromGram dualFinder.1.prog halfDecoder.1.prog pointLister.1.prog
    (dualFinder.2 + 81 + (halfDecoder.2 + 81 + pointLister.2) * (dataLength + 2)) dataLength :=
  decodesFromGram (shortDual_named _ (allows_TT (Nat.le_add_right ..))) shortData_named
    (fun _ le => decoder_named _ (allows_TT (le_of_add_le_left le)))
    (fun _ le => closeVectors_named _ (le_of_add_le_right le)) (Nat.le_add_left ..)

end QL.Ball

/-! ## The theorems on ideals with the printed bounds

The programs and the constants are functions of the constant `C₂` of Lemma 29.11. -/

namespace QL.NumberFields

/-- The programs `P` execute the printed algorithms, and the four statements hold of them with the constant `C_T`. -/
abbrev Programs.Solve (P : Programs) (𝒦 : Fields) (C₂ CT : ℕ) : Prop :=
  PrintedIdeals 𝒦 (idealC C₂) C₂ CT P.forms.prog P.vectors.prog P.subfields.prog P.aux.prog P.sample.prog

/-- The five programs for the constant `C₂` and the constant `C_T` of their time. -/
def longPrograms (C₂ : ℕ) : Programs × ℕ from exists_printed C₂

/-- The programs for all fields. -/
def idealPrograms : Programs × ℕ := longPrograms devC

/-- Theorem 26.3 (a) and (b); Proposition 30.5; Proposition 30.6. For all fields, with `C = 2²⁰ C₂²` for the value
`devC` of `C₂`, and every larger `C_T`. -/
theorem printed_named_of_le : ∀ CT ≥ idealPrograms.2, idealPrograms.1.Solve (fun _ _ _ => True) devC CT := by
  named exists_printed devC one_le_devC (fun _ _ _ => True) fun _ _ _ _ _ K _ _ _ _ => deviation K

@[inherit_doc printed_named_of_le]
theorem printed_named : idealPrograms.1.Solve (fun _ _ _ => True) devC idealPrograms.2 := printed_named_of_le _ le_rfl

/-- The fields with one complex conjugation (totally real and CM fields), by Remark 29.12: `C₂ = 2`,
`C = 2²²`. -/
theorem printed_named_unique :
    ∀ CT ≥ (longPrograms 2).2, (longPrograms 2).1.Solve (fun K _ _ => conjugationCount K = 1) 2 CT := by
  named exists_printed 2 one_le_two (fun K _ _ => conjugationCount K = 1)
    fun _ _ _ _ h _ _ _ _ φ => deviation_of_unique (conjCount_congr φ ▸ h)

/-- The abstract: factors `n^O(1)` times the root discriminant. -/
theorem approximatesInIdeals_named :
    ApproximatesInIdeals idealPrograms.1.vectors.prog (idealC devC) (IntLat.TT idealPrograms.2) :=
  printed_named.2.vectors.approximates printed_named.2.pos.le fun _ _ => by unfold IntLat.TT; positivity

end QL.NumberFields

/-! ## The written circuits that answer the calls of the Las Vegas algorithms -/

namespace QL.IntLat

extract exists_qubits QL.NumberFields.exists_idealQubits

/-- The program that writes the circuit of Corollary 5.3, with its constant. -/
def amplifyWriter (table : BinaryTree) : Tape.Source × ℕ from @amplify_circuit table
private theorem amplifyCircuit {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    AmplifyCircuit 𝒢 (amplifyWriter table).1.det (amplifyWriter table).2 := by named

/-- The program that writes the circuit of Proposition 7.3, the program that lists its uniform part, and their
constant. -/
def samplesWriter (table : BinaryTree) : Tape.Source × Tape.Source × ℕ from @samples_circuit table
private theorem samplesCircuit {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    SamplesCircuit 𝒢 (samplesWriter table).1.det (samplesWriter table).2.2 (samplesWriter table).2.1.det := by named

/-- Corollary 5.3, the circuit. -/
theorem amplifyCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    AmplifyCircuit 𝒢 (amplifyWriter table).1.det (amplifyWriter table).2 :=
  .of_tables fun _ _ => amplifyCircuit

/-- Proposition 7.3, the circuit. -/
theorem samplesCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    SamplesCircuit 𝒢 (samplesWriter table).1.det (samplesWriter table).2.2 (samplesWriter table).2.1.det :=
  .of_tables fun _ _ => samplesCircuit

/-- The exponents `d` with which `β^d` bounds the bits of the calls, in Part 1 and in Section 30. -/
def callExponents : ℕ × ℕ :=
  (exists_qubits.xdata, NumberFields.exists_idealQubits.xdata NumberFields.devC)

private theorem fewQubits : ∀ c c', ∀ C ≥ callExponents.1 * (c + c' + 80), RotationQubits c c' C ∧ DualQubits c C := by
  named exists_qubits

private theorem fewIdealQubits : ∀ c, ∀ C ≥ callExponents.2 * (c + 80), ∀ 𝒦 : NumberFields.Fields,
    (∀ (K : Type) [Field K] [NumberField K] [NumberFields.GaloisOverReal K], 𝒦 K →
      NumberFields.deviating NumberFields.devC K) → NumberFields.IdealQubits 𝒦 NumberFields.devC c C := by
  named NumberFields.exists_idealQubits NumberFields.devC NumberFields.one_le_devC

/-! ## One constant -/

open Ball NumberFields

/-- The sum of a list. -/
def total (l : List ℕ) : ℕ := l.sum

theorem le_total {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ total l := List.le_sum_of_mem h

/-- The constant `C_T` of (1.1), for the set of gates with the words `table`. -/
def constT (table : BinaryTree) :
    ℕ := total [rotator.2 + 81, dualFinder.2 + 81, halfDecoder.2 + 81, gaussSampler.C + 81,
  splitter.2 + 81, samplerC + 81, pointLister.2, (wideSampler table).2, idealPrograms.2,
  callExponents.1 * ((samplesWriter table).2.2 + (amplifyWriter table).2 + 80),
  callExponents.2 * ((samplesWriter table).2.2 + 80)]

/-- Theorem 1.1, Theorem 1.4, Corollary 1.5, with (1.1): one constant serves these, Theorems 26.1, 26.3 and Propositions
30.5, 30.6, and so does every larger one. It also bounds the qubits of the circuits of Corollary 5.3 and Proposition
7.3, written over the set of gates, that answer the calls of the Las Vegas algorithms (Definition A.8). -/
theorem oneConstant_named : GateSet.OverElementary fun 𝒢 table => ∀ C ≥ constT table,
    (ThmRotations rotator.1.prog (TT C) ∧ ThmShortDual dualFinder.1.prog (TT C) ∧
      ThmDecoder halfDecoder.1.prog (TT C) ∧ ThmSampler gaussSampler.1.prog (TT C) gaussSampler.e ∧
      ThmSummands splitter.1.prog (TT C) ∧
      CorSampler dualFinder.1.prog gaussSampler.1.prog (TT C) dataLength gaussSampler.e ∧
      CloseVectors pointLister.1.prog C ∧
      NarrowSamples (wideSampler table).1.prog C 𝒢 (circuitWriter table).prog
        (circuitLister table).det ∧
      idealPrograms.1.Solve (fun _ _ _ => True) devC C) ∧
    let c := (samplesWriter table).2.2; let c' := (amplifyWriter table).2
    SamplesCircuit 𝒢 (samplesWriter table).1.det c (samplesWriter table).2.1.det ∧
      AmplifyCircuit 𝒢 (amplifyWriter table).1.det c' ∧
      RotationQubits c c' C ∧ DualQubits c C ∧ IdealQubits (fun _ _ _ => True) devC c C := by
  refine .of_tables fun _ _ words C le => ?_
  unfold constT at le
  refine ⟨⟨rotations_named _ (allows_TT ?_), shortDual_named _ (allows_TT ?_), decoder_named _ (allows_TT ?_),
    sampler_named _ (allows_TT ?_), summands_named _ (allows_TT ?_), corSampler_named _ (allows_TT ?_),
    closeVectors_named _ ?_, narrowSamples words _ ?_, printed_named_of_le _ ?_⟩, samplesCircuit words,
    amplifyCircuit words, and_assoc.1 ⟨fewQubits _ _ _ ?_,
      fewIdealQubits _ _ ?_ _ fun _ _ _ _ _ K _ _ _ _ => deviation K⟩⟩
  all_goals exact (le_total (by simp only [List.mem_cons, true_or, or_true])).trans le

end QL.IntLat

#named
