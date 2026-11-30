/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Letters
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Math.Measure
public import QLStatement.Base.Model.Quantum
import QL.Close.Short.ToPoly
import QL.P02.Tower.End
import QL.P03.Limits.Repeat
import QL.P03.Limits.Text
import QL.P03.PartOne.Ends.Cvp
import QL.P03.PartOne.ThroughSis
import QL.P03.PartOne.Witness
import QL.P03.Prelim
import QL.P03.Side.Front
import QL.Papers.P03Basic
import QL.Quantum.Built.Formats
import QL.Quantum.Texts.Close.Bounds

/-! # Paper 3, Part 1: the minimal statements about quantum programs follow from the end theorems -/

public section

namespace QL.P03

open QL.Common Crypto Real Filter P02.End

variable {𝒢 : GateSet} {D : Common.QuantumCircuit 𝒢.Gate} {a : ℕ}

private theorem Tests.adv_eq {Y : Type} {bits : Y → List Bool} {acc} (tests : Tests D bits acc) (h : IsTest D a)
    (μ ν : PMF Y) : Cryptography.testAdvantage acc μ ν = circuitAdvantage D bits μ ν := by
  rw [circuitAdvantage, tests.eq h, (h.tests_law bits).eq h]

section
variable {n m q : ℕ} [NeZero q] {α δ : ℝ}

/-- A key and a ciphertext, with `ℤ_q` written as `ℤ_(1 q)`. -/
private def toView (v : PublicKey n m q q × (Fin n → ZMod q) × ZMod q) : Views n m q :=
  let e := ZMod.ringEquivCongr (one_mul q).symm
  ((v.1.1, fun i => e (v.1.2 i)), v.2.1, e v.2.2)

private theorem map_toView (μ : Bool) : (encryptionLaw n m q α μ).map toView = (keyLaw n m q 1 α).bind (encrypt μ) := by
  rw [← lweColumns_map_one]
  same_draws [encryptionLaw, encrypt] with k r
  simp [toView, viewOf, dotProduct, Prod.map]

omit [NeZero q] in
private theorem viewBits_toView (v : PublicKey n m q q × (Fin n → ZMod q) × ZMod q) : viewBits (toView v) =
    publicKeyDigits v.1 ++ digits (Nat.clog 2 q) v.2.1 ++ digits (Nat.clog 2 q) ![v.2.2] := by
  have same {l N N' : ℕ} (h : N = N') (y : Fin l → ZMod N) :
      modBits (fun i => ZMod.ringEquivCongr h (y i)) = digits (Nat.clog 2 N) y := by
    subst h
    simp only [ZMod.ringEquivCongr_refl_apply]
    rfl
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg (_ ++ ·) (same _ v.1.2)) rfl)
    ((same _ fun _ => v.2.2).trans (congrArg _ (List.ofFn_inj.1 rfl)))

private theorem breaksEncryption_iff : BreaksEncryption D n m q α δ ↔ BreaksRegev n m q α δ D := by
  have length : viewLen n m q = (n * m + m + n + 1) * Nat.clog 2 q := by simp only [viewLen, keyLen, one_mul]; ring
  have advantage : circuitAdvantage D viewBits ((keyLaw n m q 1 α).bind (encrypt false))
      ((keyLaw n m q 1 α).bind (encrypt true)) = circuitAdvantage D (fun v => viewBits (toView v))
        (encryptionLaw n m q α false) (encryptionLaw n m q α true) := by
    simp only [← map_toView, circuitAdvantage, Cryptography.testAdvantage, Cryptography.signedAdvantage,
      Cryptography.acceptProbability, PMF.bind_map]
    rfl
  rw [BreaksEncryption, BreaksRegev, ← length, ← funext viewBits_toView, ← advantage]
  exact ⟨fun h => ⟨h.1.isTest, _, h.1.isTest.tests_law _, h.2⟩,
    fun ⟨test, _, tests, adv⟩ => ⟨⟨test.wf, test.ins, test.out⟩, adv.trans_eq (tests.adv_eq test ..)⟩⟩

private theorem BreaksEncryption.breaksRegev (h : BreaksEncryption D n m q α δ) : BreaksRegev n m q α δ D :=
  breaksEncryption_iff.1 h

end

/-- The exponent and the number in the bound for the time may be raised. -/
private theorem solvesInTime {X I : Type} {O : I → Type} [Enc X] [Enc I] [∀ x, Enc (O x)] {P : QRunner} {e u u' n : ℕ}
    {x : X} {A : Search I O} (h : P.Solves u x A (1 - 2⁻¹ ^ n)) (exponent : P.C ≤ e) (number : u ≤ u' := by rfl) :
    SolvesInTime P.prog e u' (x, ·) A n := fun z hz =>
  QuantumTime.mono (h z hz)
    (Nat.cast_le.2 ((Nat.pow_le_pow_left (by gcongr) _).trans (Nat.pow_le_pow_right (by omega) exponent)))
    (fun _ => id) le_rfl

/-- The programs of Section 12 on the quantum machine. -/
private theorem exists_solvers (standard : 𝒢.Standard) : ∃ (P P' : Solvers QRunner) (Q : PolyOracleProgram) (e : ℕ)
    (Q₁ Q₂ : PolyOracleProgram), CvpFromLWE 𝒢.Gate P.minima P.closest cvpC Q e Q₁ Q₂ ∧
      CvpFromRegev 𝒢.Gate P'.minima P'.closest cvpC Q e Q₁ Q₂ ∧ MinimaWide 𝒢.Gate P.wide P'.wide cvpC Q e ∧
      SvpFromTests 𝒢.Gate P.shortest P'.shortest cvpC Q e Q₁ Q₂ :=
  have := standard.kitted
  have ⟨_, _, guest⟩ := exists_controlsFixed
  have ⟨_, _, first, second⟩ := P02.exists_towers
  have ⟨_, _, solved⟩ := exists_cvpOnMachine 𝒢.Gate guest first second
  ⟨_, _, _, _, _, _, solved⟩

theorem elliptical_noise : Elliptical_noise := elliptical_spec

theorem abstract_converse_detailed : Abstract_converse_detailed := by
  intro 𝒢 standard
  have := standard.kitted
  obtain ⟨_, _, D, fast, spec⟩ := exists_converse 𝒢.Gate
  refine ⟨D, ⟨_, _, fast⟩, fun n B d p hB mem ne => ?_⟩
  obtain ⟨test, acc, tests, accepts, near⟩ := spec n B d p hB mem ne
  refine ⟨⟨test.wf, test.ins, test.out⟩, ((tests.eq test).trans ((test.tests_law _).eq test).symm) ▸ accepts,
    fun τ hτ => ?_⟩
  have near := (tests.adv_eq test (noiseOnGrid B p τ) (uniformLaw _)).subst (motive := fun x => |x - _| ≤ _)
    (near τ hτ)
  exact ⟨near, fun c short fine => inv_le_of_short ne hτ near short fine⟩

theorem abstract_converse : Abstract_converse := fun 𝒢 standard =>
  (abstract_converse_detailed 𝒢 standard).imp fun _ => .imp_right fun spec n B d p hB mem ne =>
    (spec n B d p hB mem ne).imp_right And.right

private theorem BreaksDecisionLWE.breaksLWE {n m q g : ℕ} [NeZero q] [NeZero g] {α δ : ℝ}
    (h : BreaksDecisionLWE D n m q g α δ) : BreaksLWE n m q g α δ D :=
  ⟨h.1.isTest, _, h.1.isTest.tests_law _, h.2⟩

theorem corollary_12_1 : Corollary_12_1 := by
  refine ⟨cvpC, fun 𝒢 standard => ?_⟩
  obtain ⟨P, P', _, _, _, _, keys, views, -⟩ := exists_solvers standard
  generalize P.minima = P₁, P.closest = P₂ at keys
  generalize P'.minima = P₃, P'.closest = P₄ at views
  obtain ⟨_, _, _, _, _, _, -, -, -, -, keys⟩ := keys
  obtain ⟨_, _, _, _, _, _, -, -, -, -, views⟩ := views
  refine ⟨P₁.prog, P₂.prog, P₃.prog, P₄.prog, P₁.C + P₂.C + P₃.C + P₄.C,
    fun n m q _ α2 δ D hn hm hq hα hα' hδ hδ' wide => ?_⟩
  have : NeZero m := ⟨by omega⟩
  have params : CvpParams cvpC n m q α2 δ := ⟨hn, hm, hq, hα, hα', hδ, hδ', wide⟩
  refine ⟨fun g _ breaks => ?_, fun breaks => ?_⟩
  · obtain ⟨⟨minima, closest⟩, -⟩ := keys n m q g α2 δ D params breaks.breaksLWE
    exact ⟨solvesInTime minima (by omega), solvesInTime closest (by omega)⟩
  · obtain ⟨⟨minima, closest⟩, -⟩ := views n m q α2 δ D params breaks.breaksRegev
    exact ⟨solvesInTime minima (by omega), solvesInTime closest (by omega)⟩

theorem corollary_12_1_for_SVP : Corollary_12_1_for_SVP := by
  refine ⟨cvpC, fun 𝒢 standard => ?_⟩
  obtain ⟨P, P', _, _, _, _, -, -, -, solved⟩ := exists_solvers standard
  generalize P.shortest = P₁, P'.shortest = P₂ at solved
  obtain ⟨_, _, _, _, _, _, -, -, -, -, solved⟩ := solved
  refine ⟨P₁.prog, P₂.prog, P₁.C + P₂.C, fun n m q _ α2 δ D hn hm hq hα hα' hδ hδ' wide => ?_⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨keys, views⟩ := solved n m q α2 δ D ⟨hn, hm, hq, hα, hα', hδ, hδ', wide⟩
  exact ⟨fun g _ breaks => solvesInTime (keys g breaks.breaksLWE).1 (by omega),
    fun breaks => solvesInTime (views breaks.breaksRegev).1 (by omega)⟩

theorem corollary_12_1_polynomial_factors : Corollary_12_1_polynomial_factors := by
  refine ⟨cvpC, fun 𝒢 standard => ?_⟩
  obtain ⟨P, P', _, _, _, _, keys, views, -, shortest⟩ := exists_solvers standard
  have solved := polynomialFactors shortest keys views
  generalize P.shortest = P₁, P.closest = P₂, P'.shortest = P₃, P'.closest = P₄ at solved
  refine ⟨P₁.prog, P₂.prog, P₃.prog, P₄.prog, P₁.C + P₂.C + P₃.C + P₄.C, fun c => (solved c).imp ?_⟩
  rintro d ⟨keys, views⟩ t ht
  filter_upwards [keys, views t ht, eventually_ge_atTop 2]
    with n keys views hn m q _ α2 δ D hm hq hα hα' hδ hδ' wide poly
  have params : CvpParams cvpC n m q α2 δ := ⟨hn, hm, hq, hα, hα', hδ, hδ', wide⟩
  refine ⟨fun g _ breaks => ?_, fun samples breaks => ?_⟩
  · obtain ⟨shortest, closest⟩ := keys m q g α2 δ D params poly breaks.breaksLWE
    exact ⟨solvesInTime shortest (by omega) poly, solvesInTime closest (by omega) poly⟩
  · obtain ⟨shortest, closest⟩ := views m q α2 δ D params poly samples breaks.breaksRegev
    exact ⟨solvesInTime shortest (by omega) poly, solvesInTime closest (by omega) poly⟩

theorem remark_12_2 : Remark_12_2 := by
  refine ⟨cvpC, fun 𝒢 standard => ?_⟩
  obtain ⟨P, P', _, _, _, _, -, -, solved, -⟩ := exists_solvers standard
  generalize P.wide = P₁, P'.wide = P₂ at solved
  obtain ⟨_, _, _, _, _, _, -, -, -, solved⟩ := solved
  refine ⟨P₁.prog, P₂.prog, P₁.C + P₂.C, fun n m q _ α2 δ D hn hm hq hα hα' hδ hδ' wider => ?_⟩
  have rank : (2 : ℝ) ≤ n := mod_cast hn
  have digits : 1 ≤ logb 2 n := (le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by simpa using rank)
  have samples : (m : ℝ) ≤ n * m * logb 2 n :=
    (le_mul_of_one_le_left m.cast_nonneg (by linarith)).trans (le_mul_of_one_le_right (by positivity) digits)
  have ratio : (1 : ℝ) ≤ m / δ := (one_le_div (mod_cast hδ)).2 (mod_cast hδ'.trans (mod_cast one_le_two.trans hm))
  have wide : cvpC * √m * logb 2 (m / δ) ≤ √α2 * q := le_trans (by gcongr; exact logb_nonneg one_lt_two ratio) wider
  obtain ⟨keys, views⟩ := solved n m q α2 δ D ⟨hn, hm, hq, hα, hα', hδ, hδ', wide⟩ wider
  exact ⟨fun g _ breaks => solvesInTime (keys g breaks.breaksLWE).1 (by omega),
    fun breaks => solvesInTime (views breaks.breaksRegev).1 (by omega)⟩

theorem abstract_Regev_detailed : Abstract_Regev_detailed := by
  intro 𝒢 standard
  obtain ⟨_, P', _, _, _, _, -, views, -⟩ := exists_solvers standard
  have solved := views.params
  generalize P'.closest = P at solved
  refine ⟨P.prog, P.C, fun c t ht => (solved c t ht).imp fun C large => ?_⟩
  filter_upwards [large] with n large q _ D m α2 prime hq hq' breaks
  obtain ⟨time, closest⟩ := large q D prime hq hq' breaks.breaksRegev
  exact solvesInTime closest le_rfl time

theorem abstract_Regev : Abstract_Regev := by
  intro 𝒢 standard
  obtain ⟨_, P', _, _, _, _, -, views, -⟩ := exists_solvers standard
  have solved := views.params
  generalize P'.closest = P at solved
  let ι := (ℕ × ℕ × ℕ × ℕ) × Common.QuantumCircuit 𝒢.Gate × Σ r, RatMatrix r r × RatVector r
  let δ (z : ι) : ℚ := 1 / (4 * z.1.1 ^ z.1.2.2.2)
  let u (z : ι) := cvpTime z.1.2.1 (regevAlphaSq z.1.1) (δ z)
  let x (z : ι) := (((z.1.1, z.1.2.1, z.1.2.2.1, unary z.1.2.2.2), z.2.1), z.2.2.2)
  have numbers {Γ : Ctx} {φ : Γ.ι → ι} (given : Poly Γ fun i => x (φ i)) :
      Poly Γ (fun i => regevAlphaSq (φ i).1.1) ∧ Poly Γ fun i => δ (φ i) := by
    have rank := given.fst.fst.fst
    have power := PolyU.of_unary given.fst.fst.snd.snd.snd
    exact ⟨by poly [regevAlphaSq], by poly⟩
  have given : Poly (told u x) x := poly_told.2
  have given' : Poly (untoldCtx u x) x := poly_untold
  obtain ⟨P₀, e, front⟩ := exists_qtime_front (u := u) (x := x) (β := fun z => RatVector z.2.2.1)
    (x' := fun z => (((z.1.1, z.1.2.1, z.1.2.2.1, regevAlphaSq z.1.1, δ z), z.2.1), z.2.2.2)) P.prog P.C
    (((given.fst.fst.fst.mk (given.fst.fst.snd.fst.mk (given.fst.fst.snd.snd.fst.mk
      ((numbers given).1.mk (numbers given).2)))).mk given.fst.snd).mk given.snd)
    (by have := given'.fst.fst.snd.fst; have := numbers given'; poly [cvpTime])
  refine ⟨P₀, e, fun c t ht => (solved c t ht).imp fun C large => ?_⟩
  filter_upwards [large] with n large q _ D m α2 prime hq hq' breaks B hB
  obtain ⟨time, closest⟩ := large q D prime hq hq' breaks.breaksRegev
  exact FindsInTime.mono (front ((n, m, q, c), D, ⟨n - 1, B⟩) _ _ (closest B hB)) le_rfl time le_rfl

/-! ## The hypotheses can be satisfied, over the gates of the machine -/

private instance : Gates.Turned GateSet.machine.Gate := machineKit_fits.turning

/-- Theorems A and 5.1 -/
example : ∃ (n p : ℕ) (B : RatMatrix n n) (τ2 δ : ℚ) (D : Common.QuantumCircuit GateSet.machine.Gate),
    1 ≤ n ∧ 1 ≤ p ∧ HasIndependentColumns B ∧
    0 < τ2 ∧ 0 < δ ∧ δ ≤ 1 ∧ IsDistinguisher D (n * p) ∧
      δ ≤ circuitAdvantage D (digits p) (noiseModLattice B p √τ2) (uniformLaw _) := by
  obtain ⟨⟨n, p, B, τ2, δ, D, acc, hn, basis, hτ, hδ, hδ', test, tests⟩, adv⟩ := exists_instance GateSet.machine.Gate
  refine ⟨n, p, B, τ2, δ, D, hn, Nat.pos_of_ne_zero ?_, basis, hτ, hδ, hδ', ⟨test.wf, test.ins, test.out⟩,
    adv.trans_eq (tests.adv_eq test ..)⟩
  rintro rfl
  have onePoint : Subsingleton (Fin n → ZMod (2 ^ 0)) := inferInstanceAs (Subsingleton (Fin n → Fin 1))
  have same : noiseOnGrid B 0 √τ2 = uniformLaw _ :=
    (PMF.eq_pure_of_support fun _ _ => Subsingleton.elim _ 0).trans
    (PMF.eq_pure_of_support fun _ _ => Subsingleton.elim _ 0).symm
  simp [advantage, same, Cryptography.testAdvantage, Cryptography.signedAdvantage, hδ.not_ge] at adv

/-- Corollary 12.1 (b) and Remark 12.2, for every constant -/
example (C : ℕ) : ∃ (n m q : ℕ) (_ : NeZero q) (α2 δ : ℚ) (D : Common.QuantumCircuit GateSet.machine.Gate),
    CvpParams C n m q α2 δ ∧ C * √(n * m * logb 2 n) * logb 2 (m / δ) ≤ √α2 * q ∧
      BreaksEncryption D n m q √α2 (2 * δ + 2 * √(q ^ (n + 1) / 2 ^ m)) :=
  have ⟨n, m, q, _, α2, δ, D, params, wide, breaks⟩ := exists_breaksRegev GateSet.machine.Gate C
  ⟨n, m, q, ‹_›, α2, δ, D, params, wide, breaksEncryption_iff.2 breaks⟩

end QL.P03
