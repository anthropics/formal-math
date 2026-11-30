/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03
public import QLStatement.P03.PartOne
import QL.Close.Short.FP
import QL.P03.Limits.InLetters
import QL.P03.Limits.InTurn
import QL.P03.Limits.Repeat
import QL.P03.PartOne.Plain
import QL.Quantum.Closings.Coded
import QL.Papers.P03Basic
import QL.Quantum.Texts.Close.Bounds

/-! # Paper 3: Theorem A, the text after it and Corollary 5.2, with the laws of the outputs -/

namespace QL.P03

open QL.Common Real Alg
open Crypto (Prog)

variable {𝒢 : GateSet}

theorem LawAndTime.returns {X Y : Type} [Enc X] [Enc Y] {P R Q e N} {x : X} {D : QuantumCircuit 𝒢.Gate}
    {μ : PMF (Option Y)} (h : LawAndTime P R Q e N x D μ) : ReturnsInLinearTime P R Q e N x D μ :=
  ⟨h.calls, fun good => h.time good _ fun ν near => by
    have close := (μ.map some).pr_le_add_tv ν {o | ∃ y ∈ o, good y}
    have marked : μ.prob {o | good o} ≤ (μ.map some).prob {o | ∃ y ∈ o, good y} :=
      (μ.pr_map ..).symm ▸ μ.pr_mono fun y fine => ⟨y, rfl, fine⟩
    have errors : (2⁻¹ : ℝ) ^ (bitSize x + 7) ≤ 2⁻¹ ^ bitSize x := half_pow_le le_self_add
    rw [PMF.tv_comm] at near
    linarith⟩

/-- The two forms from the program `P` that writes the circuits and the program `P'` that applies them: `P'` runs behind
a host that reads the standard code of the input. -/
theorem exists_twoForms (standard : 𝒢.Standard) {ι : Type} {X : ι → Type} [∀ i, Enc (X i)] (x : ∀ i, X i)
    (D : ι → QuantumCircuit 𝒢.Gate) (P : PolyOracleProgram) (P' : PolyQuantumProgram) (l e : ℕ) : ∃ A : TwoForms,
    ∀ i {Y : Type} [Enc Y] [Enc.Injective Y] {Z N ε} {Q p : ℝ} {good : Y → Prop} {μ} {Φ : PMF (Option Y) → Prop},
      1 ≤ N → (∀ ν, Φ ν → p ≤ ν.prob {o | ∃ y ∈ o, good y}) → Φ μ →
      P.Coherent 0 (x i) (D i) ⌊Q⌋₊ (N * (bitSize (x i) + 2) ^ e) (· = μ) 𝒢.Gate →
      P'.Applies l Z P (x i) (D i) ⌊Q⌋₊ N ε Φ → A.FindsInLinearTime N (x i) (D i) Q good p := by
  have := standard.turned
  obtain ⟨H, C, coded⟩ := PolyQuantumProgram.exists_qtime_coded l x D P'
  refine ⟨⟨P, H, e + C⟩, fun i _ _ _ _ _ _ _ _ _ _ _ pos success finds coherent applies =>
    ⟨coherent.mono le_rfl ?_ fun _ same => success _ (same ▸ finds),
      (coded i pos (applies.mono le_rfl success)).mono ?_ (fun _ => id) le_rfl⟩⟩ <;> gcongr <;> simp

public theorem corollary_5_2_of {C : ℕ} (h : ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ P R P' e, Fixed 𝒢.Gate P R P' C e) :
    Corollary_5_2 := by
  refine ⟨C, fun 𝒢 standard => ?_⟩
  obtain ⟨P, _, P', e, l, Z, _, _, _, _, _, _, fixed⟩ := h 𝒢 standard
  obtain ⟨forms, two⟩ := exists_twoForms standard (fun x : FixedIn 𝒢.Gate => x.data) (·.D) P P' l e
  refine ⟨forms, fun m n q g _ _ A α2 δ D hm hn hq hα hδ hδ' hD adv => ?_⟩
  obtain ⟨μ, finds, coherent, -, applies, -⟩ := fixed m n q g A α2 δ D hm hn hq hα hδ hδ' hD.isTest
  refine two ⟨⟨m, n, q, g, A, α2, δ, hm, hn, hq, NeZero.one_le, hα, hδ, hδ'⟩, D, hD.isTest⟩
    (Nat.ceil_pos.2 (one_div_pos.2 hδ)) (fun ν short => (short _ (hD.isTest.tests_law _) adv).trans (ν.pr_mono ?_))
    finds coherent applies
  rintro _ ⟨x, rfl, ne, kernel, short⟩
  refine ⟨x, rfl, short, ne, funext fun j => ?_⟩
  simpa [Matrix.mulVec, dotProduct] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).2 (kernel j)

public theorem corollary_5_2_detailed : Corollary_5_2_detailed := by
  refine ⟨fixedC, fun 𝒢 standard => ?_⟩
  have := standard.turned
  obtain ⟨P, R, e, forms⟩ := exists_lawAndTime_fixed 𝒢.Gate
  refine ⟨P, R, e, fun m n q g _ _ A α2 δ D hm hn hq hα hδ hδ' hD => ?_⟩
  obtain ⟨μ, both, finds⟩ := forms ⟨⟨m, n, q, g, A, α2, δ, hm, hn, hq, NeZero.one_le, hα, hδ, hδ'⟩, D, hD.isTest⟩
  have success adv ν near := finds ν near _ (hD.isTest.tests_law _) adv
  exact ⟨μ, both.returns, fun adv =>
    ⟨success adv μ ((PMF.tv_self _).le.trans (by positivity)), both.finds (success adv)⟩⟩

/-! ## Rounds -/

section
variable {S : Interface} {L : Laws S} {Y : Type} {f : ℕ → Alg S (Option Y)}

theorem wp_firstSome_nil (g) : (firstSome [] f).wp (L.fn 0) 0 g = g none := by
  rw [firstSome, wp_bind, wp_forEachUntil_nil (L.good 0), zero_add]
  rfl

theorem wp_firstSome_concat (l : List ℕ) (j : ℕ) (g) : (firstSome (l ++ [j]) f).wp (L.fn 0) 0 g =
    (firstSome l f).wp (L.fn 0) 0 fun o => o.elim ((f j).wp (L.fn 0) 0 g) fun y => g (some y) := by
  induction l with
  | nil =>
    rw [List.nil_append, wp_firstSome_cons (L.good 0), wp_firstSome_nil, wp_firstSome_nil]
    congr with (_ | _) <;> rfl
  | cons i l ih =>
    rw [List.cons_append, wp_firstSome_cons (L.good 0), wp_firstSome_cons (L.good 0), ih]
    rfl

theorem dist_firstOutput {μ} (h : ∀ j, (f j).Dist L (μ j)) (J : ℕ) :
    (firstSome (.range J) f).Dist L (firstOutput μ J) := by
  induction J with
  | zero => exact fun g => (wp_firstSome_nil g).trans (PMF.tsum_pure_mul ..).symm
  | succ J ih =>
    intro g
    rw [List.range_succ, wp_firstSome_concat, ih, firstOutput, PMF.tsum_bind_mul]
    refine tsum_congr fun o => congrArg _ ?_
    cases o
    exacts [h J g, (PMF.tsum_pure_mul _ g).symm]

end

/-! ## The texts and their laws -/

/-- An input with a value of `δ`. -/
noncomputable def DualInput.at (I : DualInput 𝒢) {δ : ℚ} (pos : 0 < δ) (le : δ ≤ 1) : Instance 𝒢.Gate :=
  ⟨I.n, I.p, I.B, I.τ2, δ, I.D, _, I.valid.1, I.valid.2.1, I.valid.2.2.1, pos, le, I.valid.2.2.2.isTest,
    I.valid.2.2.2.isTest.tests_law _⟩

theorem DualInput.isData (I : DualInput 𝒢) : Data I.B I.τ2 := (I.at one_pos le_rfl).isData

theorem isNormBound : IsNormBound cA normUp :=
  have given : Poly (.given fun z : ℕ × ℚ × ℚ => (unary z.1, z.2)) _ := .given
  ⟨(poly_normUp (.of_unary given.fst) given.snd.fst given.snd.snd).fp, brackets_normUp⟩

variable [Letters 𝒢.Gate] [Gates.Equipped 𝒢.Gate] [P02.Turns]
  (r : ∀ n, ℕ → (meanSig n).Query → Alg holeSig ℚ) (u : ∀ n p, Str n p → Alg holeSig (Fin n → ℚ))

variable (𝒢) in
/-- The subroutines `r` and `u` of the algorithm of Theorem A are carried out with the gates of `𝒢`. -/
def Serve : Prop :=
  letI := HMode.all.gates 𝒢.Gate; letI := Phase.none; letI := Among.only (Letters.env 𝒢.Gate)
  letI := Alphabet.of 𝒢.Gate
  MeanQ r ∧ SamplerQ u

/-- The laws of the jobs with calls to the distinguisher. -/
noncomputable abbrev DualInput.jobs (I : DualInput 𝒢) : Laws holeSig :=
  holeLaws (I.D.box I.valid.2.2.2.1 I.D.blank (Letters.env 𝒢.Gate))

/-- The law of the output of the algorithm of Theorem A. -/
noncomputable def laws : DualLaws 𝒢 := fun I δ => (shortDual r u I.valid.1 I.B I.τ2 δ I.p).law I.jobs

omit [Gates.Equipped 𝒢.Gate] [P02.Turns] in
/-- The distinguisher as a box with registers of the lengths `n p` and `1`. -/
theorem DualInput.exists_box (I : DualInput 𝒢) : letI := HMode.all.gates 𝒢.Gate; letI := Phase.none
    ∃ β : HBox (I.n * I.p) 1, β.Plain ∧ β.env = Letters.env 𝒢.Gate ∧ I.jobs = holeLaws β ∧
      I.advantage = P03.advantage I.B I.p √I.τ2 (boxLaw I.p β) :=
  letI := HMode.all.gates 𝒢.Gate; letI := Phase.none
  have ⟨β, plain, env, acc, same, _⟩ := (I.at one_pos le_rfl).exists_box (Letters.env 𝒢.Gate)
  ⟨β, plain, env, same, congrArg (P03.advantage I.B I.p √I.τ2) acc⟩

variable {r u} (h : Serve 𝒢 r u)
include h

omit [Gates.Equipped 𝒢.Gate] in
theorem dist_laws (I : DualInput 𝒢) {δ : ℚ} (hδ : Range I.n δ) :
    (shortDual r u I.valid.1 I.B I.τ2 δ I.p).Dist I.jobs (laws r u I δ) := by
  let withGates := HMode.all.gates 𝒢.Gate
  let withoutT := Phase.none
  let among := Among.only (Letters.env 𝒢.Gate)
  let alphabet := Alphabet.of 𝒢.Gate
  obtain ⟨β, -, -, same, -⟩ := I.exists_box
  have fast := (shortDual_spec h.1 h.2).fast (Γ := .of Unit) (hn := fun _ => I.valid.1) (.const I.B) (.const I.τ2)
    (.const δ) (.const (UnaryNumber.mk I.p)) (fun _ => I.isData) fun _ => hδ
  exact Lawful.dist (same ▸ fast.exists_dist () β)

/-- An input with `δ` and the number of runs. -/
abbrev Runs (𝒢 : GateSet) : Type := {z : DualInput 𝒢 × ℚ × ℕ // Range z.1.n z.2.1}

theorem meetsTheoremA : MeetsTheoremA cA (laws (𝒢 := 𝒢) r u) := by
  let withGates := HMode.all.gates 𝒢.Gate
  let withoutT := Phase.none
  let among := Among.only (Letters.env 𝒢.Gate)
  let alphabet := Alphabet.of 𝒢.Gate
  let x (z : Runs 𝒢) := ((z.1.1.B, z.1.1.τ2, z.1.2.1, z.1.1.p), unary z.1.1.p)
  have given : Poly (told 0 x) x := poly_told.2
  have spec := shortDual_spec h.1 h.2
  have hδ := given.fst.snd.snd.fst
  have fast := spec.fast (hn := fun z : Runs 𝒢 => z.1.1.valid.1) (p := fun z : Runs 𝒢 => z.1.1.p) given.fst.fst
    given.fst.snd.fst hδ (.of_unary given.snd) (·.1.1.isData) (·.2)
  obtain ⟨P, R, e, forms⟩ := exists_lawAndTime fast (D := (·.1.1.D)) (·.1.1.valid.2.2.2.1)
    (·.1.1.valid.2.2.2.2.1) (·.1.1.valid.2.2.2.2.2) (fun z => Nat.ceil_pos.2 (one_div_pos.2 z.2.pos)) (by poly)
  refine ⟨P, R, e, fun I δ pos le => ?_⟩
  have range : Range I.n δ := ⟨I.valid.1, pos, le⟩
  have law := dist_laws h I range
  have both := forms ⟨(I, δ, 0), range⟩ _ law
  obtain ⟨β, plain, env, same, acc⟩ := I.exists_box
  refine ⟨both.returns, fun adv => ?_⟩
  have success ν k := half_le_pr (μ' := ν) (k := k) (spec.risk I.isData range plain (acc ▸ adv) env 0) (same ▸ law)
  exact ⟨success _ 0 ((PMF.tv_self _).le.trans (by positivity)), both.finds fun ν => success ν _⟩

omit [Gates.Equipped 𝒢.Gate] in
theorem dist_repeated (I : DualInput 𝒢) {δ : ℚ} (hδ : Range I.n δ) (k : ℕ) :
    (amplified r u I.valid.1 I.B I.τ2 I.p k δ).Dist I.jobs ((laws r u).repeated normUp k I δ) :=
  dist_amplified I.isData hδ (dist_laws h I hδ)

theorem exists_repeated : ∃ (P : Prog Empty Empty) (R : PolyOracleProgram) (e : ℕ),
    ∀ (I : DualInput 𝒢) (δ : ℚ) (k : ℕ), 0 < δ → δ ≤ 1 → let ν := (laws r u).repeated normUp k I δ
      ReturnsInLinearTime P R (k * callsA cA I.n δ) e ⌈1 / δ⌉₊ ((I.B, I.τ2, δ, I.p), unary I.p, unary k) I.D ν ∧
        (δ ≤ I.advantage → 1 - 2⁻¹ ^ k ≤ ν.prob {o | ∃ d ∈ o, ShortDual I.B (2 * normA cA I.n I.τ2 δ) d}) := by
  let withGates := HMode.all.gates 𝒢.Gate
  let withoutT := Phase.none
  let among := Among.only (Letters.env 𝒢.Gate)
  let alphabet := Alphabet.of 𝒢.Gate
  let x (z : Runs 𝒢) := ((z.1.1.B, z.1.1.τ2, z.1.2.1, z.1.1.p), unary z.1.1.p, unary z.1.2.2)
  have given : Poly (told 0 x) x := poly_told.2
  have hδ := given.fst.snd.snd.fst
  have fast := hfast_amplified h.1 h.2 (hn := fun z : Runs 𝒢 => z.1.1.valid.1) given.fst.fst given.fst.snd.fst
    (.of_unary given.snd.fst) (.of_unary given.snd.snd) (·.1.1.isData) hδ (·.2)
  obtain ⟨P, R, e, forms⟩ := exists_lawAndTime fast (D := (·.1.1.D)) (·.1.1.valid.2.2.2.1) (·.1.1.valid.2.2.2.2.1)
    (·.1.1.valid.2.2.2.2.2) (fun z => Nat.ceil_pos.2 (one_div_pos.2 z.2.pos)) (by poly)
  refine ⟨P, R, e, fun I δ k pos le => ?_⟩
  have range : Range I.n δ := ⟨I.valid.1, pos, le⟩
  have law := dist_repeated h I range k
  refine ⟨(forms ⟨(I, δ, k), range⟩ _ law).returns, fun adv => law.le_pr_of_prob ?_⟩
  obtain ⟨β, plain, env, same, acc⟩ := I.exists_box
  exact same ▸ amplified_prob h.1 h.2 I.isData plain env range (acc ▸ adv)

theorem exists_inTurn_laws : ∃ (P P₀ : Prog Empty Empty) (R : OracleProgram) (R₀ : PolyOracleProgram) (e e' e₀ : ℕ),
    ∀ (I : DualInput 𝒢) (k : ℕ),
    let x := ((I.B, I.τ2), unary I.p, unary k); let ν := ((laws r u).repeated normUp k).inTurn I
    let calls (δ' : ℚ) := k * callsA (2 * cA) I.n δ'
    (∀ J good, let probability := (ν J).prob {o | ∃ y ∈ o, good y}
      StopsInLinearTime P e J x I.D good (probability - 2⁻¹ ^ bitSize x) ∧
        StopsWithCalls R (calls (2⁻¹ ^ J)) e' J x I.D good probability) ∧
    (∀ p, (∀ J, (ν J).prob {o | o.isSome} ≤ p) →
      HaltsAtMost P x I.D (p + 2⁻¹ ^ bitSize x) ∧ HaltsWithCallsAtMost R x I.D p) ∧
    SpendsByOutput R x I.D Template.calls (fun y : ℚ × RatVector I.n => calls y.1) ∧
    SpendsByOutput R x I.D Template.size
      (fun y : ℚ × RatVector I.n => ⌈1 / y.1⌉₊ * (bitSize x + ⌈1 / y.1⌉₊.log2 + 2) ^ e') ∧
    (∀ J, ReturnsInLinearTime P₀ R₀ (calls (2⁻¹ ^ J)) e₀ (2 ^ J) (x, unary J) I.D (ν J)) ∧
    ∀ (δ : ℚ) (J : ℕ), δ ≤ 1 → δ ≤ I.advantage → 2⁻¹ ^ J ≤ δ →
      1 - 2⁻¹ ^ k ≤ (ν J).prob {o | ∃ y ∈ o, δ ≤ 2 * y.1 ∧ ShortDual I.B (4 * normA cA I.n I.τ2 δ) y.2} := by
  let withGates := HMode.all.gates 𝒢.Gate
  let withoutT := Phase.none
  let among := Among.only (Letters.env 𝒢.Gate)
  let alphabet := Alphabet.of 𝒢.Gate
  let x (z : DualInput 𝒢 × ℕ) := ((z.1.B, z.1.τ2), unary z.1.p, unary z.2)
  have both := (poly_told (u := 0) (x := fun z : (DualInput 𝒢 × ℕ) × ℕ => (x z.1, unary z.2))).2
  have given := both.fst
  have fast := hfast_halved h.1 h.2 (hn := fun z : (DualInput 𝒢 × ℕ) × ℕ => z.1.1.valid.1) given.fst.fst given.fst.snd
    (.of_unary given.snd.fst) (.of_unary given.snd.snd) (·.1.1.isData) (.of_unary both.snd)
  have plugged : HFast _ (fun z : (DualInput 𝒢 × ℕ) × ℕ => z.1.1.D.inputQubits)
      (fun z : (DualInput 𝒢 × ℕ) × ℕ => z.1.1.D.outputQubits) _ _ _ :=
    ⟨fast.brisk, fun z => z.1.1.valid.2.2.2.2.1.symm ▸ z.1.1.valid.2.2.2.2.2.symm ▸ fast.wf z, fast.calls,
      fast.cost⟩
  obtain ⟨P, e, machine⟩ := exists_stopsInTurn (x := x) (γ := fun z => ℚ × RatVector z.1.n) (C := (·.1.D)) plugged
    (·.1.valid.2.2.2.1)
  have input : Poly (.given x) x := .given
  have rows := input.fst.fst.enum_of_matrix
  have default : Poly (.given x) fun z => ((0, 0) : ℚ × RatVector z.1.n) := by poly
  obtain ⟨R, e', writer⟩ := exists_stopsWithCalls (x := x) (γ := fun z => ℚ × RatVector z.1.n) (C := (·.1.D)) plugged
    (·.1.valid.2.2.2.1) (d := fun _ => (0, 0)) default
  have last := PolyU.of_unary both.snd
  obtain ⟨P₀, R₀, e₀, cut⟩ := exists_lawAndTime (hfast_unknownAdv h.1 h.2
    (hn := fun z : (DualInput 𝒢 × ℕ) × ℕ => z.1.1.valid.1) given.fst.fst given.fst.snd (.of_unary given.snd.fst)
    (.of_unary given.snd.snd) (·.1.1.isData) last) (D := (·.1.1.D)) (·.1.1.valid.2.2.2.1) (·.1.1.valid.2.2.2.2.1)
    (·.1.1.valid.2.2.2.2.2) (fun _ => Nat.one_le_two_pow) (by poly)
  refine ⟨P, P₀, R, R₀, e, e', e₀, fun I k => ?_⟩
  obtain ⟨stops, spent, size⟩ := writer (I, k)
  have law j := dist_halved (dist_repeated h I (range_inv_pow I.valid.1 j) k)
  have called j : ((List.range (j + 1)).map fun i => k * callsA cA I.n (2⁻¹ ^ i)).sum ≤
      k * callsA (2 * cA) I.n (2⁻¹ ^ j) := by
    rw [List.sum_map_mul_left]
    refine Nat.mul_le_mul_left _ (Nat.le_floor ?_)
    simpa [mul_assoc, div_eq_mul_inv] using sum_callsA_le I.valid.1 j
  have rounds j : ⌈1 / (2⁻¹ ^ j : ℚ)⌉₊ = 2 ^ j := by
    rw [one_div, inv_pow, inv_inv]
    exact_mod_cast Nat.ceil_natCast _
  refine ⟨fun J good => ⟨(machine (I, k) _ law).1 J good, (stops _ law).1 J good _ (Nat.cast_le.2 (called J))⟩,
    fun p rare => ⟨(machine (I, k) _ law).2 p rare, (stops _ law).2 p rare⟩,
    spent _ fun j y out => (out_halved I.isData out).1 ▸ called j, size _ fun j y out => ?_, fun J => ?_,
    fun δ J le adv least => ?_⟩
  · rw [(out_halved I.isData out).1, rounds, Nat.log2_two_pow]
  · obtain ⟨calls, time⟩ := (cut ((I, k), J) _ (unknownAdv_eq .. ▸ dist_firstOutput law (J + 1))).returns
    exact ⟨calls.mono ((List.sum_map_mul_left ..).ge.trans (called J)) le_rfl fun _ => id, time⟩
  obtain ⟨β, plain, env, same, acc⟩ := I.exists_box
  have range : Range I.n δ := ⟨I.valid.1, lt_of_lt_of_le (by positivity) least, le⟩
  refine (dist_firstOutput law (J + 1)).le_pr_of_prob ?_
  exact same ▸ unknownAdv_eq .. ▸ unknownAdv_prob_of_le h.1 h.2 I.isData plain env range least (acc ▸ adv)

omit h [Letters 𝒢.Gate] [Gates.Equipped 𝒢.Gate] [P02.Turns]

/-- There are such subroutines. -/
theorem exists_serve (standard : 𝒢.Standard) :
    ∃ (_ : Letters 𝒢.Gate) (_ : Gates.Equipped 𝒢.Gate) (_ : P02.Turns), ∃ r u, Serve 𝒢 r u := by
  have := standard.turned
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := 𝒢.Gate)
  let withGates := HMode.all.gates 𝒢.Gate
  let withoutT := Phase.none
  let among := Among.only (Letters.env 𝒢.Gate)
  let alphabet := Alphabet.of 𝒢.Gate
  have written := Alphabet.built_over 𝒢.Gate .all id
  have built := built_of_worded worded
  have allowed : Fact HMode.allow := ⟨trivial⟩
  obtain ⟨r, hr⟩ := exists_meanQ
  obtain ⟨u, hu⟩ := exists_samplerQ
  exact ⟨_, ‹_›, τ, r, u, hr, hu⟩

public theorem theorem_A_detailed : Theorem_A_detailed := ⟨cA, fun _ standard =>
  have ⟨_, _, _, _, _, h⟩ := exists_serve standard
  ⟨_, meetsTheoremA h⟩⟩

public theorem theorem_A_of {C : ℕ} (h : ∀ 𝒢 : GateSet, 𝒢.Standard → ∃ P R P' e, ThmA 𝒢.Gate P R P' C e) :
    Theorem_A := by
  refine ⟨C, fun 𝒢 standard => ?_⟩
  obtain ⟨P, _, P', e, l, Z, _, _, _, _, _, _, thmA⟩ := h 𝒢 standard
  obtain ⟨forms, two⟩ := exists_twoForms standard (Instance.data (G := 𝒢.Gate)) (·.D) P P' l e
  refine ⟨forms, fun n p B τ2 δ D hn hB hτ pos le hD => ?_⟩
  let I := DualInput.at ⟨n, p, B, τ2, D, hn, hB, hτ, hD⟩ pos le
  obtain ⟨μ, finds, coherent, -, applies, -⟩ := thmA I
  have rounds : 1 ≤ ⌈1 / δ⌉₊ := Nat.ceil_pos.2 (one_div_pos.2 pos)
  exact ⟨two I rounds (fun ν _ => ν.pr_nonneg _) finds coherent applies,
    fun adv => two I rounds (fun _ success => success adv) finds coherent applies⟩

public theorem theorem_A_amplified : Theorem_A_amplified := ⟨cA, fun _ standard =>
  have ⟨_, _, _, _, _, h⟩ := exists_serve standard
  ⟨_, _, meetsTheoremA h, isNormBound, exists_repeated h⟩⟩

public theorem theorem_A_unknown_advantage : Theorem_A_unknown_advantage := ⟨cA, fun _ standard =>
  have ⟨_, _, _, _, _, h⟩ := exists_serve standard
  ⟨_, _, meetsTheoremA h, isNormBound, exists_inTurn_laws h⟩⟩

end QL.P03
