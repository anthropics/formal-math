/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartOne
import QL.Close.Long.Handed
import QL.P01.Part1.Remarks
public import QL.P01.Part1.Written.Basic
import QL.P01.Part1.Written.Words
import QL.P01.LongCircuits.Draws
import QL.P01.PartOneEnd
import QL.P01.Sieve.Group.Params
import QL.Papers.P01.Circuits
import QL.Papers.P01.Qubits
import QL.Papers.P01.Runs
import QL.Quantum.Long.Closings.Written
import QL.Quantum.Built.Applied
import QL.P01.Witness.Regev
import QL.Papers.P01.Hermite

/-! # Paper 1, Propositions 6.3, 7.3, 7.4, 7.5 and one round of the last, in the words of `PaperDetails` -/

public section

namespace QL.P01

open Crypto Matrix IntLat Program

variable {m β : ℕ} {G X : Square m} {t : Fin m → ℚ}

private def IsTargetInput.data (h : IsTargetInput G X t β) : DecoderData m β :=
  ⟨G, X, t, (leafCount_le_length_bitsOf _).trans h.1, h.2.1.posDef, (isShortDualSet_iff h.2.1).1 h.2.2⟩

theorem proposition_6_3 : Proposition_6_3 := fun 𝒢 elementary => by
  obtain ⟨table, words⟩ := elementary.exists_worded
  obtain ⟨s, C, circuits⟩ := decoder_circuit words
  refine ⟨s.det, C, fun m β ε hm rank pos le bits ⟨_, _, _, witness⟩ => ?_⟩
  obtain ⟨uniform, laws⟩ := circuits m β ε hm rank pos le ((leafCount_le_length_bitsOf _).trans bits)
  obtain ⟨𝒞, listed, -, size, carries⟩ := uniform ⟨witness.data⟩
  refine ⟨𝒞, carries.1, listed, mod_cast size, fun G X t input => ?_⟩
  obtain ⟨μ, law, always, unique, mostly⟩ := laws input.data
  have read (S : Set (Option (Fin m → ℚ))) : μ.prob S ≤ circuitProbability 𝒞 (bitsOf (G, X, t)) (bitsOf '' S) :=
    (Consistency.pr_le_pr_law carries law S).trans (PMF.pr_mono _ fun y ⟨v, mem, begins⟩ => ⟨_, ⟨v, mem, rfl⟩, begins⟩)
  refine ⟨carries.2.1 input.data, le_antisymm (PMF.pr_le_one ..) (le_trans ?_ (read _)),
    fun z error => ⟨fun z' error' => unique error' error, ?_⟩⟩
  · exact μ.pr_univ.ge.trans (PMF.pr_le_of_support fun o mem _ z hz => always z (hz ▸ mem))
  · simpa using (mostly z error).trans (read _)

theorem IsSamplingInput.isDraw {H : Square m ℚ} {sSq ε : ℚ} (h : IsSamplingInput G H X sSq ε)
    (c : Fin m → ℚ) : IsDraw ⟨m, G, H, X, c, sSq, ε⟩ :=
  have ⟨form, short, posDef, width_pos, pos, le, width⟩ := h
  ⟨form.posDef, (isShortDualSet_iff form).1 short, posDef, width_pos, pos, le, width⟩

theorem length_bitsOf_le_of_gives {α β : Type} [Enc α] [Enc β] {x : α} {y : β} {κ input} {a C : ℕ}
    (given : Gives κ input x) (part : a ≤ leafCount x) (short : leafCount y ≤ (a + 2) ^ C) :
    (bitsOf y).length ≤ 2 * (64 * κ + 2) ^ C :=
  have length : (bitsOf x).length ≤ 64 * κ := given.2.length_le.trans_eq List.length_ofFn
  (length_bitsOf_le y).trans (Nat.mul_le_mul_left 2 (short.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (part.trans ((leafCount_le_length_bitsOf x).trans length)) 2) C)))

/-- From the statements on the circuit and on the program, for any bound. -/
theorem SamplesWithWidth.of {E : Type} {Admits : ∀ {m}, Square m → E → Prop} {factor : ℕ → E → ℝ}
    (nonneg : ∀ m p, 0 ≤ factor m p)
    (circuits : ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ W, ∃ C : ℕ, ∀ (q : Sampler.Draw) p, 1 ≤ q.m → IntLat.IsDraw q →
      Admits q.G p → WritesFromData 𝒢 W q ((leafCount q + 2) ^ C) (factor q.m p * (leafCount q + 2) ^ C))
    {P : Prog Empty Empty} {C : ℕ} (runs : ∀ (q : Sampler.Draw) p, 1 ≤ q.m → IntLat.IsDraw q → Admits q.G p →
      Program.ReturnsGiven P q (factor q.m p * · ^ C) (factor q.m p * · ^ C)
        (Program.Samples q C id (IntLat.drawProb q) q.ε)) : SamplesWithWidth Admits factor := by
  refine ⟨fun 𝒢 elementary => ?_, P, C, fun m hm G X H c sSq ε p ok admits κ => Returns.counted fun input given => ?_⟩
  · obtain ⟨W, C, h⟩ := circuits 𝒢 elementary
    refine ⟨W, C, fun m hm G X H c sSq ε p β => ?_⟩
    intro _ T input admits bits
    let q : Sampler.Draw := ⟨m, G, H, X, c, sSq, ε⟩
    have draw : IsDraw q := input.isDraw c
    have short : leafCount q ≤ β := (leafCount_le_length_bitsOf _).trans bits
    have power := Nat.pow_le_pow_left (Nat.add_le_add_right short 2) C
    obtain ⟨words, further, U, writes, width, gates, qubits, prepares⟩ := (h q p hm draw admits).mono
      (width' := (β + 2) ^ C) (T' := T) power (mul_le_mul_of_nonneg_left (mod_cast power) (nonneg ..))
    have law S : q.law.prob S = widthGaussian H c sSq S := IntLat.pr_law draw.posDef draw.width_pos S
    have points : (fun y => drawProb q {y}) = q.law.real := funext fun y => (law _).symm.trans (PMF.pr_singleton ..)
    exact ⟨words, further, U, writes, width, gates, qubits, prepares,
      (points ▸ prepares : Prepares U q.law.real ε).measured.imp_right fun near S => law S ▸ near S⟩
  refine Returns.of (Ψ := fun probability => Samples (widthGaussian H c sSq) ε probability ∧
      probability {y | bitSize y ≤ 2 * (bitSize (UnaryNumber.mk m, G, H, X, c, sSq, ε) + 2) ^ C} = 1)
    (runs _ p hm (ok.isDraw c) admits κ) (fun μ law => ?_) input given
  exact ⟨samples_of μ law, (PMF.pr_le_one ..).antisymm (law.1.trans (PMF.pr_mono _ fun _ ⟨y, hy, small⟩ =>
    ⟨y, hy, (Nat.le_succ _).trans ((length_bitsOf y).le.trans (Nat.mul_le_mul_left 2 (small.trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (leafCount_le_length_bitsOf _) 2) C))))⟩))⟩

theorem proposition_7_3 : Proposition_7_3 := by
  obtain ⟨P, C, _, h⟩ := prop_samples
  refine .of (fun _ _ => Nat.cast_nonneg _) (fun 𝒢 elementary => ?_)
    fun q _ hm ok _ κ input given => (h q hm ok κ input given).2
  obtain ⟨table, words⟩ := elementary.exists_worded
  obtain ⟨s, C, written⟩ := samples_fromData words
  exact ⟨s.det, C, fun q _ hm ok _ => written q hm ok⟩

private theorem halvesDualSets_of {P : Prog Empty Empty} {C : ℕ} (h : PropShape P C) : HalvesDualSets P C :=
  have ⟨_, h⟩ := h
  fun m hm G X ε form short pos le κ => Returns.counted <| .of (fun input given =>
    (h m hm G X ε ⟨form.posDef, (isShortDualSet_iff form).1 short, pos, le⟩ κ input given).2) fun μ law => oneSided_of μ
      ⟨law.1.trans (PMF.pr_mono _ fun _ => .imp fun _ => .imp_right fun good Y mem =>
        ⟨(good Y mem).det_ne, fun i => (form.posDef.bilin_ofDual ..).trans_le ((good Y mem).short i)⟩), law.2⟩

theorem proposition_7_4 : Proposition_7_4 :=
  have ⟨P, C, h⟩ := prop_shape
  ⟨P.prog, C, halvesDualSets_of h⟩

theorem proposition_7_5 : Proposition_7_5 :=
  have ⟨P, C, data, _, h⟩ := prop_dual
  ⟨P.prog, C, fun m hm G ε form pos le κ => Returns.counted fun input given => Returns.of (fun input given =>
    (h m hm G ε form.posDef pos le κ input given).2) (fun μ law => oneSided_of μ
      ⟨law.1.trans (PMF.pr_mono _ fun _ => .imp fun _ => .imp_right fun good Y mem =>
        ⟨(isShortDualSet_iff form).2 (good Y mem),
          length_bitsOf_le_of_gives given (Nat.le_add_right ..) (data m G Y form.posDef (good Y mem))⟩), law.2⟩)
    input given⟩

/-- The hypotheses of Proposition 7.3 can be met, and so can those of the other three, which are among them. -/
example : ∃ (m : ℕ) (G X : Square m) (H : Square m ℚ) (sSq ε : ℚ), 1 ≤ m ∧ IsSamplingInput G H X sSq ε :=
  have ⟨q, pos, h⟩ := IntLat.exists_isDraw
  ⟨q.m, q.G, q.X, q.H, q.sSq, q.ε, pos, h.form.map_intCast, (isShortDualSet_iff h.form.map_intCast).2 h.short,
    h.posDef, h.width_pos, h.pos, h.le, h.width⟩

private theorem isDualSet_iff (form : IsGramMatrix G) {R : ℚ} (hR : 0 ≤ R) :
    IsDualSet G X R ↔ X.det ≠ 0 ∧ Sampler.normSq G X ≤ R :=
  and_congr_right' ((forall_congr' fun _ => iff_of_eq (congrArg (· ≤ R) (form.posDef.bilin_ofDual ..))).trans
    (Sampler.normSq_le_iff hR).symm)

/-- The input on which a round runs the algorithm of Proposition 7.4. -/
private noncomputable def scaledInput (G X : Square m) (ε : ℚ) : Square m × Square m × ℚ :=
  ((⌈Sampler.normSq G X / (12 * m) ^ 2⌉₊ : ℤ) • G, X, ε)

private theorem poly_scaledInput :
    Poly (.given fun p : Σ m, Square m × Square m × ℚ => p.2) fun p => scaledInput p.2.1 p.2.2.1 p.2.2.2 :=
  have input := Poly.given (x := fun p : Σ m, Square m × Square m × ℚ => p.2)
  have factor := Sampler.poly_factorOf (even := false) input.fst.enum_of_matrix.un.toPoly
    (Sampler.poly_normSq input.fst input.snd.fst)
  (input.fst.matrix_smul (by exact factor.weaken.int_natCast.int_mul .var)).mk input.snd

theorem section_1_4_iterativeStep : Section_1_4_iterativeStep := fun P₀ C₀ halves => by
  obtain ⟨P, C, handed⟩ := poly_scaledInput.exists_handed P₀
  refine ⟨P, C + C * C₀ + 81, fun m hm G X lSq ε form least long pos le => ?_⟩
  have nonneg : 0 ≤ lSq := le_trans (by positivity) long.le
  have upper := ((isDualSet_iff form nonneg).1 least.1).2
  obtain rfl : lSq = Sampler.normSq G X := (least.2 ⟨least.1.1, fun i =>
    (form.posDef.bilin_ofDual ..).trans_le (Sampler.dualSq_le_normSq i)⟩).antisymm upper
  have ratio : 0 < Sampler.normSq G X / (12 * m) ^ 2 := div_pos (lt_trans (by positivity) long) (by positivity)
  rw [← Int.natCast_ceil_eq_ceil ratio.le]
  have scaled : IsGramMatrix ((⌈Sampler.normSq G X / (12 * m) ^ 2⌉₊ : ℤ) • G) :=
    (Sampler.isForm_smul form.posDef (Nat.ceil_pos.2 ratio)).map_intCast
  obtain ⟨short, shrinks⟩ := Part1.outline_round hm least.1.1 long rfl
  replace short := (isShortDualSet_iff scaled).2 short
  have back Y (h : IsDualSet ((⌈Sampler.normSq G X / (12 * m) ^ 2⌉₊ : ℤ) • G) Y ((6 * m) ^ 2)) :
      IsDualSet G Y (Sampler.normSq G X / 2) := by
    have norm := shrinks Y ⟨h.1, fun i => (scaled.posDef.bilin_ofDual ..).ge.trans (h.2 i)⟩
    rw [← Real.sqrt_div' _ zero_le_two, Real.sqrt_le_sqrt_iff (by positivity)] at norm
    exact (isDualSet_iff form (by positivity)).2 ⟨h.1, mod_cast norm⟩
  obtain ⟨n, qubits, T, steps, halts, sure, mostly⟩ := (halves m hm _ X ε scaled short pos le _).2 _ (gives_wordsOf _)
  refine ⟨scaled, short, back, fun S => outputWeight P₀ _ T _ fun r : BitVec n => ∃ y ∈ S, Says r y,
    ⟨(outputWeight_le_one _).antisymm (sure.ge.trans (outputWeight_mono fun _ => .imp fun _ => .imp_left fun _ =>
      trivial)),
      T, n, halts, rfl⟩, ⟨(outputWeight_le_one _).antisymm (sure.ge.trans
    (outputWeight_mono fun _ => .imp fun _ => .imp_left fun ok Y mem => back Y (ok Y mem))), mostly⟩,
    fun κ => Returns.counted fun input given => ?_⟩
  obtain ⟨words, runs⟩ := handed ⟨m, G, X, ε⟩ κ input given
  obtain ⟨few, T', steps', halts', law⟩ := runs _ _ n (· = outputWeight P₀ _ T _) ⟨qubits, T, steps, halts, rfl⟩
  have long : 64 ≤ 64 * κ := Nat.le_mul_of_pos_right _ given.begins.pos
  have fits : bitSize (G, X, ε) < 64 * κ := by
    have := given.2.length_le.trans_eq List.length_ofFn
    have := length_bitsOf (G, X, ε)
    unfold bitSize
    omega
  have one : (1 : ℝ) ≤ (64 * κ : ℕ) := mod_cast le_trans (by decide) long
  have time : ((64 * κ : ℕ) : ℝ) ^ C * (decoderTime C₀ m (wordsOf (scaledInput G X ε)).length + 1) ≤
      runningTime (C + C * C₀ + 81) m κ := by
    refine le_trans ?_ ((allows_TT le_rfl).given hm G (x := (G, X, ε)) (Nat.le_add_right ..) _ long fits)
    rw [pow_add, mul_left_comm, copySum, add_mul, decoderTime, pow_mul]
    gcongr
    · exact_mod_cast words
    · exact one_le_mul_of_one_le_of_one_le (mod_cast Sieve.parN_pos hm) (one_le_pow₀ (one_le_pow₀ one))
  have more := le_mul_of_one_le_left (show 0 ≤ decoderTime C₀ m (wordsOf (scaledInput G X ε)).length by
    unfold decoderTime; positivity) (one_le_pow₀ (n := C) one)
  rw [mul_add_one] at time
  exact ⟨n, few.mono (more.trans (le_trans (le_add_of_nonneg_right (by positivity)) time)), T',
    steps'.trans ((add_le_add_left more _).trans time), halts', funext fun _ => congrFun law _⟩

/-- The hypotheses of the iterative step can be met. -/
example : ∃ (m : ℕ) (G X : Square m) (lSq : ℚ),
    1 ≤ m ∧ IsGramMatrix G ∧ IsLeast {R | IsDualSet G X R} lSq ∧ (12 * m) ^ 2 < lSq := by
  have bound (R : ℚ) : IsDualSet (1 : Square 1) !![13] R ↔ 169 ≤ R := by
    simp [IsDualSet, form, dualVector, Matrix.map_one, dotProduct, Matrix.mulVec]
    norm_num
  refine ⟨1, 1, !![13], 169, le_rfl, ?_, ⟨(bound _).2 le_rfl, fun R => (bound R).1⟩, by norm_num⟩
  rw [IsGramMatrix, Matrix.map_one _ (by simp) (by simp)]
  exact .one

end QL.P01
