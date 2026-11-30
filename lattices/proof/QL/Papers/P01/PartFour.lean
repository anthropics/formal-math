/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFour
public import QLStatement.P01.Ideals
public import QL.Host.Device.Formats
import QL.Papers.P01.Runs
import QL.Papers.P01.Qubits
import QL.P01.Ball.Theorem
import QL.P01.Sharp.Circuit.EndIdeals
import QL.Close.Format.Reading
import QL.Close.Short.FP
import QL.P01.Witness.Inputs
public import QL.Poly.Given.Arguments
import QL.Papers.P01.Hermite

/-! # Paper 1, Theorems 26.1, 26.3, 38.5 and Propositions 30.5, 30.6 in their minimal forms -/

public section

namespace QL.P01

open Crypto Matrix Program NumberField Module NumberFields

/-! ## Theorem 26.1 -/

theorem theorem_26_1a : Theorem_26_1a := by
  obtain ⟨P, C, H⟩ := Ball.exists_closeVectors
  obtain ⟨_, runs⟩ := H C le_rfl
  refine ⟨P.prog, C, fun m hm G X ε t form short pos le κ => .of (fun input given =>
    (runs m hm G X ε t ⟨form.posDef, (isShortDualSet_iff form).1 short, pos, le⟩ κ input given).2) oneSided_of⟩

/-- The width of the register for `y` in Construction B.1 is computed from the input. -/
theorem exists_words {ι E : Type} {α : ι → Type} [∀ i, Enc (α i)] [Enc E] {x : ∀ i, α i} {m : ι → ℕ}
    {y : ∀ i, Ball.WideInput (m i)} {p : ι → E} {ε : ι → ℚ} (hm : PolyU (.given x) m) (hy : Poly (.given x) y)
    (hp : Poly (.given x) p) (hε : Poly (.given x) ε) :
    let words i := (Ball.wideSize (m i) (leafCount (y i, p i, ε i)) (ε i)).outWidth
    ∃ L C, ∀ i κ input, Gives κ input (x i) →
      Prints L [κ] input ((64 * κ) ^ C) (unary (words i)) ∧ words i ≤ (64 * κ) ^ C := by
  have width := (Ball.polys_wideSize hm (hy.mk (hp.mk hε)).un_leafCount hε).outWidth
  obtain ⟨s, C, computes⟩ := width.unary.exists_fp
  obtain ⟨e, -, small⟩ := width.bd.exists_le_base
  refine ⟨s.plain, max C e, fun i κ input given => ⟨(computes _ (le_max_left ..)).2 i κ input given, ?_⟩⟩
  have length := (leafCount_le_length_bitsOf _).trans (given.2.length_le.trans_eq List.length_ofFn)
  have pos := given.begins.pos
  have words := given.1
  exact (small i _ (by omega) (length.trans_lt (by omega))).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))

private theorem IsRadiusOneInput.valid {m} {G X : Square m} {ε Sg} (h : IsRadiusOneInput G X ε Sg) :
    IntLat.IsInput G X ε ∧ IntLat.IsWideFor G Sg ε √(8 * Real.pi) :=
  have ⟨form, short, pos, le, wide⟩ := h
  ⟨⟨form.posDef, (isShortDualSet_iff form).1 short, pos, le⟩, wide.1, wide.2.trans_eq (one_mul _)⟩

theorem theorem_26_1b_detailed : Theorem_26_1b_detailed := fun gates elementary => by
  obtain ⟨_, words⟩ := elementary.exists_worded
  obtain ⟨W, _, _, C, H⟩ := Ball.exists_narrowSamples words
  obtain ⟨F, superposes, _, runs⟩ := H C le_rfl
  have data := Poly.given (ι := Σ m, Square m × Square m × ℚ × Square m ℚ × (Fin m → ℚ)) (x := (·.2))
  have rank := data.fst.enum_of_matrix.un
  have rest := data.snd.snd
  have wide := Ball.WideInput.poly_of rank data.fst data.snd.fst rest.snd.fst rest.snd.snd
  obtain ⟨L, C', layout⟩ := exists_words rank wide (Poly.const ()) rest.fst
  refine ⟨W.prog, L, C, C', fun m hm G X ε Sg c h κ input given => ?_⟩
  obtain ⟨narrow, -, writes⟩ := runs m hm G X ε Sg c h.valid.1 h.valid.2
  obtain ⟨_, steps, -, prints, size, qubits⟩ := writes κ input given
  obtain ⟨width, small⟩ := layout ⟨m, G, X, ε, Sg, c⟩ κ input given
  have prepares := (superposes m ε _ ⟨.of G X Sg c, narrow, le_rfl⟩).2.1
  rw [Ball.WideInput.of_Sg h.1.posDef, Ball.WideInput.of_c h.1.posDef] at prepares
  exact ⟨_, _, _, _, width, steps, small, prints, size, qubits, prepares⟩

theorem WritesPreparationAndWidth.writes {α : Type} [Enc α] {m gates W L C κ} {x : α} {bound} {p : (Fin m → ℤ) → ℝ} {ε}
    (h : WritesPreparationAndWidth gates W L C κ x bound p ε) : WritesPreparation gates W C κ x bound p ε :=
  fun input given => have ⟨_, _, _, _, _, rest⟩ := h input given; ⟨_, _, _, _, rest⟩

theorem theorem_26_1b : Theorem_26_1b :=
  have ⟨_, _, P, C, H⟩ := Ball.exists_narrowSamples GateSet.worded_nine
  have ⟨_, _, _, runs⟩ := H C le_rfl
  ⟨⟨P.prog, C, fun m hm G X ε Sg c h κ => .of
      (fun input given => ((runs m hm G X ε Sg c h.valid.1 h.valid.2).2.1 κ input given).2) samples_of⟩,
    fun gates elementary => have ⟨W, _, C, C', H⟩ := theorem_26_1b_detailed gates elementary
      ⟨W, C, C', fun m hm G X ε Sg c h κ => (H m hm G X ε Sg c h κ).writes⟩⟩

/-! ## Ideals -/

section
variable {K : Type} [Field K] [NumberField K] {n k : ℕ} (F : GivenField K n k)

theorem GivenField.isGiven : IsGiven F.basis F.conjugation F.table F.matrices := ⟨F.mul, F.conj⟩

include F in
theorem GivenField.galoisOverReal : GaloisOverReal K := ⟨F.galois⟩

include F in
theorem GivenField.degree : finrank ℚ K = n ∧ conjugationCount K = k :=
  ⟨by rw [← RingOfIntegers.rank, finrank_eq_card_basis F.basis, Fintype.card_fin],
    (Nat.card_congr F.conjugation.symm).trans (Nat.card_fin k)⟩

private theorem lasVegas {α β : Type} [Enc α] [Enc β] {rest : α} {P N q} {good good' : β → Prop}
    (h : VegasGiven P ((F.table, F.matrices), rest) N q good) (imp : ∀ y, good y → good' y) (κ : ℕ) :
    LasVegas P κ (F.input rest) (N (64 * κ)) (q (64 * κ)) good' :=
  LasVegas.of h fun _ _ => imp

variable {F} {B : Square n ℚ} {I : FractionalIdealOf K} (basis : IsIdealBasis I (F.rows B))
include basis

/-- The elements of `I` by their coordinates. -/
private noncomputable def coordinates : (Fin n → ℤ) ≃ {z // z ∈ I} :=
  .ofBijective (fun z => ⟨F.combination B z, (basis.span _).2 ⟨z, rfl⟩⟩) ⟨fun z z' e => by
      have indep := basis.indep.restrict_scalars' ℤ
      exact indep.fintypeLinearCombination_injective (Subtype.ext_iff.1 e), fun z => by
      obtain ⟨c, e⟩ := (basis.span z).1 z.2
      exact ⟨c, Subtype.ext e.symm⟩⟩

private theorem gaussian_eq (sSq : ℚ) (u : K) (S : Set (Fin n → ℤ)) :
    gaussProb I sSq u (F.combination B '' S) = F.gaussian B sSq u S := by
  have injective : (F.combination B).Injective := fun _ _ e => (coordinates basis).injective (Subtype.ext e)
  let part : S ≃ {z : {z // z ∈ I} | z.1 ∈ F.combination B '' S} :=
    (coordinates basis).subtypeEquiv fun _ => injective.mem_set_image.symm
  rw [gaussProb, gaussianShare, gaussianSum, gaussianSum, ← part.tsum_eq, ← (coordinates basis).tsum_eq]
  rfl

end

variable {C : ℝ} {P P' : Prog Empty Empty} {e : ℕ} {𝓢 : NumberFields.Setting}

section
variable {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {K' : Subfield ℂ} [NumberField K'] {k : ℕ}
  (F : GivenField K (finrank ℚ K') k) (φ : K ≃ₐ[ℚ] K')

/-- The isomorphic subfield of `ℂ`, which has the same tables. -/
private noncomputable abbrev inp : FieldInp := IsGiven.inp (x := (F.table, F.matrices)) F.isGiven φ

private theorem counted {α γ : Type} [Enc α] [Enc γ] {rest : α} {books} {t : Alg Part1 γ} {Q}
    (h : 𝓢.Executes P Q books (inp F φ) rest t) (κ : ℕ) :
    CircuitQubitsAtMost P κ (F.input rest) (Q (finrank ℚ K') k (64 * κ)) :=
  .of fun input given => (h κ input given).2

end

variable {T : ℕ → ℕ → ℝ}

local notation "S" => fun (n k β : ℕ) => (k : ℝ) ^ Real.logb 2 n * T n β
local notation "Q" => fun (n _ β : ℕ) => T n β

private theorem forms (runs : ExecutesForms 𝓢 (fun _ _ _ => True) P Q) (h : FormsOnIdeals (fun _ _ _ => True) P C S Q) :
    FindsForms C (fun n κ => T n (64 * κ)) P := by
  refine fun K _ _ n k F B 𝔪 basis κ => ⟨?_, ?_⟩ <;> have := F.galoisOverReal
  · obtain ⟨_, runs⟩ := runs
    obtain ⟨K', _, φ, rfl⟩ := exists_subfield F.basis
    exact counted F φ (runs (inp F φ) trivial B _ (FieldInp.basis (F := inp F φ) (φ := φ) rfl basis)) κ
  · obtain ⟨rfl, rfl⟩ := F.degree
    exact lasVegas F (h K trivial _ _ _ _ _ B 𝔪 F.isGiven basis) (fun y good => by
      obtain ⟨fixed, pos, symm, integral, bounds, scale⟩ := good
      simp only [traceForm, ← F.conjugation.sum_comp, F.conjugation.surjective.forall, Equiv.symm_apply_apply]
        at fixed symm integral bounds
      exact ⟨fixed, pos, symm, integral, bounds, scale⟩) κ

private theorem vectors (runs : ExecutesVectors 𝓢 (fun _ _ _ => True) P Q)
    (h : ShortInIdeals (fun _ _ _ => True) P C S Q) :
    FindsShortVectors C (fun n κ => T n (64 * κ)) P := by
  refine fun K _ _ n k F B I basis κ => ⟨?_, ?_⟩ <;> have := F.galoisOverReal
  · obtain ⟨_, runs⟩ := runs
    obtain ⟨K', _, φ, rfl⟩ := exists_subfield F.basis
    exact counted F φ (runs (inp F φ) trivial B _ (FieldInp.basis (F := inp F φ) (φ := φ) rfl basis)) κ
  · obtain ⟨rfl, rfl⟩ := F.degree
    exact lasVegas F (h K trivial _ _ _ _ B I F.isGiven basis) (fun _ good => ⟨good.indep, good.short, good.le⟩) κ

private theorem subfields (runs : ExecutesSubfields 𝓢 (fun _ _ _ => True) P Q)
    (h : ShortInSubfields (fun _ _ _ => True) P C S Q) :
    FindsShortVectorsInSubfields C (fun n κ => T n (64 * κ)) P := by
  refine fun K _ _ n k F E A B I spans basis κ => ⟨?_, ?_⟩ <;> have := F.galoisOverReal
  · obtain ⟨_, runs⟩ := runs
    obtain ⟨K', _, φ, rfl⟩ := exists_subfield F.basis
    let F' := inp F φ
    let ψ := IntermediateField.intermediateFieldMap φ E
    have rows {r} (M : Matrix (Fin r) (Fin (finrank ℚ K')) ℚ) : F'.rows M = φ ∘ F.rows M :=
      FieldInp.rows_eq (F := F') (φ := φ) rfl M
    have spans' : Submodule.span ℚ (Set.range (φ ∘ F.rows A)) = (E.map φ.toAlgHom).toSubmodule := by
      rw [Set.range_comp]
      exact (Submodule.map_span φ.toLinearMap _).symm.trans (spans ▸ rfl)
    have basis' : IsIdealBasisIn (mapIdeal ψ I) (φ ∘ F.rows B) :=
      have ⟨b, hb, e⟩ := basis
      ⟨_, hb.mapIdeal ψ, e ▸ rfl⟩
    have same : finrank ℚ (E.map φ.toAlgHom) = finrank ℚ E := ψ.toLinearEquiv.finrank_eq.symm
    clear spans basis
    generalize finrank ℚ E = r at A B spans' basis' same
    subst same
    exact counted F φ (runs F' trivial _ A B _ ((congrArg (Submodule.span ℚ <| Set.range ·) (rows A)).trans spans')
      (Eq.mpr (congrArg (IsIdealBasisIn (K := K') (mapIdeal ψ I)) (rows B)) basis')) κ
  · obtain ⟨rfl, rfl⟩ := F.degree
    exact lasVegas F (h K trivial E _ _ _ _ _ A B I F.isGiven spans basis) (fun _ ⟨y, same, good⟩ =>
      ⟨y, same, good.indep, good.short⟩) κ

private theorem samples (runs : ExecutesSamples 𝓢 (fun _ _ _ => True) C Q P P')
    (h : SamplesInIdeals (fun _ _ _ => True) C S Q P P' e) :
    SamplesFromIdeals C (fun n κ => T n (64 * κ)) P P' := by
  refine ⟨2 * e + 1, fun K _ _ n k F B I ε basis pos le κ => ⟨?_, fun input given => ?_⟩⟩ <;> have := F.galoisOverReal
  · obtain ⟨_, _, runs⟩ := runs
    obtain ⟨K', _, φ, rfl⟩ := exists_subfield F.basis
    exact counted F φ (runs (inp F φ) trivial B ε _ (FieldInp.basis (F := inp F φ) (φ := φ) rfl basis) pos le).1 κ
  obtain ⟨rfl, rfl⟩ := F.degree
  obtain ⟨-, m, run⟩ := h K trivial _ _ _ _ _ B ε I F.isGiven basis ⟨pos, le⟩ κ input given
  refine ⟨m, { run with correct T r hr possible := ?_ }⟩
  obtain ⟨χ, ⟨short, sample⟩, written⟩ := run.correct T r hr possible
  refine ⟨enc χ, ⟨?_, fun sSq u wide κ₀ room κ₁ words => ?_⟩, written⟩
  · have length := (leafCount_le_length_bitsOf _).trans (given.2.length_le.trans_eq List.length_ofFn)
    have hκ : 1 ≤ κ := by have := given.begins.pos; have := given.1; omega
    calc bitSize (enc χ) ≤ 2 * leafCount χ := length_bitsOf_le χ
      _ ≤ 64 * κ * ((64 * κ) ^ 2) ^ e :=
        Nat.mul_le_mul (by omega)
          (short.trans (Nat.pow_le_pow_left ((Nat.add_le_add_right length 2).trans (by nlinarith)) e))
      _ = _ := by rw [← pow_mul, pow_succ']
  · refine .of (sample sSq u wide κ₀ room κ₁ words) fun μ h => ?_
    refine ⟨(μ.pr_le_one _).antisymm (h.1.trans (μ.pr_mono fun _ ⟨y, e, _⟩ => ⟨y, e, trivial⟩)), fun A => ?_⟩
    have injective : (F.combination B).Injective := fun _ _ e => (coordinates basis).injective (Subtype.ext e)
    have near := h.2 (F.combination B '' A)
    rw [gaussian_eq basis] at near
    simp only [Rat.cast_mul, Rat.cast_ofNat, ← injective.mem_set_image (s := A)]
    exact near

private theorem printed : ∃ C C₂ C' P₁ P₂ P₃ I₀ I₁, PrintedIdeals (fun _ _ _ => True) C C₂ C' P₁ P₂ P₃ I₀ I₁ :=
  have ⟨_, C', H⟩ := exists_printed devC one_le_devC (𝒦 := fun _ _ _ => True) fun _ _ _ _ _ K _ _ _ _ => deviation K
  ⟨_, _, C', _, _, _, _, _, H C' le_rfl⟩

theorem theorem_26_3 : Theorem_26_3 :=
  have ⟨C, _, C', _, _, _, _, _, runs, h⟩ := printed
  ⟨C, C', ⟨_, forms runs.forms h.forms⟩, _, vectors runs.vectors h.vectors⟩

theorem proposition_30_5 : Proposition_30_5 :=
  have ⟨C, _, C', _, _, _, _, _, runs, h⟩ := printed
  ⟨C, C', _, subfields runs.subfields h.subfields⟩

theorem proposition_30_6 : Proposition_30_6 :=
  have ⟨C, _, C', _, _, _, _, _, runs, h⟩ := printed
  ⟨C, C', _, _, samples runs.samples h.samples⟩

theorem theorem_38_5 : Theorem_38_5 :=
  have ⟨_, draws⟩ := Sharp.exists_draws
  have ⟨_, C', H⟩ := Iso.exists_idealCost draws
  have ⟨runs, h⟩ := H C' le_rfl
  ⟨_, C', ⟨_, forms runs.forms h.forms⟩, ⟨_, vectors runs.vectors h.vectors⟩,
    ⟨_, subfields runs.subfields h.subfields⟩, _, _, samples runs.samples h.samples⟩

/-! ## The hypotheses can be met -/

/-- Every field that is Galois over a totally real subfield is given, and every ideal has a basis. -/
theorem exists_givenField (K : Type) [Field K] [NumberField K] [galois : GaloisOverReal K] {I : FractionalIdealOf K}
    (ne : I ≠ 0) :
    ∃ (F : GivenField K (finrank ℚ K) (conjugationCount K)) (B : Square (finrank ℚ K) ℚ),
      IsIdealBasis I (F.rows B) := by
  let o := (RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq
    ((finrank_eq_card_chooseBasisIndex ℤ (𝓞 K)).symm.trans (RingOfIntegers.rank K)))
  let c : Fin (conjugationCount K) ≃ Conjugation K := (Finite.equivFin _).symm
  obtain ⟨x, given⟩ := Consistency.exists_tables o c
  obtain ⟨B, _, basis, -⟩ := Consistency.exists_idealBasis o ne 1
  exact ⟨⟨galois.exists_subfield, o, c, x.1, x.2, given.mul, given.conj⟩, B, basis⟩

theorem elementaryGatesExist : ElementaryGatesExist := ⟨_, GateSet.elementary_nine⟩

/-- There are inputs for Theorem 26.1 in every rank. -/
example {m : ℕ} (hm : 1 ≤ m) : ∃ (G X : Square m) (Sigma : Square m ℚ), IsRadiusOneInput G X (1 / 2) Sigma := by
  obtain ⟨G, X, form, -, short⟩ := Consistency.exists_shortDual m false
  obtain ⟨Sg, wide⟩ := Consistency.exists_wide hm form (1 / 2)
  have room : (1 : ℝ) ≤ 1 * √(8 * Real.pi) :=
    (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi])).trans_eq (one_mul _).symm
  exact ⟨G, X, Sg, form.map_intCast, (isShortDualSet_iff form.map_intCast).2 (short _ (Consistency.one_le_radius hm)).1,
    one_half_pos, le_rfl, (wide.2 _ room).1, (wide.2 _ room).2⟩

end QL.P01
