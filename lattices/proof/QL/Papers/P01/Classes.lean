/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.Base.Number.NumberField
public import QLStatement.P01.Lemmas.States.Circuits
import QL.Papers.P01.Circuits
import QL.Papers.P01.Five
import QL.Papers.P01.Pairs
import QL.P01.Pair.Signs
import QL.Lattice.Reduce.Gram.FullRank
import QL.Close.Short.FP
import QL.P01.Sharp.WrittenStates
import QL.Quantum.Built.Applied
import QL.P01.Pair.Prepare.Estimates
public import QL.LinAlg.Gram.Vectors
import QL.Papers.P01.Hermite

/-! # Paper 1: Theorems 33.2, 33.7 and 34.3 and Lemma A.1 in their plain forms -/

public section

namespace QL.P01

open LinearMap.BilinForm (le_perp_comm)
open Crypto Matrix Pair Real

variable {r ν : ℕ} {G G' : Square r ℚ} {L L' : Sublattice r} {Ω : EndomorphismStructure r} {V : Type} [AddCommGroup V]
  {s sStar : ℝ}

theorem theorem_33_2 : Theorem_33_2 := fun r G N L pair => by
  have h := (isPair_iff.1 pair).levelTwo
  have orthogonal : Orthogonal G = fun P Q => P ≤ G.bilin.perp Q := by
    ext P Q
    rw [Orthogonal, toBilin'_eq_bilin]
    exact ⟨le_perp_comm pair.1.isInner.isAnisotropic, le_perp_comm pair.1.isInner.isAnisotropic⟩
  simp only [isIsometry_iff, isometryGroup_eq, orthogonal, toBilin'_eq_bilin]
  exact ⟨h.four, h.bijection, ⟨h.closed, h.boolean⟩, h.summands,
    fun p hp => (and_iff_right hp).symm.trans (h.atoms p hp), h.unique⟩

/-- A basis state as a tuple, with `f` applied to the classes. -/
private def tuple {A : Type} (f : V → A) (l : Label V r ν) : LevelBasisState A r ν :=
  (f ∘ l.cls, l.gram, l.grams, l.hnf)

open Classical in
private theorem levelState_eq {A : Type} (f : V → A) (ψ : L →ₗ[ℤ] V) :
    levelState G Ω s sStar ν (f ∘ ψ) = Pair.classState G Ω s sStar ψ (tuple f) := by
  have pairs_eq : levelPairs L ν = pairs L r ν :=
    Set.ext fun p => and_congr ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩ .rfl
  have amplitude (p : (Fin r → L) × Matrix (Fin r) (Fin ν) ℤ) : levelAmplitude G s sStar p = amp G s sStar p := by
    have member j : vecs (Pair.comb p.1 p.2) j = ∑ i, p.2 i j • (p.1 i).1 := by simp [vecs, Pair.comb]
    simp only [levelAmplitude, amp, ← gram_comb, trace, diag, gramOn_apply, member, len, quad_apply, bilin_apply]
  have plain (B : Fin r → Fin r → ℚ) : twistedGram G 1 B = gramOn G.bilin B := by
    ext
    simp [twistedGram, gramOn_apply, bilin_apply]
  simp only [levelState, Pair.classState, classNorm, pairs_eq, amplitude, plain]
  rfl

private theorem IsLevelData.classData {ψ : L →ₗ[ℤ] V} (h : IsLevelData G Ω sStar ψ) (le : r ≤ ν) (hs : 0 < s)
    (hStar : 0 < sStar) : ClassData L G s sStar r ν :=
  ⟨h.1, h.2.1, Fintype.card_fin r, le, hs, hStar, h.2.2.2.1⟩

private theorem IsLevelData.kernel_le {ψ : L →ₗ[ℤ] V} (h : IsLevelData G Ω sStar ψ) :
    open Pointwise in kernel ψ ≤ (4 : ℤ) • L := fun _ hy =>
  have ⟨_, zero⟩ := mem_kernel.1 hy
  h.2.2.2.2.2 _ zero

private instance : MulAction (V ≃ₗ[ℤ] V) (LevelBasisState V r ν) where
  smul γ l := (γ ∘ l.1, l.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

omit [AddCommGroup V] in
private theorem tuple_injective : Function.Injective (tuple (r := r) (ν := ν) (id : V → V)) := fun _ _ e =>
  have ⟨cls, rest⟩ := Prod.mk.inj e
  have ⟨form, rest⟩ := Prod.mk.inj rest
  Label.ext cls form (Prod.mk.inj rest).1 (Prod.mk.inj rest).2

theorem theorem_33_7 : Theorem_33_7 := by
  intro r ν s sStar V _ finite G G' Ω Ω' L L' ψ ψ' le hs hStar h h' _ Θ Θ' kernel Induces
  classical
  have data := h.classData (s := s) le hs hStar
  have level : IsLevel ψ := ⟨finite, h.2.2.2.2.1⟩
  have stores {O} : Stores (.id _) O (tuple (r := r) (ν := ν) (id : V → V)) := ⟨tuple_injective.injOn, fun _ _ _ => rfl⟩
  obtain ⟨unit, unit', equal, orthogonal⟩ := data.orthonormal (Ω := Ω) (Ω' := Ω') (h'.classData le hs hStar)
    h.kernel_le h'.kernel_le tuple_injective.injOn
  have state : Θ = _ := levelState_eq id ψ
  have state' : Θ' = _ := levelState_eq id ψ'
  have := data.lat
  rw [state, state']
  refine ⟨⟨unit, unit', ?_⟩, fun γ => ?_, fun g hg => existsUnique_induces level (isIsometry_iff.1 hg),
    fun _ _ _ hg hg' => Pair.Induces.inj h.1 h.kernel_le (isIsometry_iff.1 hg) (isIsometry_iff.1 hg'),
    induced G Ω ψ, fun γ => ?_, fun γ => ?_⟩
  · split
    · next iso => exact equal (iso.imp fun _ h => ⟨isIsometry_iff.1 h.1, h.2.1, h.2.2⟩)
    · next none => exact orthogonal fun iso => none (iso.imp fun _ h => ⟨isIsometry_iff.2 h.1, h.2, h.3⟩)
  · exact (data.equivariant stores γ).trans (levelState_eq id (twist γ ψ)).symm
  · exact exists_congr fun g => ⟨fun h => ⟨isIsometry_iff.2 h.1.1, h.1.2, h.2⟩,
      fun h => ⟨⟨isIsometry_iff.1 h.1, h.2.1⟩, h.2.2⟩⟩
  · split
    · next mem => exact (data.inner_shift stores level h.kernel_le γ).1 mem
    · next notMem => exact (data.inner_shift stores level h.kernel_le γ).2 notMem

/-! ## Theorem 34.3 -/

private theorem sizeReduced {e : Fin r → Fin r → ℚ} (form : G.PosDef) (h : QL.IsSizeReduced (gramOn G.bilin e))
    (indep : LinearIndependent ℚ e) : IsSizeReduced G e (G.bilin.gramSchmidt e) := fun i => by
  refine ⟨LinearMap.BilinForm.sub_gramSchmidt_mem e i,
    fun j lt => (LinearMap.BilinForm.isGramSchmidt_gramSchmidt form.isInner.isAnisotropic e).apply_of_lt lt,
    fun j lt => ?_⟩
  have pos : 0 < G.bilin (G.bilin.gramSchmidt e i) (G.bilin.gramSchmidt e i) :=
    (gsSq_pos (form.isInner.posDef indep) i).trans_eq (quad_gs_eq form.isSymm e i).symm
  have small := h j i
  rw [← LinearMap.BilinForm.apply_gramSchmidt_div form.isSymm.bilin_comm e lt, abs_div, abs_of_pos pos,
    div_le_iff₀ pos] at small
  exact small.trans_eq (by rw [bilin_apply]; ring)

/-- The same data. -/
private def ClassInput.toData {β R₁sq} (x : ClassInput r β R₁sq) : Iso.CopyData r β R₁sq :=
  { x with
    indep := x.independent
    le := x.le
    valid := x.nonempty
    frame := (isFullRankSet_iff x.posDef).1 x.short
    frame' := by
      obtain ⟨RMsq, short, product⟩ := x.dualShort
      rw [toBilin'_eq_bilin] at short
      have frame := (isFullRankSet_iff x.posDef).1 short
      refine ⟨√RMsq, sqrt_nonneg _,
        { frame with short i := (frame.short i).trans ((le_max_left _ 0).trans_eq sq_sqrt'.symm) }, ?_⟩
      obtain neg | pos := le_total (R₁sq : ℝ) 0
      · simp [sqrt_eq_zero_of_nonpos neg]
      have small : (R₁sq * RMsq : ℝ) ≤ (1 / 8) ^ 2 := by
        linarith [show (64 * R₁sq * RMsq : ℝ) ≤ 1 from mod_cast product]
      linarith [sqrt_le_sqrt small, sqrt_mul pos RMsq, sqrt_sq (show (0 : ℝ) ≤ 1 / 8 by norm_num)]
    bits := (leafCount_le_length_bitsOf _).trans x.bits }

section
variable {β : ℕ} {R₁sq : ℚ} (x : Iso.CopyData r β R₁sq)

/-- The encoding of the class of `y`. -/
private noncomputable def codeOf (a : Pair.Cls x.input.L x.input.M) : Fin r → ℤ :=
  encode x.G x.input.e (planes x.G x.input.e') a.out

private theorem exists_ok : ∃ RM ≥ (0 : ℝ), x.input.Ok R₁sq (RM ^ 2) ∧ 8 * √R₁sq * RM ≤ 1 :=
  have ⟨RM, nonneg, frame', product⟩ := x.frame'
  ⟨RM, nonneg,
      { posDef := x.posDef, latL := isLattice_integerVectors, latM := IsBasis.isLattice ⟨x.indep, rfl⟩ (by simp), le :=
        x.le
        valid := x.valid, frame := x.frame, frame'
        basis := ⟨Pi.linearIndependent_single_one .., isBasis_integerVectors.spannedLattice_eq⟩, basis' :=
          ⟨x.indep, rfl⟩ }, product⟩

private theorem encodesClasses : EncodesClasses x.G (integerVectors _) (.span ℤ (.range x.B)) x.input.e x.input.e'
    (codeOf x ∘ quot x.input.L x.input.M) := by
  obtain ⟨_, -, ok, -⟩ := exists_ok x
  have := ok.latM
  obtain ⟨⟨basis, reduced⟩, basis', reduced'⟩ := ok.sizeReduced
  rw [EncodesClasses, toBilin'_eq_bilin]
  refine ⟨_, _, ⟨basis.1, basis.2⟩, sizeReduced x.posDef reduced basis.1, ⟨basis'.1, basis'.2⟩,
    sizeReduced x.posDef reduced' basis'.1, fun y => ?_⟩
  have vector : ∑ i, (codeOf x ∘ quot x.input.L x.input.M) y i • x.input.e i = reducedAt x.G x.input.e' 0 y :=
    ((latticePoint_apply ..).symm.trans (basis.latticePoint_intSolve (Cls.rep_mem x.posDef basis' ok.le_L _))).trans
      (Cls.rep_quot x.posDef basis' ok.le_L y)
  have spec := vector ▸ reducedAt_spec x.posDef basis' 0 y
  exact ⟨spec.1, fun l =>
    (sub_zero (∑ i, (codeOf x ∘ quot x.input.L x.input.M) y i • x.input.e i) ▸ spec.2 l :)⟩

open Classical in
private theorem classVector_eq (z : Option (Pair.Str r ν)) : x.classVector ν s sStar z =
    z.elim 0 (levelState x.G x.Ω s sStar ν (codeOf x ∘ quot x.input.L x.input.M)) := by
  let pad : (LevelBasisState (Fin r → ℤ) r ν → ℂ) →ₗ[ℂ] Option (Pair.Str r ν) → ℂ :=
    ⟨⟨fun φ z => z.elim 0 φ, fun _ _ => funext fun z => by cases z <;> simp⟩,
      fun _ _ => funext fun z => by cases z <;> simp⟩
  have inj : Function.Injective pad := fun _ _ e => funext fun l => congrFun e (some l)
  have basis (l) : pad (Pi.single l 1) = Pi.single (some l) 1 := funext fun z => by
    cases z <;> simp [pad, Pi.single_apply]
  refine congrFun (?_ : _ = pad _) z
  have sum {ι : Type} (S : Set ι) (f : ι → _) : pad (∑ᶠ i ∈ S, f i) = ∑ᶠ i ∈ S, pad (f i) :=
    (pad.toAddMonoidHom.map_finsum_of_injective inj _).trans
      (finsum_congr fun _ => pad.toAddMonoidHom.map_finsum_of_injective inj _)
  rw [levelState_eq, Pair.classState]
  simp only [map_smul, sum, basis]
  rfl

/-- The class state is a unit vector. -/
private theorem innerProduct_self {d : ℕ} {aSq : ℚ} (hr : 1 ≤ r) (hd : 9 ≤ d) (ha : 0 < aSq)
    (width : 64 / 15 * log (13 * r * √(r + 2 * d)) ≤ π * aSq) (number : 8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν) :
    let Θ := levelState x.G x.Ω √(aSq * R₁sq) √(aSq * R₁sq * (r + 2 * d) / 3) ν (codeOf x ∘ quot x.input.L x.input.M)
    innerProduct Θ Θ = 1 := by
  classical
  obtain ⟨RM, nonneg, ok, product⟩ := exists_ok x
  have data : ClassData x.input.L x.input.S √(aSq * R₁sq) √(aSq * R₁sq * (r + 2 * d) / 3) r ν := by
    simpa [radius] using (⟨ok, hr, nonneg, hd, ha, product, width, number⟩ : x.input.Data RM d ν aSq R₁sq).classData
  have := ok.latL
  have := ok.latM
  have inj : Function.Injective (tuple (r := r) (ν := ν) (codeOf x)) := fun _ _ e =>
    have ⟨cls, rest⟩ := Prod.mk.inj e
    have ⟨form, rest⟩ := Prod.mk.inj rest
    Label.ext (funext fun i => Cls.code_injective x.posDef ok.isBasis_e' ok.le_L ok.isBasis_e (congrFun cls i)) form
      (Prod.mk.inj rest).1 (Prod.mk.inj rest).2
  have four : kernel (quot x.input.L x.input.M) ≤ _ := (exists_isLevel ok.le_L).2.trans_le ok.le
  intro Θ
  rw [show Θ = _ from levelState_eq ..]
  exact (data.orthonormal (Ω' := x.Ω) data four four inj.injOn).1

end

private theorem dtime_of_enc {α α' β : Type} [Enc α] [Enc α'] [Enc β] {P : Prog Empty Empty} {x : α} {x' : α'} {T S : ℝ}
    {good good' : β → Prop} (same : enc x = enc x') (h : DeterministicTime P x' T (space := S) good)
    (imp : ∀ y, good y → good' y) :
    DeterministicTime P x T (space := S) good' := by
  change DeterministicTime P (enc x) T (space := S) good'
  have ⟨plain, N, runs⟩ : DeterministicTime P (enc x) T (space := S) good := same ▸ h
  exact ⟨plain, N, fun O o ho =>
    have ⟨halts, time, space, y, right, written⟩ := runs O o ho
    ⟨halts, time, space, y, imp y right, written⟩⟩

/-- Lemma A.1 for the two bases. -/
private theorem fp_bases : FP (fun x : Σ r β R₁sq, ClassInput r β R₁sq => x.2.2.2.data)
    fun x => (x.2.2.2.toData.input.e, x.2.2.2.toData.input.e') := by
  have data := Poly.given (x := fun x : Σ r β R₁sq, ClassInput r β R₁sq => x.2.2.2.data)
  have rank := data.fst.enum_of_matrix.un
  have units : Poly (.given fun x : Σ r β R₁sq, ClassInput r β R₁sq => x.2.2.2.data)
      fun x (k : Fin x.1) => (Pi.single k 1 : Fin x.1 → ℚ) := by poly
  have input : Poly (.given fun x : Σ r β R₁sq, ClassInput r β R₁sq => x.2.2.2.data)
      fun x => x.2.2.2.toData.input := (data.fst.mk (units.mk data.snd)).of_enc fun _ => rfl
  choose RM _ ok _ using fun x : Σ r β R₁sq, ClassInput r β R₁sq => exists_ok x.2.2.2.toData
  refine Poly.fp ?_
  have dual := poly_dual input
  have flags := poly_flags input (fun _ => ok _) dual
  have coefficients := poly_coefficients input (fun _ => ok _) dual flags
  exact poly_reduced input (fun _ => ok _) dual flags
    (poly_reductions input (fun _ => ok _) dual flags coefficients)

private theorem noLonger {L v e RSq} (form : G.PosDef) (h : IsShortBasis G L v RSq e) : GramSchmidtNoLonger G e v :=
  fun i _ mem => ⟨_, LinearMap.BilinForm.sub_gramSchmidt_mem e i, by
    rw [sub_sub_cancel]
    exact (h.gs_le i).trans (quad_gs_le_sub form v i mem)⟩

/-- The function of Lemma A.1, applied to a basis `u` and to vectors of its lattice, gives the basis of the text. -/
private theorem basisFromSet_eq {u v : Square r ℚ} (basis : IsBasis u L ℚ) (mem : ∀ i, v i ∈ L) :
    basisFromSet G u v = shortFrom G u v := by
  have rows (M : Square r) i : (rational M * u) i = latticePoint u (M i) := by
    refine .trans (funext fun j => ?_) (latticePoint_apply ..).symm
    simp [mul_apply]
  have unit : IsUnit u.det := (isUnit_iff_isUnit_det u).1 (linearIndependent_rows_iff_isUnit.1 basis.indep)
  have coordinates : (v * u⁻¹).map Rat.num = of fun k => intSolve u (v k) := by
    have product : v = rational (of fun k => intSolve u (v k)) * u :=
      funext fun k => ((rows (of fun k => intSolve u (v k)) k).trans (basis.latticePoint_intSolve (mem k) :)).symm
    nth_rw 1 [product]
    rw [mul_nonsing_inv_cancel_right _ _ unit]
    ext
    simp
  funext i
  rw [basisFromSet, coordinates, rows, ← gramQ_eq]
  rfl

private theorem one_eq_units (r : ℕ) : (1 : Square r ℚ) = (Pi.single · 1) := by
  ext i j
  simp [one_apply, Pi.single_apply, eq_comm]

theorem lemma_A_1 : Lemma_A_1 := by
  have input := Poly.given (x := fun x : FullRank => (x.G, x.V))
  have basis := input.fst.basisOfFullRank input.snd (·.pos) (·.full)
  obtain ⟨C, bits⟩ := ((PBd.const 2).mul (input.fst.rowsGram basis).leafCount).exists_le
  simp only [rowsGram_eq] at bits
  refine ⟨basis.fp, C, fun x => ?_⟩
  have units : IsBasis (1 : Square x.n ℚ) (integerVectors _) ℚ :=
    one_eq_units x.n ▸ ⟨Pi.linearIndependent_single_one .., isBasis_integerVectors.spannedLattice_eq⟩
  have mem i : rational x.V i ∈ integerVectors _ := fun j => ⟨_, rfl⟩
  obtain ⟨_, bound⟩ : ∃ b : ℚ, ∀ i, quad x.G (x.G.bilin.gramSchmidt (rational x.V) i) ≤ b :=
    (Set.finite_range _).bddAbove.imp fun _ above i => above ⟨i, rfl⟩
  have short := IsFrame.shortFrom x.pos ⟨Fintype.card_fin _, mem,
    linearIndependent_rows_of_det_ne_zero ((det_map_ne_zero (Int.castRingHom ℚ).injective_int).2 x.full),
    fun i => Rat.cast_le.2 (bound i)⟩ units
  have same : shortFrom x.G (1 : Square x.n ℚ) (rational x.V) = rational (basisOfFullRank x.G x.V) := by
    have coordinates : (rational x.V).map Rat.num = x.V := by
      ext
      simp
    rw [← basisFromSet_eq units mem, basisFromSet, inv_one, transpose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.mul_one, coordinates]
  rw [same] at short
  exact ⟨isUnit_det_basisOfFullRank _ x.full, noLonger x.pos short,
    ⟨_, sizeReduced x.pos short.reduced short.basis.indep⟩, (length_bitsOf_le _).trans ((bits x).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_right (leafCount_le_length_bitsOf _) 2) C))⟩

section
variable {β : ℕ} {R₁sq : ℚ} (x : ClassInput r β R₁sq)

private theorem first_eq : basisFromSet x.G 1 (of x.v) = x.toData.input.e := by
  obtain ⟨_, -, ok, -⟩ := exists_ok x.toData
  rw [one_eq_units]
  exact basisFromSet_eq ok.basis ok.frame.mem

private theorem second_eq : basisFromSet x.G (x.G * (of x.B)ᵀ)⁻¹ (of x.v') = x.toData.input.e' := by
  obtain ⟨_, -, ok, -⟩ := exists_ok x.toData
  have unit : IsUnit (of x.B).det :=
    (isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 x.independent)
  have dual : (x.G * (of x.B)ᵀ)⁻¹ = x.G.bilin.dualFamily x.B := by
    rw [LinearMap.BilinForm.dualFamily_bilin, gramQ_eq]
    change _ = (of x.B * x.G * (of x.B)ᵀ)⁻¹ * of x.B
    rw [Matrix.mul_assoc (of x.B), Matrix.mul_inv_rev (of x.B), nonsing_inv_mul_cancel_right _ _ unit]
  rw [dual]
  exact basisFromSet_eq ok.isBasis_dual ok.frame'.mem

end

theorem theorem_34_3 : Theorem_34_3 := by
  simp only [Theorem_34_3, first_eq, second_eq]
  refine ⟨fp_bases, fun x => ?_, fun 𝒢 elementary => ?_⟩
  · obtain ⟨_, -, ok, -⟩ := exists_ok x.toData
    exact ⟨noLonger x.posDef ok.isShortBasis_e, noLonger x.posDef ok.isShortBasis_e'⟩
  obtain ⟨table, words⟩ := elementary.exists_worded
  obtain ⟨s, C, h⟩ := Iso.cleared_copy words
  refine ⟨s.det, C, fun r β d ν ε aSq R₁sq hr hd ha hε half bitsε bitsa bitsR width number ⟨x₀⟩ => ?_⟩
  obtain ⟨β', builds, near⟩ := h r β d ν ε aSq R₁sq hr hd ha hε half ((leafCount_le_length_bitsOf _).trans bitsε)
    ((leafCount_le_length_bitsOf _).trans bitsa) ((leafCount_le_length_bitsOf _).trans bitsR) width number
  have parameters : enc (unary r, unary β, unary ν, d, ε, aSq, R₁sq) =
      enc (UnaryNumber.mk r, UnaryNumber.mk β, UnaryNumber.mk ν, d, ε, aSq, R₁sq) := by
    change enc (unary r) ⫶ enc (unary β) ⫶ enc (unary ν) ⫶ _ = _
    simp only [QL.enc_unary]
    rfl
  refine dtime_of_enc parameters (builds ⟨x₀.toData⟩) fun 𝒞 ⟨_, applies⟩ => ⟨applies.1, applies.2.1,
    fun x => ⟨applies.2.2.1 x.toData, ?_⟩⟩
  obtain ⟨c, phase, close⟩ := near x.toData
  obtain ⟨F, reached, state⟩ := Consistency.applies_mulVec applies x.toData ()
  refine ⟨_, encodesClasses x.toData, ?_⟩
  rw [join_unit] at state
  have : Enc.Injective (Iso.ClearedReg r β' ν aSq ε) := Cleared.injective (Cleared.hd_ne_nil hr)
  erw [Staged.mat_seq_map_id] at reached state
  have bound := le_norm_innerProduct (fun z ne => (reached z ne).1)
    (sum_normSq (Z := Iso.ClearedReg r β' ν aSq ε) reached state)
    (innerProduct_self x.toData hr hd ha width number) (classVector_eq x.toData) phase close
  refine bound.trans_eq (congrArg norm (congrArg (innerProduct _) (funext fun l => ?_)))
  exact (finalAmplitude_eq (Z := Iso.ClearedReg r β' ν aSq ε) reached state (some l, 0)).symm.trans
    (congrArg (finalAmplitude 𝒞 _) (congrArg (bitsOf (α := BinaryTree)) (Cleared.enc_some rfl)))

/-! ## The hypotheses can be satisfied -/

example : IsPair (1 : Square 1 ℚ) ℤ^1 ℤ^1 :=
  ⟨.one, isLattice_integerVectors, isLattice_integerVectors, le_rfl, le_rfl⟩

open Pointwise in
example : IsLevelData (1 : Square 1 ℚ) [] 1
  (((4 : ℤ) • ℤ^1).submoduleOf ℤ^1).mkQ := by
  refine ⟨.one, isLattice_integerVectors, nofun, ?_, Submodule.mkQ_surjective _,
    fun y zero => by rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at zero⟩
  refine top_unique fun y _ => ?_
  have scaled : y = y 0 • fun _ => 1 := by ext i; simp [Subsingleton.elim i 0]
  exact scaled ▸ Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨fun _ => ⟨1, rfl⟩, by simp [dotProduct]⟩)

private theorem exists_classInput : ∃ β, Nonempty (ClassInput 1 β 1) := by
  have indep : LinearIndependent ℚ fun _ _ : Fin 1 => (8 : ℚ) := linearIndependent_unique_iff.2 (by simp [funext_iff])
  refine ⟨_, ⟨⟨1, fun _ _ => 8, [], fun _ _ => 1, fun _ _ => 1 / 8, .one, indep, ?_, nofun,
    ⟨fun _ _ => ⟨1, rfl⟩, by simp, fun _ => ⟨0, zero_mem _, by simp [dotProduct]⟩⟩,
    ⟨1 / 64, ⟨fun _ => ?_, by simp, fun _ => ⟨0, zero_mem _, by norm_num [dotProduct]⟩⟩,
      by norm_num⟩, le_rfl⟩⟩⟩
  · rw [Submodule.span_le, Set.range_subset_iff]
    exact fun _ => (Submodule.mem_smul_pointwise_iff_exists ..).2 ⟨fun _ => 2, fun _ => ⟨2, rfl⟩, by ext; norm_num⟩
  · rw [toBilin'_eq_bilin]
    refine Pair.mem_sharp.2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
    exact ⟨z 0, by simp [dotProduct, mul_left_comm (8 : ℚ)⁻¹]⟩

/-- All hypotheses of Theorem 34.3 together. -/
example : ∃ (r β d ν : ℕ) (ε aSq R₁sq : ℚ), 1 ≤ r ∧ 9 ≤ d ∧ 0 < aSq ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ bitSize ε ≤ β ∧
    bitSize aSq ≤ β ∧ bitSize R₁sq ≤ β ∧ 64 / 15 * log (13 * r * √(r + 2 * d)) ≤ π * aSq ∧
    8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν ∧ Nonempty (ClassInput r β R₁sq) := by
  obtain ⟨_, _, _, d, ν, aSq, _, ε, h⟩ := Pair.exists_copyInput
  obtain ⟨β, ⟨x⟩⟩ := exists_classInput
  exact ⟨1, β + bitSize ε + bitSize aSq + bitSize (1 : ℚ), d, ν, ε, aSq, 1, le_rfl, h.nine_le, h.a_pos, h.ε_pos, h.ε_le,
    by omega, by omega, by omega, h.width, h.number, ⟨{ x with bits := x.bits.trans (by omega) }⟩⟩

end QL.P01
