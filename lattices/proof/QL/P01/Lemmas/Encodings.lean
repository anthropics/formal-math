/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import PaperDetails.Common.Calls
import PaperDetails.Common.Closeness
public import QLStatement.P01.Lemmas.AppendixC.Encodings
public import QL.Close.Short.FP
import QL.Poly.Tactic.Reuse.Keep
import QL.P01.Data.PolyZGiven
import QL.P01.Data.Checked
import QL.P01.Data.Invariants
import QL.Algo.Lattice.Given.Sizes
import QL.P01.Data.Input.Place
import QL.P01.Data.Poly.Relative
import QL.P01.Data.Check.Text
import QL.P01.Data.PseudoText
import QL.P01.Data.Poly.Form
import QL.P01.Data.Check.Plain
import QL.P01.Major.Normal
public import QLStatement.P01.Lemmas.Weyl
public import QL.Close.Long.Hosted
public import QL.P01.Maps.TextTime
import QL.P01.Shape.Basic
import QL.P01.Weyl.Full
import QL.P01.Weyl.Word
import QL.P01.Weyl.Tab
import PaperDetails.Common.Security
import QL.LinAlg.Matrix.Inverse

/-! # Appendix C: the trusted statements, from the labeled lemmas -/

namespace QL

section Encodings

open Matrix

/-- PAPER. Appendix C, first paragraph: the ranks, the orders of the matrices and `N` are at most the bit length of the
input. -/
public theorem sizes_le_bitLength (k r : ℕ) (pos : 0 < r) :
    (∀ U : LatData (EN k) (Fin r), U.lat.rank ≤ bitLength U ∧ 2 ^ k ≤ bitLength U) ∧
    (∀ A : Matrix (Fin r) (Fin r) (EN k), r ≤ bitLength A ∧ 2 ^ k ≤ bitLength A) ∧
    ∀ Q : Matrix (Fin r) (Fin r) ℚ, r ≤ bitLength Q := by
  refine ⟨fun U => ?_, fun A => ?_, fun Q => le_max_of_le_right (le_bits_rat pos Q).1⟩
  · obtain ⟨rank, degree, -⟩ := U.le_bits pos
    exact ⟨U.lat.rk_fin.trans_le (le_max_of_le_right rank), le_max_of_le_right degree⟩
  · obtain ⟨order, degree, -⟩ := le_bits_of_pos pos A
    exact ⟨le_max_of_le_right order, le_max_of_le_right degree⟩

/-- PAPER. Definition C.2, first item: the coordinates of `x`; the number `d` and the HNF basis of `d 𝔞`, whose rows,
divided by `d`, are the coordinates of the given basis of `𝔞`. -/
public theorem encoding_ideal (k : ℕ) : (∀ x : EN k, x = ∑ j : Fin (2 ^ k), coord x j • theta k j) ∧
    ∀ 𝔞 : FractionalIdealOf (EN k), IsLeast {d : ℕ | 1 ≤ d ∧ ∀ x ∈ 𝔞, IsIntegral ℤ (d * x)} (idealDen 𝔞) ∧
      IsHNF (idealHNF 𝔞) ∧ (∀ z, z ∈ rowSpan (idealHNF 𝔞) ↔ ∃ x ∈ 𝔞, ∀ j, coord ((idealDen 𝔞 : EN k) * x) j = z j) ∧
      ∀ i j, coord (idealBasis 𝔞 i) j = (idealHNF 𝔞 i j : ℚ) / idealDen 𝔞 :=
  ⟨fun x => (ofCoord_coord x).symm, fun 𝔞 => ⟨isLeast_idealDen 𝔞, idealHNF_spec 𝔞⟩⟩

/-- PAPER. Definition C.2, second item: `(𝔞_i, e_i)` is a pseudo-basis of `M`, the metric has the Gram matrix `U.T`, and
with the bases of the `𝔞_i` the pseudo-basis defines a `ℤ`-basis. -/
public theorem encoding_lattice {k r : ℕ} (U : LatData (EN k) (Fin r)) :
    IsPseudoBasis U.lat.carrierModule U.ideal (Pi.single · 1) ∧ U.lat.metric.Over U.T ∧
      IsZBasis U.lat.carrierModule U.zBasis :=
  ⟨U.isPseudoBasis, U.over, U.isZBasis_zBasis⟩

/-- PAPER. Definition C.2, third item: `W` is given by a basis `l` of `W_E`; it is returned by its HNF basis, from which
a basis of `W_E` is taken. -/
public theorem encoding_submodule {k r : ℕ} {U : LatData (EN k) (Fin r)} (W : U.lat.Saturated) :
    (∀ l : List (Fin r → EN k), U.given l = W ↔ Submodule.span (EN k) {y | y ∈ l} = W.span) ∧
    (IsHNF (LatData.relHNF W) ∧ IsZBasis W.1 (LatData.relVec W)) ∧
    (∀ j, j ∈ indepRows (EN k) (LatData.relVec W) ↔
      LatData.relVec W j ∉ Submodule.span (EN k) (LatData.relVec W '' .Iio j)) ∧
    LinearIndependent (EN k) (LatData.relBasis W) ∧ Submodule.span (EN k) (Set.range (LatData.relBasis W)) = W.span :=
  ⟨fun l => ⟨fun given => given ▸ (LatData.span_given l).symm, fun spans =>
    (congrArg U.lat.saturatedCut spans).trans W.saturatedCut_span⟩, LatData.relHNF_spec W,
    fun _ => mem_indepRows_fin .., LatData.relBasis_spec W⟩

/-- PAPER. After Definition C.2: the coordinates of `x ∈ E_ℝ` are `x_j = tr(x θ_j) / tr(θ_j²)`. -/
public theorem coordinates_real (k : ℕ) (x : Place (EN k) → ℝ) (c : Fin (2 ^ k) → ℝ) :
    (∀ v, x v = ∑ j, c j * v (theta k j)) ↔
      ∀ j, c j = (mean fun v => x v * v (theta k j)) / (tr (theta k j ^ 2) : ℚ) := by
  have formula (j : Fin (2 ^ k)) : (mean fun v => x v * v (theta k j)) / (tr (theta k j ^ 2) : ℚ) = coordR x j := by
    rw [sq, tr_theta_mul, ite_eq_left rfl, Rat.cast_natCast, coordR]
  simp only [formula, ← funext_iff]
  exact ⟨fun sum => sum ▸ (coordR_sum c).symm, fun coords => funext fun v => coords ▸ (sum_coordR x v).symm⟩

/-- PAPER. (C.1); the norm of a family of real numbers is the largest absolute value. -/
public theorem coordinates_le (k : ℕ) :
    (∀ x : Place (EN k) → ℝ, ‖coordR x‖ ≤ 2 * ‖x‖ ∧ ‖x‖ ≤ 2 * 2 ^ k * ‖coordR x‖) ∧
    (∀ r (x : Fin r → EN k), placeAbs x ≤ 2 * 2 ^ k * 2 ^ bitLength x) ∧
    ∀ r s (x : Matrix (Fin r) (Fin s) (EN k)), placeAbs x.uncurry ≤ 2 * 2 ^ k * 2 ^ bitLength x := by
  have longer {α : Type} [HasBits α] (x : α) : (2 * 2 ^ k * 2 ^ bits x : ℝ) ≤ 2 * 2 ^ k * 2 ^ bitLength x := by
    gcongr
    exacts [one_le_two, le_max_right ..]
  refine ⟨fun x => ⟨?_, ?_⟩, fun r x => ?_, fun r s x => ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).2 (abs_coordR_le (norm_le_pi_norm x))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun v => ?_
    refine (abs_le_of_coordR (norm_le_pi_norm (coordR x)) v).trans ?_
    gcongr
    exact sub_le_self _ zero_le_one
  · exact (placeAbs_le_iff (by positivity)).2 ((placeLe_bits x).mono (longer x))
  · exact (placeAbs_le_iff (by positivity)).2 ((placeLe_uncurry_bits x).mono (longer x))

private theorem exists_strings {I : Type} (α : I → Type) [∀ i, Enc (α i)] [∀ i, HasBits (α i)] [∀ i, BitsLe (α i)]
    [BitsGe α] : ∃ c : ℕ, ∀ C, c ≤ C → ∀ i (x : α i),
      bitLength x ≤ C * leafCount x ∧ leafCount x ≤ C * (bitLength x + 1) ^ 2 := by
  obtain ⟨c, short⟩ := BitsGe.le (α := α)
  refine ⟨max 2 c, fun C large i x => ⟨?_, (short i x).trans ?_⟩⟩
  · have size_pos : 0 < leafCount x := BinaryTree.size_pos _
    exact (max_le (by omega) (BitsLe.le x)).trans (Nat.mul_le_mul_right _ (le_of_max_le_left large))
  · gcongr
    exacts [le_of_max_le_right large, le_max_right ..]

/-- PAPER. The string that a program is given for a lattice, a matrix over `E` or `ℚ`, or a list of vectors, and the bit
length of Definition C.2 bound each other. -/
public theorem bitLength_strings : ∃ C : ℕ, ∀ k r,
    (∀ U : LatData (EN k) (Fin r), bitLength U ≤ C * leafCount U ∧ leafCount U ≤ C * (bitLength U + 1) ^ 2) ∧
    (∀ A : Matrix (Fin r) (Fin r) (EN k), bitLength A ≤ C * leafCount A ∧ leafCount A ≤ C * (bitLength A + 1) ^ 2) ∧
    (∀ Q : Matrix (Fin r) (Fin r) ℚ, bitLength Q ≤ C * leafCount Q ∧ leafCount Q ≤ C * (bitLength Q + 1) ^ 2) ∧
    ∀ l : List (Fin (r + 1) → EN k), bitLength l ≤ C * leafCount l ∧ leafCount l ≤ C * (bitLength l + 1) ^ 2 := by
  obtain ⟨a, lattices⟩ := exists_strings fun p : ℕ × ℕ => LatData (EN p.1) (Fin p.2)
  obtain ⟨b, matrices⟩ := exists_strings fun p : ℕ × ℕ => Matrix (Fin p.2) (Fin p.2) (EN p.1)
  obtain ⟨c, rational⟩ := exists_strings fun p : ℕ × ℕ => Matrix (Fin p.2) (Fin p.2) ℚ
  obtain ⟨d, lists⟩ := exists_strings fun p : ℕ × ℕ => List (Fin (p.2 + 1) → EN p.1)
  exact ⟨a + b + c + d, fun k r => ⟨lattices _ (by omega) (k, r), matrices _ (by omega) (k, r),
    rational _ (by omega) (k, r), lists _ (by omega) (k, r)⟩⟩

/-- A list of nonempty lists of integers is written with at most four leaves for each digit. -/
private theorem leafCount_rows_le {H : List (List ℤ)} (full : ∀ row ∈ H, row ≠ []) : leafCount H ≤ 4 * bits H + 1 := by
  have entries (row : List ℤ) : row.length ≤ HasBits.bits row ∧ leafCount row ≤ 3 * HasBits.bits row + 1 := by
    induction row with
    | nil => exact ⟨le_rfl, le_rfl⟩
    | cons z row ih =>
      have := leafCount_int_le_size z
      change row.length + 1 ≤ bits z + HasBits.bits row ∧
        leafCount z + leafCount row ≤ 3 * (bits z + HasBits.bits row) + 1
      rw [bits_int]
      omega
  induction H with
  | nil => exact le_rfl
  | cons row H ih =>
    have := And.intro (entries row) (List.length_pos_iff.2 (full row List.mem_cons_self))
    have := ih fun other member => full other (List.mem_cons_of_mem _ member)
    change leafCount row + leafCount H ≤ 4 * (HasBits.bits row + bits H) + 1
    omega

/-- PAPER. The same for an element of `E`, a fractional ideal, and the HNF basis by which a saturated submodule is
returned; Definition C.2. -/
public theorem bitLength_strings_parts : ∃ C : ℕ, ∀ k r,
    (∀ x : EN k, bitLength x ≤ C * leafCount x ∧ leafCount x ≤ C * (bitLength x + 1) ^ 2) ∧
    (∀ 𝔞 : FractionalIdealOf (EN k), bitLength 𝔞 ≤ C * leafCount 𝔞 ∧ leafCount 𝔞 ≤ C * (bitLength 𝔞 + 1) ^ 2) ∧
    ∀ (U : LatData (EN k) (Fin r)) (S : U.Sub),
      bitLength (U.written S) ≤ C * leafCount S ∧ leafCount S ≤ C * (bitLength (U.written S) + 1) := by
  obtain ⟨a, elements⟩ := exists_strings fun p : ℕ × ℕ => EN p.1
  obtain ⟨b, ideals⟩ := exists_strings fun p : ℕ × ℕ => FractionalIdealOf (EN p.1)
  refine ⟨a + b + 4, fun k r => ⟨elements _ (by omega) (k, r), ideals _ (by omega) (k, r), fun U S => ⟨?_, ?_⟩⟩⟩
  · have size_pos : 0 < leafCount (U.written S) := BinaryTree.size_pos _
    exact (max_le (by omega) (BitsLe.le (U.written S))).trans (Nat.mul_le_mul_right _ (by omega))
  · have digits : bits (U.written S) ≤ bitLength (U.written S) := le_max_right ..
    refine (leafCount_rows_le (H := U.written S) ?_).trans
      (le_trans (by omega) (Nat.mul_le_mul_right _ (Nat.le_add_left 4 _)))
    refine List.forall_mem_ofFn_iff.2 fun j empty => ?_
    have rank := (LatData.relSub (U.lat.saturatedCut S)).finrank_le.trans_eq (Module.finrank_fin_fun ℤ)
    exact (j.2.trans_le (rank.trans_eq (List.ofFn_eq_nil_iff.1 empty))).not_ge (Nat.zero_le _)

/-- PAPER. The same for an input of the rank-two oracle, a sampling instance and an answer of the sampling oracle;
Definition C.2. The answers of the rank-two oracle are matrices over `E` and saturated submodules. -/
public theorem bitLength_strings_calls : ∃ C : ℕ,
    (∀ k (q : RankTwo.Query (EN k)),
      bitLength (q.data, q.x) ≤ C * leafCount q ∧ leafCount q ≤ C * (bitLength (q.data, q.x) + 1) ^ 2) ∧
    (∀ I : SamplingInstance,
      bitLength (I.b, I.S, I.c) ≤ C * leafCount I ∧ leafCount I ≤ C * (bitLength (I.b, I.S, I.c) + 1) ^ 2) ∧
    ∀ D (y : Fin D → ℤ), bitLength y ≤ C * leafCount y ∧ leafCount y ≤ C * (bitLength y + 1) ^ 2 := by
  obtain ⟨a, queries⟩ := exists_strings fun p : ℕ × ℕ => LatData (EN p.1) (Fin 2) × ℚ
  obtain ⟨b, instances⟩ := exists_strings fun p : ℕ × ℕ =>
    Matrix (Fin p.2) (Fin p.2) ℤ × Matrix (Fin p.2) (Fin p.2) ℚ × (Fin p.2 → ℚ)
  obtain ⟨c, answers⟩ := exists_strings fun p : ℕ × ℕ => Fin p.2 → ℤ
  refine ⟨a + b + c + 2, fun k q => queries _ (by omega) (k, 0) (q.data, q.x), fun I => ?_,
    fun D => answers _ (by omega) (0, D)⟩
  obtain ⟨digits, string⟩ := instances (a + b + c) (by omega) (0, I.D) (I.b, I.S, I.c)
  have parts : leafCount I = leafCount (I.b, I.S, I.c) + leafCount I.eighth := by
    change leafCount I.b + (leafCount I.S + (leafCount I.c + leafCount I.eighth)) =
      leafCount I.b + (leafCount I.S + leafCount I.c) + _
    omega
  have flag : leafCount I.eighth ≤ 2 := by cases I.eighth <;> decide
  have square : 1 ≤ (bitLength (I.b, I.S, I.c) + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨digits.trans (Nat.mul_le_mul (by omega) (by omega)), ?_⟩
  rw [add_mul _ 2]
  omega

end Encodings

/-- PAPER. The same for a module lattice as Theorem A and Theorem B are given it (`ModuleLattice.data`). -/
public theorem bitLength_moduleStrings : ∃ C : ℕ, ∀ (r : ℕ) (G Z : Matrix (Fin r) (Fin r) ℚ),
    bitLength (G, Z) ≤ C * leafCount (G, Z) ∧ leafCount (G, Z) ≤ C * (bitLength (G, Z) + 1) ^ 2 :=
  have ⟨C, strings⟩ := exists_strings fun p : ℕ × ℕ => Matrix (Fin p.2) (Fin p.2) ℚ × Matrix (Fin p.2) (Fin p.2) ℚ
  ⟨C, fun r G Z => strings C le_rfl (0, r) (G, Z)⟩

/-! ## Programs -/

open Matrix Machine Real

/-- A text of marked lines is executed in polynomial time. -/
private theorem exists_text {I : Type} {α β : I → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
    {t : ∀ i, Alg noInterface (β i)} {f : ∀ i, β i} (h : Brisk (.given x) (fun _ => ⊤) t)
    (plain : ∀ i, (t i).Plain (f i)) :
    ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → FPByText s.plain C x t f :=
  h.exists_fp fun i _ out => ((plain i).out ..).1 out

private theorem HermitianLattice.isIsometryOnto_pull {E ι κ : Type} [Field E] [NumberField E] [Fintype ι] [Fintype κ]
    {M : HermitianLattice E ι} {A : Matrix ι κ E} (hA : Function.Injective A.mulVec)
    (onto : ∀ x ∈ M.carrierModule, ∃ y, A *ᵥ y = x) :
    (M.pull A hA).IsIsometryOnto A M := by
  refine ⟨le_antisymm ?_ fun x hx => ?_, fun v x _ => (M.metric.squaredNormAt_pullBack A hA v x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy
  · obtain ⟨y, rfl⟩ := onto x hx
    exact ⟨y, hx, rfl⟩

private theorem IsPseudoBasis.exists_mulVec {E ι κ : Type} [Field E] [NumberField E] [Fintype κ]
    {X : Submodule (NumberField.RingOfIntegers E) (ι → E)} {𝔞} {e : κ → ι → E} (b : IsPseudoBasis X 𝔞 e) {x}
    (hx : x ∈ X) : ∃ y, (of e)ᵀ *ᵥ y = x := by
  have mem : x ∈ Submodule.span E (Set.range e) := b.span_eq.le (Submodule.subset_span hx)
  obtain ⟨y, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 mem
  exact ⟨y, by ext; simp [mulVec, dotProduct, mul_comm]⟩

namespace AppC

/-- Lemma C.1 (c), second assertion. -/
public theorem exists_sublattices : ∃ᵈ (s : Source) (C : ℕ), Sublattices s.plain C := by
  have h := Poly.given (x := fun x : Σ r, Given (r + 1) × Submodule ℤ (Fin (r + 1) → ℤ) => (x.2.1, hnfOf x.2.2))
  have hW := (Poly.rowSpan (Given.poly_G h.fst).enum_of_matrix h.snd).congr fun x => (hnfBasis_spec (P := x.2.2) rfl).2
  obtain ⟨s, C, time⟩ := Poly.exists_fp (f := fun x => (x.2.1.sub x.2.2, x.2.1.quot x.2.2, x.2.1.dual)) <|
    hW.share h.fst.weaken.given_parts
  exact ⟨s, C, time C le_rfl, fun _ _ _ _ _ _ _ _ _ _ h hW =>
    ⟨⟨_, h.sub fun x hx => hW.act_eq.le ⟨x, hx, rfl⟩⟩, h.quot hW, h.dual⟩⟩

private theorem complements {k r : ℕ} {U : LatData (EN k) (Fin r)} {W' W : U.lat.Saturated} (le : W' ≤ W) :
    Complements W' W (pbIdeal W'.span W.1) (pbVec W'.span W.1)
      (gramOn U.T.bilin fun i => orthPart W'.span U.T (pbVec W'.span W.1 i)) := by
  refine ⟨pseudo_sub le, ⟨_, rfl, fun _ => orthPart_spec U.over _⟩, fun [inst : _] => ?_⟩
  obtain rfl : inst = Fintype.ofFinite _ := Subsingleton.elim ..
  obtain ⟨hA, e⟩ := HermitianLattice.lat_quotData U.over le (quotientMatrix_surjective _) (ker_quotientMatrix _)
  refine ⟨HermitianLattice.quotData U.over le, fun _ => rfl, fun _ _ => rfl, _,
    e ▸ HermitianLattice.isIsometryOnto_pull hA ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨w', hw', w'', hw'', rfl⟩ := Submodule.mem_sup.1 ((HermitianLattice.pbCompl_spec le).2.2.ge hw)
  obtain ⟨y, rfl⟩ := (isPseudoBasis_pbCompl (U.lat.fg_of_le W.2.le)).exists_mulVec hw''
  have zero : quotientMatrix W'.span *ᵥ w' = 0 := (ker_quotientMatrix _).ge (Submodule.subset_span hw')
  exact ⟨y, (mulVec_mulVec ..).symm.trans ((mulVec_add _ w' _).trans (zero ▸ zero_add _)).symm⟩

/-- Lemma C.3 (a): the time of the text. -/
public theorem feas_quotientText {Γ : Ctx} {k r : Γ.ι → ℕ} {T : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (EN (k i))}
    {G₀ : ∀ i, Submodule (EN (k i)) (Fin (r i) → EN (k i))} {W : ∀ i, Submodule (ON (k i)) (Fin (r i) → EN (k i))}
    [∀ i, IsFG (W i)] {pace : Pace} (hk : PolyU Γ fun i => 2 ^ k i) (hT : Poly Γ T)
    (hG₀ : Poly Γ G₀) (hW : Poly Γ W) :
    Feas Γ (pace := pace) (fun _ => ⊤) fun i => quotientText (S := noInterface) (T i) (G₀ i) (W i) := by
  have hι := hT.enum_of_matrix
  refine (Feas.pseudoText hk hι .const (W := fun i (_ : Unit) => W i) hG₀ (.fun_const .const hW)).bind ?_
  enter p parts out
  have vectors := parts.snd.app (.const ())
  have components : Poly Γ fun i j => orthPart (G₀ i) (T i) ((p i).2 () j) := .orthPart hk hι hG₀ hT vectors
  exact (Feas.step _ (.gramAt hk hι hι hT components)).bind
    (.pure ((parts.fst.app (.const ())).weaken.mk (vectors.weaken.mk .var)))

/-- Lemma C.3 (a). -/
public theorem exists_pseudoBases : ∃ᵈ (s : Source) (C : ℕ), PseudoBases s.plain C := by
  have input : Poly (.given fun x : Nested => (x.U.2.2, x.l', x.l)) fun x => (x.U.2.2, x.l', x.l) := .given
  have hk := input.fst.lat_degree fun _ => Nat.succ_pos _
  have hT := LatData.poly_T input.fst
  have hι := hT.enum_of_matrix
  have space := (Poly.span_list (.en_one hk) hι input.snd.fst).congr fun x => (x.U.2.2.span_given x.l').symm
  have hW := (Poly.data_given hk hι (.data_mod hk hι input.fst) input.snd.snd).sat_val
  obtain ⟨s, C, runs⟩ := exists_text (feas_quotientText hk hT space hW)
    fun x => (plain_pseudoText ..).bind (.step_bind .pure)
  exact ⟨s, C, _, runs C le_rfl, fun x => complements x.le⟩

private theorem Based.gives (x : Based) : x.q.Gives x.M x.b := ⟨x.indep, x.span, x.gram, x.mul⟩

/-- PAPER. Every lattice with a metric over `E` is an input of Lemma C.3 (b), in any `ℤ`-basis. -/
public theorem exists_based {k n r : ℕ} (U : LatData (EN k) (Fin n)) {b : Fin (r + 1) → Fin n → EN k}
    (indep : LinearIndependent ℤ b) (span : Submodule.span ℤ (Set.range b) = U.lat.carrierModule.restrictScalars ℤ) :
    ∃ x : Based, x.M ≍ U.lat ∧ x.b ≍ b :=
  have gives := ZGiven.gives_ofBasis U.over indep span
  ⟨⟨k, n, r, U.lat, b, _, indep, span, gives.gram, gives.mul⟩, .rfl, .rfl⟩

/-- Lemma C.3 (b). -/
public theorem exists_zBases : ∃ᵈ (s : Source) (C : ℕ), ZBases s.plain C := by
  have input : Poly (.given Based.q) Based.q := .given
  have hk := input.un_of_zgiven (fun x => x.gives.valid) fun _ => Nat.succ_pos _
  obtain ⟨s, C, runs⟩ := exists_text (Feas.share hk fun degree =>
    (Poly.ZFrame.of_poly degree input.weaken fun p => p.1.gives.valid).text fun _ => rfl)
    fun x => x.gives.valid.plain_text rfl
  refine ⟨s, C, ⟨_, runs C le_rfl, fun x => ⟨x.gives.isPseudoBasis, ?_⟩⟩, fun _ _ h => h.bil_eq_sum_inner⟩
  rw [x.gives.lat_encoded rfl]
  exact HermitianLattice.isIsometryOnto_pull _ fun _ => x.gives.isPseudoBasis.exists_mulVec

/-- Lemma C.4 (a). -/
public theorem exists_definiteness : ∃ᵈ (s : Source) (s' : Source) (s'' : Source) (C : ℕ),
    Definiteness s.plain C s'.plain s''.plain := by
  classical
  have one : Poly (.given fun x : Σ k r, Symmetric k r => x.2.2.1) (·.2.2.1) := .given
  have hk := one.matrix_degree fun _ => Nat.succ_pos _
  have hι := one.enum_of_matrix.weaken (α := fun _ => Unit) (P := fun _ _ => True)
  have two : Poly (.given fun x : Σ k r, Symmetric k r × Symmetric k r => (x.2.2.1.1, x.2.2.2.1))
      fun x => (x.2.2.1.1, x.2.2.2.1) := .given
  have time strict :=
    Feas.test_positive (F := fun x (_ : Unit) => x.2.2.1) (S := fun _ => noInterface) (ans := fun _ => ⊤)
    (pace := .brisk) hk .const hι one.weaken strict
  obtain ⟨s, a, definite⟩ := exists_text (time true) fun x =>
    (Test.plain_definite fun _ => x.2.2.2).congr (a' := decide (TotPos x.2.2.1)) (by simp)
  obtain ⟨s', b, semi⟩ := exists_text (time false) fun x =>
    (Test.plain_positive ..).congr (a' := decide (∀ v : Place (EN x.1), (x.2.2.1.map v).PosSemidef))
      (by simp [posSemidef_iff_trMat, Test.minorsPos_iff x.2.2.2])
  obtain ⟨s'', c, le⟩ := exists_text (.test_le (F := fun x (_ : Unit) => x.2.2.1.1) (G := fun x _ => x.2.2.2.1)
    (two.fst.matrix_degree fun _ => Nat.succ_pos _) .const
    two.fst.enum_of_matrix.weaken two.fst.weaken two.snd.weaken) fun x =>
    (Test.plain_le (fun _ => x.2.2.1.2) fun _ => x.2.2.2.2).congr (a' := decide (TotLe x.2.2.1.1 x.2.2.2.1)) (by simp)
  exact ⟨s, s', s'', max a (max b c), fun _ _ _ => ⟨totPos_iff_trMat, posSemidef_iff_trMat⟩,
    definite _ (le_max_left ..), semi _ (le_max_of_le_right (le_max_left ..)),
    le _ (le_max_of_le_right (le_max_right ..))⟩

/-- Lemma C.4 (b). -/
public theorem exists_eigenvalues : ∃ᵈ (s : Source) (C : ℕ), Eigenvalues s.plain C := by
  have hF : Poly (.given fun x : Σ k r, Symmetric k r => x.2.2.1) (·.2.2.1) := .given
  obtain ⟨s, C, time⟩ := exists_text (.tauText (hF.matrix_degree fun _ => Nat.succ_pos _) hF.enum_of_matrix hF)
    fun _ => plain_tauText _
  exact ⟨s, C, time C le_rfl, exists_tau0_bounds.imp fun _ h k r F β => h k _ F.1 β r.succ_pos⟩

/-- Lemma C.4 (c): the time of the comparison. -/
public theorem feas_compareText {Γ : Ctx} {k r : Γ.ι → ℕ} {κ : Γ.ι → Type} [∀ i, Fintype (κ i)] [∀ i, Enumeration (κ i)]
    [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] {U : ∀ i, LatData (EN (k i)) (Fin (r i))}
    {X : ∀ i, κ i → Submodule (ON (k i)) (Fin (r i) → EN (k i))} [∀ i j, IsFG (X i j)] {a : ∀ i, κ i → ℤ} {a₀ : Γ.ι → ℤ}
    {q : Γ.ι → ℚ} {pace : Pace} (hk : PolyU Γ fun i => 2 ^ k i) (hU : Poly Γ U)
    (hX : Poly Γ X) (ha : Poly Γ a) (ha₀ : Poly Γ a₀) (hq : Poly Γ q)
    (small : ∀ i, |a₀ i| ≤ max 2 (r i) ^ 2 ∧ ∀ j, |a i j| ≤ max 2 (r i) ^ 2) :
    Feas Γ (pace := pace) (fun _ => ⊤) fun i => compareText (S := noInterface) (U i).T (X i) (a i) (a₀ i) (q i) := by
  have hT := LatData.poly_T hU
  have bound := hk.bd.mul (((PBd.const 2).max hU.lat_rank.bd).pow 2)
  refine (Feas.test_degrees hk hT.enum_of_matrix ha.enum_of_fun hT hX fun i => (U i).pos).bind ?_
  enter e numbers out
  have left : Poly Γ fun i => ∏ j, e i j ^ a i j := .finset_prod (.const 1) (.finset_univ ha.enum_of_fun)
    ((numbers.weaken.app .var).rat_zpow (ha.weaken.app .var)
      (bound.weaken.of_le fun p => (natAbs_exponents_le (k _).two_pow_pos ((small p.1).2 p.2.1)).1))
  have right := hq.rat_zpow (hk.toPoly.int_natCast.int_mul ha₀).int_neg
    (bound.of_le fun i => (natAbs_exponents_le (k i).two_pow_pos (small i).1).2)
  refine (Feas.step _ (left.mk right)).bind ?_
  enter p powers known
  exact .step _ ((powers.fst.rat_lt powers.snd).decide.mk (powers.fst.rat_le powers.snd).decide)

/-- Lemma C.4 (c): the value of the comparison. -/
public theorem plain_compareText {k r : ℕ} {κ : Type} [Fintype κ] [Enumeration κ] [Enc κ] (U : LatData (EN k) (Fin r))
    {X : κ → Submodule (ON k) (Fin r → EN k)} (hX : ∀ j, (X j).FG) (a : κ → ℤ) (a₀ : ℤ) (x : Logarithm) :
    (compareText U.T X a a₀ x.1.2 : Alg noInterface _).Plain
      (decide (∑ j, a j * U.lat.metric.degree (X j) > a₀ * x.1.1),
        decide (∑ j, a j * U.lat.metric.degree (X j) ≥ a₀ * x.1.1)) :=
  have tests := U.over.compare_degrees hX a a₀ x.2
  (Test.plain_degrees ..).bind <| .step_bind <| Alg.Plain.step.congr <|
    Prod.ext (decide_eq_decide.2 tests.1.symm) (decide_eq_decide.2 tests.2.symm)

private theorem exists_slope : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C →
    FPByText s.plain C (ι := Σ U : Lattice, List U.Vec × Logarithm) (fun x => (x.1.2.2, x.2.1, x.2.2.1.2))
      (fun x => compareText x.1.2.2.T (fun b : Bool => bif b then (x.1.2.2.given x.2.1).1
        else x.1.2.2.lat.carrierModule)
        (bif · then x.1.2.1 + 1 else -1) (x.1.2.1 + 1) x.2.2.1.2) fun x =>
      (decide (x.1.2.2.lat.metric.degree (x.1.2.2.given x.2.1).1 > x.1.2.2.lat.slopeOfLattice + x.2.2.1.1),
        decide (x.1.2.2.lat.metric.degree (x.1.2.2.given x.2.1).1 ≥ x.1.2.2.lat.slopeOfLattice + x.2.2.1.1)) := by
  let I := Σ U : Lattice, List U.Vec × Logarithm
  have input : Poly (.given fun x : I => (x.1.2.2, x.2.1, x.2.2.1.2)) fun x => (x.1.2.2, x.2.1, x.2.2.1.2) := .given
  have hk := input.fst.lat_degree fun _ => Nat.succ_pos _
  have hι := (LatData.poly_T input.fst).enum_of_matrix
  have fg (x : I) (b : Bool) : IsFG (bif b then (x.1.2.2.given x.2.1).1 else x.1.2.2.lat.carrierModule) := by
    cases b
    exacts [⟨x.1.2.2.lat.finitelyGenerated⟩, ⟨(x.1.2.2.given x.2.1).asLattice.finitelyGenerated⟩]
  have rank := input.fst.lat_rank.toPoly.int_natCast
  have both : Poly _ fun x : I => ((x.1.2.2.given x.2.1).1, x.1.2.2.lat.carrierModule) :=
    (Poly.data_mod hk hι input.fst).share fun whole =>
      (Poly.data_given hk.weaken hι.weaken whole input.snd.fst.weaken).sat_val.mk whole
  refine exists_text (feas_compareText hk input.fst
    (both.share fun both => .lam .const (.cond_bool .var both.fst.weaken⁺ both.snd.weaken⁺))
    (.lam .const (.cond_bool .var rank.weaken⁺ (.const (-1)))) rank input.snd.snd fun x => ?_) fun x => ?_
  · have le : |(x.1.2.1 + 1 : ℤ)| ≤ max 2 (x.1.2.1 + 1) ^ 2 := (abs_of_nonneg (by positivity)).trans_le
      (mod_cast (le_max_right ..).trans (Nat.le_self_pow two_ne_zero _))
    refine ⟨le, fun b => ?_⟩
    cases b
    exacts [le_trans (le_trans (by simp) (le_abs_self _)) le, le]
  · have pos : (0 : ℝ) < x.1.2.1 + 1 := by positivity
    have slope : x.1.2.2.lat.slopeOfLattice = x.1.2.2.lat.metric.degree x.1.2.2.lat.carrierModule / (x.1.2.1 + 1) :=
      congrArg (_ / ·) ((congrArg Nat.cast x.1.2.2.lat.rk_fin).trans (Nat.cast_add_one _))
    refine (plain_compareText _ (fun b => (fg x b).fg) _ _ x.2.2).congr ?_
    simp only [slope, (slope_test pos).1, (slope_test pos).2, Fintype.sum_bool, cond, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Int.cast_neg, neg_one_mul, ← sub_eq_add_neg]

private theorem exists_sums : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C →
    FPByText s.plain C (fun z : Inequality => (z.U.2.2, z.a₀, z.x.1.2, z.c))
      (fun z => compareText z.U.2.2.T (fun j => (z.U.2.2.given (z.c.get j).2).1) (fun j => (z.c.get j).1) z.a₀ z.x.1.2)
      fun z => (decide (z.sum > z.a₀ * z.x.1.1), decide (z.sum ≥ z.a₀ * z.x.1.1)) := by
  have input : Poly (.given fun z : Inequality => (z.U.2.2, z.a₀, z.x.1.2, z.c))
      fun z => (z.U.2.2, z.a₀, z.x.1.2, z.c) := .given
  have hk := input.fst.lat_degree fun _ => Nat.succ_pos _
  have hι := (LatData.poly_T input.fst).enum_of_matrix
  have terms := input.snd.snd.snd.list_get
  have modules : Poly _ fun (z : Inequality) j => (z.U.2.2.given (z.c.get j).2).1 :=
    (Poly.data_mod hk hι input.fst).share fun whole => terms.weaken.fun_map (φ := fun z b => (z.1.U.2.2.given b.2).1)
      (Poly.data_given hk.weaken⁺ hι.weaken⁺ whole.weaken Poly.var.snd).sat_val
  refine exists_text (feas_compareText hk input.fst modules (terms.fun_map (φ := fun _ => Prod.fst) Poly.var.fst)
    input.snd.fst input.snd.snd.fst fun z => ?_) fun z => ?_
  · exact z.U.2.2.lat.rk_fin ▸ ⟨z.small.1, fun j => z.small.2 _ (List.get_mem ..)⟩
  · exact (plain_compareText _ (fun _ => IsFG.fg) _ _ z.x).congr (by
      rw [Inequality.sum, ← Fin.sum_univ_fun_getElem]
      rfl)

/-- Lemma C.4 (c). -/
public theorem exists_degrees : ∃ᵈ (s : Source) (s' : Source) (s'' : Source) (C : ℕ),
    Degrees s.plain C s'.plain s''.plain := by
  have input : Poly (.given fun x : Σ U : Lattice, List U.Vec => (x.1.2.2, x.2)) fun x => (x.1.2.2, x.2) := .given
  have hk := input.fst.lat_degree fun _ => Nat.succ_pos _
  have hT := LatData.poly_T input.fst
  have hW := (Poly.data_given hk hT.enum_of_matrix (.data_mod hk hT.enum_of_matrix input.fst) input.snd).sat_val
  obtain ⟨s, a, numbers⟩ := exists_text (.test_degrees hk hT.enum_of_matrix .const
    (X := fun x (_ : Unit) => (x.1.2.2.given x.2).1) hT (.fun_const .const hW) fun x => x.1.2.2.pos)
    fun _ => Test.plain_degrees ..
  obtain ⟨s', b, slope⟩ := exists_slope
  obtain ⟨s'', c, sum⟩ := exists_sums
  exact ⟨s, s', s'', max a (max b c), ⟨_, numbers _ (le_max_left ..), fun x => x.1.2.2.over.exp_deg IsFG.fg⟩,
    slope _ (le_max_of_le_right (le_max_left ..)), sum _ (le_max_of_le_right (le_max_right ..))⟩

private theorem generates {k : ℕ} {ι : Type} [Fintype ι] [Enumeration ι] {X : Submodule (ON k) (ι → EN k)} (hX : X.FG) :
    Generates (.ofFn (zb X)) (· ∈ X) := fun x => by
  simpa [List.mem_ofFn, ← Set.range.eq_1] using (SetLike.ext_iff.1 (span_int_zb hX) x)

private theorem plain_moduleText (U : Lattice) : (moduleText (S := noInterface) U).Plain (.ofFn U.2.2.lat.sharpBasis,
    .ofFn (zb (dualModule U.2.2.lat.carrierModule)),
    .ofFn (zb (dualModule (tensorSpan U.2.2.lat.carrierModule U.2.2.lat.carrierModule))),
    .ofFn (zb U.2.2.lat.symForms)) := by
  refine .step_bind (.step_bind (.step_bind (Alg.Plain.step.congr ?_)))
  rw [← U.2.2.sharpMod_lat, ← dualModule_directSumOfIdeals U.2.2.ne, ← U.2.2.forms_lat]
  rfl

/-- The modules are formed from the recorded ideals. -/
private theorem brisk_moduleText :
    Brisk (.given fun U : Lattice => U.2.2) (fun _ => ⊤) (moduleText (S := noInterface)) := by
  have hU : Poly (.given fun U : Lattice => U.2.2) fun U => U.2.2 := .given
  have hk := hU.lat_degree fun _ => Nat.succ_pos _
  have hι := (LatData.poly_T hU).enum_of_matrix
  have pairs := hι.prod hι
  have products (U : Lattice) (p : _ × _) : (U.2.2.ideal p.1 * U.2.2.ideal p.2)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (U.2.2.ne _) (U.2.2.ne _))
  have codifferent := NumberFields.poly_codifferent (Poly.en_one hk)
  refine .share codifferent ?_
  keep codifferent
  keep sharps := Poly.sharp_mul_ideal hk hι hU (.sharp hk)
  keep inverses := Poly.inv_ideal hk hι hU codifferent
  keep entries := Poly.inv_mul_ideal hk hι hU codifferent
  have forms := Poly.idealPi hk pairs entries fun _ => products _
  refine .share forms ?_
  keep forms
  have sharp := Poly.zb (.idealPi hk hι sharps fun _ _ => mul_ne_zero sharp_ne_zero (LatData.ne _ _))
  have dual := Poly.zb (.idealPi hk hι inverses fun _ _ => inv_ne_zero (LatData.ne _ _))
  have symmetric := Poly.zb (.inf_symmetric hk hι forms)
  exact .step _ (sharp.ofFn_fun.mk (dual.ofFn_fun.mk ((Poly.zb forms).ofFn_fun.mk symmetric.ofFn_fun)))

/-- Lemma C.6 (a). -/
public theorem exists_integrality : ∃ᵈ (s : Source) (s₁ : Source) (s₂ : Source) (s₃ : Source) (C : ℕ),
    Integrality s.plain C s₁.plain s₂.plain s₃.plain := by
  classical
  have pair := Poly.given (x := fun x : Σ U : Lattice, U.Vec => (x.1.2.2, x.2))
  have test := Poly.data_mem_dual (pair.fst.lat_degree fun _ => Nat.succ_pos _) pair.snd.enum_of_fun pair.fst pair.snd
  have entries (x : Σ U : Lattice, U.Vec) :
      x.2 ∈ dualModule x.1.2.2.lat.carrierModule ↔ ∀ i, x.2 i ∈ (x.1.2.2.ideal i)⁻¹ :=
    x.1.2.2.mem_dualMod_iff.trans (by simp)
  obtain ⟨s, a, functional⟩ := exists_text (.step [103, 6, 2] (test.congr_iff entries).decide)
    fun x => Alg.Plain.step.congr (a' := decide (x.2 ∈ dualModule x.1.2.2.lat.carrierModule))
      (decide_eq_decide.2 (entries x).symm)
  have forms : Poly (.given fun x : Σ U : Lattice, U.Form => (x.1.2.2, x.2)) fun x => (x.1.2.2, x.2) := .given
  obtain ⟨s₁, b, form⟩ := exists_text (.test_valued (U := fun x (_ : Unit) => x.1.2.2) (F := fun x _ => x.2)
    (forms.fst.lat_degree fun _ => Nat.succ_pos _) .const forms.snd.enum_of_matrix.weaken forms.snd.weaken
    forms.fst.weaken) fun x => (Test.plain_valued ..).congr (a' := decide (x.1.2.2.lat.HasIntegralValues x.2)) (by simp)
  obtain ⟨s₂, c, generators⟩ := exists_text brisk_moduleText plain_moduleText
  have values : Poly (.given fun x : Σ U : Lattice, Fin (zrk (sharpMod U.2.2.lat.carrierModule)) → ℤ => (x.1.2.2, x.2))
      fun x => (x.1.2.2, x.2) := .given
  have degree := values.fst.lat_degree fun _ => Nat.succ_pos _
  have index := (LatData.poly_T values.fst).enum_of_matrix
  obtain ⟨s₃, d, dual⟩ := exists_text
    (.test_functional degree index (.data_sharp degree index values.fst (.sharp degree)) values.snd)
    fun _ => Test.plain_functional ..
  refine ⟨s, s₁, s₂, s₃, a + b + c + d, functional _ (by omega), form _ (by omega),
    ⟨_, generators _ (by omega), fun U => ?_⟩, dual _ (by omega), fun U y z values χ => ?_⟩
  · have forms := (U.2.2.lat.tensor U.2.2.lat).dual.finitelyGenerated
    exact ⟨U.2.2.lat.isZBasis_sharpBasis.indep.restrict_scalars' ℤ, generates (fg_sharpMod U.2.2.lat.finitelyGenerated),
      generates U.2.2.lat.dual.finitelyGenerated,
      fun F => (generates forms F).trans (HermitianLattice.oValued_iff_mem_dualMod (F := of F.curry)).symm,
      fun F => (generates (X := U.2.2.lat.symForms) ((U.2.2.lat.tensor U.2.2.lat).dual.fg_of_le inf_le_left) F).trans
        (HermitianLattice.mem_symForms (F := of F.curry))⟩
  · obtain rfl : U.2.2.lat.homValues y = z := funext fun j => values j _
    exact U.2.2.lat.eq_ofCoords_iff y

end AppC

end QL

/-! ## Lemma C.8 on the machine -/

namespace QL.AppC

open Matrix Shape Weyl

section
variable {k δ : ℕ} (U : LatData (EN k) (Fin δ)) {ν : Shape δ} (A : Tab ν)

/-- The value of the text. -/
private noncomputable def weylData : WeylData k ν :=
  ((Enumeration.list, U.weyl ν), gam ν ℚ, fun j Q => vec ν j Q.1, of fun j j' => vec ν j ⬝ᵥ vec ν j', yM ν ℚ A)

private theorem items_eq : (of fun j j' => flagVal ν 1 (gam ν ℚ j) (gam ν ℚ j'),
    (fun j => wordVal ν.len (gam ν ℚ j) A) ᵥ* (flagY ν)⁻¹) = (of fun j j' => vec ν j ⬝ᵥ vec ν j', yM ν ℚ A) := by
  have row : (fun j => wordVal ν.len (gam ν ℚ j) A) = yM ν ℚ A ᵥ* flagY ν :=
    funext fun j => (congrFun (yM_mulVec_ssVal _) A).symm
  refine Prod.ext ?_ ?_
  · simp only [flagVal, ← factor_eq_det, ← form_eq_prod, wordMat_one, one_mulVec, Weyl.vec]
  · rw [row, vecMul_inv_cancel _ ((isUnit_iff_isUnit_det _).1 (isUnit_flagY ν))]

private theorem plain_weylDataText : (weylDataText U ν A : Alg noInterface _).Plain (weylData U A) :=
  plain_basisText.bind <| (plain_weylText U).bind <| .step_bind <|
    Alg.Plain.pure.congr (congrArg _ (congrArg _ (congrArg _ (items_eq A))))

private theorem isWeylData (h : ν ≠ 0) : IsWeylData U ν A (weylData U A) (vec ν) := by
  obtain ⟨matrices, basis⟩ := gam_spec h
  refine ⟨rfl, fun j => ?_, basis, fun _ _ => rfl, fun _ _ => rfl, fun x hx => ?_⟩
  · obtain ⟨⟨lower, entries⟩, value⟩ := matrices j
    have cast : (gam ν ℤ j).map Int.cast = gam ν ℚ j := gam_map ν (Int.castRingHom ℚ) j
    rw [show (weylData U A).2.1 j = _ from cast.symm]
    refine ⟨⟨fun i => by simp [lower.1 i], fun i i' lt => by simp [lower.2 i i' lt]⟩, fun a b => ?_, value⟩
    lift gam ν ℤ j a b to ℕ using (entries a b).1 with n hn
    exact ⟨n, by simpa [← hn] using (entries a b).2, by simp [← hn]⟩
  · exact (congrFun (yMat_mulVec_coord hx) A).symm

end

private theorem brisk_weylDataText {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))}
    {ν : ∀ i, Shape (δ i)} {A : ∀ i, Tab (ν i)} (hk : PolyU Γ fun i => 2 ^ k i) (hU : Poly Γ U) (h : Flags Γ ν)
    (hA : Poly Γ A) : Brisk Γ (fun _ => ⊤) fun i => weylDataText (S := noInterface) (U i) (ν i) (A i) := by
  kept F := Computed.basisText .unit h.unit
  have flagged := h.readOne F.fst
  kept L := Computed.weylText .unit flagged.weaken hk h.fin hU
  have row := flagged.yM_row (K := fun _ => ℚ) (.const 1) hA
  have columns := Poly.transpose flagged.enum (F.snd.app (.const ()))
  exact (Feas.step _ ((flagged.vecGram.mk row).congr fun _ => (items_eq _).symm)).bind (.pure
    ((Poly.mk flagged.enum.weaken (L.app (.const ())).weaken).mk (flagged.γ.weaken.mk (columns.weaken.mk .var))))

/-- Lemma C.8, with (a) and (b): one program for all `N`, `δ`, `U` and `ν`. -/
public theorem exists_weylLattices : ∃ᵈ (s : Tape.Source) (C : ℕ), WeylLattices s.det C := by
  let I := Σ x : GivenShape, Tab x.ν
  let n (p : I) := (work p.1.ν).size
  have pos (p : I) := rank_pos p.1.ne
  have two (p : I) : 2 ≤ bits p.1.U := (p.1.U.le_bits (pos p)).2.2
  have input : Poly (.untold n fun p : I => (p.1.U, p.1.ν, p.2)) fun p => (p.1.U, p.1.ν, p.2) := .untold
  have flags := Flags.ofShape input.snd.fst (PBd.untold.of_le fun p => (Nat.lt_size_self _).le)
  obtain ⟨s, c, run⟩ := (brisk_weylDataText (input.fst.lat_degree pos) input.fst flags input.snd.snd).exists_expTime
  let Γ := Ctx.scaled (fun p : I => work p.1.ν) (fun p => p.1.U) fun p => (p.1.ν, p.2)
  have hU : Poly Γ fun p => p.1.U := (Ctx.Has.scaled fun _ => work_pos _).poly
  have hw : PBd Γ fun p => work p.1.ν := .scale fun p => two_pos.trans_le (two p)
  have hl : PBd Γ fun p => p.1.ν.cols := hw.of_le fun _ => cols_le_work _
  obtain ⟨_, hA, le⟩ := Small.tableau (hU.lat_rank.bd.mul hU.lat_rank.bd) hl
  have size : PBd Γ fun p => leafCount (p.1.U, p.1.ν, p.2) :=
    hU.leafCount.add ((hU.lat_rank.bd.leafCount_shape hl).add (hA.of_le fun p => le p p.2 trivial))
  have product := (((PBd.const 2).mul hw).add (.const 1)).mul (((PBd.const 2).mul size).add (.const 2))
  obtain ⟨d, short⟩ := product.exists_le_pow
    fun p => (two p).trans (Nat.le_mul_of_pos_left _ (work_pos _))
  refine ⟨s, 2 * d * c, fun k δ U ν A β columns given => ?_⟩
  intro within
  have ne := cols_pos.1 columns
  have hβ : bits U ≤ β := (le_max_right ..).trans given
  let p : I := ⟨⟨⟨k, δ, U⟩, ν, ne⟩, A⟩
  have bound {X : ℕ} (hX : work ν ≤ X ^ 2) : within ((X * β) ^ (2 * d * c)) := by
    have steps : 2 ^ (c * n p) * (bitSize (U, ν, A) + 2) ^ c ≤ (X * β) ^ (2 * d * c) := by
      have scale : 2 ^ n p ≤ 2 * work ν + 1 := Nat.two_pow_size_le _
      have length : bitSize (U, ν, A) ≤ 2 * leafCount (U, ν, A) := length_bitsOf_le _
      calc _ = (2 ^ n p * (bitSize (U, ν, A) + 2)) ^ c := by rw [mul_pow, ← pow_mul, mul_comm c]
        _ ≤ ((work ν * bits U) ^ d) ^ c := Nat.pow_le_pow_left (le_trans (by gcongr) (short p)) c
        _ ≤ ((X ^ 2 * β ^ 2) ^ d) ^ c := by gcongr; exact hβ.trans (Nat.le_self_pow two_ne_zero _)
        _ = _ := by rw [← mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
    exact ((run p).2 c le_rfl _ fun _ out => ⟨_, ((plain_weylDataText U A).out ..).1 out ▸ isWeylData U A ne⟩).mono
      (Nat.cast_le.2 steps) (Nat.cast_le.2 steps) fun _ => id
  refine ⟨(run p).1, bound ((work_le_pow le_rfl columns).trans (Nat.le_self_pow two_ne_zero _)),
    fun g m h0 hg hm e => bound ?_⟩
  rw [HermitianLattice.rk_eq_card, ← dimV_eq_card, e]
  exact work_smul_ω_le h0 hg hm

end QL.AppC
