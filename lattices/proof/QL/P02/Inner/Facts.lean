/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Facts
public import QL.Close.Short.FP
import QL.Close.Short.ToPoly
import QL.P02.Cut.Poly
import QL.P02.Prelim
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Rat.Plane

/-! # Paper 2, Facts 2.1 and A.1 (b), Lemma 2.2, and paper 3, Fact 1.1, Lemma 1.2: the trusted forms -/

public section

namespace QL.P02

open InnerProductSpace (gramSchmidt)
open Euclid End Matrix Machine Real ProbabilityTheory

/-! ## Fact 2.1 and Lemma 2.2 -/

section
variable {n : ℕ} {B : List (QVec n)} {t : QVec n}

/-- The coefficients of `t - y` along the Gram-Schmidt vectors. -/
private noncomputable def offsets (B : List (QVec n)) (t y : QVec n) (i : Fin B.length) : ℚ :=
  coords B (t - y) i - gsCenter (gramL B) (coords B (t - y)) i

/-- P02 Fact 2.1 (d): the numbers `x_i` that are computed. -/
private theorem Indep.offsets_nearest (h : Indep B) (ht : toSpace t ∈ spanL B) :
    toSpace (nearest B t) ∈ latL B ∧ (∀ i, offsets B t (nearest B t) i ∈ Set.Ico (-(1 / 2)) (1 / 2)) ∧
      toSpace t = toSpace (nearest B t) + ∑ i, (offsets B t (nearest B t) i : ℝ) • gramSchmidt ℝ (fam B) i := by
  obtain ⟨mem, x, range, sum⟩ := h.isNearest (mem_spanQ.2 ht)
  have diff : t - nearest B t ∈ listSpan ℚ B := sub_mem (mem_spanQ.2 ht) (spanZ_le_spanQ (mem_spanZ.2 mem))
  have same (i) : (offsets B t (nearest B t) i : ℝ) = x i := by
    have inner := sum_inner_gramSchmidtVector h (fun j => coords B (t - nearest B t) j) i
    have center : gsCenter (matR (gramL B)) (fun j => coords B (t - nearest B t) j) i = (_ : ℚ) :=
      gsCenter_map (Rat.castHom ℝ) (gramL B) (coords B (t - nearest B t)) i
    rw [← vecR_vecMul, h.coords_vecMul diff, map_sub toSpace, gram_fam, center, sum, add_sub_cancel_left,
      real_inner_comm,
      inner_sum_gramSchmidtVector _ _ (Finset.mem_univ _), mul_comm] at inner
    rw [offsets, Rat.cast_sub]
    exact (mul_left_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (InnerProductSpace.gramSchmidt_ne_zero i h))) inner).symm
  refine ⟨mem, fun i => ?_, by simpa only [same] using sum⟩
  obtain ⟨lo, hi⟩ := same i ▸ range i
  exact ⟨(Rat.cast_le (K := ℝ)).1 (by simpa using lo), (Rat.cast_lt (K := ℝ)).1 (by simpa using hi)⟩

end

/-- P02 Fact 2.1 (d): the running time, with the numbers `x_i`. The coefficients `μ_ji` and the inverse of the basis are
computed once. -/
private theorem brisk_babai {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, List (QVec (n i))} {t : ∀ i, QVec (n i)}
    (hn : PolyU Γ n) (hB : Poly Γ B) (ht : Poly Γ t) (h : ∀ i, Indep (B i)) : Brisk Γ (fun _ => ⊤) fun i =>
      (nearestText (B i) (t i)).bind fun y => .step [2, 1, 4, 1] (y, offsets (B i) (t i) (nearest (B i) (t i))) := by
  have ne i := gsSq_ne_zero (h i).posDef
  refine .share (poly_gramL hB) ?_
  keep gram
  refine .share (gram.gsMu_fun ne) ?_
  keep μ
  have members := PolyEnum.fin hB.un_length
  refine .share (.matrix_mul (.const 1) (.fin hn) gram.matrix_inv (poly_rowsOf hB)) ?_
  keep inverse
  refine .share (a := fun i => -coords (B i) (t i))
    (((Poly.mulVec (.const 1) inverse ht).congr fun _ => (mulVec_mulVec ..).symm).pi_neg Poly.var.ring_neg) ?_
  keep target
  have plane :
      Brisk Γ (fun _ => (⊤ : AllowedAnswers noInterface)) fun i => planeText (gramL (B i)) (-coords (B i) (t i)) :=
    feas_planeText_of_gsMu gram ne target μ
  keep point : Poly Γ fun i => nearest (B i) (t i) := .bind plane (.step _ (by poly)), fun _ _ => out_nearestText.1
  refine .step _ (point.mk (.share (a := fun i => coords (B i) (t i - nearest (B i) (t i)))
    ((Poly.mulVec (.const 1) inverse (ht.pi_sub point (by poly))).congr fun _ => (mulVec_mulVec ..).symm) ?_))
  keep coeff
  exact .lam members ((coeff.weaken.app .var).rat_sub (.gsCenter_of_column gram.weaken
    (fun p => ne p.1) coeff.weaken ((μ.weaken.weaken.matrix_app .var).app Poly.var.weaken)))

/-- A basis with further data. -/
private structure With (α : ℕ → Type) (ok : ∀ n, List (QVec n) → α n → Prop) : Type where
  n : ℕ
  B : List (QVec n)
  a : α n
  indep : Indep B
  ok : ok n B a

private theorem lll_runs : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C →
    FPByText s.plain C (fun x : With (fun _ => Unit) ⊤ => (UnaryNumber.mk x.n, x.B)) (fun x => lllList x.B) fun x =>
      lll x.B :=
  have input := Poly.given (x := fun x : With (fun _ => Unit) ⊤ => (UnaryNumber.mk x.n, x.B))
  (brisk_lllList input.fst input.snd (·.indep)).exists_fp fun _ => sure_lllList

private abbrev Full : Type :=
  With (List <| QVec ·) fun _ B U => Indep U ∧ U.length = B.length ∧ ∀ u ∈ U, u ∈ listSpan ℤ B

private theorem span_runs : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C →
    FPBy s.plain C (fun x : Full => (UnaryNumber.mk x.n, x.B, x.a)) fun x => basisFrom x.B x.a :=
  have input := Poly.given (x := fun x : Full => (UnaryNumber.mk x.n, x.B, x.a))
  (poly_basisFrom input.fst input.snd.fst input.snd.snd (·.indep) (·.ok.1) (·.ok.2.1) (·.ok.2.2)).exists_fp

private theorem sub_runs : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C →
    FPBy s.plain C (fun x : With (List <| QVec ·) ⊤ => (UnaryNumber.mk x.n, x.B, x.a)) fun x => adapted x.B x.a :=
  have input := Poly.given (x := fun x : With (List <| QVec ·) ⊤ => (UnaryNumber.mk x.n, x.B, x.a))
  (poly_adapted input.fst input.snd.fst input.snd.snd).exists_fp

private theorem babai_runs : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C →
    FPByText s.plain C (fun x : With QVec ⊤ => (UnaryNumber.mk x.n, x.B, x.a))
      (fun x => (nearestText x.B x.a).bind fun y => .step [2, 1, 4, 1] (y, offsets x.B x.a (nearest x.B x.a)))
      fun x => (nearest x.B x.a, offsets x.B x.a (nearest x.B x.a)) := by
  have input := Poly.given (x := fun x : With QVec ⊤ => (UnaryNumber.mk x.n, x.B, x.a))
  exact (brisk_babai input.fst input.snd.fst input.snd.snd (·.indep)).exists_fp fun _ =>
    .bind (P := (· = nearest _ _)) (fun _ => out_nearestText.1) fun _ e => .step (by rw [e])

/-- Fact 2.1 (a) to (d), with the programs as data. -/
theorem exists_basisAlgorithms : ∃ᵈ (s : Fin 4 → Source) (C : ℕ), BasisAlgorithms (fun i => (s i).plain) C := by
  obtain ⟨s₀, c₀, lll⟩ := lll_runs
  obtain ⟨s₁, c₁, span⟩ := span_runs
  obtain ⟨s₂, c₂, sub⟩ := sub_runs
  obtain ⟨s₃, c₃, babai⟩ := babai_runs
  let C := max (max c₀ c₁) (max c₂ c₃)
  replace lll := lll C (by omega)
  replace span := span C (by omega)
  replace sub := sub C (by omega)
  replace babai := babai C (by omega)
  refine ⟨![s₀, s₁, s₂, s₃], C, fun i => ?_, fun n B h => ?_, fun n B U h hU len mem => ?_,
    ⟨inferInstance, fun n B G h => ?_⟩, fun n B t h ht =>
      ⟨_, babai.2 ⟨n, B, t, h, trivial⟩, babai.1.2 ⟨n, B, t, h, trivial⟩, h.offsets_nearest ht⟩⟩
  · fin_cases i
    exacts [lll.1.1, span.1, sub.1, babai.1.1]
  · obtain ⟨indep, same, -, reduced, le⟩ := h.lll
    exact ⟨lll.2 ⟨n, B, (), h, trivial⟩, lll.1.2 ⟨n, B, (), h, trivial⟩, ⟨indep, same⟩, reduced, le⟩
  · have mem' u hu := mem_spanZ.2 (mem u hu)
    obtain ⟨indep, same, -, le, -⟩ := h.basisFrom hU len mem'
    exact ⟨span.2 ⟨n, B, U, h, hU, len, mem'⟩, ⟨indep, same⟩, fun i j e => ⟨le i j e, norm_gramSchmidtVector_le ..⟩⟩
  · obtain ⟨indep, same, head⟩ := adapted_spec h G
    exact ⟨sub.2 ⟨n, B, G, h, trivial⟩, ⟨indep, same⟩, (indep.take _).1, head⟩

/-- Lemma 2.2, with the program as data. -/
theorem exists_liftsQuotient : ∃ᵈ (s : Source) (C : ℕ), LiftsQuotient s.plain C := by
  have input := Poly.given (x := fun x : BasesOfPair => (UnaryNumber.mk x.n, x.B, x.B₁))
  have time := brisk_quotientText input.fst input.snd.fst input.snd.snd (·.indep) (·.indep₁) (·.primitive)
  have out (x : BasesOfPair) := (exists_out_quotientText (B := x.B) (B₁ := x.B₁)).choose_spec
  obtain ⟨s, C, executes⟩ := time.exists_fp fun x _ o => o.unique (out x)
  exact ⟨s, C, _, _, _, executes C le_rfl, fun x => sure_quotientText x.indep x.indep₁ x.primitive _ (out x)⟩

/-! ## Fact A.1 (b) -/

section
variable {ι α : Type} [Enc α] {y : ι → ℝ} {x : ι → α} {n : ι → ℕ}

private theorem exists_computesReals (h : PolyR (.given fun i => (unary (n i), x i)) y) :
    ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → ComputesReals s.plain C y x n := by
  obtain ⟨_, approx⟩ := h
  have input := Poly.given (x := fun p : ι × ℕ => (unary (n p.1), unary p.2, x p.1))
  obtain ⟨s, C₀, computes⟩ := ((approx.le (φ := fun p : ι × ℕ => p.1)
    (Poly.le_given (input.fst.mk input.snd.snd))).at (.of_unary input.snd.fst)).exists_fp
  exact ⟨s, C₀, fun C le => ⟨_, computes C le⟩⟩

private theorem End.ComputesReals.polyR {V C} (h : ComputesReals V C y x) {Γ : Ctx} {φ : Γ.ι → ι}
    (hx : Poly Γ fun j => x (φ j)) : PolyR Γ fun j => y (φ j) :=
  have ⟨method, computes⟩ := h
  have input : Poly Γ.prec fun p => (unary 0, unary p.2.1.n, x (φ p.1)) :=
    (Poly.unary (.un_const 0)).mk ((Poly.unary polyU_prec).mk hx.weaken)
  have approx : Poly Γ.prec fun p => QL.app (y (φ p.1)) p.2.1.n :=
    computes.poly.le (φ := fun p : Γ.prec.ι => (φ p.1, p.2.1.n)) input.le_given
  ⟨fun j => method (φ j), approx⟩

/-- The data that are given beside the bound. -/
private theorem poly_data : Poly (.given fun i => (unary (n i), x i)) x :=
  (Poly.given (x := fun i => (unary (n i), x i))).snd

private theorem bounded (le : ∀ i, |y i| ≤ n i) : PBdR (.given fun i => (unary (n i), x i)) y :=
  ⟨_, (PolyU.of_unary (Poly.given (x := fun i => (unary (n i), x i))).fst).bd, le⟩

end

/-- The first sentence and the examples in the second, with the programs as data. -/
theorem exists_rationalArguments :
    ∃ᵈ (s : Fin 8 → Source) (C : ℕ), RationalArguments (fun i => (s i).plain) C := by
  have number {n : ℚ → ℕ} := PolyA.ratCast (poly_data (n := n) (x := id))
  have member := PolyA.ratCast ((poly_data (n := 0) (x := fun x : ℚ => [x])).list_getD (.const 0) (.const 0))
  obtain ⟨s₀, c₀, pi⟩ := exists_computesReals (x := id (α := Unit)) (n := 0) (.of_app PolyA.pi)
  obtain ⟨s₁, c₁, exp⟩ := exists_computesReals (n := (⌈|·|⌉₊))
    (PolyR.exp (.of_app number) (bounded fun x => mod_cast Nat.le_ceil |x|))
  obtain ⟨s₂, c₂, cos⟩ := exists_computesReals (n := 0) (.of_app (PolyA.cos number))
  obtain ⟨s₃, c₃, log⟩ := exists_computesReals (x := id) (n := 0) (.of_app (PolyA.logRat poly_data))
  obtain ⟨s₄, c₄, sqrt⟩ := exists_computesReals (n := 0) ⟨_, PolyA.sqrt number⟩
  obtain ⟨s₅, c₅, normal⟩ := exists_computesReals (x := id) (n := 0) (Draw.polyR_cdf_gaussianReal (.ratCast poly_data))
  obtain ⟨s₆, c₆, piMul⟩ := exists_computesReals (.of_app (PolyA.pi.mul member))
  obtain ⟨s₇, c₇, rootMul⟩ := exists_computesReals (.of_app ((PolyA.ofNat 2).mul_pi.sqrt.mul member))
  let C := max (max (max c₀ c₁) (max c₂ c₃)) (max (max c₄ c₅) (max c₆ c₇))
  exact ⟨![s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇], C, pi C (by omega), exp C (by omega), cos C (by omega), log C (by omega),
    sqrt C (by omega), normal C (by omega), piMul C (by omega), rootMul C (by omega)⟩

/-- The second sentence, with the programs as data, for the program `V` that approximates the arguments. -/
theorem exists_realArguments (V : Crypto.Prog Empty Empty) (C : ℕ) (ι : Type) (x : ι → ℝ) (d : ι → List ℚ) (n : ι → ℕ)
    (h : ComputesReals V C x d) (le : ∀ i, |x i| ≤ n i) : ∃ᵈ (s : Fin 3 → Source) (c : ℕ),
      ComputesReals (s 0).plain c (fun i => exp (x i)) d n ∧ ComputesReals (s 1).plain c (fun i => cos (x i)) d ∧
        ComputesReals (s 2).plain c (fun i => cdf (gaussianReal 0 1) (x i)) d := by
  obtain ⟨s₀, c₀, exp⟩ := exists_computesReals (PolyR.exp (h.polyR poly_data) (bounded le))
  obtain ⟨s₁, c₁, cos⟩ := exists_computesReals (n := 0) (PolyR.cos (h.polyR poly_data))
  obtain ⟨s₂, c₂, normal⟩ := exists_computesReals (n := 0) (Draw.polyR_cdf_gaussianReal (h.polyR poly_data))
  exact ⟨![s₀, s₁, s₂], max c₀ (max c₁ c₂), exp _ (by omega), cos _ (by omega), normal _ (by omega)⟩

end QL.P02
