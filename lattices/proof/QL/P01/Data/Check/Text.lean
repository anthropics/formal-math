/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Data.Check.Plain
import QL.P01.Data.Poly.Form
import QL.Data.Matrix.Definite
import QL.P01.Data.PseudoText
import QL.Poly.Tactic.Reuse.Keep
public import QL.P01.Data.Input.Degree
public import QL.Data.Real.Basic
public import QL.Run.Short.Basic
public import QLStatement.P01.Three.Apps
public import QL.Text.Alg.Course.Plain
public import QLStatement.P01.Text.Three.Tests
public import QL.P01.Data.RankTwoEnc
import QL.P01.Data.Poly.Relative
public import QLStatement.Base.Math.ListSpan

/-! # The exact tests take polynomial time (Lemma C.4; Lemma C.6 (a)) -/

public section

namespace QL

open Matrix Module Alg RankTwo

/-- The module of an input is `𝓞²`, whatever the metric is. -/
private theorem cut_standard {E : Type} [Field E] [NumberField E] (q : Query E) (W : Submodule E (Fin 2 → E)) :
    (standard E).lat.intersection W = q.lat.intersection W := by
  unfold standard Query.lat plane LatData.lat LatData.free HermitianLattice.free HermitianLattice.ofIdeals
    HermitianLattice.intersection
  rfl

theorem Poly.lastLe {Γ : Ctx} {P : Γ.ι → List (ℕ × ℚ)} {g : Γ.ι → ℕ} (hP : Poly Γ P) (hg : Poly Γ g) :
    Poly Γ fun i => lastLe (P i) (g i) :=
  ((hP.list_filter (var.fst.nat_le hg.weaken).decide).list_argmax (var.fst.fst.nat_lt var.snd.fst)).option_getD
    (const _)

theorem Poly.firstGt {Γ : Ctx} {P : Γ.ι → List (ℕ × ℚ)} {g : Γ.ι → ℕ} (hP : Poly Γ P) (hg : Poly Γ g) :
    Poly Γ fun i => firstGt (P i) (g i) :=
  ((hP.list_filter (hg.weaken.nat_lt var.fst).decide).list_argmin (var.fst.fst.nat_lt var.snd.fst)).option_getD
    (const _)

/-- `Feas.bind_share` for a text without calls and loops. -/
theorem Feas.plain_bind {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α β : Γ.ι → Type} [∀ i, Enc (α i)]
    [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} {t : ∀ i, Alg (S i) (α i)} {a : ∀ i, α i}
    {k : ∀ i, α i → Alg (S i) (β i)} (h : Feas Γ (pace := pace) ans t) (plain : ∀ i, (t i).Plain (a i))
    (rest : ∀ {P}, Poly (Γ.ext α P) (fun p => a p.1) →
      Feas (Γ.ext α P) (pace := pace) (fun p => ans p.1) fun p => k p.1 (a p.1)) :
    Feas Γ (pace := pace) ans fun i => (t i).bind (k i) :=
  h.bind_share (fun i _ out => ((plain i).out ..).1 out) rest

/-- Proof of 24.1 (a): the exponents `a_i` are differences of ranks, so `|a_i| ≤ δ`; `n` stands for `δ`. -/
private theorem Poly.isCorner {Γ : Ctx} {P : Γ.ι → List (ℕ × ℚ)} {w : Γ.ι → ℕ × ℚ} {n : Γ.ι → ℕ} (hP : Poly Γ P)
    (hw : Poly Γ w) (hn : PolyU Γ n) (le : ∀ i, ∀ x ∈ P i, x.1 ≤ n i) (le' : ∀ i, (w i).1 ≤ n i) :
    Poly Γ fun i => Test.IsCorner (P i) (w i) := by
  refine (hP.list_forall (by poly)).and' (hP.list_forall (hP.weaken.list_forall ?_))
  let Δ := (Γ.ext (fun _ => ℕ × ℚ) fun i x => x ∈ P i).ext (fun _ => ℕ × ℚ) fun p y => y ∈ P p.1
  have power {r : Δ.ι → ℚ} {a b : Δ.ι → ℕ} (hr : Poly Δ r) (ha : Poly Δ a) (hb : Poly Δ b)
      (small : ∀ p, a p ≤ n p.1.1) :
      Poly Δ fun p => r p ^ (a p - b p) :=
    hr.rat_pow (.of_le (ha.nat_sub hb) hn.weaken.weaken fun p => (Nat.sub_le ..).trans (small p))
  have left : Poly Δ fun p => p.1.2.1 := Poly.var.weaken
  have right : Poly Δ fun p => p.2.1 := .var
  have middle : Poly Δ fun p => w p.1.1 := hw.weaken.weaken
  exact (left.fst.nat_lt middle.fst).imp' ((middle.fst.nat_lt right.fst).imp'
    ((power middle.snd right.fst left.fst fun p => le _ _ p.2.2).rat_lt
      ((power left.snd right.fst middle.fst fun p => le _ _ p.2.2).rat_mul
        (power right.snd middle.fst left.fst fun _ => le' _))))

theorem Ctx.Le.overExt {Γ : Ctx} {α κ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (κ i)] {P} :
    ((Γ.ext α P).all fun p => κ p.1).Le (Γ.all κ) fun p => ⟨p.1.1, p.2⟩ := Ctx.Le.refl.ext.ext.cut .var fun _ => trivial

private theorem Poly.var_member {Γ : Ctx} {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)]
    [∀ i, Enc.Injective (κ i)] {β : ∀ i, κ i → Type} [∀ i a, Enc (β i a)] {P} :
    Poly ((Γ.ext (fun i => ∀ a, β i a) P).all fun p => κ p.1) fun p => p.1.2.1 p.2.1 :=
  .app (f := fun p : ((Γ.ext (fun i => ∀ a, β i a) P).all fun p => κ p.1).ι => p.1.2.1) Poly.var.weaken .var

open Classical in
/-- The lines of the test of definiteness after the first one. -/
private theorem Feas.rational {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)]
    [∀ i, Enc.Injective (κ i)] {ι : ∀ i, κ i → Type} [∀ i a, Fintype (ι i a)] [∀ i a, DecidableEq (ι i a)]
    [∀ i a, Enumeration (ι i a)] [∀ i a, Enc (ι i a)] [∀ i a, Enc.Injective (ι i a)]
    {Q : ∀ i a, Matrix (ι i a) (ι i a) ℚ} (hκ : PolyEnum Γ κ) (hι : PolyEnum (Γ.all κ) fun p => ι p.1 p.2.1)
    (hQ : Poly Γ Q) (strict : Bool) :
    Feas Γ (pace := pace) ans fun i => (Alg.step [103, 4, 1, 2] fun a => indepRows ℚ (Q i a).row).bind fun I =>
      (Alg.step [103, 4, 1, 3] fun a =>
        List.ofFn (Test.minors ((Q i a).submatrix (fun j : I a => j.1) fun j : I a => j.1))).bind fun d =>
        Alg.step [103, 4, 1, 4]
          (decide (∀ a, (∀ x ∈ d a, 0 < x) ∧ (strict → LinearMap.ker (Q i a).mulVecLin = ⊥))) := by
  have form : Poly (Γ.all κ) fun p => Q p.1 p.2.1 := hQ.weaken.app .var
  have kernel := (Poly.ker_mulVecLin (.const 1) hι form).eq (.sub_bot (.const 1) hι)
  refine (step _ (.lam hκ (.indepRows (.const 1) form.rows))).bind (.bind (step _ (.lam hκ.weaken ?_))
    (step _ (Poly.forall_enum hκ.weaken.weaken ?_).decide))
  · let Δ := (Γ.ext (fun i => ∀ a, Finset (ι i a)) fun i =>
      (Alg.step [103, 4, 1, 2] fun a => indepRows ℚ (Q i a).row).Out (ans i)).all fun p => κ p.1
    have rows : Poly Δ fun p => p.1.2.1 p.2.1 := .var_member
    have chosen : PolyEnum Δ fun p => p.1.2.1 p.2.1 := .subtype (PolyT.le hι .overExt) (.finset_mem .var rows.weaken)
    exact (Poly.minors (Poly.submatrix_inj chosen chosen (PolyT.le form .overExt) Poly.var.val Poly.var.val
      (fun _ => Subtype.val_injective) fun _ => Subtype.val_injective)).ofFn_fun
  · exact (Poly.var_member.list_forall ((Poly.const 0).rat_lt .var)).and'
      ((Poly.const _).imp' (PolyT.le (PolyT.le kernel .overExt) .overExt))

/-- Lemma C.4 (c), first assertion: the number `exp(-2N deg X)` from the pseudo-basis of `X`. -/
private theorem Poly.expDeg_of {Γ : Ctx} {k : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
    {X : ∀ i, Submodule (ON (k i)) (ι i → EN (k i))} [∀ i, IsFG (X i)] {T : ∀ i, Matrix (ι i) (ι i) (EN (k i))}
    (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ ι) (hT : Poly Γ T) (hX : Poly Γ X) (pos : ∀ i, TotPos (T i))
    (ideals : Poly Γ fun i => QL.pbIdeal ⊥ (X i)) (vectors : Poly Γ fun i => QL.pbVec ⊥ (X i)) :
    Poly Γ fun i => expDeg (T i) (X i) := by
  have index := enum_pbIdx hk hι ideals
  have bot := sub_bot (en_one hk) hι
  have product := ideal_prod hk (pbIdeals_of hk hι bot hX index ideals)
  have gram := pbGram hk hι bot hX hT index vectors
  have computed := ((NumberFields.poly_absNorm (Poly.en_one hk) product).rat_pow (const (UnaryNumber.mk 2))).rat_mul
    (TableAlg.poly_norm (det (en_one hk) gram))
  have rank : PBd Γ fun i => Fintype.card (Fin (zrk (X i))) := (PBd.zrk hk hι).of_le fun _ => (Fintype.card_fin _).le
  have power : PBd Γ fun i => QL.moduleRank (X i) * (2 ^ k i - 1) :=
    (hι.card_bd.mul hk.bd).of_le fun i => Nat.mul_le_mul (moduleRank_le_card _) (Nat.sub_le ..)
  have det i := HtOn.mono (S' := (· = (QL.trGram (T i) (QL.zb (X i))).det)) (ht_trGram (T i) (htOn_zb (X i))).det
    fun _ e => ⟨(), (), e⟩
  have scale i : HtOn (QL.moduleRank (X i) * (2 ^ k i - 1)) (· = ((2 : ℚ) ^ (QL.moduleRank (X i) * (2 ^ k i - 1)))⁻¹) :=
    .of_tame (M := 1) (.of_mul_eq (z := 1) (by positivity) (by simp)) (by positivity) le_rfl Nat.one_le_two_pow
  refine resize_htOn (const 1) (by poly) (fun i => ((det i).mul (scale i)).mono fun _ e => ⟨_, _, rfl, rfl, ?_⟩)
    computed
  exact e.trans ((Metric.over_ofE _ (pos i)).expDeg_eq IsFG.fg)

namespace Feas

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}
  {k : Γ.ι → ℕ} (hk : PolyU Γ fun i => 2 ^ k i)
include hk

section
variable {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)] {ι : ∀ i, κ i → Type}
  [∀ i a, Fintype (ι i a)] [∀ i a, DecidableEq (ι i a)] [∀ i a, Enumeration (ι i a)] [∀ i a, Enc (ι i a)]
  [∀ i a, Enc.Injective (ι i a)] {F G : ∀ i a, Matrix (ι i a) (ι i a) (EN (k i))} (hκ : PolyEnum Γ κ)
  (hι : PolyEnum (Γ.all κ) fun p => ι p.1 p.2.1) (hF : Poly (Γ.all κ) fun p => F p.1 p.2.1)
include hκ hι hF

/-- Lemma C.4 (a): definite and semidefinite forms. -/
theorem test_positive (strict : Bool) : Feas Γ (pace := pace) ans fun i => Test.positive strict (F i) :=
  have pairs := hι.prod (.fin hk.weaken)
  (step _ (.lam hκ (.trMat hk.weaken hι hF))).bind
    (rational (Γ := Γ.ext _ _) (ι := fun p a => ι p.1 a × Fin (2 ^ k p.1)) hκ.weaken (PolyT.le pairs .overExt) .var
      strict)

variable (hG : Poly (Γ.all κ) fun p => G p.1 p.2.1)
include hG

/-- Lemma C.4 (a): whether `F ≤ G`. -/
theorem test_le : Feas Γ (pace := pace) ans fun i => Test.le (F i) (G i) :=
  test_positive hk hκ hι (hG.matrix_sub hF) false

/-- Lemma C.4 (a), twice: whether `±F ≤ G`. -/
theorem test_absLe : Feas Γ (pace := pace) ans fun i => Test.absLe (F i) (G i) := by
  have lower : Poly Γ F := .lam hκ hF
  have upper : Poly Γ G := .lam hκ hG
  replace hF := (Poly.app (f := fun p : (Γ.all κ).ι => F p.1) lower.weaken .var).resize hF.leafCount
  replace hG := (Poly.app (f := fun p : (Γ.all κ).ι => G p.1) upper.weaken .var).resize hG.leafCount
  exact (test_le hk hκ hι hF hG).bind (.bind (test_le hk.weaken hκ.weaken (PolyT.le hι .overExt)
    (PolyT.le hF.matrix_neg .overExt) (PolyT.le hG .overExt)) (.pure (by poly)))

omit hG [∀ i, Enc.Injective (κ i)] in
/-- Lemma C.6 (a): whether forms are `𝓞`-valued. -/
theorem test_valued {U : ∀ i a, LatData (EN (k i)) (ι i a)} (hU : Poly (Γ.all κ) fun p => U p.1 p.2.1) :
    Feas Γ (pace := pace) ans fun i => Test.valued (U i) (F i) := by
  classical
  have test : Poly Γ fun i => ∀ a, (U i a).lat.HasIntegralValues (F i a) := by
    have dual := Poly.codifferent hk
    exact .forall_enum hκ (.data_oValued_of hk.weaken hι hU dual.weaken hF)
  exact step _ (test.congr_iff fun _ => forall_congr' fun _ => LatData.oValued_iff _).decide

end

variable {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
  [∀ i, Enc.Injective (ι i)] (hι : PolyEnum Γ ι)
include hι

/-- Lemma C.4 (b): the number `τ₀`. -/
@[poly] theorem tauText {T : ∀ i, Matrix (ι i) (ι i) (EN (k i))} (hT : Poly Γ T) :
    Feas Γ (pace := pace) ans fun i => tauText (T i) := by
  keep form := Poly.trMat hk hι hT
  keep least := Poly.eigenBound hk hι hT form
  exact step _ least.halfPow

/-- The least integer `b ≥ 1` that makes a form `𝓞`-valued. -/
@[poly] theorem test_scale {U : ∀ i, LatData (EN (k i)) (ι i)} {G : ∀ i, Matrix (ι i) (ι i) (EN (k i))}
    (hU : Poly Γ U) (hG : Poly Γ G) : Feas Γ (pace := pace) ans fun i => Test.scale (U i) (G i) := by
  have basis := Poly.data_zBasis hk hι hU
  refine .share basis ?_
  keep basis
  have index := Poly.enum_zBasis hk hι hU
  keep values := Poly.gramAt hk hι index hG basis
  exact step _ (.commonDen hk index values)

@[poly] theorem test_absLe₁ {F G : ∀ i, Matrix (ι i) (ι i) (EN (k i))} (hF : Poly Γ F) (hG : Poly Γ G) :
    Feas Γ (pace := pace) ans fun i => Test.absLe₁ (F i) (G i) :=
  test_absLe hk .const hι.weaken hF.weaken hG.weaken

/-- Lemma C.6 (a): the data by which `χ` is read from `y = tr ∘ χ`. -/
theorem test_reader {M : ∀ i, HermitianLattice (EN (k i)) (ι i)}
    (short : PBd Γ fun i => leafCount (sharpMod (M i).carrierModule)) (basis : Poly Γ fun i => (M i).sharpBasis) :
    Feas Γ (pace := pace) ans fun i => Test.readerText (M i).sharpBasis := by
  keep action := Poly.sharpAction hk hι basis short
  keep inverse := Poly.sharpInverse hk hι basis
  exact .pure (action.mk inverse)

/-- Lemma C.6 (a): `χ` from `y = tr ∘ χ` and these data. -/
theorem test_functionalOn {M : ∀ i, HermitianLattice (EN (k i)) (ι i)} [∀ i, (M i).Full]
    (short : PBd Γ fun i => leafCount (M i).sharpBasis) (data : Poly Γ fun i => Test.reader (M i).sharpBasis)
    {y : ∀ i, Fin (zrk (sharpMod (M i).carrierModule)) → ℤ} (hy : Poly Γ y) :
    Feas Γ (pace := pace) ans fun i => Test.functionalOn (Test.reader (M i).sharpBasis) (y i) := by
  have index : PolyEnum Γ fun i => Fin (zrk (sharpMod (M i).carrierModule)) :=
    .fin (hy.enum_of_fun.un.resize_small (.un (PBd.zrk (X := fun i => sharpMod (M i).carrierModule) hk hι))
      fun _ => le_rfl)
  keep integers := Poly.sharpValues hk hy index data.fst
  keep values := Poly.traceDual hk index integers
  exact step _ (.ofCoords_of_values hk hι hy short data.snd values)

/-- Lemma C.6 (a): `χ` from `y = tr ∘ χ`. -/
theorem test_functional {M : ∀ i, HermitianLattice (EN (k i)) (ι i)} [∀ i, (M i).Full]
    (hS : Poly Γ fun i => sharpMod (M i).carrierModule) {y : ∀ i, Fin (zrk (sharpMod (M i).carrierModule)) → ℤ}
    (hy : Poly Γ y) :
    Feas Γ (pace := pace) ans fun i => Test.functional (M i) (y i) := by
  keep basis : Poly Γ fun i => (M i).sharpBasis := .zb hS
  refine (test_reader hk hι hS.leafCount basis).plain_bind (fun _ => Test.plain_readerText _) ?_
  keep data
  exact test_functionalOn hk hι basis.leafCount data hy

/-- Lemma C.4 (c), first assertion, for a family of submodules. -/
theorem test_degrees {κ : Γ.ι → Type} [∀ i, Enumeration (κ i)] [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]
    (hκ : PolyEnum Γ κ) {T : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {X : ∀ i, κ i → Submodule (ON (k i)) (ι i → EN (k i))}
    [∀ i a, IsFG (X i a)] (hT : Poly Γ T) (hX : Poly Γ X) (pos : ∀ i, TotPos (T i)) :
    Feas Γ (pace := pace) ans fun i => Test.degrees (T i) (X i) := by
  refine (pseudoText hk hι hκ (.sub_bot (.en_one hk) hι) hX).plain_bind (fun _ => plain_pseudoText ..) ?_
  keep parts
  have numbers : Poly Γ fun i a => expDeg (T i) (X i a) := .lam hκ (.expDeg_of hk.weaken hι.weaken hT.weaken
    (hX.weaken.app .var) (fun _ => pos _) (parts.fst.weaken.app .var) (parts.snd.weaken.app .var))
  exact step _ (numbers.congr fun _ => funext fun _ => normDet_pb.symm)

/-- Lemma C.4 (c), for the points of a list of submodules. -/
theorem test_vertices {U : ∀ i, LatData (EN (k i)) (ι i)} {l : ∀ i, List (List (ι i → EN (k i)))}
    (hU : Poly Γ U) (hl : Poly Γ l) : Feas Γ (pace := pace) ans fun i => Test.vertices (U i) (l i) := by
  classical
  have whole := Poly.data_mod hk hι hU
  refine .share whole ?_
  keep whole
  have index : PolyEnum Γ fun i => Fin (l i).length := .fin hl.un_length
  have formed : Poly (Γ.all fun i => Fin (l i).length) fun p => listSpan (EN (k p.1)) ((l p.1).get p.2.1) :=
    .span_list (.en_one hk.weaken) hι.weaken (hl.weaken.list_get_apply .var)
  have spans : Poly Γ fun i a => listSpan (EN (k i)) ((l i).get a) := .lam index formed
  refine .share spans ?_
  keep spans
  have member := (spans.weaken.app .var).resize formed.leafCount
  have cuts : Poly Γ fun i a => (U i).lat.intersection (listSpan (EN (k i)) ((l i).get a)) :=
    .lam index (.mod_inf_subspace hk.weaken whole.weaken member)
  have ranks : Poly Γ fun i a => finrank (EN (k i)) (listSpan (EN (k i)) ((l i).get a)) :=
    .lam index (Poly.un_finrank (.en_one hk.weaken) member).toPoly
  refine (test_degrees hk hι index (LatData.poly_T hU) cuts fun _ => LatData.pos _).bind ?_
  enter r hr numbers
  have rank_le i {x} (hx : x ∈ List.ofFn fun a => (finrank (EN (k i)) (listSpan (EN (k i)) ((l i).get a)), r i a)) :
      x.1 ≤ Enumeration.card (ι i) := by
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    simpa [Enumeration.card_eq] using (listSpan (EN (k i)) ((l i).get a)).finrank_le
  refine step _ ((ranks.fun_map₂ (φ := fun _ => Prod.mk) hr .var).ofFn_fun.share fun points =>
    (hl.weaken.list_zip points).list_filter (Poly.decide ?_))
  exact .isCorner points.weaken Poly.var.snd hι.enumCard.weaken.weaken (fun _ _ => rank_le _)
    fun p => rank_le _ (List.of_mem_zip p.2.2).2

section
variable {T : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {X : ∀ i, Submodule (ON (k i)) (ι i → EN (k i))} [∀ i, IsFG (X i)]
  {x : Γ.ι → ℚ} (hT : Poly Γ T) (hX : Poly Γ X) (pos : ∀ i, TotPos (T i)) (hx : Poly Γ x)
include hT hX pos hx

/-- Lemma C.4 (c), for one submodule. -/
theorem test_degGt {n : Γ.ι → ℕ} (hn : PolyU Γ n) :
    Feas Γ (pace := pace) ans fun i => Test.degGt (T i) (X i) (n i) (x i) := by
  refine (test_degrees hk hι .const (X := fun i (_ : Unit) => X i) hT (.fun_const .const hX) pos).bind ?_
  enter r hr number
  exact step _ (((hr.app (.const ())).rat_mul (hx.rat_pow (hn.un_mul hk))).rat_lt (.const 1)).decide

/-- Lemma C.4 (c), for one submodule, with `≥`. -/
theorem test_degGe : Feas Γ (pace := pace) ans fun i => Test.degGe (T i) (X i) (x i) := by
  refine (test_degrees hk hι .const (X := fun i (_ : Unit) => X i) hT (.fun_const .const hX) pos).bind ?_
  enter r hr number
  exact step _ (((hr.app (.const ())).rat_mul (hx.rat_pow hk)).rat_le (.const 1)).decide

end

omit hι in
/-- Convention 17.8: the test of a line, from the vectors of its HNF basis and its span. -/
theorem test_line {q : ∀ i, Query (EN (k i))} {a₀ : Γ.ι → ℚ} {Y : ∀ i, (standard (EN (k i))).Sub} (hq : Poly Γ q)
    (rows : Poly Γ fun i => (standard (EN (k i))).rows ((standard _).written (Y i)))
    (space : Poly Γ fun i => (Y i).span) :
    Feas Γ (pace := pace) ans fun i => Test.correct (q i) (a₀ i) (.inr (Y i)) := by
  classical
  have one := Poly.en_one hk
  have cut : Poly Γ fun i => (q i).lat.intersection (Y i).span :=
    (Poly.sub_cut_of hk .const rows).congr fun i => cut_standard (q i) _
  exact (test_degGt hk .const (LatData.poly_T (Query.poly_data hq)) cut (fun i => totPos_gram (q i).r_pos _)
    (Query.poly_x hq) (.const _)).bind (by poly)

omit hι in
/-- Convention 17.8: the test of a form. -/
theorem test_form {q : ∀ i, Query (EN (k i))} {a₀ : Γ.ι → ℚ} {H : ∀ i, Matrix (Fin 2) (Fin 2) (EN (k i))}
    (hq : Poly Γ q) (ha₀ : Poly Γ a₀) (hH : Poly Γ H) :
    Feas Γ (pace := pace) ans fun i => Test.correct (q i) (a₀ i) (.inl (H i)) := by
  classical
  have data := Query.poly_data hq
  have gram : Poly Γ fun i => (q i).gram := LatData.poly_T data
  have x := Query.poly_x hq
  have one := Poly.en_one hk
  keep symm := hH.isSymm.decide
  refine ite symm.eq_true ?_ (by poly)
  enter symmetric
  have definite := test_positive (ans := ans) (pace := pace) (F := fun i (_ : Unit) => H i) hk .const .const
    hH.weaken true
  have valued := test_valued (ans := ans) (pace := pace) (F := fun i (_ : Unit) => H i)
    (U := fun i _ => (q i).data) hk .const .const hH.weaken data.weaken
  have between := test_le (ans := ans) (pace := pace) (F := fun i => ![((1 / 3 : ℚ) : EN (k i)) • (q i).gram, H i])
    (G := fun i => ![H i, ((a₀ i * (q i).x : ℚ) : EN (k i)) • (q i).gram]) hk .const .const (by poly) (by poly)
  exact definite.bind <| valued.weaken.bind <| between.weaken.weaken.bind (by poly)

end Feas

/-! ## The values of the tests -/

variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι : Γ.ι → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ ι)
include hk hι

/-- The number `exp(-2N deg X)` is the value of the text of C.4 (c). -/
@[poly] theorem Poly.expDeg {X : ∀ i, Submodule (ON (k i)) (ι i → EN (k i))} [∀ i, IsFG (X i)]
    {T : ∀ i, Matrix (ι i) (ι i) (EN (k i))} (hT : Poly Γ T) (hX : Poly Γ X) (pos : ∀ i, TotPos (T i)) :
    Poly Γ fun i => expDeg (T i) (X i) :=
  have value : Poly Γ fun i (_ : Unit) => QL.expDeg (T i) (X i) :=
    of_plain (.test_degrees hk hι .const (X := fun i (_ : Unit) => X i) hT (.fun_const .const hX) pos)
      fun i => Test.plain_degrees (T i) fun _ : Unit => X i
  value.app (const ())

attribute [poly_side] LatData.pos

end QL
