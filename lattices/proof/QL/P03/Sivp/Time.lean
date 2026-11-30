/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Texts.BriskCosts
import QL.P03.Peel.Time
public import QL.P03.Sivp.Induction
import QL.P03.Transfer.Spans
import QL.Data.Sizes.Rules
public import QL.Data.Sizes.Unary
import QL.P02.Cut.Poly
import QL.P03.Sivp.Hsvp
import QL.P03.Peel.Peeling
import QL.Num.Logs.Basic

/-! # Paper 3, Theorem 18.6: the running time -/

public section

namespace QL.P03

open P02 Euclid Real Matrix
open QL.Common (askAns)

variable {Γ : Ctx} {n : Γ.ι → ℕ}

/-! ## The numbers of Algorithm 18.2 -/

section
variable {k : Γ.ι → ℕ} {g g' : Γ.ι → ℚ} {Θ : ∀ i, List (QVec (n i))}
  (hg : Poly Γ g) (hg' : Poly Γ g') (one_le : ∀ i, 1 ≤ g i) (one_le' : ∀ i, 1 ≤ g' i)

include hg hg' one_le one_le'

@[poly] private theorem rad_astar : PolyRad Γ fun i => 2 ^ astar (g i) (g' i) := by poly [astar, two_rpow_astar]

@[poly] private theorem poly_le_astar (hn : PolyU Γ n) : Poly Γ fun i => n i ≤ astar (g i) (g' i) := by
  have powers : Poly Γ fun i => (2 : ℝ) ^ n i ≤ 2 ^ astar (g i) (g' i) := PolyRad.le (by poly) (by poly)
  refine powers.congr_iff fun i => ?_
  rw [← rpow_natCast, rpow_le_rpow_left_iff one_lt_two]

private theorem polyU_rounds (hn : PolyU Γ n) : PolyU Γ fun i => rounds (n i) (g i) (g' i) := by
  have ratio : PolyRad Γ fun i => 2 ^ n i / 2 ^ astar (g i) (g' i) := by poly
  have bound : PBd Γ fun i => rounds (n i) (g i) (g' i) :=
    hn.bd.of_le fun i => (rounds_le (mod_cast one_le i) (mod_cast one_le' i)).1
  refine .of_bd ((ratio.clog (.const 2)).int_toNat.congr fun i => ?_) bound
  have log_ratio : logb 2 (2 ^ n i / 2 ^ astar (g i) (g' i)) = n i - astar (g i) (g' i) := by logs
  rw [← ceil_logb_natCast (by positivity), Nat.cast_ofNat, log_ratio, P03.rounds, Int.ceil_toNat]
  exact eq_of_forall_ge_iff fun c => by simp [Nat.ceil_le]

private derive_poly gZero

private theorem poly_levelT (root : PolyRad Γ fun i => normalizedDet (latL (Θ i))) (hk : PolyU Γ k) :
    Poly Γ fun i => levelT (g i) (g' i) (Θ i) (k i) := by
  have power : PolyRad Γ fun i => 2 ^ astar (g i) (g' i) * 2 ^ k i / g i / 2 ^ ((1001 : ℕ) / (1000 : ℕ) : ℝ) := by poly
  exact Poly.leading ((power.congr fun i => by logs [one_le i]).mul root) (.un_const 8)

end

/-! ## The oracle for `HSVP^±` -/

section
variable {g g' c : Γ.ι → ℚ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}

/-- Whether a vector is a solution of `HSVP^±` can be decided by comparing rational numbers. -/
private theorem poly_isHsvpPm {Θ : ∀ i, List (QVec (n i))} {p : ∀ i, Bool × QVec (n i)} (kept : BasisAtHand Γ Θ)
    (det : Poly Γ fun i => detSq (Θ i)) (hc : Poly Γ c) (hp : Poly Γ p) :
    Poly Γ fun i => IsHsvpPm (c i) (latL (Θ i)) (p i) := by
  have root := rad_nd_of kept.basis kept.indep det
  have in_lattice := Poly.zmem hp.snd kept.lattice fun _ => fg_listSpan _
  have in_dual := kept.mem_dual hp.snd
  have primal : Poly Γ fun i =>
      (p i).2 ∈ listSpan ℤ (Θ i) ∧ (p i).2 ≠ 0 ∧ ‖toSpace (p i).2‖ ≤ c i * normalizedDet (latL (Θ i)) := by poly
  have dual : Poly Γ fun i => toSpace (p i).2 ∈ dual (latL (Θ i)) ∧ (p i).2 ≠ 0 ∧
      ‖toSpace (p i).2‖ ≤ c i / normalizedDet (latL (Θ i)) := by poly
  refine ((hp.fst.eq_true.and' primal).or (hp.fst.eq_true.not.and' dual)).congr fun i => ?_
  rcases p i with ⟨_ | _, v⟩ <;> simp [IsHsvpPm, side, mem_spanZ]

/-- The inputs on which Algorithm 18.2 is run. -/
structure HermiteIn {n : ℕ} (g g' : ℚ) (Θ : List (QVec n)) : Prop where
  rank : 1 ≤ n
  len : Θ.length = n
  g : 1 ≤ g
  g' : 1 ≤ g'
  indep : Indep Θ

/-- The basis `C` is as in the round `m` of Algorithm 18.2. -/
abbrev InRound {n : ℕ} (g g' : ℚ) (Θ C : List (QVec n)) (m : ℕ) : Prop :=
  Fits Θ C (astar g g' + logb 2 (normalizedDet (latL Θ)) + m)

variable {Θ : ∀ i, List (QVec (n i))} {R : ∀ i, List (QVec (n i)) → ℚ → Alg (S i) (Option (TransOut (n i)))}
  {P : ∀ i, List (QVec (n i)) → ℕ → Alg (S i) (Option (List (QVec (n i))))}
  (kept : BasisAtHand Γ Θ) (det : Poly Γ fun i => detSq (Θ i)) (hg : Poly Γ g) (hg' : Poly Γ g')
  (h : ∀ i, HermiteIn (g i) (g' i) (Θ i))
  (hP : Brisk (Γ.ext (fun i => List (QVec (n i)) × ℕ) fun i p => p.2 ≤ n i ∧ InRound (g i) (g' i) (Θ i) p.1 p.2)
    (fun p => ans p.1) fun p => P p.1 p.2.1.1 p.2.1.2)
  (hR : Brisk (Γ.ext (fun i => List (QVec (n i)) × ℚ) fun _ p => Indep p.1) (fun p => ans p.1)
    fun p => R p.1 p.2.1.1 p.2.1.2)
  (indep : ∀ i m C, InRound (g i) (g' i) (Θ i) C m → (P i C m).Sure (ans i) fun o => ∀ B ∈ o, Indep B)
include kept det hg hg' h hP hR indep

private theorem brisk_descent (hK : PolyU Γ fun i => rounds (n i) (g i) (g' i)) (reduced : Poly Γ fun i => lll (Θ i))
    (fits : ∀ i, InRound (g i) (g' i) (Θ i) (lll (Θ i)) (rounds (n i) (g i) (g' i))) :
    Brisk Γ ans fun i => descent (R i) (slack * g i : ℚ) (g' i) (2 * n i) (P i) (levelT (g i) (g' i) (Θ i)) (Θ i)
      (lll (Θ i)) (rounds (n i) (g i) (g' i)) := by
  have one_le (i) : 1 ≤ g i := (h i).g
  have one_le' (i) : 1 ≤ g' i := (h i).g'
  have basis (i) : Indep (Θ i) := (h i).indep
  have hn := kept.dim
  have rounds_le (i) : rounds (n i) (g i) (g' i) ≤ n i := (rounds_le (mod_cast one_le i) (mod_cast one_le' i)).1
  refine kept.descent (Q := fun _ _ => Indep) reduced (by poly) (.ratCast hg') (by poly) hK ?_ ?_ ?_ fits
    (fun i m hm _ => ?_) fun i m _ _ => indep i m
  · refine poly_levelT hg.weaken hg'.weaken (fun _ => one_le _) (fun _ => one_le' _)
      (rad_nd_of kept.basis basis det).weaken ?_
    exact .of_bd .var (hK.bd.weaken.of_le fun ⟨_, _, _, le⟩ => le)
  · exact hP.le (Ctx.Le.refl.ext.cut .var fun ⟨_, _, _, le, round⟩ => ⟨le.trans (rounds_le _), round⟩)
  · exact hR.le (Ctx.Le.refl.ext.cut .var fun ⟨_, _, _, _, _, basis, _⟩ => basis)
  · rw [add_sub_assoc, two_rpow_add_logb (basis i).isLat.nd_pos, ← add_sub_assoc]
    exact (levels_levelT (one_le i) (one_le' i) (basis i)).high m hm

private theorem brisk_hermite : Brisk Γ ans fun i => hermite (R i) (g i) (g' i) (slack * g i) (g' i) (2 * n i) (P i)
    (levelT (g i) (g' i) (Θ i)) (Θ i) := by
  have one_le (i) : 1 ≤ g i := (h i).g
  have one_le' (i) : 1 ≤ g' i := (h i).g'
  have basis (i) : Indep (Θ i) := (h i).indep
  have hn := kept.dim
  have count : PolyU Γ fun i => rounds (n i) (g i) (g' i) := polyU_rounds hg hg' one_le one_le' hn
  have count_bd := count.bd
  keep number := count.toPoly
  have hK : PolyU Γ fun i => rounds (n i) (g i) (g' i) := .of_bd number count_bd
  keep reduced := (brisk_lllList_of hn kept.basis basis kept.gram).compute, fun _ => .compute sure_lllList
  keep reduced
  have reduced_indep (i) : Indep (lll (Θ i)) := (basis i).lll.1
  have test : Poly Γ fun i => 2 ^ astar (g i) (g' i) * 2 ^ rounds (n i) (g i) (g' i) * normalizedDet (latL (Θ i)) <
      maxGramSchmidtNorm (fam (lll (Θ i))) := by
    have top := poly_gsMaxSq reduced reduced_indep
    have left := rad_nd_of kept.basis basis det
    have right : PolyRad Γ fun i => maxGramSchmidtNorm (fam (lll (Θ i))) :=
      .of_sq top (fun _ => maxGramSchmidtNorm_nonneg _) fun i => (reduced_indep i).gsMaxSq_eq.symm
    poly
  have long := Poly.decide (test.congr_iff fun i => by rw [← rpow_natCast, ← rpow_add two_pos])
  keep long
  refine .ite long.eq_true (.pure .none) (.ite (by poly) (.pure (by poly)) ?_)
  refine brisk_descent (kept.le Ctx.Le.refl.sub.sub) det.weaken⁺ hg.weaken⁺ hg'.weaken⁺
    (fun _ => h _) (by poly) (by poly) (fun _ => indep _) hK.weaken⁺ reduced.weaken⁺ fun ⟨⟨i, short⟩, _⟩ => ?_
  obtain ⟨lll_indep, lll_spans, -⟩ := (basis i).lll
  exact ⟨⟨lll_indep, lll_spans⟩,
    (by simpa using short : _ ≤ _).trans_eq (two_rpow_add_logb (basis i).isLat.nd_pos ..).symm⟩

end

/-! ## The parameters and the direct methods -/

attribute [fields] encSivpPar

/-- The parameters and the numbers that depend on them only are at hand, for the steps up to `k`. -/
structure Told (Γ : Ctx) (p : Γ.ι → SivpPar) (k : ℕ) : Prop where
  par : Poly Γ p
  levels : Poly Γ fun i => (p i).levels k
  width : Poly Γ fun i => (p i).W
  factor : Poly Γ fun i => gZero (p i).g (p i).g'
  least : Poly Γ fun i => rstar (p i).nb

section
variable {p : Γ.ι → SivpPar} {k : ℕ}

namespace Told

local_rules [le] Told

private theorem pred (told : Told Γ p (k + 1)) : Told Γ p k := { told with levels := told.levels.list_tail }

private theorem ranks (told : Told Γ p (k + 1)) : Poly Γ fun i => ((p i).top k, (p i).rbar k) :=
  (told.levels.list_getD (.const 0) (.const (0, 0)) :)

end Told

private theorem poly_parG (hnb : PolyU Γ fun i => (p i).nb) : Poly Γ fun i => (p i).G₂ := by
  have omega : Poly Γ fun i => omegaAbove (p i).nb (5 * (p i).nb) := poly_omegaAbove hnb (by poly)
  poly [SivpPar.G₂]

variable (hp : Poly Γ p)
include hp

private theorem poly_parY (hG : Poly Γ fun i => (p i).G₂) : Poly Γ fun i => (p i).y₀ := by
  have height : PolyA Γ fun i => app (logb 2 (p i).g + logb 2 (p i).G₂ / 2 + 1.01) := by poly
  exact .option_elim (SivpPar.poly_A hp) (by poly) (Poly.var.rat_natCast.rat_div (poly_appUp height.weaken (by poly)))

private theorem poly_levels (y₀ : Poly Γ fun i => (p i).y₀) (y₁ : Poly Γ fun i => (p i).y₁) :
    Poly Γ fun i => (p i).levels k := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    have ξ : Poly Γ fun i => app _ (h := SivpReals.xi k) (⌈(p i).y₁⌉₊.size + 1) := poly_xiApp (by poly) (by poly)
    have rbar : Poly Γ fun i => (p i).rbar k := by poly [SivpPar.rbar]
    exact .cons (.mk (by poly [SivpPar.top]) rbar) ih

/-- The algorithm computes from `⌊A⌋` and rational approximations of `H₀` and `ξ_i` a rational number in
`[y₀ - 2, y₀]` and integers in `[ξ_i y₁ - 2, ξ_i y₁]`. -/
private theorem poly_numbers (least : Poly Γ fun i => rstar (p i).nb) (ok : ∀ i, (p i).Ok) :
    Poly Γ fun i => ((p i).levels k, (p i).W, gZero (p i).g (p i).g') := by
  have hG := poly_parG (SivpPar.polyU_nb hp)
  have y₀ := poly_parY hp hG
  have y₁ : Poly Γ fun i => (p i).y₁ := by poly [SivpPar.y₁]
  have factor := gZero.poly (SivpPar.poly_g hp) (SivpPar.poly_g' hp) (fun i => (ok i).g) fun i => (ok i).g'
  exact (poly_levels hp y₀ y₁).mk (.mk (by poly [SivpPar.W]) factor)

end

private theorem brisk_orDirect {p : Γ.ι → SivpPar} {B : ∀ i, RatMatrix (n i) (n i)} {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {k : ℕ}
    {t : ∀ i, Alg (S i) (Option (Fin (n i) → QVec (n i)))} (hp : Poly Γ p) (hn : PolyU Γ n) (hB : Poly Γ B)
    (h : ∀ i, Treated (p i) k (B i))
    (ht : Brisk (Γ.sub fun i => Large (p i) k (B i)) (fun x => ans x.1) fun x => t x.1) :
    Brisk Γ ans fun i => orDirect (p i) (B i) (t i) := by
  unfold orDirect
  refine .ite (by poly) (.step _ (.some ?_)) (.ite ?_ (.bind ?_ (by poly)) ?_)
  · exact Common.Mic08.poly_exactSMP (by poly) (by poly)
      ((PBd.const (2 ^ cOne)).of_le fun i => Nat.pow_le_pow_right two_pos i.2.le) (by poly) fun _ => (h _).basis
  · poly
  · exact (brisk_lllList (by poly) (by poly) fun _ => indep_cols.2 (h _).basis).compute
  · exact ht.le (Ctx.Le.refl.sub.sub.toSub fun ⟨⟨_, large⟩, lt⟩ => ⟨h _, not_lt.1 large, not_le.1 lt⟩)

/-! ## The steps of the induction -/

/-- The answers of the algorithm `ℛ`, as far as they are read. -/
abbrev SivpPar.ans (p : SivpPar) : AllowedAnswers TransAsk := askAns (transBd p.g p.g')

/-- The rank `n` is treated for the first time in the step `k + 1`. -/
structure NewRank (p : SivpPar) (k : ℕ) {n : ℕ} (B : RatMatrix n n) : Prop extends Large p (k + 1) B where
  lt : p.top k < n

/-- The parameters with their numbers and the basis are the only input; their sizes count separately. -/
abbrev treated (k : ℕ) : Ctx := ((Ctx.of (Σ r, RatMatrix r r)).cons (SivpPar × List (ℕ × ℕ) × ℚ × ℚ × ℕ)).sub fun q =>
  q.1.2 = (q.1.1.levels k, q.1.1.W, gZero q.1.1.g q.1.1.g', rstar q.1.1.nb) ∧ Treated q.1.1 k q.2.2

private theorem le_treated {k : ℕ} {p : Γ.ι → SivpPar} {B : ∀ i, RatMatrix (n i) (n i)} (told : Told Γ p k)
    (hn : Poly Γ n) (hB : Poly Γ B) (h : ∀ i, Treated (p i) k (B i)) : Γ.Le (treated k) fun i =>
      ⟨((p i, (p i).levels k, (p i).W, gZero (p i).g (p i).g', rstar (p i).nb), ⟨n i, B i⟩), rfl, h i⟩ :=
  have basis : Poly Γ fun i => (⟨n i, B i⟩ : Σ r, RatMatrix r r) := .sigma_mk (τ := fun _ r => RatMatrix r r) hn hB
  (Ctx.Le.cons (told.par.mk (told.levels.mk (told.width.mk (told.factor.mk told.least)))) (.call basis)).toSub
    fun i => ⟨rfl, h i⟩

/-- The inputs of `𝒜` are treated in the step `k`. -/
theorem Treated.of_le_rbar {p : SivpPar} {k r : ℕ} {M : RatMatrix r r} (hp : p.Ok)
    (basis : Common.HasIndependentColumns M) (pos : 1 ≤ r) (le : r ≤ p.rbar k) : Treated p k M :=
  ⟨hp, basis, pos, le.trans (min_le_left ..), le.trans (p.rbar_le_top k)⟩

private theorem NewRank.peelOk {p : SivpPar} {k n m : ℕ} {Θ : RatMatrix n n} {C : List (QVec n)} (h : NewRank p k Θ)
    (hC : InRound p.g p.g' (cols Θ) C m) : PeelOk (p.peelPar k n) p.W (cols Θ) C m := by
  have valid : (p.peelPar k n).Valid := SivpPar.valid h.ok h.le h.lt h.top
  have indep : Indep (cols Θ) := indep_cols.2 h.basis
  have one_le : (1 : ℝ) ≤ p.W := (one_le_pow₀ (SivpPar.one_le_γ h.ok)).trans (SivpPar.γ_sq_le h.ok)
  exact ⟨valid, mod_cast one_le, rfl, indep, List.length_ofFn, hC.basis,
    hC.gs.trans (le_input (P := p.peelPar k n) (SivpPar.le_G h.ok) valid le_rfl indep.isLat m)⟩

variable {k : ℕ} {p : Γ.ι → SivpPar} {B Θ : ∀ i, RatMatrix (n i) (n i)}
  {P : ∀ i, List (QVec (n i)) → List (QVec (n i)) → ℕ → Alg TransAsk (Option (List (QVec (n i))))}
  {𝒜 : SivpPar → ∀ r, RatMatrix r r → Alg TransAsk (Option (Fin r → QVec r))}

/-! ## The sizes of the inputs of `𝒜` -/

/-- Only `nb` is given. -/
abbrev toldRank : Ctx := .given fun p : SivpPar => UnaryNumber.mk p.nb

/-- Besides `nb`, a matrix `Θ` of Corollary 4.4 is given. -/
private abbrev atQuery (k : ℕ) : Ctx :=
  toldRank.ext (fun _ => Σ n, RatMatrix n n) fun p x => Large p k x.2 ∧ HaarQuery x.2

private theorem small_query :
    Small toldRank (fun _ => Σ n, RatMatrix n n) fun p x => Large p k x.2 ∧ HaarQuery x.2 := by
  refine .of_le (m := fun p => 2 * p.nb + 2 + (p.nb + 2) ^ 8) (by poly) ?_
  rintro p ⟨n, Θ⟩ ⟨range, -, size⟩
  have le : n ≤ p.nb := range.le
  have rank_size : leafCount n ≤ 2 * p.nb + 2 := (leafCount_nat_le_of_lt n.lt_two_pow_self).trans (by omega)
  exact add_le_add rank_size (size.trans (by gcongr))

private theorem poly_query : PolyU (atQuery k) (·.2.1.1) ∧ Poly (atQuery k) fun x => cols x.2.1.2 :=
  have matrix : Poly (atQuery k) (·.2.1.2) := by poly
  have rank : PBd (atQuery k) (·.2.1.1) := (PolyU.bd (Γ := toldRank) .given).weaken.of_le fun x => x.2.2.1.le
  ⟨matrix.enum_of_matrix.un.resize rank.leafCount_un, poly_cols_sq matrix⟩

/-- `w = a_* + G = O(nb)` -/
private theorem pbd_wAbove : PBd (atQuery k) fun x => wAbove x.1.W := by
  have nb : PolyU (atQuery k) (·.1.nb) := Poly.weaken (Γ := toldRank) .given
  refine (nb.bd.add (poly_parG nb).leafCount).of_le fun ⟨p, _, large, _⟩ => ?_
  refine (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.ceil_le.2 ?_)
  have g := large.ok.g
  have g' := large.ok.g'
  have exponent := large.astar_lt.le.trans (Nat.cast_le.2 large.le)
  have factors : 2 * p.g * p.g' ≤ 4 ^ p.nb := by
    unfold astar at exponent
    logs
  have gap : |p.G₂| ≤ 2 ^ leafCount p.G₂ := rat_abs_le_of_leafCount le_rfl
  grw [SivpPar.W, le_abs_self p.G₂, gap, factors]
  logs

/-- In a rank that is new in the step `k + 1`: a round of Algorithm 18.2 and its basis. -/
private abbrev NewRound (p : SivpPar) (k : ℕ) {n : ℕ} (Θ : RatMatrix n n) (y : List (QVec n) × ℕ) : Prop :=
  p.top k < n ∧ y.2 ≤ n ∧ InRound p.g p.g' (cols Θ) y.1 y.2

/-- In all rounds of Algorithm 18.2 on `Θ` the inputs of `𝒜` have size at most `s`. -/
def SolverInputs (p : SivpPar) (k : ℕ) {n : ℕ} (Θ : RatMatrix n n) (s : ℕ) : Prop :=
  ∀ y, NewRound p k Θ y → PeelInputs (p.peelPar k n) p.W (cols Θ) y.1 y.2 s

section
variable (hn : PolyU Γ n) (hΘ : Poly Γ fun i => cols (Θ i)) (hw : PBd Γ fun i => wAbove (p i).W)
  (h : ∀ i, Large (p i) (k + 1) (Θ i))
include hn hΘ hw h

private theorem peelSmall : PeelSmall (Γ.hid _ fun i => NewRound (p i) k (Θ i)) (fun y => (p y.1).peelPar k (n y.1))
    (fun y => (p y.1).W) (fun y => cols (Θ y.1)) (·.2.1.val.1) (·.2.1.val.2) :=
  ⟨hn.weaken, hn.bd.weaken.of_le (·.2.2.2.1), hw.weaken, hΘ.weaken, fun y => NewRank.peelOk ⟨h _, y.2.2.1⟩ y.2.2.2.2⟩

/-- The inputs of `𝒜` have size polynomial in `w` and the size of `Θ`. -/
theorem exists_solverInputs : ∃ s, PBd Γ s ∧ ∀ i, SolverInputs (p i) k (Θ i) (s i) := by
  obtain ⟨_, bound, inputs⟩ := (peelSmall hn hΘ hw h).exists_input
  obtain ⟨s, hs, le⟩ := bound.of_hid
  exact ⟨s, hs, fun i y round => (inputs ⟨i, ⟨y⟩, round⟩).mono (le ..)⟩

end

/-- «As the matrices `Θ` of Corollary 4.4 have size polynomial in `n`, the same holds for the inputs of `𝒜`, in every
step of the induction.» -/
private theorem exists_solverSize (k : ℕ) : ∃ s, PBd toldRank s ∧
    ∀ p n (Θ : RatMatrix n n), Large p (k + 1) Θ → HaarQuery Θ → SolverInputs p k Θ (s p) := by
  obtain ⟨hn, hΘ⟩ := poly_query (k := k + 1)
  obtain ⟨_, bound, inputs⟩ := exists_solverInputs hn hΘ pbd_wAbove (·.2.2.1)
  obtain ⟨s, hs, le⟩ := bound.of_ext small_query
  exact ⟨s, hs, fun p n Θ large query y round => (inputs ⟨p, ⟨n, Θ⟩, large, query⟩ y round).mono (le ..)⟩

/-! ## The running time -/

/-- What belongs to `Θ` is computed once, before the text `t` is carried out. -/
private theorem first_atHand {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg TransAsk (α i)} (hn : PolyU Γ n)
    (hΘ : Poly Γ Θ) (basis : ∀ i, Common.HasIndependentColumns (Θ i))
    (rest : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ → BasisAtHand Δ (fun j => cols (Θ (φ j))) →
      (Poly Δ fun j => detSq (cols (Θ (φ j)))) → Brisk Δ (fun j => (p (φ j)).ans) fun j => t (φ j)) :
    Brisk Γ (fun i => (p i).ans) t :=
  BasisAtHand.first hn (poly_cols_sq hΘ) (fun i => indep_cols.2 (basis i)) fun hφ kept =>
    Feas.share (Poly.det (.const 1) kept.gram) fun det => rest (Ctx.Le.refl.ext.trans hφ) (kept.le Ctx.Le.refl.ext) det

section
variable (hp : Poly Γ p) (hn : PolyU Γ n)
include hp hn

private theorem brisk_oracle (factor : Poly Γ fun i => gZero (p i).g (p i).g')
    (kept : BasisAtHand Γ fun i => cols (Θ i)) (det : Poly Γ fun i => detSq (cols (Θ i))) (h : ∀ i, Large (p i) k (Θ i))
    (hP : Brisk (Γ.ext (fun i => List (QVec (n i)) × ℕ) fun i x =>
      x.2 ≤ n i ∧ InRound (p i).g (p i).g' (cols (Θ i)) x.1 x.2) (fun x => (p x.1).ans)
        fun x => P x.1 (cols (Θ x.1)) x.2.1.1 x.2.1.2)
    (indep : ∀ i m C, InRound (p i).g (p i).g' (cols (Θ i)) C m →
      (P i (cols (Θ i)) C m).Sure (p i).ans fun o => ∀ B ∈ o, Indep B) :
    Brisk Γ (fun i => (p i).ans) fun i => (p i).oracle (P i) (Θ i) := by
  have hg : Poly Γ fun i => (p i).g := by poly
  have hg' : Poly Γ fun i => (p i).g' := by poly
  have rank (i) : 1 ≤ n i := le_trans (by norm_num) (h i).sixteen_le
  have input (i) : HermiteIn (p i).g (p i).g' (cols (Θ i)) :=
    ⟨rank i, List.length_ofFn, (h i).ok.g, (h i).ok.g', indep_cols.2 (h i).basis⟩
  have bound : PBd (Γ.all fun _ => TransQ) fun x => transBd (p x.1).g (p x.1).g' x.2.1 :=
    (readable_transBd hg hg').bound.bd
  have transfer : Brisk (Γ.ext (fun i => List (QVec (n i)) × ℚ) fun _ x => Indep x.1) (fun x => (p x.1).ans)
      fun x => transVia (5 * n x.1) x.2.1.1 x.2.1.2 := by poly
  refine (brisk_hermite kept det hg hg' input hP transfer indep).bind (.step _ ?_)
  poly [DescOut.vectors, poly_isHsvpPm]

/-- The oracle of the base case. -/
theorem brisk_baseOracle (factor : Poly Γ fun i => gZero (p i).g (p i).g') (hΘ : Poly Γ Θ)
    (h : ∀ i, Large (p i) 0 (Θ i)) :
    Brisk Γ (fun i => (p i).ans) fun i => (p i).oracle (fun _ => trivialP) (Θ i) := by
  refine first_atHand hn hΘ (fun i => (h i).basis) fun hφ kept det =>
    brisk_oracle (hp.le hφ) (hn.le hφ) (factor.le hφ) kept det (fun _ => h _) (.pure (.some Poly.var.fst)) ?_
  rintro i m C hC _ rfl _ ⟨⟩
  exact hC.basis.indep

omit hp hn in
private theorem brisk_peelP {Θ C : ∀ i, List (QVec (n i))} {m s : Γ.ι → ℕ} (told : Told Γ p (k + 1))
    (omega : Poly Γ fun i => omegaAbove (p i).nb (5 * n i)) (kept : BasisAtHand Γ Θ)
    (det : Poly Γ fun i => detSq (Θ i)) (hC : Poly Γ C) (hm : PolyU Γ m)
    (fine : ∀ i, (p i).Ok) (ok : ∀ i, PeelOk ((p i).peelPar k (n i)) (p i).W (Θ i) (C i) (m i)) (hs : PBd Γ s)
    (inputs : ∀ i, PeelInputs ((p i).peelPar k (n i)) (p i).W (Θ i) (C i) (m i) (s i))
    (h𝒜 : Brisk (treated k) (·.1.1.1.ans) fun q => 𝒜 q.1.1.1 q.1.2.1 q.1.2.2) :
    Brisk Γ (fun i => (p i).ans) fun i => peelP (p i) k (𝒜 (p i)) (Θ i) (C i) (m i) := by
  have width := told.width
  have base := poly_uBase kept.dim told.least width (T := fun i => (p i).W * 4 ^ m i) (by poly) kept.basis det
  refine PeelFast.peel
    ⟨kept, det, told.least, omega, base, told.ranks.snd, hm, told.width, hC, ok, Common.quick_ask, inputs, ?_⟩
  have matrix : Poly (Γ.ext (fun _ => Σ r, RatMatrix r r) fun i x =>
      (Common.HasIndependentColumns x.2 ∧ 1 ≤ x.1 ∧ x.1 ≤ (p i).rbar k) ∧ leafCount x.2 ≤ s i) fun x => x.2.1.2 :=
    (Poly.var (α := fun _ => Σ r, RatMatrix r r)).sigma_snd.resize (hs.weaken.of_le (·.2.2.2))
  exact (h𝒜.le (le_treated (told.pred.le Ctx.Le.refl.ext) matrix.enum_of_matrix.un.toPoly matrix
    fun ⟨_, _, ⟨basis, pos, le⟩, _⟩ => .of_le_rbar (fine _) basis pos le) :)

omit hp in
/-- The oracle of the induction step. -/
theorem brisk_stepOracle (told : Told Γ p (k + 1)) (omega : Poly Γ fun i => omegaAbove (p i).nb (5 * n i))
    (hΘ : Poly Γ Θ) (h : ∀ i, NewRank (p i) k (Θ i)) {s : Γ.ι → ℕ} (hs : PBd Γ s)
    (inputs : ∀ i, SolverInputs (p i) k (Θ i) (s i))
    (h𝒜 : Brisk (treated k) (·.1.1.1.ans) fun q => 𝒜 q.1.1.1 q.1.2.1 q.1.2.2) :
    Brisk Γ (fun i => (p i).ans) fun i => (p i).oracle (peelP (p i) k (𝒜 (p i))) (Θ i) := by
  refine first_atHand hn hΘ (fun i => (h i).basis) fun hφ kept det => brisk_oracle (told.par.le hφ) (hn.le hφ)
    (told.factor.le hφ) kept det (fun _ => (h _).toLarge) ?_ fun i m C hC o out B e => ?_
  · exact brisk_peelP (told.le (Ctx.Le.refl.ext.trans hφ)) (omega.le hφ).weaken (kept.le Ctx.Le.refl.ext) det.weaken
      Poly.var.fst (.of_bd Poly.var.snd (kept.dim.bd.weaken.of_le fun ⟨_, _, le, _⟩ => le)) (fun _ => (h _).ok)
      (fun ⟨_, _, _, fits⟩ => (h _).peelOk fits) (hs.le hφ).weaken
      (fun ⟨_, y, round⟩ => inputs _ y ⟨(h _).lt, round⟩) h𝒜
  · have ok := (h _).peelOk hC
    exact ((sound_rat ok.indep ok.len ok.basis).peel_sure ok.valid o out B e).indep

omit hp in
/-- The oracle is run on matrices `Θ` of size polynomial in `n`. -/
private theorem brisk_viaHaar (factor : Poly Γ fun i => gZero (p i).g (p i).g') (hB : Poly Γ B)
    (h : ∀ i, Large (p i) k (B i))
    (oracle : Brisk (Γ.ext (fun i => RatMatrix (n i) (n i)) fun _ => HaarQuery) (fun x => (p x.1).ans)
      fun x => (p x.1).oracle (P x.1) x.2.1) :
    Brisk Γ (fun i => (p i).ans) fun i => viaHaar (gZero (p i).g (p i).g') 0.99 (B i) ((p i).oracle (P i)) := by
  refine (fast_haarText hn factor hB _ fun i => (h i).haarOk).brisk_via (s := fun i => (p i).oracle (P i))
    Common.quick_ask ?_
  refine (oracle.le (Ctx.Le.refl.ext.cut (Poly.var.resize (((hn.bd.weaken.add (.const 2)).pow 8).of_le ?_)) ?_) :)
  exacts [fun ⟨i, Θ, asked⟩ => (haarText_asks (h i).haarOk (.inr Θ) asked).2,
    fun ⟨i, Θ, asked⟩ => haarText_asks (h i).haarOk (.inr Θ) asked]

omit hp

/-- The base case. -/
private theorem brisk_base (told : Told Γ p 0) (hB : Poly Γ B) (h : ∀ i, Treated (p i) 0 (B i)) :
    Brisk Γ (fun i => (p i).ans) fun i => levelText (p i) 0 (n i) (B i) := by
  refine .step_bind hB (brisk_orDirect told.par hn hB h ?_)
  enter large
  refine brisk_viaHaar hn told.factor hB large ?_
  enter Θ hΘ query
  exact brisk_baseOracle told.par hn told.factor hΘ fun i => { large i with basis := (query i).1 }

/-- The induction step. -/
private theorem brisk_step (told : Told Γ p (k + 1)) (hB : Poly Γ B) (h : ∀ i, Treated (p i) (k + 1) (B i))
    (ih : Brisk (treated k) (·.1.1.1.ans) fun q => levelText q.1.1.1 k q.1.2.1 q.1.2.2) :
    Brisk Γ (fun i => (p i).ans) fun i => levelText (p i) (k + 1) (n i) (B i) := by
  simp only [levelText_succ]
  refine .step_bind hB (.ite (hn.toPoly.nat_le told.ranks.fst) ?_ ?_)
  · enter old
    exact (ih.le (le_treated told.pred hn.toPoly hB fun i => { h i with top := old i }) :)
  enter new
  refine brisk_orDirect told.par hn hB h ?_
  enter large
  have omega := poly_omegaAbove (SivpPar.polyU_nb told.par) (k := fun i => 5 * n i) (by poly)
  refine brisk_viaHaar hn told.factor hB large ?_
  enter Θ hΘ query
  obtain ⟨s, hs, inputs⟩ := exists_solverSize k
  have rank : Γ.Le toldRank p := have nb := SivpPar.polyU_nb told.par; nb.le_given
  exact brisk_stepOracle hn told omega hΘ
    (fun i => ⟨{ large i with basis := (query i).1 }, not_le.1 (new i)⟩) (hs.le rank)
    (fun i => inputs _ _ _ { large i with basis := (query i).1 } (query i)) (𝒜 := (levelText · k)) ih

end

theorem brisk_level (k : ℕ) : Brisk (treated k) (·.1.1.1.ans) fun q => levelText q.1.1.1 k q.1.2.1 q.1.2.2 := by
  have told {k} : Told (treated k) (·.1.1.1) k :=
    have given : Poly (treated k) (·.1.1) := Poly.head.weakenSub
    have numbers := given.snd.congr (·.2.1)
    ⟨given.fst, numbers.fst, numbers.snd.fst, numbers.snd.snd.fst, numbers.snd.snd.snd⟩
  have hB {k} : Poly (treated k) (·.1.2.2) := ((Poly.self (δ := Σ r, RatMatrix r r)).sigma_snd.le .tail).weakenSub
  have hn {k} : PolyU (treated k) (·.1.2.1) := hB.enum_of_matrix.un
  induction k with
  | zero => exact brisk_base hn told hB (·.2.2)
  | succ k ih => exact brisk_step hn told hB (·.2.2) ih

theorem brisk_levelText (told : Told Γ p k) (hn : PolyU Γ n) (hB : Poly Γ B) (h : ∀ i, Treated (p i) k (B i)) :
    Brisk Γ (fun i => (p i).ans) fun i => levelText (p i) k (n i) (B i) :=
  ((brisk_level k).le (le_treated told hn.toPoly hB h) :)

/-- Theorem 18.6, the running time. -/
theorem brisk_sivpText (hp : Poly Γ p) (hn : PolyU Γ n) (hB : Poly Γ B) (h : ∀ i, Treated (p i) k (B i)) :
    Brisk Γ (fun i => (p i).ans) fun i => sivpText (p i) k (n i) (B i) := by
  have least := (PolyU.rstar (SivpPar.polyU_nb hp)).toPoly
  keep numbers := poly_numbers (k := k) hp least fun i => (h i).ok
  exact brisk_levelText ⟨hp, numbers.fst, numbers.snd.fst, numbers.snd.snd, least⟩ hn hB h

/-! ## The sizes of the inputs of the algorithm `ℛ` -/

/-- A basis of rank at most `nb` and a positive number, of size at most `s`. -/
abbrev SivpPar.Input (p : SivpPar) (s : ℕ) (x : TransQ) : Prop :=
  leafCount x ≤ s ∧ 1 ≤ x.1 ∧ x.1 ≤ p.nb ∧ Common.HasIndependentColumns x.2.1 ∧ 0 < x.2.2

/-- The inputs of the algorithm `ℛ` have size at most `s`. -/
private abbrev AsksUpTo {α : Type} (p : SivpPar) (s : ℕ) (t : Alg TransAsk α) : Prop :=
  t.Asks p.ans (Sum.elim ⊤ (p.Input s))

private theorem AsksUpTo.mono {α : Type} {p : SivpPar} {s s' : ℕ} {t : Alg TransAsk α} (h : AsksUpTo p s t)
    (le : s ≤ s') : AsksUpTo p s' t :=
  Alg.Asks.mono h fun | .inl _, _ => trivial | .inr _, input => input.imp_left (·.trans le)

/-- The inputs `(B, t)` of the algorithm `ℛ` in Algorithm 18.2, for bases `B` of size at most `s`. -/
private theorem exists_pairSize {s : (atQuery k).ι → ℕ} (hs : PBd (atQuery k) s) : ∃ s', PBd toldRank s' ∧
    ∀ x : (atQuery k).ι, ∀ m ≤ x.2.1.1, ∀ B : List (QVec x.2.1.1),
      IsBasis (fam B) (latL (cols x.2.1.2)) ∧ leafCount B ≤ s x → AsksUpTo x.1 (s' x.1)
        (transVia (5 * x.2.1.1) B (levelT x.1.g x.1.g' (cols x.2.1.2) m)) := by
  obtain ⟨hn, hΘ⟩ := poly_query (k := k)
  let R (x : (atQuery k).ι) (y : List (QVec x.2.1.1) × ℕ) := (Indep y.1 ∧ leafCount y.1 ≤ s x) ∧ y.2 ≤ x.2.1.1
  have small : Small (atQuery k) _ R := ((Small.of_le hs fun _ _ => And.right).prod (Small.nat_le hn.toPoly))
  have hB : Poly ((atQuery k).ext _ R) (·.2.1.1) := Poly.var.fst
  have matrix : Poly ((atQuery k).ext _ R) fun y => chol (gramL y.2.1.1) (5 * y.1.2.1.1) := by
    poly [Indep.posDef]
  have exponent : PBdR ((atQuery k).ext _ R) fun y => astar y.1.1.g y.1.1.g' + y.2.1.2 - logb 2 y.1.1.g - 1.001 := by
    refine ⟨_, ((PBd.const 2).mul hn.bd.weaken).add (.const 2), fun ⟨⟨p, _, large, _⟩, ⟨_, m⟩, _, le⟩ => ?_⟩
    have h : 0 ≤ logb 2 p.g := logb_nonneg one_lt_two (mod_cast large.ok.g)
    have h' : 0 ≤ logb 2 p.g' := logb_nonneg one_lt_two (mod_cast large.ok.g')
    have lt := large.astar_lt
    push_cast
    rw [astar] at lt ⊢
    exact abs_le.2 ⟨by linarith [m.cast_nonneg (α := ℝ)], by linarith [Nat.cast_le (α := ℝ).2 le]⟩
  have indep (x : (atQuery k).ι) : Indep (cols x.2.1.2) := indep_cols.2 x.2.2.2.1
  have level := PBd.leading (((PLog.ofNat 2).rpow (fun _ => two_pos) exponent).mul
    (rad_nd hΘ indep).log_bd.weaken) (fun y => mul_pos (by positivity) (indep y.1).isLat.nd_pos) (.const 8)
  obtain ⟨_, bound, le⟩ := (hB.list_length.leafCount.add (matrix.leafCount.add level)).of_ext small
  obtain ⟨s', hs', le'⟩ := bound.of_ext small_query
  refine ⟨s', hs', fun x m hm B hB => .bind .none fun M hM => .bind (.ask ?_) fun _ _ => .step⟩
  have len : B.length = x.2.1.1 := hB.1.latticeRank_eq.symm.trans ((indep x).rk_latL.trans List.length_ofFn)
  have exact := mul_pos (rpow_pos_of_pos two_pos (astar x.1.g x.1.g' + m - logb 2 x.1.g - 1.001)) (indep x).isLat.nd_pos
  obtain rfl := sure_cholText (Indep.posDef hB.1.indep) M hM
  exact ⟨(le x (B, m) ⟨⟨hB.1.indep, hB.2⟩, hm⟩).trans (le' ..), x.2.2.1.pos.trans len.ge,
    len.le.trans x.2.2.1.le, isBasis_chol hB.1.indep (by have := x.2.2.1.pos; omega),
    Rat.cast_pos.1 ((mul_pos (by norm_num) exact).trans_le (leading_mem exact 8).1)⟩

/-- The bases of the rounds of Algorithm 18.2. -/
private theorem exists_basisSize : ∃ s, PBd (atQuery k) s ∧ ∀ (x : (atQuery k).ι) C,
    Arises (cols x.2.1.2) (lll (cols x.2.1.2))
    (2 ^ (astar x.1.g x.1.g' + x.2.1.1) * normalizedDet (latL (cols x.2.1.2))) C →
      leafCount C ≤ s x := by
  obtain ⟨hn, hΘ⟩ := poly_query (k := k)
  have indep (x : (atQuery k).ι) : Indep (cols x.2.1.2) := indep_cols.2 x.2.2.2.1
  obtain ⟨y, hy, nd_le⟩ := (rad_nd hΘ indep).log_bd.exists_pow
  let Short (x : (atQuery k).ι) (v : List (QVec x.2.1.1)) := IsFull (latL (cols x.2.1.2)) (fam v) ∧
    ∀ u ∈ v, ‖toSpace u‖ ≤ 2 ^ (astar x.1.g x.1.g' + x.2.1.1) * normalizedDet (latL (cols x.2.1.2))
  have vectors : Small (atQuery k) _ Short := by
    refine ((small_short_pow hn.bd hΘ.leafCount (((hn.bd.add hn.bd).add hy).mul (.const 2))).list hn.bd).mono
      fun x v ⟨full, short⟩ => ⟨Indep.length_le full.indep, fun u hu => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
    refine ⟨mem_spanZ.2 (full.mem ⟨j, hj⟩), (Rat.cast_le (K := ℝ)).1 ?_⟩
    have power : (2 : ℝ) ^ (astar x.1.g x.1.g' + x.2.1.1) ≤ 2 ^ (x.2.1.1 + x.2.1.1) := by
      rw [← rpow_natCast, Nat.cast_add]
      gcongr
      exacts [one_le_two, x.2.2.1.astar_lt.le]
    have pos := (indep x).isLat.nd_pos
    rw [← norm_vecR_sq, pow_mul, pow_add (2 : ℚ)]
    push_cast
    gcongr
    exact (short _ hu).trans (mul_le_mul power ((le_abs_self _).trans (nd_le x pos.ne').2) pos.le (by positivity))
  have computed : Poly ((atQuery k).ext _ Short) fun y => basisFrom (cols y.1.2.1.2) y.2.1 := by
    poly [poly_basisFrom_of_isFull]
  obtain ⟨s, hs, le⟩ := computed.leafCount.of_ext vectors
  refine ⟨_, (poly_lll hn hΘ indep).leafCount.max hs, ?_⟩
  rintro x _ (rfl | ⟨v, full, short, rfl⟩)
  exacts [le_max_left .., (le x v ⟨full, short⟩).trans (le_max_right ..)]

private theorem asksUpTo_solveBy {n s : ℕ} {p : SivpPar} {B : RatMatrix n n} {P} (h : Large p k B)
    (oracle : ∀ Θ, HaarQuery Θ → AsksUpTo p s (p.oracle P Θ)) : AsksUpTo p s (solveBy p B P) :=
  viaHaar_asks h.haarOk Common.asks_toss oracle

/-- P03, proof of Lemma 18.8: the inputs of the algorithm `ℛ` have size polynomial in `nb`. -/
theorem exists_inputSize (k : ℕ) : ∃ s, PBd toldRank s ∧
    ∀ p n (B : RatMatrix n n), Treated p k B → (levelText p k n B).Asks p.ans (Sum.elim ⊤ (p.Input (s p))) := by
  have levels {p k n} {Θ : RatMatrix n n} (h : Large p k Θ) := levels_levelT h.ok.g h.ok.g' (indep_cols.2 h.basis)
  induction k with
  | zero =>
    obtain ⟨_, bound, basis⟩ := exists_basisSize (k := 0)
    obtain ⟨s, hs, size⟩ := exists_pairSize bound
    refine ⟨s, hs, fun p n B hB =>
      .step_bind (hB.orDirect_cases (Φ := AsksUpTo p (s p)) (fun _ => .none) fun h => ?_)⟩
    refine asksUpTo_solveBy h fun Θ query => .bind ?_ fun _ _ => .step
    have large : Large p 0 Θ := { h with basis := query.1 }
    refine hermite_asks (indep_cols.2 query.1) h.ok.g h.ok.g' (levels large) (fun i _ C fits arises => .pure ?_)
      (size ⟨p, ⟨n, Θ⟩, large, query⟩)
    rintro _ ⟨⟩
    exact ⟨fits.basis, basis ⟨p, ⟨n, Θ⟩, large, query⟩ C arises⟩
  | succ k ih =>
    obtain ⟨s', hs', size'⟩ := ih
    obtain ⟨hn, hΘ⟩ := poly_query (k := k + 1)
    obtain ⟨_, bound, peel⟩ := (peelSmall hn hΘ pbd_wAbove (·.2.2.1)).sizes (S := fun _ => TransAsk)
      (𝒜 := fun y : Σ _ : (atQuery (k + 1)).ι, _ => levelText y.1.1 k)
      (ans := fun y : Σ _ : (atQuery (k + 1)).ι, _ => SivpPar.ans y.1.1)
    obtain ⟨_, bound, le⟩ := bound.of_hid
    obtain ⟨s, hs, size⟩ := exists_pairSize bound
    refine ⟨_, hs.max hs', fun p n B hB => levelText_succ .. ▸ .step_bind ?_⟩
    split_ifs with top
    · exact AsksUpTo.mono (size' p n B { hB with top }) (le_max_right ..)
    refine hB.orDirect_cases (Φ := AsksUpTo p _) (fun _ => .none) fun h => asksUpTo_solveBy h fun Θ query => ?_
    have large : Large p (k + 1) Θ := { h with basis := query.1 }
    refine .bind (hermite_asks (indep_cols.2 query.1) h.ok.g h.ok.g' (levels large) (fun i hi C fits _ => ?_)
      fun i hi C hC => (size ⟨p, ⟨n, Θ⟩, large, query⟩ i hi C hC).mono (le_max_left ..)) fun _ _ => .step
    obtain ⟨short, asks⟩ := peel ⟨⟨p, ⟨n, Θ⟩, large, query⟩, ⟨C, i⟩, not_le.1 top, hi, fits⟩
    have ok := NewRank.peelOk ⟨large, not_le.1 top⟩ fits
    exact ⟨fun o out A e =>
      ⟨(sound_rat ok.indep ok.len ok.basis).peel_sure ok.valid o out A e, (short o out A e).trans (le ..)⟩,
      asks _ Common.asks_toss fun r M basis pos le _ =>
        AsksUpTo.mono (size' p r M (.of_le_rbar h.ok basis pos le)) (le_max_right ..)⟩

end QL.P03
