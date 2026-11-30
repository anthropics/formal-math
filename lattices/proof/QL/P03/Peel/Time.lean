/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Course.Meets
import QL.Run.Texts.BriskCosts
import QL.Algo.Lattice.Basis.ListsPoly
import QL.P02.Cut.Poly
public import QL.P03.Peel.Rational
import QL.P03.Peel.Sizes
import QL.Poly.Given.Held
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Data.Size
import QL.Data.Real.Fun

/-! # Paper 3, Appendix B.3: the running time of Peel under the rules -/

public section

namespace QL.P03

section

/-! ## Rational numbers below and above real ones -/

open P02 Euclid Real

variable {Γ : Ctx} {n k nb : Γ.ι → ℕ} {B : ∀ i, List (QVec (n i))} {x : Γ.ι → ℝ}

private theorem natAbs_clog_le {x : ℝ} {m : ℕ} (h : x ≠ 0 → 2⁻¹ ^ m ≤ |x| ∧ |x| ≤ 2 ^ m) :
    (Int.clog 2 x).natAbs ≤ m := by
  obtain le | pos := le_or_gt x 0
  · simp [Int.clog_of_right_le_zero _ le]
  obtain ⟨lower, upper⟩ := abs_of_pos pos ▸ h pos.ne'
  have le : Int.clog 2 x ≤ m := (Int.le_zpow_iff_clog_le one_lt_two pos).1 (by simpa using upper)
  have ge : -(m : ℤ) ≤ Int.clog 2 x := (Int.clog_zpow (R := ℝ) one_lt_two _).ge.trans
    (Int.clog_mono_right (by positivity) (by simpa using lower))
  omega

private theorem pbd_places (h : PLog Γ fun i => x i) (hk : PBd Γ k) :
    PBd Γ fun i => (k i + 1 - Int.clog 2 (x i)).natAbs :=
  have ⟨_, hm, mem⟩ := h.exists_pow
  ((hk.add (.const 1)).add hm).of_le fun i =>
    (Int.natAbs_sub_le ..).trans (add_le_add (by omega) (natAbs_clog_le (mem i)))

@[poly] theorem Poly.leading (hx : PolyRad Γ x) (hk : PolyU Γ k) : Poly Γ fun i => leading (x i) (k i) := by
  poly [pbd_places, P03.leading]

/-- The size of the rounded number depends on `lg x` only. -/
theorem PBd.leading (h : PLog Γ fun i => x i) (pos : ∀ i, 0 < x i) (hk : PBd Γ k) :
    PBd Γ fun i => leafCount (leading (x i) (k i)) := by
  obtain ⟨m, hm, mem⟩ := h.exists_pow
  obtain ⟨_, bound, le⟩ := Small.rat (pbd_places h hk) hm
  refine bound.of_le fun i => le i _ ⟨?_, (Rat.cast_le (K := ℝ)).1 ?_⟩
  · simp only [P03.leading]
    generalize k i + 1 - Int.clog 2 (x i) = e
    generalize ⌊x i * _⌋ = z
    obtain ⟨j, rfl | rfl⟩ := e.eq_nat_or_neg
    · exact Rat.den_le_of_mul_eq (by positivity) (z := z) (by simp; field_simp)
    · rw [zpow_neg, div_inv_eq_mul, zpow_natCast]
      exact le_trans (by norm_cast) Nat.one_le_two_pow
  · obtain ⟨lower, upper⟩ := leading_mem (pos i) (k i)
    have nonneg := (mul_nonneg (sub_nonneg.2 (half_pow_le_one (k i))) (pos i).le).trans lower
    push_cast
    exact (abs_of_nonneg nonneg).trans_le (upper.trans ((le_abs_self _).trans (mem i (pos i).ne').2))

@[poly] theorem Poly.detSq (hB : Poly Γ B) : Poly Γ fun i => detSq (B i) := .det (.const 1) (poly_gramL hB)

theorem poly_omegaAbove (hnb : PolyU Γ nb) (hk : PolyU Γ k) :
    Poly Γ fun i => omegaAbove (nb i) (k i) := by poly [poly_appUp, omegaAbove]

/-- `normalizedDet`, when the determinant is at hand. -/
theorem rad_nd_of (hB : Poly Γ B) (h : ∀ i, Indep (B i)) (hd : Poly Γ fun i => detSq (B i)) :
    PolyRad Γ fun i => normalizedDet (latL (B i)) := by
  have nonneg i : 0 ≤ covolume (latL (B i)) := (h i).isLat.covol_pos.le
  have det : PolyRad Γ fun i => covolume (latL (B i)) := .of_sq hd nonneg fun i => (detSq_eq (h i)).symm
  exact (det.rpow_inv hB.un_length nonneg).congr fun i => by rw [normalizedDet, (h i).rk_latL]

@[poly] theorem rad_nd (hB : Poly Γ B) (h : ∀ i, Indep (B i)) : PolyRad Γ fun i => normalizedDet (latL (B i)) :=
  rad_nd_of hB h (Poly.detSq hB)

@[poly] theorem PolyU.rstar (h : PolyU Γ nb) : PolyU Γ fun i => rstar (nb i) := by
  have ceil_lg (m : ℕ) : ⌈5 * logb 2 m⌉₊ = Nat.clog 2 (m ^ 5) := by
    rw [← Real.natCeil_logb_natCast]
    push_cast
    rw [logb_pow]
    rfl
  have bound (m : ℕ) : P03.rstar m ≤ m + 5 * m + 16 := by
    rw [P03.rstar, ceil_lg]
    gcongr
    · exact Nat.ceil_le.2 (sqrt_natCast_le m)
    · rw [Nat.clog_le_iff_le_pow one_lt_two, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 5
  refine .of_bd ?_ (((h.bd.add ((PBd.const 5).mul h.bd)).add (.const 16)).of_le fun i => bound _)
  simp only [P03.rstar, ceil_lg]
  poly

end

open P02 Euclid Real Matrix Submodule
open QL.Common (HasCoins QuickCoins)

variable {Γ : Ctx} {n k : Γ.ι → ℕ} {W T : Γ.ι → ℚ} {Θ B C : ∀ i, List (QVec (n i))} {h : ∀ i, Hist (QVec (n i))}
  {x : ∀ i, QVec (n i)} {ς : Γ.ι → Bool}

/-! ## Blocks -/

derive_poly Hist.held

section
variable (hn : PolyU Γ n)
include hn

/-- The lift, when the lattice is at hand. -/
theorem poly_liftQ {A : ∀ i, Matrix (Fin (k i)) (Fin (n i)) ℚ} {v : ∀ i, QVec (k i)} (hk : PolyU Γ k)
    (hX : Poly Γ fun i => listSpan ℤ (C i)) (hA : Poly Γ A) (hv : Poly Γ v) : Poly Γ fun i => liftQ (C i) (A i) (v i) :=
  .zSolve hX (Poly.mulVec (.const 1) hA.weaken .var) hv

variable (hh : Poly Γ h) (basis : ∀ i, Indep (Θ i) ∧ (Θ i).length = n i)
  (held : ∀ i, Held toSpace (latL (Θ i)) (h i))
include hh basis held

/-- The basis of the block or of its dual, when the basis of `X` or `X^*` and the projections along the lifts of either
sign are at hand. -/
private theorem poly_sideBasis_of (hς : Poly Γ ς) (side : Poly Γ fun i => sideL (Θ i) (ς i))
    (along : Poly Γ fun i => 1 - projL ((h i).held (ς i))) (other : Poly Γ fun i => 1 - projL ((h i).held (!ς i))) :
    Poly Γ fun i => sideBasis (Θ i) (h i) (ς i) := by
  have adapted := poly_adapted hn side (poly_cols_sq other)
  have top : Poly Γ fun i => topBasis (Θ i) (h i) (ς i) := by poly [topBasis]
  have indep i : Indep (topBasis (Θ i) (h i) (ς i)) := (isBasis_topBasis (basis i).1 (basis i).2 (held i) _).indep
  have lower := Hist.held.poly hh hς
  exact poly_map_mulVec along (lower.list_length.list_drop (poly_adapted_of hn top along))

/-- The same from `Θ` and the history alone; this bounds the size. -/
private theorem poly_sideBasis (hΘ : Poly Γ Θ) (hς : Poly Γ ς) : Poly Γ fun i => sideBasis (Θ i) (h i) (ς i) :=
  poly_sideBasis_of hn hh basis held hς (by poly [poly_dualL, sideL]) (poly_one_sub_projL hn (Hist.held.poly hh hς))
    (poly_one_sub_projL hn (Hist.held.poly hh hς.bool_not))

variable {K : Γ.ι → Type} {ρ : ∀ i, Rules (QVec (n i)) (K i)}

/-- Size reduction of a lift, when the projection is at hand. -/
private theorem brisk_shorten (hς : Poly Γ ς) (hx : Poly Γ x) (along : Poly Γ fun i => 1 - projL ((h i).held (ς i))) :
    Brisk Γ (fun _ => ⊤) fun i => (Desk.rat (ρ i) (Θ i) (B i)).shorten (h i) (ς i) (x i) := by
  have onto := (hx.pi_sub (.mulVec (.const 1) along hx) (Poly.var.fst.rat_sub Poly.var.snd)).congr
    fun i => show _ = projL ((h i).held (ς i)) *ᵥ _ by rw [sub_mulVec, one_mulVec, sub_sub_cancel]
  exact (brisk_nearestText hn (Hist.held.poly hh hς) onto fun i => indep_held (basis i).1 (held i) _).bind
    (.pure (hx.weaken.pi_sub .var (Poly.var.fst.rat_sub Poly.var.snd)))

omit basis held in
private theorem poly_gen (hX : Poly Γ fun i => listSpan ℤ (Θ i)) (hx : Poly Γ x) :
    Poly Γ fun i => (Desk.rat (ρ i) (Θ i) (B i)).gen (h i) (x i) :=
  have rows := hx.cons (Hist.held.poly hh (.const false))
  poly_liftQ hn rows.un_length hX (poly_rowsOf rows) (.lam (.fin rows.un_length) (by poly))

omit basis held in
/-- Step 4, when the lattice `X` is at hand. -/
private theorem poly_ordered (hX : Poly Γ fun i => listSpan ℤ (Θ i)) (hC : Poly Γ C) :
    Poly Γ fun i => (Desk.rat (ρ i) (Θ i) (B i)).ordered (h i) (C i) := by
  have along := poly_one_sub_projL hn (Hist.held.poly hh (.const true))
  have last : Poly Γ fun i => (C i).map (liftQ (Θ i) (1 - projL ((h i).held true))) :=
    hC.list_map (poly_liftQ hn.weaken hn.weaken hX.weaken along.weaken .var)
  have rear : Poly Γ fun i => (Desk.rat (ρ i) (Θ i) (B i)).rear (h i) := by
    refine hh.list_tails.list_filterMap (.option_bind Poly.var.list_head? (.ite' Poly.var.fst.eq_true .none (.some ?_)))
    exact poly_gen hn.weaken⁺ Poly.var.weaken.list_tail hX.weaken⁺ Poly.var.snd
  exact ((Hist.held.poly hh (.const true)).list_append last).list_append rear

omit hh basis held in
private theorem brisk_reduce (hC : Poly Γ C) (indep : ∀ i, Indep (C i)) :
    Brisk Γ (fun _ => ⊤) fun i => (Desk.rat (ρ i) (Θ i) (B i)).reduce (C i) := by
  have gram := poly_gramL hC
  have ne (i) := gsSq_ne_zero (indep i).posDef
  have size := (poly_sizeReduced hn hC indep).leafCount
  unfold Desk.rat
  keep transform := (feas_sizeRedText gram ne).resize_sure (gram.sizeRed ne).small fun _ => sure_sizeRedText,
    fun _ => sure_sizeRedText
  exact .pure ((poly_combine hn hC transform).resize size)

end

private theorem isPrim_iff {n : ℕ} {C : List (QVec n)} {x : QVec n} :
    IsPrim (latL C) (toSpace x) ↔ x ≠ 0 ∧ x ∈ listSpan ℤ C ∧ ∀ u ∈ interBasis C [x], u ∈ listSpan ℤ [x] := by
  have line : latL [x] = span ℤ {toSpace x} := by
    rw [latL, spannedLattice, range_fam]
    simp
  have inter : latL (interBasis C [x]) = latL C ⊓ (linearSpan (span ℤ {toSpace x})).restrictScalars ℤ := by
    rw [(interBasis_spec C [x]).2, ← sp_latL, line]
  refine and_congr (not_congr (map_eq_zero_iff _ toSpace_injective)) ⟨fun sat =>
    ⟨?_, fun u hu => ?_⟩,
    fun ⟨mem, multiple⟩ => ⟨?_, fun v hv hv' => ?_⟩⟩
  · exact mem_spanZ.2 (sat.le (mem_span_singleton_self _))
  · obtain ⟨in_lat, on_line⟩ := inter.le (mem_spanZ.1 (subset_span hu))
    exact mem_spanZ.2 (line.ge (sat.mem _ in_lat on_line))
  · exact (span_singleton_le_iff_mem ..).2 (mem_spanZ.1 mem)
  · obtain ⟨u, hu, rfl⟩ := exists_of_mem_latL (inter.ge ⟨hv, hv'⟩)
    exact line.le (mem_spanZ.1 (span_le.2 multiple hu))

@[poly] theorem poly_isPrim (hn : PolyU Γ n) (hC : Poly Γ C) (hx : Poly Γ x) :
    Poly Γ fun i => IsPrim (latL (C i)) (toSpace (x i)) := by
  simp only [isPrim_iff]
  poly

/-- Fact 1.1 (b), when the Gram matrix is at hand. -/
private theorem poly_basisFrom_of_gram {v : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hC : Poly Γ C)
    (gram : Poly Γ fun i => gramL (C i)) (hv : Poly Γ v) (h : ∀ i, Indep (C i))
    (full : ∀ i, IsFull (latL (C i)) (fam (v i))) : Poly Γ fun i => basisFrom (C i) (v i) := by
  have dual := poly_dualRows_of_gram hn hC gram
  exact poly_basisFrom_of hn hC hv h (fun i => (full i).indep) (fun i => (full i).card.trans (h i).rk_latL)
    (fun i u hu => have ⟨j, hj, e⟩ := List.getElem_of_mem hu; mem_spanZ.2 (e ▸ (full i).mem ⟨j, hj⟩)) gram dual

/-! ## Numbers -/

theorem polyA_lgNd (hC : Poly Γ C) (det : Poly Γ fun i => detSq (C i)) : PolyA Γ fun i => app (lgNd (C i)) :=
  ((PolyA.logRat det).logb .inv_log_two).div (.invNat (n := fun i => 2 * (C i).length) (by poly))

section
variable {rs : Γ.ι → ℕ}

theorem polyA_uZero (hrs : Poly Γ rs) (hW : Poly Γ W) (hT : Poly Γ T) :
    PolyA Γ fun i => app (uZero (rs i) (W i) (T i)) := by
  have lg {q : Γ.ι → ℚ} (h : Poly Γ q) : PolyA Γ fun i => app (logb 2 (q i) / 2) :=
    ((PolyA.logRat h).logb .inv_log_two).div (.invOfNat 2)
  exact (lg hT).sub ((lg hW).mul (PolyA.one.add (PolyA.one.div (.invNat (n := fun i => rs i - 1) (by poly)))))

theorem poly_uBase (hn : PolyU Γ n) (hrs : Poly Γ rs) (hW : Poly Γ W) (hT : Poly Γ T) (hΘ : Poly Γ Θ)
    (det : Poly Γ fun i => detSq (Θ i)) : Poly Γ fun i => uBase (rs i) (W i) (T i) (Θ i) :=
  have places : PolyU Γ fun i => 6 * n i + 2 := by poly
  (Poly.approx (polyA_uZero hrs hW hT) places).rat_add (.approx (polyA_lgNd hΘ det) places)

private theorem poly_uGap (hn : PolyU Γ n) (base : Poly Γ fun i => uBase (rs i) (W i) (T i) (Θ i)) (hC : Poly Γ C)
    (det : Poly Γ fun i => detSq (C i)) : Poly Γ fun i => uGap (rs i) (W i) (T i) (Θ i) (C i) := by
  have block := Poly.approx (polyA_lgNd hC det) (n := fun i => 6 * n i + 2) (by poly)
  poly [uGap]

end

/-! ## Sizes -/

/-- What is known of the input of Peel in the round `k`. -/
structure PeelOk {n : ℕ} (P : PeelPar n) (W : ℚ) (Θ B : List (QVec n)) (k : ℕ) : Prop where
  valid : P.Valid
  one_le : 1 ≤ W
  w : P.w = logb 2 W / 2
  indep : Indep Θ
  len : Θ.length = n
  basis : IsBasis (fam B) (latL Θ)
  gs : maxGramSchmidtNorm (fam B) ≤ P.input (P.w + k) (epsB n) (latL Θ)

section
variable {n k y : ℕ} {P : PeelPar n} {W s : ℚ} {Θ B C : List (QVec n)} {h : Hist (QVec n)} {ς : Bool} {S : Interface}
  [HasCoins S] {ans : AllowedAnswers S} {𝒜 : ∀ r, QMat r → Alg S (Option (Fin r → QVec r))}

/-- On every run the norm of a sampled vector is at most a polynomial in `n` times the width. -/
private theorem sure_draw (ok : Draw.KleinOk C s 0) (hn : 2 ≤ n) :
    ((ratSubs 𝒜 W).draw C s).Sure ans fun x => ‖toSpace x‖ ^ 2 ≤ 324 * n ^ 3 * s := by
  refine .coined (ok.sure_norm.mono fun x hx => ?_)
  have s0 : (0 : ℝ) < s := mod_cast ok.pos
  obtain rfl | hx := hx
  · simpa using by positivity
  have size : C.length.size ≤ n := (Nat.size_le.2 Nat.lt_two_pow_self).trans ok.indep.length_le
  have len : C.length ≤ n := ok.indep.length_le
  have cut : Draw.hOf C.length (5 * n) ≤ 6 * n := (Draw.hOf_le (by omega)).trans (by omega)
  calc _ ≤ (3 * (6 * n : ℕ) * √n * √s) ^ 2 := by grw [hx]; gcongr
    _ = 324 * n ^ 3 * s := by logs

private theorem cube_le (hy : 3 * n + 9 ≤ y) : (324 * n ^ 3 : ℝ) ≤ 2 ^ y := by logs [n ≤ 2 ^ n]

/-- A bound for `w`, `t₊` and the size of `Θ`. -/
private noncomputable def sizeIn (W : ℚ) (Θ : List (QVec n)) (k : ℕ) : ℕ :=
  leafCount (rowsOf Θ) + leafCount (rowsOf (dualL Θ)) + wAbove W + k + leafCount (detSq Θ) + (3 * n + 9)

private theorem abs_logb_le {q : ℚ} (h : 0 < q) : |logb 2 q / 2| ≤ leafCount q := by
  have lower : (2 ^ leafCount q : ℝ)⁻¹ ≤ q := inv_two_pow_le_of_leafCount h le_rfl
  have upper : (q : ℝ) ≤ 2 ^ leafCount q := le_two_pow_leafCount q
  exact abs_le.2 (by logs)

/-- The bound for the norm of a sampled vector that holds on every run. -/
private abbrev Short (P : PeelPar n) (W : ℚ) (Θ B : List (QVec n)) (k : ℕ) (h : Hist (QVec n)) (ς : Bool)
    (v : QVec n) : Prop :=
  ‖h.drawn toSpace ς v‖ ^ 2 ≤ 2 ^ sizeIn W Θ k * ((roundDesk P W Θ B k).widthAt P h ς : ℝ)

/-- The invariant of the loops, with the norms of the vectors. -/
def TameInv (P : PeelPar n) (W : ℚ) (Θ B : List (QVec n)) (k : ℕ) (h : Hist (QVec n)) : Prop :=
  (roundDesk P W Θ B k).Inv P (latL Θ) h ∧ PeelTame (sizeIn W Θ k) P (roundDesk P W Θ B k) h

/-- The matrices on which Peel runs `𝒜` have size at most `s`. -/
def PeelInputs (P : PeelPar n) (W : ℚ) (Θ B : List (QVec n)) (k s : ℕ) : Prop :=
  ∀ h ς, TameInv P W Θ B k h → leafCount (chol (gramL (sideBasis Θ h ς)) (5 * n)) ≤ s

theorem PeelInputs.mono {s s' : ℕ} (h : PeelInputs P W Θ B k s) (le : s ≤ s') : PeelInputs P W Θ B k s' :=
  fun _ _ tame => (h _ _ tame).trans le

namespace PeelOk

variable (ok : PeelOk P W Θ B k)
include ok

private theorem two_le : 2 ≤ n := by
  have ranks := ok.valid.ranks
  omega

private theorem apt :
    (roundDesk P W Θ B k).Apt P (P.w + k) (epsB n) (2⁻¹ ^ (5 * n)) (latL Θ) (maxGramSchmidtNorm (fam B)) where
  valid := ok.valid
  sound := sound_rat ok.indep ok.len ok.basis
  near := near_roundDesk ok.valid (one_pos.trans_le ok.one_le) ok.indep ok.len ok.w k

private theorem sizeBound : SizeBound (sizeIn W Θ k) P (P.w + k) Θ := by
  have w : P.w ≤ wAbove W := by logs [ok.w, ok.one_le, wAbove]
  have det : |logb 2 (covolume (latL Θ))| ≤ leafCount (detSq Θ) := by
    simpa [detSq_eq ok.indep, logb_pow] using abs_logb_le (detSq_pos ok.indep)
  have size : leafCount (rowsOf Θ) ≤ sizeIn W Θ k ∧ leafCount (rowsOf (dualL Θ)) ≤ sizeIn W Θ k ∧
      leafCount (detSq Θ) ≤ sizeIn W Θ k ∧ wAbove W + k ≤ sizeIn W Θ k := by
    unfold sizeIn
    omega
  obtain ⟨basis, dual, gram, width⟩ := size
  replace width : (wAbove W + k : ℝ) ≤ sizeIn W Θ k := mod_cast width
  exact ⟨(Ht.of_leafCount _).mono basis, (Ht.of_leafCount _).mono dual, det.trans (mod_cast gram),
    by linarith [k.cast_nonneg (α := ℝ)], by linarith⟩

private theorem full : Indep Θ ∧ Θ.length = n := ⟨ok.indep, ok.len⟩

private theorem indep_side (hh : Held toSpace (latL Θ) h) (ς) : Indep (sideBasis Θ h ς) :=
  (isBasis_sideBasis ok.indep ok.len hh ς).indep

/-- `det M^* = 1/det M` -/
private theorem detSq_dual (hh : Held toSpace (latL Θ) h) :
    detSq (sideBasis Θ h false) = (detSq (sideBasis Θ h true))⁻¹ := by
  have side (ς) : latL (sideBasis Θ h ς) = _ := (isBasis_sideBasis ok.indep ok.len hh ς).spannedLattice_eq
  have isLat := (hh.defined.block_spec ok.indep.isLat).1
  rw [← Rat.cast_inj (α := ℝ), Rat.cast_inv, detSq_eq (ok.indep_side hh _), detSq_eq (ok.indep_side hh _), side, side,
    covol_side isLat, covol_side isLat, ← inv_pow]
  rfl

/-- The input `B` and `Θ` are bases of the same lattice. -/
private theorem spanZ_eq : listSpan ℤ B = listSpan ℤ Θ := by
  ext v
  rw [mem_spanZ, mem_spanZ, show latL B = latL Θ from ok.basis.spannedLattice_eq]

private theorem isSat_held (hh : Held toSpace (latL Θ) h) : IsSaturated (latL (h.held true)) (latL B) := by
  rw [show latL B = latL Θ from ok.basis.spannedLattice_eq]
  exact (hh.chain ok.indep.isLat true).1.trans (isSat_blockTop ..)

/-- In steps 2 and 3 the rank of the block lies between `1` and `r₁`. -/
private theorem rank_mem (hh : (roundDesk P W Θ B k).Inv P (latL Θ) h) (second : ¬P.r₁ < n - h.length) (ς) :
    1 ≤ (sideBasis Θ h ς).length ∧ (sideBasis Θ h ς).length ≤ P.r₁ := by
  have ranks := ok.valid.ranks
  have le := hh.le
  have len : (sideBasis Θ h ς).length = _ := ok.apt.sound.length_side hh.held (ok.apt.sound.side h ς hh.held)
  omega

private theorem kleinOk (hh : (roundDesk P W Θ B k).Inv P (latL Θ) h) (go : rstar P.nb ≤ n - h.length)
    (hς : P.r₁ < n - h.length → ς = true) (o : ((roundDesk P W Θ B k).basis (ratSubs 𝒜 W) P h ς).Out ans (some C)) :
    Draw.KleinOk C ((roundDesk P W Θ B k).widthAt P h ς) 0 := by
  have ranks := ok.valid.ranks
  have hC := (hh.out_basis ok.apt.sound hς o).1
  have len := ok.apt.sound.length_side hh.held hC
  exact P03.kleinOk hC.indep (List.ne_nil_of_length_pos (by omega)) (by omega)
    (ok.apt.le_width ok.gs hh (by omega) hς o)

private theorem norm_le {x} (hh : (roundDesk P W Θ B k).Inv P (latL Θ) h)
    (o : (roundDesk P W Θ B k).Draws (ratSubs 𝒜 W) P ans h ς C x) :
    Short P W Θ B k h ς ((roundDesk P W Θ B k).rep h ς x) := by
  have basis := (hh.out_basis ok.apt.sound (Desk.sign_first · o.sign) o.basis).1
  have drawn : h.drawn toSpace ς ((roundDesk P W Θ B k).rep h ς x) = toSpace x :=
    (ok.apt.sound.rep hh.held (basis.spannedLattice_eq.le o.prim.mem)).2
  rw [Short, drawn]
  have klein := ok.kleinOk hh o.go (Desk.sign_first · o.sign) o.basis
  exact (sure_draw klein ok.two_le x o.draw).trans
    (mul_le_mul_of_nonneg_right (cube_le (Nat.le_add_left ..)) (mod_cast klein.pos.le))

private theorem tame_step {h' stop} (hh : TameInv P W Θ B k h)
    (o : (roundDesk P W Θ B k).Moves (ratSubs 𝒜 W) P ans stop h (.inl h')) :
    TameInv P W Θ B k h' ∧ h'.length = h.length + 1 ∧ h.length < n := by
  obtain ⟨ς, C, x, rfl, o⟩ := o
  have go : rstar P.nb ≤ n - h.length := o.go
  have rank : 16 ≤ rstar P.nb := sixteen_le_rstar _
  exact ⟨⟨hh.1.draws ok.apt.sound o, hh.2, ok.norm_le hh.1 o⟩, rfl, by omega⟩

end PeelOk

end

variable {S : Γ.ι → Interface} [∀ i, HasCoins (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {𝒜 : ∀ i r, QMat r → Alg (S i) (Option (Fin r → QVec r))} {P : ∀ i, PeelPar (n i)}

private theorem of_filter {α : Type} {c : α → Prop} {_ : DecidablePred c} {o : Option α} {a}
    (e : o.filter (c ·) = some a) : c a := of_decide_eq_true (Option.filter_eq_some_iff.1 e).2

/-- Only `Θ` and bounds for `w` and `t₊` are given. -/
structure PeelSmall (Γ : Ctx) {n : Γ.ι → ℕ} (P : ∀ i, PeelPar (n i)) (W : Γ.ι → ℚ) (Θ B : ∀ i, List (QVec (n i)))
    (k : Γ.ι → ℕ) : Prop where
  hn : PolyU Γ n
  hk : PBd Γ k
  hw : PBd Γ fun i => wAbove (W i)
  hΘ : Poly Γ Θ
  ok : ∀ i, PeelOk (P i) (W i) (Θ i) (B i) (k i)

namespace PeelSmall

variable (F : PeelSmall Γ P W Θ B k)
include F

/-- The histories have polynomial size. -/
private theorem small : Small Γ (fun i => Hist (QVec (n i))) fun i => TameInv (P i) (W i) (Θ i) (B i) (k i) := by
  have ⟨hn, hk, hw, hΘ, _⟩ := F
  have indep i := (F.ok i).indep
  have hdual := poly_dualL hn hΘ
  have dual := (poly_rowsOf hdual).leafCount
  have gram : PBd Γ fun i => leafCount (detSq (Θ i)) := (Poly.det (.const 1) (poly_gramL hΘ)).leafCount
  have hm : PBd Γ fun i => 2 * (n i * n i + n i * ((n i + 1) * ((n i + 3) * sizeIn (W i) (Θ i) (k i)))) := by
    simp only [sizeIn]
    poly
  have vec := (small_short_pow hn.bd hΘ.leafCount hm).or (small_short_pow hn.bd hdual.leafCount hm)
  refine (((Small.bool (P := fun _ _ => True)).prod vec).list hn.bd).mono fun i h ⟨inv, tame⟩ => ?_
  have ok := F.ok i
  have len : h.length ≤ n i := by
    have le := inv.le
    have ranks := ok.valid.ranks
    omega
  refine ⟨len, fun ⟨ς, v⟩ hp => ⟨trivial, ?_⟩⟩
  have sized := tame.sized ok.indep ok.len ok.apt.near ok.sizeBound inv.held inv.kept len _ hp
  cases ς
  exacts [.inr sized, .inl sized]

/-- Appendix B.3, «Sizes»: the inputs of `𝒜`. -/
theorem exists_input : ∃ s, PBd Γ s ∧ ∀ i, PeelInputs (P i) (W i) (Θ i) (B i) (k i) (s i) := by
  let I i (x : Hist (QVec (n i)) × Bool) := TameInv (P i) (W i) (Θ i) (B i) (k i) x.1
  have states : Small Γ _ I := (F.small.prod (Small.bool (P := fun _ _ => True))).mono fun _ _ tame => ⟨tame, trivial⟩
  have hn : PolyU (Γ.ext _ I) fun p => n p.1 := F.hn.weaken
  have side : Poly (Γ.ext _ I) fun p => sideBasis (Θ p.1) p.2.1.1 p.2.1.2 :=
    poly_sideBasis hn Poly.var.fst (fun _ => (F.ok _).full) (·.2.2.1.held) F.hΘ.weaken Poly.var.snd
  have matrix : Poly (Γ.ext _ I) fun p => chol (gramL (sideBasis (Θ p.1) p.2.1.1 p.2.1.2)) (5 * n p.1) :=
    have indep (p : (Γ.ext _ I).ι) := (F.ok _).indep_side p.2.2.1.held p.2.1.2
    poly_cholBelow (by poly) (poly_gramL side) fun p => (indep p).posDef
  obtain ⟨s, hs, le⟩ := matrix.leafCount.of_ext states
  exact ⟨s, hs, fun i h ς tame => le i (h, ς) tame⟩

/-- The outputs of Peel. -/
private theorem exists_output : ∃ s, PBd Γ s ∧ ∀ i h C, TameInv (P i) (W i) (Θ i) (B i) (k i) h →
    (roundDesk (P i) (W i) (Θ i) (B i) (k i)).Ends (ratSubs (𝒜 i) (W i)) (P i) (latL (Θ i)) (ans i) h C →
      leafCount ((roundDesk (P i) (W i) (Θ i) (B i) (k i)).lifts h C) ≤ s i := by
  let Δ := Γ.ext _ fun i => TameInv (P i) (W i) (Θ i) (B i) (k i)
  let D (p : Δ.ι) := sideBasis (Θ p.1) p.2.1 true
  let M (p : Δ.ι) := chol (gramL (D p)) (5 * n p.1)
  let U (p : Δ.ι) (v : Fin (D p).length → QVec (D p).length) := List.ofFn fun j => back (D p) (M p) (v j)
  let Read (p : Δ.ι) (v : Fin (D p).length → QVec (D p).length) :=
    leafCount v ≤ Common.solBd (wAbove (W p.1)) (M p) ∧ IsFull (latL (D p)) (fam (U p v))
  have hn : PolyU Δ fun p => n p.1 := F.hn.weaken
  have indep (p : Δ.ι) : Indep (D p) := (F.ok _).indep_side p.2.2.1.held true
  have hD : Poly Δ D := poly_sideBasis hn .var (fun _ => (F.ok _).full) (·.2.2.1.held) F.hΘ.weaken (.const true)
  have rank := (PolyEnum.fin hD.un_length).un
  have hM : Poly Δ M :=
    poly_cholBelow (by poly) (poly_gramL hD) fun p => (indep p).posDef
  have answers : Small Δ _ Read := .of_le (Common.pbd_solBd F.hw.weaken hM.leafCount) fun _ _ => And.left
  have hU : Poly (Δ.ext _ Read) fun q => U q.1 q.2.1 := by poly
  have last := poly_basisFrom_of_isFull hn.weaken hD.weaken hU (fun q => indep q.1) (·.2.2.2)
  have basis (q : (Δ.ext _ Read).ι) :
      IsBasis (fam (basisFrom (D q.1) (U q.1 q.2.1))) (block (latL (Θ q.1.1)) (histR q.1.2.1)) :=
    have ⟨indep, spans⟩ := ((F.ok _).apt.sound.ofFull _ _ (indep q.1) q.2.2.2).1
    ⟨indep, spans.trans ((F.ok _).apt.sound.side _ true q.1.2.2.1.held).spannedLattice_eq⟩
  have output : Poly (Δ.ext _ Read) fun q => (roundDesk (P q.1.1) (W q.1.1) (Θ q.1.1) (B q.1.1) (k q.1.1)).lifts q.1.2.1
      (basisFrom (D q.1) (U q.1 q.2.1)) :=
    (poly_sizeReduced hn.weaken (poly_ordered hn.weaken Poly.var.weaken
      (poly_spanZ hn.weaken F.hΘ.weaken⁺) last) fun q =>
        ((F.ok _).apt.sound.ordered q.1.2.2.1.held (basis q)).1.indep).congr fun _ => out_reduce.val_eq.symm
  obtain ⟨_, bound, le⟩ := output.leafCount.of_ext answers
  obtain ⟨s, hs, le'⟩ := bound.of_ext F.small
  refine ⟨s, hs, fun i h C tame ends => ?_⟩
  obtain ⟨_, ⟨_, matrix, o, -, out⟩, full, rfl, -⟩ := Desk.out_withSivp ends.out
  obtain rfl := sure_cholText (indep ⟨i, h, tame⟩).posDef _ matrix
  simp only [Alg.bind_eq, Alg.out_step_bind, Alg.out_step] at out
  obtain ⟨v, read, rfl⟩ := Option.map_eq_some_iff.1 out.symm
  exact (le ⟨i, h, tame⟩ v ⟨(of_filter read :), full⟩).trans (le' ..)

/-- Appendix B.3, «Sizes»: the inputs of `𝒜` and the output of Peel have size polynomial in `w`, `t₊` and the size of
`Θ`. -/
theorem sizes : ∃ s, PBd Γ s ∧ ∀ i,
    let t := (roundDesk (P i) (W i) (Θ i) (B i) (k i)).peel (ratSubs (𝒜 i) (W i)) (P i)
    (t.Sure (ans i) fun o => ∀ A ∈ o, leafCount A ≤ s i) ∧ ∀ ok, (∀ m, (Common.tosses m).Asks (ans i) ok) →
      (∀ r M, Common.HasIndependentColumns M → 1 ≤ r → r ≤ (P i).r₁ → leafCount M ≤ s i → (𝒜 i r M).Asks (ans i) ok) →
        t.Asks (ans i) ok := by
  obtain ⟨s, hs, input⟩ := F.exists_input
  obtain ⟨s', hs', output⟩ := F.exists_output (𝒜 := 𝒜) (ans := ans)
  refine ⟨_, hs.max hs', fun i => ⟨?_, fun ok coins calls => ?_⟩⟩ <;> have ⟨valid, sound, _⟩ := (F.ok i).apt
  · refine Desk.sure_peel (sound.run_sure (R := Short _ _ _ _ _) valid fun _ _ _ _ => (F.ok i).norm_le)
      fun o ho A e => ?_
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (output i _ _ ⟨(ho p hp).1.inv, (ho p hp).2⟩ (ho p hp).1).trans (le_max_right ..)
  · refine (sound.abides_run (R := Short _ _ _ _ _) valid (fun _ _ _ _ => (F.ok i).norm_le) (fun _ _ => .coined coins)
      (fun _ => .bind (.coined coins) fun _ _ => .pure) fun h ς inv tame second => .bind .none
        fun M matrix => .bind ?_ fun _ _ => .step_bind .step).asks.bind fun o _ => .step_bind ?_
    swap
    · cases o
      exacts [.pure, .bind .none fun _ _ => .step]
    obtain rfl := sure_cholText (Indep.posDef (sound.side h ς inv.held).indep) M matrix
    obtain ⟨pos, le⟩ := (F.ok i).rank_mem inv second ς
    exact calls _ _ (isBasis_chol (sound.side h ς inv.held).indep (by have := (F.ok i).two_le; omega)) pos le
      ((input i h ς ⟨inv, tame⟩).trans (le_max_left ..))

end PeelSmall

/-! ## The running time -/

variable [∀ i, InterfaceCode (S i)]

/-- The input of Peel and what belongs to `Θ` and to the parameters are at hand, and the coins and `𝒜`, on inputs of
size at most `s`, take polynomial time. -/
structure PeelFast (Γ : Ctx) {n : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, HasCoins (S i)]
    (ans : ∀ i, AllowedAnswers (S i)) (𝒜 : ∀ i r, QMat r → Alg (S i) (Option (Fin r → QVec r))) (P : ∀ i, PeelPar (n i))
    (W : Γ.ι → ℚ) (Θ B : ∀ i, List (QVec (n i))) (k s : Γ.ι → ℕ) : Prop where
  kept : BasisAtHand Γ Θ
  det : Poly Γ fun i => detSq (Θ i)
  least : Poly Γ fun i => rstar (P i).nb
  omega : Poly Γ fun i => omegaAbove (P i).nb (5 * n i)
  base : Poly Γ fun i => uBase (rstar (P i).nb) (W i) (W i * 4 ^ k i) (Θ i)
  hr : Poly Γ fun i => (P i).r₁
  hk : PolyU Γ k
  hW : Poly Γ W
  hB : Poly Γ B
  ok : ∀ i, PeelOk (P i) (W i) (Θ i) (B i) (k i)
  coins : QuickCoins Γ ans
  inputs : ∀ i, PeelInputs (P i) (W i) (Θ i) (B i) (k i) (s i)
  sivp : Brisk (Γ.ext (fun _ => Σ r, QMat r) fun i x =>
    (Common.HasIndependentColumns x.2 ∧ 1 ≤ x.1 ∧ x.1 ≤ (P i).r₁) ∧ leafCount x.2 ≤ s i) (fun p => ans p.1) fun p =>
      𝒜 p.1 p.2.1.1 p.2.1.2

namespace PeelFast

variable {z : Γ.ι → ℕ} (F : PeelFast Γ ans 𝒜 P W Θ B k z)
include F

local_rules [le] PeelFast

private theorem hn : PolyU Γ n := F.kept.dim

private theorem toSmall : PeelSmall Γ P W Θ B k :=
  ⟨F.hn, F.hk.bd, ((QL.Poly.const 4).un_clog F.hW.rat_natCeil).bd, F.kept.basis, F.ok⟩

/-- `𝒜` is run on the matrix of Lemma B.1, and its output is carried back. -/
private theorem sivpVia (hC : Poly Γ C) (gram : Poly Γ fun i => gramL (C i)) (ind : ∀ i, Indep (C i))
    (rank : ∀ i, 1 ≤ (C i).length ∧ (C i).length ≤ (P i).r₁)
    (short : ∀ i, leafCount (chol (gramL (C i)) (5 * n i)) ≤ z i) :
    Brisk Γ ans fun i => sivpVia (𝒜 i) (W i) (C i) := by
  have hn := F.hn
  have order := PolyEnum.fin hC.un_length
  refine (brisk_cholText order (by poly) gram fun i => (ind i).posDef).bind ?_
  enter M hM computed
  have basis (i) : Common.HasIndependentColumns (M i) :=
    sure_cholText (ind i).posDef _ (computed i) ▸ isBasis_chol (ind i) (by have := (F.ok i).two_le; omega)
  have call : Brisk Γ ans fun i => 𝒜 i (C i).length (M i) :=
    F.sivp.le (Ctx.Le.refl.cut (x := fun i => ⟨(C i).length, M i⟩)
      (.sigma_mk (τ := fun _ r => QMat r) hC.list_length hM) fun i =>
        ⟨⟨basis i, rank i⟩, sure_cholText (ind i).posDef _ (computed i) ▸ short i⟩)
  have read := Common.polyU_solBd ((QL.Poly.const 4).un_clog F.hW.rat_natCeil) hM
  exact call.bind (.bind (.step _ (Common.poly_clip' read.weaken .var)) (.step _ (.option_map .var (by poly))))

private theorem withSivp {a b : Γ.ι → ℚ} (hC : Poly Γ C) (gram : Poly Γ fun i => gramL (C i)) (ha : Poly Γ a)
    (hb : Poly Γ b) (ind : ∀ i, Indep (C i)) (rank : ∀ i, 1 ≤ (C i).length ∧ (C i).length ≤ (P i).r₁)
    (short : ∀ i, leafCount (chol (gramL (C i)) (5 * n i)) ≤ z i) :
    Brisk Γ ans fun i =>
      (roundDesk (P i) (W i) (Θ i) (B i) (k i)).withSivp (ratSubs (𝒜 i) (W i)) (C i) (a i) (b i) := by
  refine (F.sivpVia hC gram ind rank short).bind
    (.step_let (Poly.option_filter .var (Poly.isFull hC.weaken⁺ .var fun _ => ind _)) ?_)
  enter found hfound returned, o ho filtered
  have full (i) : ∀ v ∈ o i, IsFull (latL (C i)) (fam v) := fun v hv => (of_filter ((filtered i).symm.trans hv) :)
  have indep {i C'} (e : (o i).map (basisFrom (C i)) = some C') : Indep C' := by
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ((F.ok i).apt.sound.ofFull _ v (ind i) (full i v hv)).1.indep
  refine .step_let (.option_map ho (poly_basisFrom_of_gram F.hn.weaken hC.weaken gram.weaken .var (fun _ => ind _)
    fun p => full _ _ p.2.2)) (.step _ (Poly.option_filter .var ?_))
  refine ((ha.weaken.weaken.rat_mul (poly_gsMaxSq .var fun p => indep (p.1.2.2.symm.trans p.2.2))).rat_le
    hb.weaken⁺).congr_iff fun p => ?_
  rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, (indep (p.1.2.2.symm.trans p.2.2)).gsMaxSq_eq]
  rfl

variable (hh : Poly Γ h) (tame : ∀ i, TameInv (P i) (W i) (Θ i) (B i) (k i) (h i))
include hh tame

omit tame in
private theorem along (ς : Bool) : Poly Γ fun i => 1 - projL ((h i).held ς) :=
  poly_one_sub_projL F.hn (Hist.held.poly hh (.const ς))

private theorem side (ς : Bool) (along : Poly Γ fun i => 1 - projL ((h i).held ς))
    (other : Poly Γ fun i => 1 - projL ((h i).held (!ς))) : Poly Γ fun i => sideBasis (Θ i) (h i) ς := by
  refine poly_sideBasis_of F.hn hh (fun i => (F.ok i).full) (fun i => (tame i).1.held) (.const ς) ?_ along other
  cases ς
  exacts [F.kept.dualRows.rows.ofFn_fun, F.kept.basis]

private theorem drawStep {s : Γ.ι → ℚ} {ς : Bool} (along : Poly Γ fun i => 1 - projL ((h i).held ς)) (hC : Poly Γ C)
    (hs : Poly Γ s) (ok : ∀ i, Draw.KleinOk (C i) (s i) 0) : Brisk Γ ans fun i =>
      (roundDesk (P i) (W i) (Θ i) (B i) (k i)).drawStep (ratSubs (𝒜 i) (W i)) (h i) ς (C i) (s i) := by
  have lattice : Poly Γ fun i => listSpan ℤ (sideL (Θ i) ς) := by
    cases ς
    exacts [F.kept.dual, F.kept.lattice]
  have hn := F.hn
  have draw :=
    (Draw.swift_klein' hn hC hs (poly_zero hn) (p := fun i => 5 * n i) (by poly) ok).coined F.coins
  refine draw.bind (.bind (.step _ (@Poly.decide _ _ (_) (poly_isPrim hn.weaken hC.weaken .var)))
    (.ite Poly.var.eq_true ?_ (.pure (.inr .none))))
  enter x hx drawn, b hb checked, prim
  keep lift := poly_liftQ hn hn lattice along hx
  exact (brisk_shorten hn hh (fun _ => (F.ok _).full) (fun _ => (tame _).1.held) (.const ς) lift along).compute.bind
    (.step _ (.inl (.cons ((QL.Poly.const ς).mk .var) hh.weaken)))

private theorem stepOne :
    Brisk Γ ans fun i => (roundDesk (P i) (W i) (Θ i) (B i) (k i)).stepOne (ratSubs (𝒜 i) (W i)) (P i) (h i) := by
  have width : Poly Γ fun i => (roundDesk (P i) (W i) (Θ i) (B i) (k i)).first (h i) := by
    have ⟨hn, hk, hW⟩ := And.intro F.hn (And.intro F.hk F.hW)
    have top := rad_nd_of F.kept.basis F.kept.indep F.det
    simp only [roundDesk, Desk.rat, ratRules]
    poly
  refine .step_bind hh (.ite (F.hr.nat_lt (F.hn.toPoly.nat_sub hh.list_length)) ?_ (.pure (.inr hh.weakenSub.some)))
  enter first
  have along := F.along hh true
  have quot := brisk_quotientText_of F.hn F.hB (Hist.held.poly hh (.const true)) (fun i => (F.ok i).basis.indep)
    (fun i => indep_held (F.ok i).indep (tame i).1.held _) (fun i => (F.ok i).isSat_held (tame i).1.held) along
    (F.kept.lattice.congr fun i => (F.ok i).spanZ_eq.symm)
  refine .bind (.compute (quot.bind (.pure Poly.var.fst))) ?_
  enter C hC computed
  keep hC
  keep width
  refine F.drawStep hh tame along hC width fun i => ?_
  rw [← Desk.widthAt_first (first i) true]
  exact (F.ok i).kleinOk (ans := ans i) (𝒜 := 𝒜 i) (tame i).1 ((F.ok i).valid.rstar_le.trans (first i).le)
    (fun _ => rfl) (by simpa [Desk.basis, first i] using computed i)

/-- A dual or a primal step, when the basis of the dual or of the block is at hand, with its Gram matrix and
determinant. -/
private theorem sideStep {ς : Bool} (along : Poly Γ fun i => 1 - projL ((h i).held ς))
    (side : Poly Γ fun i => sideBasis (Θ i) (h i) ς) (gram : Poly Γ fun i => gramL (sideBasis (Θ i) (h i) ς))
    (det : Poly Γ fun i => detSq (sideBasis (Θ i) (h i) ς)) (second : ∀ i, ¬(P i).r₁ < n i - (h i).length)
    (go : ∀ i, rstar (P i).nb ≤ n i - (h i).length) :
    Brisk Γ ans fun i => (roundDesk (P i) (W i) (Θ i) (B i) (k i)).sideStep (ratSubs (𝒜 i) (W i)) (h i) ς
      (sideBasis (Θ i) (h i) ς) := by
  have indep i := (F.ok i).indep_side (tame i).1.held ς
  have width : Poly Γ fun i => (roundDesk (P i) (W i) (Θ i) (B i) (k i)).width (h i) ς (sideBasis (Θ i) (h i) ς) := by
    have ⟨hn, hW⟩ := And.intro F.hn F.hW
    have block := rad_nd_of side indep det
    simp only [roundDesk, Desk.rat, ratRules]
    poly
  keep width
  refine (F.withSivp side gram F.omega width indep (fun i => (F.ok i).rank_mem (tame i).1 (second i) ς)
    fun i => F.inputs i _ ς (tame i)).bind (.option_elim .var (.pure (.inr .none)) ?_)
  enter o ho computed, C hC found
  refine F.drawStep hh tame along hC width fun i => ?_
  have basis : ((roundDesk (P i) (W i) (Θ i) (B i) (k i)).basis (ratSubs (𝒜 i) (W i)) (P i) (h i) ς).Out (ans i)
      (some (C i)) := by
    rw [Desk.basis, ite_eq_right (second i), Desk.widthAt_second (second i), ← found i]
    exact computed i
  have klein := (F.ok i).kleinOk (tame i).1 (go i) (absurd · (second i)) basis
  rwa [Desk.widthAt_second (second i)] at klein

private theorem stepTwo (second : ∀ i, ¬(P i).r₁ < n i - (h i).length) :
    Brisk Γ ans fun i => (roundDesk (P i) (W i) (Θ i) (B i) (k i)).stepTwo (ratSubs (𝒜 i) (W i)) (P i) (h i) := by
  refine .step_bind hh (.ite (F.least.nat_le (F.hn.toPoly.nat_sub hh.list_length)) ?_
    (.pure (.inr hh.weakenSub.some)))
  enter go
  have alongPrimal := F.along hh true
  have alongDual := F.along hh false
  keep block := F.side hh tame true alongPrimal alongDual
  have gram := poly_gramL block
  have det : Poly Γ fun i => detSq (sideBasis (Θ i) (h i) true) := .det (.const 1) gram
  have prob : Poly Γ fun i => (roundDesk (P i) (W i) (Θ i) (B i) (k i)).prob (h i) (sideBasis (Θ i) (h i) true) := by
    have hn := F.hn
    have gap := poly_uGap hn F.base block det
    simp only [roundDesk, Desk.rat, ratRules]
    poly
  keep prob
  have coin := (Draw.swift_bern prob (p := fun i => 5 * n i) (by have := F.hn; poly)).coined F.coins
  refine .bind (coin.bind (.pure Poly.var.bool_not)) (.step_bind .var (.ite Poly.var.eq_true ?_ ?_))
  · enter ς hς flipped, primal
    exact F.sideStep hh tame alongPrimal block gram det second go
  · enter ς hς flipped, dual
    keep dualBasis := F.side hh tame false alongDual alongPrimal
    have dualGram := poly_gramL dualBasis
    exact F.sideStep hh tame alongDual dualBasis dualGram
      (det.rat_inv.congr fun i => ((F.ok i).detSq_dual (tame i).1.held).symm) second go

private theorem stepThree (stop : ∀ i, ¬rstar (P i).nb ≤ n i - (h i).length) :
    Brisk Γ ans fun i => (roundDesk (P i) (W i) (Θ i) (B i) (k i)).stepThree (ratSubs (𝒜 i) (W i)) (h i) := by
  have indep i := (F.ok i).indep_side (tame i).1.held true
  have rank i := (F.ok i).rank_mem (tame i).1 (by have := stop i; have := (F.ok i).valid.rstar_le; omega) true
  have along := F.along hh true
  keep side := F.side hh tame true along (F.along hh false)
  have gram := poly_gramL side
  have bound : Poly Γ fun i => leading (W i * normalizedDet (latL (sideBasis (Θ i) (h i) true)) ^ 2) (5 * n i) := by
    have hn := F.hn
    have det : Poly Γ fun i => detSq (sideBasis (Θ i) (h i) true) := .det (.const 1) gram
    exact Poly.leading ((PolyRad.ratCast F.hW).mul ((rad_nd_of side indep det).pow (.un_const 2))) (by poly)
  keep bound
  have last := (F.withSivp side gram (.const 1) bound indep rank fun i => F.inputs i _ true (tame i)).congr fun _ =>
    congrArg (Desk.withSivp _ _ _ · _) Rat.cast_one
  exact last.bind (.pure (.option_map .var (hh.weaken.weaken.mk .var)))

omit hh tame

/-- A loop of Peel, followed by `t`. -/
private theorem loop {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Hist (QVec (n i)) → Alg (S i) (Option (β i))}
    {b : ∀ i, Hist (QVec (n i)) → Alg (S i) (Hist (QVec (n i)) ⊕ Option (Hist (QVec (n i))))}
    {I stop : Γ.ι → ℕ → Prop} (hh : Poly Γ h)
    (start : ∀ i, TameInv (P i) (W i) (Θ i) (B i) (k i) (h i) ∧ I i (h i).length) (hI : ∀ i l, I i l → I i (l + 1))
    (moves : ∀ i (h : Hist _), I i h.length → Alg.Abides (ans i) ⊤ (b i h)
      ((roundDesk (P i) (W i) (Θ i) (B i) (k i)).Moves (ratSubs (𝒜 i) (W i)) (P i) (ans i) (stop i h.length) h))
    (hb : Brisk (Γ.ext _ fun i h => TameInv (P i) (W i) (Θ i) (B i) (k i) h ∧ I i h.length) (fun p => ans p.1)
      fun p => b p.1 p.2.1)
    (ht : Brisk (Γ.ext _ fun i h => TameInv (P i) (W i) (Θ i) (B i) (k i) h ∧ stop i h.length) (fun p => ans p.1)
      fun p => t p.1 p.2.1) : Brisk Γ ans fun i => (Alg.loop (b i) (h i)).andThen (t i) := by
  have ends i o (out : (Alg.loop (b i) (h i)).Out (ans i) o) h' (e : o = some h') :
      TameInv (P i) (W i) (Θ i) (B i) (k i) h' ∧ stop i h'.length :=
    have ⟨inv, all, stop⟩ := ((F.ok i).apt.sound.abides_loop (fun h _ _ => moves i h) (hI i)
      (fun _ _ _ _ => (F.ok i).norm_le) ⟨(start i).1.1, (start i).1.2, (start i).2⟩).sure _ out h' e
    ⟨⟨inv, all⟩, stop⟩
  refine .andThen (.resize (.loop_measure _ (fun i h => n i - h.length) hh hb
    (F.toSmall.small.mono fun _ _ => And.left) F.hn.bd.sub start fun i h h' inv o => ?_)
    (F.toSmall.small.option.mono fun i o out h' e => (ends i o out h' e).1))
    (ht.le (Ctx.Le.refl.ext.cut .var fun ⟨i, h, o⟩ => ends i _ o h rfl))
  obtain ⟨tame, len, lt⟩ := (F.ok i).tame_step inv.1 ((moves i h inv.2).sure _ o)
  exact ⟨⟨tame, len ▸ hI i _ inv.2⟩, by omega⟩

/-- Appendix B.3: under the rules, Peel runs in polynomial time, if `𝒜` does. -/
theorem peel : Brisk Γ ans fun i => (roundDesk (P i) (W i) (Θ i) (B i) (k i)).peel (ratSubs (𝒜 i) (W i)) (P i) := by
  have run : Brisk Γ ans fun i => (roundDesk (P i) (W i) (Θ i) (B i) (k i)).runFrom (ratSubs (𝒜 i) (W i)) (P i) [] := by
    refine F.loop (I := ⊤) (stop := fun i l => ¬(P i).r₁ < n i - l) .nil
      (fun i => ⟨⟨.nil (F.ok i).valid, trivial⟩, trivial⟩) (fun _ _ => id)
      (fun i _ _ => Desk.abides_stepOne (fun _ _ _ _ => trivial) (F.ok i).valid.rstar_le) (by poly [stepOne]) ?_
    exact (F.le Ctx.Le.refl.ext).loop (I := fun p l => ¬(P p.1).r₁ < n p.1 - l)
      (stop := fun p l => ¬rstar (P p.1).nb ≤ n p.1 - l) .var (·.2.2) (by omega)
      (fun _ _ => Desk.abides_stepTwo (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) fun _ _ _ => trivial)
      (by poly [stepTwo]) (by poly [stepThree])
  have ends {i o p} (out : ((roundDesk (P i) (W i) (Θ i) (B i) (k i)).runFrom (ratSubs (𝒜 i) (W i)) (P i) []).Out
      (ans i) o) (hp : o = some p) := ((F.ok i).apt.sound.run_sure (R := ⊤) (F.ok i).valid (fun _ _ _ _ _ _ => trivial)
        o out p hp).1
  refine run.bind (.bind (.step _ (.option_map .var (poly_ordered F.hn.weaken.weaken Poly.var.fst
    F.kept.lattice.weaken⁺ Poly.var.snd)))
    (.option_elim .var (.pure .none) (.bind (.compute (brisk_reduce F.hn.weaken.weaken.weaken .var
      fun ⟨⟨⟨i, o, out⟩, _, step⟩, A, e⟩ => ?_)) (.step _ (.some .var)))))
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ((Alg.out_step.1 step).symm.trans e)
  exact ((F.ok i).apt.sound.ordered (ends out hp).inv.held (ends out hp).basis).1.indep

end PeelFast

end QL.P03
