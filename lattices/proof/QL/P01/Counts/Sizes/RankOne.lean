/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Steps.Round
import QL.P01.Data.Invariants
import QL.Poly.Tactic.Reuse.Keep
import QL.Comb.List.Split

/-! # Steps and bit lengths in the algorithm for lattices of rank one (Proposition D.4 for Proposition 19.7) -/

public section

namespace QL

set_option linter.unusedSectionVars false

open Matrix Alg Real

namespace LatData

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] (L : LatData (EN k) ι)
  {S : NLat (EN k) ι}

theorem dyadic_rankOneBound [Unique ι] : ∀ j, Dyadic (8 * Fintype.card ι) (L.rankOneBound j)
  | 0 => L.near_seedBound.pow.dyadic (by simp)
  | j + 1 => ⟨5, simExp _ + 2, by simp, by
    rw [rankOneBound, rootErr, nearRho, simeq, zpow_add₀ two_ne_zero]; norm_num; ring⟩

/-- The output of Proposition 19.7 is a form of the kind that loops pass on. -/
theorem rankOne_tidy [Unique ι] (hS : S.toHermitianLattice = L.lat) : Sure ⊤ L.rankOne S.Tidy := by
  refine L.rankOne_abides.sure.mono ?_
  rintro _ ⟨p, h, rfl⟩
  refine ⟨?_, .inl (by rw [S.over.unique (hS ▸ L.over)]; rfl)⟩
  change Dyadic _ p.2.2
  rw [h.eq]
  exact L.dyadic_rankOneBound _

theorem rankOne_neat [Unique ι] (hS : S.toHermitianLattice = L.lat) {y : ℕ}
    (hy : 2 * L.lat.deg + cphi (2 ^ k) ≤ y * Real.log 2) :
    Sure ⊤ L.rankOne (S.Neat y) := fun c o => by
  obtain ⟨maj, le⟩ := L.rankOne_isMajorized hS c o
  have := (Real.log_le_iff_le_exp (mod_cast maj.s_pos)).1 (le.trans hy)
  rw [Real.exp_nat_mul, Real.exp_log two_pos] at this
  exact ⟨L.rankOne_tidy hS c o, maj, mod_cast this⟩

/-- Proof of D.4, Step 1: `|log s_(i+1)| ≤ log 80 + ϑ₀ + |log s_i| / 2` bounds the logarithms of the numbers `s_i`. -/
theorem abs_log_rankOneBound_le :
    ∀ j, |log (L.rankOneBound j)| ≤ |log L.seedBound| + 2 * (log 20 + log 4 + theta0 (2 ^ k))
  | 0 => le_add_of_nonneg_right (by have := two_le_theta0 (N := 2 ^ k) Nat.one_le_two_pow; positivity)
  | j + 1 => by
    have ih := abs_le.1 (abs_log_rankOneBound_le j)
    have pos : (0 : ℝ) < L.rankOneBound j := mod_cast L.rankOneBound_pos j
    have near := near_rootErr (k := k) (L.rankOneBound_pos j)
    have hN : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    have base : log (Theta0 (2 ^ k) (2 ^ k) * √(L.rankOneBound j)) = theta0 (2 ^ k) + log (L.rankOneBound j) / 2 := by
      rw [log_mul (Theta0_pos hN hN).ne' (by positivity), log_sqrt pos.le, theta0, Nat.cast_pow, Nat.cast_ofNat]
    have lower := base ▸ near.le_log
    have upper := base ▸ near.log_le
    have := two_le_theta0 (N := 2 ^ k) Nat.one_le_two_pow
    have : 0 ≤ log 20 := by positivity
    have : 0 ≤ log 4 := by positivity
    rw [rankOneBound, Rat.cast_mul, Rat.cast_ofNat, log_mul (by norm_num) near.pos.ne', abs_le]
    constructor <;> linarith [abs_nonneg (log L.seedBound)]

/-- The powers `L^(⊗ n)` with `1 ≤ n ≤ N`. -/
@[expose] def IsPower [Unique ι] (M : LatData (EN k) ι) : Prop := ∃ n, (1 ≤ n ∧ n ≤ 2 ^ k) ∧ M = L.tpow n

theorem RankOneInv.isPower {L : LatData (EN k) ι} [Unique ι] {i p} (h : L.RankOneInv i p) : L.IsPower p.1 :=
  ⟨_, ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right two_pos (Nat.sub_le ..)⟩, h.power⟩

end LatData

namespace Approx

open Shape

/-! ## Step 1, third and fourth items: bit lengths and degrees of the lattices `L_ν` -/

section Reindex

variable {k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {L : LatData (EN k) ι} {L' : LatData (EN k) κ}

/-- The encodings of `L` and `L'` agree up to the names of the basis vectors. -/
structure Same (L : LatData (EN k) ι) (L' : LatData (EN k) κ) (e : ι ≃ κ) : Prop where
  ideal : L.ideal = L'.ideal ∘ e
  gram : L.T = L'.T.submatrix e e

theorem Same.bits_eq {e : ι ≃ κ} (h : Same L L' e) : bits L = bits L' := by
  rw [bits_latData, bits_latData, h.ideal, h.gram, bits_fun, bits_fun, bits_matrix, bits_matrix]
  exact congrArg₂ _ (e.sum_comp fun i => bits (L'.ideal i)) ((Finset.sum_congr rfl fun i _ =>
    e.sum_comp fun j => bits (L'.T (e i) j)).trans (e.sum_comp fun i => ∑ j, bits (L'.T i j)))

theorem Same.deg_eq [DecidableEq ι] [DecidableEq κ] {e : ι ≃ κ} (h : Same L L' e) : L.lat.deg = L'.lat.deg := by
  rw [LatData.lat, LatData.lat, HermitianLattice.deg_ofIdeals _ L.ne, HermitianLattice.deg_ofIdeals _ L'.ne, h.ideal]
  have e₁ (v : Place (EN k)) : (L.h.gram v).det = (L'.h.gram v).det := by
    change (L.T.map v).det = (L'.T.map v).det
    rw [h.gram, ← det_submatrix_equiv_self e]; rfl
  simp only [e₁, Function.comp_apply, e.sum_comp fun i => log (FractionalIdeal.absNorm (L'.ideal i))]

end Reindex

section Top

variable {k δ : ℕ} (U : LatData (EN k) (Fin δ)) (hδ : 0 < δ) (m : ℕ)
include hδ

private theorem ideal_top (Q) : (U.weyl (m • ω δ δ)).ideal Q = (∏ a, U.ideal a) ^ m := by
  have e i : (Q.1 i).1 = Finset.univ :=
    Finset.eq_univ_of_card _ ((Q.1 i).card.trans ((len_smul_ω le_rfl i).trans (Fintype.card_fin δ).symm))
  simp [idealPow, Word.wt, e, indicatorVector, cols_ω hδ le_rfl, Finset.prod_pow]

private theorem gram_top (Q Q') : (U.weyl (m • ω δ δ)).T Q Q' = U.T.det ^ m := by
  have e (H : Matrix (Fin δ) (Fin δ) (EN k)) (Q) : ssVal (m • ω δ δ) H Q = H.det ^ m := by
    have {c : ℕ} (hc : c = δ) (h : c ≤ δ) : compound c H (head h) (head h) = H.det := by
      subst hc
      rw [compound_apply, increasingList_head]
      rfl
    rw [Subsingleton.elim Q (ssTop _), ssVal, wordVal_apply (len_le _), wordMat, of_apply]
    refine (Finset.prod_congr rfl fun i _ => this (len_smul_ω le_rfl i) _).trans ?_
    simp [cols_ω hδ le_rfl]
  simpa [dotProduct, mulVec, e, Subsingleton.elim Q default, Subsingleton.elim Q' default]
    using ssVal_ssForm (ν := m • ω δ δ) U.T 1 1

/-- Proof of D.4, Step 1, fourth item: for `L = (∧^δ U)^(⊗ m) = L_(m,δ)` the lattice `L^(⊗ n)` is `L_(m n,δ)`. -/
theorem tpow_weyl_top (n : ℕ) :
    Same ((U.weyl (m • ω δ δ)).tpow n) (U.weyl ((m * n) • ω δ δ)) (Equiv.ofUnique ..) :=
  ⟨funext fun Q => (congrArg (· ^ n) (ideal_top U hδ m Q)).trans ((pow_mul ..).symm.trans (ideal_top U hδ _ _).symm),
    Matrix.ext fun Q Q' => (congrArg (· ^ n) (gram_top U hδ m Q Q')).trans
      ((pow_mul ..).symm.trans (gram_top U hδ _ _ _).symm)⟩

end Top

variable {Γ : Ctx} {k δ m n : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {η : Γ.ι → ℚ}
  (hk : PolyU Γ fun i => 2 ^ k i) (hU : Poly Γ U)
include hk hU

/-- Proof of D.4, Step 1, third item: Lemmas C.8 (a) and C.6 (b) bound the encoding of `L_ν` and `|deg L_ν|`. -/
theorem pbd_weyl {ν : ∀ i, Shape (δ i)} (hν : Flags Γ ν) :
    (PBd Γ fun i => bits ((U i).weyl (ν i))) ∧ PBdR Γ fun i => ((U i).weyl (ν i)).lat.deg :=
  have lattice := hν.weyl hk hU
  ⟨lattice.bits_bd, .lat_deg hk hν.enum lattice⟩

variable (ok : ∀ i, ParOk (2 ^ k i, δ i, η i))
  (hX : PBd Γ fun i => (2 * DOf (2 ^ k i) (δ i) (η i) + 1) ^ δ i ^ 2) (hm : Poly Γ m)
include ok hX hm

/-- Proof of D.4, Step 1, fourth item: the same for the powers `L^(⊗ n)`, `1 ≤ n ≤ N`, of `L = L_(m,δ)`, among which
are the lattices `L^(i)` in the proof of Proposition 19.7. -/
theorem pbd_tpow (hn : Poly Γ n) (h : ∀ i, 1 ≤ m i ∧ m i ≤ DOf (2 ^ k i) (δ i) (η i))
    (h' : ∀ i, 1 ≤ n i ∧ n i ≤ 2 ^ k i) :
    (PBd Γ fun i => bits (((U i).weyl (m i • ω (δ i) (δ i))).tpow (n i))) ∧
      PBdR Γ fun i => (((U i).weyl (m i • ω (δ i) (δ i))).tpow (n i)).lat.deg := by
  have pos i : 0 < δ i := two_pos.trans_le (ok i).2.1
  have same i := tpow_weyl_top (U i) (pos i) (m i) (n i)
  have hδ := hU.lat_rank
  have cols i : ((m i * n i) • ω (δ i) (δ i)).cols ≤ DOf (2 ^ k i) (δ i) (η i) * 2 ^ k i := by
    rw [cols_smul, cols_ω (pos i) le_rfl, mul_one]
    exact Nat.mul_le_mul (h i).2 (h' i).2
  simp only [fun i => (same i).bits_eq, fun i => (same i).deg_eq]
  exact pbd_weyl hk hU <| .of_printed (by poly)
    (fun i => smul_ω_ne_zero (Nat.mul_pos (h i).1 (h' i).1) (pos i) le_rfl)
    ((hX.pow 2).of_le fun i => (one_add_pow_le (ok i) (cols i)).trans_eq (pow_mul' ..))

/-- One bound for all these powers. -/
theorem small_tpow (hι : PolyEnum Γ fun i => SST (m i • ω (δ i) (δ i)))
    (h : ∀ i, 1 ≤ m i ∧ m i ≤ DOf (2 ^ k i) (δ i) (η i)) :
    Small Γ _ fun i => ((U i).weyl (m i • ω (δ i) (δ i))).IsPower := by
  let Δ := Γ.ext (fun _ => ℕ) fun i n => 1 ≤ n ∧ n ≤ 2 ^ k i
  have each := pbd_tpow (Γ := Δ) hk.weaken hU.weaken (fun p => ok p.1) hX.weaken hm.weaken .var (fun p => h p.1)
    fun p => p.2.2
  obtain ⟨b, hb, le⟩ := each.1.of_ext ((Small.nat_le hk.toPoly).mono fun _ _ => And.right)
  have ideals := Small.pi hι (.of_bits (α := fun i => FractionalIdealOf (EN (k i))) hb)
  have metrics := Small.matrix hι hι (.of_bits (α := fun i => EN (k i)) hb)
  refine (ideals.prod metrics).of_leafCount_le ?_
  rintro i _ ⟨n, range, rfl⟩
  have short := le i n range
  exact ⟨(_, _), ⟨fun Q => ((bits_apply_le _ Q).trans (Nat.le_add_right ..)).trans short,
    fun Q Q' => ((bits_entry_le _ Q Q').trans (Nat.le_add_left ..)).trans short⟩, le_rfl⟩

end Approx

/-! ## The algorithm -/

variable {Γ : Ctx} {cs : ℕ} {k n : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {L : ∀ i, LatData (EN (k i)) (ι i)}

theorem Poly.rootErr {N : Γ.ι → ℕ} {s : Γ.ι → ℚ} (hN : Poly Γ N) (hs : Poly Γ s) (h : ∀ i, 1 ≤ N i ∧ 0 < s i) :
    Poly Γ fun i => rootErr (N i) (s i) :=
  Poly.nearRho hN hN (fun i => ⟨(h i).1, (h i).1⟩) (const 1) (PBdR.zero.congr fun _ => by simp) hs
    fun i => ⟨one_pos, (h i).2⟩

variable (hk : PolyU Γ fun i => 2 ^ k i)
include hk

private theorem Poly.un_two_pow_sub (hn : Poly Γ n) : PolyU Γ fun i => 2 ^ (k i - n i) :=
  .of_le ((const 2).nat_pow (.of_le (by poly) hk.of_two_pow fun _ => Nat.sub_le ..)) hk
    fun _ => Nat.pow_le_pow_right two_pos (Nat.sub_le ..)

variable (hι : PolyEnum Γ ι) (hL : Poly Γ L)
include hι hL

private theorem Poly.dualGram (basis : Poly Γ fun i => QL.zb (QL.dualModule (L i).lat.carrierModule)) :
    Poly Γ fun i => (L i).dualGram :=
  have inverse := Poly.matrix_inv (LatData.poly_T hL)
  (Poly.trGram hk hι basis.enum_of_fun inverse basis).resize_ratHt (.zrk hk hι) (.zrk hk hι) (by poly)
    fun i => ht_trGram _ (.of_leafCount (of (QL.zb (QL.dualModule (L i).lat.carrierModule))))

omit hL in
private theorem Poly.firstDual (basis : Poly Γ fun i => QL.zb (QL.dualModule (L i).lat.carrierModule)) {B}
    (hB : Poly Γ B) :
    Poly Γ fun i => (L i).firstDual (B i) :=
  have rows := (lam basis.enum_of_fun
    (Poly.latPoint_fin (vec_zero hk hι).weaken basis.weaken (hB.weaken.matrix_app var))).ofFn_fun
  by poly [LatData.firstDual]

/-- Lemma C.4 (c), for the given pseudo-basis. -/
theorem Poly.normDet_single : Poly Γ fun i => normDet (L i).T (L i).ideal fun j => Pi.single j 1 := by
  simp only [normDet, gramOn_bilin_single]
  exact ((NumberFields.poly_absNorm (Poly.en_one hk) (ideal_prod hk (LatData.poly_ideal hL))).rat_pow
    (const (UnaryNumber.mk 2))).rat_mul
    (TableAlg.poly_norm (det (en_one hk) (LatData.poly_T hL)))

variable [∀ i, Unique (ι i)]

omit hL in
@[poly] theorem Poly.square {M} (hM : Poly Γ M) : Poly Γ fun i => (L i).square (M i) := by
  have h := replicateCol (Γ := Γ.all fun i => ι i → EN (k i)) hι.weaken var
  have h₁ : Poly Γ fun i => ((L i).square (M i)).lift () := matMap_of hk hι h
  have h₂ : Poly Γ fun i => ((L i).square (M i)).theta () :=
    matMap_of hk hι ((Poly.matrix_add h h).congr fun p => (two_smul (EN (k p.1)) _).symm)
  exact Filtered.poly_of (fun_const .const hM) (fun_const .const h₁)
    (fun_const .const h₂) (fun_const .const (matrix_ext (hι.prod hι) hι (en_one hk).weaken))

variable (powers : Small Γ _ fun i => (L i).IsPower)
include powers

omit hι in
theorem Poly.tpow (hn : PolyU Γ n) (range : ∀ i, 1 ≤ n i ∧ n i ≤ 2 ^ k i) : Poly Γ fun i => (L i).tpow (n i) :=
  have ideals := (LatData.poly_ideal hL).fun_map (φ := fun i => (· ^ n i)) (by poly)
  have metric := (LatData.poly_T hL).matrix_map (φ := fun i => (· ^ n i)) (by poly)
  resize_small (a := fun i => (L i).tpow (n i)) (ideals.mk metric) powers fun i => ⟨_, range i, rfl⟩

omit hι in
/-- The lattice `L^(0)`. -/
theorem Poly.tpow_top : Poly Γ fun i => (L i).tpow (2 ^ k i) :=
  tpow hk hL powers hk fun _ => ⟨Nat.one_le_two_pow, le_rfl⟩

theorem Feas.rankOneStep {p : ∀ i, LatData (EN (k i)) (ι i) × Matrix (ι i) (ι i) (EN (k i)) × ℚ} (hn : Poly Γ n)
    (lt : ∀ i, n i < k i) (current : Poly Γ fun i => (p i).1) (form : Poly Γ fun i => (p i).2.1)
    (bound : Poly Γ fun i => (p i).2.2) (sharp : Poly Γ fun i => QL.sharp (EN (k i)))
    (inv : ∀ i, (L i).RankOneInv (n i) (p i)) :
    Feas Γ (fun _ => baseAns cs) fun i => (L i).rankOneStep (n i) (p i) := by
  keep next := Poly.tpow hk hL powers (Poly.un_two_pow_sub hk hn.nat_succ) fun _ =>
    ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right two_pos (Nat.sub_le ..)⟩
  keep hρ := hk.toPoly.rootErr bound fun i => ⟨Nat.one_le_two_pow, (inv i).eq ▸ LatData.rankOneBound_pos ..⟩
  exact .bind (.sqrtStep hk (hι.mk (.fun_const .const hι))
    (.lam .const (.lam .const ((Poly.const True).congr fun _ => by simp)))
    (by poly) (by poly) (by poly) (fun i => (inv _).valid (lt _)) (by poly)
    (fun _ => (LatData.tpow ..).pos.isSymm) sharp (by poly)) (by poly)

theorem PBd.seedRounds : PBd Γ fun i => (L i).seedRounds :=
  have power := Poly.tpow_top hk hL powers
  lllRounds.bd (Poly.dualGram hk hι power (.zb (.data_dual hk hι power)))

variable (degree : PBdR Γ fun i => ((L i).tpow (2 ^ k i)).lat.deg)
include degree

/-- Proposition D.4, Steps 1 and 2: the triples `(L^(i), φ_i, s_i)` in the proof of Proposition 19.7, given the bounds
`powers` and `degree` of Step 1, fourth item. -/
theorem Small.rankOneInv : Small Γ (fun i => LatData (EN (k i)) (ι i) × Matrix (ι i) (ι i) (EN (k i)) × ℚ) fun i p =>
    ∃ j ≤ k i, (L i).RankOneInv j p := by
  let Δ := Γ.ext (fun _ => ℕ) fun i j => j ≤ k i
  have hN := PLog.of_bd hk.bd
  have seed : PLog Γ fun i => (L i).seedBound :=
    PLog.near ((hN.mul ((PLog.ofNat 2).pow (hk.bd.add (.const 1)))).mul
      ((PBdR.ofNat 2).mul degree).log_exp) fun i => by simpa [LatData.deg_tpow] using (L i).near_seedBound
  have hθ := PBdR.theta0 hk.bd fun _ => Nat.one_le_two_pow
  have logs : PLog Δ fun p => (L p.1).rankOneBound p.2.1 :=
    (by poly : PBdR Γ fun i => |log (L i).seedBound| + 2 * (log 20 + log 4 + theta0 (2 ^ k i))).weaken.of_le fun p =>
      ((L p.1).abs_log_rankOneBound_le _).trans (le_abs_self _)
  obtain ⟨m, hm, le⟩ := logs.exists_pow
  have power := Poly.tpow (Γ := Δ) hk.weaken hL.weaken powers.weaken (Poly.un_two_pow_sub hk.weaken .var)
    fun _ => ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right two_pos (Nat.sub_le ..)⟩
  have forms := Small.integralForm hk.weaken hι.weaken power hm
  refine (powers.prod ((Small.nat_le hk.of_two_pow.toPoly).bind (forms.prod (.rat (hm.add (.const 3)) hm)))).mono
    fun i p ⟨j, hj, inv⟩ => ?_
  have pos := (L i).rankOneBound_pos j
  obtain ⟨lower, upper⟩ := le ⟨i, j, hj⟩ (mod_cast pos.ne')
  have upper : |(L i).rankOneBound j| ≤ 2 ^ m ⟨i, j, hj⟩ := mod_cast upper
  have lower : 1 ≤ 2 ^ m ⟨i, j, hj⟩ * (L i).rankOneBound j := by
    rw [inv_pow, abs_of_pos (mod_cast pos), inv_le_iff_one_le_mul₀' (by positivity)] at lower
    exact_mod_cast lower
  exact ⟨inv.isPower, j, hj, ⟨inv.power ▸ inv.integral, _, inv.eq ▸ (le_abs_self _).trans upper, inv.power ▸ inv.le⟩,
    inv.eq ▸ ⟨((L i).dyadic_rankOneBound j).den_le (by simp) lower, upper⟩⟩

/-- The lines from `(φ₀, s₀)` on. -/
private theorem Feas.afterSeed {B : ∀ _, Matrix _ _ ℤ} (power : Poly Γ fun i => (L i).tpow (2 ^ k i))
    (first : Poly Γ fun i => ((L i).tpow (2 ^ k i)).firstDual (B i))
    (number : Poly Γ fun i => normDet (L i).T (L i).ideal fun j => Pi.single j 1)
    (reduced : ∀ i, B i = lllRat ((L i).tpow (2 ^ k i)).dualGram)
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (Alg.step [19, 7, 2] (vecMulVec (((L i).tpow (2 ^ k i)).firstDual (B i))
      (((L i).tpow (2 ^ k i)).firstDual (B i)), (L i).seedBound)).bind fun p₀ =>
        (Alg.forEach (List.range (k i)) ((L i).tpow (2 ^ k i), p₀) (L i).rankOneStep).bind fun p =>
          .pure (MForm.ofForm p.2.1 (L i).T p.2.2) := by
  have seed := Poly.seedOf hk number
  keep start : Poly Γ fun i => (vecMulVec (((L i).tpow (2 ^ k i)).firstDual (B i))
    (((L i).tpow (2 ^ k i)).firstDual (B i)), (L i).seedBound) := by poly
  refine .share sharp ?_
  keep sharp
  have position {i} {u v : List ℕ} {j} (e : List.range (k i) = u ++ j :: v) := List.range_eq_append_cons e
  exact .bind (.forEach (fun i u => (L i).RankOneInv u.length) (fun i => reduced i ▸ (L i).rankOneInv_zero)
    (fun _ _ _ _ _ e h => by simpa [(position e).1] using (h.step ((position e).1 ▸ (position e).2)).sure.of_top)
    ((Small.rankOneInv hk hι hL powers degree).mono fun _ _ ⟨_, v, e, h⟩ =>
      ⟨_, by simpa using (List.IsPrefix.length_le ⟨v, e.symm⟩), h⟩)
    (by poly) (power.mk start)
    (rankOneStep hk.weaken hι.weaken hL.weaken powers.weaken (.fst .var)
      (fun p => have ⟨_, _, e, _⟩ := p.2.2; (position e).2)
      (Poly.var.snd.fst.resize_small powers.weaken fun p => have ⟨_, _, _, h⟩ := p.2.2; h.isPower)
      Poly.var.snd.snd.fst Poly.var.snd.snd.snd sharp.weaken fun p => have ⟨_, _, e, h⟩ := p.2.2; (position e).1 ▸ h))
    (by poly)

/-- The lines after the LLL algorithm, which has returned `B`. -/
private theorem Feas.afterReduction {B : ∀ _, Matrix _ _ ℤ} (power : Poly Γ fun i => (L i).tpow (2 ^ k i))
    (first : Poly Γ fun i => ((L i).tpow (2 ^ k i)).firstDual (B i))
    (reduced : ∀ i, B i = lllRat ((L i).tpow (2 ^ k i)).dualGram)
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (Alg.step [19, 7, 1, 3] (((L i).tpow (2 ^ k i)).firstDual (B i))).bind
      fun ψ => (Alg.step [103, 4, 3, 7] (normDet (L i).T (L i).ideal fun j => Pi.single j 1)).bind fun r =>
        (Alg.step [19, 7, 2] (vecMulVec ψ ψ, LatData.seedOf (2 ^ k i) r)).bind fun p₀ =>
          (Alg.forEach (List.range (k i)) ((L i).tpow (2 ^ k i), p₀) (L i).rankOneStep).bind fun p =>
            .pure (MForm.ofForm p.2.1 (L i).T p.2.2) := by
  keep first
  keep number := Poly.normDet_single hk hι hL
  exact afterSeed hk hι hL powers degree power first number reduced sharp

/-- Proposition D.4 for Proposition 19.7. The list `hι` of the indices follows from `hL` (`enum_of_matrix`); it is named
apart from the size of `L`. `powers` and `degree` are the bounds of Step 1, fourth item (`small_tpow`, `pbd_tpow`). -/
theorem Feas.rankOne (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (L i).rankOne := by
  keep power := Poly.tpow_top hk hL powers
  keep basis := Poly.zb (Poly.data_dual hk hι power)
  exact .bind (feas_lllText (.dualGram hk hι power basis) fun _ => LatData.posDef_dualGram _)
    (afterReduction hk.weaken hι.weaken hL.weaken powers.weaken degree.weaken power.weaken
      (.firstDual hk.weaken hι.weaken basis.weaken .var)
      (fun p => sure_lllText (LatData.posDef_dualGram _) _ p.2.2) sharp.weaken)

end QL
