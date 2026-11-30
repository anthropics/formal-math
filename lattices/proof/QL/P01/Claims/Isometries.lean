/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Claims.Sharp
import QL.P01.Conjectures.Search
public import QLStatement.P01.Side.Scaled
import QL.Machine.Runs.Halting
import QL.P01.Twostep.BarnesWall
import QL.P01.Exchange.Flags.Basic
import QL.P01.SharpEnds.Words
import QL.P01.SharpEnds.Close
public import QL.P01.Pair.Class
public import QL.P01.Sieve.Group.Signs
import QL.Num.Logs.Basic
import QL.NumberField.Cyclo.Integers
public import QL.Algebra.Negacyclic.Conjugate
import QL.Algebra.Negacyclic.PowerOfTwo

/-! # Paper 1, Part 5: claims of the running text (Sections 31, 34.1 and 40) -/

public section

namespace QL

open Matrix Pair

namespace Iso

open Crypto Real Program

variable {P : Prog Empty Empty} {C a : ℕ}

/-! ## Numbers -/

/-- With `L = lg(2y)`: if `w ≤ 2^a (r L)²`, then `w^(lg y + C) β^C ≤ (r L)^(c L) β^c`. -/
theorem rpow_le_quasi {r β : ℕ} {w y : ℝ} (hr : 1 ≤ r) (hβ : 2 ≤ β) (hy : 1 ≤ y) (hw : 0 ≤ w)
    (le : w ≤ 2 ^ a * (r * logb 2 (2 * y)) ^ 2) :
    w ^ (logb 2 y + C) * β ^ C ≤
      (r * logb 2 (2 * y)) ^ (((a + 2) * (C + 1) : ℕ) * logb 2 (2 * y)) * β ^ ((a + 2) * (C + 1)) := by
  have lg : 0 ≤ logb 2 y := logb_nonneg one_lt_two hy
  rw [logb_mul two_ne_zero (by positivity), logb_self_eq_one one_lt_two] at le ⊢
  generalize logb 2 y = l at lg le ⊢
  set x := r * (1 + l)
  have hx : 1 + l ≤ x := le_mul_of_one_le_left (by positivity) (mod_cast hr)
  have one : 1 ≤ x := by linarith
  clear_value x
  have small : (2 : ℝ) ^ l ≤ x ^ (1 + l) * β := by
    obtain few | many := le_total l 1
    · logs
    · logs [2 ≤ x]
  logs

/-- The number `w` of Theorem 31.4 is at most `(9 C + 2) (r L)²` if `D ≤ r²` and `lg(2R) ≤ L`. -/
private theorem groups_base_le {r D f : ℕ} {R L : ℝ} (hr : 1 ≤ r) (hR : 1 ≤ R) (hD : D ≤ r ^ 2)
    (hL : logb 2 (2 * R) ≤ L) :
    ((if f = 1 then D + 1 else D + ⌈C * logb 2 (4 * r * R) ^ 2⌉₊ : ℕ) : ℝ) ≤ (9 * C + 2) * (r * L) ^ 2 := by
  have rank : (1 : ℝ) ≤ r := mod_cast hr
  have one : 1 ≤ L := (one_le_logb (by linarith)).trans hL
  have lg_r : logb 2 (2 * r) ≤ 2 * r := by logs
  have lg_le : logb 2 (4 * r * R) ≤ 3 * (r * L) := by logs
  have lg : 0 ≤ logb 2 (4 * r * R) := by logs
  have square : (r : ℝ) ^ 2 ≤ (r * L) ^ 2 := by gcongr; exact le_mul_of_one_le_right (by positivity) one
  have sum : D + (C * logb 2 (4 * r * R) ^ 2 + 1) ≤ (9 * C + 2) * (r * L) ^ 2 := by
    grw [hD, lg_le]
    push_cast
    nlinarith
  refine le_trans ?_ sum
  split_ifs <;> push_cast <;> gcongr
  · exact le_add_of_nonneg_left (by positivity)
  · exact (Nat.ceil_lt_add_one (by positivity)).le

/-! ## Section 31, first paragraph: `m^O(log m)` steps on inputs of polynomial bit length -/

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method]

/-- From Theorem 31.7 (b). -/
theorem SearchesBarnesWall.quasi [∀ n, (elementsTask n).Method] [∀ n, (elementsUpToTask n).Method]
    [∀ n, (classBasisTask n).Method] [∀ n, (spanningTask n).Method] (h : SearchesBarnesWall P C) :
    QuickOnBarnesWall P C := by
  refine ⟨h, fun _ _ κ _ mem short Q' input iso given => ?_⟩
  have bound := Sharp.T_le_rpow (C := C) mem.exists_scaled.2.2.1 le_rfl short
  exact (h.searches mem κ Q' input iso given).imp fun _ => (·.mono bound bound fun _ => id)

/-- From Theorem 31.1. -/
theorem Decomposes.quasi [Lagrange.Program] (h : Decomposes P C) : DecomposesQuickly P C :=
  ⟨h, fun _ q hm pos eps κ input given short => (h.choose_spec q (one_le_two.trans hm) pos eps κ input given).2.mono
    (Sharp.T_le_rpow hm le_rfl short) (Sharp.T_le_rpow hm (one_le_two.trans hm) short)
    fun _ found => found.2.imp fun _ => And.left⟩

/-! ## After Theorem 31.4, and Section 31.6 (hidden subgroups): bounds in powers of `r lg(2R)` and `r lg(2Rf)`

Here they are drawn from Theorems 31.2 (a) and 31.4; for [FIMSS14, Theorem 4.13] see `QL.P01.Claims.Solvable`. -/

/-- From Theorem 31.2 (a). -/
theorem SummandsFromFrames.quasi (h : SummandsFromFrames P C) : FramesInPowers P C := by
  refine ⟨(1 + 2) * (C + 1), h.imp fun _ h x R₁ R₂ valid => ?_⟩
  intro R
  have hR : 1 ≤ R := le_max_left ..
  have rank : (1 : ℝ) ≤ x.r := mod_cast valid.pair.1
  have lg : 0 ≤ logb 2 (4 * x.r * R) := logb_nonneg one_lt_two (by nlinarith)
  refine (h x R₁ R₂ valid).mono (fun β _ => rpow_le_quasi valid.pair.1 (by omega) hR
    (le_min (by positivity) (by positivity)) ((min_le_left ..).trans ?_)) fun _ _ => le_rfl
  grw [← one_le_logb (x := 2 * R) (by linarith)]
  nlinarith

/-- From Theorem 31.4. -/
theorem Generators.quasi (h : Generators P C) : GroupsInPowers P C := by
  refine ⟨(9 * C + 2 + 2) * (C + 1), h.imp fun _ h x R₁ R₂ f valid sets => ?_⟩
  intro q nil R D
  have hR : 1 ≤ R := le_max_left ..
  have hRf : R ≤ R * f := le_mul_of_one_le_right (by positivity) (mod_cast nil.one_le)
  have hD : D ≤ x.r ^ 2 := (valid.pair.query.pair.finrank_rr.2).trans_eq (congrArg (· ^ 2) (Fintype.card_fin _))
  rw [mul_assoc 2 R]
  have w_le :=
    groups_base_le (C := C) (f := f) (L := logb 2 (2 * (R * f))) valid.pair.1 hR hD (by gcongr; exact one_lt_two)
  refine (h x R₁ R₂ f valid sets nil).mono (fun β _ => rpow_le_quasi valid.pair.1 (by omega) (hR.trans hRf)
    (by positivity) (w_le.trans ?_)) fun _ _ => le_rfl
  gcongr
  exact_mod_cast Nat.lt_two_pow_self.le

end Iso

/-! ## After Theorem 31.5 -/

namespace Iso

open Crypto

/-- The automorphism `ζ ↦ ζ⁻¹` of `ℤ[ζ] = ℤ[x] / (x^e + 1)`. -/
@[expose] noncomputable def cyclotomicBar (e : ℕ) [NeZero e] : Negacyclic ℤ e ≃+* Negacyclic ℤ e :=
  .ofRingHom (Negacyclic.conjugate (S := ℤ) (N := e) : _ →+* _) (Negacyclic.conjugate (S := ℤ) (N := e) : _ →+* _)
    (RingHom.ext Negacyclic.conjugate_conjugate) (RingHom.ext Negacyclic.conjugate_conjugate)

/-- PAPER. Section 31.1: `ℤ[ζ] = ℤ[x] / (x^e + 1)` with `ζ ↦ ζ⁻¹` is a connected CM-order if `e` is a power of two, as
the text presupposes. -/
theorem isCMOrder_cyclotomic {a : ℕ} {bar : Negacyclic ℤ (2 ^ a) ≃+* Negacyclic ℤ (2 ^ a)}
    (conj : ∀ x, bar x = Negacyclic.conjugate x) :
    Eight.IsCMOrder (2 ^ a) bar ∧ Eight.IsConnected (Negacyclic ℤ (2 ^ a)) := by
  have := Negacyclic.isDomain_int (N := 2 ^ a) ⟨a, rfl⟩
  refine ⟨⟨inferInstance, ⟨(Negacyclic.basis ℤ _).equivFun.toAddEquiv⟩, fun ψ x => ?_⟩, zero_ne_one,
    fun _ => IsIdempotentElem.iff_eq_zero_or_one.1⟩
  have root : ψ (zeta ℤ (2 ^ a)) ^ 2 ^ a = -1 := by rw [← map_pow, zeta_pow_card, map_neg, map_one]
  have unit : ‖ψ (zeta ℤ (2 ^ a))‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (2 ^ a))).1 (by rw [← norm_pow, root, norm_neg, norm_one])
  have inverse : ψ (bar (zeta ℤ (2 ^ a))) = starRingEnd ℂ (ψ (zeta ℤ (2 ^ a))) := by
    rw [conj, ← Complex.inv_eq_conj unit]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Negacyclic.conjugate_zeta_mul, map_one])
  exact RingHom.congr_fun (f := ψ.comp (bar : _ →+* _)) (g := (starRingEnd ℂ).comp ψ)
    (AdjoinRoot.ringHom_ext (Subsingleton.elim ..) inverse) x

/-- From Corollary 39.8. -/
theorem StandardIsometries.cyclotomic [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [LS.Routines]
    [Lagrange.Program] {P : Prog Empty Empty} {C : ℕ} (h : StandardIsometries P C) : CyclotomicIsometries P C :=
  h.imp fun _ h _ _ q conj hu b ρ gives => h q hu _ _ b ρ gives (isCMOrder_cyclotomic conj).2

end Iso

/-! ## After Theorem 31.7 -/

/-- PAPER. Section 31.1, "such as `E₈`": `x ↦ x/2` maps `L₃` isometrically onto `E₈`, which `(1/2, …, 1/2)` and the
integer vectors with an even sum of coordinates generate. -/
theorem BW.isIsometry_E8 : IsIsometry (BW.form 3) (BW.lat 3) 1
    (.span ℤ (insert (fun _ => 1 / 2) {x | x ∈ integerVectors (BW.Idx 3) ∧ ∃ k : ℤ, ∑ i, x i = 2 * k}))
    ((1 / 2 : ℚ) • 1) := by
  have basis := (BW.isBasis_lat (l := 3)).spannedLattice_eq
  have halves (s : BW.Idx 3) : let y := (1 / 2 : ℚ) • (2 ^ ((BW.wt s + 1) / 2) : ℚ) • (BW.uMat 3 ℚ).col s
      y = (fun _ => 1 / 2) ∨ (∀ i, (y i).den = 1) ∧ (∑ i, y i = 2 ∨ ∑ i, y i = 4) := by
    revert s
    decide +kernel
  refine ⟨by simp [BW.form, smul_smul]; norm_num, le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
  · rw [← basis, act, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    refine Submodule.subset_span ?_
    simp only [LinearMap.coe_restrictScalars, mulVecLin_apply, smul_mulVec, one_mulVec]
    refine (halves s).imp_right fun ⟨integral, sum⟩ => ⟨fun i => ⟨_, (Rat.den_eq_one_iff _).1 (integral i) |>.symm⟩, ?_⟩
    exact sum.elim (⟨1, ·.trans (by norm_num)⟩) (⟨2, ·.trans (by norm_num)⟩)
  have double {x} (hx : (2 : ℚ) • x ∈ BW.lat 3) : x ∈ act ((1 / 2 : ℚ) • 1) (BW.lat 3) :=
    mem_act.2 ⟨_, hx, by simp [smul_mulVec, smul_smul]⟩
  rintro x (rfl | ⟨integral, k, sum⟩) <;> refine double ?_
  · refine basis.le (Submodule.subset_span ⟨0, ?_⟩)
    decide +kernel
  rw [← (BW.unimodular (l := 3) (by decide)).1, Pair.mem_sharp, ← basis]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s, rfl⟩ := h
    have inner (y) : (BW.form 3).bilin ((2 : ℚ) • x) y = x ⬝ᵥ (1 / 2 : ℚ) • y := by
      simp [BW.form]
      ring
    rw [inner]
    obtain half | ⟨whole, -⟩ := halves s
    · exact ⟨k, by rw [half, dotProduct, ← Finset.sum_mul, sum]; ring⟩
    · choose z hz using integral
      generalize (1 / 2 : ℚ) • (_ : BW.Idx 3 → ℚ) = w at whole
      refine ⟨∑ i, z i * (w i).num, ?_⟩
      simp only [dotProduct, hz, Int.cast_sum, Int.cast_mul, Rat.coe_int_num_of_den_eq_one (whole _)]
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ h h' => exact h.elim fun a ha => h'.elim fun b hb => ⟨a + b, by rw [map_add, ha, hb, Int.cast_add]⟩
  | smul c _ _ h => exact h.elim fun a ha => ⟨c * a, by
      rw [map_zsmul, ha, zsmul_eq_mul, Int.cast_mul]⟩

/-! ## Definition 40.1 -/

open Exchange in
/-- PAPER. Definition 40.1: in a sequence `Λ = V_0 ⊃ ⋯ ⊃ V_u = π Λ` of length `u = dim Λ / π Λ` each `V_i` has index `2`
in `V_(i-1)`. -/
theorem Exchange.IsSeq.index_eq_two {ι : Type} [Fintype ι] [DecidableEq ι] {S π : Matrix ι ι ℚ}
    {Λ : Submodule ℤ (ι → ℚ)} {e : ℕ} {V : ℕ → Submodule ℤ (ι → ℚ)} (h : IsPi S Λ π e)
    (seq : IsSeq Λ π (corank Λ π) V) {i : ℕ} (hi : i < corank Λ π) : [V i ∶ V (i + 1)] = 2 := by
  have tower {a b} (ab : a ≤ b) (hb : b ≤ corank Λ π) : [V a ∶ V b] * [Λ ∶ V a] * [V b ∶ act π Λ] = 2 ^ corank Λ π := by
    rw [index_mul_index (seq.anti ab hb) (seq.le (ab.trans hb)), mul_comm, index_mul_index (seq.act_le hb) (seq.le hb),
      h.relIndex_eq]
  have step {a} (ha : a < corank Λ π) : 2 ≤ [V a ∶ V (a + 1)] := by
    have finite : [V a ∶ V (a + 1)] ≠ 0 := fun zero =>
      (Nat.two_pow_pos _).ne (by rw [← tower (a.le_add_right 1) ha, zero, zero_mul, zero_mul])
    have proper : [V a ∶ V (a + 1)] ≠ 1 := fun one => (seq.lt a ha).not_ge (index_eq_one_iff.1 one)
    omega
  have grows (a d) (le : a + d ≤ corank Λ π) : 2 ^ d ≤ [V a ∶ V (a + d)] := by
    induction d with
    | zero => simp
    | succ d ih =>
      have lt : a + d < corank Λ π := le
      rw [← add_assoc, ← index_mul_index (seq.lt _ lt).le (seq.anti (a.le_add_right d) lt.le), pow_succ']
      exact Nat.mul_le_mul (step lt) (ih lt.le)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hi
  have above := grows 0 i (by omega)
  have below := grows (i + 1) d (by omega)
  rw [zero_add, seq.zero] at above
  rw [show i + 1 + d = corank Λ π by omega, seq.last] at below
  refine le_antisymm (Nat.le_of_mul_le_mul_right (c := 2 ^ i * 2 ^ d) ?_ (by positivity)) (step hi)
  calc _ ≤ [V i ∶ V (i + 1)] * [Λ ∶ V i] * [V (i + 1) ∶ act π Λ] := by rw [← mul_assoc]; gcongr
    _ = 2 * (2 ^ i * 2 ^ d) := by rw [tower i.le_succ hi, hd]; ring

end QL

/-! ## Sections 31.2, 31.3 and 34.1 -/

namespace QL.Sharp

open QL.Pair Real
open scoped Matrix Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- PAPER. Section 31.2: the group of Section 2, the isometries of `J` that act trivially on `J^♯ / 2 J`, is
`O(J^♯; 2𝔫)` for the pair `J ⊆ J^♯` and `Ω = ∅`. -/
theorem orthQ_dualLat {G : Matrix ι ι ℤ} (hG : Matrix.PosDef G) :
    Units.val '' OrthQ (ratM G) (dualLat G) [] ((2 : ℤ) • nn (dualLat G) (integerVectors ι)) =
      ratM '' {h | hᵀ * G * h = G ∧ ∀ y ∈ dualLat G, (ratM h - 1) *ᵥ y ∈ (2 : ℤ) • integerVectors ι} := by
  have dual {h} : IsIsometry (ratM G) (dualLat G) (ratM G) (dualLat G) h ↔ h ∈ ratM '' Sieve.Orth G :=
    (isIsometry_sharp_iff hG.map_intCast).trans (Set.ext_iff.1 (Sieve.isometries_std hG) h)
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨h, mem, rfl⟩
    obtain ⟨isometry, fixes⟩ := mem_OrthQ_two.1 mem
    obtain ⟨Z, hZ, e⟩ := dual.1 isometry
    exact ⟨Z, ⟨hZ, fun y hy => e ▸ fixes y hy⟩, e⟩
  · rintro _ ⟨Z, ⟨hZ, fixes⟩, rfl⟩
    have := isLattice_sharp (L := integerVectors ι) hG.map_intCast
    have isometry := dual.2 ⟨Z, hZ, rfl⟩
    obtain ⟨g, left_inv, right_inv⟩ := isometry.exists_inv hG.map_intCast
    exact ⟨⟨_, g, right_inv, left_inv⟩, mem_OrthQ_two.2 ⟨isometry, fixes⟩, rfl⟩

/-- PAPER. Section 31.3 and the Overview, "Class states": for the classes modulo `2^κ N` the class state hides the image
in `Aut(L / 2^κ N)` of the group of the isometries of `L` that map `N` onto itself, by Theorem 33.7 (c). -/
theorem hides_preserving {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}
    (hP : IsPair S N L) {κ : ℕ} (hκ : 2 ≤ κ) {s sStar : ℝ} {r ν : ℕ} (h : ClassData L S s sStar r ν) :
    let ψ := quot L ((2 ^ κ : ℤ) • N)
    let Θ := theta S [] s sStar r ν ψ
    ∃ H : Subgroup (_ ≃ₗ[ℤ] _),
      (∀ γ, γ ∈ H ↔ ∃ g : GL ι ℚ, IsIsometry S L S L g ∧ act g.1 N = N ∧ Induces ψ g γ) ∧
      (∀ γ ∈ H, inner Θ (shift γ Θ) = 1) ∧ ∀ γ ∉ H, inner Θ (shift γ Θ) = 0 := by
  classical
  have := hP.latL
  have := hP.latN
  have kernel_eq : kernel (quot L ((2 ^ κ : ℤ) • N)) = (2 ^ κ : ℤ) • N :=
    kernel_quot ((Submodule.smul_le_self_of_tower ..).trans hP.le)
  have four : (2 ^ κ : ℤ) • N ≤ (4 : ℤ) • L := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hκ
    rw [pow_add, mul_smul]
    exact Submodule.map_mono ((Submodule.smul_le_self_of_tower ..).trans hP.le)
  let c : ℚˣ := .mk0 (2 ^ κ) (by positivity)
  have scaled (M : Submodule ℤ (ι → ℚ)) : (2 ^ κ : ℤ) • M = c • M := by
    ext
    simp [c, Submodule.mem_smul_pointwise_iff_exists, Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
  have preserves (g : Matrix ι ι ℚ) : act g ((2 ^ κ : ℤ) • N) = (2 ^ κ : ℤ) • N ↔ act g N = N := by
    rw [act, Submodule.map_pointwise_smul, scaled, scaled, smul_left_cancel_iff, act]
  have : ((2 ^ κ : ℤ) • N).IsLattice ℚ := isLattice_zsmul (by positivity)
  have hides γ := h.inner_shift (Ω := []) stores_id isLevel_quot (kernel_eq.trans_le four) γ
  refine ⟨induced S [] _, fun γ => ?_, fun γ => (hides γ).1, fun γ => (hides γ).2⟩
  change (∃ g ∈ OrthE S L [], _) ↔ _
  simp only [OrthE_nil, kernel_eq, preserves]
  rfl

/-- PAPER. Section 31.3: for `N = L = Λ ⊥ Λ'`, with `Λ` and `Λ'` of rank `m`, the lattice `J` is unimodular of rank
`16 m`, by Lemma 39.2 (c). -/
theorem hull_osum {m : ℕ} {S S' : Matrix (Fin m) (Fin m) ℚ} {Λ Λ' : Submodule ℤ (Fin m → ℚ)} {Q}
    (h : Eight.IsHull (Exchange.diag S S') (Exchange.osum Λ Λ') (Exchange.osum Λ Λ') Q) :
    let J := Eight.hull (Exchange.diag S S') (Exchange.osum Λ Λ') (Exchange.osum Λ Λ') Q
    sharp (Eight.eight (Exchange.diag S S')) J = J ∧ Module.finrank ℤ J = 16 * m := by
  have := h.isLattice
  refine ⟨h.self, (Submodule.IsLattice.finrank_of_pi ℚ _).trans ?_⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- PAPER. Before Lemma 34.2: if `a²` is of the order of `log m`, then the term `5 m exp(-π a²)` in the error bound of
Lemma A.11 is bounded below by a power of `1/m`. -/
theorem rpow_le_superposition_term {a c : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : a ^ 2 ≤ c * log m) :
    (1 / m : ℝ) ^ (π * c - 1) ≤ 5 * m * exp (-π * a ^ 2) := by logs

end QL.Sharp
