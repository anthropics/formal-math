/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.ClassState
public import QL.P01.Pair.Prepare.Scheme
import QL.P01.Stab.Conversion.Staged
public import QLStatement.P01.Text.One.Prep
import QL.Quantum.Built.Prepare.KleinOp
import QL.LinAlg.Gram.Minors
import QL.Lattice.Reduce.Gram.FullRank
import QL.Quantum.Stages.Rules.Forms
import QL.Num.Logs.Basic
import QL.Data.Height.Integer
import QL.LinAlg.Form.Integer
import QL.LinAlg.Matrix.Inverse
public import QLStatement.P01.Lemmas.Five.Hiding

/-! # Preparation of the class state (Section 3.2): the map `F'`, the error and the state -/

public section

namespace QL.Sieve

open Crypto.Quantum Matrix QL.Ket Real Pair

variable {r ν k κ w : ℕ} (G W : Matrix (Fin r) (Fin r) ℤ)

/-- The vector `y'` with `b(y', χ_i) = α_i`, where `α_i` is congruent to `b(y, χ_i)`. -/
@[expose] noncomputable def reading (κ : ℕ) (y : Fin r → ℚ) : Fin r → ℚ :=
  (ratM W)⁻¹ *ᵥ fun i => centered (2 ^ κ) ((ratM W *ᵥ y) i)

open Classical in
/-- `F'` on a basis state, through the string that represents it. -/
@[expose] noncomputable def recover (l : Label G κ ν) : Fin ν → Fin r → ℚ :=
  let y j := reading W κ (ofDual G (∑ i, l.hnf i j • (l.cls i).rep))
  if ∀ j, y j ∈ dualLat G then y else 0

/-- The set `𝒴'` of the tuples with `|b(y_j, χ_i)| < 2^(κ-1)`, `κ = k + 1`. -/
@[expose]
def readable (k ν : ℕ) : Set (Fin ν → dualLat G) := {Y | ∀ j i, |(ratM G).bilin (Y j) (dualRows G W i)| < 2 ^ k}

/-- The basis `(v_i)` of `J^♯` that Lemma A.1 computes from `(χ_i)`. -/
@[expose] noncomputable def shortDual : Fin r → Fin r → ℚ := dualRows G (basisOfFullRank (ratM G)⁻¹ W)

variable {G W} (hG : Matrix.PosDef G) (W : Matrix (Fin r) (Fin r) ℤ) (R : ℚ) (d : ℕ)

/-- The class state of Definition 3.4; classes are stored as after Definition 3.4. -/
@[expose, reducible] noncomputable def classScheme (sSq : ℚ) (sStar : ℝ) (ν κ : ℕ) : Scheme (Fin r) (Cls G κ) r ν :=
  ⟨ratM G, dualLat G, [], level hG κ, sSq, sStar, shortDual G W, dualRows G 1, Cls.rep, recover G W⟩

theorem ok_classScheme (sSq : ℚ) (sStar : ℝ) (ν κ : ℕ) : (classScheme hG W sSq sStar ν κ).Ok where
  posDef := hG.map_intCast
  lat := isLattice_sharp hG.map_intCast
  finite := finite_cls hG
  mem_e := dualRows_mem hG _
  mem_base := dualRows_mem hG 1
  decode a y e := by
    rw [show y = dualVec hG a.rep from Subtype.ext (e.trans (latPoint_dualRows_one _)), level_dualVec, Cls.mk_rep hG]

/-- The parameters `ν = 4 r d`, `s² = d R`, `s_*² = s² (r + 2d) / 3` of Proposition 3.8. -/
noncomputable abbrev scheme (κ : ℕ) : Scheme (Fin r) (Cls G κ) r (4 * r * d) :=
  classScheme hG W (d * R) (radius r d (d * R)) (4 * r * d) κ

theorem ok_scheme (κ : ℕ) : (scheme hG W R d κ).Ok := ok_classScheme ..

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The register of `Prep`. -/
abbrev PrepReg (κ w : ℕ) (A : Type) : Type := (ok_scheme hG W R d κ).Reg w A

/-- `Prep |0⟩`: `ν` copies of the state `ψ` of Lemma A.11, then Step 2. -/
@[expose] noncomputable def prepState (κ : ℕ) (ψ : (Fin r → ZMod (2 ^ w)) × A → ℂ) : PrepReg hG W R d κ w A → ℂ :=
  (ok_scheme hG W R d κ).stateFrom ψ

/-- `Θ ⊗ |0⟩` -/
@[expose]
noncomputable def prepIdeal (κ w : ℕ) (a₀ : A) : PrepReg hG W R d κ w A → ℂ := (ok_scheme hG W R d κ).ideal w a₀

/-- `Δ` on the register of `Prep`. -/
@[expose] noncomputable def prepRep (k w : ℕ) (A : Type) [Fintype A] [DecidableEq A] :
    Representation (Gamma G k) (PrepReg hG W R d (k + 1) w A) :=
  letI := MulAction.compHom (ok_scheme hG W R d (k + 1)).Store (toAut G k)
  (permRep (Gamma G k) _).beside _

variable {W R d}

/-! ## The texts, on the finite register -/

section Texts
open Scheme.Ok (toStr_injective enc_toStr)

/-- The value `a` is held as the only member of its register. -/
@[expose] noncomputable def only {K A B : Type} [Enc K] (a : K) (C : Staged A B) : Staged A B :=
  .given (K := {x // x = a}) ⟨a, rfl⟩ fun _ => C

theorem along_only {K A₀ B₀ A B : Type} [Enc K] {a a' : K} {C₀ : Staged A₀ B₀} {C : K → Staged A B} {e e'}
    (h : C₀.Along e e' (C a)) (same : a' = a := by rfl) : (only a C₀).Along e e' (.given a' C) := by
  subst same
  exact .givenOn Subtype.val_injective (fun _ => rfl) fun x => x.2.symm ▸ h

variable (W R d) in
/-- The action on the finite register. -/
@[expose]
noncomputable def finiteAction (k w : ℕ) (A : Type) : Stab.Action (Gamma G k) (PrepReg hG W R d (k + 1) w A) :=
  .beside (fun x => .tidy (only (levelForm G (k + 1))
    (.writes (fun l : (ok_scheme hG W R d (k + 1)).Store => toAut G k x • l) id))) _

theorem is_action : (finiteAction hG W R d k w A).Is id (prepRep hG W R d k w A) :=
  letI := MulAction.compHom (ok_scheme hG W R d (k + 1)).Store (toAut G k)
  Stab.Action.Is.beside (Δ := permRep (Gamma G k) _) fun _ =>
    (Staged.mat_tidy _).trans ((Staged.mat_given ..).trans (Staged.mat_writes ..))

include hG in
theorem classRep_rep (a : Cls G κ) : classRep G κ a.rep = a.rep := by rw [classRep, ← Cls.rep_mk hG, Cls.mk_rep hG]

include hG in
/-- The element that represents the image of the class of `y`. -/
theorem classRep_mulVec (x : Gamma G k) (y : Fin r → ℤ) :
    classRep G (k + 1) ((1 + 2 • (G * x.lift)) *ᵥ y) = (toAut G k x (Submodule.Quotient.mk y)).rep := by
  rw [classRep, ← Cls.rep_mk hG, ← Gamma.ofInt_smul_mk, x.ofInt_lift]
  rfl

/-- The string of `B` is that of its class modulo `2^κ J`. -/
theorem classRep_coords (y : dualLat G) : classRep G κ (fun j => ((ratM G *ᵥ y.1) j).num) = (level hG κ y).rep :=
  dualVec_symm hG y ▸ (Cls.rep_mk hG _).symm

include hG in
private theorem classRep_moved (x : Gamma G k) (a : Cls G (k + 1)) :
    classRep G (k + 1) ((1 + 2 • (G * x.lift)) *ᵥ a.rep) = (toAut G k x a).rep := by
  rw [classRep_mulVec hG, Cls.mk_rep hG]

/-- On the strings `Γ` acts as on the basis states that they represent. -/
theorem onStr_toStr {sSq : ℚ} {sStar : ℝ} (x : Gamma G k) (l : (ok_classScheme hG W sSq sStar ν (k + 1)).Store) :
    onStr G x (Scheme.Ok.toStr l) = Scheme.Ok.toStr (toAut G k x • l) :=
  Scheme.Ok.moveBy_toStr _ (red := classRep G _) (next := fun c => classRep G _ ((1 + 2 • (G * x.lift)) *ᵥ c))
    (classRep_rep hG) (classRep_moved hG x) l

omit [Fintype A] [DecidableEq A] in
theorem along_action (x : Gamma G k) : (finiteAction hG W R d k w (A := A) x).Along (Prod.map Scheme.Ok.toStr id)
    (Prod.map Scheme.Ok.toStr id) (classAction G k _ x) :=
  have inj := toStr_injective (ok_scheme hG W R d (k + 1))
  .onFst Function.injective_id inj inj fun _ => .tidy (along_only (Scheme.Ok.along_moveBy _ (red := classRep G _)
    (next := fun c => classRep G _ ((1 + 2 • (G * x.lift)) *ᵥ c)) (classRep_rep hG) (classRep_moved hG x)
    fun c => ⟨_, (Cls.rep_mk hG c).symm⟩)) (enc_toStr _) (enc_toStr _)

end Texts

/-! ## Step 1 -/

private theorem centered_add {M t : ℚ} (hM : 0 < M) (ht : |t| < M / 2) (n : ℤ) : centered M (t + M * n) = t := by
  have : ⌈(t + M * n) / M - 1 / 2⌉ = n := by
    rw [Int.ceil_eq_iff, lt_sub_iff_add_lt, sub_le_iff_le_add, lt_div_iff₀ hM, div_le_iff₀ hM]
    constructor <;> linarith [abs_lt.1 ht]
  rw [centered, this, add_sub_cancel_right]

include hG in
private theorem pair_dualRows (y : Fin r → ℚ) (i : Fin r) : (ratM G).bilin y (dualRows G W i) = (ratM W *ᵥ y) i := by
  rw [bilin_apply, dualRows, mulVec_inv_cancel _ hG.map_intCast.isUnit_det, dotProduct_comm]
  rfl

include hG in
/-- The numbers `b(y, χ_i)` modulo `2^κ` determine `y`, if they are small, … -/
theorem reading_eq_of_residues (hW : W.det ≠ 0) {y y' : Fin r → ℚ}
    (residues : ∀ i, ∃ n : ℤ, (ratM G).bilin y' (dualRows G W i) = (ratM G).bilin y (dualRows G W i) + 2 ^ (k + 1) * n)
    (small : ∀ i, |(ratM G).bilin y (dualRows G W i)| < 2 ^ k) : reading W (k + 1) y' = y := by
  have entries (i) : centered (2 ^ (k + 1)) ((ratM W *ᵥ y') i) = (ratM W *ᵥ y) i := by
    obtain ⟨n, hn⟩ := residues i
    rw [← pair_dualRows hG, hn, centered_add (by positivity) (by simpa [pow_succ] using small i), pair_dualRows hG]
  rw [reading, funext entries, inv_mulVec_cancel _ ((det_map_ne_zero Int.cast_injective).2 hW).isUnit]

open scoped Pointwise in
/-- … and the class of `y` modulo `2^κ J` determines them. -/
private theorem reading_eq (hW : W.det ≠ 0) {y y' : dualLat G} (e : level hG (k + 1) y' = level hG (k + 1) y)
    (small : ∀ i, |(ratM G).bilin y (dualRows G W i)| < 2 ^ k) : reading W (k + 1) y' = y := by
  have congruent : y'.1 - y.1 ∈ (2 : ℤ) ^ (k + 1) • ℤ^r :=
    kernel_level hG ▸ mem_kernel.2 ⟨(y' - y).2, (map_sub ..).trans (sub_eq_zero.2 e)⟩
  exact reading_eq_of_residues hG hW (fun i => ((pair_of_sub_mem hG (dualRows_mem hG W i)).2 _ _ congruent).1.imp
    fun _ => sub_eq_iff_eq_add'.1) small

/-- `F'(F(Y)) = Y` for `Y ∈ 𝒴'`, as `Y = B_Y T_Y`. -/
private theorem recover_eq (hW : W.det ≠ 0) {Y : Fin ν → dualLat G} (hY : Pair.Spans Y) (small : Y ∈ readable G W k ν) :
    recover G W (label (ratM G) [] (level hG (k + 1)) (split r Y)) = vecs Y := by
  have := isLattice_sharp (L := ℤ^r) (S := ratM G) hG.map_intCast
  have cls (j) :
      level hG (k + 1) (dualVec hG (comb (fun i => (level hG (k + 1) ((split r Y).1 i)).rep) (split r Y).2 j)) =
      level hG (k + 1) (Y j) := by
    conv_rhs => rw [← (split_spec (Fintype.card_fin r) hY).2]
    simp only [Pair.comb, map_sum, map_zsmul, level_dualVec, Cls.mk_rep hG]
  have read (j) := reading_eq hG hW (cls j) (small j)
  simp only [coe_dualVec, Pair.comb] at read
  simp [recover, label, read, -zsmul_eq_mul]

/-- `F'`, from the vectors `y'_j`. -/
theorem ite_readings (l : (ok_scheme hG W R d κ).Store)
    [Decidable (∀ j, ((Scheme.Ok.toStr l).elim 0 (readings W (ratM G)⁻¹ (ratM W)⁻¹ κ)).2 j ∈ dualLat G)] :
    (if ∀ j, ((Scheme.Ok.toStr l).elim 0 (readings W (ratM G)⁻¹ (ratM W)⁻¹ κ)).2 j ∈ dualLat G then
      ((Scheme.Ok.toStr l).elim 0 (readings W (ratM G)⁻¹ (ratM W)⁻¹ κ)).2 else 0) = Scheme.Ok.ofStore l := by
  cases l
  · split_ifs <;> rfl
  · exact congrArg (@ite _ _ · _ _) (Subsingleton.elim ..)

/-! ## The parameters -/

variable (hr : 1 ≤ r) (hR : 2 ≤ R) (hW : IsShortDual G W R) (hd : 9 + 4 * log r ≤ d) (hκ : 2 * d * R ≤ 2 ^ (k + 1))

theorem nine_le (hd : 9 + 4 * log r ≤ d) : 9 ≤ d := by
  exact_mod_cast (show (9 : ℝ) ≤ d by linarith [log_natCast_nonneg r])

theorem five_le_of_reading (hR : 2 ≤ R) (hd : 9 + 4 * log r ≤ d) (hκ : 2 * d * R ≤ 2 ^ (k + 1)) : 5 ≤ k := by
  have large : 2 ^ 5 < 2 ^ (k + 1) := by logs [nine_le hd]
  exact Nat.lt_succ_iff.1 ((Nat.pow_lt_pow_iff_right one_lt_two).1 large)

private theorem quad_dualRows_le (hG : Matrix.PosDef G) (hW : IsShortDual G W R) (i : Fin r) :
    quad (ratM G) (dualRows G W i) ≤ R :=
  (hG.bilin_ofDual ..).trans_le (hW.short i)

private theorem diag_le (hG : Matrix.PosDef G) (hW : IsShortDual G W R) (i : Fin r) : rowsGram (ratM G)⁻¹ W i i ≤ R :=
  (hG.bilin_ofDual ..).ge.trans (quad_dualRows_le hG hW i)

/-- By Lemma A.1, `(v_i)` is a size-reduced basis, and its Gram-Schmidt vectors have norm at most `R^(1/2)`; its Gram
matrix has the determinant `1 / det G`. -/
theorem shortDual_spec (hG : Matrix.PosDef G) (hW : IsShortDual G W R) :
    IsBasis (shortDual G W) (dualLat G) ℚ ∧ IsSizeReduced (gramOn (ratM G).bilin (shortDual G W)) ∧
    (∀ i, gsSq (gramOn (ratM G).bilin (shortDual G W)) i ≤ R) ∧
    (gramOn (ratM G).bilin (shortDual G W)).det⁻¹ = G.det := by
  have unit := isUnit_det_basisOfFullRank (ratM G)⁻¹ hW.det_ne
  have given := posDef_rowsGram hG.map_intCast.inv hW.det_ne
  rw [shortDual, gram_dualRows hG, ← rowsGram_eq]
  refine ⟨(isBasis_dualTuple hG (U := (basisOfFullRank (ratM G)⁻¹ W)ᵀ)).2 (by rwa [det_transpose]),
    isSizeReduced_basisOfFullRank hG.map_intCast.inv hW.det_ne,
    fun i => (gsSq_basisOfFullRank_le hG.map_intCast.inv hW.det_ne i).trans
      ((gsSq_le_diag given i).trans (diag_le hG hW i)), ?_⟩
  rw [rowsGram_eq, det_mul, det_mul, det_transpose, det_nonsing_inv, mul_right_comm, det_map_ringHom, ← map_mul,
    Int.isUnit_mul_self unit, det_map_ringHom]
  simp

include hG hr hR hW hd in
/-- Proposition 3.8: `Θ` is defined, as the vectors `χ_i` have norm at most `s_*`. -/
theorem classData : ClassData (dualLat G) (ratM G) √(d * R : ℚ) (radius r d (d * R)) r (4 * r * d) := by
  have := nine_le hd
  have root_le : √R ≤ radius r d (d * R) := sqrt_le_sqrt (by logs)
  refine ⟨hG.map_intCast, isLattice_sharp hG.map_intCast, Fintype.card_fin r, by nlinarith, by positivity,
    by positivity, ?_⟩
  rw [eq_top_iff, ← (linearIndependent_dualRows hG hW.det_ne).span_eq_top_of_card_eq_finrank' (by simp)]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨dualRows_mem hG W i, (sqrt_le_sqrt (Rat.cast_le.2 (quad_dualRows_le hG hW i))).trans root_le⟩

include hr hR hW hd hκ in
theorem good_scheme : (scheme hG W R d (k + 1)).Good :=
  have four := kernel_level_le hG (show 2 ≤ k + 1 by have := five_le_of_reading hR hd hκ; omega)
  ⟨ok_scheme hG W R d _, classData hG hr hR hW hd, (shortDual_spec hG hW).1, four,
    (classData hG hr hR hW hd).injOn_label_nil four⟩

include hr hR hW hd hκ in
theorem hides_prepIdeal (a₀ : A) :
    Hides (prepRep hG W R d k w A) (Gamma.hidden k hG) (prepIdeal hG W R d (k + 1) w a₀) :=
  let h := ok_scheme hG W R d (k + 1)
  let := MulAction.compHom h.Store (toAut G k)
  (hides_classState hG (classData hG hr hR hW hd) (by have := five_le_of_reading hR hd hκ; omega)
    ⟨h.stores_store.injOn, fun x => h.stores_store.smul (toAut G k x)⟩).beside (nsq_ket _)

/-! ## Step 3 -/

/-- Inner products: `1 + (2d)^(1/2) < (2πd)^(1/2)`, … -/
private theorem one_add_sqrt_lt (hd : 9 + 4 * log r ≤ d) : 1 + √(2 * d) < √(2 * π * d) := by
  have h9 : (9 : ℝ) ≤ d := by exact_mod_cast nine_le hd
  have h1 : 4 ≤ √(2 * d : ℝ) := le_sqrt_of_sq_le (by linarith)
  have h2 : 1.7 ≤ √π := le_sqrt_of_sq_le (by linarith [pi_gt_three])
  rw [mul_right_comm, sqrt_mul (x := 2 * d) (by positivity)]
  nlinarith

include hG hr hR hW hd hκ in
/-- … so that the threshold `R d^(1/2) (1 + (2d)^(1/2)) / (2π)^(1/2)` is less than `d R ≤ 2^(κ-1)`; hence
`|b(y, χ_i)| ≥ 2^(κ-1)` has probability at most `e^(-d)`. -/
private theorem pr_unreadable_le (i : Fin r) : (law (ratM G) (dualLat G) (d * R)).prob
    {y | 2 ^ k ≤ |(ratM G).bilin y (dualRows G W i)|} ≤ exp (-d) := by
  have := isLattice_sharp (L := ℤ^r) (S := ratM G) hG.map_intCast
  have good := good_scheme hG hr hR hW hd hκ
  have half : d * R ≤ 2 ^ k := by rw [pow_succ] at hκ; linarith
  have threshold : (1 + √(2 * d)) ^ 2 / (2 * π) * ((d * R : ℚ) * R) ≤ (d * R : ℝ) ^ 2 :=
    calc (1 + √(2 * d)) ^ 2 / (2 * π) * ((d * R : ℚ) * R : ℝ)
        ≤ √(2 * π * d) ^ 2 / (2 * π) * ((d * R : ℚ) * R) := by gcongr; exact (one_add_sqrt_lt hd).le
      _ = (d * R : ℝ) ^ 2 := by
        rw [sq_sqrt (by positivity)]
        push_cast
        field
  refine (PMF.pr_mono _ fun y hy => threshold.trans ?_).trans
    (pr_pair_ge hG.map_intCast good.basis good.sSq_pos (two_pos.trans_le hR) (quad_dualRows_le hG hW i))
  rw [← sq_abs (Rat.cast _)]
  gcongr
  exact_mod_cast half.trans hy

/-- Rank: `π d / 4 ≥ 7 + log r`, … -/
private theorem seven_add_log_le (hd : 9 + 4 * log r ≤ d) : 7 + log r ≤ π * d / 4 := by
  nlinarith [pi_gt_d2, log_natCast_nonneg r]

/-- … hence `(1 + 2.01 e^(-π d / 4))^r ≤ 3 / 2`. -/
private theorem one_add_pow_le (hr : 1 ≤ r) (hd : 9 + 4 * log r ≤ d) : (1 + 2.01 * exp (-π * d / 4)) ^ r ≤ 3 / 2 := by
  have small : r * exp (-π * d / 4) ≤ 1 / 8 := by logs [seven_add_log_le hd]
  calc (1 + 2.01 * exp (-π * d / 4)) ^ r ≤ exp (2.01 * exp (-π * d / 4)) ^ r := by
        gcongr
        exact (add_comm ..).trans_le (add_one_le_exp _)
    _ = exp (2.01 * (r * exp (-π * d / 4))) := by rw [← exp_nat_mul, mul_left_comm]
    _ ≤ exp (2.01 * (1 / 8)) := by gcongr
    _ ≤ 3 / 2 := by interval

include hr hR hW hd hκ in
/-- `δ = 1 - 𝒟(𝒴 ∩ 𝒴') ≤ (ν + r + r ν) e^(-d)`. -/
theorem one_sub_mass_le : 1 - (scheme hG W R d (k + 1)).samples.prob
    ((scheme hG W R d (k + 1)).tuples ∩ readable G W k (4 * r * d)) ≤
      (4 * r * d + r + r * (4 * r * d)) * exp (-d) := by
  have := isLattice_sharp (L := ℤ^r) (S := ratM G) hG.map_intCast
  have good := good_scheme hG hr hR hW hd hκ
  have h9 : (9 : ℝ) ≤ d := by exact_mod_cast nine_le hd
  have mass := (one_add_dualMass_le hG.map_intCast good.basis (aSq := d) (by push_cast; linarith) (two_pos.trans_le hR)
    (shortDual_spec hG hW).2.2.1).trans (one_add_pow_le hr hd)
  have dual : dualMass (ratM G) (dualLat G) (d * R) ≤ 1 / 2 := by linarith
  have products := (PMF.pr_biUnion_le ..).trans (Finset.sum_le_card_nsmul Finset.univ _ _
    fun (p : Fin (4 * r * d) × Fin r) _ => (PMF.pr_pi_eval (fun _ : Fin (4 * r * d) => law (ratM G) (dualLat G) (d * R))
      p.1 _).trans_le (pr_unreadable_le hG hr hR hW hd hκ p.2))
  refine (one_sub_pr_tuples_le hG.map_intCast good.basis good.sSq_pos (Fintype.card_fin r) dual (by linarith)
    fun Y hY _ => ?_).trans ((add_le_add_right products _).trans_eq (by simp; ring))
  simpa [readable] using hY

/-- The error of Lemma A.11 is absorbed: `5 r ν e^(-π d) ≤ (√3 - √2) (r ν e^(-d))^(1/2)`, as `ν = 4 r d` and
`d ≥ 9 + 4 log r`. -/
private theorem error_le (hr : 1 ≤ r) (hd : 9 + 4 * log r ≤ d) :
    4 * r * d * (5 * r * exp (-π * d)) ≤ (√3 - √2) * √(r * (4 * r * d) * exp (-d)) := by
  have small : 4 * (4 * r * d * (5 * r * exp (-π * d))) ≤ √(r * (4 * r * d) * exp (-d)) := by logs [hd]
  have gap : 1 / 4 ≤ √3 - √2 := by interval
  nlinarith [sqrt_nonneg (r * (4 * r * d) * exp (-d))]

private theorem sqrt_add_le (hr : 1 ≤ r) (hd : 9 + 4 * log r ≤ d) {A : ℝ} (hA : r * (4 * r * d) * exp (-d) ≤ A) :
    √(2 * A) + 4 * r * d * (5 * r * exp (-π * d)) ≤ √(3 * A) := by
  have h := (error_le hr hd).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hA)
    (sub_nonneg.2 (sqrt_le_sqrt (by norm_num))))
  rw [sqrt_mul zero_le_two, sqrt_mul zero_le_three]
  linarith

include hr hR hW hd hκ in
/-- Proof of 3.8, Step 3: `ψ` is as in Lemma A.11 with the error bound `ε / ν`, in registers that represent all vectors
of norm at most `s_*`. -/
theorem knorm_prepState_sub_le {ψ : (Fin r → ZMod (2 ^ w)) × A → ℂ} (hψ : nsq ψ = 1) {a₀ : A} {ε : ℝ}
    (near : gap (·, a₀) (fun z i => (z i).valMinAbs)
      ψ (squareRootState (formLaw (coordForm (ratM G) (shortDual G W) (d * R)) 0)) ≤
      5 * r * exp (-π * d) + ε / (4 * r * d))
    (wide : ∀ z : Fin r → ℤ, len (ratM G) (latticePoint (shortDual G W) z) ≤ radius r d (d * R) → ∀ i,
    2 * |z i| < 2 ^ w) :
    knorm (prepState hG W R d (k + 1) ψ - prepIdeal hG W R d (k + 1) w a₀) ≤
      √(3 * (4 * r * d + r + r * (4 * r * d)) * exp (-d)) + ε := by
  have hν : (0 : ℝ) < 4 * r * d := by have := nine_le hd; positivity
  have error := (good_scheme hG hr hR hW hd hκ).knorm_stateFrom_sub_le hψ (c := 1) norm_one
    (le_trans (by rw [one_smul]) near) wide
    (fun Y hY => recover_eq hG hW.det_ne hY.1.1 hY.2) (one_sub_mass_le hG hr hR hW hd hκ)
  have absorb := sqrt_add_le hr hd (A := (4 * r * d + r + r * (4 * r * d)) * exp (-d)) (by gcongr; linarith)
  simp only [one_pow, one_smul, Nat.cast_mul, Nat.cast_ofNat, mul_add _ _ (ε / _), mul_div_cancel₀ _ hν.ne'] at error
  rw [mul_assoc 3]
  exact error.trans (by linarith)

/-! ## The circuit of Lemma A.11 -/

/-- Lemma A.11 for `J^♯`, the basis `(v_i)`, `s² = d R`, `a² = d` and the error bound `ε / ν`. -/
@[expose] noncomputable def column (β : ℕ) (R : ℚ) (d : ℕ) (ε : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) :
    (Fin r → ZMod (2 ^ columnWidth r β d ε)) × ColumnAnc r β d ε → ℂ :=
  kleinOp d (ε / (4 * r * d)) (kleinBits (dataBits β d)) _ (gramOn (ratM G).bilin (shortDual G W)) (d * R) *ᵥ ket 0

/-- The data of Proposition 3.8, but for `κ` and the bits of `(χ_i)` and `ε`. -/
@[sign] structure PrepInput (β : ℕ) (R : ℚ) (d : ℕ) (ε : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) : Prop where
  one_le : 1 ≤ r
  two_le : 2 ≤ R
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 2
  form : Matrix.PosDef G
  short : IsShortDual G W R
  leafCount_R : leafCount R ≤ β
  leafCount_G : leafCount G ≤ β
  le_d : 9 + 4 * log r ≤ d

namespace PrepInput

variable {β : ℕ} {ε : ℚ} (h : PrepInput β R d ε G W)
include h

theorem r_le : r ≤ β := (rows_le_leafCount G).trans h.leafCount_G

private theorem R_le : R ≤ 2 ^ β := (le_abs_self _).trans (rat_abs_le_of_leafCount h.leafCount_R)

private theorem inv_det_le : (gramOn (ratM G).bilin (shortDual G W)).det⁻¹ ≤ 2 ^ β := by
  rw [(shortDual_spec h.form h.short).2.2.2]
  exact_mod_cast Int.le_natAbs.trans
    (Int.ofNat_le.2 ((IntMatrix.natAbs_det_le G).trans (pow_le_pow_right₀ one_le_two h.leafCount_G)))

/-- Step 2: the data of Lemma A.11, but for `ε / ν`, have polynomially many bits; the entries of the Gram matrix are at
most `r R` by Lemma A.1. -/
private theorem bits_data : leafCount (gramOn (ratM G).bilin (shortDual G W), (d * R : ℚ), (d : ℚ)) ≤ dataBits β d := by
  obtain ⟨N, N_pos, N_le, den⟩ := ht_rat.1 ((IntMatrix.ht_inv G).mono h.leafCount_G)
  have entry (i j) : leafCount (rowsGram (ratM G)⁻¹ (basisOfFullRank (ratM G)⁻¹ W) i j) ≤ 4 * β + 2 * (2 * β) + 8 := by
    refine leafCount_rat_le_of_le ((Den.den_le ?_ N_pos).trans N_le)
      ((abs_gram_basisOfFullRank_le h.form.map_intCast.inv h.short.det_ne (diag_le h.form h.short) i j).trans
        (by logs [h.R_le, h.r_le]))
    have inverse (a b) : Den N ((ratM G)⁻¹ a b) := (den a b).1
    simp only [rowsGram_eq, mul_apply, map_apply, transpose_apply]
    exact .sum fun b _ => (Den.mul (.sum fun a _ => ((Den.intCast (d := 1) _).mul (inverse a b)).of_dvd (by simp))
      (.intCast (d := 1) _)).of_dvd (mul_one N).dvd
  have form := (leafCount_le_of_shape G entry).trans
    (Nat.add_le_add h.leafCount_G (Nat.mul_le_mul_right _ ((card_mul_card_le G).trans h.leafCount_G)))
  have level : leafCount (d : ℚ) ≤ 4 * 0 + 2 * d + 8 := leafCount_rat_le_of_le (by simp) (by logs)
  have width := (leafCount_rat_mul_lt d R).le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (max_le (level.trans (Nat.le_add_right _ β)) (h.leafCount_R.trans (Nat.le_add_left ..)))))
  rw [shortDual, gram_dualRows h.form, ← rowsGram_eq]
  refine (Nat.add_le_add form (Nat.add_le_add width level)).trans ?_
  rw [dataBits]
  nlinarith [Nat.le_mul_self β]

/-- Step 2: Lemma A.11 applies to `J^♯`, the basis `(v_i)`, `s² = d R` and `a² = d`. -/
theorem kleinData : KleinData d (ε / (4 * r * d)) (gramOn (ratM G).bilin (shortDual G W)) (d * R) := by
  obtain ⟨basis, -, short, -⟩ := shortDual_spec h.form h.short
  have := nine_le h.le_d
  refine ⟨h.form.map_intCast.isInner.posDef basis.indep, by positivity, by logs [h.ε_le], by positivity, ?_,
    fun i => by gcongr; exact short i⟩
  have smoothing : exp (-π * d) ≤ 1 / (24 * r) := by logs [h.le_d]
  exact_mod_cast smoothing

theorem kleinData_rows :
    KleinData d (ε / (4 * r * d)) (rowsGram (ratM G)⁻¹ (basisOfFullRank (ratM G)⁻¹ W)) (d * R) := by
  simpa only [shortDual, gram_dualRows h.form, rowsGram_eq] using h.kleinData

theorem wide (z : Fin r → ℤ) (hz : len (ratM G) (latticePoint (shortDual G W) z) ≤ radius r d (d * R)) (i : Fin r) :
    2 * |z i| < 2 ^ columnWidth r β d ε := by
  obtain ⟨-, reduced, short, -⟩ := shortDual_spec h.form h.short
  have hw : 2 * β ^ 2 + β + 2 * d + 2 ≤ columnWidth r β d ε := le_max_right ..
  refine two_mul_abs_lt h.kleinData.pos reduced short h.R_le h.inv_det_le h.r_le (a := 2 * β + 3 * d) (by nlinarith)
    ((Pair.quad_gram z).trans_le (Rat.cast_le (K := ℝ).1 ?_)) i
  refine ((sqrt_le_sqrt_iff (by positivity)).1 hz).trans ?_
  logs [h.R_le, h.r_le, nine_le h.le_d]

theorem classData : ClassData (dualLat G) (ratM G) √(d * R : ℚ) (radius r d (d * R)) r (4 * r * d) :=
  Sieve.classData h.form h.one_le h.two_le h.short h.le_d

theorem nsq_column : nsq (column β R d ε G W) = 1 :=
  (nsq_mulVec_of_isometry _ (lem_superposition.unitary h.kleinData) _).trans (nsq_ket _)

/-- Proposition 3.8: `Prep |0⟩` is a unit vector. -/
theorem nsq_prepState : nsq (prepState h.form W R d κ (column β R d ε G W)) = 1 :=
  Scheme.Ok.nsq_stateFrom _ h.nsq_column

/-- Proposition 3.8, the distance of `Prep |0⟩` from `Θ ⊗ |0⟩`, for `κ = k + 1`. -/
theorem knorm_sub_le (hκ : 2 * d * R ≤ 2 ^ (k + 1)) :
    knorm (prepState h.form W R d (k + 1) (column β R d ε G W) - prepIdeal h.form W R d (k + 1) _ 0) ≤
      √(3 * (4 * r * d + r + r * (4 * r * d)) * exp (-d)) + ε :=
  have near := lem_superposition.distance (w := columnWidth r β d ε) h.kleinData
    (lem_superposition.fits h.kleinData h.bits_data) (le_max_left ..)
  knorm_prepState_sub_le h.form h.one_le h.two_le h.short h.le_d hκ h.nsq_column
    (by simpa [column, coordForm] using near) h.wide

/-! ### The map `F` -/

omit h in
variable (R d G W) in
/-- `(T_Y, B_Y)` for the tuple with the coordinates `z` in the basis `(v_i)`. -/
noncomputable abbrev parts (z : Fin (4 * r * d) → Fin r → ℤ) :=
  tupleParts (basisOfFullRank (ratM G)⁻¹ W) (ratM G)⁻¹ (d * R * (r + 2 * d) / 3) z

/-- This tuple, by its coordinates in the dual basis. -/
theorem vec_eq (z : Fin (4 * r * d) → Fin r → ℤ) : (fun j => (ok_scheme h.form W R d κ).vec (z j)) =
    dualTuple h.form (of z * basisOfFullRank (ratM G)⁻¹ W)ᵀ := by
  have tuple : (fun j => (ok_scheme h.form W R d κ).vec (z j)) =
      comb (dualTuple h.form (basisOfFullRank (ratM G)⁻¹ W)ᵀ) (of z)ᵀ :=
    funext fun j => Subtype.ext (by simp [Scheme.Ok.vec, Pair.comb, latticePoint_apply]; rfl)
  rw [tuple, comb_dualTuple, ← transpose_mul]

open Classical in
/-- Lemma 3.3 for `Y ∈ 𝒴`. -/
theorem parts_eq (κ : ℕ) (z : Fin (4 * r * d) → Fin r → ℤ) :
    let Y := dualTuple h.form (of z * basisOfFullRank (ratM G)⁻¹ W)ᵀ
    parts G W R d z =
      if Y ∈ (scheme h.form W R d κ).tuples then some ((split r Y).2, vecs (split r Y).1) else none := by
  have := isLattice_sharp (L := ℤ^r) (S := ratM G) h.form.map_intCast
  have basis : IsBasis (vecs (dualTuple h.form 1)) (dualLat G) ℚ := (isBasis_dualTuple h.form).2 (by simp)
  rw [parts, tupleParts]
  generalize (of z * basisOfFullRank (ratM G)⁻¹ W)ᵀ = M
  have tuple : dualTuple h.form M = comb (dualTuple h.form 1) M := by rw [comb_dualTuple, Matrix.one_mul]
  have norm (j) : quad (ratM G)⁻¹ (ratV (M.col j)) ≤ d * R * (r + 2 * d) / 3 ↔
      len (ratM G) (vecs (dualTuple h.form M) j) ≤ radius r d (d * R) := by
    have value : quad (ratM G) (vecs (dualTuple h.form M) j) = quad (ratM G)⁻¹ (ratV (M.col j)) :=
      h.form.bilin_ofDual ..
    rw [sqrt_le_sqrt_iff (by push_cast; positivity), value]
    norm_cast
  have spans : LinearIndependent ℤ M.row ↔ Pair.Spans (dualTuple h.form M) :=
    tuple ▸ ((spans_comb_iff basis).trans spans_iff).symm
  refine if_ctx_congr (and_congr spans (forall_congr' norm)) (fun good => ?_) fun _ => rfl
  rw [tuple, split_comb basis (spans_iff.2 (spans.2 good.1)), comb_dualTuple, Matrix.one_mul]
  rfl

/-- The map `F` on strings. -/
private theorem map_parts (z : Fin (4 * r * d) → Fin r → ℤ) :
    (parts G W R d z).map (threeEntries G (levelForm G κ)) =
      Scheme.Ok.toStr ((ok_scheme h.form W R d κ).forward z) := by
  rw [h.parts_eq κ, Scheme.Ok.forward, h.vec_eq]
  split_ifs with good
  · rw [Scheme.Ok.toStore_of_mem _ good]
    exact congrArg some (Prod.ext (funext fun i => classRep_coords h.form _) rfl)
  · rw [Scheme.Ok.toStore_of_notMem _ good]
    rfl

omit h in
variable (R d G W) in
/-- The values that occur. -/
abbrev Parts : Type := {x // ∃ z, x = parts G W R d z}

/-- `F(Y)`, from such a value. -/
@[expose] noncomputable def ofParts (κ : ℕ) (x : Parts G W R d) : (ok_scheme h.form W R d κ).Store :=
  (ok_scheme h.form W R d κ).forward x.2.choose

private theorem toStr_ofParts (x : Parts G W R d) :
    Scheme.Ok.toStr (h.ofParts κ x) = x.1.map (threeEntries G (levelForm G κ)) := by
  rw [ofParts, ← h.map_parts, ← x.2.choose_spec]

/-- `F(Y)` is computed into the finite register. -/
@[expose] noncomputable def computeF (κ w : ℕ) (A : Type) [Enc A] :
    Staged (Samples (4 * r * d) r w A) (PrepReg h.form W R d κ w A) :=
  .computing (K := Parts G W R d) (fun s => ⟨_, s.coords, rfl⟩) (fun b => ⟨_, b.2.coords, rfl⟩) fun x =>
    .writes (fun s => (h.ofParts κ x, s)) (·.1)

private theorem mat_computeF {A : Type} [Enc A]
    [DecidableEq ((ok_scheme h.form W R d κ).Store × Samples (4 * r * d) r w A)] :
    (h.computeF κ w A).mat = Crypto.funMatrix fun s => ((ok_scheme h.form W R d κ).forward s.coords, s) :=
  have value (z) : h.ofParts κ ⟨_, z, rfl⟩ = (ok_scheme h.form W R d κ).forward z :=
    Scheme.Ok.toStr_injective _ ((h.toStr_ofParts _).trans (h.map_parts _))
  (mat_computing_writes ..).trans (congrArg _ (funext fun s => congrArg (·, s) (value _)))

private theorem along_computeF {A : Type} [Enc A] : (h.computeF κ w A).Along id (Prod.map Scheme.Ok.toStr id)
    (toStr G (basisOfFullRank (ratM G)⁻¹ W) (ratM G)⁻¹ (levelForm G κ) (d * R * (r + 2 * d) / 3)) := by
  have held := Subtype.val_injective (p := fun x => ∃ z, x = parts G W R d z)
  have before := Function.injective_id (α := Samples (4 * r * d) r w A)
  have after := (Scheme.Ok.toStr_injective (ok_scheme h.form W R d κ)).prodMap before
  refine .tidy (.seq (.writes before (held.prodMap before) (fun _ => rfl) (fun s _ => ⟨s, rfl⟩) fun _ => rfl)
    (.seq (.controlled held (fun _ => rfl) before after fun x => ?_)
      (.adj (.writes after (held.prodMap after) (fun _ => rfl) ?_ fun _ => rfl))))
    (fun _ => rfl) fun b => congrArg (· ⫶ enc b.2) (Scheme.Ok.enc_toStr _ b.1)
  · exact .writes before after (fun _ => Prod.ext (h.toStr_ofParts x).symm rfl) (fun s _ => ⟨s, rfl⟩)
      fun b => Scheme.Ok.enc_toStr _ b.1
  · exact fun _ ⟨p, same⟩ => ⟨p.2, congrArg Prod.snd same⟩

/-! ### The circuit

Operators and laws need a finite register. So the text `prepCircuit` is read on the strings that occur, cut at the
values that it holds; `along_prep` says that it is the same circuit, stage by stage. -/

/-- The sampler for the Gram matrix `H` of `(v_i)`, and Step 2. -/
@[expose] noncomputable def afterGram (k : ℕ) (H : Matrix (Fin r) (Fin r) ℚ) :
    Staged Unit (PrepReg h.form W R d (k + 1) (columnWidth r β d ε) (ColumnAnc r β d ε)) :=
  classStagesBy (.seq (.map fun _ => 0) (superposition d (ε / (4 * r * d)) (kleinBits (dataBits β d)) _ H (d * R)))
    (h.computeF (k + 1) _ _) fun l =>
      ((Scheme.Ok.toStr l).elim 0 (readings W (ratM G)⁻¹ (ratM W)⁻¹ (k + 1)),
        (ok_scheme h.form W R d (k + 1)).backward l)

/-- The stages of the circuit of Proposition 3.8 that follow the computation of `(v_i)`. -/
@[expose] noncomputable def afterBasis (k : ℕ) :
    Staged Unit (PrepReg h.form W R d (k + 1) (columnWidth r β d ε) (ColumnAnc r β d ε)) :=
  .given (rowsGram (ratM G)⁻¹ (basisOfFullRank (ratM G)⁻¹ W)) fun H =>
    only (levelForm G (k + 1)) <| only (ratM W)⁻¹ (h.afterGram k H)

/-- The stages that follow the computation of `G⁻¹`. -/
@[expose] noncomputable def afterInverse (k : ℕ) :
    Staged Unit (PrepReg h.form W R d (k + 1) (columnWidth r β d ε) (ColumnAnc r β d ε)) :=
  only (flagBasis W) <| only (of (gsMu (rowsGram (ratM G)⁻¹ (flagBasis W)))) <|
    only (sizeRed (rowsGram (ratM G)⁻¹ (flagBasis W))) <| only (basisOfFullRank (ratM G)⁻¹ W) (h.afterBasis k)

/-- The circuit of Proposition 3.8 on the finite register. -/
@[expose] noncomputable def circuit (k : ℕ) :
    Staged Unit (PrepReg h.form W R d (k + 1) (columnWidth r β d ε) (ColumnAnc r β d ε)) :=
  only (ratM G)⁻¹ (h.afterInverse k)

/-- Proposition 3.8: `circuit` maps `|0⟩` to `prepState`. -/
theorem mat_circuit : (fun y => (h.circuit k).mat y ()) = prepState h.form W R d (k + 1) (column β R d ε G W) := by
  classical
  simp only [circuit, afterInverse, afterBasis, afterGram, only, Staged.mat_given]
  rw [mat_classStagesBy _ h.mat_computeF, Scheme.Ok.mat_classStages, Staged.mat_map_seq,
    mat_superposition, column, shortDual, gram_dualRows h.form, ← rowsGram_eq, mulVec_single_one]
  rfl

/-- The map `F'` on strings. -/
private theorem ofStr_eq (l : (ok_scheme h.form W R d κ).Store) :
    (ofStr G W (basisOfFullRank (ratM G)⁻¹ W) (ratM G)⁻¹ (ratM W)⁻¹ κ (Scheme.Ok.toStr l)).2 =
      (ok_scheme h.form W R d κ).backward l := by
  simp only [ofStr, ite_readings]
  rfl

/-- The sampler and Step 2 on the strings that occur. -/
private theorem along_afterGram (H : Matrix (Fin r) (Fin r) ℚ) :
    (h.afterGram k H).Along id (Prod.map Scheme.Ok.toStr id) (classStagesBy
      (.seq (.map fun _ => 0) (superposition d (ε / (4 * r * d)) (kleinBits (dataBits β d)) _ H (d * R)))
      (toStr G (basisOfFullRank (ratM G)⁻¹ W) (ratM G)⁻¹ (levelForm G (k + 1)) (d * R * (r + 2 * d) / 3))
      (ofStr G W (basisOfFullRank (ratM G)⁻¹ W) (ratM G)⁻¹ (ratM W)⁻¹ (k + 1))) :=
  have subtracts := Scheme.Ok.along_subtracting _ (Scheme.Ok.toStr_injective _) (Scheme.Ok.enc_toStr _) h.ofStr_eq
  (Staged.Along.refl _).seq ((Staged.Along.refl _).seq (h.along_computeF.seq subtracts))

/-- Proposition 3.8: `circuit` is the text `prepCircuit` on the strings that occur. -/
theorem along_prep : (h.circuit k).Along id (Prod.map Scheme.Ok.toStr id) (prepCircuit β R d (k + 1) ε G W) := by
  refine along_only (a := (ratM G)⁻¹) ?_
  refine along_only (a := flagBasis W) ?_
  refine along_only (a := of (gsMu (rowsGram (ratM G)⁻¹ (flagBasis W)))) ?_
  refine along_only (a := sizeRed (rowsGram (ratM G)⁻¹ (flagBasis W))) ?_ (reducingRows_gsMu _)
  refine along_only (a := basisOfFullRank (ratM G)⁻¹ W) (.given fun H => ?_)
  exact along_only (a := levelForm G (k + 1)) (along_only (a := (ratM W)⁻¹) (h.along_afterGram H))

end PrepInput

end QL.Sieve
