/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Grid
import QL.P02.Q.StepBase
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Algo.Lattice.Basis.Poly
public import QL.Algo.Draw.Lattice.Bits
import QL.Num.Logs.Basic
import QL.Algo.Draw.Klein.Rules
import QL.Lattice.Euclid.Flag.Basic

/-! # The points of `𝔾` and of `X` over `ℚ`; samples from `D_(𝔾, s)` with random bits, as coefficient vectors -/

public section

namespace QL.P02

open Euclid Real Matrix
open scoped Pointwise

variable {d l p : ℕ} {B : List (QVec d)} {sq : ℚ}

theorem vecR_gptQ {B : List (QVec d)} (h : Indep B) (l e) : toSpace (gptQ B l e) = gridPoint (fam B) l e := by
  simp [gptQ, h.vecR_dualOf_mulVec, gridPoint]

theorem vecR_xptQ (B : List (QVec d)) (y) : toSpace (xptQ B y) = latticePoint (fam B) y := by
  simp only [xptQ, vecR_vecMul, latticePoint_apply, Rat.cast_intCast, Int.cast_smul_eq_zsmul]

theorem xptQ_mem (B : List (QVec d)) (y : Coefficients B.length) : toSpace (xptQ B y) ∈ latL B :=
  mem_spanZ.1 (mem_spanZ_iff.2 ⟨y, rfl⟩)

theorem gptQ_dotProduct (h : Indep B) (e : Coefficients B.length) (j : Fin B.length) :
    gptQ B l e ⬝ᵥ B[j] = e j / 2 ^ l := by
  rw [dotProduct_comm]
  change ((rowsOf B)ᵀᵀ *ᵥ gptQ B l e) j = _
  rw [gptQ, mulVec_mulVec, (indep_iff_rat.1 h).transpose_mul_dualOf, one_mulVec]

theorem gridCoef_gptQ (h : Indep B) (e) : gridCoef B l (gptQ B l e) = e := funext fun j => by
  rw [gridCoef, gptQ_dotProduct h, mul_div_cancel₀ _ (by positivity), Rat.num_intCast]

theorem gptQ_add (e e' : Coefficients B.length) : gptQ B l (e + e') = gptQ B l e + gptQ B l e' := by
  simp only [gptQ, ← mulVec_add]
  congr 1
  funext j
  simp [add_div]

theorem mem_spanZ_dualL {y} : y ∈ listSpan ℤ (dualL B) ↔ ∃ z, y = gptQ B l (2 ^ l • z) := by
  rw [mem_spanZ, dualL, ← lat_eq_latL]
  exact Common.mem_latP.trans (exists_congr fun z => by simp [gptQ]; rfl)

theorem cosetRep_red_sub (e) : cosetRep B l (Ket.residueOf _ e) - gptQ B l e ∈ listSpan ℤ (dualL B) := by
  obtain ⟨w, lift, -⟩ := exists_val_red (l := l) (fam B) e
  exact mem_spanZ_dualL.2 ⟨w, by rw [cosetRep, lift, gptQ_add, add_sub_cancel_left]⟩

/-- The distribution of `drawG`. -/
@[expose] noncomputable def drawGLaw (B : List (QVec d)) (l : ℕ) (sq : ℚ) (p : ℕ) : PMF (Coefficients B.length) :=
  Draw.kleinZLaw (fineGram B l) 0 sq p

theorem dist_drawG (B : List (QVec d)) (l : ℕ) (sq : ℚ) (p : ℕ) : (drawG B l sq p).Dist .fair (drawGLaw B l sq p) :=
  Draw.dist_kleinZ _ _ _ _

theorem Indep.posDef_fineGram (h : Indep B) (l : ℕ) : (fineGram B l).PosDef := h.posDef.inv.smul (by positivity)

theorem Indep.map_fineGram (h : Indep B) (l : ℕ) :
    (fineGram B l).map (Rat.cast : ℚ → ℝ) = gram ℝ fun j => (2 ^ l : ℝ)⁻¹ • dualFamily (fam B) j := by
  ext i j
  have := congrFun₂ (gram_dualFamily h) i j
  rw [gram_fam, Matrix.inv_map_ringHom, gram_apply] at this
  simp only [gram_apply, real_inner_smul_left, real_inner_smul_right, this, fineGram, map_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, ← mul_pow]
  norm_num

/-- `‖g̃_c‖ ≤ ‖g_c‖` for `g_c = b_c^* / R`: a bound `a ‖g_c‖² ≤ s²` gives `a ≤ s² / ‖g̃_c‖²`. -/
theorem Indep.mul_gsSq_fineGram_le (h : Indep B) (pos : 0 < sq) {a : ℝ} (ha : 0 ≤ a) {c}
    (fine : √a * ‖dualFamily (fam B) c‖ ≤ √sq * 2 ^ l) : a * (gsSq (fineGram B l) c : ℚ) ≤ sq := by
  have posDef := h.posDef_fineGram l
  have diagonal : ((gsSq (fineGram B l) c : ℚ) : ℝ) ≤ fineGram B l c c :=
    mod_cast gsSq_le_diag posDef c
  have squared := pow_le_pow_left₀ (by positivity) fine 2
  rw [mul_pow, mul_pow, sq_sqrt ha, sq_sqrt (by positivity), ← div_le_iff₀ (by positivity)] at squared
  grw [diagonal, ← squared]
  rw [← map_apply (f := Rat.cast), h.map_fineGram, gram_apply, real_inner_self_eq_norm_sq, norm_smul]
  simp [mul_pow, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The hypothesis of Lemma A.2 (a) for the basis `R⁻¹ (b_j^*)` and `s² = sq`. -/
structure GridWide (B : List (QVec d)) (l : ℕ) (sq : ℚ) : Prop where
  pos : 0 < sq
  le : ∀ c, ‖dualFamily (fam B) c‖ * √(log (2 * B.length + 4) / π) ≤ 2 ^ l * √sq

theorem Fine.gridWide {n : ℕ} {s : ℚ} (fine : Fine (fam B) l n (1 / s)) (rank : B.length ≤ n) (hn : 1 ≤ n)
    (pos : 0 < s) : GridWide B l (s ^ 2) := by
  have s0 : (0 : ℝ) < s := mod_cast pos
  refine ⟨by positivity, fun c => ?_⟩
  have P : √(log (2 * B.length + 4) / π) ≤ 4 * √n := by
    logs [log (2 * B.length + 4) ≤ 16 * n, 0 < log (2 * B.length + 4)]
  have := fine c
  rw [mul_right_comm, mul_one_div, div_le_iff₀ s0] at this
  grw [P, Rat.cast_pow, sqrt_sq s0.le, mul_comm, this]

theorem Indep.tv_drawGLaw (h : Indep B) (ok : GridWide B l sq) (hp : 8 ≤ p) :
    (drawGLaw B l sq p).totalVariation (gridGaussian (fam B) l √sq) ≤ 2⁻¹ ^ p := by
  have posDef := h.posDef_fineGram l
  have wide (c) : log (2 * B.length + 4) / π ≤ (Klein.sqAt (fineGram B l) sq c : ℚ) := by
    rw [Klein.sqAt, Rat.cast_div, le_div_iff₀ (mod_cast gsSq_pos posDef c)]
    have nonneg : 0 ≤ log (2 * B.length + 4) := log_nonneg (by linarith [B.length.cast_nonneg (α := ℝ)])
    exact h.mul_gsSq_fineGram_le ok.pos (div_nonneg nonneg pi_pos.le)
      ((mul_comm ..).trans_le ((ok.le c).trans_eq (mul_comm ..)))
  have form (z : Coefficients B.length) : ((quad (fineGram B l) fun j => (0 : Fin _ → ℚ) j + z j : ℚ) : ℝ) =
      ‖gridPoint (fam B) l z‖ ^ 2 := by
    rw [← latPoint_grid, latticePoint_eq_sum_cast ℝ, ← quad_gram, ← h.map_fineGram]
    simp [quad_apply, dotProduct, mulVec]
  refine le_of_eq_of_le ?_ (Draw.tv_kleinZLaw (t := 0) posDef ok.pos wide hp)
  simp only [form, gridGaussian, sq_sqrt (Rat.cast_nonneg.2 ok.pos.le), drawGLaw]

/-! ## What is computed once from the basis -/

/-- The Gram matrix of the dual basis and its Gram-Schmidt numbers at width `1`. -/
@[expose] noncomputable def dualFrame (B : List (QVec d)) :
    Matrix (Fin B.length) (Fin B.length) ℚ × Klein.Ortho B.length := ((gramL B)⁻¹, Klein.ortho (gramL B)⁻¹ 1)

/-- The same for the basis itself, and `dualFrame B`. -/
@[expose] noncomputable def basisFrame (B : List (QVec d)) :
    (Matrix (Fin B.length) (Fin B.length) ℚ × Klein.Ortho B.length) ×
      Matrix (Fin B.length) (Fin B.length) ℚ × Klein.Ortho B.length :=
  ((gramL B, Klein.ortho (gramL B) 1), dualFrame B)

/-- The numbers at any width, and for any multiple of the Gram matrix, come from those at width `1`. -/
theorem ortho_smul {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) {c : ℚ} (hc : c ≠ 0) (sq : ℚ) :
    Klein.ortho (c⁻¹ • G) sq = (fun i => c * sq * (Klein.ortho G 1).1 i, (Klein.ortho G 1).2) := by
  refine Prod.ext (funext fun i => ?_) (Matrix.ext fun j i => gsMu_smul (inv_ne_zero hc) G j i)
  simp [Klein.ortho, Klein.sqAt, gsSq_smul (inv_ne_zero hc), div_eq_mul_inv, mul_assoc, mul_comm c]

variable {Γ : Ctx} {d l p : Γ.ι → ℕ} {B : ∀ i, List (QVec (d i))} {sq : Γ.ι → ℚ}

@[poly] theorem poly_gridCoef {y : ∀ i, QVec (d i)} (hB : Poly Γ B) (hl : PolyU Γ l) (hy : Poly Γ y) :
    Poly Γ fun i => gridCoef (B i) (l i) (y i) :=
  .lam (.fin hB.un_length) (((Poly.const 2).rat_pow hl.weaken).rat_mul
    (Poly.dotProduct (.const 1) hy.weaken ((poly_rowsOf hB).rows.weaken.app .var))).rat_num

/-- A point of the grid is a combination of the members of the dual basis. -/
theorem poly_gptQ_of_dual {e : ∀ i, Coefficients (B i).length} (hD : Poly Γ fun i => dualL (B i)) (hd : PolyU Γ d)
    (hB : Poly Γ B) (hl : PolyU Γ l) (he : Poly Γ e) : Poly Γ fun i => gptQ (B i) (l i) (e i) := by
  exact (Poly.vecMul (.const 1) (.fin hd) (by poly) (poly_dualOf_of_dualL hd hB hD)).congr fun _ =>
    vecMul_transpose ..

@[poly] theorem poly_xptQ {y : ∀ i, Coefficients (B i).length} (hd : PolyU Γ d) (hB : Poly Γ B)
    (hy : Poly Γ y) : Poly Γ fun i => xptQ (B i) (y i) := by
  poly [xptQ]

/-- The Gram-Schmidt numbers are scaled, not computed again. -/
theorem poly_ortho_smul {k : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℚ} {c : Γ.ι → ℚ}
    (table : Poly Γ fun i => Klein.ortho (G i) 1) (hc : Poly Γ c) (ne : ∀ i, c i ≠ 0) (hs : Poly Γ sq) :
    Poly Γ fun i => Klein.ortho ((c i)⁻¹ • G i) (sq i) := by
  have factor := hc.rat_mul hs
  exact ((Poly.lam table.fst.enum_of_fun (factor.weaken.rat_mul (table.fst.weaken.app .var))).mk table.snd).congr
    fun i => (ortho_smul _ (ne i) _).symm

theorem poly_ortho_of_one {k : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℚ}
    (table : Poly Γ fun i => Klein.ortho (G i) 1) (hs : Poly Γ sq) : Poly Γ fun i => Klein.ortho (G i) (sq i) :=
  (poly_ortho_smul table (.const 1) (fun _ => one_ne_zero) hs).congr fun _ => by rw [inv_one, one_smul]

/-- The inverse of the Gram matrix is the Gram matrix of the dual basis. -/
theorem poly_inv_of_dual (hd : PolyU Γ d) (hB : Poly Γ B) (hD : Poly Γ fun i => dualL (B i))
    (indep : ∀ i, Indep (B i)) : Poly Γ fun i => (gramL (B i))⁻¹ :=
  have dual_gram : Poly Γ fun i => Common.colGram (Common.dualOf (rowsOf (B i))ᵀ) :=
    (poly_dualOf_of_dualL hd hB hD).let_ (f := fun i (M : Matrix (Fin (B i).length) (Fin (d i)) ℚ) => M * Mᵀ) (by poly)
  dual_gram.congr fun i => (indep_iff_rat.1 (indep i)).colGram_dualOf

theorem poly_dualFrame (inverse : Poly Γ fun i => (gramL (B i))⁻¹) (indep : ∀ i, Indep (B i)) :
    Poly Γ fun i => dualFrame (B i) :=
  inverse.share fun inverse =>
    inverse.mk (Klein.poly_ortho inverse (fun x => gsSq_ne_zero (indep x.1).posDef.inv) (.const 1))

theorem poly_basisFrame (hd : PolyU Γ d) (hB : Poly Γ B) (hD : Poly Γ fun i => dualL (B i))
    (indep : ∀ i, Indep (B i)) : Poly Γ fun i => basisFrame (B i) :=
  have primal : Poly Γ fun i => (gramL (B i), Klein.ortho (gramL (B i)) 1) :=
    (poly_gramL hB).share fun gram =>
      gram.mk (Klein.poly_ortho gram (fun x => gsSq_ne_zero (indep x.1).posDef) (.const 1))
  primal.mk (poly_dualFrame (poly_inv_of_dual hd hB hD indep) indep)

/-- The number `‖B̃‖²` is read off the table. -/
theorem poly_gsMaxSq_of_table (table : Poly Γ fun i => Klein.ortho (gramL (B i)) 1) : Poly Γ fun i => gsMaxSq (B i) :=
  have squares : Poly Γ fun i => gsSq (gramL (B i)) :=
    (table.fst.fun_map (φ := fun _ (x : ℚ) => x⁻¹) Poly.var.rat_inv).congr fun _ => funext fun _ => by
      simp [Klein.ortho, Klein.sqAt]
  squares.ofFn_fun.rat_foldr_max

theorem poly_fineOrtho (frame : Poly Γ fun i => dualFrame (B i)) (hs : Poly Γ sq) (hl : PolyU Γ l) :
    Poly Γ fun i => Klein.ortho (fineGram (B i) (l i)) (sq i) :=
  poly_ortho_smul frame.snd ((Poly.const 4).rat_pow hl) (fun _ => by positivity) hs

/-- The algorithm of Lemma A.2 (a) in coordinates, with numbers that the caller computes from kept data. Its running
time does not depend on the lower bound for the width. -/
theorem brisk_kleinZ {k : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℚ} (hk : PolyU Γ k) (hG : Poly Γ G)
    (numbers : Poly Γ fun i => Klein.ortho (G i) (sq i)) (pd : ∀ i, (G i).PosDef) (h0 : ∀ i, 0 ≤ sq i)
    (hp : PolyU Γ p) : Brisk Γ (fun _ => ⊤) fun i => Draw.kleinZ (G i) 0 (sq i) (p i) := by
  exact .step_share numbers
    (Draw.swift_kleinFrom hk.weaken hG.weaken (poly_zero hk).weaken (fun _ => pd _) (fun _ => h0 _) hp.weaken)

theorem brisk_drawG (hB : Poly Γ B) (frame : Poly Γ fun i => dualFrame (B i)) (hl : PolyU Γ l) (hs : Poly Γ sq)
    (hp : PolyU Γ p) (indep : ∀ i, Indep (B i)) (h0 : ∀ i, 0 ≤ sq i) :
    Brisk Γ (fun _ => ⊤) fun i => drawG (B i) (l i) (sq i) (p i) :=
  have inverse : Poly Γ fun i => (gramL (B i))⁻¹ := frame.fst
  brisk_kleinZ hB.un_length (by poly [fineGram]) (poly_fineOrtho frame hs hl) (fun i => (indep i).posDef_fineGram _)
    h0 hp

end QL.P02
