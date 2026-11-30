/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Machine.Machine
import QL.P04.Explore.Explore
import QL.P04.Prelim.Lattice
import QL.P04.Machine.Rational
import QL.Analysis.Operator.DetTrace
import QL.Lattice.Reduce.Reduced

/-! # Paper 4, Appendix A.2: the norms along the operations on states, common denominators, and the precision -/

public section

namespace QL.P04

open Matrix hiding zpow_neg
open Real
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Bit lengths: the norms of `H` and of the basis vectors along the operations -/

/-- The off-diagonal blocks of a semidefinite matrix are absorbed by the diagonal blocks. -/
private theorem le_blocks {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A : Matrix ι ι ℝ}
    {C : Matrix ι κ ℝ} {C' : Matrix κ ι ℝ} {D : Matrix κ κ ℝ} (h : (fromBlocks A C C' D).PosSemidef) {a : ℝ}
    (ha : 0 < a) (D' : Matrix κ κ ℝ) :
    fromBlocks A C C' (D' + D) ≤ fromBlocks ((1 + a) • A) 0 0 (D' + (1 + a⁻¹) • D) := by
  rw [le_iff]
  convert (h.conj (fromBlocks (a • (1 : Matrix ι ι ℝ)) 0 0 (-1 : Matrix κ κ ℝ))).smul (inv_pos.2 ha).le using 1
  simp only [fromBlocks_transpose, fromBlocks_multiply]
  ext (a | a) (b | b) <;> simp [ha.ne'] <;> ring

/-- (A.1) for squared norms: the rows of `X` are the coordinates of independent vectors in a reduced basis. -/
theorem diag_le_of_reduced {f : ℕ} {G : Matrix (Fin f) (Fin f) ℝ} (hG : G.PosDef) (hr : IsReduced G)
    {X : Matrix (Fin f) (Fin f) ℤ} (hX : X.det ≠ 0) {c : ℝ} (hc : ∀ j, quad G (fun l => X j l) ≤ c) (i) :
    G i i ≤ 2 ^ f * c := by
  have : Nonempty (Fin f) := ⟨i⟩
  have max_le : ⨆ j, √(quad G fun l => X j l) ≤ √c := ciSup_le fun j => sqrt_le_sqrt (hc j)
  have root_le : √(G i i) ≤ 2 ^ (((f : ℝ) - 1) / 2) * √c := by grw [eq_reduced hG hr X hX i, max_le]
  logs [root_le, hG.diag_pos (i := i)]

theorem Par.κ_smul_le_one {P : Par} {f : ℕ} {x : Matrix (Fin P.n) (Fin f) ℝ} (hx : P.κ * ‖x‖ ^ 2 ≤ 1) :
    (P.κ : ℝ) • (xᵀ * x) ≤ 1 :=
  calc (P.κ : ℝ) • (xᵀ * x) ≤ (P.κ : ℝ) • ‖x‖ ^ 2 • 1 :=
      smul_le_smul_of_nonneg_left ((transpose_mul_le_iff (norm_nonneg x)).2 le_rfl) (mod_cast Par.κ_pos.le)
    _ = (P.κ * ‖x‖ ^ 2) • 1 := smul_smul ..
    _ ≤ (1 : ℝ) • 1 := smul_le_smul_of_nonneg_right hx PosSemidef.one.nonneg
    _ = 1 := one_smul ..

/-- The number `w` bounds the logarithms of the widths. -/
structure Par.Wide (P : Par) (w : ℕ) : Prop where
  rank : P.n + 4 ≤ w
  lo : ∀ i ≤ P.k, (2 : ℝ) ^ (P.n + 1) ≤ 2 ^ w * P.e i ^ 2
  hi : ∀ i ≤ P.k, 2 * (P.e i : ℝ) ^ 2 ≤ 2 ^ w

namespace State

variable {P : Par} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n} {w t : ℕ}

/-- After `t` operations: bounds for `‖H‖` and for the Euclidean norms of the basis vectors. -/
structure Bound (B : Matrix (Fin P.n) (Fin P.n) ℝ) (w t : ℕ) (s : State ℝ P.n) : Prop where
  hi : s.H ≤ (2 : ℝ) ^ (w * (t + 1)) • s.fam.gram P.k B
  norm : ∀ a, s.fam.gram P.k B a a ≤ 2 ^ (w * (t + 1) ^ 2)
  pos : ∀ a, s.up.pos a ≤ P.n
  top : ∀ a, s.fam.lev a = P.k → s.fam.u a = 0
  count : s.out.length + s.f ≤ (P.k - s.l + 1) * P.n
  out : ∀ x ∈ s.out, norm₂ ((fun r => (x.2 r : ℝ)) ᵥ* B) ^ 2 ≤ 2 ^ (w * (t + 1) ^ 2)

private theorem gram_psd (h : s.Pre B) : (s.fam.gram P.k B).PosSemidef :=
  (h.fam.toValid.posDef_gram h.unit).posSemidef

private theorem gram_cons {ι : Type} {F : Fam P.n ι} {l f : ℕ} (u : Fin f → Fin P.n → ℤ) (h : ∀ a, l < F.lev a) :
    (F.cons l u).gram P.k B = fromBlocks ((F.cons l u).gram P.k B).toBlocks₁₁ 0 0 (F.gram P.k B) := by
  ext (a | a) (b | b)
  exacts [rfl, ite_eq_right (h b).ne, ite_eq_right (h a).ne', rfl]

theorem Bound.mono (h : s.Bound B w t) (hp : s.Pre B) {t'} (ht : t ≤ t') : s.Bound B w t' := by
  have norm_le : (2 : ℝ) ^ (w * (t + 1) ^ 2) ≤ 2 ^ (w * (t' + 1) ^ 2) := by gcongr; exact one_le_two
  exact { h with
    hi := h.hi.trans (smul_le_smul_of_nonneg_right (by gcongr; exact one_le_two) (gram_psd hp).nonneg)
    norm a := (h.norm a).trans norm_le
    out x hx := (h.out x hx).trans norm_le }

theorem Bound.norm_u (h : s.Bound B w t) (a) :
    norm₂ ((fun r => (s.fam.u a r : ℝ)) ᵥ* B) ^ 2 ≤ 2 ^ (w * (t + 1) ^ 2) := by
  rw [norm₂_sq]
  by_cases hk : s.fam.lev a = P.k
  · simp [h.top a hk, vecMul, dotProduct]
  · exact ((ite_eq_left rfl).trans (ite_eq_right hk)).ge.trans (h.norm a)

/-- `v_lᵀ N v_l ≤ vᵀ H v`, by (2.3). -/
private theorem Pre.blocks_le (h : s.Pre B) : fromBlocks s.N 0 0 0 ≤ s.H := by
  refine le_of_quad (h.posDef_N.isSymm.fromBlocks (by simp) isSymm_zero) h.posDef.isSymm fun v => ?_
  rw [quad_fromBlocks, map_zero, Pi.zero_apply, add_zero]
  exact quad_sch_le Sum.inl_injective h.posDef v

theorem Bound.diag_le (h : s.Bound B w t) (a) : s.H a a ≤ 2 ^ (w * (t + 1) + w * (t + 1) ^ 2) := by
  grw [diag_mono h.hi a, Matrix.smul_apply, smul_eq_mul, h.norm a, pow_add]

theorem Bound.diag_N_le (h : s.Bound B w t) (hp : s.Pre B) (a) : s.N a a ≤ 2 ^ (w * (t + 1) + w * (t + 1) ^ 2) :=
  (diag_mono hp.blocks_le (.inl a)).trans (h.diag_le _)

/-- What a noise addition by `Δ ⪯ a I` adds to `H` is at most `a H`. -/
private theorem Valid.noise_le (h : s.Valid B) {Δ : Matrix (Fin s.f) (Fin s.f) ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hΔ : Δ ≤ a • 1) : fromBlocks (s.S * Δ * s.Sᵀ) 0 0 0 ≤ a • s.H :=
  calc _ ≤ fromBlocks (s.S * a • 1 * s.Sᵀ) 0 0 0 := fromBlocks_mono (conj_mono hΔ s.S) le_rfl
    _ ≤ fromBlocks (a • s.N) 0 0 0 := fromBlocks_mono (by simpa using smul_le_smul_of_nonneg_left h.root.2 ha) le_rfl
    _ = a • fromBlocks s.N 0 0 0 := by simp [fromBlocks_smul]
    _ ≤ a • s.H := smul_le_smul_of_nonneg_left h.blocks_le ha

/-- PAPER. P04 Appendix A.2: a noise addition by `Δ` multiplies `‖H‖` by at most `1 + ‖Δ‖`. In coordinates, `‖H‖ ≤ c` is
`𝖧 ⪯ c G` for the Gram matrix `G` of the bases. -/
theorem Valid.raised_le (h : s.Valid B) {Δ : Matrix (Fin s.f) (Fin s.f) ℝ} {a c : ℝ} (hΔ : Δ.PosSemidef)
    (ha : ‖Δ‖ ≤ a) (hH : s.H ≤ c • s.fam.gram P.k B) : s.raised Δ ≤ ((1 + a) * c) • s.fam.gram P.k B :=
  have a_nonneg : 0 ≤ a := (norm_nonneg Δ).trans ha
  calc s.raised Δ ≤ s.H + a • s.H := add_le_add_right (h.noise_le a_nonneg ((hΔ.norm_le_iff a_nonneg).1 ha)) _
    _ = (1 + a) • s.H := by rw [add_smul, one_smul]
    _ ≤ (1 + a) • c • s.fam.gram P.k B := smul_le_smul_of_nonneg_left hH (by positivity)
    _ = _ := smul_smul ..

/-- A noise addition multiplies `‖H‖` by at most 2. -/
theorem Bound.noise (h : s.Bound B w t) (hw : P.Wide w) (hv : s.Valid B)
    {Δ : Matrix (Fin s.f) (Fin s.f) ℝ} (psd : Δ.PosSemidef) (hΔ : Δ ≤ 1) : (s.noise Δ).Bound B w (t + 1) := by
  refine { h.mono hv.toPre t.le_succ with hi := ?_ }
  have norm_le : ‖Δ‖ ≤ 1 := (psd.norm_le_iff zero_le_one).2 (hΔ.trans_eq (one_smul ..).symm)
  exact (hv.raised_le psd norm_le h.hi).trans
    (smul_le_smul_of_nonneg_right (by logs [hw.rank]) (gram_psd hv.toPre).nonneg)

private theorem gram_restrict {j : ℕ} (hj : j ≤ s.f) : (s.restrict hj).fam.gram P.k B =
    (s.fam.gram P.k B).submatrix (Sum.map (Fin.castLE hj) id) (Sum.map (Fin.castLE hj) id) := by
  ext (a | a) (b | b) <;> rfl

/-- PAPER. P04 Appendix A.2: a restriction does not increase `‖H‖`. -/
theorem restrict_le {c : ℝ} (hH : s.H ≤ c • s.fam.gram P.k B) {j : ℕ} (hj : j ≤ s.f) :
    (s.restrict hj).H ≤ c • (s.restrict hj).fam.gram P.k B := gram_restrict hj ▸ submatrix_mono hH _

/-- The removed columns remain unchanged. -/
theorem Bound.restrict (h : s.Bound B w t) {j : ℕ} (hj : j ≤ s.f) : (s.restrict hj).Bound B w t := by
  refine { hi := restrict_le h.hi hj, norm a := gram_restrict hj ▸ h.norm _, pos := h.pos
           top := ?_, count := ?_, out x hx := ?_ }
  · rintro (a | a)
    exacts [h.top (.inl _), h.top (.inr a)]
  · refine le_of_eq_of_le ?_ h.count
    simp [State.restrict]
    omega
  · rcases List.mem_append.1 hx with removed | earlier
    · obtain ⟨_, hv, rfl⟩ := List.mem_map.1 removed
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_drop hv)
      exact h.norm_u (.inl a)
    · exact h.out x earlier

/-- The passage to a basis that is reduced with respect to `‖·‖_N` multiplies the largest `‖b_i‖_N` by at most
`2^(n/2)`, by (A.1); here `m` bounds the numbers `‖b_i‖_N²`. -/
private theorem Pre.diag_N_rebase (hp : s.Pre B) {T : Matrix (Fin s.f) (Fin s.f) ℤ} (hT : IsUnit T.det)
    (hr : IsReduced (T.map (↑) * s.N * (T.map (↑))ᵀ)) {m : ℝ} (hm : ∀ a, s.N a a ≤ m) (a) :
    (s.rebase T).N a a ≤ 2 ^ P.n * m := by
  obtain ⟨⟨hp', -, N_eq, -⟩, -⟩ := hp.rebase hT
  have old_basis (j) : (fun l => ((T⁻¹ j l : ℤ) : ℝ)) ᵥ* T.map (↑) = Pi.single j 1 := by
    refine (congrFun (Matrix.map_mul (L := T⁻¹) (M := T) (f := Int.castRingHom ℝ)).symm j).trans ?_
    rw [nonsing_inv_mul _ hT]
    ext
    simp [one_apply, Pi.single_apply, eq_comm]
  have m_nonneg : 0 ≤ m := hp.posDef_N.diag_pos.le.trans (hm a)
  calc (s.rebase T).N a a ≤ 2 ^ s.f * m :=
        N_eq ▸ diag_le_of_reduced (N_eq ▸ hp'.posDef_N) hr (isUnit_nonsing_inv_det _ hT).ne_zero
          (fun j => by simpa [quad_mul_mul, old_basis, quad_apply s.N] using hm j) a
    _ ≤ 2 ^ P.n * m := by gcongr; exacts [one_le_two, hp.f_pos.2]

/-- The passage to a reduced basis increases the logarithm of the largest Euclidean norm by at most
`n/2 + 1 + ln(1 + ‖H‖^(1/2)/e_l)`, as `½ e_l² ‖w‖² ≤ ‖w‖_N² ≤ ‖H‖ ‖w‖²`; here `‖H‖ ≤ c`. -/
private theorem Pre.norm_rebase (hp : s.Pre B) {T : Matrix (Fin s.f) (Fin s.f) ℤ} (hT : IsUnit T.det)
    (hr : IsReduced (T.map (↑) * s.N * (T.map (↑))ᵀ)) {c a : ℝ} (hc : 0 ≤ c) (hH : s.H ≤ c • s.fam.gram P.k B)
    (old : ∀ b, √(s.gram B b b) ≤ exp a) (b) :
    √((s.rebase T).gram B b b) ≤ exp (a + (P.n / 2 + 1 + log (1 + √c / P.e s.l))) := by
  obtain ⟨⟨hp', -⟩, -⟩ := hp.rebase hT
  have e_pos : (0 : ℝ) < P.e s.l := mod_cast Par.e_pos _
  have upper (j) : s.N j j ≤ c * s.gram B j j := diag_mono (hp.blocks_le.trans hH) (.inl j)
  have lower : (P.e s.l : ℝ) ^ 2 / 2 * (s.rebase T).gram B b b ≤ (s.rebase T).N b b := diag_mono hp'.inv_N b
  have reduced : (s.rebase T).N b b ≤ 2 ^ P.n * (c * exp a ^ 2) :=
    hp.diag_N_rebase hT hr (fun j => (upper j).trans (by gcongr; exact (sqrt_le_iff.1 (old j)).2)) b
  have root_le : √c / P.e s.l ≤ 1 + √c / P.e s.l := le_add_of_nonneg_left zero_le_one
  refine sqrt_le_iff.2 ⟨by positivity, le_of_mul_le_mul_left ((lower.trans reduced).trans ?_) (by positivity)⟩
  rw [exp_add, exp_add _ (log _), exp_log (by positivity)]
  grw [← root_le]
  logs

private theorem Bound.norm_rebase (h : s.Bound B w t) (hw : P.Wide w) (hp : s.Pre B)
    {T : Matrix (Fin s.f) (Fin s.f) ℤ} (hT : IsUnit T.det) (hr : IsReduced (T.map (↑) * s.N * (T.map (↑))ᵀ)) (a) :
    (s.rebase T).gram B a a ≤ 2 ^ (w * (t + 1 + 1) ^ 2) := by
  have e_pos : (0 : ℝ) < P.e s.l := mod_cast Par.e_pos _
  have old (b) : √(s.gram B b b) ≤ exp (w * (t + 1) ^ 2 / 2 * log 2) := by
    grw [show s.gram B b b ≤ _ from h.norm (.inl b)]
    logs
  have ratio : 1 + √(2 ^ (w * (t + 1))) / P.e s.l ≤ 2 * √(2 ^ (w * (t + 2)) / 2 ^ (P.n + 1) : ℝ) := by
    rw [two_mul]
    gcongr <;> logs [hw.lo s.l hp.le_k, hw.rank]
  have new := hp.norm_rebase hT hr (by positivity) h.hi old a
  grw [ratio] at new
  refine (sqrt_le_iff.1 new).2.trans ?_
  logs [hw.rank]

theorem Bound.rebase (h : s.Bound B w t) (hw : P.Wide w) (hp : s.Pre B)
    {T : Matrix (Fin s.f) (Fin s.f) ℤ} (hT : IsUnit T.det) (hr : IsReduced (T.map (↑) * s.N * (T.map (↑))ᵀ)) :
    (s.rebase T).Bound B w (t + 1) := by
  obtain ⟨⟨-, -, -, block_eq, -⟩, -⟩ := hp.rebase hT
  have later : s.Bound B w (t + 1) := h.mono hp t.le_succ
  let E : Matrix (Fin s.f ⊕ Fin s.r) (Fin s.f ⊕ Fin s.r) ℝ := fromBlocks (T.map (↑)) 0 0 1
  have conj_eq : E * s.fam.gram P.k B * Eᵀ =
      fromBlocks (T.map (↑) * s.gram B * (T.map (↑))ᵀ) 0 0 (s.up.gram P.k B) := by
    rw [fam, gram_cons s.u hp.above]
    simp [E, fromBlocks_transpose, fromBlocks_multiply, gram, fam]
  have gram_eq : (s.rebase T).fam.gram P.k B = E * s.fam.gram P.k B * Eᵀ :=
    (gram_cons (F := s.up) _ hp.above).trans ((congrArg (fromBlocks · 0 0 _) block_eq).trans conj_eq.symm)
  refine { later with hi := ?_, norm := ?_, top := ?_ }
  · rw [gram_eq]
    simpa only [Matrix.mul_smul, Matrix.smul_mul] using! conj_mono later.hi E
  · rintro (a | a)
    exacts [h.norm_rebase hw hp hT hr a, later.norm (.inr a)]
  · rintro (a | a) ha
    · have zero : Matrix.of s.u = 0 := Matrix.ext fun b => congrFun (h.top (.inl b) ha)
      exact congrFun ((congrArg (T * ·) zero).trans (Matrix.mul_zero T)) a
    · exact h.top (.inr a) ha

/-- PAPER. P04 Appendix A.2: a descent replaces `‖H‖` by at most `2 ‖H‖ + e²`; `G` is the Gram matrix of the bases. -/
theorem Valid.ext_le (h : s.Valid B) {x : Matrix (Fin P.n) (Fin s.f) ℝ}
    (hx : P.κ * ‖x‖ ^ 2 ≤ 1) {G} {c : ℝ} (hc : 0 < c) (hH : s.H ≤ c • G) :
    s.ext B x ≤ (2 * c + P.e (s.l - 1) ^ 2 : ℝ) • fromBlocks (B * Bᵀ) 0 0 G := by
  have e_pos : (0 : ℝ) < P.e (s.l - 1) := mod_cast Par.e_pos _
  have added : (ext B { s with H := 0 } x).PosSemidef :=
    (((PosSemidef.one.smul (Rat.cast_nonneg.2 (sq_nonneg _))).fromBlocks .zero).conj _).conj _
  rw [ext_eq, raised, zero_add] at added
  rw [ext_eq, raised, fromBlocks_smul, smul_zero, smul_zero]
  refine (le_blocks added (div_pos hc (pow_pos e_pos 2)) _).trans (fromBlocks_mono ?_ ?_)
  · rw [smul_smul, Rat.cast_pow]
    exact smul_le_smul_of_nonneg_right (by field_simp; linarith) (posDef_mul_transpose h.unit).posSemidef.nonneg
  · calc _ ≤ c • G + (1 + (c / P.e (s.l - 1) ^ 2)⁻¹) • c • G :=
        add_le_add hH (smul_le_smul_of_nonneg_left
          ((h.noise_le zero_le_one ((Par.κ_smul_le_one hx).trans_eq (one_smul ..).symm)).trans
          ((one_smul ..).trans_le hH)) (by positivity))
      _ = _ := by
        rw [smul_smul, ← add_smul]
        congr 1
        field_simp
        ring

private theorem Pre.gram_descend (hp : s.Pre B) (hl : 2 ≤ s.l) (x : Matrix (Fin P.n) (Fin s.f) ℝ) :
    (s.descend B x).fam.gram P.k B = (fromBlocks (B * Bᵀ) 0 0 (s.fam.gram P.k B)).submatrix
      (Sum.map id finSumFinEquiv.symm) (Sum.map id finSumFinEquiv.symm) := by
  have le_k : s.l ≤ P.k := hp.le_k
  have ext_gram : s.famExt.gram P.k B = fromBlocks (B * Bᵀ) 0 0 (s.fam.gram P.k B) := by
    refine (gram_cons _ hp.pred_lt).trans (congrArg (fromBlocks · 0 0 _) ((Fam.gram_cons (by omega) _ B).trans ?_))
    simp [show Matrix.of (1 : Matrix (Fin P.n) (Fin P.n) ℤ) = 1 from rfl]
  rw [← ext_gram]
  ext (a | a) (b | b) <;> rfl

/-- PAPER. P04 Appendix A.2: each operation increases the logarithm of the largest Euclidean norm of a basis vector by
at most `n/2 + 1 + ln(1 + ‖H‖^(1/2)/e_l)`; only the passage to a reduced basis increases it. -/
theorem Short.operations {a c : ℝ} (h : s.Short B a) (hp : s.Pre B) (hc : 0 ≤ c) (hH : s.H ≤ c • s.fam.gram P.k B) :
    (∀ T : Matrix (Fin s.f) (Fin s.f) ℤ, IsUnit T.det → IsReduced (T.map (↑) * s.N * (T.map (↑))ᵀ) →
      (s.rebase T).Short B (a + (P.n / 2 + 1 + log (1 + √c / P.e s.l)))) ∧
    (∀ Δ, (s.noise Δ).Short B a) ∧ (∀ j (hj : j ≤ s.f), (s.restrict hj).Short B a) ∧
    ∀ x, 2 ≤ s.l → (s.descend B x).Short B a := by
  have e_pos : (0 : ℝ) < P.e s.l := mod_cast Par.e_pos _
  refine ⟨fun T hT hr => ?_, fun _ => ⟨h.base, h.levels⟩, fun j hj => ⟨h.base, fun b => ?_⟩,
    fun x hl => ⟨h.base, ?_⟩⟩
  · have grown : exp a ≤ exp (a + (P.n / 2 + 1 + log (1 + √c / P.e s.l))) :=
      exp_le_exp.2 (le_add_of_nonneg_right (add_nonneg (by positivity) (log_nonneg (by bound))))
    refine ⟨fun i => (h.base i).trans grown, ?_⟩
    rintro (b | b)
    exacts [hp.norm_rebase hT hr hc hH (fun b => h.levels (.inl b)) b, (h.levels (.inr b)).trans grown]
  · exact gram_restrict hj ▸ h.levels _
  · rw [hp.gram_descend hl]
    rintro (b | b)
    exacts [h.base b, h.levels _]

theorem Bound.descend (h : s.Bound B w t) (hw : P.Wide w) (hv : s.Valid B) (hl : 2 ≤ s.l)
    (hr : ∀ i, (B * Bᵀ) i i ≤ 2 ^ w) {x : Matrix (Fin P.n) (Fin s.f) ℝ} (hx : P.κ * ‖x‖ ^ 2 ≤ 1) :
    (s.descend B x).Bound B w (t + 1) := by
  have le_k : s.l ≤ P.k := hv.le_k
  have later : s.Bound B w (t + 1) := h.mono hv.toPre t.le_succ
  have gram_eq := hv.toPre.gram_descend hl x
  have growth : 2 * 2 ^ (w * (t + 1)) + (P.e (s.l - 1) : ℝ) ^ 2 ≤ 2 ^ (w * (t + 1 + 1)) := by
    logs [hw.hi (s.l - 1) (by omega), hw.rank]
  refine { hi := ?_, norm := ?_, pos a := ?_, top := ?_, count := ?_, out := later.out }
  · have gram_nonneg := (posDef_mul_transpose hv.unit).posSemidef.fromBlocks (gram_psd hv.toPre)
    exact gram_eq ▸ submatrix_mono
      ((hv.ext_le hx (by positivity) h.hi).trans (smul_le_smul_of_nonneg_right growth gram_nonneg.nonneg)) _
  · rw [gram_eq]
    rintro (a | a)
    · exact (hr a).trans (by logs)
    · exact later.norm _
  · have pos_le : ∀ b, s.fam.pos b ≤ P.n := Sum.forall.2 ⟨fun b => b.2.le.trans hv.f_pos.2, h.pos⟩
    exact pos_le (finSumFinEquiv.symm a)
  · rintro (a | a) ha
    exacts [absurd (show s.l - 1 = P.k from ha) (by omega), h.top _ ha]
  · calc s.out.length + P.n ≤ (P.k - s.l + 1) * P.n + P.n := Nat.add_le_add_right (le_self_add.trans h.count) _
      _ = (P.k - s.l + 1 + 1) * P.n := (add_one_mul ..).symm
      _ = (P.k - (s.l - 1) + 1) * P.n := congrArg (· * P.n) (by omega)

theorem bound_top (hw : P.Wide w) : (State.top P : State ℝ P.n).Bound B w 0 := by
  have gram_eq : (State.top P : State ℝ P.n).fam.gram P.k B = 1 := by
    ext ((a : Fin 1) | ⟨_, ⟨⟩⟩) ((b : Fin 1) | ⟨_, ⟨⟩⟩)
    rw [Subsingleton.elim a b, one_apply_eq]
    exact (ite_eq_left rfl).trans (ite_eq_left rfl)
  have width : ((P.e P.k ^ 2 : ℚ) : ℝ) ≤ 2 ^ (w * (0 + 1)) := by logs [hw.hi _ le_rfl]
  have hi : ((P.e P.k ^ 2 : ℚ) : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 0) _ ℝ) ≤ (2 ^ (w * (0 + 1)) : ℝ) • 1 :=
    smul_le_smul_of_nonneg_right width PosSemidef.one.nonneg
  refine { hi := gram_eq ▸ hi, norm a := ?_, pos := (·.elim0), top := ?_, count := ?_
           out := nofun }
  · rw [gram_eq, one_apply_eq]
    exact one_le_pow₀ one_le_two
  · rintro (_ | a) -
    exacts [rfl, a.elim0]
  · simpa [State.top] using one_le_two.trans P.two_le_n

/-- P04, Appendix A.2, representation: `det(𝐁_lᵀ 𝐁_l) ≥ 2^(-n²/2)`, by the first steps of Algorithms 6.2 and 7.14
and Lemma 2.4. -/
theorem Pre.le_det_gram (hp : s.Pre B) (hl : P.Long B) :
    (2 : ℝ) ^ (-(P.n : ℝ) ^ 2 / 2) ≤ (s.gram B).det := by
  have det_pos : 0 < (s.gram B).det := hp.posDef_gram.det_pos
  have le_ndl : (2 : ℝ) ^ (-(P.n : ℝ) / 4) ≤ s.ndl B := by
    rcases hp.le_k.lt_or_eq with hk | hk
    · refine le_trans ?_ ((hp.dmin_le_ndl hk).1.trans (hp.dmin_le_ndl hk).2)
      rw [dmin_rowLat (posDef_mul_transpose hp.unit)]
      have start : (2 : ℝ) ^ (-(P.n : ℝ) / 4) ≤ 2 ^ (-(P.n : ℝ) / 4) * P.γ := by logs [Par.γ_pos (P := P)]
      exact (dminG_gs (one_le_two.trans P.two_le_n) (posDef_mul_transpose hp.unit)).1 _ fun i => start.trans (hl i)
    · rw [hp.ndl_top hk]
      logs
  rw [ndl, ndG, Fintype.card_fin] at le_ndl
  logs [hp.f_pos.1, hp.f_pos.2]

/-- P04, Appendix A.2, representation: the least eigenvalue of `𝐁_lᵀ 𝐁_l` is at least `2^(-n²/2)`, divided by
`(1 + tr(𝐁_lᵀ 𝐁_l))^n`. -/
theorem Pre.le_gram (hp : s.Pre B) (hl : P.Long B) :
    ((2 : ℝ) ^ (-(P.n : ℝ) ^ 2 / 2) / (1 + (s.gram B).trace) ^ P.n) • 1 ≤ s.gram B := by
  have trace_nonneg := hp.posDef_gram.posSemidef.trace_nonneg
  have one_le : 1 ≤ 1 + (s.gram B).trace := le_add_of_nonneg_right trace_nonneg
  refine le_trans (smul_le_smul_of_nonneg_right ?_ PosSemidef.one.nonneg)
    (hp.posDef_gram.smul_one_le_of_det one_le (le_add_of_nonneg_left zero_le_one) (hp.le_det_gram hl))
  grw [Fintype.card_fin, hp.f_pos.2]

/-- The least eigenvalue of `𝖭 ⪰ ½ e_l² 𝐁_lᵀ 𝐁_l` (Appendix A.2, Representation). -/
theorem Bound.le_N (h : s.Bound B w t) (hw : P.Wide w) (hp : s.Pre B) (hl : P.Long B) :
    (1 / 2 ^ (w + (P.n ^ 2 + P.n * (P.n + w * (t + 1) ^ 2))) : ℝ) • 1 ≤ s.N := by
  have trace_nonneg := hp.posDef_gram.posSemidef.trace_nonneg
  have trace_le : 1 + (s.gram B).trace ≤ 2 ^ (P.n + w * (t + 1) ^ 2) :=
    calc 1 + (s.gram B).trace ≤ 1 + s.f * 2 ^ (w * (t + 1) ^ 2) := by
          simpa [trace] using Finset.sum_le_card_nsmul Finset.univ (fun a => s.gram B a a) _ fun a _ => h.norm (.inl a)
      _ ≤ (P.n + 1) * 2 ^ (w * (t + 1) ^ 2) := by
          grw [hp.f_pos.2]
          linarith [one_le_pow₀ (n := w * (t + 1) ^ 2) (one_le_two (α := ℝ))]
      _ ≤ 2 ^ P.n * 2 ^ (w * (t + 1) ^ 2) := by gcongr; exact_mod_cast Nat.lt_two_pow_self
      _ = _ := (pow_add ..).symm
  refine le_trans ?_ ((smul_le_smul_of_nonneg_left (hp.le_gram hl) (by positivity)).trans hp.inv_N)
  rw [smul_smul]
  refine smul_le_smul_of_nonneg_right ?_ PosSemidef.one.nonneg
  grw [trace_le]
  logs [hw.lo _ hp.le_k]

end State

/-! ## The precision -/

namespace Par

variable (P : Par) (β : ℕ)

/-- A number `E` such that the widths are multiples of `2^(-E)`, if `q < 2^β`. -/
@[expose] noncomputable def exE : ℕ := β + 4 + 2 * P.s + P.T

/-- A bound for the logarithms of the widths and of the squared norms of the bases of `Λ`. -/
@[expose] noncomputable def wide : ℕ := 2 * (β + (P.k + 1) * (P.exE β + 1)) + 4 * β + (24 * P.h ^ 2 + 4) * (P.n + 4)

/-- A bound for the number of operations on states for one index. -/
@[expose] def levelOps : ℕ := 2 ^ P.lg * (2 * 2 ^ P.lg + 1)

/-- A bound for the number of operations on states for one basis of `Λ`. -/
@[expose] def ops : ℕ := P.k * P.levelOps

/-- What the proofs use of the precision `ν` and of `w`. -/
structure Room (ν w : ℕ) : Prop where
  ok : P.Ok
  wide : P.Wide w
  den_sq : ∀ i, Den (2 ^ ν) (P.e i ^ 2)
  den_div : ∀ i, Den (2 ^ ν) (P.e i / P.s)
  den_κ : Den (2 ^ ν) P.κ
  root : w + (P.n ^ 2 + P.n * (P.n + w * (P.ops + 1) ^ 2)) + P.n + 10 ≤ ν
  le : 100 * P.lg ≤ ν

variable {P}

/-- P04, Appendix A, after Proposition A.1: the numbers `n`, `k`, `R`, `M`, `h` are at most `n_*`; so are `s`, `T` and
`log₂(1/ε)`. For `1/θ_l` and `W`: `Threshold.div_le`, `Coarse.pow_le`. -/
theorem Ok.le_size (hP : P.Ok) {N : ℕ} (hN : 2 ^ P.lg ≤ N) :
    P.n ≤ N ∧ P.k ≤ N ∧ P.R ≤ N ∧ P.M ≤ N ∧ P.h ≤ N ∧ P.s ≤ N ∧ P.T ≤ N ∧ P.lg ≤ N := by
  obtain ⟨T_le, -, R_le, -⟩ := hP.sizes
  have h_le := P.h_le_M
  have M_le : P.M ≤ N := hP.M_le.trans hN
  have nk_le : 2 ^ 31 * (P.n * P.k) ≤ N := nk_le_M.trans M_le
  have n_le : P.n ≤ N := (Nat.le_mul_of_pos_right _ P.one_le_k).trans (by omega)
  have k_le : P.k ≤ N := (Nat.le_mul_of_pos_left _ (two_pos.trans_le P.two_le_n)).trans (by omega)
  refine ⟨n_le, k_le, R_le.trans M_le, M_le, h_le.trans M_le, ?_, ?_, Nat.lt_two_pow_self.le.trans hN⟩
  · logs [four_le (P := P) (f := 1) (one_le_two.trans P.two_le_n)]
  · exact le_trans (mod_cast T_le.trans (sqrt_natCast_le _)) n_le

/-- The degree 11 is large enough. -/
private theorem le_precision {N w t : ℕ} (large : 2 ^ 32 ≤ N) (hw : w ≤ 2 ^ 10 * N ^ 3) (ht : t ≤ 8 * N ^ 3) :
    100 * (N + N + N) + (w + (N ^ 2 + N * (N + w * t ^ 2)) + N + 10) ≤ precision N := by
  grw [precision, hw, ht]
  logs

/-- The precision `ν = n_*^11` suffices, as all numbers are at most powers of `n_*`. -/
private theorem Ok.sum_le_prec (hP : P.Ok) : 100 * (P.lg + P.ms + P.R) +
    (P.wide β + (P.n ^ 2 + P.n * (P.n + P.wide β * (P.ops + 1) ^ 2)) + P.n + 10) ≤ P.prec β := by
  obtain ⟨N, hN⟩ : ∃ N, P.ms + 2 ^ P.lg + β = N := ⟨_, rfl⟩
  have ⟨ms_le, inv_le, β_le⟩ : P.ms ≤ N ∧ 2 ^ P.lg ≤ N ∧ β ≤ N := by num
  obtain ⟨n_le, k_le, R_le, M_le, h_le, s_le, T_le, lg_le⟩ := hP.le_size inv_le
  have large : 2 ^ 32 ≤ N := pow_le_M.trans M_le
  have exE_le : P.exE β + 1 ≤ 5 * N := by unfold exE; omega
  have wide_le : P.wide β ≤ 2 ^ 10 * N ^ 3 :=
    calc P.wide β ≤ 2 * (N + (N + 1) * (5 * N)) + 4 * N + (24 * N ^ 2 + 4) * (N + 4) := by
          grw [wide, exE_le, β_le, k_le, n_le, h_le]
      _ ≤ _ := by clear * - large; logs
  have ops_le : P.ops + 1 ≤ 8 * N ^ 3 :=
    calc P.ops + 1 ≤ N * (N * (2 * N + 1)) + 1 := by grw [ops, levelOps, inv_le, k_le]
      _ ≤ _ := by clear * - large; logs
  rw [Par.prec, hN]
  refine le_trans ?_ (le_precision large wide_le ops_le)
  gcongr

theorem Ok.le_prec (hP : P.Ok) : 100 * (P.lg + P.ms + P.R) ≤ P.prec β := (Nat.le_add_right ..).trans (hP.sum_le_prec β)

variable {β}

section
variable (hP : P.Ok) (hq : P.q < 2 ^ β)
include hP hq

/-- The exponents of `α̂`, `s` and `T` as powers of 2. -/
private theorem exists_exponents :
    ∃ j a b, P.ah = 1 / 2 ^ j ∧ P.s = 2 ^ a ∧ P.T = 2 ^ b ∧ j + 2 * a + b + 3 ≤ P.exE β := by
  have ah_eq : P.ah = 1 / 2 ^ Nat.clog 2 ⌈P.α⁻¹⌉₊ := by
    rw [ah, powBelow, Int.log_of_right_le_one _ P.α_lt.le, zpow_neg, zpow_natCast, one_div]
  have j_le : Nat.clog 2 ⌈P.α⁻¹⌉₊ ≤ β + 1 := by
    rw [← ceilLog_eq, ceilLog_le_iff]
    logs [hP.modulus, P.α_pos]
  obtain ⟨a, s_eq⟩ : ∃ a, P.s = 2 ^ a := ⟨_, rfl⟩
  obtain ⟨b, T_eq⟩ : ∃ b, P.T = 2 ^ b := ⟨_, rfl⟩
  have a_le : a ≤ P.s := s_eq ▸ Nat.lt_two_pow_self.le
  have b_le : b ≤ P.T := T_eq ▸ Nat.lt_two_pow_self.le
  exact ⟨_, a, b, ah_eq, s_eq, T_eq, by unfold exE; omega⟩

private theorem g_le : (P.g : ℝ) ≤ 2 ^ (P.exE β + 1) := by
  obtain ⟨j, a, b, ah_eq, s_eq, T_eq, le⟩ := exists_exponents hP hq
  obtain ⟨-, -, -, -, g_lt⟩ := @powers P
  have base_le : (8 * P.T * P.s / (P.ah * √P.n) : ℝ) ≤ 2 ^ P.exE β := by
    rw [ah_eq, s_eq, T_eq]
    logs
  grw [g_lt, base_le]
  logs

/-- The widths are products of `q` and powers of 2. -/
private theorem exists_e (i : ℕ) : ∃ m ≤ P.k, ∃ u ≤ P.exE β, P.e i = (P.q * P.g ^ m : ℕ) / 2 ^ u := by
  obtain ⟨j, a, b, ah_eq, s_eq, T_eq, le⟩ := exists_exponents hP hq
  rw [e, ah_eq, s_eq, T_eq]
  push_cast
  split
  · exact ⟨0, P.k.zero_le, j + a, by omega, by ring⟩
  · exact ⟨P.k - 1 - i, by omega, j + 2 * a + b + 3, le, by ring⟩

private theorem e_le (i : ℕ) : (P.e i : ℝ) ≤ 2 ^ (β + P.k * (P.exE β + 1)) := by
  obtain ⟨m, m_le, u, -, e_eq⟩ := exists_e hP hq i
  rw [e_eq]
  logs [g_le hP hq, g_pos (P := P)]

/-- `ln γ` is at most a power of `n_*`, by (3.3). -/
private theorem γ_le_pow : (P.γ : ℝ) ≤ 2 ^ (2 * P.exE β) := by
  have le_s := P.pow_s.1
  have inv_le : 1 / P.α ≤ 2 ^ β := by logs [hP.modulus, P.α_pos]
  have ratio : 1 ≤ P.T / P.α := by logs [P.α_lt, P.α_pos]
  have le_pow (x : ℕ) : (x : ℝ) ≤ 2 ^ x := mod_cast Nat.lt_two_pow_self.le
  calc (P.γ : ℝ) ≤ 10 ^ 4 * P.T * √(P.k * P.n) * (P.T / P.α) ^ (1 / P.k : ℝ) := γ_le
    _ ≤ 10 ^ 4 * P.T * P.s * (P.T * (1 / P.α)) := by logs [P.α_pos]
    _ ≤ 2 ^ 14 * 2 ^ P.T * 2 ^ P.s * (2 ^ P.T * 2 ^ β) := by
        gcongr ?_ * ?_ * ?_ * (?_ * ?_)
        exacts [by norm_num, le_pow _, le_pow _, le_pow _]
    _ ≤ _ := by logs [exE, three_le_s (P := P)]

/-- `e_l ≥ e_k/γ` by (3.4), where `e_k ≥ 2`. -/
private theorem le_e {i : ℕ} (hi : i ≤ P.k) : 2 / 2 ^ (2 * P.exE β) ≤ (P.e i : ℝ) := by
  have γi_le : P.γi i ≤ P.γ := by
    unfold γi
    split
    exacts [γ_pos, le_rfl]
  have top : (P.e P.k : ℝ) ≤ P.e i * P.γ := mod_cast (e_top_le hi).trans (by gcongr)
  calc 2 / 2 ^ (2 * P.exE β) ≤ (P.e P.k : ℝ) / P.γ := by
        gcongr
        exacts [hP.two_le_e, γ_le_pow hP hq]
    _ ≤ P.e i := (div_le_iff₀ (by positivity)).2 top

theorem room : P.Room (P.prec β) (P.wide β) := by
  have le_wide : 2 * (β + P.k * (P.exE β + 1)) + 2 * P.exE β + P.n + 4 ≤ P.wide β := by unfold wide; nlinarith
  have exE_le : P.exE β ≤ P.k * (P.exE β + 1) := by nlinarith [P.one_le_k]
  have enough := hP.sum_le_prec β
  obtain ⟨_, a, _, -, s_eq, -, a_le⟩ := exists_exponents hP hq
  have den_e (i) : Den (2 ^ P.exE β) (P.e i) := by
    obtain ⟨m, -, u, u_le, e_eq⟩ := exists_e hP hq i
    exact (Den.grid ⟨_, e_eq⟩).two_pow u_le
  have den_s : Den (2 ^ P.exE β) (P.s : ℚ)⁻¹ := (Den.grid ⟨1, by simp [s_eq]⟩).two_pow (by omega : a ≤ _)
  have den_mul {x y : ℚ} (hx : Den (2 ^ P.exE β) x) (hy : Den (2 ^ P.exE β) y) : Den (2 ^ P.prec β) (x * y) :=
    (hx.mul hy).of_dvd (by rw [← pow_add]; exact pow_dvd_pow 2 (by omega))
  refine {
    ok := hP
    wide := { rank := by omega, lo i hi := ?_, hi i _ := ?_ }
    den_sq i := by simpa [sq] using den_mul (den_e i) (den_e i)
    den_div i := den_mul (den_e i) den_s
    den_κ := by simpa [κ, sq] using den_mul den_s den_s
    root := by omega
    le := le_trans (by omega) (hP.le_prec β) }
  · logs [le_e hP hq hi]
  · logs [e_le hP hq i]

end

theorem Coarse.pow_le (hC : P.Coarse) {a b : ℕ} (ha : a ≤ 20) (hb : b ≤ 2 * P.k) : P.M ^ a * P.W ^ b ≤ 2 ^ P.lg :=
  calc _ ≤ P.M ^ 20 * P.W ^ (2 * P.k) := by gcongr
    _ = _ := by rw [hC, Par.M, Par.W, pow_add, ← pow_mul, ← pow_mul, mul_comm 20, mul_comm P.lgW]

variable {θ : ℚ}

theorem Threshold.div_le (h : P.Threshold θ) {j : ℕ} (hj : j ≤ 14) : P.M ^ j / θ ≤ 2 ^ P.lg := by
  logs [h.bounds.1, h.bounds.2.1, h.eps_le, eps]

theorem Threshold.rounds_le (h : P.Threshold θ) : ⌊P.M ^ 9 / θ⌋₊ ≤ 2 ^ P.lg :=
  Nat.floor_le_of_le (by exact_mod_cast h.div_le (by norm_num))

end Par

variable {Γ : Ctx} {P : Γ.ι → Par} {a : Γ.ι → ℚ} {β : Γ.ι → ℕ}

theorem Told.ops (h : Told Γ P a) : PolyU Γ fun i => (P i).ops := by poly [Par.ops, Par.levelOps]

theorem Told.wide (h : Told Γ P a) (hβ : PolyU Γ β) : PolyU Γ fun i => (P i).wide (β i) := by
  poly [s, hh, T, Par.wide, Par.exE]

theorem Told.prec (h : Told Γ P a) (hβ : PolyU Γ β) : PolyU Γ fun i => (P i).prec (β i) := by poly [Par.prec, precision]

end QL.P04
