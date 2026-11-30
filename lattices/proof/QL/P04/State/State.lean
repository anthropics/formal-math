/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Matrix.Select
public import QL.P04.Printed.State
import QL.P04.Prelim.Lattice
import QL.P04.Prelim.Wishart
import QL.Prob.Measure.Bounded
import QL.Analysis.Operator.DetTrace
import QL.Lattice.Euclid.Flag.Complete
import QL.Lattice.Euclid.Flag.Blocks

/-! # Paper 4, Sections 4 and 5.2: the operations on stored states -/

public section

namespace QL.P04

open MeasureTheory Matrix Real Euclid
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- PAPER. P04, after Definition 5.1: if `Sch_i(H) ⪰ e_i²/2 I`, it is enough for the condition that the Euclidean
Gram-Schmidt norms of the basis `e` of `Λ_i` are at least `2^(-n/4) γ`. -/
theorem Par.Inv.admAt {P : Par} {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {B}
    {F : Fam P.n ι} {H : Matrix ι ι ℝ} {i : ℕ} (inv : P.Inv B F H i) {e : ρ → ι} (lists : F.Lists i e) (hH : H.PosDef)
    (hG : ((F.gram P.k B).submatrix e e).PosSemidef) (long : ∀ a, 2 ^ (-(P.n : ℝ) / 4) * P.γ ≤
      √(distSq ((F.gram P.k B).submatrix e e) {b | F.pos (e b) < F.pos (e a)} a)) : P.AdmAt F H i := by
  have lower : ((P.e i : ℝ) / 2) ^ 2 • (F.gram P.k B).submatrix e e ≤ sch e H :=
    (smul_le_smul_of_nonneg_right (by nlinarith) hG.nonneg).trans ((Par.inv_iff lists).1 inv)
  refine (Par.admAt_iff lists hH).2 fun a => ?_
  have scaled := (le_inv_mul_iff₀ (by positivity)).1 (distSq_le_mul hG (by positivity)
    ((le_inv_smul_iff_of_pos (by positivity)).2 lower) {b | F.pos (e b) < F.pos (e a)} a)
  calc P.low i = P.e i / 2 * (2 ^ (-(P.n : ℝ) / 4) * P.γ) := by rw [Par.low, Real.rpow_sub_one two_ne_zero]; ring
    _ ≤ P.e i / 2 * √(distSq _ _ a) := mul_le_mul_of_nonneg_left (long a) (by positivity)
    _ ≤ _ := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ P.e i / 2 by positivity), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt scaled

/-- `e^(-n/2) ≤ ε`, by (3.3). -/
private theorem Par.Ok.exp_le_eps {P : Par} (hP : P.Ok) : exp (-P.n / 2) ≤ P.eps := by
  have le_one : (P.eps : ℝ) ≤ 1 := mod_cast Par.eps_le_one
  have one_le : (1 : ℝ) ≤ P.ms := Nat.one_le_cast.2 Par.ms_pos
  calc _ ≤ (P.eps ^ 2 / (8 * P.ms) : ℝ) := hP.exp_le
    _ ≤ P.eps ^ 2 := div_le_self (by positivity) (by linarith)
    _ ≤ P.eps := pow_le_of_le_one (by positivity) le_one two_ne_zero

namespace State

variable {P : Par} {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}

/-- `0.99 I ⪯ Φᵀ N⁻¹ Φ ⪯ I` for the state that `s` represents. -/
theorem Valid.root_inv (h : s.Valid B) : (0.99 : ℝ) • 1 ≤ s.Sᵀ * s.N⁻¹ * s.S ∧ s.Sᵀ * s.N⁻¹ * s.S ≤ 1 := by
  obtain ⟨L, H, Φ, coords, c⟩ := h.exists_printed
  let b := (EuclideanSpace.basisFun (Fin s.f) ℝ).toBasis
  have one : gramOp b 1 = 1 := by ext; simp [b, gramOp_apply, EuclideanSpace.inner_single_left, one_apply]
  rw [← coords.gramOp_root_inv, ← one, ← map_smul, gramOp_le_iff, gramOp_le_iff]
  exact c.root_inv

/-- Lemma 4.4, first identity, for the state that `s` represents. -/
theorem Valid.aU_eq (h : s.Valid B) (O : Oracle P.Query) (x) : s.aU O x = s.bee O ((P.κ : ℝ) • (xᵀ * x)) := by
  obtain ⟨L, H, Φ, coords, c⟩ := h.exists_printed
  rw [← coords.aU_eq c, c.aU_eq, coords.bee_eq c ((posSemidef_transpose_mul x).smul (Rat.cast_pos.2 Par.κ_pos).le)]

/-- PAPER. P04, after Definition 5.4: after a noise addition, `B(0)` is the number `B(Δ)` of the original state. -/
theorem bee₀_noise (Δ) : (s.noise Δ).bee₀ O = s.bee O Δ := rfl

/-- PAPER. P04, after Definition 5.4: a noise addition leads to a state (once a square root is chosen) with the Schur
complement `N + Φ Δ Φᵀ` and the same `B_∞`; the condition of Definition 5.1 on the bases is preserved. -/
theorem Valid.noise (h : s.Valid B) {Δ : Matrix (Fin s.f) (Fin s.f) ℝ} (hΔ : Δ.PosSemidef) :
    (s.noise Δ).Pre B ∧ (s.noise Δ).N = s.N + s.S * Δ * s.Sᵀ ∧ (∀ O, (s.noise Δ).beeInf O = s.beeInf O) ∧
      ∀ i, P.AdmAt s.fam s.H i → P.AdmAt s.fam (s.noise Δ).H i := by
  obtain ⟨L, H, Φ, coords, c⟩ := h.exists_printed
  have raised := coords.noise Δ
  have pos := c.posDef.of_le (Printed.IsState.le_raised (Φ := Φ) hΔ)
  have pd : (s.noise Δ).H.PosDef := raised.gram ▸ coords.bases.frames.posDef_iff.2 pos
  have le : s.H ≤ (s.noise Δ).H := le_add_of_nonneg_right ((hΔ.conj _).fromBlocks .zero).nonneg
  obtain ⟨inv, schur, inf⟩ := c.noise hΔ
  refine ⟨⟨h.one_le, h.le_k, h.fam, h.above, pd, raised.gram ▸ coords.bases.inv_iff.2 inv, h.full, h.unit⟩, ?_,
    fun O => ?_, fun i ha => ha.mono (Fam.lists_val ..) (Fam.lists_val ..) h.posDef pd (fun _ => rfl)
      (res_mono Subtype.val_injective h.posDef le)⟩
  · rw [← coords.gramOp_N, ← coords.gramOp_carry, ← map_add, ← schur]
    exact raised.gramOp_N.symm
  · exact (raised.beeInf_eq pos).symm.trans ((inf O).trans (coords.beeInf_eq c.posDef))

variable (B s) in
/-- What holds if `t` arises from `s` by passing to the vectors of `Λ_l` with the coordinates in the rows of `C`. -/
structure Compressed (t : State ℝ P.n) (C : Matrix (Fin t.f) (Fin s.f) ℝ) : Prop where
  pre : t.Pre B
  l : t.l = s.l
  N : t.N = C * s.N * Cᵀ
  gram : t.gram B = C * s.gram B * Cᵀ
  inf : ∀ O, t.beeInf O = s.beeInf O
  adm : s.AdmAbove → t.AdmAbove

private theorem Pre.compressed (h : s.Pre B) {j : ℕ} {u : Fin j → Fin P.n → ℤ} {C : Matrix (Fin j) (Fin s.f) ℝ}
    (hC : Function.Injective fun v => v ᵥ* C) {out H S} (eH : H = fromBlocks C 0 0 1 * s.H * (fromBlocks C 0 0 1)ᵀ)
    (fam : (s.up.cons s.l u).From P.k s.l) (full : (s.up.cons s.l u).Completes P.k out)
    (eG : gram B ⟨s.l, j, s.r, u, s.up, out, H, S⟩ = C * s.gram B * Cᵀ) :
    Compressed B s ⟨s.l, j, s.r, u, s.up, out, H, S⟩ C := by
  subst eH
  obtain ⟨pd, eN, higher, -⟩ := sch_blocks (κ' := Empty) h.posDef hC
  have le (i) : sch (Sum.inr ∘ (Subtype.val : s.up.At i → _)) s.H ≤ sch (Sum.inr ∘ Subtype.val) _ :=
    have ⟨_, _, _, above⟩ := sch_blocks (κ' := s.up.At i) h.posDef hC
    above _ Subtype.val_injective
  refine ⟨⟨h.one_le, h.le_k, fam, h.above, pd, fun i hi hk => ?_, full, h.unit⟩, rfl, eN, eG,
    fun O => congrArg (P.accept O s.up) higher, fun ha i hi hk =>
      (ha i hi hk).mono (s.lists_above hi) (lists_above _ hi) h.posDef pd (fun _ => rfl) (le i)⟩
  obtain rfl | hi' := hi.eq_or_lt
  · have := conj_mono h.inv_N C
    rw [Matrix.mul_smul, Matrix.smul_mul, ← eG, N, ← eN] at this
    exact (Par.inv_iff (Fam.lists_inl _ h.above)).2 this
  · exact (h.inv i hi hk).mono (s.lists_above hi') (lists_above _ hi') rfl (le i)

private theorem unit_conj {f : ℕ} (hf : f = 1) {T : Matrix (Fin f) (Fin f) ℤ} (hT : IsUnit T.det)
    (A : Matrix (Fin f) (Fin f) ℝ) : T.map (↑) * A * (T.map (↑))ᵀ = A := by
  subst hf
  ext a b
  rcases Int.isUnit_iff.1 (det_fin_one T ▸ hT) with e | e <;>
    simp [mul_apply, Subsingleton.elim a 0, Subsingleton.elim b 0, e]

/-- A change of the basis of `Λ_l` transforms the Gram matrices and changes neither `B(0)` nor `B_∞`. -/
theorem Pre.rebase (h : s.Pre B) {T : Matrix (Fin s.f) (Fin s.f) ℤ} (hT : IsUnit T.det) :
    Compressed B s (s.rebase T) (T.map (↑)) ∧ ∀ O, (s.rebase T).bee₀ O = s.bee₀ O := by
  have unit : IsUnit (T.map ((↑) : ℤ → ℝ)).det := isUnit_det_map (Int.castRingHom ℝ) hT
  have inj := vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 unit)
  have fam : (s.rebase T).fam.From P.k s.l := ⟨Printed.valid_rebase h.fam.toValid h.above hT, h.fam.le_lev, h.fam.onto⟩
  have full : (s.rebase T).fam.Completes P.k s.out :=
    h.full.replace h.above h.f_pos.1 (new := []) rfl fun a => by
      have old : s.u a = ∑ b, T⁻¹ a b • (T * Matrix.of s.u) b := by
        funext r
        simpa [mul_apply (M := T⁻¹)] using (congrFun₂ (nonsing_inv_mul_cancel_left T (Matrix.of s.u) hT) a r).symm
      exact old ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨b, rfl⟩))
  rcases h.le_k.lt_or_eq with hl | hl
  · refine ⟨h.compressed inj rfl fam full ?_, fun O => ?_⟩
    · have coordinates : (Matrix.of (T * Matrix.of s.u)).map ((↑) : ℤ → ℝ) = T.map (↑) * (Matrix.of s.u).map (↑) :=
        Matrix.map_mul (L := T) (M := .of s.u) (f := Int.castRingHom ℝ)
      refine (Fam.gram_cons hl.ne _ B).trans ?_
      rw [gram_eq hl.ne, coordinates, transpose_mul]
      simp only [Matrix.mul_assoc]
    · have old := h.fam.toValid.bases h.unit
      obtain ⟨H, gram⟩ := old.frames.surjective s.H
      obtain ⟨new, gram'⟩ := old.rebase h.above hT (Printed.vec_rebase hl T) gram.symm
      have pos := old.frames.posDef_iff.1 (gram ▸ h.posDef)
      rw [bee₀, bee₀, gram', ← gram, ← new.accept_eq O pos, old.accept_eq O pos]
  · have lev (a) : ¬s.fam.lev a < P.k := (hl ▸ h.fam.le_lev a).not_gt
    have : IsEmpty (Fin s.r) := (h.top hl).2 ▸ inferInstance
    have eH : fromBlocks (T.map (↑)) 0 0 1 * s.H * (fromBlocks (T.map (↑)) 0 0 1)ᵀ = s.H := by
      refine ext_iff_blocks.2 ⟨?_, Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩
      rw [← unit_conj (h.top hl).1 hT s.H.toBlocks₁₁, ← fromBlocks_toBlocks s.H]
      simp [fromBlocks_multiply, fromBlocks_transpose]
    refine ⟨h.compressed inj rfl fam full ?_, fun O => ?_⟩
    · rw [unit_conj (h.top hl).1 hT]
      ext a b
      exact ((ite_eq_left rfl).trans (ite_eq_left hl)).trans ((ite_eq_left rfl).trans (ite_eq_left hl)).symm
    · let new : Fam P.n (Fin s.f ⊕ Fin s.r) := (s.rebase T).fam
      have same : hybrid P.k P.q new = hybrid P.k P.q s.fam := hybrid_congr rfl fun a e => absurd e (lev a)
      refine (congrArg (P.accept O new) eH).trans ?_
      rw [Par.accept, same, bee₀, Par.accept]

theorem Valid.rebase (h : s.Valid B) {T : Matrix (Fin s.f) (Fin s.f) ℤ} (hT : IsUnit T.det) : (s.rebase T).Valid B := by
  have c := (h.toPre.rebase hT).1
  have e : T.map (↑) * s.S * (T.map (↑) * s.S)ᵀ = T.map (↑) * (s.S * s.Sᵀ) * (T.map (↑))ᵀ := by
    simp only [transpose_mul, Matrix.mul_assoc]
  have lo := conj_mono h.root.1 (T.map (↑))
  rw [Matrix.mul_smul, Matrix.smul_mul] at lo
  exact ⟨c.pre, (congrArg _ c.N).trans_le (lo.trans_eq e.symm), e.trans_le ((conj_mono h.root.2 _).trans_eq c.N.symm)⟩

theorem fam_restrict {j : ℕ} (hj : j ≤ s.f) : (s.restrict hj).fam = s.fam.comap (Sum.map (Fin.castLE hj) id) := by
  unfold State.fam Fam.cons Fam.comap
  congr 1 <;> ext1 (a | a) <;> rfl

/-- A restriction replaces `N` by its compression and preserves (Schur bound) (text after Definition 5.4). -/
theorem Pre.restrict (h : s.Pre B) {j : ℕ} (hj : j ≤ s.f) (h₁ : 1 ≤ j) :
    Compressed B s (s.restrict hj) ((1 : Matrix _ _ ℝ).submatrix (Fin.castLE hj) id) ∧
      (s.restrict hj).N = s.N.submatrix (Fin.castLE hj) (Fin.castLE hj) := by
  have blocks : (1 : Matrix _ (Fin s.f ⊕ Fin s.r) ℝ).submatrix (Sum.map (Fin.castLE hj) id) id =
      fromBlocks ((1 : Matrix _ _ ℝ).submatrix (Fin.castLE hj) id) 0 0 (1 : Matrix (Fin s.r) (Fin s.r) ℝ) := by
    ext (a | a) (b | b) <;> simp [one_apply]
  have fam : (s.restrict hj).fam.From P.k s.l := fam_restrict hj ▸ h.fam.comap
    ((Fin.castLE_injective hj).sumMap Function.injective_id)
      fun | .inl _ => ⟨.inl ⟨0, h₁⟩, rfl⟩ | .inr a => ⟨.inr a, rfl⟩
  have full : (s.restrict hj).fam.Completes P.k (s.restrict hj).out :=
    h.full.replace h.above h₁ (by simp; omega) fun a => Submodule.subset_span <| by
      rcases lt_or_ge a.1 j with lt | ge
      · exact .inl ⟨⟨a, lt⟩, rfl⟩
      · exact .inr (List.mem_drop_iff_getElem.2 ⟨a - j, by simp; omega, by simp [Nat.add_sub_cancel' ge]⟩)
  have inj : Function.Injective fun v : Fin j → ℝ => v ᵥ* (1 : Matrix _ _ ℝ).submatrix (Fin.castLE hj) id :=
    fun v w e => funext fun a => by simpa [vecMul, dotProduct, one_apply] using congrFun e (a.castLE hj)
  have c : Compressed B s (s.restrict hj) ((1 : Matrix _ _ ℝ).submatrix (Fin.castLE hj) id) :=
    h.compressed inj (blocks ▸ (submatrix_one_conj ..).symm) fam full (submatrix_one_conj _ (s.gram B)).symm
  exact ⟨c, c.N.trans (submatrix_one_conj ..)⟩

/-- What Lemma 4.4 says of `H[x]`, in coordinates. -/
private theorem Valid.ext_spec (h : s.Valid B) {x : Matrix (Fin P.n) (Fin s.f) ℝ} (hx : P.κ * ‖x‖ ^ 2 ≤ 1) :
    (s.ext B x).PosDef ∧ (∀ i, s.l - 1 ≤ i → i ≤ P.k → P.Inv B s.famExt (s.ext B x) i) ∧
      ∀ i, s.l ≤ i → P.AdmAt s.fam s.H i → P.AdmAt s.famExt (s.ext B x) i := by
  obtain ⟨L, H, Φ, coords, c⟩ := h.exists_printed
  have pd : (s.ext B x).PosDef := coords.gramOp_ext c x ▸ (coords.bases_ext c).frames.posDef_iff.2 (c.posDef_ext x)
  exact ⟨pd, coords.gramOp_ext c x ▸ (coords.bases_ext c).inv_iff.2 (c.inv_ext hx), fun i hi ha =>
    ha.mono (Fam.lists_val ..) ((s.fam.lists_val i).inr _ (c.pred_lt.trans_le hi).ne) h.posDef pd (fun _ => rfl)
      (coords.sch_ext c hi x).ge⟩

private theorem toBlocks₂₂_ext (x) : (s.ext B x).toBlocks₂₂ = (s.ext₀ x).toBlocks₂₂ := by
  rw [ext_eq, ext₀_eq]
  rfl

theorem fam_descend (x) :
    (s.descend B x).fam = s.famExt.comap ((Equiv.refl _).sumCongr finSumFinEquiv.symm) := by
  unfold State.fam famExt Fam.cons Fam.comap
  congr 1 <;> ext1 (a | a) <;> rfl

/-- PAPER. P04, after Definition 5.4: a descent leads to a state (once a square root is chosen) whose numbers `B(0)` and
`B_∞` are `a^G(x)` and `a^U(x)`; the condition of Definition 5.1 on the bases is preserved. -/
theorem Valid.descend (h : s.Valid B) (hl : 2 ≤ s.l) {x : Matrix (Fin P.n) (Fin s.f) ℝ}
    (hx : P.κ * ‖x‖ ^ 2 ≤ 1) : (s.descend B x).Pre B ∧ (P.Adm s.fam s.H → (s.descend B x).AdmAbove) ∧
      ∀ O, (s.descend B x).bee₀ O = s.aG O B x ∧ (s.descend B x).beeInf O = s.aU O x := by
  obtain ⟨pd, inv, adm⟩ := h.ext_spec hx
  have block := toBlocks₂₂_ext (B := B) x
  let σ : Fin P.n ⊕ Fin (s.f + s.r) ≃ Fin P.n ⊕ (Fin s.f ⊕ Fin s.r) := (Equiv.refl _).sumCongr finSumFinEquiv.symm
  have eF : (s.descend B x).fam = s.famExt.comap σ := fam_descend x
  have eH : (s.descend B x).H = (s.ext B x).submatrix σ σ := rfl
  refine ⟨⟨Nat.le_sub_one_of_lt hl, (Nat.sub_le ..).trans h.le_k, eF ▸ h.valid_famExt.comap σ.injective
    fun b => ⟨σ.symm b, by rw [σ.apply_symm_apply]⟩, fun _ => h.pred_lt _,
    pd.submatrix σ.injective, fun i hi hk => eF ▸ (inv i hi hk).comap σ, eF ▸ h.full_famExt.comap σ, h.unit⟩,
    fun ha i hi hk => eF ▸ (adm i (Nat.le_of_pred_lt hi) (ha i hk)).comap pd σ, fun O => ⟨?_, ?_⟩⟩
  · rw [bee₀, eF, eH]
    exact Par.accept_reindex h.valid_famExt.toValid pd σ
  · rw [aU, ← block, ← Par.accept_reindex (H := (s.ext B x).toBlocks₂₂) h.fam.toValid (pd.submatrix Sum.inr_injective)
      finSumFinEquiv.symm]
    rfl

/-- The estimates at `x` are computed with bases as in Definition 5.1 (proof of Theorem 6.3, Invariants; text after
Definition 5.1). -/
theorem Valid.adm_ext (h : s.Valid B) (hgs : ∀ i, 2 ^ (-(P.n : ℝ) / 4) * P.γ ≤ √(gsSq (B * Bᵀ) i))
    (ha : P.Adm s.fam s.H) {x : Matrix (Fin P.n) (Fin s.f) ℝ} (hx : P.κ * ‖x‖ ^ 2 ≤ 1) :
    (s.ext B x).PosDef ∧ P.Adm s.famExt (s.ext B x) ∧ P.Inv B s.famExt (s.ext B x) P.k := by
  obtain ⟨pd, inv, adm⟩ := h.ext_spec hx
  refine ⟨pd, fun i hi => ?_, inv _ ((Nat.sub_le ..).trans h.le_k) le_rfl⟩
  rcases lt_trichotomy i (s.l - 1) with e | rfl | e
  · exact fun a => absurd (a.2 ▸ h.valid_famExt.le_lev a) e.not_ge
  · have lists : s.famExt.Lists (s.l - 1) Sum.inl := Fam.lists_inl _ h.pred_lt
    have hG := posDef_mul_transpose h.unit
    refine (inv _ le_rfl hi.le).admAt lists pd (gram_famExt hi.ne ▸ hG.posSemidef) fun a => ?_
    rw [gram_famExt hi.ne]
    exact (hgs a).trans_eq (congrArg _ (gsSq_eq_distSq hG a))
  · exact adm i (by omega) (ha i hi)

theorem Pre.admAt_iff (h : s.Pre B) : P.AdmAt s.fam s.H s.l ↔ ∀ i, P.low s.l ≤ √(gsSq s.N i) := by
  simp only [Par.admAt_iff h.lists h.posDef, gsSq_eq_distSq h.posDef_N]
  rfl

theorem pre_top (hB : IsUnit B.det) : (top P : State ℝ P.n).Pre B := by
  have he : (0 : ℝ) < (P.e P.k ^ 2 : ℚ) := Rat.cast_pos.2 (pow_pos (Par.e_pos _) 2)
  have pd : (top P : State ℝ P.n).H.PosDef := PosDef.one.smul he
  have lev (a) : (top P : State ℝ P.n).fam.lev a = P.k := match a with | .inl _ => rfl | .inr a => a.elim0
  have : Subsingleton (Fin 1 ⊕ Fin 0) := ⟨by decide⟩
  have valid : (top P : State ℝ P.n).fam.Valid P.k :=
    ⟨fun a => (lev a).le, fun _ _ _ _ => this.elim .., fun _ _ _ _ => this.elim .., 0,
      fun a _ _ e => absurd (lev a) e.ne⟩
  have gram : (top P : State ℝ P.n).fam.gram P.k B = 1 := by
    ext a b
    obtain rfl := this.elim a b
    exact ((ite_eq_left rfl).trans (ite_eq_left (lev a))).trans (one_apply_eq a).symm
  refine ⟨P.one_le_k, le_rfl, ⟨valid, fun a => (lev a).ge, fun i hi hk => ⟨.inl ⟨0, one_pos⟩, le_antisymm hi hk⟩⟩,
    (·.elim0), pd,
    fun i hi hk => le_antisymm hi hk ▸ (Par.inv_iff (e := id) ⟨Function.injective_id, lev, fun b _ => ⟨b, rfl⟩⟩).2 ?_,
    ⟨nofun, fun a e => absurd (lev a) e.ne⟩, hB⟩
  rw [show sch id _ = _ from sch_equiv (.refl _) pd.isUnit_det, submatrix_id_id, gram]
  exact smul_le_smul_of_nonneg_right (by rw [← Rat.cast_pow]; exact half_le_self he.le) PosSemidef.one.nonneg

theorem Pre.linearIndependent (h : s.Pre B) (hl : s.l < P.k) : LinearIndependent ℤ s.u := by
  obtain ⟨w, hw⟩ := h.fam.primitive
  refine Fintype.linearIndependent_iff.2 fun g e a => ?_
  have dual (b) : w (.inl a) ⬝ᵥ s.u b = if a = b then 1 else 0 := (hw (.inl a) (.inl b) rfl hl).trans (by simp)
  simpa [dotProduct_sum, dotProduct_smul, dual, -zsmul_eq_mul] using congrArg (w (.inl a) ⬝ᵥ ·) e

/-- `nd(Λ_l) ≥ nd_min(Λ_l) ≥ nd_min(Λ)` for `l < k`. -/
theorem Pre.dmin_le_ndl (h : s.Pre B) (hl : s.l < P.k) :
    minNormalizedDet (rowLat B) ≤ dminG (s.gram B) ∧ dminG (s.gram B) ≤ s.ndl B := by
  have : Nonempty (Fin s.f) := ⟨⟨0, h.f_pos.1⟩⟩
  have hG := posDef_mul_transpose h.unit
  refine ⟨?_, dminG_le_ndG h.posDef_gram⟩
  rw [dmin_rowLat hG, gram_eq hl.ne]
  exact dminG_le_sub hG _ (h.linearIndependent hl)

theorem Pre.ndl_top (h : s.Pre B) (hl : s.l = P.k) : s.ndl B = 1 := by
  have : Subsingleton (Fin s.f) := Fin.subsingleton_iff_le_one.2 (h.top hl).1.le
  have gram : s.gram B = 1 := by
    ext a b
    obtain rfl := this.elim a b
    exact ((ite_eq_left rfl).trans (ite_eq_left hl)).trans (one_apply_eq a).symm
  rw [ndl, ndG, gram, det_one, one_rpow]

/-- The test in step 2 of Algorithm 6.2 and in step 1 of Algorithm 7.11 is not passed. -/
theorem Pre.γi_le_ndl (h : s.Pre B) (hγ : ¬(s.l < P.k ∧ s.ndl B ≤ P.γ)) : P.γi s.l ≤ s.ndl B := by
  unfold Par.γi
  split_ifs with hl
  · rw [h.ndl_top (le_antisymm h.le_k hl), Nat.cast_one]
  · exact (not_le.1 fun h' => hγ ⟨not_le.1 hl, h'⟩).le

private theorem Pre.accept_top (h : s.Pre B) (hl : s.l = P.k) (a : Fin s.f) {H : Matrix _ _ ℝ} (hH : H.PosDef) :
    P.accept O s.fam H = ∫ Ω, P.acc O (topHybrid P.k P.n P.q (Ω () ()))
      ∂wishartLaw P.R (.of fun _ _ : Unit => H (.inl a) (.inl a)) := by
  let σ : Unit ≃ Fin s.f ⊕ Fin s.r := .ofBijective (fun _ => .inl a) ⟨fun _ _ _ => rfl, fun b =>
    ⟨(), h.fam.top _ _ hl (le_antisymm (h.fam.lev_le b) (hl ▸ h.fam.le_lev b))⟩⟩
  rw [← Par.accept_reindex h.fam.toValid hH σ, Par.accept,
    hybrid_congr (F' := ⟨fun _ => P.k, fun _ => 0, fun _ => 0⟩) (funext fun _ => hl) fun _ e => absurd hl e.ne]
  rfl

/-- PAPER. P04 Example 4.3, first part: `l = k`. On re-randomized and rounded samples: `mi_lwe`. -/
theorem exa_top (h : s.Valid B) (hl : s.l = P.k) : s.r = 0 ∧ s.f = 1 ∧ ∀ a : Fin s.f,
    let H := s.H (.inl a) (.inl a)
    let Φ := s.S a a
    s.N a a = H ∧ 0.99 * H ≤ Φ ^ 2 ∧ Φ ^ 2 ≤ H ∧
    (∀ Δ : ℝ, 0 ≤ Δ → s.bee O (Δ • 1) = ∫ Ω, P.acc O (topHybrid P.k P.n P.q (Ω () ()))
      ∂wishartLaw P.R (.of fun _ _ : Unit => H + Φ ^ 2 * Δ)) ∧
    s.beeInf O = P.acc O (uniformSample P.k P.n P.q) := by
  obtain ⟨hf, hr⟩ := h.top hl
  have : IsEmpty (Fin s.r) := hr ▸ inferInstance
  have : Subsingleton (Fin s.f) := Fin.subsingleton_iff_le_one.2 hf.le
  refine ⟨hr, hf, fun a => ?_⟩
  have schur : s.N = s.H.submatrix .inl .inl := sch_equiv (Equiv.sumEmpty ..).symm h.posDef.isUnit_det
  have square : (s.S * s.Sᵀ) a a = s.S a a ^ 2 := by simp [mul_apply, Fintype.sum_subsingleton _ a, sq]
  have lower := h.root.1.diag_nonneg (i := a)
  have upper := h.root.2.diag_nonneg (i := a)
  rw [Matrix.sub_apply, square, schur] at lower upper
  refine ⟨schur ▸ rfl, sub_nonneg.1 lower, sub_nonneg.1 upper, fun Δ hΔ => ?_, Par.accept_empty⟩
  have pd : (s.raised (Δ • 1)).PosDef := (h.noise (PosSemidef.one.smul hΔ)).1.posDef
  rw [bee, h.toPre.accept_top hl a pd]
  congr 3
  ext
  simp [raised, mul_apply, Fintype.sum_subsingleton _ a]
  ring

/-- PAPER. P04 Example 4.3, second part: for `l = k`, the samples in `a^G(x)` and `a^U(x)` are those of the family `(Λ)`
and of the empty family, for `Ω ∼ 𝒲_R(H[x])`; see `exa_top_one` for `k = 1`. -/
theorem exa_top_ext (h : s.Valid B) (hl : s.l = P.k) (a : Fin s.f) (x) :
    let H := (s.ext B x).submatrix (Sum.map id fun _ : Unit => .inl a) (Sum.map id fun _ : Unit => .inl a)
    let F := Fam.cons (P.k - 1) (1 : Matrix (Fin P.n) (Fin P.n) ℤ) ⟨fun _ : Unit => P.k, fun _ => 0, fun _ => 0⟩
    s.aG O B x = ∫ Ω, P.acc O (hybrid P.k P.q F Ω) ∂wishartLaw P.R H ∧
      s.aU O x = ∫ Ω, P.acc O (topHybrid P.k P.n P.q (Ω.toBlocks₂₂ () ())) ∂wishartLaw P.R H := by
  intro H F
  obtain ⟨L, H', Φ, coords, c⟩ := h.exists_printed
  have pd : (s.ext B x).PosDef := coords.gramOp_ext c x ▸ (coords.bases_ext c).frames.posDef_iff.2 (c.posDef_ext x)
  let one : Unit ≃ Fin s.f ⊕ Fin s.r := .ofBijective (fun _ => .inl a) ⟨fun _ _ _ => rfl, fun b =>
    ⟨(), h.fam.top _ _ hl (le_antisymm (h.fam.lev_le b) (hl ▸ h.fam.le_lev b))⟩⟩
  let σ := (Equiv.refl (Fin P.n)).sumCongr one
  constructor
  · have same : hybrid P.k P.q (s.famExt.comap σ) = hybrid P.k P.q F := by
      refine hybrid_congr (funext fun | .inl _ => congrArg (· - 1) hl | .inr _ => hl) ?_
      exact fun | .inl _, _ => rfl | .inr _, lt => absurd hl lt.ne
    rw [aG, ← Par.accept_reindex h.valid_famExt.toValid pd σ, Par.accept, same]
    rfl
  · have pdH : H.PosDef := pd.submatrix σ.injective
    have compressed := integral_map (μ := wishartLaw P.R H) (φ := (·.submatrix Sum.inr Sum.inr)) (by fun_prop)
      (Par.measurable_acc_hybrid (O := O) ⟨fun _ : Unit => P.k, fun _ => 0, fun _ => 0⟩).aestronglyMeasurable
    rw [wishart_submatrix _ pdH.posSemidef] at compressed
    rw [aU, ← toBlocks₂₂_ext (B := B)]
    exact (h.toPre.accept_top hl a (pd.submatrix Sum.inr_injective)).trans compressed

/-- `Ω ∼ 𝒲_R(e_k²)` is a number with `Ω ≤ s² e_k² ≤ α² q²`, except with probability at most `e^(-n/2)`. -/
private theorem top_large_le : (wishartLaw P.R (.of fun _ _ : Unit => (P.e P.k : ℝ) ^ 2)).real
    {Ω | P.α ^ 2 * P.q ^ 2 < Ω () ()} ≤ exp (-P.n / 2) := by
  have scalar : (Matrix.of fun _ _ : Unit => (P.e P.k : ℝ) ^ 2) = (P.e P.k : ℝ) ^ 2 • 1 := by
    ext
    simp
  rw [scalar]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (Par.wishart_le (P := P) (ι := Unit) (one_le_two.trans P.two_le_n) P.k)
  intro Ω large le
  refine large.out.not_ge ?_
  calc Ω () () ≤ (P.σ P.k : ℝ) ^ 2 := by simpa using (le_iff.1 le).diag_nonneg (i := ())
    _ ≤ (P.α * P.q) ^ 2 := pow_le_pow_left₀ (by positivity) P.σ_top_le 2
    _ = _ := mul_pow ..

/-- `B(0) ≥ 7/8 - ε` at the first state (proof of Theorem 6.3 (b)). -/
private theorem le_bee_top (hP : P.Ok) (hO : P.Good O) : 7 / 8 - P.eps ≤ (top P : State ℝ P.n).bee₀ O := by
  set H : Matrix Unit Unit ℝ := .of fun _ _ => (P.e P.k : ℝ) ^ 2 with hH
  have pd : H.PosDef := (show H = (P.e P.k : ℝ) ^ 2 • 1 by ext; simp [hH]) ▸ PosDef.one.smul (by positivity)
  have hR : Fintype.card Unit ≤ P.R := (one_le_two.trans P.two_le_n).trans Par.n_le_R
  have rare : (wishartLaw P.R H).real {Ω | P.α ^ 2 * P.q ^ 2 < Ω () ()} ≤ P.eps :=
    top_large_le.trans hP.exp_le_eps
  have mem : ∀ᵐ Ω ∂wishartLaw P.R H, 0 < Ω () () ∧ P.acc O (topHybrid P.k P.n P.q (Ω () ())) ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_posDef_wishart hR pd).mono fun Ω hΩ => ⟨hΩ.diag_pos, Par.acc_mem (isProb_topHybrid hΩ.diag_pos).measure_univ.le⟩
  have window : ∀ᵐ Ω ∂wishartLaw P.R H, Ω ∉ {Ω : Matrix Unit Unit ℝ | P.α ^ 2 * P.q ^ 2 < Ω () ()} →
      |P.acc O (topHybrid P.k P.n P.q (Ω () ())) - 1| ≤ 1 / 8 := by
    filter_upwards [mem] with Ω ⟨pos, _, le_one⟩ good
    have accepted : 7 / 8 ≤ P.acc O (topHybrid P.k P.n P.q (Ω () ())) := Par.lem_window.2 hO _ pos (not_lt.1 good)
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have first := pre_top (P := P) (B := 1) (by simp)
  have near := Measure.abs_integral_sub_le_of_close (g := fun _ => 1) (Par.measurable_acc_hybrid _)
    measurable_const (mem.mono fun _ => And.right) (by simp) (by norm_num) _ window
  simp only [integral_const, probReal_univ, one_smul] at near
  rw [bee₀, first.accept_top rfl ⟨0, one_pos⟩ first.posDef, show Matrix.of _ = H by ext; simp [top, hH]]
  exact le_trans (by linarith) (le_sub_iff_add_le.1 (abs_le.1 near).1)

/-- The first state has advantage at least `3/4 - ε` (proofs of Theorems 6.3 (b) and 7.15 (b)). -/
theorem adv_top (hP : P.Ok) (hO : P.Good O) : 3 / 4 - P.eps ≤ (top P : State ℝ P.n).adv O := by
  have : IsEmpty (Fin (top P : State ℝ P.n).r) := inferInstanceAs (IsEmpty (Fin 0))
  have uniform : (top P : State ℝ P.n).beeInf O ≤ 1 / 8 := by
    rw [beeInf, Par.accept_empty]
    exact Par.lem_window.1
  exact le_trans (by linarith [le_bee_top hP hO]) (le_abs_self _)

/-! ### The operations commute with the passage to `ℝ` -/

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] {n : ℕ} (t : State 𝕜 n)

private theorem re_blocks {ι κ ι' κ' : Type} (A : Matrix ι ι' 𝕜) (A' : Matrix ι κ' 𝕜) (C : Matrix κ ι' 𝕜)
    (D : Matrix κ κ' 𝕜) : re (fromBlocks A A' C D) = fromBlocks (re A) (re A') (re C) (re D) := fromBlocks_map ..

private theorem re_ratCast_smul {ι κ : Type} (c : ℚ) (A : Matrix ι κ 𝕜) : re ((c : 𝕜) • A) = (c : ℝ) • re A := by
  ext
  simp [re]

theorem real_N : t.real.N = re t.N := sch_map _ _ (algebraMap 𝕜 ℝ)

theorem real_restrict {j} (h : j ≤ t.f) : (t.restrict h).real = t.real.restrict h := by
  simp only [real, restrict, re_zero]
  rfl

theorem real_raised (Δ) : t.real.raised (re Δ) = re (t.raised Δ) := by
  rw [raised, raised, re_add]
  simp only [re_blocks, re_mul, re_zero, re_transpose]

theorem real_noise (Δ) : (t.noise Δ).real = t.real.noise (re Δ) := by
  simp only [real, noise, ← real_raised]

theorem real_rebase (T) : (t.rebase T).real = t.real.rebase T := by
  simp only [real, rebase, re_blocks, re_mul, re_zero, re_one, re_transpose, re_intCast]

theorem real_ext₀ (t : State 𝕜 P.n) (x) : t.real.ext₀ (re x) = re (t.ext₀ x) := by
  have : re (t.hat x) = t.real.hat (re x) := by
    rw [hat, hat, re, fromCols_map, ← re, ← re, re_ratCast_smul, re_mul, re_zero, re_transpose]
  simp only [ext₀, shear, re_blocks, re_mul, re_zero, re_one, re_transpose, re_ratCast_smul, this]

theorem real_ext (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (t : State 𝕜 P.n) (x) :
    t.real.ext (re B) (re x) = re (t.ext B x) := by
  rw [ext, real_ext₀]
  simp only [ext, re_blocks, re_mul, re_zero, re_one, re_transpose]

theorem real_descend (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (t : State 𝕜 P.n) (x) :
    (t.descend B x).real = t.real.descend (re B) (re x) := by
  simp only [real, descend, re_zero]
  rw [real_ext]
  rfl

theorem real_top : (top P : State 𝕜 P.n).real = top P := by simp only [real, top, re_zero, re_ratCast_smul, re_one]

end State

/-! ## Definition 5.4: the printed operations and the operations on stored states -/

namespace Printed

open Module

variable {P : Par} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {L : ℕ → Submodule ℤ (Amb P.k P.n)} {H : Space L →L[ℝ] Space L}
  {Λ' : Submodule ℤ (Amb P.k P.n)}

/-- A basis of `Λ` whose first `j` vectors generate the primitive sublattice `Λ' ≠ 0`. -/
private theorem exists_basis_first {f : ℕ} {Λ : Submodule ℤ (Amb P.k P.n)} (lat : IsDiscreteLattice Λ)
    (c : Basis (Fin f) ℤ Λ) (hΛ : IsSaturated Λ' Λ) (ne : Λ' ≠ ⊥) :
    ∃ (d : Basis (Fin f) ℤ Λ) (j : ℕ) (hj : j ≤ f), 1 ≤ j ∧
      Λ' = .span ℤ (Set.range fun a => (d (Fin.castLE hj a)).1) := by
  have rank : latticeRank Λ = f := (lat.isBasis c).latticeRank_eq
  obtain ⟨d, hd, first⟩ := hΛ.exists_basis_first lat rank (rank ▸ lat.rk_mono hΛ.le)
  exact ⟨hd.toBasis, _, _, first.isLat.one_le_rk_iff.2 ne,
    by simpa only [hd.coe_toBasis] using! first.spannedLattice_eq.symm⟩

/-- The restriction to the sublattice that the first `j` basis vectors generate, in coordinates. -/
private theorem restrict_first {s : State ℝ P.n} (pre : s.Pre B) (bases : Bases B L s.fam)
    (gram : s.H = gramOp (proj (Space L) (vec P.k B s.fam)) H) {j : ℕ} (hj : j ≤ s.f) (pos : 1 ≤ j)
    (kept : Λ' = .span ℤ (Set.range fun a => vec P.k B s.fam (.inl (Fin.castLE hj a)))) :
    (s.restrict hj).Pre B ∧ Bases B (Function.update L s.l Λ') (s.restrict hj).fam ∧
      (s.restrict hj).H =
        gramOp (proj _ (vec P.k B (s.restrict hj).fam)) (compress (Space (Function.update L s.l Λ')) H) ∧
      Frames (linearSpan Λ') (vec P.k B (s.restrict hj).fam ∘ .inl) ∧ (s.restrict hj).N =
        gramOp (proj _ (vec P.k B (s.restrict hj).fam ∘ .inl))
        (compress (linearSpan Λ') (schur (linearSpan (L s.l)) H)) := by
  obtain ⟨compressed, eN⟩ := pre.restrict hj pos
  have inj := (Fin.castLE_injective hj).sumMap (Function.injective_id (α := Fin s.r))
  have bases' : Bases B (Function.update L s.l Λ') (s.fam.comap (Sum.map (Fin.castLE hj) id)) := by
    refine bases.comap_update inj (fun | .inl _, _ => rfl | .inr a, c => absurd ⟨.inr a, rfl⟩ c)
      (kept.trans (congrArg _ (Set.ext fun x => ⟨fun ⟨a, e⟩ => ⟨_, ⟨⟨.inl a, rfl⟩, rfl⟩, e⟩, ?_⟩)))
    rintro ⟨_, ⟨⟨a | a, rfl⟩, ha⟩, e⟩
    exacts [⟨a, e⟩, absurd ha (pre.above a).ne']
  rw [State.fam_restrict]
  refine ⟨compressed.pre, bases', ?_, ?_, eN.trans ?_⟩
  · exact (congrArg (submatrix · _ _) gram).trans (bases'.gramOp_compress H).symm
  · refine frames_span (c := vec P.k B s.fam ∘ .inl ∘ Fin.castLE hj)
      (bases.linearIndependent.comp _ (Sum.inl_injective.comp (Fin.castLE_injective hj))) ?_
    rw [kept, linearSpan, Submodule.span_span_of_tower]
    rfl
  · rw [State.N, gram, ← bases.gramOp_schur pre.lists]
    exact (gramOp_compress (c := vec P.k B s.fam ∘ .inl) (e := Fin.castLE hj)
      (fun a => Submodule.subset_span (kept ▸ Submodule.subset_span ⟨a, rfl⟩)) _).symm

section
variable {s : State ℝ P.n} {Φ : EuclideanSpace ℝ (Fin s.f) ≃L[ℝ] linearSpan (L s.l)} (h : Coords B H s Φ)
  (c : IsState B H Φ)
include h c

/-- After a change of basis, a primitive sublattice `Λ' ≠ 0` of `Λ_l` is generated by the first basis vectors. -/
private theorem Coords.exists_rebase (hΛ : IsSaturated Λ' (L s.l)) (ne : Λ' ≠ ⊥) :
    ∃ (T : Matrix (Fin s.f) (Fin s.f) ℤ) (j : ℕ) (hj : j ≤ s.f), IsUnit T.det ∧ 1 ≤ j ∧ Bases B L (s.rebase T).fam ∧
      (s.rebase T).H = gramOp (proj (Space L) (vec P.k B (s.rebase T).fam)) H ∧
      Λ' = .span ℤ (Set.range fun a => vec P.k B (s.rebase T).fam (.inl (Fin.castLE hj a))) := by
  have free := h.bases.linearIndependent.comp _ h.lists.inj
  have span := h.bases.span_lists h.lists
  let old : Basis (Fin s.f) ℤ (L s.l) := (Basis.span (free.restrict_scalars' ℤ)).map (.ofEq _ _ span.symm)
  have old_eq (a) : (old a).1 = vec P.k B s.fam (.inl a) := by simp [old]
  obtain ⟨d, j, hj, pos, kept⟩ := exists_basis_first (span ▸ isLat_span free) old hΛ ne
  suffices ∃ T : Matrix (Fin s.f) (Fin s.f) ℤ, IsUnit T.det ∧
      (∀ a, vec P.k B (s.rebase T).fam (.inl a) = ∑ b, T a b • vec P.k B s.fam (.inl b)) ∧
      Λ' = .span ℤ (Set.range fun a => vec P.k B (s.rebase T).fam (.inl (Fin.castLE hj a))) by
    obtain ⟨T, unit, comb, kept⟩ := this
    obtain ⟨bases, gram⟩ := h.bases.rebase h.above unit comb h.gram
    exact ⟨T, j, hj, unit, pos, bases, gram, kept⟩
  rcases c.le_k.lt_or_eq with lt | top
  · have new (a) : (d a).1 = vec P.k B (s.rebase (old.toMatrix d)ᵀ).fam (.inl a) := by
      refine .trans ?_ (vec_rebase lt _ a).symm
      simpa [old_eq, Basis.toMatrix_apply, -Basis.sum_repr] using congrArg Subtype.val (old.sum_repr (d a)).symm
    have unit : IsUnit (old.toMatrix d)ᵀ.det := det_transpose (old.toMatrix d) ▸ old.isUnit_det d
    exact ⟨_, unit, vec_rebase lt _, kept.trans (congrArg _ (congrArg _ (funext fun a => new _)))⟩
  · have onto : Function.Surjective (Fin.castLE hj) := fun a =>
      ⟨⟨0, pos⟩, Fin.ext (by have := ((h.valid_iff.2 c).top top).1; omega)⟩
    have same (a : Fin s.f) : vec P.k B (s.rebase 1).fam (.inl a) = vec P.k B s.fam (.inl a) :=
      (ite_eq_right top.not_lt).trans (ite_eq_right top.not_lt).symm
    refine ⟨1, by simp, fun a : Fin s.f => (same a).trans (by simp [one_apply]),
      kept.trans (.trans ?_ (congrArg _ (congrArg _ (funext fun a => (same _).symm))))⟩
    exact ((congrArg _ (onto.range_comp fun a => (d a).1)).trans ((isBasis_of_basis d).spannedLattice_eq)).trans
      (span.trans (congrArg _ (onto.range_comp _).symm))

private theorem Coords.exists_restricted (hΛ : IsSaturated Λ' (L s.l)) (ne : Λ' ≠ ⊥) :
    ∃ (T : Matrix (Fin s.f) (Fin s.f) ℤ) (j : ℕ) (hj : j ≤ s.f) (t : State ℝ P.n), IsUnit T.det ∧
      t = (s.rebase T).restrict hj ∧ t.Pre B ∧ Bases B (Function.update L s.l Λ') t.fam ∧
      t.H = gramOp (proj _ (vec P.k B t.fam)) (compress (Space (Function.update L s.l Λ')) H) ∧
      Frames (linearSpan Λ') (vec P.k B t.fam ∘ .inl) ∧
      t.N = gramOp (proj _ (vec P.k B t.fam ∘ .inl)) (compress (linearSpan Λ') (schur (linearSpan (L s.l)) H)) := by
  obtain ⟨T, j, hj, unit, pos, bases, gram, kept⟩ := h.exists_rebase c hΛ ne
  exact ⟨T, j, hj, _, unit, rfl,
    restrict_first ((h.valid_iff.2 c).toPre.rebase unit).1.pre bases gram hj pos kept⟩

end

section
variable {s : State ℝ P.n} {Φ : EuclideanSpace ℝ (Fin s.f) ≃L[ℝ] linearSpan (L s.l)}

/-- PAPER. P04 Definition 5.4, restriction: for every primitive sublattice `Λ' ≠ 0` of `Λ_l`, a change of basis and
`State.restrict` give the coordinates of the family with `Λ'` in place of `Λ_l` and of the compression of `H`. -/
theorem Coords.exists_restrict (h : Coords B H s Φ) (c : IsState B H Φ) (hΛ : IsSaturated Λ' (L s.l)) (ne : Λ' ≠ ⊥) :
    ∃ (T : Matrix (Fin s.f) (Fin s.f) ℤ) (j : ℕ) (hj : j ≤ s.f), IsUnit T.det ∧
      let t := (s.rebase T).restrict hj
      Bases B (Function.update L s.l Λ') t.fam ∧
        IsGram B (compress (Space (Function.update L s.l Λ')) H) t.fam t.H := by
  obtain ⟨T, j, hj, _, unit, rfl, -, bases, gram, -⟩ := h.exists_restricted c hΛ ne
  exact ⟨T, j, hj, unit, bases, isGram_iff.2 gram⟩

/-- PAPER. P04 Definition 5.4, descent: `State.descend` gives the coordinates of the family `(Λ, 𝚲)` and of `H[x]`. -/
theorem Coords.descend (h : Coords B H s Φ) (c : IsState B H Φ) (x) :
    Bases B (below B L s.l) (s.descend B x).fam ∧ IsGram B (ext B H Φ x) (s.descend B x).fam (s.descend B x).H := by
  rw [State.fam_descend]
  refine ⟨(h.bases_ext c).comap (Equiv.injective _) fun i => ?_, fun a d => ?_⟩
  · refine ((h.bases_ext c).span i).trans (congrArg _ (congrArg _ (Set.ext fun a => ?_)))
    exact (and_iff_right (Equiv.surjective _ a)).symm
  · exact isGram_iff.2 (h.gramOp_ext c x).symm _ _

end

/-- PAPER. P04, after Definition 5.4: a restriction to a primitive sublattice `Λ' ≠ 0` of `Λ_l` replaces `N` by its
compression, preserves (Schur bound) and does not change `B_∞`. -/
theorem IsState.restrict {l f : ℕ} {Φ : EuclideanSpace ℝ (Fin f) ≃L[ℝ] linearSpan (L l)} (c : IsState B H Φ)
    (hΛ : IsSaturated Λ' (L l)) (ne : Λ' ≠ ⊥) {H'} (eH : H' = compress (Space (Function.update L l Λ')) H) :
    IsFamily B (Function.update L l Λ') l ∧ IsPosDef H' ∧ Inv l H' ∧
      schur (linearSpan Λ') H' = compress (linearSpan Λ') (schur (linearSpan (L l)) H) ∧
        ∀ O, beeInf O B l H' = beeInf O B l H := by
  obtain ⟨r, u, up, out, G, S, h⟩ := c.exists_coords
  obtain ⟨T, j, hj, t, -, et, pre, bases, gram, frames, eN⟩ := h.exists_restricted c hΛ ne
  have level : t.l = l := et ▸ rfl
  have block : linearSpan Λ' ≤ linearSpan (Function.update L l Λ' t.l) := by rw [level, Function.update_self]
  subst eH
  refine ⟨bases.isFamily (level ▸ pre.fam), c.posDef.compress (space_update_le hΛ.le),
    bases.inv_iff.1 (gram ▸ level ▸ pre.inv), frames.injective ?_, fun O => ?_⟩
  · rw [← eN, State.N, gram]
    exact bases.frames.gramOp_schur frames (block.trans (le_space _)) Sum.inl_injective
      (fun a ha => bases.proj_eq_zero block (mt (pre.lists.onto a) ha)) _
  · have twice : Function.update (Function.update L l Λ') l ⊥ = Function.update L l ⊥ := Function.update_idem ..
    have higher : Space (Function.update L l ⊥) ≤ Space (Function.update L l Λ') := twice ▸ space_update_le bot_le
    have same : compress (Space (Function.update L l ⊥)) (compress (Space (Function.update L l Λ')) H) =
        compress _ H := by
      ext1 u
      simp [compress, tr_up higher, tr_down higher]
    rw [beeInf, beeInf, ← same, twice]

end Printed

end QL.P04
