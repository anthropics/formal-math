/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Printed.Family
public import QL.P04.Printed.Schur
import QL.P04.Prelim.Lattice
import QL.LinAlg.Hermite.Basic
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 4, Section 4: states, the functions `B`, `a^G`, `a^U`, Lemma 4.4; the dictionary to Appendix A.2 -/

public section

namespace QL.P04.Printed

open Matrix Euclid Module
open scoped MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

variable {P : Par} (O : Oracle P.Query) (B : Matrix (Fin P.n) (Fin P.n) ℝ) {L : ℕ → Submodule ℤ (Amb P.k P.n)}

/-! ## Lemma 4.4 -/

variable {O B} {H : Space L →L[ℝ] Space L}

namespace IsState

variable {l f : ℕ} {Φ : EuclideanSpace ℝ (Fin f) ≃L[ℝ] linearSpan (L l)}

theorem carry_nonneg {Δ : Matrix (Fin f) (Fin f) ℝ} (h : Δ.PosSemidef) : 0 ≤ carry Φ Δ := by
  rw [carry, ← Operator.conj_adjoint]
  exact Operator.conj_nonneg _ h.op_nonneg

theorem le_raised {Δ : Matrix (Fin f) (Fin f) ℝ} (hΔ : Δ.PosSemidef) : H ≤ raised H Φ Δ :=
  le_add_of_nonneg_right
    (conj_tr (carry Φ Δ) ▸ Operator.conj_nonneg (tr (Space L) (linearSpan (L l))) (carry_nonneg hΔ))

variable (c : IsState B H Φ)
include c

theorem pred_lt : l - 1 < l := Nat.sub_one_lt (Nat.one_le_iff_ne_zero.1 c.one_le)

theorem pred_lt_k : l - 1 < P.k := c.pred_lt.trans_le c.le_k

private theorem pred_bot : L (l - 1) = ⊥ := (c.fam.eq_bot _ c.pred_lt_k.le).2 c.pred_lt

/-- If block `l - 1` is left out of `(Λ, 𝚲)`, the family `𝚲` remains. -/
theorem update_below : Function.update (below B L l) (l - 1) ⊥ = L := by
  rw [Function.update_idem, ← c.pred_bot, Function.update_eq_self]

theorem space_le : Space L ≤ Space (below B L l) :=
  (congrArg Space c.update_below).ge.trans (space_update_le bot_le)

/-- `V_(l-1) = ℝ^n` -/
theorem sp_below : linearSpan (below B L l (l - 1)) = (place (l - 1)).range := by
  have li := linearIndependent_rows (posDef_mul_transpose c.unit)
  rw [below, Function.update_self, full, ite_eq_left c.pred_lt_k, linearSpan_linearImage, rowLat, linearSpan,
    Submodule.span_span_of_tower, li.span_eq_top_of_card_eq_finrank' (by simp), Submodule.map_top]

theorem place_mem (u) : place (l - 1) u ∈ Space (below B L l) := le_space (l - 1) (c.sp_below.ge ⟨u, rfl⟩)

private theorem isOrtho_below : linearSpan (below B L l (l - 1)) ⟂ Space L := by
  rw [below, Function.update_self]
  exact c.fam.fam.isOrtho_space c.pred_bot

/-- The space of the family `(Λ, 𝚲)` is `ℝ^n ⊕ 𝒱_(≥l)`. -/
theorem splits : Splits (Space L) (low B L l) := by
  have inner_low (u y) : ⟪u, low B L l y⟫_ℝ = ⟪place (l - 1) u, y.1⟫_ℝ := ContinuousLinearMap.adjoint_inner_right ..
  have adjoint (u) : ((low B L l).adjoint u).1 = place (l - 1) u := by
    rw [low, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, Submodule.adjoint_subtypeL]
    exact Submodule.starProjection_eq_self_iff.2 (c.place_mem u)
  have sum : Space (below B L l) ≤ (place (l - 1)).range ⊔ Space L := by
    refine Submodule.span_le.2 (iSup_le (a := ((place (l - 1)).range ⊔ Space L).restrictScalars ℤ) fun i x hx => ?_)
    obtain rfl | ne := eq_or_ne i (l - 1)
    · exact Submodule.mem_sup_left (c.sp_below.le (Submodule.subset_span hx))
    · rw [below, Function.update_of_ne ne] at hx
      exact Submodule.mem_sup_right (le_space i (Submodule.subset_span hx))
  refine ⟨c.space_le, fun u => ext_inner_left ℝ fun w => ?_, fun w => ext_inner_left ℝ fun u => ?_, fun y => ?_⟩
  · rw [inner_low, adjoint, inner_place, ite_eq_left ⟨rfl, c.pred_lt_k⟩]
  · rw [inner_low, coe_tr (c.space_le w.2), inner_zero_right]
    exact c.isOrtho_below.inner_eq (c.sp_below.ge ⟨u, rfl⟩) w.2
  · obtain ⟨_, ⟨u, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 (sum y.2)
    exact ⟨u, ⟨w, hw⟩, Subtype.ext (by rw [Submodule.coe_add, adjoint, coe_tr (c.space_le hw), ← e]; rfl)⟩

theorem posDef_ext (x) : IsPosDef (ext B H Φ x) :=
  c.splits.posDef_sheared (le_space l) c.posDef (pow_pos (Rat.cast_pos.2 (Par.e_pos _)) 2) _

omit c in
/-- PAPER. P04 Section 4, after Definition 4.2: `0.99 I ⪯ Φᵀ N⁻¹ Φ ⪯ I`. -/
theorem root_inv (c : IsState B H Φ) :
    (0.99 : ℝ) • 1 ≤ Φ.toContinuousLinearMap.adjoint ∘L Ring.inverse (schur (linearSpan (L l)) H)
    ∘L Φ.toContinuousLinearMap ∧
      Φ.toContinuousLinearMap.adjoint ∘L Ring.inverse (schur (linearSpan (L l)) H) ∘L Φ.toContinuousLinearMap ≤ 1 := by
  have cancel (u) : Φ.toContinuousLinearMap.adjoint (Φ.symm.toContinuousLinearMap.adjoint u) = u :=
    ext_inner_left ℝ fun y => by simp [ContinuousLinearMap.adjoint_inner_right]
  have inv : Operator.inv (carry Φ 1) = Φ.symm.toContinuousLinearMap.adjoint ∘L Φ.symm.toContinuousLinearMap :=
    Ring.inverse_eq_of_mul_eq_one (by ext1 y; simp [carry, op_one, cancel])
  have one : Operator.conj Φ.toContinuousLinearMap (Operator.inv (carry Φ 1)) = 1 := by
    ext1 u
    simp [Operator.conj_apply, inv, cancel]
  have hN := c.posDef.schur (le_space l)
  have small := hN.smul (show (0 : ℝ) < 0.99 by norm_num)
  refine ⟨?_, (Operator.conj_mono _ ((small.of_le c.root.1).inv_anti c.root.2)).trans_eq one⟩
  have lower := smul_le_smul_of_nonneg_left (Operator.conj_mono Φ.toContinuousLinearMap (small.inv_anti c.root.1))
    (show (0 : ℝ) ≤ 0.99 by norm_num)
  rwa [one, Operator.inv_smul hN.isUnit (by norm_num), map_smul, smul_inv_smul₀ (by norm_num)] at lower

/-- `H[x]^(≥l) = H + e² x̂ᵀ x̂` and `e² x̂ᵀ x̂ = κ Φ xᵀ x Φᵀ`. -/
theorem compress_ext (x) : compress (Space L) (ext B H Φ x) = raised H Φ ((P.κ : ℝ) • (xᵀ * x)) := by
  have ratio : (P.e (l - 1) : ℝ) ^ 2 * ((P.σ (l - 1) : ℝ)⁻¹ * (P.σ (l - 1) : ℝ)⁻¹) = P.κ := by
    rw [Par.κ_eq (l - 1)]
    push_cast
    ring
  refine (c.splits.compress_sheared (le_space l) ..).trans (congrArg (H + ·) ?_)
  ext1 y
  simp [hat, carry, op_mul, adjoint_op, ContinuousLinearMap.adjoint_comp, smul_smul, ← ratio]

omit c in
variable (O) in
/-- PAPER. P04 Lemma 4.4, first identity. -/
theorem aU_eq (c : IsState B H Φ) (x) : aU O B H Φ x = bee O B H Φ ((P.κ : ℝ) • (xᵀ * x)) := by
  rw [aU, c.compress_ext, bee]

omit c in
/-- PAPER. P04 Lemma 4.4, second identity; for `i < l` the space `V_i` is zero. -/
theorem schur_ext (c : IsState B H Φ) (i : ℕ) (x) :
    schur (linearSpan (L i)) (ext B H Φ x) = schur (linearSpan (L i)) H :=
  c.splits.schur_sheared (le_space l) c.posDef (pow_pos (Rat.cast_pos.2 (Par.e_pos _)) 2).ne' _ (le_space i)

omit c in
/-- PAPER. P04 Lemma 4.4, the inequality. -/
theorem le_schur_ext (c : IsState B H Φ) (x) :
    ((P.e (l - 1) : ℝ) ^ 2 / (1 + P.κ * ‖x‖ ^ 2)) • 1 ≤ schur (linearSpan (below B L l (l - 1))) (ext B H Φ x) := by
  have he : (0 : ℝ) < P.e (l - 1) := Rat.cast_pos.2 (Par.e_pos _)
  have ratio : ((P.σ (l - 1) : ℝ)⁻¹) ^ 2 = P.κ / (P.e (l - 1) : ℝ) ^ 2 := by
    simp only [Par.σ, Par.κ]
    push_cast
    ring
  have bound (w) : Operator.qf (Ring.inverse (schur (linearSpan (L l)) H)) ((hat Φ x).adjoint w) ≤
      P.κ / (P.e (l - 1) : ℝ) ^ 2 * ‖x‖ ^ 2 * ‖w‖ ^ 2 := by
    have value : (hat Φ x).adjoint w = (P.σ (l - 1) : ℝ)⁻¹ • Φ.toContinuousLinearMap ((op x).adjoint w) := by
      simp [hat, ContinuousLinearMap.adjoint_comp]
    rw [value, Operator.qf_smul_right, ratio, ← Operator.qf_conj, Operator.conj_apply, mul_assoc, ← mul_pow]
    gcongr
    grw [Operator.qf_mono c.root_inv.2, Operator.qf_one, (op x).adjoint.le_opNorm, LinearIsometryEquiv.norm_map]
    rfl
  refine le_of_eq_of_le (congrArg (· • 1) (by field)) (c.splits.le_schur_low (le_space l) c.posDef (pow_pos he 2)
    (by positivity) (le_space _) c.isOrtho_below bound)

/-- (Schur bound) for `H[x]`, if `κ ‖x‖² ≤ 1`. -/
theorem inv_ext {x} (hx : P.κ * ‖x‖ ^ 2 ≤ 1) : Inv (l - 1) (ext B H Φ x) := fun i hi hk => by
  obtain rfl | lt := hi.eq_or_lt
  · exact (smul_le_smul_of_nonneg_right (by gcongr; linarith) Operator.pos_one.nonneg).trans (c.le_schur_ext x)
  · have above {Λ} (same : Λ = L i) : ((P.e i : ℝ) ^ 2 / 2) • 1 ≤ schur (linearSpan Λ) (ext B H Φ x) :=
      same ▸ (c.inv i (Nat.le_of_pred_lt lt) hk).trans_eq (c.schur_ext i x).symm
    exact above (Function.update_of_ne lt.ne' ..)

omit c in
/-- PAPER. P04 Lemma 4.4, second part. -/
theorem noise (c : IsState B H Φ) {Δ : Matrix (Fin f) (Fin f) ℝ} (hΔ : Δ.PosSemidef) :
    Inv l (raised H Φ Δ) ∧ schur (linearSpan (L l)) (raised H Φ Δ) = schur (linearSpan (L l)) H + carry Φ Δ ∧
      ∀ O, beeInf O B l (raised H Φ Δ) = beeInf O B l H := by
  refine ⟨fun i hi hk => (c.inv i hi hk).trans (schur_mono (le_space i) c.posDef (le_raised hΔ)),
    schur_add (le_space l) c.posDef (carry_nonneg hΔ), fun O => congrArg (accept O B) ?_⟩
  have fam : IsFam B (Function.update L l ⊥) := c.fam.fam.update_bot l
  have ortho : Space (Function.update L l ⊥) ⟂ linearSpan (L l) :=
    (fam.isOrtho_space (Function.update_self ..)).symm.mono_right (Submodule.span_mono (c.fam.fam l).le)
  exact compress_add (space_update_le bot_le) ortho _

end IsState

/-! ## The dictionary -/

theorem isGram_iff {ι : Type} {F : Fam P.n ι} {G : Matrix ι ι ℝ} :
    IsGram B H F G ↔ G = gramOp (proj (Space L) (vec P.k B F)) H := Matrix.ext_iff

/-- (Schur bound) in coordinates. -/
theorem Bases.inv_iff {ι : Type} [Fintype ι] [DecidableEq ι] {F : Fam P.n ι} (h : Bases B L F) {l : ℕ} :
    (∀ i, l ≤ i → i ≤ P.k → P.Inv B F (gramOp (proj (Space L) (vec P.k B F)) H) i) ↔ Inv l H := by
  refine forall₃_congr fun i _ _ => ?_
  rw [Par.Inv, ← h.gramOp_schur (F.lists_val i), ← h.gramOp_one_lists (F.lists_val i), ← map_smul,
    (h.frames_lists (F.lists_val i)).le_iff]

variable {s : State ℝ P.n} {Φ : EuclideanSpace ℝ (Fin s.f) ≃L[ℝ] linearSpan (L s.l)}

section

/-- The new basis vectors of `Λ_l`, for `l < k`. -/
theorem vec_rebase (lt : s.l < P.k) (T : Matrix (Fin s.f) (Fin s.f) ℤ) (a) :
    vec P.k B (s.rebase T).fam (.inl a) = ∑ b, T a b • vec P.k B s.fam (.inl b) := by
  have level (b) : vec P.k B s.fam (.inl b) = place s.l (point B (s.u b)) := ite_eq_left lt
  simp only [level, ← map_zsmul, ← map_sum]
  refine (ite_eq_left lt).trans (congrArg _ ?_)
  ext r
  change ∑ i, ((∑ b, T a b * s.u b i : ℤ) : ℝ) * B i r = _
  simp [point, vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc, Finset.sum_comm (γ := Fin s.f)]

/-- The homomorphisms that are dual to the new basis have the coordinates in the columns of `T⁻¹`. -/
theorem valid_rebase (h : s.fam.Valid P.k) (above : ∀ a, s.l < s.up.lev a) {T : Matrix (Fin s.f) (Fin s.f) ℤ}
    (hT : IsUnit T.det) : (s.rebase T).fam.Valid P.k := by
  obtain ⟨w, hw⟩ := h.primitive
  refine ⟨h.lev_le, h.top, h.inj, Sum.elim (fun a => ∑ c, T⁻¹ c a • w (.inl c)) (w ∘ .inr), ?_⟩
  rintro (a | a) (b | b) e lt
  · have dual (c d) : w (.inl c) ⬝ᵥ s.u d = if c = d then 1 else 0 := (hw (.inl c) (.inl d) rfl lt).trans (by simp)
    have row : (s.rebase T).fam.u (.inl b) = ∑ d, T b d • s.u d := funext fun r => (mul_apply ..).trans (by simp)
    have inverse : ∑ c, T b c * T⁻¹ c a = if b = a then 1 else 0 := congrFun₂ (mul_nonsing_inv T hT) b a
    simpa [row, sum_dotProduct, dotProduct_sum, dual, mul_comm, eq_comm (a := b), -zsmul_eq_mul] using inverse
  exacts [absurd e (above b).ne, absurd e (above a).ne', hw (.inr a) (.inr b) e lt]

/-- A change of the basis of `Λ_l` leaves the lattices and the operator as they are. -/
theorem Bases.rebase (h : Bases B L s.fam) (above : ∀ a, s.l < s.up.lev a)
    {T : Matrix (Fin s.f) (Fin s.f) ℤ} (hT : IsUnit T.det)
    (comb : ∀ a, vec P.k B (s.rebase T).fam (.inl a) = ∑ b, T a b • vec P.k B s.fam (.inl b))
    (gram : s.H = gramOp (proj (Space L) (vec P.k B s.fam)) H) : Bases B L (s.rebase T).fam ∧
      (s.rebase T).H = gramOp (proj (Space L) (vec P.k B (s.rebase T).fam)) H := by
  refine ⟨⟨valid_rebase h.toValid above hT, h.unit, fun i => ?_⟩, ?_⟩
  · obtain rfl | hi := eq_or_ne i s.l
    · rw [h.span_lists (Fam.lists_inl _ above), ← Matrix.span_comb_of_isUnit hT]
      exact congrArg _ (((Fam.lists_inl _ above).image _).trans (congrArg _ (funext comb))).symm
    · refine (h.span i).trans (congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)) <;> rintro ⟨a | a, ha, e⟩
      exacts [absurd ha hi.symm, ⟨.inr a, ha, e⟩, absurd ha hi.symm, ⟨.inr a, ha, e⟩]
  · let new : Fin s.f ⊕ Fin s.r → Space L := proj (Space L) (vec P.k B (s.rebase T).fam)
    have rows (a) : new a = ∑ d, fromBlocks (T.map (↑)) 0 0 (1 : Matrix _ _ ℝ) a d • proj _ (vec P.k B s.fam) d := by
      rcases a with a | a
      · refine (congrArg (Space L).orthogonalProjectionOnto (comb a)).trans ?_
        simp [proj, Int.cast_smul_eq_zsmul]
      · simp [one_apply]
        rfl
    exact .trans (by rw [← gram]; rfl) (gramOp_comb rows H).symm

end

namespace Coords

variable (B L s) in
/-- The standard basis of `ℝ^n` and the basis of `𝒱_(≥l)`. -/
private noncomputable def std : Fin P.n ⊕ (Fin s.f ⊕ Fin s.r) → Space (below B L s.l) :=
  proj _ (Sum.elim (fun r => place (s.l - 1) (.single r 1)) (vec P.k B s.fam))

private theorem adjoint_low (u) : (low B L s.l).adjoint u = ∑ r, u r • std B L s (.inl r) := by
  rw [low, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, Submodule.adjoint_subtypeL]
  conv_lhs => rw [← (EuclideanSpace.basisFun _ ℝ).sum_repr u]
  simp [std, proj]

private theorem std_inl (r) : (low B L s.l).adjoint (.single r 1) = std B L s (.inl r) := by simp [adjoint_low]

variable (h : Coords B H s Φ)
include h

theorem gram : s.H = gramOp (proj (Space L) (vec P.k B s.fam)) H := isGram_iff.1 h.entries

theorem lists : s.fam.Lists s.l Sum.inl := Fam.lists_inl _ h.above

private theorem proj_inr (a) : proj (linearSpan (L s.l)) (vec P.k B s.fam) (.inr a) = 0 :=
  h.bases.proj_eq_zero le_rfl (h.above a).ne'

/-- `N = Sch_l(H)` in coordinates. -/
theorem gramOp_N : gramOp (proj _ (vec P.k B s.fam ∘ .inl)) (schur (linearSpan (L s.l)) H) = s.N := by
  rw [h.bases.gramOp_schur h.lists, State.N, h.gram]

theorem gramOp_carry (Δ) : gramOp (proj _ (vec P.k B s.fam ∘ .inl)) (carry Φ Δ) = s.S * Δ * s.Sᵀ := by
  ext a c
  rw [gramOp_apply, carry, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    Matrix.mul_assoc]
  simp [op, PiLp.inner_apply, Matrix.mul_apply, h.root, mulVec, dotProduct, mul_comm]

/-- `Φᵀ N⁻¹ Φ` in coordinates. -/
theorem gramOp_root_inv : gramOp (EuclideanSpace.basisFun _ ℝ).toBasis (Φ.toContinuousLinearMap.adjoint ∘L
    Ring.inverse (schur (linearSpan (L s.l)) H) ∘L Φ.toContinuousLinearMap) = s.Sᵀ * s.N⁻¹ * s.S := by
  obtain ⟨b, eb⟩ := h.bases.frames_lists h.lists
  have column (d) : dualCoords (innerₗ _) b (Φ.toContinuousLinearMap (.single d 1)) = s.Sᵀ d := funext fun a => by
    rw [dualCoords_apply, innerₗ_apply_apply, ← ContinuousLinearMap.adjoint_inner_left,
      EuclideanSpace.inner_single_right, eb]
    simp [h.root]
  ext a d
  rw [gramOp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply, inner_inverse b, ← h.gramOp_N, ← eb, Matrix.mul_assoc]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, column]
  rfl

omit h in
/-- PAPER. P04 Appendix A.2: Definition 4.1 in coordinates. -/
theorem valid_iff (h : Coords B H s Φ) : s.Valid B ↔ IsState B H Φ := by
  have root : IsRoot s.N s.S ↔ (0.99 : ℝ) • schur (linearSpan (L s.l)) H ≤ carry Φ 1 ∧
      carry Φ 1 ≤ schur (linearSpan (L s.l)) H := by
    rw [IsRoot, ← Matrix.mul_one s.S, ← h.gramOp_N, ← map_smul, transpose_mul, transpose_one, Matrix.one_mul,
      ← h.gramOp_carry, (h.bases.frames_lists h.lists).le_iff, (h.bases.frames_lists h.lists).le_iff]
  exact ⟨fun c => ⟨h.bases.unit, c.one_le, c.le_k, h.bases.isFamily c.fam,
      h.bases.frames.posDef_iff.1 (h.gram ▸ c.posDef), h.bases.inv_iff.1 (h.gram ▸ c.inv), root.1 c.root⟩,
    fun c => ⟨⟨c.one_le, c.le_k, h.bases.toFrom c.fam.eq_bot, h.above, h.gram ▸ h.bases.frames.posDef_iff.2 c.posDef,
      h.gram ▸ h.bases.inv_iff.2 c.inv, h.stored, c.unit⟩, root.2 c.root⟩⟩

theorem gramOp_raised (Δ) : gramOp (proj (Space L) (vec P.k B s.fam)) (raised H Φ Δ) = s.raised Δ := by
  rw [raised, map_add, State.raised, h.gram, ← h.gramOp_carry, gramOp_extend (le_space _) h.proj_inr]

omit h in
/-- PAPER. P04 Definition 5.4, noise addition: `State.noise` gives the coordinates of `H + Φ Δ Φᵀ`. -/
theorem noise (h : Coords B H s Φ) (Δ) : Coords B (raised H Φ Δ) (s.noise Δ) Φ :=
  ⟨h.bases, h.above, h.stored, isGram_iff.2 (h.gramOp_raised Δ).symm, h.root⟩

omit h in
/-- PAPER. P04 Appendix A.2: `B_∞` in coordinates. -/
theorem beeInf_eq (h : Coords B H s Φ) (hH : IsPosDef H) : beeInf O B s.l H = s.beeInf O := by
  have up : Bases B (Function.update L s.l ⊥) (s.fam.comap .inr) := h.bases.comap_bot Sum.inr_injective
    fun | .inl _ => iff_of_false (by simp) (· rfl) | .inr a => iff_of_true ⟨a, rfl⟩ (h.above a).ne'
  rw [beeInf, up.accept_eq O (hH.compress (space_update_le bot_le)), up.gramOp_compress, ← h.gram]
  rfl

omit h in
/-- PAPER. P04 Appendix A.2: `nd(Λ_l)` in coordinates. -/
theorem nd_eq (h : Coords B H s Φ) : normalizedDet (L s.l) = s.ndl B := by
  rw [h.bases.span_lists h.lists, nd_span (h.bases.linearIndependent.comp _ h.lists.inj)]
  exact congrArg ndG (Matrix.ext fun _ _ => h.bases.inner_vec ..)

private theorem hat_proj (x a r) : hat Φ x (proj _ (vec P.k B s.fam) a) r = s.hat x r a := by
  rcases a with a | a
  · have root : Φ.toContinuousLinearMap.adjoint (proj _ (vec P.k B s.fam) (.inl a)) = .toLp 2 (s.S a) := by
      ext d
      exact (h.root a d).symm
    simp [hat, State.hat, op, root, mulVec, dotProduct, Matrix.mul_apply]
  · simp [h.proj_inr, State.hat]

variable (c : IsState B H Φ)
include c

omit h c in
/-- PAPER. P04 Appendix A.2: `B(Δ)` in coordinates. -/
theorem bee_eq (h : Coords B H s Φ) (c : IsState B H Φ) {Δ} (hΔ : Δ.PosSemidef) : bee O B H Φ Δ = s.bee O Δ := by
  rw [bee, h.bases.accept_eq O (c.posDef.of_le (IsState.le_raised hΔ)), h.gramOp_raised, State.bee]

omit h c in
/-- PAPER. P04 Appendix A.2: the advantage in coordinates. -/
theorem adv_eq (h : Coords B H s Φ) (c : IsState B H Φ) : adv O B H Φ = s.adv O := by
  rw [adv, h.bee_eq c .zero, h.beeInf_eq c.posDef, State.adv, State.bee_zero]

omit h in
private theorem vec_inl (r) : vec P.k B s.famExt (.inl r) = place (s.l - 1) (.toLp 2 (B r)) := by
  refine (ite_eq_left c.pred_lt_k).trans (congrArg _ ?_)
  ext j
  change ∑ i, ((1 : Matrix _ _ ℤ) r i : ℝ) * B i j = B r j
  simp [one_apply]

/-- The bases of the family `(Λ, 𝚲)`. -/
theorem bases_ext : Bases B (below B L s.l) s.famExt := by
  refine ⟨(h.valid_iff.2 c).valid_famExt.toValid, c.unit, fun i => ?_⟩
  obtain rfl | hi := eq_or_ne i (s.l - 1)
  · rw [below, Function.update_self, full, ite_eq_left c.pred_lt_k, linearImage, rowLat, Submodule.map_span,
      ← Set.range_comp]
    congr 1
    refine Set.ext fun x => ⟨fun ⟨r, e⟩ => ⟨.inl r, rfl, (vec_inl c r).trans e⟩, ?_⟩
    rintro ⟨r | a, ha, e⟩
    exacts [⟨r, (vec_inl c r).symm.trans e⟩, absurd ha ((h.valid_iff.2 c).pred_lt a).ne']
  · rw [below, Function.update_of_ne hi, h.bases.span]
    congr 1
    refine Set.ext fun x => ⟨fun ⟨a, ha, e⟩ => ⟨.inr a, ha, e⟩, ?_⟩
    rintro ⟨r | a, ha, e⟩
    exacts [absurd ha hi.symm, ⟨a, ha, e⟩]

omit h in
private theorem low_inl (r) : low B L s.l (std B L s (.inl r)) = .single r 1 := std_inl r ▸ c.splits.low_low _

private theorem low_inr (a) : low B L s.l (std B L s (.inr a)) = 0 :=
  (congrArg _ (tr_proj_of_mem (h.bases.mem_space a)).symm).trans (c.splits.low_up _)

omit h in
private theorem tr_inl {W : Submodule ℝ _} (le : W ≤ Space L) (r) : tr _ W (std B L s (.inl r)) = 0 := by
  rw [← std_inl, ← tr_down le, c.splits.up_low, map_zero]

omit h in
private theorem tr_inr {W : Submodule ℝ _} (le : W ≤ Space L) (a) :
    tr _ W (std B L s (.inr a)) = proj W (vec P.k B s.fam) a := tr_proj (le.trans c.space_le) ..

omit h in
private theorem proj_famExt (a) : proj _ (vec P.k B s.famExt) a = ∑ d, fromBlocks B 0 0 1 a d • std B L s d := by
  rcases a with r | a
  · rw [proj, vec_inl c]
    simpa [low, ContinuousLinearMap.adjoint_comp, Submodule.adjoint_subtypeL] using adjoint_low (.toLp 2 (B r))
  · simp [one_apply]
    rfl

private theorem adjoint_shear (x a) : (shearOp (low B L s.l) (hat Φ x)).adjoint (std B L s a) =
    ∑ d, shear (s.hat x) a d • std B L s d := by
  rw [adjoint_shearOp, adjoint_low]
  rcases a with r | a
  · simp [tr_inl c (le_space _), shear, one_apply]
  · simp [tr_inr c (le_space _), h.hat_proj, shear, one_apply, add_comm]

/-- The shear `S_x̂` in coordinates; `M` is the Gram matrix of `Ω` if `ℝ^n` is given by its standard basis. -/
theorem gramOp_shear (x) {Ω M}
    (hM : gramOp (proj _ (vec P.k B s.famExt)) Ω = fromBlocks B 0 0 1 * M * (fromBlocks B 0 0 1)ᵀ) :
    gramOp (proj _ (vec P.k B s.famExt))
        (shearOp (low B L s.l) (hat Φ x) ∘L Ω ∘L (shearOp (low B L s.l) (hat Φ x)).adjoint) =
      fromBlocks B 0 0 1 * (shear (s.hat x) * M * (shear (s.hat x))ᵀ) * (fromBlocks B 0 0 1)ᵀ := by
  have unit : IsUnit (fromBlocks B 0 0 (1 : Matrix (Fin s.f ⊕ Fin s.r) _ ℝ)) :=
    (isUnit_iff_isUnit_det _).2 (by simpa using c.unit)
  rw [gramOp_comb (proj_famExt c), ((isUnit_transpose _).2 unit).mul_left_inj, unit.mul_right_inj] at hM
  rw [gramOp_comb (proj_famExt c), ← Operator.conj_adjoint, gramOp_conj (h.adjoint_shear c x), hM]

/-- `H[x]` in coordinates. -/
theorem gramOp_ext (x) : gramOp (proj _ (vec P.k B s.famExt)) (ext B H Φ x) = s.ext B x := by
  rw [gramOp_comb (proj_famExt c), ext, sheared, ← Operator.conj_adjoint, gramOp_conj (h.adjoint_shear c x), State.ext,
    State.ext₀, diag, map_add, map_smul, h.gram]
  congr 4
  ext a d
  simp only [gramOp_apply, Matrix.add_apply, Matrix.smul_apply, ContinuousLinearMap.comp_apply, ← inner_tr,
    ContinuousLinearMap.adjoint_inner_right]
  rcases a with a | a <;> rcases d with d | d <;>
    simp [low_inl c, h.low_inr c, tr_inl c, tr_inr c, one_apply, EuclideanSpace.inner_single_left, gramOp_apply]

omit h c in
/-- PAPER. P04 Appendix A.2: `a^G(x)` in coordinates. -/
theorem aG_eq (h : Coords B H s Φ) (c : IsState B H Φ) (x) : aG O B H Φ x = s.aG O B x := by
  rw [aG, (h.bases_ext c).accept_eq O (c.posDef_ext x), h.gramOp_ext c, State.aG]

omit h c in
/-- PAPER. P04 Appendix A.2: `a^U(x)` in coordinates. -/
theorem aU_eq (h : Coords B H s Φ) (c : IsState B H Φ) (x) : aU O B H Φ x = s.aU O x := by
  have up : Bases B L (s.famExt.comap .inr) := h.bases
  rw [aU, up.accept_eq O ((c.posDef_ext x).compress c.space_le), up.gramOp_compress, h.gramOp_ext c, State.ext_eq,
    State.aU, State.ext₀_eq]
  rfl

/-- The Schur complements of `H[x]` onto the blocks `i ≥ l`, in coordinates. -/
theorem sch_ext {i : ℕ} (hi : s.l ≤ i) (x) :
    sch (Sum.inr ∘ (Subtype.val : s.fam.At i → _)) (s.ext B x) = sch Subtype.val s.H := by
  have lists := s.fam.lists_val i
  have ne : s.l - 1 ≠ i := (c.pred_lt.trans_le hi).ne
  have same : below B L s.l i = L i := Function.update_of_ne ne.symm ..
  rw [h.gram, ← h.bases.gramOp_schur lists, ← c.schur_ext i x, ← h.gramOp_ext c]
  exact ((h.bases_ext c).frames.gramOp_schur (σ := Sum.inr ∘ Subtype.val) (h.bases.frames_lists lists)
    ((le_space i).trans c.space_le) (lists.inr 0 ne).inj
    (fun a ha => (h.bases_ext c).proj_eq_zero (same ▸ le_rfl) (mt ((lists.inr _ ne).onto a) ha)) _).symm

end Coords

/-- PAPER. P04 Appendix A.2: every state has coordinates. -/
theorem IsState.exists_coords {l f : ℕ} {Φ : EuclideanSpace ℝ (Fin f) ≃L[ℝ] linearSpan (L l)} (c : IsState B H Φ) :
    ∃ r u up out G S, Coords B H ⟨l, f, r, u, up, out, G, S⟩ Φ := by
  classical
  obtain ⟨ι, _, F, h⟩ := c.fam.fam.exists_bases c.unit
  obtain ⟨b, -⟩ := h.frames_lists (F.lists_val l)
  have card : Fintype.card (F.At l) = f := by
    rw [← finrank_eq_card_basis b, ← Φ.toLinearEquiv.finrank_eq]
    simp
  let e₁ := (Fintype.equivFinOfCardEq card).symm
  let e₂ := (Fintype.equivFin {a // ¬F.lev a = l}).symm
  let σ := (e₁.sumCongr e₂).trans (Equiv.sumCompl _)
  let F' := (F.comap (σ ∘ .inr)).cons l (F.u ∘ σ ∘ .inl)
  have same : F' = ⟨F.lev ∘ σ, F'.pos, F.u ∘ σ⟩ := by
    unfold F' Fam.cons
    congr 1 <;> ext1 (a | a)
    exacts [(e₁ a).2.symm, rfl, rfl, rfl]
  have h₀ := h.comap σ.injective (L' := L) fun i => by simp [h.span i]
  have h' : Bases B L F' := by
    refine same ▸ ⟨⟨h₀.lev_le, h₀.top, ?_, h₀.primitive⟩, h₀.unit, h₀.span⟩
    rintro (a | a) (d | d) e e'
    exacts [congrArg _ (Fin.ext e'), absurd ((e₁ a).2.symm.trans e).symm (e₂ d).2, absurd (e.trans (e₁ d).2) (e₂ a).2,
      σ.injective (h.inj _ _ e e')]
  obtain ⟨out, full⟩ := h'.toValid.exists_completes
  exact ⟨_, _, _, out, gramOp (proj _ (vec P.k B F')) H,
    .of fun a d => Φ.toContinuousLinearMap.adjoint (proj _ (vec P.k B F' ∘ .inl) a) d, h',
    fun a => ((h.toFrom c.fam.eq_bot).le_lev _).lt_of_ne' (e₂ a).2, full, isGram_iff.2 rfl, fun _ _ => rfl⟩

/-- PAPER. P04 Appendix A.2: data that satisfy Definition 4.1 in coordinates represent a state. -/
theorem _root_.QL.P04.State.Valid.exists_printed (h : s.Valid B) :
    ∃ L H Φ, Coords (L := L) B H s Φ ∧ IsState B H Φ := by
  have bases := h.fam.toValid.bases h.unit
  obtain ⟨b, eb⟩ := bases.frames
  obtain ⟨b', eb'⟩ := bases.frames_lists h.lists
  have rows := linearIndependent_rows h.posDef_root
  let Ψ := b'.equiv (basisOfLinearIndependentOfCardEqFinrank' _ rows (by simp)) (.refl _)
  let Φ := (LinearEquiv.ofLinearMap Ψ.toLinearMap.adjoint Ψ.symm.toLinearMap.adjoint
    (by simp [← LinearMap.adjoint_comp]) (by simp [← LinearMap.adjoint_comp])).toContinuousLinearEquiv
  have coords : Coords B ((gramOpEquiv b).symm s.H) s Φ := by
    refine ⟨bases, h.above, h.full, isGram_iff.2 (eb ▸ ((gramOpEquiv b).apply_symm_apply _).symm), fun a c => ?_⟩
    have adjoint : Φ.toContinuousLinearMap.adjoint (b' a) = Ψ (b' a) := ext_inner_left ℝ fun u =>
      (ContinuousLinearMap.adjoint_inner_right ..).trans (LinearMap.adjoint_inner_left Ψ.toLinearMap ..)
    simp [← eb', adjoint, Ψ]
  exact ⟨_, _, _, coords, coords.valid_iff.1 h⟩

end QL.P04.Printed
