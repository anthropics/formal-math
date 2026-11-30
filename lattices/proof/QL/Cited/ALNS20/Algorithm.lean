/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Real.Basic
public import QL.Cited.ALNS20.Block
import QL.Data.Real.Fun
import QL.Data.Sizes.Rules
import QL.Num.Round.Log
import QL.Poly.Given.Held
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Basis.Poly
public import QL.Text.Alg.Loops.Intervals
public import QL.Text.Alg.Course.Plain
import QL.LinAlg.Matrix.Inverse

/-! # [ALNS20, Section 2.4], [ALS21, Theorem 2.23]: the DBKZ algorithm of Micciancio and Walter, its calls and time

The block size is `k = κ + 1`. The oracle returns, for a lattice of rank `k`, a nonzero vector of norm at most
`h vol^(1/k)`; a `δ`-SVP oracle has this property for `h = δ √γ_k`. -/

public section

namespace QL.DBKZ

open Matrix Finset Slide Common Alg Real

/-- The answers of an `h`-Hermite-SVP oracle: nonzero lattice vectors of norm at most `h vol^(1/k)`. -/
@[expose] def hsvpAns (m k : ℕ) (h : ℝ) : AllowedAnswers (hsvpSig m k) := (HSVPIn k h m).IsSolution

variable {m n k a κ line : ℕ} {h : ℝ}

/-! ## The number of tours -/

noncomputable instance (κ : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (ε : ℚ) : HasApp (enough κ B ε) :=
  inferInstanceAs (HasApp (2 * n ^ 2 / κ ^ 2 * logb 2 (n * logb 2 (5 * √(normSq B)) / ε)))

theorem gram_le_normSq (B : Matrix (Fin m) (Fin n) ℤ) (j) : gram B j j ≤ normSq B :=
  calc gram B j j = (Bᵀ * B) j j := by simp [gram, colGram, mul_apply]
    _ ≤ ((Bᵀ * B) j j).natAbs := by rw [← Int.cast_natCast, Int.cast_le]; exact Int.le_natAbs
    _ ≤ normSq B := mod_cast le_sup (f := fun j => ((Bᵀ * B) j j).natAbs) (mem_univ j)

theorem enough_le_tours (κ : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (ε : ℚ) : enough κ B ε ≤ tours κ B ε :=
  calc enough κ B ε ≤ (app (enough κ B ε) 1 + 1 / 2 : ℚ) := by
        push_cast
        linarith [(abs_le.1 (app_spec (enough κ B ε) 1)).1]
    _ ≤ tours κ B ε := Rat.cast_le_natCeil _

/-- At most one tour more than printed. -/
theorem tours_le (κ : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (ε : ℚ) : tours κ B ε ≤ ⌈enough κ B ε⌉₊ + 1 := by
  have upper : ((app (enough κ B ε) 1 + 1 / 2 : ℚ) : ℝ) ≤ ⌈enough κ B ε⌉₊ + 1 := by
    push_cast
    linarith [Nat.le_ceil (enough κ B ε), (abs_le.1 (app_spec (enough κ B ε) 1)).2]
  exact Nat.ceil_le.2 (mod_cast upper)

/-! ## The answers, in coordinates -/

section
variable {Q : RatMatrix m k} {v : RatVector m}

theorem icoords_mulVec (hQ : (colGram Q).PosDef) (z : Fin k → ℤ) : icoords Q (Q *ᵥ ratV z) = z :=
  (isBasis_iff_posDef.2 hQ).icoords_mulVec z

theorem colGram_dualOf (hQ : (colGram Q).PosDef) : colGram (dualOf Q) = (colGram Q)⁻¹ :=
  (isBasis_iff_posDef.2 hQ).colGram_dualOf

private theorem posDef_colGram_dualOf (hQ : (colGram Q).PosDef) : (colGram (dualOf Q)).PosDef :=
  (colGram_dualOf hQ).symm ▸ hQ.inv

private theorem icoords_dualOf (hQ : (colGram Q).PosDef) : icoords (dualOf Q) v = Rat.num ∘ (Qᵀ *ᵥ v) := by
  have unit := hQ.isUnit_det
  funext j
  rw [icoords, coords, colGram_dualOf hQ, nonsing_inv_nonsing_inv _ unit, dualOf, transpose_mul, ← mulVec_mulVec,
    transpose_nonsing_inv, hQ.isSymm.eq, mulVec_inv_cancel _ unit, Function.comp_apply]

theorem nd_sq (hQ : (colGram Q).PosDef) :
    Euclid.normalizedDet (latticeOf Q) ^ 2 = ((colGram Q).det : ℝ) ^ (1 / k : ℝ) := by
  have basis : HasIndependentColumns Q := isBasis_iff_posDef.2 hQ
  have covol_nonneg : 0 ≤ Euclid.covolume (latticeOf Q) := (isLat_latP Q).covol_pos.le
  rw [← basis.covol_sq, Euclid.normalizedDet, basis.rk_latP, ← rpow_natCast, ← rpow_natCast,
    ← rpow_mul covol_nonneg, ← rpow_mul covol_nonneg, mul_comm, one_div]

theorem hsvpAns_iff (hh : 0 ≤ h) (hQ : (colGram Q).PosDef) : hsvpAns m k h Q v ↔ ∃ z : Fin k → ℤ, z ≠ 0 ∧
    v = Q *ᵥ ratV z ∧ (quadZ (colGram Q) z : ℝ) ≤ h ^ 2 * ((colGram Q).det : ℝ) ^ (1 / k : ℝ) := by
  have basis : HasIndependentColumns Q := isBasis_iff_posDef.2 hQ
  have short_iff (z) : ‖toSpace (Q *ᵥ ratV z)‖ ≤ h * Euclid.normalizedDet (latticeOf Q) ↔
      (quadZ (colGram Q) z : ℝ) ≤ h ^ 2 * ((colGram Q).det : ℝ) ^ (1 / k : ℝ) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_pt_mulVec_sq, mul_pow, nd_sq hQ]
  constructor
  · rintro ⟨mem, ne, short⟩
    obtain ⟨z, rfl⟩ := mem_latP.1 mem
    exact ⟨z, mt basis.mulVec_ratV_eq_zero.2 ne, rfl, (short_iff z).1 short⟩
  · rintro ⟨z, ne, rfl, short⟩
    exact ⟨mulVec_mem_latP Q z, mt basis.mulVec_ratV_eq_zero.1 ne, (short_iff z).2 short⟩

/-- `z` is a nonzero vector with `‖z‖² ≤ h² vol^(2/k)`, for the form `P`. -/
private structure Short (h : ℝ) (P : RatMatrix k k) (z : Fin k → ℤ) : Prop where
  ne : z ≠ 0
  le : (quadZ P z : ℝ) ≤ h ^ 2 * (P.det : ℝ) ^ (1 / k : ℝ)

private theorem short_icoords (hh : 1 ≤ h) (hQ : (colGram Q).PosDef) (o : hsvpAns m k h Q v) :
    Short h (colGram Q) (icoords Q v) := by
  obtain ⟨z, ne, rfl, le⟩ := (hsvpAns_iff (zero_le_one.trans hh) hQ).1 o
  rw [icoords_mulVec hQ]
  exact ⟨ne, le⟩

end

section
variable {P : RatMatrix (κ + 1) (κ + 1)} {z : Fin (κ + 1) → ℤ}

private theorem comp_rev_ne_zero (ne : z ≠ 0) : z ∘ Fin.rev ≠ 0 :=
  fun zero => ne (funext fun i => by simpa using congrFun zero i.rev)

private theorem Short.log_le (hz : Short h P z) (hh : 1 ≤ h) (hP : P.PosDef) {g : ℚ} (pos : 0 < g)
    (le : g ≤ quadZ P z) :
    log g ≤ 2 * log h + log P.det / (κ + 1) := by
  have det_pos : (0 : ℝ) < P.det := mod_cast hP.det_pos
  calc log g ≤ log (h ^ 2 * (P.det : ℝ) ^ (1 / (κ + 1 : ℕ) : ℝ)) :=
        log_le_log (mod_cast pos) (le_trans (mod_cast le) hz.le)
    _ = _ := by
      rw [log_mul (by positivity) (by positivity), log_pow, log_rpow det_pos]
      push_cast
      ring

private theorem Short.quadZ_le (hz : Short h P z) (hP : P.PosDef) {y : ℕ} {M : ℚ} (h0 : 0 ≤ h) (hy : h ≤ 2 ^ y)
    (hM : ∀ i, gsSq P i ≤ M) : quadZ P z ≤ 2 ^ (2 * y) * M := by
  have M_pos : 0 < M := (gsSq_pos hP 0).trans_le (hM 0)
  have det_le : P.det ≤ M ^ (κ + 1) :=
    calc P.det = ∏ i, gsSq P i := det_eq_prod_gsSq (gsSq_ne_zero hP)
      _ ≤ ∏ _ : Fin (κ + 1), M := prod_le_prod₀ (fun i _ => (gsSq_pos hP i).le) fun i _ => hM i
      _ = M ^ (κ + 1) := by simp
  have root_le : (P.det : ℝ) ^ (1 / (κ + 1 : ℕ) : ℝ) ≤ M :=
    calc (P.det : ℝ) ^ (1 / (κ + 1 : ℕ) : ℝ) ≤ ((M : ℝ) ^ (κ + 1)) ^ (1 / (κ + 1 : ℕ) : ℝ) := by
          gcongr
          exact mod_cast det_le
      _ = M := by rw [one_div, pow_rpow_inv_natCast (mod_cast M_pos.le) κ.succ_ne_zero]
  have real : (quadZ P z : ℝ) ≤ (2 ^ y) ^ 2 * M := hz.le.trans (by gcongr)
  rw [pow_mul']
  exact_mod_cast real

end

/-! ## The reduction of one block -/

/-- With an `h`-Hermite-SVP oracle, the text asks for bases only, makes at most `c` calls, and its output satisfies
`P`. -/
abbrev Calls (h : ℝ) {α : Type} (t : Alg (hsvpSig m k) α) (c : ℕ) (P : α → Prop) : Prop :=
  Costs (hsvpAns m k h) (fun Q => (colGram Q).PosDef) 1 0 t c P

section
variable {C : Matrix (Fin m) (Fin n) ℤ}

/-- `log vol(B_[1,t])²` -/
@[expose] noncomputable def logVol (C : Matrix (Fin m) (Fin n) ℤ) (t : ℕ) : ℝ := log (vol (gram C) t : ℚ)

@[simp] theorem logVol_zero : logVol C 0 = 0 := by simp [logVol, vol]

private theorem logVol_succ (hC : (gram C).PosDef) (t : ℕ) :
    logVol C (t + 1) = logVol C t + log (gs (gram C) t : ℚ) := by
  rw [logVol, vol_succ, Rat.cast_mul, log_mul (by positivity) (by positivity), logVol]

private theorem log_det_block (hC : (gram C).PosDef) (ha : k + a ≤ n) :
    log ((block (gram C) a k).det : ℚ) = logVol C (a + k) - logVol C a := by
  have det_pos : 0 < (block (gram C) a k).det := (posDef_block hC a k).det_pos
  rw [logVol, vol_add hC ha, Rat.cast_mul, log_mul (by positivity) (by positivity), logVol, add_sub_cancel_left]

/-- What a reduction of the block `B_[a+1, a+k]` does to the volumes and to the norms. The ends of the block are `t` and
`u`, and `s` is the neighbor of `t` inside the block. -/
structure Step (h : ℝ) (κ a s t u : ℕ) (C C' : Matrix (Fin m) (Fin n) ℤ) : Prop where
  same : Same C C'
  outside : ∀ j ≤ n, j ≤ a ∨ κ + 1 + a ≤ j → logVol C' j = logVol C j
  gain : logVol C' s ≤ logVol C t + (2 * log h + (logVol C u - logVol C t) / (κ + 1))
  size : ∀ M : ℚ, (∀ j, gram C j j ≤ M) → ∀ j, gram C' j j ≤ n * (2 ^ κ * M)

variable (hh : 1 ≤ h) (hC : (gram C).PosDef) (ha : κ + 1 + a ≤ n)
include hC ha

private theorem logVol_update {W : Matrix (Fin (κ + 1)) (Fin (κ + 1)) ℤ} (hW : IsUnit W.det) (j : ℕ) (hj : j ≤ n)
    (out : j ≤ a ∨ κ + 1 + a ≤ j) : logVol (update C a W) j = logVol C j := by
  rw [logVol, vol_update_of_notMem hC ha hW hj out, logVol]

private theorem gsSq_block_le {M : ℚ} (hM : ∀ j, gram C j j ≤ M) (i) : gsSq (block (gram C) a (κ + 1)) i ≤ M :=
  (gsSq_block hC ha i).trans_le (gs_le_of_diag_le hC hM (by omega))

include hh

/-- The first member of the new block is at most as long as the answer. -/
theorem calls_svpReduce : Calls h (svpReduce line κ a C) 1 (Step h κ a (a + 1) a (a + (κ + 1)) C) := by
  refine .step_bind ((Spends.call (posDef_colGram_blockVec hC ha)).bind (r' := 0) fun v o => .step_bind (.step_bind ?_))
  have hz := short_icoords hh (posDef_colGram_blockVec hC ha) o
  change Costs _ _ _ _ (insertText _ (icoords _ v) >>= _) _ _
  rw [colGram_blockVec hC ha, ← gram] at hz ⊢
  generalize icoords _ v = z at hz ⊢
  have hP := posDef_block hC a (κ + 1)
  have inserted : (insertText (block (gram C) a (κ + 1)) z).Sure (hsvpAns m (κ + 1) h) fun W =>
      ∀ M, (∀ j, gram C j j ≤ M) → Shortened (block (gram C) a (κ + 1)) z M W :=
    fun W out M hM => sure_insertText hP hz.ne (gsSq_block_le hC ha hM) W out
  refine inserted.spends.first fun W shortened => (sure_updateText.spends (r := 0)).imp ?_
  rintro _ rfl
  obtain ⟨unit, first, -⟩ := shortened _ (RatLat.diag_le_two_pow _)
  have pos := (same_update ha unit).posDef hC
  refine ⟨same_update ha unit, logVol_update hC ha unit, ?_, fun M hM => ?_⟩
  · have first_le : gs (gram (update C a W)) a ≤ quadZ (block (gram C) a (κ + 1)) z :=
      (gs_update hC ha unit 0).trans_le first
    rw [logVol_succ pos, logVol_update hC ha unit a (by omega) (.inl le_rfl), ← log_det_block hC ha]
    gcongr
    exact hz.log_le hh hP (gs_pos pos a) first_le
  · have M_pos : 0 < M := (gsSq_pos hP 0).trans_le (gsSq_block_le hC ha hM 0)
    have le_scaled : M ≤ 2 ^ κ * M := le_mul_of_one_le_left M_pos.le (one_le_pow₀ one_le_two)
    exact diag_update_le hC ha unit (fun j hj => (gs_le_of_diag_le hC hM hj).trans le_scaled) fun i =>
      ((shortened M hM).low i).trans le_scaled

/-- The last member of the dual basis of the new block is at most as long as the answer. -/
theorem calls_dsvpReduce : Calls h (dsvpReduce line κ a C) 1 (Step h κ a (a + κ) (a + (κ + 1)) a C) := by
  have primal := posDef_colGram_blockVec hC ha
  refine .step_bind (.step_bind (.step_bind ((Spends.call (posDef_colGram_dualOf primal)).bind (r' := 0) fun v o =>
    .step_bind ?_)))
  have hz := short_icoords hh (posDef_colGram_dualOf primal) o
  rw [colGram_dualOf primal, icoords_dualOf primal] at hz
  generalize Rat.num ∘ (_ *ᵥ v) = z at hz ⊢
  rw [colGram_blockVec hC ha, ← gram] at hz ⊢
  have hP := posDef_block hC a (κ + 1)
  refine (sure_dualInsertText hP (comp_rev_ne_zero hz.ne)).spends.first fun W ⟨unit, last, lll⟩ =>
    (sure_updateText.spends (r := 0)).imp ?_
  rintro _ rfl
  rw [Slide.quadZ_rev] at last
  have pos := (same_update ha unit).posDef hC
  refine ⟨same_update ha unit, logVol_update hC ha unit, ?_, fun M hM => ?_⟩
  · have inv_last_le : (gs (gram (update C a W)) (a + κ))⁻¹ ≤ quadZ (block (gram C) a (κ + 1))⁻¹ z :=
      (congrArg _ (gs_update hC ha unit (.last κ))).trans_le last
    have log_last := hz.log_le hh hP.inv (inv_pos.2 (gs_pos pos _)) inv_last_le
    rw [det_nonsing_inv, Ring.inverse_eq_inv', Rat.cast_inv, Rat.cast_inv, log_inv, log_inv, log_det_block hC ha,
      neg_sub] at log_last
    have whole := logVol_update hC ha unit (a + (κ + 1)) (by omega) (.inr (by omega))
    rw [← add_assoc, logVol_succ pos, add_assoc] at whole
    linarith
  · have M_pos : 0 < M := (gsSq_pos hP 0).trans_le (gsSq_block_le hC ha hM 0)
    have le_scaled : M ≤ 2 ^ κ * M := le_mul_of_one_le_left M_pos.le (one_le_pow₀ one_le_two)
    exact diag_update_le hC ha unit (fun j hj => (gs_le_of_diag_le hC hM hj).trans le_scaled)
      (gsSq_block_le_of_isLLL hP unit lll (gsSq_block_le hC ha hM))

end

/-! ## The growth of the norms, the queries and the number of calls -/

section
variable {t : ℕ} {B C : Matrix (Fin m) (Fin n) ℤ}

/-- The norms have grown as in at most `t` reductions of a block. -/
private structure Grown (κ : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (t : ℕ) (C : Matrix (Fin m) (Fin n) ℤ) : Prop where
  same : Same B C
  diag_le : ∀ j, gram C j j ≤ (n * 2 ^ κ) ^ t * (gram B).trace

private theorem Grown.zero (hB : (gram B).PosDef) : Grown κ B 0 B where
  same := .refl
  diag_le j := by simpa [trace] using single_le_sum (fun i _ => (hB.diag_pos (i := i)).le) (mem_univ j)

private theorem Grown.of_step {next near far : ℕ} {C' : Matrix (Fin m) (Fin n) ℤ} (H : Grown κ B t C)
    (S : Step h κ a next near far C C') : Grown κ B (t + 1) C' where
  same := H.same.trans S.same
  diag_le j := (S.size _ H.diag_le j).trans_eq (by ring)

/-- The part `f` of the algorithm makes at most `c` calls and lets the norms grow as `c` reductions do. -/
private def Part (h : ℝ) (c : ℕ)
    (f : Matrix (Fin m) (Fin n) ℤ → Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ)) : Prop :=
  ∀ ⦃B t C⦄, (gram B).PosDef → Grown κ B t C → Calls h (f C) c (Grown κ B (t + c))

variable {c c' : ℕ}

private theorem Part.bind {f g : Matrix (Fin m) (Fin n) ℤ → Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ)}
    (H : Part h c f) (H' : Part h c' g) : Part h (c + c') fun C => (f C).bind g :=
  fun _ t _ hB grown => (H hB grown).bind fun _ grown' => add_assoc t c c' ▸ H' hB grown'

private theorem Part.forEach {L : List ℕ}
    {f : ℕ → Matrix (Fin m) (Fin n) ℤ → Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ)}
    (H : ∀ x ∈ L, Part h c (f x)) : Part h (L.length * c) fun C => forEach L C f := by
  intro B t C hB grown
  refine .forEach (r := c) (fun u => Grown κ B (t + u.length * c)) (by simpa using grown)
    fun u x v D split grown' => ?_
  simpa [add_mul, add_assoc] using H x (by simp [split]) hB grown'

private theorem Part.posDef {f : Matrix (Fin m) (Fin n) ℤ → Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ)}
    (H : Part h c f) (hC : (gram C).PosDef) {D} (o : (f C).Out (hsvpAns m _ h) D) : (gram D).PosDef :=
  ((H hC (.zero hC)).sure D o).same.posDef hC

variable (hh : 1 ≤ h)
include hh

private theorem part_svpReduce (ha : κ + 1 + a ≤ n) : Part h 1 (svpReduce (m := m) (n := n) line κ a) :=
  fun _ _ _ hB grown => (calls_svpReduce hh (grown.same.posDef hB) ha).imp fun _ => grown.of_step

private theorem part_dsvpReduce (ha : κ + 1 + a ≤ n) : Part h 1 (dsvpReduce (m := m) (n := n) line κ a) :=
  fun _ _ _ hB grown => (calls_dsvpReduce hh (grown.same.posDef hB) ha).imp fun _ => grown.of_step

private theorem part_forward : Part h (n - (κ + 1)) fun C : Matrix (Fin m) (Fin n) ℤ =>
    forEach (List.range (n - (κ + 1))) C (svpReduce 3 κ) := by
  have fits (x) (hx : x ∈ List.range (n - (κ + 1))) : κ + 1 + x ≤ n := by grind
  simpa using Part.forEach fun x hx => part_svpReduce (m := m) hh (fits x hx)

private theorem part_tour (hn : κ + 1 ≤ n) : Part h (2 * n - 2 * (κ + 1) + 1) (tour (m := m) (n := n) κ) := by
  have fits (x) (hx : x ∈ (List.range (n - κ)).reverse) : κ + 1 + x ≤ n := by grind
  have backward := Part.forEach fun x hx => part_dsvpReduce (m := m) (line := 6) hh (fits x hx)
  rw [show 2 * n - 2 * (κ + 1) + 1 = n - (κ + 1) + (n - κ) by omega]
  exact (part_forward hh).bind (by simpa using backward)

private theorem part_tourAt (hn : κ + 1 ≤ n) (N t : ℕ) :
    Part h (2 * n - 2 * (κ + 1) + 1) (tourAt (m := m) (n := n) κ N t) :=
  fun _ _ _ hB grown => .step_bind (part_tour hh hn hB grown)

private theorem part_tours (hn : κ + 1 ≤ n) (N : ℕ) : Part h (N * (2 * n - 2 * (κ + 1) + 1))
    fun B : Matrix (Fin m) (Fin n) ℤ => forEach (List.range N) B (tourAt κ N) := by
  simpa using Part.forEach (L := List.range N) fun t _ => part_tourAt (m := m) hh hn N t

/-- [ALNS20, Theorem 2.3]: at most `N (2n - 2k + 1) + 1` calls, all on bases of lattices of rank `k`. -/
theorem calls_dbkz (hn : κ + 1 ≤ n) (N : ℕ) (hB : (gram B).PosDef) :
    Calls h (dbkz κ N B) (N * (2 * n - 2 * (κ + 1) + 1) + 1) (Same B) :=
  ((part_tours hh hn N).bind (part_svpReduce (a := 0) hh hn) hB (.zero hB)).imp fun _ => Grown.same

theorem asks_dbkz (hn : κ + 1 ≤ n) (N : ℕ) (hB : HasIndependentColumns (B.map (↑) : RatMatrix m n)) :
    (dbkz κ N B).Asks (hsvpAns m _ h) HasIndependentColumns :=
  (calls_dbkz hh hn N hB.posDef).asks.mono fun _ => isBasis_iff_posDef.2

end

/-! ## The running time -/

variable {Γ : Ctx} {m n a κ y N : Γ.ι → ℕ} {h : Γ.ι → ℝ} {B C : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} {pace : Pace}

/-- The dimension `m`, the rank `n` and an exponent `y` with `1 ≤ h ≤ 2^y` are given in unary, and the block
size is at most `n`. -/
private structure Given (Γ : Ctx) (m n κ y : Γ.ι → ℕ) (h : Γ.ι → ℝ) : Prop where
  dimension : PolyU Γ m
  rank : PolyU Γ n
  blockSize : PolyU Γ κ
  exponent : PolyU Γ y
  one_le : ∀ i, 1 ≤ h i
  le : ∀ i, h i ≤ 2 ^ y i
  lt : ∀ i, κ i < n i

local_rules [weaken] Given

variable {Q : ∀ i, RatMatrix (m i) (κ i + 1)}

/-- The coordinates of the answers are small. -/
private theorem small_icoords (H : Given Γ m n κ y h) (hQ : Poly Γ Q)
    (pos : ∀ i, (colGram (Q i)).PosDef) (low : Known (Low.of_poly hQ) := by poly) :
    Small Γ (fun i => Fin (κ i + 1) → ℤ) fun i z =>
      ∃ v, hsvpAns (m i) (κ i + 1) (h i) (Q i) v ∧ z = icoords (Q i) v := by
  have dimension := H.dimension
  have gram := poly_colGram (.fin H.blockSize.un_succ) hQ
  refine (Small.shortInt H.blockSize.un_succ.bd (.inv_of_poly gram) pos
    (.mul (.two_pow ((PBd.const 2).mul H.exponent.bd)) (.two_pow gram.leafCount))).mono ?_
  rintro i _ ⟨v, o, rfl⟩
  exact (short_icoords (H.one_le i) (pos i) o).quadZ_le (pos i) (zero_le_one.trans (H.one_le i)) (H.le i) fun j =>
    (gsSq_le_diag (pos i) j).trans (RatLat.diag_le_two_pow _ j)

/-- The answers are small. -/
private theorem small_answer (H : Given Γ m n κ y h) (hQ : Poly Γ Q)
    (pos : ∀ i, (colGram (Q i)).PosDef) (low : Known (Low.of_poly hQ) := by poly) :
    Small Γ (fun i => RatVector (m i)) fun i => hsvpAns (m i) (κ i + 1) (h i) (Q i) := by
  have dimension := H.dimension
  exact ((small_icoords H hQ pos).image (f := fun i z => Q i *ᵥ ratV z) (by poly)).mono fun i v o =>
    ⟨_, ⟨v, o, rfl⟩, ((isBasis_iff_posDef.2 (pos i)).mulVec_icoords o.1).symm⟩

private theorem feas_svpReduce (H : Given Γ m n κ y h) (hC : Poly Γ C) (ha : Poly Γ a)
    (pos : ∀ i, (gram (C i)).PosDef) (fits : ∀ i, κ i + 1 + a i ≤ n i) :
    Feas Γ (fun i => hsvpAns (m i) _ (h i)) fun i => svpReduce line (κ i) (a i) (C i) := by
  have places := PolyEnum.fin H.blockSize.un_succ
  have dimension := H.dimension
  have rank := H.rank
  have start : PolyU Γ a := .of_le ha rank fun i => (Nat.le_add_left ..).trans (fits i)
  have pos' (i) : (colGram (blockVec (ratM (C i)) (a i) (κ i + 1))).PosDef :=
    posDef_colGram_blockVec (pos i) (fits i)
  unfold svpReduce
  keep asked := poly_blockVec rank hC.matrix_intCast start H.blockSize.un_succ
  refine .bind (.ask asked (small_answer H asked pos')) ?_
  enter v hv answer
  keep hP := poly_colGram places asked
  keep hz := ((Poly.mulVec (.const 1) hP.matrix_inv (.mulVec (.const 1) (.transpose places asked) hv)).fun_map
    (φ := fun _ => Rat.num) Poly.var.rat_num).resize_small (small_icoords H asked pos') fun i => ⟨_, answer i, rfl⟩
  have ne i := (short_icoords (H.one_le i) (pos' i) (answer i)).ne
  refine .bind (feas_insertText (by poly) hP pos' hz ne) ?_
  exact feas_updateText (by poly) (by poly) (by poly) (by poly) .var (fun _ => pos _) fun p => ⟨fits _,
    (sure_insertText (pos' _) (ne _) (gsSq_le_two_pow (pos' _)) _ p.2.2).unit⟩

private theorem feas_dsvpReduce (H : Given Γ m n κ y h) (hC : Poly Γ C) (ha : Poly Γ a)
    (pos : ∀ i, (gram (C i)).PosDef) (fits : ∀ i, κ i + 1 + a i ≤ n i) :
    Feas Γ (fun i => hsvpAns (m i) _ (h i)) fun i => dsvpReduce line (κ i) (a i) (C i) := by
  have places := PolyEnum.fin H.blockSize.un_succ
  have dimension := H.dimension
  have rank := H.rank
  have start : PolyU Γ a := .of_le ha rank fun i => (Nat.le_add_left ..).trans (fits i)
  have primal (i) : (colGram (blockVec (ratM (C i)) (a i) (κ i + 1))).PosDef :=
    posDef_colGram_blockVec (pos i) (fits i)
  have dual i := posDef_colGram_dualOf (primal i)
  unfold dsvpReduce
  keep formed := poly_blockVec rank hC.matrix_intCast start H.blockSize.un_succ
  keep hP := poly_colGram places formed
  keep asked := Poly.matrix_mul (.const 1) places formed hP.matrix_inv
  refine .bind (.ask asked (small_answer H asked dual)) ?_
  enter v hv answer
  have products := (Poly.mulVec (.const 1) (.transpose places formed) hv).fun_map (φ := fun _ => Rat.num)
    Poly.var.rat_num
  keep hz := Poly.comp_rev H.blockSize.un_succ (products.resize_small (small_icoords H asked dual)
    fun i => ⟨_, answer i, (icoords_dualOf (primal i)).symm⟩)
  have ne i := comp_rev_ne_zero (icoords_dualOf (primal i) ▸ (short_icoords (H.one_le i) (dual i) (answer i)).ne)
  refine .bind (feas_dualInsertText (by poly) hP primal hz ne) ?_
  exact feas_updateText (by poly) (by poly) (by poly) (by poly) .var (fun _ => pos _) fun p => ⟨fits _,
    (sure_dualInsertText (primal _) (ne _) _ p.2.2).unit⟩

private theorem small_grown {t : Γ.ι → ℕ} (H : Given Γ m n κ y h) (ht : PolyU Γ t) (hB : Poly Γ B)
    (pos : ∀ i, (gram (B i)).PosDef) : Small Γ _ fun i C => ∃ s ≤ t i, Grown (κ i) (B i) s C := by
  refine (Small.shortCols (.fin H.dimension) (.fin H.rank) (r := fun i => (n i * 2 ^ κ i) ^ t i * (gram (B i)).trace)
    (by poly)).mono ?_
  rintro i C ⟨s, hs, grown⟩ j
  have factor : (1 : ℚ) ≤ n i * 2 ^ κ i :=
    one_le_mul_of_one_le_of_one_le (mod_cast (H.lt i).pos) (one_le_pow₀ one_le_two)
  have trace_nonneg : 0 ≤ (gram (B i)).trace := (pos i).posSemidef.trace_nonneg
  exact (grown.diag_le j).trans (by gcongr)

/-- A loop whose rounds are parts of the algorithm. -/
private theorem feas_forEach {L : Γ.ι → List ℕ} {c : Γ.ι → ℕ}
    {f : ∀ i, ℕ → Matrix (Fin (m i)) (Fin (n i)) ℤ → Alg (hsvpSig (m i) (κ i + 1)) (Matrix (Fin (m i)) (Fin (n i)) ℤ)}
    (H : Given Γ m n κ y h) (hL : Poly Γ L) (hc : PolyU Γ c) (hC : Poly Γ C) (pos : ∀ i, (gram (C i)).PosDef)
    (part : ∀ i, ∀ x ∈ L i, Part (h i) (c i) (f i x))
    (hf : Feas (Γ.ext (fun i => ℕ × Matrix (Fin (m i)) (Fin (n i)) ℤ) fun i p => p.1 ∈ L i ∧ (gram p.2).PosDef)
      (fun p => hsvpAns (m p.1) _ (h p.1)) fun p => f p.1 p.2.1.1 p.2.1.2) :
    Feas Γ (fun i => hsvpAns (m i) _ (h i)) fun i => forEach (L i) (C i) (f i) := by
  refine .forEach (fun i u => Grown (κ i) (C i) (u.length * c i)) (fun i => ?_) (fun i u x v D split grown => ?_)
    ?_ hL hC (hf.le (Ctx.Le.refl.ext.cut .var ?_))
  · simpa using Grown.zero (pos i)
  · simpa [add_mul] using (part i x (by simp [split]) (pos i) grown).sure
  · refine (small_grown (t := fun i => (L i).length * c i) H (by poly) hC pos).mono fun i D ⟨u, v, split, grown⟩ => ?_
    exact ⟨_, Nat.mul_le_mul_right _ (by simp [split]), grown⟩
  · rintro ⟨i, p, u, v, split, grown⟩
    exact ⟨by simp [split], grown.same.posDef (pos i)⟩

private theorem feas_tour (H : Given Γ m n κ y h) (hC : Poly Γ C) (pos : ∀ i, (gram (C i)).PosDef) :
    Feas Γ (fun i => hsvpAns (m i) _ (h i)) fun i => tour (κ i) (C i) := by
  have forward (i x) (hx : x ∈ List.range (n i - (κ i + 1))) : κ i + 1 + x ≤ n i := by grind
  have backward (i x) (hx : x ∈ (List.range (n i - κ i)).reverse) : κ i + 1 + x ≤ n i := by grind
  have middle_pos i D o := (part_forward (κ := κ i) (H.one_le i)).posDef (D := D) (pos i) o
  refine .bind
    (feas_forEach H (by poly) (by poly) hC pos (fun i x hx => part_svpReduce (H.one_le i) (forward i x hx)) ?_)
    (feas_forEach H.weaken (by poly) (by poly) .var (fun p => middle_pos _ _ p.2.2)
      (fun p x hx => part_dsvpReduce (H.one_le _) (backward _ x hx)) ?_)
  · exact feas_svpReduce H.weaken (by poly) (by poly) (fun ⟨_, _, _, pos⟩ => pos) fun ⟨_, _, mem, _⟩ => forward _ _ mem
  · exact feas_dsvpReduce H.weaken⁺ (by poly) (by poly) (fun ⟨_, _, _, pos⟩ => pos) fun ⟨_, _, mem, _⟩ =>
      backward _ _ mem

/-- [ALNS20, Theorem 2.3], [ALS21, Theorem 2.23], the time: polynomial (excluding the calls) for `1 ≤ h ≤ 2^y`. -/
theorem brisk_dbkz (hh : ∀ i, 1 ≤ h i) (hy : PolyU Γ y) (le : ∀ i, h i ≤ 2 ^ y i) (hn : PolyU Γ n) (hκ : Poly Γ κ)
    (hN : PolyU Γ N) (hB : Poly Γ B) (hp : ∀ i, (gram (B i)).PosDef) (ok : ∀ i, κ i < n i) :
    Brisk Γ (fun i => hsvpAns (m i) _ (h i)) fun i => dbkz (κ i) (N i) (B i) := by
  have dimension : Poly Γ fun i => UnaryNumber.mk (m i) := hB.enum_of_matrix.un
  have rank : Poly Γ fun i => UnaryNumber.mk (n i) := hn
  have blockSize : Poly Γ fun i => UnaryNumber.mk (κ i) := PolyU.of_le hκ hn fun i => (ok i).le
  have tours : Poly Γ fun i => UnaryNumber.mk (N i) := hN
  replace hN : PolyU Γ N := tours
  have H : Given Γ m n κ y h := ⟨dimension, rank, blockSize, hy, hh, le, ok⟩
  clear hn hκ
  have last_pos i D o := (part_tours (hh i) (ok i) (N i)).posDef (D := D) (hp i) o
  have grown i :=
    ((part_tours (hh i) (ok i) (N i)).bind (part_svpReduce (a := 0) (line := 9) (hh i) (ok i)) (hp i)
    (.zero (hp i))).sure
  refine .resize_sure ?_ (small_grown (t := fun i => 0 + (N i * (2 * n i - 2 * (κ i + 1) + 1) + 1)) H (by poly) hB hp)
    fun i C o => ⟨_, le_rfl, grown i C o⟩
  refine .bind (feas_forEach H (by poly) (by poly) hB hp (fun i t _ => part_tourAt (hh i) (ok i) (N i) t) ?_) ?_
  · poly [feas_tour, tourAt]
  · poly [feas_svpReduce]

private theorem polyA_enough_of {ε : Γ.ι → ℚ} (hn : PolyU Γ n) (hκ : Poly Γ κ) (norm : Poly Γ fun i => normSq (B i))
    (hε : Poly Γ ε) (hp : ∀ i, (gram (B i)).PosDef) (rank : ∀ i, 1 ≤ n i) (size : ∀ i, 1 ≤ κ i) (pos : ∀ i, 0 < ε i) :
    (PolyA Γ fun i => app (enough (κ i) (B i) (ε i))) ∧ PBd Γ fun i => ⌈enough (κ i) (B i) (ε i)⌉₊ := by
  have norm_pos (i) : 0 < normSq (B i) := mod_cast (hp i).diag_pos.trans_le (gram_le_normSq _ ⟨0, rank i⟩)
  have one_le_root (i) : 1 ≤ √(normSq (B i)) := one_le_sqrt.2 (mod_cast norm_pos i)
  have one_le_log (i) : 1 ≤ logb 2 (5 * √(normSq (B i))) := one_le_logb (by linarith [one_le_root i])
  have one_le_sq (i) : (1 : ℝ) ≤ κ i ^ 2 := one_le_pow₀ (mod_cast size i)
  have no_growth (i) : (κ i ^ 2 : ℝ) = 0 ∨ 1 ≤ |(κ i ^ 2 : ℝ)| := .inr ((one_le_sq i).trans (le_abs_self _))
  let f i := 2 * n i ^ 2 / κ i ^ 2 * logb 2 (n i * logb 2 (5 * √(normSq (B i))) / ε i)
  suffices PolyA Γ (fun i => app (f i)) ∧ PBd Γ fun i => ⌈f i⌉₊ from this
  constructor
  all_goals poly
  all_goals
    intro i
    num [one_le_root i, one_le_log i, one_le_sq i, rank i, pos i]

/-- The number `‖B‖²` is formed once. -/
theorem polyA_enough {ε : Γ.ι → ℚ} (hn : PolyU Γ n) (hκ : Poly Γ κ) (hB : Poly Γ B) (hε : Poly Γ ε)
    (hp : ∀ i, (gram (B i)).PosDef) (rank : ∀ i, 1 ≤ n i) (size : ∀ i, 1 ≤ κ i) (pos : ∀ i, 0 < ε i) :
    (PolyA Γ fun i => app (enough (κ i) (B i) (ε i))) ∧ PBd Γ fun i => ⌈enough (κ i) (B i) (ε i)⌉₊ := by
  have norm : Poly Γ fun i => normSq (B i) := by
    have products : Poly Γ fun i => (B i)ᵀ * B i := by poly
    poly [normSq]
  refine ⟨Poly.share norm.weaken fun held => ?_, (polyA_enough_of hn hκ norm hε hp rank size pos).2⟩
  exact (polyA_enough_of hn.weaken⁺ hκ.weaken⁺ held hε.weaken⁺ (fun _ => hp _) (fun _ => rank _) (fun _ => size _)
    fun _ => pos _).1.at (Poly.un_n Poly.var.weaken)

theorem polyU_tours {ε : Γ.ι → ℚ} (hn : PolyU Γ n) (hκ : Poly Γ κ) (hB : Poly Γ B) (hε : Poly Γ ε)
    (hp : ∀ i, (gram (B i)).PosDef) (rank : ∀ i, 1 ≤ n i) (size : ∀ i, 1 ≤ κ i) (pos : ∀ i, 0 < ε i) :
    PolyU Γ fun i => tours (κ i) (B i) (ε i) :=
  have real := polyA_enough hn hκ hB hε hp rank size pos
  .of_bd ((real.1.at (.un_const 1)).rat_add (.const _)).rat_natCeil ((real.2.add (.const 1)).of_le fun _ => tours_le ..)

end QL.DBKZ
