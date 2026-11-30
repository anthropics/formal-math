/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Grover
public import QL.Quantum.Built.Prepare.KleinAmp
import QL.Quantum.Stages.Rules.Forms
import QL.Quantum.Uniform.Staged.Hadamard
import QL.Data.Matrix.Det
import QL.LinAlg.Matrix.Denominator
import QL.Num.Logs.Basic
import QL.Lattice.Reduce.LLL.Size
public import QL.Ket.Distance.Gap
public import QL.LinAlg.Gram.Definite
import QL.Num.ZMod.Basic

/-! # Gaussian states (P01 Lemma A.11)

The coordinates are held modulo `2^w`. The parameters are `m`, `a²`, `ε` and a bound `K` for the exponents `kᵢ` and the
logarithms of the Gram-Schmidt coefficients; the input is the Gram matrix `G` and `s²`. -/

public section

namespace QL

open Crypto Quantum Matrix Ket Real
open scoped Kronecker

/-! ## One coordinate, for a window of `2 n₀` integers with the weights `ω` (A.11 and Appendix E) -/

namespace Klein

variable {m K w d : ℕ} (n₀ q : ℕ) (ω : ℚ → ℚ) (aSq : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (i : Fin m)

/-- `cᵢ'`, from the coordinates prepared before and `uᵢ`. -/
@[expose] def center (z : Fin m → ZMod (2 ^ w)) (u : ℤ) : ℚ := offset (exponent aSq G sSq i) (shift (gsMu G · i) z) u

/-- `cᵢ'`, from the registers before the replacement. -/
abbrev current (x : Regs m K w d) : ℚ := center aSq G sSq i x.1 (Bits.val x.2.1)

/-- The operator `W cᵢ'` on the register of `yᵢ` and further qubits, controlled by the registers of `z` and `uᵢ`. -/
@[expose] noncomputable def steered {N : Type} (W : ℚ → Matrix (Bits d × N) (Bits d × N) ℂ) :
    Matrix (Regs m K w d × N) (Regs m K w d × N) ℂ :=
  (Ket.ctl fun x : (Fin m → ZMod (2 ^ w)) × Bits K => W (center aSq G sSq i x.1 (Bits.val x.2))).submatrix
    (fun x => ((x.1.1, x.1.2.1), x.1.2.2, x.2)) fun x => ((x.1.1, x.1.2.1), x.1.2.2, x.2)

/-- The uniform superposition of the `uᵢ ∈ [0, 2^kᵢ)`, by controlled Hadamard gates. -/
@[expose] noncomputable def uniform : Matrix (Regs m K w d) (Regs m K w d) ℂ :=
  1 ⊗ₖ ((piKron fun b : Fin K => if b < exponent aSq G sSq i then had else 1) ⊗ₖ 1)

/-- The state of `yᵢ` (Step 3): the angles are computed, and the rotations are carried out by the circuit of A.10
(b). -/
@[expose] noncomputable def window : Apx (Regs m K w d) (Regs m K w d) Spare :=
  (Apx.ctl fun x : (Fin m → ZMod (2 ^ w)) × Bits K => grover q d (kleinWeight ω n₀ (width aSq G sSq i)
    (center aSq G sSq i x.1 (Bits.val x.2)))).conj (Equiv.prodAssoc ..).symm

/-- The preparation of `uᵢ` and `yᵢ`. -/
@[expose] noncomputable def prepare : Apx (Regs m K w d) (Regs m K w d) Spare :=
  (window n₀ q ω aSq G sSq i).mul (.exact (uniform aSq G sSq i))

/-- The inverse of `write`. -/
@[expose] def unwrite (k : ℕ) (c' : ℚ) (x : Regs m K w d) : Regs m K w d :=
  (x.1 - Pi.single i (entry n₀ k c' x : ZMod _), x.2)

/-- `write`, then `erase`. -/
@[expose] noncomputable def place : Matrix (Regs m K w d) (Regs m K w d) ℂ :=
  funMatrix (fun x => erase n₀ i (exponent aSq G sSq i) (current aSq G sSq i x) x) *
    funMatrix fun x => write n₀ i (exponent aSq G sSq i) (current aSq G sSq i x) x

/-! ### The texts apply these operators -/

theorem mat_superpose :
    (superpose (m := m) (K := K) (w := w) (d := d) (exponent aSq G sSq i)).mat = uniform aSq G sSq i := by
  ext
  simp [superpose, uniform, Ket.ctl, piKron, one_apply, ← ite_and, and_comm]

end Klein

open Klein

variable {m : ℕ}

/-- `K` bounds the exponents `kᵢ`, and `2^K` the Gram-Schmidt coefficients. -/
structure KleinFits (aSq : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (K : ℕ) : Prop where
  exp : ∀ i, exponent aSq G sSq i ≤ K
  mu : ∀ j i, |gsMu G j i| ≤ 2 ^ K

namespace Klein

variable {K w d n₀ q : ℕ} {ω : ℚ → ℚ} {aSq sSq : ℚ} {G : Matrix (Fin m) (Fin m) ℚ}

/-- The center for the coordinate `i` does not depend on this coordinate. -/
theorem shift_sub_single {μ : Fin m → ℚ} {i : Fin m} (diagonal : μ i = 0) (z : Fin m → ZMod (2 ^ w))
    (v : ZMod (2 ^ w)) : shift μ (z - Pi.single i v) = shift μ z :=
  Finset.sum_congr rfl fun j _ => by obtain rfl | ne := eq_or_ne j i <;> simp [*]

theorem shift_add_single (i : Fin m) (z : Fin m → ZMod (2 ^ w)) (v : ZMod (2 ^ w)) :
    shift (gsMu G · i) (z + Pi.single i v) = shift (gsMu G · i) z := by
  rw [← shift_sub_single (μ := (gsMu G · i)) (gsMu_eq_zero G le_rfl) _ v, add_sub_cancel_right]

theorem center_add_single (i : Fin m) (z : Fin m → ZMod (2 ^ w)) (v : ZMod (2 ^ w)) :
    center aSq G sSq i (z + Pi.single i v) = center aSq G sSq i z := funext fun _ => by
  rw [center, shift_add_single, center]

section
variable {k : ℕ} (i : Fin m) (c' : ℚ) (x : Regs m K w d)

theorem unwrite_write : unwrite n₀ i k c' (write n₀ i k c' x) = x := by
  simp only [unwrite, write, entry, add_sub_cancel_right]

theorem write_unwrite : write n₀ i k c' (unwrite n₀ i k c' x) = x := by
  simp only [unwrite, write, entry, sub_add_cancel]

theorem erase_erase : erase n₀ i k c' (erase n₀ i k c' x) = x := by
  simp only [erase, low, add_assoc, Bits.add_eq_zero.2 rfl, add_zero]

theorem low_erase : low i k (erase n₀ i k c' x) = x.2.1 :=
  congrArg (·.2.1) (erase_erase (n₀ := n₀) i c' x)

private theorem step_injective : (fun x : Regs m K w d => erase n₀ i (exponent aSq G sSq i) (current aSq G sSq i x)
    (write n₀ i (exponent aSq G sSq i) (current aSq G sSq i x) x)).Injective := fun x y same => by
  have center : current aSq G sSq i x = current aSq G sSq i y := by
    have first := congrArg (shift (gsMu G · i) ·.1) same
    have second := congrArg (low i (exponent aSq G sSq i)) same
    simp only [low_erase] at second
    simp only [erase, write, shift_add_single] at first second
    rw [current, center, first, second, current, center]
  simp only [center] at same
  exact (Function.LeftInverse.injective (unwrite_write i _)) ((Function.LeftInverse.injective (erase_erase i _)) same)

private theorem place_eq : place (K := K) (w := w) (d := d) n₀ aSq G sSq i = funMatrix fun x =>
    erase n₀ i (exponent aSq G sSq i) (current aSq G sSq i x)
      (write n₀ i (exponent aSq G sSq i) (current aSq G sSq i x) x) := by
  simp only [place, funMatrix_mul, current, write, center_add_single]

/-- The text in the printed order applies the replacement after the preparation. -/
theorem mat_coordinate {N : Type} [Fintype N] [DecidableEq N] [Enc N]
    (states : ℚ → ℚ → Staged (Bits d × N) (Bits d × N)) :
    (coordinate (K := K) (w := w) n₀ aSq G sSq i states).mat = place n₀ aSq G sSq i ⊗ₖ 1 *
      (steered aSq G sSq i (fun c' => (states (width aSq G sSq i) c').mat) * uniform aSq G sSq i ⊗ₖ 1) := by
  let state := states (width aSq G sSq i)
  let k := exponent aSq G sSq i
  let U : Matrix (Regs m K w d × N) (Regs m K w d × N) ℂ := (place n₀ aSq G sSq i ⊗ₖ 1) *
    steered aSq G sSq i fun c' => (state c').mat
  have moved {a b} (ne : U b a ≠ 0) : shift (gsMu G · i) b.1.1 = shift (gsMu G · i) a.1.1 ∧ low i k b.1 = a.1.2.1 := by
    obtain ⟨⟨⟨z, u, y⟩, s⟩, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    have placed : b.1 = _ := by_contra fun e =>
      left_ne_zero_of_mul (left_ne_zero_of_mul term) (by rw [place_eq]; exact ite_eq_right e)
    obtain ⟨⟩ : (z, u) = (a.1.1, a.1.2.1) := by_contra fun e => right_ne_zero_of_mul term (ite_eq_right e)
    rw [placed, low_erase]
    exact ⟨shift_add_single .., rfl⟩
  have inner (a b) : (Staged.seq (.through (fun x => ((x.1.1, x.1.2.1), x.1.2.2, x.2))
      (.onSnd fun _ => state (current aSq G sSq i a.1)))
      (.onFst fun _ => replace n₀ i k (current aSq G sSq i a.1))).mat b a = U b a := by
    simp only [↓Staged.mat_seq_clean, Staged.mat_seq, Staged.mat_onFst_const, replace, Staged.mat_tidy,
      Staged.mat_writes, funMatrix_mul, Staged.mat_through, Staged.mat_onSnd]
    refine Finset.sum_congr rfl fun ⟨⟨z, u, y⟩, s⟩ _ => ?_
    by_cases same : (z, u) = (a.1.1, a.1.2.1)
    · cases same
      simp [place_eq, funMatrix_apply, steered, Ket.ctl, current, k]
    · simp [steered, Ket.ctl, same]
  have kept {a b : Regs m K w d × N} (ne : (uniform aSq G sSq i ⊗ₖ (1 : Matrix N N ℂ)) b a ≠ 0) :
      b.1.1 = a.1.1 := by
    by_contra differ
    simp [uniform, differ] at ne
  ext b a
  have body (b) : (Staged.seq (.onFst fun _ => superpose k) (.computing
      (fun x => offset k (shift (gsMu G · i) a.1.1) (Bits.val x.1.2.1))
      (fun x => offset k (shift (gsMu G · i) a.1.1) (Bits.val (low i k x.1))) fun c' => Staged.seq
        (.through (fun x => ((x.1.1, x.1.2.1), x.1.2.2, x.2)) (.onSnd fun _ => state c'))
        (.onFst fun _ => replace n₀ i k c'))).mat b a =
      (U * uniform aSq G sSq i ⊗ₖ (1 : Matrix N N ℂ) :) b a := by
    rw [Staged.mat_seq, Staged.mat_onFst_const, mat_superpose]
    refine Finset.sum_congr rfl fun x _ => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
    rw [← kept ne]
    exact (Staged.mat_computing (fun b ne => by rw [(moved (inner x b ▸ ne)).2]) b).trans (inner x b)
  rw [coordinate, numbers_eq, Staged.mat_given]
  refine (Staged.mat_computing (fun b ne => ?_) b).trans ((body b).trans (congrFun₂ (Matrix.mul_assoc ..) b a))
  obtain ⟨x, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((body b).symm.trans_ne ne)
  rw [(moved (left_ne_zero_of_mul term)).1, kept (right_ne_zero_of_mul term)]

/-- The list holds all weights that are not zero. -/
theorem _root_.QL.getD_kleinWeight (σ' c' : ℚ) :
    (((List.range (2 * n₀)).map (kleinWeight ω n₀ σ' c')).getD · 0) = kleinWeight ω n₀ σ' c' := by
  funext t
  by_cases h : t < 2 * n₀ <;> simp [kleinWeight, h]

theorem steered_spread :
    steered (K := K) (w := w) aSq G sSq i (fun c' => (spread (d := d) n₀ q ω (width aSq G sSq i) c').mat) =
      (window n₀ q ω aSq G sSq i).op := by
  simp only [spread, Staged.mat_given, getD_kleinWeight, ByBits.mat_qubitByQubit]
  rfl

end

theorem isUnitary_place (i : Fin m) : IsUnitary (place (K := K) (w := w) (d := d) n₀ aSq G sSq i) := by
  rw [place_eq]
  exact funMatrix_isometry (step_injective i)

theorem good_prepare (i : Fin m) : (prepare (K := K) (w := w) (d := d) n₀ q ω aSq G sSq i).Good (d * (16 / 2 ^ q)) :=
  (((Apx.Good.ctl (by positivity) fun _ => good_grover ..).conj _).mul (.exact (IsUnitary.one.kronecker
    ((isUnitary_piKron fun _ => by split; exacts [isUnitary_had, .one]).kronecker .one)))).mono (add_zero _).le

private theorem piKron_had_mulVec {k : ℕ} (hk : k ≤ K) : (piKron fun b : Fin K => if b < k then had else 1) *ᵥ ket 0 =
    fun u : Bits K => if u.val < 2 ^ k then ((√2 ^ k : ℝ) : ℂ)⁻¹ else 0 := by
  funext u
  have (b : Fin K) : (if b < k then had else 1) (u b) 0 = if b < k then (√2 : ℂ)⁻¹ else if u b = 0 then 1 else 0 := by
    split <;> simp [had, one_apply]
  simp only [mulVec_single_one, col_apply, piKron, of_apply, Bits.val_lt_iff, Pi.zero_apply, this]
  simp [Finset.prod_ite (p := fun b : Fin K => b < k), Fin.card_filter_val_lt, hk, Finset.prod_boole]

/-- The amplitude of `z = 2^k y + u`, where `y` is the `t`-th integer of the window. -/
private theorem kleinAmp₁_eq {ω : ℚ → ℚ} {n₀ k u t : ℕ} {σ c : ℚ} {z : ℤ} (hu : u < 2 ^ k)
    (hz : z = 2 ^ k * (t - n₀ + 1 - ⌊(c + (u : ℤ)) / 2 ^ k⌋) + u) :
    z % 2 ^ k = u ∧ z / 2 ^ k + ⌊(c + (u : ℤ)) / 2 ^ k⌋ + n₀ - 1 = t ∧ kleinAmp₁ ω n₀ k σ c z =
      √(kleinWeight ω n₀ (σ / 4 ^ k) ((c + (u : ℤ)) / 2 ^ k) t /
        ∑ t' ∈ Finset.range (2 * n₀), kleinWeight ω n₀ (σ / 4 ^ k) ((c + (u : ℤ)) / 2 ^ k) t' : ℚ) / √2 ^ k := by
  have h := (Int.ediv_emod_unique (a := z) (b := 2 ^ k) (by positivity)).2
    ⟨(add_comm ..).trans hz.symm, u.cast_nonneg, mod_cast hu⟩
  have ht : z / 2 ^ k + ⌊(c + (u : ℤ)) / 2 ^ k⌋ + n₀ - 1 = t := by rw [h.1]; ring
  exact ⟨h.2, ht, by simp only [kleinAmp₁, h.2, ht, Nat.cast_nonneg, ite_true, Int.toNat_natCast]⟩

/-- The registers are wide enough, and the weights on the window are positive. -/
structure Ready (K w d n₀ : ℕ) (ω : ℚ → ℚ) (aSq : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) : Prop where
  fits : KleinFits aSq G sSq K
  wide : kleinWidth m K n₀ ≤ w
  deep : 2 * n₀ ≤ 2 ^ d
  half_pos : 0 < n₀
  pos : ∀ i c, ∀ t < 2 * n₀, 0 < kleinWeight ω n₀ (width aSq G sSq i) c t

variable (h : Ready K w d n₀ ω aSq G sSq)
include h

theorem Ready.nonneg (i : Fin m) (c : ℚ) (t : ℕ) : 0 ≤ kleinWeight ω n₀ (width aSq G sSq i) c t :=
  if ht : t < 2 * n₀ then (h.pos i c t ht).le else (ite_eq_right ht).ge

theorem Ready.sum_pos (i : Fin m) (c : ℚ) : 0 < ∑ t ∈ Finset.range (2 * n₀), kleinWeight ω n₀ (width aSq G sSq i) c t :=
  Finset.sum_pos (fun t ht => h.pos i c t (Finset.mem_range.1 ht)) ⟨0, by simpa using h.half_pos⟩

private theorem Ready.prepare_mulVec (i : Fin m) (φ : (Fin m → ZMod (2 ^ w)) → ℂ) :
    (prepare n₀ q ω aSq G sSq i).ideal *ᵥ tensorOfTwo φ (ket 0) = fun x : Regs m K w d =>
      let k := exponent aSq G sSq i
      let v := kleinWeight ω n₀ (width aSq G sSq i) (center aSq G sSq i x.1 (Bits.val x.2.1))
      if Bits.val x.2.1 < 2 ^ k then
        φ x.1 * (√(v (Bits.val x.2.2) / ∑ t ∈ Finset.range (2 * n₀), v t : ℚ) / √2 ^ k : ℝ) else 0 := by
  funext ⟨z, u, t⟩
  have sum (c) : ∑ t ∈ Finset.range (2 ^ d), kleinWeight ω n₀ (width aSq G sSq i) c t =
      ∑ t ∈ Finset.range (2 * n₀), kleinWeight _ _ _ c t :=
    (Finset.sum_subset (Finset.range_mono h.deep) fun _ _ ht => ite_eq_right (by simpa using ht)).symm
  have := ideal_grover_mulVec (q := q) (h.nonneg i (center aSq G sSq i z (Bits.val u)))
    ((h.sum_pos ..).trans_eq (sum _).symm)
  simp only [prepare, Apx.mul, Apx.exact, ← mulVec_mulVec]
  rw [← Prod.mk_zero_zero, ket, ← tensorOfTwo_single, uniform, kronecker_mulVec_tensorOfTwo,
    kronecker_mulVec_tensorOfTwo, one_mulVec, one_mulVec, piKron_had_mulVec (h.fits.exp i)]
  simp only [window, Apx.conj, Apx.ctl, submatrix_mulVec_equiv, ctl_mulVec, Function.comp_apply, Equiv.symm_symm,
    Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, tensorOfTwo_apply, ← mul_assoc]
  rw [show ∀ c : ℂ, (fun b : Bits _ => c * ket 0 b) = c • ket 0 from fun _ => rfl, mulVec_smul, this, sum,
    Pi.smul_apply, smul_eq_mul]
  split <;> simp [div_eq_mul_inv, mul_assoc, mul_comm]

/-- The contents `uᵢ`, `yᵢ` that are computed from a coordinate in the support give this coordinate back. -/
private theorem Ready.eq_entry {i : Fin m} {c : ℚ} {v : ℤ} {k : ℕ} (hk : k = exponent aSq G sSq i)
    (ne : kleinAmp₁ ω n₀ k (sSq / gsSq G i) c v ≠ 0) {u : Bits K} {t : Bits d} (eu : u = .ofNat _ (v % 2 ^ k).toNat)
    (et : t = .ofNat _ (v / 2 ^ k + ⌊(c + (u.val : ℤ)) / 2 ^ k⌋ + n₀ - 1).toNat) :
    u.val < 2 ^ k ∧ v = 2 ^ k * (t.val - n₀ + 1 - ⌊(c + (u.val : ℤ)) / 2 ^ k⌋) + u.val := by
  obtain ⟨high_nonneg, high_lt⟩ := window_of_kleinAmp₁_ne_zero ne rfl
  have pos : (0 : ℤ) < 2 ^ k := by positivity
  have low_nonneg := Int.emod_nonneg v pos.ne'
  have low_lt := (Int.toNat_lt low_nonneg).2 ((Int.emod_lt_of_pos _ pos).trans_eq (Nat.cast_pow 2 _).symm)
  have low : u.val = (v % 2 ^ k).toNat := by
    rw [eu, Bits.val_ofNat, Nat.mod_eq_of_lt (low_lt.trans_le (Nat.pow_le_pow_right two_pos (hk ▸ h.fits.exp i)))]
  rw [et, low, Int.toNat_of_nonneg low_nonneg, Bits.val_ofNat, Nat.mod_eq_of_lt (high_lt.trans_le h.deep),
    Int.toNat_of_nonneg high_nonneg]
  exact ⟨low_lt, by linarith [Int.mul_ediv_add_emod v (2 ^ k)]⟩

/-- The coordinate `i` is prepared; between the two steps, the state is multiplied by a function `γ` of `cᵢ'`. -/
theorem Ready.place_mulVec (i : Fin m) {φ : (Fin m → ZMod (2 ^ w)) → ℂ}
    (hφ : ∀ z, φ z ≠ 0 → z i = 0 ∧ ∀ j, i < j → kleinFactor ω n₀ G sSq aSq (fun j => (z j).valMinAbs) j ≠ 0)
    (γ : ℚ → ℂ) :
    (place n₀ aSq G sSq i *ᵥ fun x : Regs m K w d =>
      ((prepare n₀ q ω aSq G sSq i).ideal *ᵥ tensorOfTwo φ (ket 0)) x * γ (center aSq G sSq i x.1 (Bits.val x.2.1))) =
      tensorOfTwo (fun z => φ (Function.update z i 0) * (kleinFactor ω n₀ G sSq aSq (fun j => (z j).valMinAbs) i *
        γ (center aSq G sSq i z ((z i).valMinAbs % 2 ^ exponent aSq G sSq i)))) (ket 0) := by
  funext y
  obtain ⟨⟨z, u, t⟩, rfl⟩ :=
    Finite.injective_iff_surjective.1 (step_injective (n₀ := n₀) (aSq := aSq) (G := G) (sSq := sSq) i) y
  simp only [place_eq, funMatrix_mulVec_apply (step_injective i), h.prepare_mulVec]
  simp only [erase, low, write, entry, current, tensorOfTwo_apply, center_add_single, Pi.single_apply, Prod.mk_eq_zero,
    Bits.add_eq_zero]
  generalize hV : 2 ^ exponent aSq G sSq i * (Bits.val t - n₀ + 1 - ⌊center aSq G sSq i z (Bits.val u)⌋) +
    (Bits.val u : ℤ) = V
  set z' := z + Pi.single i (V : ZMod (2 ^ w))
  have amp (hu) := kleinAmp₁_eq (ω := ω) (σ := sSq / gsSq G i) hu hV.symm
  have hc : kleinCenter G (fun j => (z' j).valMinAbs) i = kleinCenter G (fun j => (z j).valMinAbs) i :=
    kleinCenter_congr G fun j hj => by simp [z', hj.ne']
  rw [kleinFactor, hc]
  by_contra ne
  obtain ⟨hu, hζ⟩ : Bits.val u < 2 ^ exponent aSq G sSq i ∧ (z' i).valMinAbs = V := by
    by_contra H
    refine ne ((by_contra fun l => H ?_ : _ = (0 : ℂ)).trans (by_contra fun r => H ?_ : _ = (0 : ℂ)).symm)
    · obtain ⟨hu, l⟩ := ite_ne_right_iff.1 (left_ne_zero_of_mul l)
      obtain ⟨old, new⟩ := mul_ne_zero_iff.1 l
      have fits := ZMod.valMinAbs_intCast (two_mul_abs_lt_of_later h.fits.mu
        (fun j hj => abs_add_le_of_kleinAmp₁_ne_zero (h.fits.exp j) ((hφ z old).2 j hj))
        (abs_add_le_of_kleinAmp₁_ne_zero (h.fits.exp i) ((amp hu).2.2.trans_ne (Complex.ofReal_ne_zero.1 new)))) h.wide
      exact ⟨hu, by simpa [z', (hφ z old).1] using fits⟩
    · obtain ⟨r, erased⟩ := mul_ne_zero_iff.1 r
      obtain ⟨⟨eu, et⟩, -⟩ := ite_ne_right_iff.1 erased
      have new := Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul r))
      exact (h.eq_entry rfl new eu et).imp_right (·.trans hV)
  have hz : Function.update z' i 0 = z := by
    have : z i = 0 := by simpa [z'] using (ZMod.coe_valMinAbs (z' i)).symm.trans (congrArg _ hζ)
    rw [← this, Function.update_eq_iff]; exact ⟨rfl, fun j hj => by simp [z', hj]⟩
  obtain ⟨e₁, e₂, e₃⟩ := amp hu
  refine ne ?_
  rw [hζ, hz, e₁, ite_eq_left hu, ite_eq_left ⟨by simp, by rw [center, offset, e₂]; simp⟩, mul_one, mul_assoc]
  exact congrArg (fun x : ℝ => _ * ((x : ℂ) * _)) e₃.symm

/-! ### The support of the state that the circuit prepares, whatever the errors of the rotations -/

omit h

variable (n₀ G) in
/-- The coordinates from `i` on have been written and are close to their centers; the other registers are zero. -/
private structure Placed (i : ℕ) (x : Regs m K w d) : Prop where
  clean : x.2 = 0
  blank : ∀ j : Fin m, j < i → x.1 j = 0
  near : ∀ j : Fin m, i ≤ j → |(x.1 j).valMinAbs + shift (gsMu G · j) x.1| ≤ 2 ^ (K + 1 + n₀)

private theorem abs_entry_add_le {k t : ℕ} {u : ℤ} {c : ℚ} (hk : k ≤ K) (hn : 3 ≤ n₀) (ht : t < 4 * n₀) :
    |((2 ^ k * (t - n₀ + 1 - ⌊(c + u) / 2 ^ k⌋) + u : ℤ) : ℚ) + c| ≤ 2 ^ (K + 1 + n₀) := by
  have window : (3 * n₀ + 1 : ℚ) ≤ 2 * 2 ^ n₀ := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact_mod_cast (by have := l.lt_two_pow_self; rw [pow_add]; omega : 3 * (l + 3) + 1 ≤ 2 * 2 ^ (l + 3))
  have upper : (t + 1 : ℚ) ≤ 4 * n₀ := mod_cast ht
  calc _ = 2 ^ k * |t - n₀ + 1 + Int.fract ((c + u) / 2 ^ k)| := by
        rw [← abs_of_pos (a := (2 : ℚ) ^ k) (by positivity), ← abs_mul, abs_of_pos (a := (2 : ℚ) ^ k) (by positivity),
          Int.fract]
        congr 1
        push_cast
        field
    _ ≤ 2 ^ K * (2 * 2 ^ n₀) := by
        gcongr
        · exact one_le_two
        have := Int.fract_nonneg ((c + u) / 2 ^ k)
        have := Int.fract_lt_one ((c + u) / 2 ^ k)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    _ = _ := by ring

private theorem Placed.place (fits : KleinFits aSq G sSq K) (wide : kleinWidth m K n₀ ≤ w) (hn : 3 ≤ n₀)
    (deep : 2 ^ d ≤ 4 * n₀) {i : Fin m} {z : Fin m → ZMod (2 ^ w)}
    (placed : Placed n₀ G (i + 1) (K := K) (d := d) (z, 0)) {u : Bits K} (hu : u.val < 2 ^ exponent aSq G sSq i)
    (t : Bits d) : Placed n₀ G i (erase n₀ i (exponent aSq G sSq i) (current aSq G sSq i (z, u, t))
      (write n₀ i (exponent aSq G sSq i) (current aSq G sSq i (z, u, t)) (z, u, t))) := by
  simp only [erase, low, write, entry, current, center, offset]
  generalize hV : 2 ^ exponent aSq G sSq i * (Bits.val t - n₀ + 1 -
    ⌊(shift (gsMu G · i) z + (Bits.val u : ℤ)) / 2 ^ exponent aSq G sSq i⌋) + (Bits.val u : ℤ) = V
  have here : |V + shift (gsMu G · i) z| ≤ 2 ^ (K + 1 + n₀) :=
    hV ▸ abs_entry_add_le (fits.exp i) hn (t.val_lt.trans_le deep)
  have written : ((z + Pi.single i (V : ZMod (2 ^ w)) : Fin m → _) i).valMinAbs = V := by
    simpa [show z i = 0 from placed.blank i i.1.lt_succ_self] using
      ZMod.valMinAbs_intCast (two_mul_abs_lt_of_later fits.mu placed.near here) wide
  obtain ⟨low, high, -⟩ := kleinAmp₁_eq (ω := id) (σ := 0) hu hV.symm
  refine ⟨?_, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [written, low, high, Int.toNat_natCast, Bits.ofNat_val, Prod.mk_eq_zero, Bits.add_eq_zero, and_self]
  · simpa [(Fin.lt_def.2 hj).ne] using placed.blank j (hj.trans i.1.lt_succ_self)
  · dsimp only
    obtain same | hj := (show i ≤ j from hj).eq_or_lt
    · rwa [← same, written, shift_add_single]
    · have center : shift (gsMu G · j) (z + Pi.single i (V : ZMod (2 ^ w))) = shift (gsMu G · j) z :=
        kleinCenter_congr G fun l hl => by simp [(hj.trans hl).ne']
      simpa [center, hj.ne'] using placed.near j hj

private theorem Placed.coordinate (fits : KleinFits aSq G sSq K) (wide : kleinWidth m K n₀ ≤ w) (hn : 3 ≤ n₀)
    (deep : 2 ^ d ≤ 4 * n₀) {N : Type} [Fintype N] [DecidableEq N] [Enc N]
    {state : ℚ → ℚ → Staged (Bits d × N) (Bits d × N)} {i : Fin m} {a b : Regs m K w d × N}
    (placed : Placed n₀ G (i + 1) a.1) (ne : (coordinate n₀ aSq G sSq i state).mat b a ≠ 0) :
    Placed n₀ G i b.1 := by
  obtain ⟨⟨z, _⟩, s⟩ := a
  obtain rfl := placed.clean
  rw [mat_coordinate] at ne
  obtain ⟨⟨⟨z₁, u, t⟩, s₂⟩, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨⟨⟨z₀, u₀, t₀⟩, s₁⟩, -, term'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul term)
  obtain ⟨⟩ : (z₁, u) = (z₀, u₀) := by_contra fun e => left_ne_zero_of_mul term' (ite_eq_right e)
  obtain ⟨same, hadamards⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_mul (right_ne_zero_of_mul term'))
  obtain rfl : z₁ = z := by_contra fun e => same (one_apply_ne e)
  have hu : u.val < 2 ^ exponent aSq G sSq i := by_contra fun e => left_ne_zero_of_mul hadamards <| by
    simpa [e] using congrFun (piKron_had_mulVec (fits.exp i)) u
  have moved : b.1 = _ := by_contra fun e =>
    left_ne_zero_of_mul (left_ne_zero_of_mul term) (by rw [place_eq]; exact ite_eq_right e)
  exact moved ▸ placed.place fits wide hn deep hu t

end Klein

/-! ## Sizes -/

section
variable {β : ℕ} {G : Matrix (Fin m) (Fin m) ℚ} {sSq aSq η : ℚ}

private theorem diag_le (hβ : leafCount G ≤ β) (i : Fin m) : G i i ≤ 2 ^ β :=
  (le_two_pow_leafCount _).trans (pow_le_pow_right₀ one_le_two ((leafCount_entry_le G i i).trans hβ))

/-- `‖ẽᵢ‖²` is a quotient of two minors. -/
private theorem inv_gsSq_le (hG : G.PosDef) (hβ : leafCount G ≤ β) (i : Fin m) :
    (gsSq G i)⁻¹ ≤ 2 ^ (β * (2 * β + 1)) := by
  have d0 : (0 : ℚ) < G.den := mod_cast G.den_pos
  have hd' : (G.den : ℚ) ≤ 2 ^ β := mod_cast (den_le_two_pow G).trans (Nat.pow_le_pow_right two_pos hβ)
  have e := G.map_num
  generalize G.num = M, (G.den : ℚ) = d at d0 hd' e
  have hp := gsSq_pos hG
  have e' (k) : gsSq (M.map (Int.castRingHom ℚ)) k = d * gsSq G k := by rw [e, gsSq_smul d0.ne']
  have pos (k) : 0 < gsSq (M.map (Int.castRingHom ℚ)) k := e' k ▸ mul_pos d0 (hp k)
  have hi : i ≤ β :=
    (i.2.trans ((Enumeration.card_fin m).ge.trans_lt (card_lt_leafCount (δ := fun _ => Fin m → ℚ) G))).le.trans hβ
  have one_le := one_le_det_lead (e ▸ hG.smul d0) (k := i + 1) i.2
  rw [det_lead_succ fun k => (pos k).ne', det_lead fun k => (pos k).ne', e'] at one_le
  have minor : ∏ k : Fin i, gsSq (M.map (Int.castRingHom ℚ)) (k.castLE i.2.le) ≤ (2 ^ β * 2 ^ β) ^ (i : ℕ) := by
    simpa using Finset.prod_le_prod₀ (s := .univ) (g := fun _ : Fin i => (2 ^ β * 2 ^ β : ℚ)) (fun k _ => (pos _).le)
      fun k _ => (e' _).trans_le (mul_le_mul hd' ((gsSq_le_diag hG _).trans (diag_le hβ _))
        (hp _).le (by positivity))
  rw [inv_le_iff_one_le_mul₀ (hp i)]
  calc _ ≤ _ := one_le
    _ ≤ (2 ^ β * 2 ^ β) ^ β * (2 ^ β * gsSq G i) := by
      gcongr
      exact minor.trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
        (one_le_pow₀ one_le_two)) hi)
    _ = _ := by ring

theorem abs_gsMu_le (hG : G.PosDef) (hβ : leafCount G ≤ β) (j i : Fin m) : |gsMu G j i| ≤ 2 ^ (β * (β + 1)) := by
  rcases le_or_gt j i with h | h
  · simp [gsMu_eq_zero G h]
  refine abs_le.2 (abs_le_of_sq_le_sq' ?_ (by positivity))
  calc _ ≤ (gsSq G i)⁻¹ * G j j := (le_inv_mul_iff₀' (gsSq_pos hG i)).2 (gsMu_sq_mul_gsSq_le hG h)
    _ ≤ 2 ^ (β * (2 * β + 1)) * 2 ^ β :=
      mul_le_mul (inv_gsSq_le hG hβ i) (diag_le hβ j) hG.diag_pos.le (by positivity)
    _ = _ := by ring

/-- PAPER. P01 Lemma A.11, proof: `kᵢ` is at most `poly(β)`. -/
theorem kleinExp_le {m β : ℕ} {G : Matrix (Fin m) (Fin m) ℚ} {sSq aSq : ℚ} (hG : G.PosDef) (ha : 0 < aSq)
    (hβ : leafCount (G, sSq, aSq) ≤ β) (i : Fin m) :
    kleinExp (sSq / gsSq G i) aSq ≤ β * (β + 2) := by
  change leafCount G + (leafCount sSq + leafCount aSq) ≤ β at hβ
  have width_le : sSq ≤ 2 ^ β := (le_two_pow_leafCount _).trans (pow_le_pow_right₀ one_le_two (by omega))
  have inv_le : aSq⁻¹ ≤ 2 ^ β := inv_le_two_pow_of_leafCount ha (by omega)
  have length_ge := inv_gsSq_le hG (β := β) (by omega) i
  refine (Nat.log_mono_right (Nat.floor_le_of_le (n := 4 ^ (β * (β + 2))) ?_)).trans_eq (Nat.log_pow (by simp) _)
  calc sSq / gsSq G i / aSq = sSq * (gsSq G i)⁻¹ * aSq⁻¹ := by simp only [div_eq_mul_inv]
    _ ≤ 2 ^ β * 2 ^ (β * (2 * β + 1)) * 2 ^ β := by gcongr
    _ ≤ _ := by logs

/-- `η 2^(-5 (n₀ + 1)²)` is at most `η` times the weights on the window, as `e^π ≤ 32`. -/
theorem half_pow_le_mul_exp (hη : 0 < η) {n₀ : ℕ} {x : ℚ} (hx : x ≤ (n₀ + 1) ^ 2) :
    (2⁻¹ : ℝ) ^ ceilLog η⁻¹ * 2⁻¹ ^ (5 * (n₀ + 1) ^ 2) ≤ η * exp (-π * x) := by
  logs [half_pow_ceilLog_le hη]

/-- An absolute error `η 2^(-5 (n₀ + 1)²)` is a relative error `η`. -/
theorem kleinApprox_gaussQ (hη : 0 < η) (n₀ : ℕ) :
    KleinApprox (gaussQ (ceilLog η⁻¹ + 5 * (n₀ + 1) ^ 2)) η n₀ := fun x _ hx => by
  have h := abs_le.1 ((abs_gaussQ_sub_le _ x).trans ((pow_add ..).trans_le (half_pow_le_mul_exp hη hx)))
  constructor <;> linarith [h.1, h.2]

end

/-! ## The circuit of A.11 -/

namespace Klein

variable (aSq ε : ℚ) {K w : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ)

/-- The preparation of `zᵢ`. -/
@[expose] noncomputable def round (i : Fin m) :
    Apx (Regs m K w (depth m aSq ε)) (Regs m K w (depth m aSq ε)) Spare :=
  (Apx.exact (place (half m aSq ε) aSq G sSq i)).mul (prepare (half m aSq ε) (acc m aSq ε) (weight m aSq ε) aSq G sSq i)

/-- For `i = m, m - 1, …, 1`. -/
@[expose] noncomputable def rounds : Apx (Regs m K w (depth m aSq ε)) (Regs m K w (depth m aSq ε)) Spare :=
  .prod fun l => round aSq ε G sSq l.rev

end Klein

/-- The circuit of Lemma A.11. -/
@[expose] noncomputable def kleinOp (aSq ε : ℚ) (K w : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) :
    Matrix ((Fin m → ZMod (2 ^ w)) × KleinAnc m aSq ε K) ((Fin m → ZMod (2 ^ w)) × KleinAnc m aSq ε K) ℂ :=
  ((rounds aSq ε G sSq).inside 1).op

theorem mat_superposition (aSq ε : ℚ) (K w : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) :
    (superposition aSq ε K w G sSq).mat = kleinOp aSq ε K w G sSq := by
  simp only [superposition, Staged.mat_through, Staged.mat_rounds, mat_coordinate, steered_spread]
  rfl

variable {aSq ε sSq : ℚ} {G : Matrix (Fin m) (Fin m) ℚ} {K w β : ℕ}

theorem KleinData.fits (h : KleinData aSq ε G sSq) (hβ : leafCount (G, sSq, aSq) ≤ β) :
    KleinFits aSq G sSq (kleinBits β) :=
  ⟨fun i => (kleinExp_le h.pos h.a_pos hβ i).trans (Nat.mul_le_mul_left _ (by omega)), fun j i =>
    (abs_gsMu_le h.pos ((Nat.le_add_right ..).trans hβ) j i).trans
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ (by omega)))⟩

theorem KleinData.approx (h : KleinData aSq ε G sSq) : KleinApprox (weight m aSq ε) (eta m ε) (half m aSq ε) :=
  kleinApprox_gaussQ h.eta_mem.1 _

private theorem KleinData.ready (h : KleinData aSq ε G sSq) (hK : KleinFits aSq G sSq K) (hw : kleinReg m aSq ε K ≤ w) :
    Ready K w (depth m aSq ε) (half m aSq ε) (weight m aSq ε) aSq G sSq :=
  ⟨hK, hw, Nat.le_pow_clog one_lt_two _, Nat.succ_pos _,
    fun i c _ => h.approx.weight_pos h.eta_lt_one (h.one_le_width i) c⟩

/-- Proof of A.11, Step 3: the `m ⌈log (2 n₀)⌉` rotations have a total error of at most `ε / 2`. -/
theorem KleinData.good (h : KleinData aSq ε G sSq) : (rounds (K := K) (w := w) aSq ε G sSq).Good (ε / 2) := by
  refine (Apx.Good.prod (ε := depth m aSq ε * (16 / 2 ^ acc m aSq ε)) fun l =>
    ((Apx.Good.exact (isUnitary_place _)).mul (good_prepare _)).mono (zero_add _).le).mono ?_
  have ε_pos : (0 : ℝ) < ε := mod_cast h.ε_pos
  have choice : 32 * m * depth m aSq ε / ε ≤ 2 ^ acc m aSq ε := le_two_pow_ceilLog _
  have precision : (32 * m * depth m aSq ε / ε : ℝ) ≤ 2 ^ acc m aSq ε := mod_cast choice
  calc (m : ℝ) * (depth m aSq ε * (16 / 2 ^ acc m aSq ε))
      = 32 * m * depth m aSq ε / ε / 2 ^ acc m aSq ε * (ε / 2) := by field
    _ ≤ 1 * (ε / 2) := by gcongr; exact (div_le_one (by positivity)).2 precision
    _ = ε / 2 := one_mul _

/-- With exact rotations the circuit prepares the amplitudes of Step 2. -/
theorem KleinData.ideal_mulVec (h : KleinData aSq ε G sSq) (hK : KleinFits aSq G sSq K) (hw : kleinReg m aSq ε K ≤ w) :
    (rounds (K := K) (w := w) aSq ε G sSq).ideal *ᵥ ket 0 = funMatrix (·, 0) *ᵥ fun z : Fin m → ZMod (2 ^ w) =>
      (kleinAmp (weight m aSq ε) G sSq aSq ε (fun j => (z j).valMinAbs) : ℂ) := by
  simp only [kleinAmp, Complex.ofReal_prod]
  refine prodRev_mulVec_ket Fin.revPerm (·, 0) (V := fun i => (Klein.round aSq ε G sSq i).ideal)
    (fun z i j hj => congrArg _ (kleinFactor_congr fun l hl => ?_)) fun i φ hφ => ?_
  · rw [Function.update_of_ne ((Fin.rev_lt_rev.1 hj).trans_le hl).ne']
  · have := (h.ready hK hw).place_mulVec (q := acc m aSq ε) i (fun z hz => ⟨(hφ z hz).1, fun j hj =>
      Complex.ofReal_ne_zero.1 ((hφ z hz).2 j (Fin.rev_lt_rev.2 hj))⟩) 1
    simp only [Pi.one_apply, mul_one] at this
    simp only [Klein.round, Apx.mul, Apx.exact, ← mulVec_mulVec, ← tensorOfTwo_ket]
    exact this

theorem KleinData.isUnitary (h : KleinData aSq ε G sSq) : IsUnitary (kleinOp aSq ε K w G sSq) :=
  IsUnitary.submatrix h.good.op _

/-- P01 Convention A.9, registers: all integers in the support of the state that the circuit of Lemma A.11 prepares are
represented in `kleinReg` qubits. -/
theorem KleinFits.two_mul_abs_lt (hK : KleinFits aSq G sSq K) (hw : kleinReg m aSq ε K ≤ w) {z a}
    (ne : (superposition aSq ε K w G sSq).mat (z, a) 0 ≠ 0) (i : Fin m) :
    2 * |(z i).valMinAbs| < 2 ^ kleinReg m aSq ε K := by
  have half_ge : 3 ≤ half m aSq ε := Nat.le_add_left ..
  have deep : 2 ^ depth m aSq ε ≤ 4 * half m aSq ε := by
    have := Nat.pow_pred_clog_lt_self one_lt_two (x := 2 * half m aSq ε) (by omega)
    have pos := Nat.clog_pos one_lt_two (n := 2 * half m aSq ε) (by omega)
    rw [depth, ← Nat.succ_pred_eq_of_pos pos, pow_succ]
    omega
  have rounds (l : ℕ) (hl : l ≤ m) (b) (ne : (Staged.iter (S := fun _ => _) (fun l => if h : l < m then
      coordinate (half m aSq ε) aSq G sSq (Fin.rev ⟨l, h⟩) (spread (half m aSq ε) (acc m aSq ε) (weight m aSq ε))
      else .map id) l).mat b 0 ≠ 0) :
      Klein.Placed (K := K) (w := w) (d := depth m aSq ε) (half m aSq ε) G (m - l) b.1 := by
    induction l generalizing b with
    | zero =>
      obtain rfl : b = 0 := by simpa [Staged.iter, funMatrix_apply] using ne
      exact ⟨rfl, fun _ _ => rfl, fun j hj => absurd j.2 (by omega)⟩
    | succ l ih =>
      rw [Staged.iter, Staged.mat_seq, dite_eq_left (show l < m from hl)] at ne
      obtain ⟨x, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
      have before := ih (by omega) x (right_ne_zero_of_mul term)
      rw [show m - l = m - (l + 1) + 1 by omega] at before
      exact Klein.Placed.coordinate (i := Fin.rev ⟨l, hl⟩) hK hw half_ge deep before (left_ne_zero_of_mul term)
  rw [superposition, Staged.mat_through] at ne
  exact two_mul_abs_lt_of_abs_add_le (z := fun j => (z j).valMinAbs) hK.mu fun j _ =>
    (rounds m le_rfl _ ne).near j (by omega)

/-- Proof of A.11: the errors of the three steps add up. -/
theorem KleinData.gap_le (h : KleinData aSq ε G sSq) (hK : KleinFits aSq G sSq K) (hw : kleinReg m aSq ε K ≤ w) :
    gap (·, 0) (fun z j => (z j).valMinAbs) (kleinOp aSq ε K w G sSq *ᵥ ket 0)
      (squareRootState (formLaw ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0)) ≤ 5 * m * exp (-π * aSq) + ε := by
  set enc := fun (z : Fin m → ZMod (2 ^ w)) j => (z j).valMinAbs
  set A : (Fin m → ℤ) → ℂ := fun z => kleinAmp (weight m aSq ε) G sSq aSq ε z
  have supp (z) (hz : z ∉ Set.range enc) : A z = 0 := by_contra fun ne => hz ⟨fun j => z j, funext fun j =>
    ZMod.valMinAbs_intCast (two_mul_abs_lt_of_abs_add_le hK.mu fun l _ => abs_add_le_of_kleinAmp₁_ne_zero (hK.exp l)
      (Finset.prod_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 ne) l (Finset.mem_univ _))) hw⟩
  have near := (h.good (K := K) (w := w)).knorm_inside_sub_le 1 (A ∘ enc)
  rw [h.ideal_mulVec hK hw, ← Function.comp_def A, sub_self, knorm_eq_sqrt 0, nsq_zero, sqrt_zero, add_zero] at near
  refine (gap_le_of_support (Prod.mk_left_injective _) Regev.Words.val_injective
    (hasSum_norm_root_sq _).summable supp).trans ?_
  simp only [A, squareRootState, ← Complex.ofReal_sub, Complex.norm_real]
  exact (add_le_add near (h.kleinAmp_close h.approx).sqrt_tsum_le).trans_eq (by ring)

end QL
