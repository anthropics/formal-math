/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Minimal.Lemma2Setup

/-!
# Lemma 3.2(b) of the paper: Reach

Paper, Lemma 3.2(b) and its proof (condensed): "(b) *Reach.* If ‖v‖, ‖w‖ ≤ 2 and ‖V⁻v‖, ‖V⁺w‖ ≥ ½, some A ∈ I₁(S) has Re⟨Av, w⟩ ≥ µ.
*Proof.* S^{d²} = ε^d y^d. As (yv)_0 = −t v_0, vectors in ran S^{d²} have v_0 = 0. As
y[b]_{D−1} = [tb]_{D−1}, the last slot lies in ker S^{d²} = ran S^{Q−d²}. If v_0 ≠ 0 then
ℂ[S]v = ran S^k with k ≤ d² − 1, so S²ℂ[S]v ⊇ ran S^{d²+1} ⊇ ran S^{Q−d²} ∋ [w_{D−1}]_{D−1}, using
Q − d² ≥ d² + d. Thus φ(v, w) = max_{A ∈ I₁(S)} Re⟨Av, w⟩ is positive on the set of pairs in (b);
it is continuous and that set is compact; let µ be the minimum of φ on it."

Lean:
* `qual_reach` — the algebra: if `v_0 ≠ 0` and `w_{D−1} ≠ 0` then some `A ∈ S²ℂ[S]` has
  `⟪w, A v⟫ ≠ 0` (indeed `A v = [w_{D−1}]_{D−1}`), via `IsBlock.reach` with `k = d²`,
  `(y^d v)_0 = 0` and `y^d [b]_{D−1} = 0`.
* `reach_of_qual` — the compactness: on the compact set
  `{(v, w) : ‖v‖ ≤ 2, ‖w‖ ≤ 2, ‖V⁻v‖ ≥ ½, ‖V⁺w‖ ≥ ½}` the open sets
  `U_n = {(v, w) : ∃ A ∈ I₁(S), Re⟪w, A v⟫ > 1/(n+1)}` increase and cover, so one of them covers;
  `µ := 1/(n+1)`.  (This replaces "let µ be the minimum of φ" by the
  equivalent finite-subcover argument; no maximum function φ is defined.)
Inner products: the paper's `Re⟨Av, w⟩` is Mathlib's `(⟪w, A v⟫_ℂ).re`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

section Qual

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

/-- Paper (b), the algebraic half: `v_0 ≠ 0`, `w_{D−1} ≠ 0` ⇒ some `A ∈ S²ℂ[S]` has `⟪w, Av⟫ ≠ 0`. -/
theorem qual_reach (T : K →L[ℂ] K) (q : ℕ) (hT0 : T ^ q = 0) (hq : 1 ≤ q) (hd : 2 * q ≤ d)
    (u : Fin (d + 1) → ℂ) (η ε : ℂ) (S : Pw d K →L[ℂ] Pw d K) (hB : IsBlock S (q * (d + 1)))
    (hpow : S ^ q = ε • yOp T u η) (ξ ζ : Pw d K) (hξ : ξ 0 ≠ 0) (hζ : ζ (Fin.last d) ≠ 0) :
    ∃ A ∈ Alg2 S, ⟪ζ, A ξ⟫_ℂ ≠ 0 := by
  have hk : S ^ (q * q) = ε ^ q • yOp T u η ^ q := by
    rw [pow_mul, hpow, _root_.smul_pow]
  have hqd : 2 * (q * q) + 1 ≤ q * (d + 1) := by
    have := Nat.mul_le_mul_left q hd
    nlinarith
  obtain ⟨A, hA, hAξ⟩ := hB.reach (q * q) hqd ξ
    (sing (Fin.last d) (ζ (Fin.last d)))
    (fun w hw => hξ (by
      rw [← hw, hk, _root_.smul_apply, PiLp.smul_apply,
        yOp_pow_apply_zero T q hT0, smul_zero]))
    (by rw [hk, _root_.smul_apply, yOp_pow_sing_last T q hT0, smul_zero])
  refine ⟨A, hA, ?_⟩
  rw [hAξ, inner_sing]
  exact fun h => hζ (inner_self_eq_zero.1 h)

end Qual

section Compact

private theorem rescale_phase {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {T S : E →L[ℂ] E} (hS : S ∈ Alg2 T) {ξ η : E} (hw : ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ S' ∈ I1 T, 0 < (⟪η, S' ξ⟫_ℂ).re := by
  set w := ⟪η, S ξ⟫_ℂ with hwdef
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hS0 : 0 < ‖S‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    exact hw (by simp [hwdef])
  have hr : 0 < (‖w‖ * ‖S‖)⁻¹ := by positivity
  refine ⟨((((‖w‖ * ‖S‖)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) w) • S, ⟨smul_mem_Alg2 _ hS, ?_⟩, ?_⟩
  · rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg hr.le]
    apply le_of_eq
    field_simp
  · rw [_root_.smul_apply, inner_smul_right, ← hwdef, mul_assoc,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity

/-- Paper (b), the compactness half, for a general finite-dimensional `E` with two maps `Pm, Pp`
(later `V⁻, V⁺`): if `Pm v ≠ 0, Pp w ≠ 0 ⇒ ∃ A ∈ T²ℂ[T], ⟪w, Av⟫ ≠ 0`, then there is `µ > 0` with:
`‖v‖, ‖w‖ ≤ 2`, `‖Pm v‖, ‖Pp w‖ ≥ ½` ⇒ `∃ A ∈ I₁(T), Re⟪w, Av⟫ ≥ µ`. -/
theorem reach_of_qual {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →L[ℂ] E) (Pm Pp : E →L[ℂ] F)
    (h : ∀ ξ η : E, Pm ξ ≠ 0 → Pp η ≠ 0 → ∃ S ∈ Alg2 T, ⟪η, S ξ⟫_ℂ ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ξ η : E, ‖ξ‖ ≤ 2 → ‖η‖ ≤ 2 → 1 / 2 ≤ ‖Pm ξ‖ → 1 / 2 ≤ ‖Pp η‖ →
      ∃ S ∈ I1 T, μ ≤ (⟪η, S ξ⟫_ℂ).re := by
  have := FiniteDimensional.proper ℂ E
  let A : Set (E × E) := (Metric.closedBall (0 : E) 2 ×ˢ Metric.closedBall (0 : E) 2) ∩
    ({z | 1 / 2 ≤ ‖Pm z.1‖} ∩ {z | 1 / 2 ≤ ‖Pp z.2‖})
  have hA : IsCompact A := by
    refine ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (IsClosed.inter ?_ ?_)
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le continuous_const (by fun_prop)
  let U : ℕ → Set (E × E) := fun n =>
    {z | ∃ S ∈ I1 T, 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨S, hS, hz⟩
    refine ⟨{z | 1 / ((n : ℝ) + 1) < (⟪z.2, S z.1⟫_ℂ).re}, fun y hy => ⟨S, hS, hy⟩, ?_, hz⟩
    exact isOpen_lt continuous_const (by fun_prop)
  have hmono : Monotone U := by
    rintro m n hmn z ⟨S, hS, hz⟩
    exact ⟨S, hS, lt_of_le_of_lt (Nat.one_div_le_one_div hmn) hz⟩
  have hcov : A ⊆ ⋃ n, U n := by
    rintro z ⟨-, h1, h2⟩
    have h1' : Pm z.1 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h1
      linarith
    have h2' : Pp z.2 ≠ 0 := by
      intro h0
      simp only [Set.mem_ofPred_eq, h0, norm_zero] at h2
      linarith
    obtain ⟨S, hS, hw⟩ := h _ _ h1' h2'
    obtain ⟨S', hS', hpos⟩ := rescale_phase hS hw
    obtain ⟨n, hn'⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, S', hS', hn'⟩
  obtain ⟨n, hn⟩ := hA.elim_directed_cover U hUo hcov hmono.directed_le
  refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun ξ η hξ hη h1 h2 => ?_⟩
  obtain ⟨S, hS, hlt⟩ :=
    hn (show (ξ, η) ∈ A from ⟨⟨by simpa using hξ, by simpa using hη⟩, h1, h2⟩)
  exact ⟨S, hS, hlt.le⟩

end Compact

end IspMinimal
