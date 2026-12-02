/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Minimal.Lemma1
import Minimal.Slots

/-!
# Lemma 3.2 (step) of the paper: the set-up of its proof (x, y, y^D = 0, the operator S), on which (a) rests

Paper, Lemma 3.2 and its proof (condensed): "**Lemma 3.2 (step).** Let (K, t) be a block of dimension d, L = L(t), τ > 0, ‖t‖ + τ ≤ 1. There are
D ≥ 3, a block (K^D, S) and µ > 0 with: (a) ‖S − t ⊗ 1‖ ≤ τ, hence ‖S‖ ≤ 1. (b) Reach. … (c) Split. …
*Proof.* Take D, u_j from Lemma 3.1, Q = dD, and commuting operators x = t ⊗ 1,
(yv)_j = u_j t v_j + τ v_{j−1} (v_{−1} = 0).
*y^D = 0.* y − u_i x maps {v_j = 0, j < i} into {v_j = 0, j ≤ i}, so ∏_i (y − u_i x) = 0; by Lemma 3.1 and
x^d = 0 this product is y^D. *The operator S.* With e cyclic for t, the span of g_ij = x^i y^j [e]_0 (i < d, j < D)
is invariant under x, y, contains slot 0, and (y − u_j x)[b]_j = τ[b]_{j+1}; so the g_ij are a
basis. Let R g_{d−1,j} = g_{0,j+1} (with g_{0,D} = 0), R g_ij = 0 otherwise, and S = x + εR with
ε > 0, ε‖R‖ ≤ τ. Then S^{i+dj}[e]_0 = ε^j g_ij, so (K^D, S) is a block and S^d = εy. (a) ‖S − x‖ = ε‖R‖ ≤ τ and
‖S‖ ≤ ‖t‖ + τ ≤ 1."

Lean, in this file:
* `x = lift d t` (from `Minimal.Slots`) and `yOp t u η = coord (j ↦ u_j • t) + η • shift`, so
  `(yOp t u η v)_j = u_j t v_j + η v_{j−1}`; the paper's `y` is `yOp t u τ`.  `yOp_commute`: x, y commute.
* `flagProd y x u i = (y − u_{i−1} x) ⋯ (y − u_0 x)`, `homogenise`: if `∏(1 − u_j z) ≡ 1 mod z^d` and
  `x^d = 0` then this product is `y^D`; `yOp_pow_eq_zero`: `y^D = 0` ("maps {v_j = 0, j < i} into
  {v_j = 0, j ≤ i}" is `flagProd_apply_eq_zero`).
* `span_lift_yOp`: the `g_ij = x^i y^j [e]_0` span `K^D`.
* `exists_chain` (abstract): for commuting nilpotents `x` (order d) and `y` (order D) on a space of
  dimension dD spanned by the `x^i y^j e`, the operator `R` with `R g_{d−1,j} = g_{0,j+1}`, `R g_ij = 0`
  otherwise, makes `S = x + εR` a block of size `dD` with `S^d = ε y`, for every `ε ≠ 0`.
* `exists_S`: assembled for `K^D`, together with the two facts used in (b):
  `(y^d v)_0 = 0` (`yOp_pow_apply_zero`) and `y^d [b]_{D−1} = 0` (`yOp_pow_sing_last`).
Part (a) proper (`‖S − x‖ ≤ τ` with `ε‖R‖ ≤ τ`, and `‖S‖ ≤ 1`) is concluded in `Minimal.Lemma2`.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- The ordered product `(Φ - w (k-1) • T) * ... * (Φ - w 0 • T)`; with `Φ = y`, `T = x`, `w = u` this
is the paper's `∏_{i<k} (y − u_i x)`. -/
def flagProd {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (w : ℕ → ℂ) : ℕ → A
  | 0 => 1
  | k + 1 => (Φ - w k • T) * flagProd Φ T w k

section Y

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

/-- The diagonal part `(u_j t)_j` of `y`, i.e. `t ⊗ diag(u)`. -/
def yDiag (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) : Pw d K →L[ℂ] Pw d K :=
  coord (fun t => u t • T)

/-- Paper: `(y v)_j = u_j t v_j + τ v_{j−1}` (`v_{−1} = 0`); here with a general complex weight `η` in
place of `τ`. -/
def yOp (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) : Pw d K →L[ℂ] Pw d K :=
  yDiag T u + η • shift d K

@[simp] theorem yDiag_apply (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (ξ : Pw d K)
    (t : Fin (d + 1)) : yDiag T u ξ t = u t • T (ξ t) := rfl

theorem yOp_apply (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (ξ : Pw d K)
    (t : Fin (d + 1)) : yOp T u η ξ t = u t • T (ξ t) + η • shift d K ξ t := rfl

end Y

/-- The homogenisation of `p` in degree `k`, evaluated at `(T, Φ)`. -/
private def homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (p : ℂ[X]) (k : ℕ) : A :=
  ∑ j ∈ Finset.range (k + 1), p.coeff j • (T ^ j * Φ ^ (k - j))

private theorem homog_step {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T)
    (p : ℂ[X]) (k : ℕ) (hp : p.coeff (k + 1) = 0) (c : ℂ) :
    (Φ - c • T) * homog Φ T p k = homog Φ T (p * (1 - C c * X)) (k + 1) := by
  have h1 : Φ * homog Φ T p k = homog Φ T p (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ _ (k + 1), hp, zero_smul, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [mul_smul_comm, ← mul_assoc, (hc.pow_right j).eq, mul_assoc, ← pow_succ',
      Nat.succ_sub hj']
  have h2 : T * homog Φ T p k = homog Φ T (p * X) (k + 1) := by
    unfold homog
    rw [Finset.sum_range_succ' _ (k + 1), Finset.mul_sum]
    simp only [coeff_mul_X, mul_coeff_zero, coeff_X_zero, mul_zero, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.add_sub_add_right]
  have h3 : p * (1 - C c * X) = p - C c * (p * X) := by ring
  rw [sub_mul, smul_mul_assoc, h1, h2, h3]
  unfold homog
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_sub, coeff_C_mul, sub_smul, mul_smul]

private theorem roots_natDegree_le (w : ℕ → ℂ) (k : ℕ) :
    (∏ i ∈ Finset.range k, (1 - C (w i) * X : ℂ[X])).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine natDegree_mul_le.trans (Nat.add_le_add ih ?_)
    compute_degree

private theorem flagProd_eq_homog {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A)
    (hc : Commute Φ T) (w : ℕ → ℂ) (k : ℕ) :
    flagProd Φ T w k = homog Φ T (∏ i ∈ Finset.range k, (1 - C (w i) * X)) k := by
  induction k with
  | zero => simp [flagProd, homog]
  | succ k ih =>
    rw [flagProd, ih, Finset.prod_range_succ, homog_step Φ T hc]
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (roots_natDegree_le w k))

theorem homogenise {A : Type} [Ring A] [Algebra ℂ A] (Φ T : A) (hc : Commute Φ T) (q : ℕ)
    (hT : T ^ q = 0) (w : ℕ → ℂ) (n : ℕ)
    (hw : (X : ℂ[X]) ^ q ∣ (∏ k ∈ Finset.range n, (1 - C (w k) * X)) - 1) :
    flagProd Φ T w n = Φ ^ n := by
  rw [flagProd_eq_homog Φ T hc]
  generalize (∏ k ∈ Finset.range n, (1 - C (w k) * X : ℂ[X])) = P at hw
  rw [X_pow_dvd_iff] at hw
  have h1 : homog Φ T P n = homog Φ T 1 n := by
    unfold homog
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_or_ge j q with h | h
    · have := hw j h
      rw [coeff_sub, sub_eq_zero] at this
      rw [this]
    · rw [pow_eq_zero_of_le h hT]
      simp
  rw [h1]
  unfold homog
  rw [Finset.sum_range_succ']
  simp [coeff_one]


section NextAlg

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}

theorem yOp_commute (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) :
    Commute (yOp T u η) (lift d T) := by
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, yOp_apply, lift_apply,
    lift_apply, yOp_apply, map_add, map_smul, map_smul]
  induction t using Fin.cases with
  | zero => simp
  | succ s => simp

/-- If `ζ` vanishes below `k` then its shift vanishes below `k + 1`. -/
private theorem shift_eq_zero (ζ : Pw d K) (k : ℕ) (h : ∀ s : Fin (d + 1), s.val < k → ζ s = 0)
    (s : Fin (d + 1)) (hs : s.val < k + 1) : shift d K ζ s = 0 := by
  induction s using Fin.cases with
  | zero => rfl
  | succ s =>
    rw [shift_apply_succ]
    apply h
    simp only [Fin.val_succ] at hs
    simp only [Fin.val_castSucc]
    omega

private theorem flagProd_apply_eq_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ)
    (w : ℕ → ℂ) (hw : ∀ s : Fin (d + 1), w s.val = u s) (k : ℕ) (ξ : Pw d K) :
    ∀ s : Fin (d + 1), s.val < k → flagProd (yOp T u η) (lift d T) w k ξ s = 0 := by
  induction k with
  | zero => intro s hs; omega
  | succ k ih =>
    intro s hs
    have e : flagProd (yOp T u η) (lift d T) w (k + 1) ξ s =
        u s • T (flagProd (yOp T u η) (lift d T) w k ξ s)
          + η • shift d K (flagProd (yOp T u η) (lift d T) w k ξ) s
          - w k • T (flagProd (yOp T u η) (lift d T) w k ξ s) := rfl
    rw [e, shift_eq_zero _ k ih s hs]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with h | h
    · rw [ih s h]; simp
    · rw [← h, hw s]; simp

theorem yOp_pow_eq_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ) (η : ℂ)
    (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) : yOp T u η ^ (d + 1) = 0 := by
  let w : ℕ → ℂ := fun k => if h : k < d + 1 then u ⟨k, h⟩ else 0
  have hw : ∀ s : Fin (d + 1), w s.val = u s := fun s => by simp only [w, dite_eq_left s.isLt]
  have h := homogenise (yOp T u η) (lift d T) (yOp_commute T u η) q
    (by rw [lift_pow, hT, lift_zero]) w (d + 1) (by
      rw [Finset.prod_range]
      simpa only [hw] using hu)
  rw [← h]
  refine ContinuousLinearMap.ext fun ξ => PiLp.ext fun t => ?_
  exact flagProd_apply_eq_zero T u η w hw (d + 1) ξ t t.isLt

private theorem yOp_pow_apply_zero' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (ξ : Pw d K) (n : ℕ) : (yOp T u η ^ n) ξ 0 = (u 0) ^ n • (T ^ n) (ξ 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, yOp_apply, ih, shift_apply_zero, smul_zero,
      add_zero, map_smul, smul_smul, pow_succ' (u 0), pow_succ' T, mul_apply_eq_comp]

theorem yOp_pow_apply_zero (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (ξ : Pw d K) : (yOp T u η ^ q) ξ 0 = 0 := by
  rw [yOp_pow_apply_zero', hT]
  simp

private theorem yOp_sing_last (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (v : K) :
    yOp T u η (sing (Fin.last d) v) = sing (Fin.last d) (u (Fin.last d) • T v) := by
  refine PiLp.ext fun t => ?_
  have hs : shift d K (sing (Fin.last d) v) t = 0 := by
    induction t using Fin.cases with
    | zero => rfl
    | succ s => rw [shift_apply_succ, sing_apply_ne (Fin.castSucc_lt_last s).ne]
  rw [yOp_apply, hs, smul_zero, add_zero]
  by_cases h : t = Fin.last d
  · subst h; rw [sing_apply_self, sing_apply_self]
  · rw [sing_apply_ne h, sing_apply_ne h, map_zero, smul_zero]

private theorem yOp_pow_sing_last' (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (v : K) (n : ℕ) : (yOp T u η ^ n) (sing (Fin.last d) v) =
      sing (Fin.last d) ((u (Fin.last d)) ^ n • (T ^ n) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, yOp_sing_last, map_smul T, smul_smul,
      pow_succ' (u _), pow_succ' T, mul_apply_eq_comp]

theorem yOp_pow_sing_last (T : K →L[ℂ] K) (q : ℕ) (hT : T ^ q = 0) (u : Fin (d + 1) → ℂ)
    (η : ℂ) (v : K) : (yOp T u η ^ q) (sing (Fin.last d) v) = 0 := by
  rw [yOp_pow_sing_last', hT]
  simp

/-- `Φ ^ i (sing 0 x0)` vanishes above `i` and equals `η ^ i • x0` at `i`. -/
private theorem yOp_pow_sing_zero (T : K →L[ℂ] K) (u : Fin (d + 1) → ℂ) (η : ℂ) (x0 : K)
    (i : ℕ) : (∀ s : Fin (d + 1), i < s.val → (yOp T u η ^ i) (sing 0 x0) s = 0) ∧
      ∀ s : Fin (d + 1), s.val = i → (yOp T u η ^ i) (sing 0 x0) s = η ^ i • x0 := by
  induction i with
  | zero =>
    constructor
    · intro s hs
      rw [pow_zero, one_apply_eq_self]
      exact sing_apply_ne (by rintro rfl; simp at hs) _
    · intro s hs
      have : s = 0 := Fin.ext hs
      subst this
      simp
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · intro s hs
      rw [pow_succ', mul_apply_eq_comp, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h1 _ (by simp only [Fin.val_castSucc]; omega)]
        simp
    · intro s hs
      rw [pow_succ', mul_apply_eq_comp, yOp_apply, h1 s (by omega)]
      induction s using Fin.cases with
      | zero => simp at hs
      | succ s =>
        simp only [Fin.val_succ] at hs
        rw [shift_apply_succ, h2 _ (by simp only [Fin.val_castSucc]; omega), smul_smul,
          pow_succ' η]
        simp

private theorem sum_sing (ξ : Pw d K) : ∑ s, sing s (ξ s) = ξ := by
  refine PiLp.ext fun t => ?_
  have : (∑ s, sing s (ξ s) : Pw d K) t = ∑ s, (sing s (ξ s) : Pw d K) t :=
    map_sum (prj t) (fun s => (sing s (ξ s) : Pw d K)) Finset.univ
  rw [this, Finset.sum_eq_single t]
  · exact sing_apply_self _ _
  · intro s _ hs
    exact sing_apply_ne hs.symm _
  · simp

theorem span_lift_yOp (T : K →L[ℂ] K) (q : ℕ) (x0 : K)
    (hx0 : Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) = ⊤)
    (u : Fin (d + 1) → ℂ) (η : ℂ) (hη : η ≠ 0) :
    Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) = ⊤ := by
  set W := Submodule.span ℂ (Set.range fun p : Fin q × Fin (d + 1) =>
      (lift d T ^ (p.1 : ℕ)) ((yOp T u η ^ (p.2 : ℕ)) (sing 0 x0))) with hW
  have key : ∀ n : ℕ, ∀ i : Fin (d + 1), i.val = n → ∀ v : K, (sing i v : Pw d K) ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      have hgen : ∀ a : Fin q, (sing i ((T ^ (a : ℕ)) x0) : Pw d K) ∈ W := by
        intro a
        set ζ : Pw d K := (lift d T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0)) with hζ
        have hζW : ζ ∈ W := Submodule.subset_span ⟨(a, i), rfl⟩
        have hζs : ∀ s, ζ s = (T ^ (a : ℕ)) ((yOp T u η ^ (i : ℕ)) (sing 0 x0) s) := by
          intro s
          rw [hζ, lift_pow, lift_apply]
        have hrest : ∑ s ∈ Finset.univ.erase i, (sing s (ζ s) : Pw d K) ∈ W := by
          refine Submodule.sum_mem _ fun s hs => ?_
          have hne : s.val ≠ i.val := fun h => (Finset.ne_of_mem_erase hs) (Fin.ext h)
          rcases lt_or_gt_of_ne hne with h | h
          · exact ih s.val (hi ▸ h) s rfl _
          · rw [hζs, (yOp_pow_sing_zero T u η x0 i).1 s h, map_zero, map_zero]
            exact W.zero_mem
        have hsum := sum_sing ζ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
        have h1 : (sing i (ζ i) : Pw d K) ∈ W := by
          rw [eq_sub_of_add_eq hsum]
          exact W.sub_mem hζW hrest
        rw [hζs, (yOp_pow_sing_zero T u η x0 i).2 i rfl, map_smul, map_smul] at h1
        exact (W.smul_mem_iff (pow_ne_zero _ hη)).mp h1
      intro v
      have hv : v ∈ Submodule.span ℂ (Set.range fun a : Fin q => (T ^ (a : ℕ)) x0) := by
        rw [hx0]; exact Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact hgen a
      | zero => rw [map_zero]; exact W.zero_mem
      | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact W.smul_mem c hx
  rw [eq_top_iff]
  intro ξ _
  rw [← sum_sing ξ]
  exact Submodule.sum_mem _ fun s _ => key s.val s rfl _


end NextAlg

/-- Paper, proof of Lemma 3.2, "The operator S", abstract core: "Let R g_{d−1,j} = g_{0,j+1}, R g_ij = 0
for i < d − 1 … S = x + εR … S^{i+dj}[e]_0 = ε^j g_ij … (K^D, S) is a block … S^d = εy."  Here `L` is
the paper's `x`, `Φ` is `y`, `q` is `d`, `e` is `[e]_0` and the basis is `b (a, i) = x^a y^i e`. -/
theorem exists_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L Φ : E →L[ℂ] E) (q D : ℕ) (hq : 1 ≤ q) (_hD : 1 ≤ D) (hc : Commute Φ L)
    (hL : L ^ q = 0) (hΦ : Φ ^ D = 0) (hfin : finrank ℂ E = q * D) (e : E)
    (hspan : Submodule.span ℂ
      (Set.range fun p : Fin q × Fin D => (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e)) = ⊤) :
    ∃ R : E →L[ℂ] E, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (L + ε • R) (q * D) ∧ (L + ε • R) ^ q = ε • Φ := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hcard : Fintype.card (Fin (r + 1) × Fin D) = finrank ℂ E := by
    rw [hfin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (r + 1) × Fin D) ℂ E,
      ∀ p, b p = (L ^ (p.1 : ℕ)) ((Φ ^ (p.2 : ℕ)) e) :=
    ⟨basisOfTopLeSpanOfCardEqFinrank _ hspan.ge hcard, fun p => by
      rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
  obtain ⟨R, hR⟩ : ∃ R : E →L[ℂ] E, ∀ p : Fin (r + 1) × Fin D,
      R (b p) = if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0 :=
    ⟨LinearMap.toContinuousLinearMap (b.constr ℂ fun p : Fin (r + 1) × Fin D =>
      if (p.1 : ℕ) = r then (Φ ^ ((p.2 : ℕ) + 1)) e else 0), fun p => by
      rw [LinearMap.coe_toContinuousLinearMap', Basis.constr_basis]⟩
  -- (1)
  have h1 : ∀ a i : ℕ, a < r + 1 →
      R ((L ^ a) ((Φ ^ i) e)) = if a = r then (Φ ^ (i + 1)) e else 0 := by
    intro a i ha
    by_cases hi : i < D
    · have := hR (⟨a, ha⟩, ⟨i, hi⟩)
      rw [hb] at this
      exact this
    · have hi0 : Φ ^ i = 0 := pow_eq_zero_of_le (by omega) hΦ
      have hi1 : Φ ^ (i + 1) = 0 := pow_eq_zero_of_le (by omega) hΦ
      simp [hi0, hi1]
  refine ⟨R, fun ε hε => ?_⟩
  set T : E →L[ℂ] E := L + ε • R with hT
  have hTapp : ∀ v, T v = L v + ε • R v := fun v => rfl
  have hpow : ∀ (A : E →L[ℂ] E) (n : ℕ) (v : E), (A ^ (n + 1)) v = A ((A ^ n) v) := by
    intro A n v
    rw [pow_succ']
    rfl
  -- (2)
  have h2 : ∀ a i : ℕ, a < r + 1 → (T ^ a) ((Φ ^ i) e) = (L ^ a) ((Φ ^ i) e) := by
    intro a i
    induction a with
    | zero => intro _; simp
    | succ a ih =>
      intro ha
      rw [hpow, ih (by omega), hTapp, h1 a i (by omega), ite_eq_right (by omega), smul_zero, add_zero,
        hpow]
  -- (3)
  have h3 : ∀ i : ℕ, (T ^ (r + 1)) ((Φ ^ i) e) = ε • (Φ ^ (i + 1)) e := by
    intro i
    rw [hpow, h2 r i (by omega), hTapp, h1 r i (by omega), ite_eq_left rfl, ← hpow, hL]
    simp
  -- (4)
  have h4 : T ^ (r + 1) = ε • Φ := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    rw [hb]
    change (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = ε • Φ ((L ^ a) ((Φ ^ i) e))
    have e1 : (T ^ (r + 1)) ((L ^ a) ((Φ ^ i) e)) = (T ^ a) ((T ^ (r + 1)) ((Φ ^ i) e)) := by
      rw [← h2 a i ha]
      change (T ^ (r + 1) * T ^ a) _ = (T ^ a * T ^ (r + 1)) _
      rw [← pow_add, ← pow_add, add_comm]
    have e2 : Φ ((L ^ a) ((Φ ^ i) e)) = (L ^ a) ((Φ ^ (i + 1)) e) := by
      rw [hpow]
      change (Φ * L ^ a) _ = (L ^ a * Φ) _
      rw [(hc.pow_right a).eq]
    rw [e1, e2, h3, map_smul, h2 a (i + 1) ha]
  refine ⟨?_, h4⟩
  -- (5)
  have h5 : T ^ ((r + 1) * D) = 0 := by
    rw [pow_mul, h4, _root_.smul_pow, hΦ, smul_zero]
  -- (6)
  refine isBlock_of_cyclic (x0 := e) hfin h5 ?_
  let F : ℂ[X] →ₗ[ℂ] E :=
    { toFun := fun f => aeval T f e
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp }
  have hF : (⊤ : Submodule ℂ E) ≤ LinearMap.range F := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨⟨⟨a, ha⟩, ⟨i, hi⟩⟩, rfl⟩
    refine ⟨(ε⁻¹ ^ i) • X ^ (a + (r + 1) * i), ?_⟩
    rw [map_smul]
    change (ε⁻¹ ^ i) • aeval T (X ^ (a + (r + 1) * i) : ℂ[X]) e = (L ^ a) ((Φ ^ i) e)
    rw [map_pow, aeval_X, pow_add, pow_mul, h4, _root_.smul_pow]
    change (ε⁻¹ ^ i) • (T ^ a) ((ε ^ i) • (Φ ^ i) e) = _
    rw [map_smul, smul_smul, ← mul_pow, inv_mul_cancel₀ hε, one_pow, one_smul, h2 a i ha]
  intro ξ
  exact hF (Submodule.mem_top (x := ξ))


section Assemble

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] {d : ℕ}

/-- Paper, proof of Lemma 3.2 ("y^D = 0", "The operator S") assembled on `K^D`: given a block `(K, t)` of size `q`, multipliers `u` as in
Lemma 3.1 (with `D = d + 1 ≥ 2q + 1`… only the congruence is used here) and a weight `η ≠ 0`, there is
`R` such that for every `ε ≠ 0`, `S = x + εR` is a block of size `Q = q(d+1)` with `S^q = ε y`. -/
theorem exists_S (T : K →L[ℂ] K) (q : ℕ) (hT : IsBlock T q) (hq : 1 ≤ q)
    (u : Fin (d + 1) → ℂ) (hu : (X : ℂ[X]) ^ q ∣ (∏ t, (1 - C (u t) * X)) - 1) (η : ℂ) (hη : η ≠ 0) :
    ∃ R : Pw d K →L[ℂ] Pw d K, ∀ ε : ℂ, ε ≠ 0 →
      IsBlock (lift d T + ε • R) (q * (d + 1)) ∧ (lift d T + ε • R) ^ q = ε • yOp T u η := by
  have hT0 := hT.pow_eq_zero
  have hfin := hT.finrank_eq
  obtain ⟨x0, hcyc, -⟩ := hT
  exact exists_chain (lift d T) (yOp T u η) q (d + 1) hq (by omega)
    (yOp_commute T u η) (by rw [lift_pow, hT0, lift_zero]) (yOp_pow_eq_zero T q hT0 u η hu)
    (by rw [finrank_Pw, hfin]) (sing 0 x0)
    (span_lift_yOp T q x0 (span_pow_of_cyclic hT0 hcyc) u η hη)

end Assemble

end IspMinimal
