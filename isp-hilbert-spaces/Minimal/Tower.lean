/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Minimal.Blocks

/-!
# The tower (what the Construction delivers), and the steps "Fibers" and "Splitting"
(paper, §4 "The construction" and §5 "Proof of the theorem")

This file is written against an abstract record `Tower` of what the paper's Construction (§4) produces:
spaces `K_n` with operators `T_n`, the embeddings `K_n ⊂ K_{n+1}`, the maps `V⁻_{n+1}, V⁺_{n+1}`,
the constants `τ_n, µ_n, L_n = L(T_n), γ_{n+1} = 24 L_n τ_{n+1}`, and, as further fields of the record
(hypotheses for this file, all proved for the actual construction in `Minimal.Construction`): the paper's
Lemma 3.2 (a) in the form of the two consequences the proof uses (`‖T_{n+1} b − T_n b‖ ≤ τ_{n+1}‖b‖`
for `b ∈ K_n` and `‖p(T_{n+1})‖ ≤ ‖p(T_n)‖ + (Σ i|c_i|) τ_{n+1}`), (b) Reach, (c) Split in bilinear form,
the identity `V±_m b = b` and inequality (3), the paper's bookkeeping `τ_0 = µ_0 = 1`, `τ_{n+1} ≤ τ_n/2`,
`γ_{n+1} ≤ 2^{−n−3} µ_k` for every `k ≤ n` (i.e. `≤ 2^{−n−3} min(µ_0, …, µ_n)`), `‖T_n‖ + τ_{n+1} ≤ 1`,
and `dim K_n < dim K_{n+1}` (used to make the closed union of the `K_n` infinite-dimensional).  `Minimal.Construction`
builds such a record from Lemma 3.2; `Minimal.Limit` embeds the `K_n` in `ℓ²`, builds `T` and finishes the proof.  Here:

Paper, §5, Fibers (condensed): "For s ∈ {±}^{N−n} let V^s = V^{s_{n+1}}_{n+1} ⋯ V^{s_N}_N : K_N → K_n, and let E_s be
the mean over s. By (3), E_s‖V^s v − a‖² = E_s‖V^s(v − a)‖² ≤ 1/64, so ‖V^s v − a‖ ≥ ¼ for at most a
quarter of the s; likewise for w, b. For the remaining s (at least half), ‖V^s v‖ ≤ 5/4 and
‖V⁻_n V^s v‖ ≥ 7/8 − √2/4 > ½, likewise for w with V⁺_n, so Reach gives A_s ∈ I₁(T_n) with
Re⟨A_s V^s v, V^s w⟩ ≥ µ. Put A_s = 0 otherwise. Then C = E_s (V^s)* A_s V^s has Re⟨Cv, w⟩ ≥ µ/2."

Paper, §5, Splitting (condensed): "For any family A_s ∈ I₁(T_n) there is A ∈ I₁(T_N) with
‖A − C‖ ≤ ρ_N := Σ_{n<m≤N} γ_m. For N = n take A = C. For N > n, sort by s_N:
C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊ with C± of the same form at level N − 1. Replacing C± by the A± ∈ I₁(T_{N−1}) given by induction
costs max± ‖A± − C±‖ ≤ ρ_{N−1}, and Split gives A = G at a further cost γ_N."

Lean (namespace `IspMinimal.Tower`, for a tower `𝔗`, a base level `b` and a height `k`, so that
the paper's `n` is `b` and `N` is `b + k`; sign strings are `s : Fin k → Bool`, `true = +`, index `0` the
top level):
* `up b k : K b → K (b + k)` the composite embedding; `Vs b k s : K (b + k) →L K b` the map `V^s`;
  `Vs_up`: `V^s a = a` for `a ∈ K_b`; `sum_norm_sq_Vs_le`: `E_s ‖V^s u‖² ≤ ‖u‖²` (from (3)).
* `sep n B₊ B₋ = ½((V⁺)* B₊ V⁺ + (V⁻)* B₋ V⁻)`, the operator `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊` on `K_{n+1}` written
  without coordinates; `Cop b k A` the operator `C = E_s (V^s)* A_s V^s`, *defined* by the recursion
  "sort by s_N" (the top sign) and shown to have the averaging formula in `inner_Cop`.
* `splitting`: the paper's Splitting, with `rho b k = Σ_{j<k} γ_{b+1+j}`.
* `fibers`: the paper's Fibers: given `a, b ∈ K_b`… (here the base data are called `a0 b0 : K b`, and
  `v w` live in `K (b + 1 + k)`), the family `A_s` with `Re⟪w, C v⟫ ≥ µ_{b+1}/2`.  The counting
  ("at most a quarter … at least half") is done through the pointwise inequality
  `Re⟨A_s V^s v, V^s w⟩ ≥ µ(1 − 16‖V^s v − a‖² − 16‖V^s w − b‖²)`, which holds for good and bad `s`
  alike and averages to `≥ µ(1 − ¼ − ¼)`; this is the same estimate as the paper's count.
-/

open Polynomial Module
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- What the paper's Construction delivers (see the file header).  Indexing: `V n` embeds `K n` in
`K (n+1)`; `Vm n`, `Vp n` are `V⁻_{n+1}, V⁺_{n+1} : K_{n+1} → K_n`; `τ n`, `μ n` are `τ_n, µ_n`; the paper's
`γ_{n+1} = 24 L_n τ_{n+1}` is `24 * Lconst (T n) * τ (n + 1)` (see `Tower.gam`). -/
structure Tower where
  /-- the spaces `K_n` -/
  K : ℕ → Type
  [nacg : ∀ n, NormedAddCommGroup (K n)]
  [ips : ∀ n, InnerProductSpace ℂ (K n)]
  [fd : ∀ n, FiniteDimensional ℂ (K n)]
  /-- the operators `T_n` -/
  T : ∀ n, K n →L[ℂ] K n
  /-- the isometric embedding `K_n ⊂ K_{n+1}`, `b ↦ ([b]_0 + [b]_{D−1})/√2` -/
  V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)
  /-- `V⁻_{n+1} : K_{n+1} → K_n` -/
  Vm : ∀ n, K (n + 1) →L[ℂ] K n
  /-- `V⁺_{n+1} : K_{n+1} → K_n` -/
  Vp : ∀ n, K (n + 1) →L[ℂ] K n
  τ : ℕ → ℝ
  μ : ℕ → ℝ
  τ_pos : ∀ n, 0 < τ n
  μ_pos : ∀ n, 0 < μ n
  /-- Paper: `τ_0 = 1` -/
  τ_zero : τ 0 = 1
  /-- Paper: `µ_0 = 1` -/
  μ_zero : μ 0 = 1
  /-- Paper: "choose … 0 < τ_{n+1} ≤ τ_n/2" -/
  τ_half : ∀ n, τ (n + 1) ≤ τ n / 2
  /-- Paper: "γ_{n+1} := 24 L_n τ_{n+1} ≤ 2^{−n−3} min(µ_0, …, µ_n)" -/
  γ_le : ∀ n k, k ≤ n → 24 * Lconst (T n) * τ (n + 1) ≤ (1 / 2) ^ (n + 3) * μ k
  /-- Paper, §4: "‖T_n‖ + τ_{n+1} ≤ Σ_{1≤m≤n+1} τ_m < 1" -/
  norm_T : ∀ n, ‖T n‖ + τ (n + 1) ≤ 1
  /-- from Lemma 3.2(a), `‖S − t ⊗ 1‖ ≤ τ` applied to the embedded `b`: `‖T_{n+1} b − T_n b‖ ≤ τ_{n+1} ‖b‖`, `b ∈ K_n` -/
  inter : ∀ n (v : K n), ‖T (n + 1) (V n v) - V n (T n v)‖ ≤ τ (n + 1) * ‖v‖
  /-- from Lemma 3.2(a) and (1): `‖p(T_{n+1})‖ ≤ ‖p(T_n ⊗ 1)‖ + (Σ i|c_i|)‖T_{n+1} − T_n ⊗ 1‖` -/
  aeval_le : ∀ n (p : ℂ[X]), ‖aeval (T (n + 1)) p‖ ≤ ‖aeval (T n) p‖ + ell p * τ (n + 1)
  /-- Paper (3): `V⁻_m b = b` for `b ∈ K_{m−1}` -/
  Vm_V : ∀ n (b : K n), Vm n (V n b) = b
  /-- Paper (3): `V⁺_m b = b` for `b ∈ K_{m−1}` -/
  Vp_V : ∀ n (b : K n), Vp n (V n b) = b
  /-- Paper (3): `½ Σ± ‖V±_m v‖² ≤ ‖v‖²` -/
  pyth : ∀ n (v : K (n + 1)), (‖Vm n v‖ ^ 2 + ‖Vp n v‖ ^ 2) / 2 ≤ ‖v‖ ^ 2
  /-- Paper, Lemma 3.2(b) Reach, for the block `(K_{n+1}, T_{n+1})` with constant `µ_{n+1}` -/
  reach : ∀ n (v w : K (n + 1)), ‖v‖ ≤ 2 → ‖w‖ ≤ 2 → 1 / 2 ≤ ‖Vm n v‖ → 1 / 2 ≤ ‖Vp n w‖ →
    ∃ A ∈ I1 (T (n + 1)), μ (n + 1) ≤ (⟪w, A v⟫_ℂ).re
  /-- Paper, Lemma 3.2(c) Split, from `(K_n, T_n)` to `(K_{n+1}, T_{n+1})` with constant `24 L_n τ_{n+1}`,
  the operator `A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊ = ½((V⁺)*A₊V⁺ + (V⁻)*A₋V⁻)` being described by its bilinear form
  (`Tower.split_op` restates this with the operator norm) -/
  split : ∀ n (Ap Am : K n →L[ℂ] K n), Ap ∈ I1 (T n) → Am ∈ I1 (T n) →
    ∃ G ∈ I1 (T (n + 1)), ∀ v w : K (n + 1),
      ‖⟪w, G v⟫_ℂ - (⟪Vp n w, Ap (Vp n v)⟫_ℂ + ⟪Vm n w, Am (Vm n v)⟫_ℂ) / 2‖
        ≤ 24 * Lconst (T n) * τ (n + 1) * ‖v‖ * ‖w‖
  /-- `dim K_n < dim K_{n+1}` (so the closure of `⋃ K_n`, which is `ℓ²` in `Minimal.Limit`, is infinite-dimensional) -/
  rank_lt : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))

attribute [instance] Tower.nacg Tower.ips Tower.fd

namespace Tower

variable (𝔗 : Tower)

instance (n : ℕ) : CompleteSpace (𝔗.K n) := FiniteDimensional.complete ℂ _

/-- The paper's `γ_m`: `γ_0 = 0` (unused) and `γ_{n+1} = 24 L_n τ_{n+1}`. -/
def gam : ℕ → ℝ
  | 0 => 0
  | n + 1 => 24 * Lconst (𝔗.T n) * 𝔗.τ (n + 1)

theorem gam_succ (n : ℕ) : 𝔗.gam (n + 1) = 24 * Lconst (𝔗.T n) * 𝔗.τ (n + 1) := rfl

theorem gam_nonneg (m : ℕ) : 0 ≤ 𝔗.gam m := by
  cases m with
  | zero => exact le_rfl
  | succ n =>
    rw [gam_succ]
    have := one_le_Lconst (𝔗.T n)
    have := 𝔗.τ_pos (n + 1)
    positivity

theorem norm_T_le_one (n : ℕ) : ‖𝔗.T n‖ ≤ 1 := by
  linarith [𝔗.norm_T n, 𝔗.τ_pos (n + 1)]

theorem τ_le_pow (n : ℕ) : 𝔗.τ n ≤ (1 / 2) ^ n := by
  induction n with
  | zero => rw [𝔗.τ_zero]; norm_num
  | succ n ih => have := 𝔗.τ_half n; rw [pow_succ]; linarith

/-- `γ_{n+1} ≤ 2^{−n−3} µ_0 ≤ 1/8`. -/
theorem gam_le (n : ℕ) : 𝔗.gam (n + 1) ≤ 1 / 8 := by
  have h := 𝔗.γ_le n 0 (Nat.zero_le n)
  rw [𝔗.μ_zero, mul_one, ← gam_succ] at h
  exact h.trans ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 3 ≤ n + 3)).trans
    (by norm_num))

/-- Paper (2): "Σ_{m>n} γ_m ≤ µ_n/4", in the finite form `Σ_{j<k} γ_{n+1+j} ≤ µ_n/4 · (1 − 2^{−k})`… we only
need `Σ_{j<k} γ_{n+1+j} ≤ µ_n (¼ − 2^{−k−2})`. -/
theorem sum_gam_le (n k : ℕ) :
    ∑ j ∈ Finset.range k, 𝔗.gam (n + 1 + j) ≤ 𝔗.μ n * (1 / 4 - (1 / 2) ^ (k + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h := 𝔗.γ_le (n + k) n (by omega)
    rw [← gam_succ, show n + k + 1 = n + 1 + k by ring] at h
    have h2 : (1 / 2 : ℝ) ^ (n + k + 3) * 𝔗.μ n ≤ (1 / 2) ^ (k + 1 + 2) * 𝔗.μ n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (𝔗.μ_pos n).le
    have e2 : (1 / 2 : ℝ) ^ (k + 2) = 2 * (1 / 2) ^ (k + 1 + 2) := by ring
    rw [e2] at ih
    linarith

/-! ### The composite embeddings and the maps `V^s` -/

/-- `K_b ⊂ K_{b+k}`: the composite of the embeddings. -/
def up (b : ℕ) : ∀ k : ℕ, 𝔗.K b → 𝔗.K (b + k)
  | 0 => id
  | k + 1 => fun a => 𝔗.V (b + k) (up b k a)

theorem up_succ (b k : ℕ) (a : 𝔗.K b) : 𝔗.up b (k + 1) a = 𝔗.V (b + k) (𝔗.up b k a) := rfl

theorem norm_up (b k : ℕ) (a : 𝔗.K b) : ‖𝔗.up b k a‖ = ‖a‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, LinearIsometry.norm_map, ih]

theorem up_sub (b k : ℕ) (a a' : 𝔗.K b) : 𝔗.up b k (a - a') = 𝔗.up b k a - 𝔗.up b k a' := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ, up_succ, up_succ, ih, map_sub]

/-- `V^{±}_{n+1}` according to a sign: `true ↦ V⁺`, `false ↦ V⁻`. -/
def W (n : ℕ) : Bool → (𝔗.K (n + 1) →L[ℂ] 𝔗.K n)
  | true => 𝔗.Vp n
  | false => 𝔗.Vm n

theorem W_V (n : ℕ) (c : Bool) (b : 𝔗.K n) : 𝔗.W n c (𝔗.V n b) = b := by
  cases c
  · exact 𝔗.Vm_V n b
  · exact 𝔗.Vp_V n b

/-- Paper: `V^s = V^{s_{n+1}}_{n+1} ⋯ V^{s_N}_N : K_N → K_n`, for `s : Fin k → Bool` (index `0` = top level
`N = b + k`). -/
def Vs (b : ℕ) : ∀ k : ℕ, (Fin k → Bool) → (𝔗.K (b + k) →L[ℂ] 𝔗.K b)
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, s => Vs b k (Fin.tail s) ∘L 𝔗.W (b + k) (s 0)

theorem Vs_succ_apply (b k : ℕ) (s : Fin (k + 1) → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Vs b (k + 1) s v = 𝔗.Vs b k (Fin.tail s) (𝔗.W (b + k) (s 0) v) := rfl

theorem Vs_cons_apply (b k : ℕ) (c : Bool) (s : Fin k → Bool) (v : 𝔗.K (b + k + 1)) :
    𝔗.Vs b (k + 1) (Fin.cons c s) v = 𝔗.Vs b k s (𝔗.W (b + k) c v) := by
  rw [Vs_succ_apply, Fin.tail_cons, Fin.cons_zero]

/-- Paper: `V^s a = a` for `a ∈ K_n` (from `V±_m b = b`). -/
theorem Vs_up (b k : ℕ) (s : Fin k → Bool) (a : 𝔗.K b) : 𝔗.Vs b k s (𝔗.up b k a) = a := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Vs_succ_apply, up_succ, W_V, ih]

/-- Sums over sign strings of length `k + 1` split by the top sign. -/
theorem sum_cons {M : Type} [AddCommMonoid M] (k : ℕ) (f : (Fin (k + 1) → Bool) → M) :
    ∑ s, f s = ∑ s : Fin k → Bool, f (Fin.cons true s) + ∑ s : Fin k → Bool, f (Fin.cons false s) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) (fun p => f (Fin.cons p.1 p.2)) f
    (fun p => rfl), Fintype.sum_prod_type, Fintype.sum_bool]

theorem card_signs (k : ℕ) : (Fintype.card (Fin k → Bool) : ℝ) = 2 ^ k := by
  simp

/-- Paper, Fibers: "Applying (3) level by level, E_s ‖V^s u‖² ≤ ‖u‖²" (as a sum: `Σ_s ‖V^s u‖² ≤ 2^k ‖u‖²`). -/
theorem sum_norm_sq_Vs_le (b k : ℕ) (u : 𝔗.K (b + k)) :
    ∑ s : Fin k → Bool, ‖𝔗.Vs b k s u‖ ^ 2 ≤ 2 ^ k * ‖u‖ ^ 2 := by
  induction k with
  | zero => simp [Vs]
  | succ k ih =>
    rw [sum_cons]
    simp only [Vs_cons_apply, W]
    have h1 := ih (𝔗.Vp (b + k) u)
    have h2 := ih (𝔗.Vm (b + k) u)
    have h3 := 𝔗.pyth (b + k) u
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ k)
    rw [pow_succ]
    linarith

/-- `‖V⁻ u‖ ≤ √2 ‖u‖`, from (3). -/
theorem norm_Vm_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Vm n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := 𝔗.pyth n u
  have h2 : ‖𝔗.Vm n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖𝔗.Vp n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-- `‖V⁺ u‖ ≤ √2 ‖u‖`, from (3). -/
theorem norm_Vp_le (n : ℕ) (u : 𝔗.K (n + 1)) : ‖𝔗.Vp n u‖ ≤ Real.sqrt 2 * ‖u‖ := by
  have h := 𝔗.pyth n u
  have h2 : ‖𝔗.Vp n u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg ‖𝔗.Vm n u‖]
  exact (abs_le_of_sq_le_sq' h2 (by positivity)).2

/-! ### The operator `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊` in coordinate-free form, and `C = E_s (V^s)* A_s V^s` -/

/-- `sep n B₊ B₋ = ½((V⁺_{n+1})* B₊ V⁺_{n+1} + (V⁻_{n+1})* B₋ V⁻_{n+1})`: the paper's `B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊`
on `K_{n+1} = K_n^D`. -/
def sep (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) : 𝔗.K (n + 1) →L[ℂ] 𝔗.K (n + 1) :=
  (1 / 2 : ℂ) • (ContinuousLinearMap.adjoint (𝔗.Vp n) ∘L Bp ∘L 𝔗.Vp n +
    ContinuousLinearMap.adjoint (𝔗.Vm n) ∘L Bm ∘L 𝔗.Vm n)

theorem inner_sep (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) (v w : 𝔗.K (n + 1)) :
    ⟪w, 𝔗.sep n Bp Bm v⟫_ℂ = (⟪𝔗.Vp n w, Bp (𝔗.Vp n v)⟫_ℂ + ⟪𝔗.Vm n w, Bm (𝔗.Vm n v)⟫_ℂ) / 2 := by
  simp only [sep, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right]
  ring

theorem sep_sub (n : ℕ) (Bp Bm Cp Cm : 𝔗.K n →L[ℂ] 𝔗.K n) :
    𝔗.sep n Bp Bm - 𝔗.sep n Cp Cm = 𝔗.sep n (Bp - Cp) (Bm - Cm) := by
  simp only [sep, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp, ← smul_sub]
  congr 1
  abel

/-- An operator whose bilinear form is bounded by `c‖v‖‖w‖` has norm at most `c`. -/
theorem opNorm_le_of_inner_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : E →L[ℂ] E) {c : ℝ} (hc : 0 ≤ c) (h : ∀ v w : E, ‖⟪w, B v⟫_ℂ‖ ≤ c * ‖v‖ * ‖w‖) :
    ‖B‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  have h1 := h v (B v)
  have h2 : ‖B v‖ ^ 2 ≤ ‖⟪B v, B v⟫_ℂ‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (B v)]
    exact Complex.re_le_norm _
  by_cases h0 : ‖B v‖ = 0
  · rw [h0]; positivity
  · have hp : 0 < ‖B v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private theorem cs2 {a1 a2 b1 b2 A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a1 ^ 2 + a2 ^ 2 ≤ A ^ 2) (hb : b1 ^ 2 + b2 ^ 2 ≤ B ^ 2) :
    a1 * b1 + a2 * b2 ≤ A * B := by
  have h3 : (a1 * b1 + a2 * b2) ^ 2 ≤ (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (a1 * b2 - a2 * b1)]
  have h4 : (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) ≤ A ^ 2 * B ^ 2 :=
    mul_le_mul ha hb (by positivity) (by positivity)
  have h5 : (a1 * b1 + a2 * b2) ^ 2 ≤ (A * B) ^ 2 := by rw [mul_pow]; exact h3.trans h4
  exact le_trans (le_abs_self _) (abs_le_of_sq_le_sq h5 (mul_nonneg hA hB))

/-- `|⟪w, (B₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ B₊) v⟫| ≤ M‖v‖‖w‖` when `‖B±‖ ≤ M` (Cauchy–Schwarz and (3)). -/
theorem inner_sep_le (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) {M : ℝ} (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M)
    (v w : 𝔗.K (n + 1)) : ‖⟪w, 𝔗.sep n Bp Bm v⟫_ℂ‖ ≤ M * ‖v‖ * ‖w‖ := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hp
  rw [inner_sep, norm_div, Complex.norm_ofNat]
  have e1 : ‖⟪𝔗.Vp n w, Bp (𝔗.Vp n v)⟫_ℂ‖ ≤ ‖𝔗.Vp n w‖ * (M * ‖𝔗.Vp n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bp.le_opNorm _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))) (norm_nonneg _))
  have e2 : ‖⟪𝔗.Vm n w, Bm (𝔗.Vm n v)⟫_ℂ‖ ≤ ‖𝔗.Vm n w‖ * (M * ‖𝔗.Vm n v‖) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((Bm.le_opNorm _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))) (norm_nonneg _))
  have e3 := norm_add_le ⟪𝔗.Vp n w, Bp (𝔗.Vp n v)⟫_ℂ ⟪𝔗.Vm n w, Bm (𝔗.Vm n v)⟫_ℂ
  have hv := 𝔗.pyth n v
  have hw := 𝔗.pyth n w
  have key : ‖𝔗.Vp n w‖ * ‖𝔗.Vp n v‖ + ‖𝔗.Vm n w‖ * ‖𝔗.Vm n v‖ ≤
      (Real.sqrt 2 * ‖w‖) * (Real.sqrt 2 * ‖v‖) :=
    cs2 (by positivity) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have key' : M * (‖𝔗.Vp n w‖ * ‖𝔗.Vp n v‖ + ‖𝔗.Vm n w‖ * ‖𝔗.Vm n v‖) ≤ M * (2 * ‖w‖ * ‖v‖) := by
    refine mul_le_mul_of_nonneg_left (key.trans_eq ?_) hM
    rw [show Real.sqrt 2 * ‖w‖ * (Real.sqrt 2 * ‖v‖) = (Real.sqrt 2 * Real.sqrt 2) * ‖w‖ * ‖v‖ by ring,
      hsq]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  linarith

/-- Paper, §2 ("its norm is max ‖A±‖") and Splitting ("costs max± ‖A± − C±‖"), as: `‖B±‖ ≤ M ⇒ ‖sep B₊ B₋‖ ≤ M`. -/
theorem norm_sep_le (n : ℕ) (Bp Bm : 𝔗.K n →L[ℂ] 𝔗.K n) {M : ℝ} (hp : ‖Bp‖ ≤ M) (hm : ‖Bm‖ ≤ M) :
    ‖𝔗.sep n Bp Bm‖ ≤ M :=
  opNorm_le_of_inner_le _ ((norm_nonneg _).trans hp) (𝔗.inner_sep_le n Bp Bm hp hm)

/-- Lemma 3.2(c) Split for the tower, with the operator norm:
`∃ G ∈ I₁(T_{n+1}), ‖G − (A₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ A₊)‖ ≤ γ_{n+1}`. -/
theorem split_op (n : ℕ) (Ap Am : 𝔗.K n →L[ℂ] 𝔗.K n) (hAp : Ap ∈ I1 (𝔗.T n))
    (hAm : Am ∈ I1 (𝔗.T n)) :
    ∃ G ∈ I1 (𝔗.T (n + 1)), ‖G - 𝔗.sep n Ap Am‖ ≤ 𝔗.gam (n + 1) := by
  obtain ⟨G, hG, h⟩ := 𝔗.split n Ap Am hAp hAm
  refine ⟨G, hG, opNorm_le_of_inner_le _ (𝔗.gam_nonneg _) fun v w => ?_⟩
  rw [sub_apply, inner_sub_right, inner_sep, gam_succ]
  exact h v w

/-- Paper: `C = E_s (V^s)* A_s V^s`, defined by "sort by s_N": `C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊` with
`C±` the same construction at height `k` for the sub-families `s ↦ A_{(±, s)}`.  The averaging formula
is `inner_Cop`. -/
def Cop (b : ℕ) : ∀ k : ℕ, ((Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b)) → (𝔗.K (b + k) →L[ℂ] 𝔗.K (b + k))
  | 0, A => A Fin.elim0
  | k + 1, A => 𝔗.sep (b + k) (Cop b k fun s => A (Fin.cons true s))
      (Cop b k fun s => A (Fin.cons false s))

/-- Paper: `⟨Cv, w⟩ = E_s ⟨A_s V^s v, V^s w⟩`, i.e. `⟪w, C v⟫ = 2^{−k} Σ_s ⟪V^s w, A_s V^s v⟫`. -/
theorem inner_Cop (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b)) (v w : 𝔗.K (b + k)) :
    ⟪w, 𝔗.Cop b k A v⟫_ℂ = (∑ s, ⟪𝔗.Vs b k s w, A s (𝔗.Vs b k s v)⟫_ℂ) / 2 ^ k := by
  induction k with
  | zero =>
    simp only [Cop, Vs, pow_zero, div_one, ContinuousLinearMap.id_apply]
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    simp only [Cop]
    refine (𝔗.inner_sep (b + k) _ _ v w).trans ?_
    rw [ih, ih, sum_cons]
    simp only [Vs_cons_apply, W]
    rw [pow_succ]
    field_simp

/-- Paper: `ρ_N := Σ_{n<m≤N} γ_m` with `n = b`, `N = b + k`: `rho b k = Σ_{j<k} γ_{b+1+j}`. -/
def rho (b k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 𝔗.gam (b + 1 + j)

theorem rho_zero (b : ℕ) : 𝔗.rho b 0 = 0 := by simp [rho]

theorem rho_succ (b k : ℕ) : 𝔗.rho b (k + 1) = 𝔗.rho b k + 𝔗.gam (b + k + 1) := by
  rw [rho, Finset.sum_range_succ, show b + 1 + k = b + k + 1 by ring]; rfl

/-- **Splitting** (paper): for any family `A_s ∈ I₁(T_n)` there is `A ∈ I₁(T_N)` with
`‖A − C‖ ≤ ρ_N`. -/
theorem splitting (b k : ℕ) (A : (Fin k → Bool) → (𝔗.K b →L[ℂ] 𝔗.K b))
    (hA : ∀ s, A s ∈ I1 (𝔗.T b)) :
    ∃ A' ∈ I1 (𝔗.T (b + k)), ‖A' - 𝔗.Cop b k A‖ ≤ 𝔗.rho b k := by
  induction k with
  | zero =>
    -- "For N = n take A = C."
    exact ⟨A Fin.elim0, hA _, by simp [Cop, rho_zero]⟩
  | succ k ih =>
    -- "sort by s_N: … C = C₋ ⊕ 0 ⊕ ⋯ ⊕ 0 ⊕ C₊ with C± of the same form at level N − 1"
    obtain ⟨Ap, hAp, hp⟩ := ih (fun s => A (Fin.cons true s)) (fun s => hA _)
    obtain ⟨Am, hAm, hm⟩ := ih (fun s => A (Fin.cons false s)) (fun s => hA _)
    -- "Split costs γ_N"
    obtain ⟨G, hG, hG'⟩ := 𝔗.split_op (b + k) Ap Am hAp hAm
    refine ⟨G, hG, ?_⟩
    -- "Replacing C± by A± costs max ‖A± − C±‖ ≤ ρ_{N−1}"
    have h1 : ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ ≤ 𝔗.rho b k := by
      simp only [Cop]
      rw [sep_sub]
      exact 𝔗.norm_sep_le _ _ _ hp hm
    rw [rho_succ]
    calc ‖G - 𝔗.Cop b (k + 1) A‖
        = ‖(G - 𝔗.sep (b + k) Ap Am) + (𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A)‖ := by
          congr 1; abel
      _ ≤ ‖G - 𝔗.sep (b + k) Ap Am‖ + ‖𝔗.sep (b + k) Ap Am - 𝔗.Cop b (k + 1) A‖ := norm_add_le _ _
      _ ≤ 𝔗.gam (b + k + 1) + 𝔗.rho b k := add_le_add hG' h1
      _ = 𝔗.rho b k + 𝔗.gam (b + k + 1) := add_comm _ _

/-! ### Fibers -/

private theorem sqrt2_lt : Real.sqrt 2 < 3 / 2 := by
  rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Fibers** (paper).  Base level `b` (the paper's `n − 1`), so Reach is used for the block
`K_{b+1} = K_b^D` with constant `µ_{b+1}`; height `k`, so `N = b + 1 + k`; `a0, b0 ∈ K_b` are the paper's
`a = P_{n−1}ξ`, `b = P_{n−1}ζ` seen in `K_{n−1}`, with `7/8 ≤ ‖a0‖ ≤ 1` (from `‖ξ‖ = 1`,
`‖ξ − a‖ ≤ 1/8`); `v, w ∈ K_N` with `‖v − a‖, ‖w − b‖ ≤ 1/8`.  Conclusion: a family `A_s ∈ I₁(T_{b+1})`
whose averaged operator `C` has `Re⟨Cv, w⟩ ≥ µ_{b+1}/2`. -/
theorem fibers (b k : ℕ) (a0 b0 : 𝔗.K b) (ha1 : ‖a0‖ ≤ 1) (ha2 : 7 / 8 ≤ ‖a0‖)
    (hb1 : ‖b0‖ ≤ 1) (hb2 : 7 / 8 ≤ ‖b0‖) (v w : 𝔗.K (b + 1 + k))
    (hv : ‖v - 𝔗.up (b + 1) k (𝔗.V b a0)‖ ≤ 1 / 8) (hw : ‖w - 𝔗.up (b + 1) k (𝔗.V b b0)‖ ≤ 1 / 8) :
    ∃ A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)),
      (∀ s, A s ∈ I1 (𝔗.T (b + 1))) ∧ 𝔗.μ (b + 1) / 2 ≤ (⟪w, 𝔗.Cop (b + 1) k A v⟫_ℂ).re := by
  classical
  set a := 𝔗.V b a0 with ha_def
  set bb := 𝔗.V b b0 with hb_def
  set μ := 𝔗.μ (b + 1) with hμ_def
  have hμ : 0 < μ := 𝔗.μ_pos _
  have hna : ‖a‖ = ‖a0‖ := (𝔗.V b).norm_map a0
  have hnb : ‖bb‖ = ‖b0‖ := (𝔗.V b).norm_map b0
  -- the good sign strings
  let good : (Fin k → Bool) → Prop := fun s =>
    ‖𝔗.Vs (b + 1) k s v - a‖ < 1 / 4 ∧ ‖𝔗.Vs (b + 1) k s w - bb‖ < 1 / 4
  -- "Reach gives A_s ∈ I₁(T_n) with Re⟨A_s V^s v, V^s w⟩ ≥ µ"
  have hgood : ∀ s, good s → ∃ As ∈ I1 (𝔗.T (b + 1)),
      μ ≤ (⟪𝔗.Vs (b + 1) k s w, As (𝔗.Vs (b + 1) k s v)⟫_ℂ).re := by
    rintro s ⟨h1, h2⟩
    refine 𝔗.reach b _ _ ?_ ?_ ?_ ?_
    · -- ‖V^s v‖ ≤ 5/4 ≤ 2
      have := norm_le_norm_add_norm_sub' (𝔗.Vs (b + 1) k s v) a
      linarith
    · have := norm_le_norm_add_norm_sub' (𝔗.Vs (b + 1) k s w) bb
      linarith
    · -- ‖V⁻ V^s v‖ ≥ ‖V⁻ a‖ − √2/4 = ‖a0‖ − √2/4 ≥ 7/8 − √2/4 > 1/2
      have e1 : 𝔗.Vm b (𝔗.Vs (b + 1) k s v) = a0 + 𝔗.Vm b (𝔗.Vs (b + 1) k s v - a) := by
        rw [map_sub, ha_def, 𝔗.Vm_V]; abel
      have e2 := 𝔗.norm_Vm_le b (𝔗.Vs (b + 1) k s v - a)
      have e3 := norm_sub_norm_le a0 (-(𝔗.Vm b (𝔗.Vs (b + 1) k s v - a)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
    · have e1 : 𝔗.Vp b (𝔗.Vs (b + 1) k s w) = b0 + 𝔗.Vp b (𝔗.Vs (b + 1) k s w - bb) := by
        rw [map_sub, hb_def, 𝔗.Vp_V]; abel
      have e2 := 𝔗.norm_Vp_le b (𝔗.Vs (b + 1) k s w - bb)
      have e3 := norm_sub_norm_le b0 (-(𝔗.Vp b (𝔗.Vs (b + 1) k s w - bb)))
      rw [sub_neg_eq_add, ← e1, norm_neg] at e3
      nlinarith [sqrt2_lt, Real.sqrt_nonneg 2]
  -- "Put A_s = 0 otherwise."
  let A : (Fin k → Bool) → (𝔗.K (b + 1) →L[ℂ] 𝔗.K (b + 1)) := fun s =>
    if h : good s then Classical.choose (hgood s h) else 0
  have hA : ∀ s, A s ∈ I1 (𝔗.T (b + 1)) := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]; exact (Classical.choose_spec (hgood s h)).1
    · simp only [A, h, ↓reduceDIte]; exact zero_mem_I1 _
  refine ⟨A, hA, ?_⟩
  -- pointwise: Re⟨A_s V^s v, V^s w⟩ ≥ µ (1 − 16‖V^s v − a‖² − 16‖V^s w − b‖²)
  have hpt : ∀ s, μ * (1 - 16 * ‖𝔗.Vs (b + 1) k s v - a‖ ^ 2 - 16 * ‖𝔗.Vs (b + 1) k s w - bb‖ ^ 2)
      ≤ (⟪𝔗.Vs (b + 1) k s w, A s (𝔗.Vs (b + 1) k s v)⟫_ℂ).re := by
    intro s
    by_cases h : good s
    · simp only [A, h, ↓reduceDIte]
      refine le_trans ?_ (Classical.choose_spec (hgood s h)).2
      nlinarith [sq_nonneg ‖𝔗.Vs (b + 1) k s v - a‖, sq_nonneg ‖𝔗.Vs (b + 1) k s w - bb‖]
    · simp only [A, h, ↓reduceDIte, zero_apply, inner_zero_right, Complex.zero_re]
      -- one of the two distances is ≥ 1/4
      rcases not_and_or.mp h with h1 | h1 <;> rw [not_lt] at h1
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖𝔗.Vs (b + 1) k s v - a‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖𝔗.Vs (b + 1) k s w - bb‖]
      · have : (1 / 4 : ℝ) ^ 2 ≤ ‖𝔗.Vs (b + 1) k s w - bb‖ ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
        nlinarith [sq_nonneg ‖𝔗.Vs (b + 1) k s v - a‖]
  -- "E_s‖V^s v − a‖² = E_s‖V^s(v − a)‖² ≤ 1/64" (by (3))
  have hva : ∑ s : Fin k → Bool, ‖𝔗.Vs (b + 1) k s v - a‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, 𝔗.Vs (b + 1) k s v - a = 𝔗.Vs (b + 1) k s (v - 𝔗.up (b + 1) k a) := by
      intro s; rw [map_sub, Vs_up]
    simp only [e]
    exact (𝔗.sum_norm_sq_Vs_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (by positivity))
  have hwb : ∑ s : Fin k → Bool, ‖𝔗.Vs (b + 1) k s w - bb‖ ^ 2 ≤ 2 ^ k * (1 / 8) ^ 2 := by
    have e : ∀ s, 𝔗.Vs (b + 1) k s w - bb = 𝔗.Vs (b + 1) k s (w - 𝔗.up (b + 1) k bb) := by
      intro s; rw [map_sub, Vs_up]
    simp only [e]
    exact (𝔗.sum_norm_sq_Vs_le (b + 1) k _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity))
  -- average
  rw [inner_Cop, Complex.div_re, Complex.re_sum]
  have h2k : (2 : ℂ) ^ k = ((2 ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [h2k, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal]
  simp only [mul_zero, zero_div, add_zero]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hpt s
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  simp only [nsmul_eq_mul, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one] at hsum
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have pa := mul_le_mul_of_nonneg_left hva hμ.le
  have pb := mul_le_mul_of_nonneg_left hwb hμ.le
  have h1 : μ * 2 ^ k / 2 ≤ ∑ s, (⟪𝔗.Vs (b + 1) k s w, A s (𝔗.Vs (b + 1) k s v)⟫_ℂ).re := by
    linarith
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
  linarith

end Tower

end IspMinimal
