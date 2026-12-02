/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Minimal.Tower

/-!
# The spaces `K_m` inside `ℓ²`, the operator `T`, the step "Limit", and the Theorem
(paper, end of §4 and §5 "Proof of the theorem")

Paper, §4–§5 (condensed): "The completion of ⋃ K_m is separable and infinite-dimensional; so it is unitarily
equivalent to ℓ². We fix such an equivalence and regard K_0 ⊂ K_1 ⊂ ⋯ as subspaces of ℓ²; the coordinates of ℓ²
play no role below. Let P_m be the orthogonal projection onto K_m; P_m ξ → ξ for all ξ ∈ ℓ². For A ∈ B(K_n),
A ⊗ 1 extends A with the same norm; iterating, A extends to Â ∈ B(ℓ²), and A ↦ Â is an isometric unital
homomorphism. By (a), T = lim T̂_n exists in norm, ‖T‖ ≤ 1, ‖T − T̂_n‖ ≤ 2τ_{n+1}. (4)
*Proof of the theorem.* Let M be a closed subspace of ℓ² invariant under T, {0} ≠ M ≠ ℓ²; take unit vectors
ξ ∈ M, ζ ⊥ M, so ⟨q(T)ξ, ζ⟩ = 0 for all polynomials q. Fix n ≥ 1 with a = P_{n−1}ξ, b = P_{n−1}ζ within 1/8 of ξ, ζ.
Put µ = µ_n. For N ≥ n let v = P_N ξ, w = P_N ζ, δ_N = ‖ξ − v‖ + ‖ζ − w‖ → 0. [Fibers, Splitting]
*Limit.* With q = z²p_A, Â = q(T̂_N), and (1), (4) give ‖q(T) − Â‖ ≤ 4L_N τ_{N+1} ≤ γ_{N+1}. As ‖Â‖ ≤ 1,
by (2) Re⟨q(T)ξ, ζ⟩ ≥ µ/2 − ρ_N − γ_{N+1} − δ_N ≥ µ/4 − δ_N > 0 for large N, a contradiction."

Lean.  The argument is written for any complete inner product space, the type variable `H` of this file, with
compatible isometries `J n : K_n → H` of dense union, and `H` is then taken to be `ℓ²(ℕ, ℂ) = lp (fun _ : ℕ => ℂ) 2`:
`exists_embed` gives isometries `J n : K_n → ℓ²` with `J (n+1) ∘ V n = J n` and dense union (built from nested
orthonormal bases), so the `K_m` sit inside `ℓ²` directly and the paper's passage through the completion of
⋃ K_m and a unitary equivalence is not needed; `P_m = J_m J_m*` (`proj`, `norm_sub_proj_le`,
`proj_tendsto`).  `exists_limit_op` gives `T` with `‖T‖ ≤ 1` and `‖T(J_n b) − J_n(T_n b)‖ ≤ 2τ_{n+1}‖b‖`
— this is the paper's (4), `‖T − T̂_n‖ ≤ 2τ_{n+1}`, restricted to `K_n`, which is all the proof uses; the
operators `Â` on `ℓ²` are not constructed (**form deviation**, see DEVIATIONS.md: instead of
`‖q(T) − Â‖ ≤ 4 L_N τ_{N+1}` the proof uses `‖q(T)(J_N v) − J_N(q(T_N) v)‖ ≤ 2(Σ i|q_i|)τ_{N+1}‖v‖ ≤ 4L_Nτ_{N+1}‖v‖`,
`aeval_inter`, and `‖q(T)‖ ≤ ‖q(T_N)‖ + 4L_Nτ_{N+1}`, `aeval_norm`).  `Tower.limit_step` is the displayed
inequality in contrapositive form — from `⟨q(T)ξ, ζ⟩ = 0` for all `q` it concludes
`µ/4 ≤ 2δ_N`, i.e. `µ/2 − ρ_N − γ_{N+1} − 2δ_N ≤ 0`, with `2δ_N` where the paper has `δ_N` (the paper uses
`‖Â‖ ≤ 1`; here `‖q(T)‖ ≤ 2` is used instead, since `Â` is not built) — and `Tower.no_invariant_subspace`
is the Theorem for any tower (`δ_N → 0` gives the contradiction either way).
-/

open Polynomial Module Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace IspMinimal

/-- The Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev ℓ2 : Type := lp (fun _ : ℕ => ℂ) 2

/-! ### Embedding the spaces `K_n` into `ℓ²` -/

section Embed

/-- `J n` embeds the spaces `K n` compatibly into a complete inner product space `H` (a type variable; `ℓ²` in
`exists_embed` and in `Minimal.Main`), with dense union: the Lean form of the paper's "regard K_0 ⊂ K_1 ⊂ ⋯ as
subspaces of ℓ²", whose union is dense. -/
structure IsEmbed {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : ℕ → Type} [∀ n, NormedAddCommGroup (K n)] [∀ n, InnerProductSpace ℂ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (J : ∀ n, K n →ₗᵢ[ℂ] H) : Prop where
  comp : ∀ n (v : K n), J (n + 1) (V n v) = J n v
  dense : ∀ (x : H) (δ : ℝ), 0 < δ → ∃ N, ∀ n, N ≤ n → ∃ v : K n, ‖x - J n v‖ ≤ δ

/-- An orthonormal basis of `E`, pushed through an isometry `V : E → F`, extends to an
orthonormal basis of `F`. -/
private theorem embed_extend {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (V : E →ₗᵢ[ℂ] F) (h : finrank ℂ E ≤ finrank ℂ F)
    (b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E) :
    ∃ b' : OrthonormalBasis (Fin (finrank ℂ F)) ℂ F, ∀ i, b' (Fin.castLE h i) = V (b i) := by
  classical
  let v : Fin (finrank ℂ F) → F := fun j =>
    if hj : j.val < finrank ℂ E then V (b ⟨j.val, hj⟩) else 0
  let s : Set (Fin (finrank ℂ F)) := {j | j.val < finrank ℂ E}
  have hv : Orthonormal ℂ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.val < finrank ℂ E := hi
    have hj' : j.val < finrank ℂ E := hj
    have h1 : s.domRestrict v ⟨i, hi⟩ = V (b ⟨i.val, hi'⟩) := dite_eq_left hi'
    have h2 : s.domRestrict v ⟨j, hj⟩ = V (b ⟨j.val, hj'⟩) := dite_eq_left hj'
    rw [h1, h2, LinearIsometry.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
    simp [Fin.ext_iff]
  obtain ⟨b', hb'⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b', fun i => ?_⟩
  have hi : (Fin.castLE h i).val < finrank ℂ E := i.isLt
  rw [hb' _ hi]
  exact dite_eq_left hi

/-- The standard unit vectors of `ℓ²`. -/
private def embed_e (i : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 i (1 : ℂ)

-- The following two proofs track proofs in Mathlib: that of `embed_e_orthonormal` tracks the proof
-- of `HilbertBasis.orthonormal`, and that of `embed_single` tracks the `lp.single_smul` step in
-- the proof of `HilbertBasis.hasSum_repr_symm`, both in
-- Mathlib/Analysis/InnerProductSpace/l2Space.lean:
--   Copyright (c) 2022 Heather Macbeth. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Heather Macbeth
private theorem embed_e_orthonormal : Orthonormal ℂ embed_e := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold embed_e
  rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  split_ifs <;> simp

private theorem embed_single (i : ℕ) (a : ℂ) :
    (lp.single 2 i a : lp (fun _ : ℕ => ℂ) 2) = a • embed_e i := by
  unfold embed_e
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- The isometry sending the `i`-th vector of an orthonormal basis to the `i`-th unit vector. -/
private theorem embed_iso {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℂ E) :
    ∃ J : E →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, ∀ i, J (b i) = embed_e i.val := by
  let f : E →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 := b.toBasis.constr ℂ fun i => embed_e i.val
  have hf : ∀ i, f (b.toBasis i) = embed_e i.val := fun i => b.toBasis.constr_basis ℂ _ i
  have h1 : Orthonormal ℂ b.toBasis := by
    rw [OrthonormalBasis.coe_toBasis]; exact b.orthonormal
  have h2 : Orthonormal ℂ (f ∘ b.toBasis) := by
    have : f ∘ b.toBasis = embed_e ∘ Fin.val := funext hf
    rw [this]
    exact embed_e_orthonormal.comp _ Fin.val_injective
  exact ⟨f.isometryOfOrthonormal h1 h2, fun i => hf i⟩

/-- Paper, §4: "The completion of ⋃ K_m is separable and infinite-dimensional; so it is unitarily equivalent to ℓ².
We fix such an equivalence and regard K_0 ⊂ K_1 ⊂ ⋯ as subspaces of ℓ²."  Here, directly: compatible isometries
`J n : K_n → ℓ²` with dense union, for any sequence of finite-dimensional spaces with isometries
`V n : K_n → K_{n+1}` of increasing dimension. -/
theorem exists_embed (K : ℕ → Type) [∀ n, NormedAddCommGroup (K n)]
    [∀ n, InnerProductSpace ℂ (K n)] [∀ n, FiniteDimensional ℂ (K n)]
    (V : ∀ n, K n →ₗᵢ[ℂ] K (n + 1)) (hV : ∀ n, finrank ℂ (K n) < finrank ℂ (K (n + 1))) :
    ∃ J : ∀ n, K n →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, IsEmbed V J := by
  have hle : ∀ n, n ≤ finrank ℂ (K n) := fun n =>
    (strictMono_nat_of_lt_succ (f := fun n => finrank ℂ (K n)) hV).le_apply
  choose nxt hnxt using fun n => embed_extend (V n) (hV n).le
  let b : ∀ n, OrthonormalBasis (Fin (finrank ℂ (K n))) ℂ (K n) := fun n =>
    Nat.rec (motive := fun n => OrthonormalBasis (Fin (finrank ℂ (K n))) ℂ (K n))
      (stdOrthonormalBasis ℂ (K 0)) nxt n
  have hb : ∀ n i, b (n + 1) (Fin.castLE (hV n).le i) = V n (b n i) := fun n i =>
    hnxt n (b n) i
  choose J hJ using fun n => embed_iso (b n)
  refine ⟨J, ?_, ?_⟩
  · intro n v
    have : (J (n + 1)).toLinearMap ∘ₗ (V n).toLinearMap = (J n).toLinearMap := by
      refine (b n).toBasis.ext fun i => ?_
      change J (n + 1) (V n (b n i)) = J n (b n i)
      rw [← hb, hJ, hJ]
      rfl
    exact LinearMap.congr_fun this v
  · intro x δ hδ
    have hs := (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hmem : (∑ i ∈ Finset.range N, (lp.single 2 i (x i) : lp (fun _ : ℕ => ℂ) 2)) ∈
        LinearMap.range (J n).toLinearMap := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' : i < finrank ℂ (K n) := (Finset.mem_range.mp hi).trans_le (hn.trans (hle n))
      rw [embed_single]
      exact Submodule.smul_mem _ _ ⟨b n ⟨i, hi'⟩, hJ n ⟨i, hi'⟩⟩
    obtain ⟨v, hv⟩ := hmem
    refine ⟨v, ?_⟩
    have hv' : J n v = _ := hv
    rw [hv', ← dist_eq_norm, dist_comm]
    exact (hN N le_rfl).le


end Embed

/-! ### The projections `P_m = J_m J_m*` -/

section Proj

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- `J*` for an isometry `J`. -/
def adj (J : E →ₗᵢ[ℂ] H) : H →L[ℂ] E := ContinuousLinearMap.adjoint J.toContinuousLinearMap

theorem adj_J (J : E →ₗᵢ[ℂ] H) (v : E) : adj J (J v) = v := by
  apply ext_inner_right ℂ
  intro w
  rw [adj, ContinuousLinearMap.adjoint_inner_left]
  exact J.inner_map_map v w

theorem inner_adj (J : E →ₗᵢ[ℂ] H) (x : H) (w : E) : ⟪w, adj J x⟫_ℂ = ⟪J w, x⟫_ℂ := by
  rw [adj, ContinuousLinearMap.adjoint_inner_right]; rfl

theorem norm_adj_le (J : E →ₗᵢ[ℂ] H) (x : H) : ‖adj J x‖ ≤ ‖x‖ := by
  have h1 : ‖adj J‖ ≤ 1 := by
    rw [adj, LinearIsometryEquiv.norm_map]
    exact J.norm_toContinuousLinearMap_le
  simpa using (adj J).le_of_opNorm_le h1 x

/-- Paper: `P_m`, the orthogonal projection onto `K_m ⊂ ℓ²`; here `J J*` for an isometry `J : E → H`. -/
def proj (J : E →ₗᵢ[ℂ] H) (x : H) : H := J (adj J x)

/-- `x − P x` is orthogonal to the range of `J`. -/
theorem inner_sub_proj (J : E →ₗᵢ[ℂ] H) (x : H) (u : E) : ⟪J u, x - proj J x⟫_ℂ = 0 := by
  rw [proj, inner_sub_right, ← inner_adj, ← J.inner_map_map, sub_self]

/-- Best approximation: `‖x − P x‖ ≤ ‖x − J u‖` for every `u`. -/
theorem norm_sub_proj_le (J : E →ₗᵢ[ℂ] H) (x : H) (u : E) : ‖x - proj J x‖ ≤ ‖x - J u‖ := by
  have h : x - J u = (x - proj J x) + J (adj J x - u) := by
    rw [map_sub, proj]; abel
  have horth : ⟪x - proj J x, J (adj J x - u)⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_sub_proj, map_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← h] at hp
  nlinarith [sq_nonneg ‖J (adj J x - u)‖, norm_nonneg (x - J u), norm_nonneg (x - proj J x)]

theorem norm_proj_eq (J : E →ₗᵢ[ℂ] H) (x : H) : ‖proj J x‖ = ‖adj J x‖ := J.norm_map _

theorem norm_proj_le (J : E →ₗᵢ[ℂ] H) (x : H) : ‖proj J x‖ ≤ ‖x‖ := by
  rw [norm_proj_eq]; exact norm_adj_le J x

end Proj

/-! ### The limit operator -/

namespace Tower

variable (𝔗 : Tower) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem τ_tendsto : Tendsto (fun n => 𝔗.τ (n + 1)) atTop (𝓝 0) := by
  have hle : ∀ n, 𝔗.τ (n + 1) ≤ (1 / 2) ^ (n + 1) := fun n => 𝔗.τ_le_pow (n + 1)
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    exact this
  exact squeeze_zero (fun n => (𝔗.τ_pos _).le) hle hlim

omit [CompleteSpace H] in
/-- A vector of level `n` seen at a higher level `m`, with the accumulated defect
`Σ_{n<j≤m} τ_j ≤ 2τ_{n+1} − 2τ_{m+1}`. -/
private theorem exists_up' (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (n : ℕ) (v : 𝔗.K n) (m : ℕ) (hm : n ≤ m) :
    ∃ w : 𝔗.K m, J m w = J n v ∧
      ‖J m (𝔗.T m w) - J n (𝔗.T n v)‖ ≤ (2 * 𝔗.τ (n + 1) - 2 * 𝔗.τ (m + 1)) * ‖v‖ := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨v, rfl, by simp⟩
  | succ m hm ih =>
    obtain ⟨w, hw, hb⟩ := ih
    refine ⟨𝔗.V m w, by rw [hJ.comp, hw], ?_⟩
    have hnorm : ‖w‖ = ‖v‖ := by
      rw [← (J m).norm_map w, hw, (J n).norm_map]
    have h1 : ‖J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)) - J m (𝔗.T m w)‖ ≤ 𝔗.τ (m + 1) * ‖v‖ := by
      rw [← hJ.comp m (𝔗.T m w), ← map_sub, LinearIsometry.norm_map, ← hnorm]
      exact 𝔗.inter m w
    have h2 := norm_sub_le_norm_sub_add_norm_sub (J (m + 1) (𝔗.T (m + 1) (𝔗.V m w)))
      (J m (𝔗.T m w)) (J n (𝔗.T n v))
    have h3 : 2 * 𝔗.τ (m + 1 + 1) * ‖v‖ ≤ 𝔗.τ (m + 1) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by linarith [𝔗.τ_half (m + 1)]) (norm_nonneg v)
    linarith

/-- The operator `J_n T_n J_n*` on `H`, i.e. `T_n` extended by zero (the paper's `T̂_n` instead acts as
`T_n ⊗ 1 ⊗ ⋯ ⊗ 1` on each `K_m`, `m > n`; see the module docstring and DEVIATIONS.md, F1). -/
private theorem exists_compress (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (n : ℕ) :
    ∃ A : H →L[ℂ] H, (∀ x, ‖A x‖ ≤ ‖x‖) ∧ ∀ v, A (J n v) = J n (𝔗.T n v) := by
  refine ⟨(J n).toContinuousLinearMap ∘L 𝔗.T n ∘L adj (J n), ?_, ?_⟩
  · intro x
    have h3 := (𝔗.T n).le_of_opNorm_le (𝔗.norm_T_le_one n) (adj (J n) x)
    have h2 := norm_adj_le (J n) x
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]
    linarith
  · intro v
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, adj_J]

/-- Paper, §4 and (4): "T = lim T̂_n exists in norm and ‖T‖ ≤ 1, ‖T − T̂_n‖ ≤ 2τ_{n+1}" — here as the strong limit
of the compressions `J_m T_m J_m*`, with `‖T‖ ≤ 1` and `‖T(J_n b) − J_n(T_n b)‖ ≤ 2τ_{n+1}‖b‖`. -/
theorem exists_limit_op (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) :
    ∃ T : H →L[ℂ] H, ‖T‖ ≤ 1 ∧
      ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖ := by
  choose A hA hAJ using 𝔗.exists_compress J
  have key : ∀ n (v : 𝔗.K n) m, n ≤ m →
      ‖A m (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖ := by
    intro n v m hm
    obtain ⟨w, hw, hb⟩ := 𝔗.exists_up' J hJ n v m hm
    rw [← hw, hAJ]
    have : 0 ≤ 𝔗.τ (m + 1) * ‖v‖ := mul_nonneg (𝔗.τ_pos _).le (norm_nonneg v)
    linarith
  have hC : ∀ x, CauchySeq (fun m => A m x) := by
    intro x
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 3) (by linarith)
    have hs : Tendsto (fun n => 2 * 𝔗.τ (n + 1) * (‖x‖ + ε / 3)) atTop (𝓝 0) := by
      simpa using (𝔗.τ_tendsto.const_mul 2).mul_const (‖x‖ + ε / 3)
    obtain ⟨n, hn1, hn2⟩ :=
      ((hs.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))).and
        (eventually_ge_atTop N)).exists
    obtain ⟨v, hv⟩ := hN n hn2
    refine ⟨n, fun m hm => ?_⟩
    have hvn : ‖v‖ ≤ ‖x‖ + ε / 3 := by
      rw [← (J n).norm_map v]
      have := norm_sub_norm_le (J n v) x
      rw [norm_sub_rev] at this
      linarith
    have h1 := key n v m hm
    have h2 := hA m (x - J n v)
    have h3 := hA n (x - J n v)
    have h4 : 2 * 𝔗.τ (n + 1) * ‖v‖ ≤ 2 * 𝔗.τ (n + 1) * (‖x‖ + ε / 3) :=
      mul_le_mul_of_nonneg_left hvn (by linarith [𝔗.τ_pos (n + 1)])
    have h5 : A m x - A n x =
        A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v)) - A n (x - J n v) := by
      rw [map_sub, map_sub, hAJ]; abel
    rw [dist_eq_norm, h5]
    have h6 := norm_sub_le (A m (x - J n v) + (A m (J n v) - J n (𝔗.T n v))) (A n (x - J n v))
    have h7 := norm_add_le (A m (x - J n v)) (A m (J n v) - J n (𝔗.T n v))
    linarith
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hC x)
  let L : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun x y => by
        refine tendsto_nhds_unique (hf (x + y)) ?_
        simpa only [map_add] using (hf x).add (hf y)
      map_smul' := fun a x => by
        refine tendsto_nhds_unique (hf (a • x)) ?_
        simpa only [map_smul, RingHom.id_apply] using (hf x).const_smul a }
  have hL : ∀ x, ‖L x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    exact le_of_tendsto' (hf x).norm (fun m => hA m x)
  refine ⟨L.mkContinuous 1 hL, L.mkContinuous_norm_le zero_le_one hL, fun n v => ?_⟩
  refine le_of_tendsto ((hf (J n v)).sub_const (J n (𝔗.T n v))).norm ?_
  filter_upwards [eventually_ge_atTop n] with m hm using key n v m hm

private theorem aeval_chain (p : ℂ[X]) (n m : ℕ) (hm : n ≤ m) :
    ‖aeval (𝔗.T m) p‖ ≤
      ‖aeval (𝔗.T n) p‖ + 2 * (ell p * 𝔗.τ (n + 1)) - 2 * (ell p * 𝔗.τ (m + 1)) := by
  induction m, hm using Nat.le_induction with
  | base => linarith
  | succ m hm ih =>
    have h1 := 𝔗.aeval_le m p
    have h2 : ell p * 𝔗.τ (m + 1 + 1) ≤ ell p * (𝔗.τ (m + 1) / 2) :=
      mul_le_mul_of_nonneg_left (𝔗.τ_half (m + 1)) (ell_nonneg p)
    linarith

/-- What the Limit step uses about `T`: `‖q(T) − q(T̂_N)‖ ≤ (Σ i|q_i|)‖T − T̂_N‖ ≤ 2(Σ i|q_i|)τ_{N+1}`
(from (1) and (4)) restricted to `K_N` (`aeval_inter`), and the norm bound `‖q(T)‖ ≤ ‖q(T_N)‖ + 2(Σ i|q_i|)τ_{N+1}`
(`aeval_norm`). -/
structure IsLimit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (T : H →L[ℂ] H) : Prop where
  norm_le : ‖T‖ ≤ 1
  aeval_inter : ∀ n (p : ℂ[X]) (v : 𝔗.K n),
    ‖aeval T p (J n v) - J n (aeval (𝔗.T n) p v)‖ ≤ 2 * (ell p * 𝔗.τ (n + 1)) * ‖v‖
  aeval_norm : ∀ n (p : ℂ[X]), ‖aeval T p‖ ≤ ‖aeval (𝔗.T n) p‖ + 2 * (ell p * 𝔗.τ (n + 1))

omit [CompleteSpace H] in
theorem isLimit_of_inter (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J)
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (hi : ∀ n (v : 𝔗.K n), ‖T (J n v) - J n (𝔗.T n v)‖ ≤ 2 * 𝔗.τ (n + 1) * ‖v‖) :
    𝔗.IsLimit J T := by
  have hinter : ∀ n (p : ℂ[X]) (v : 𝔗.K n),
      ‖aeval T p (J n v) - J n (aeval (𝔗.T n) p v)‖ ≤ 2 * (ell p * 𝔗.τ (n + 1)) * ‖v‖ := by
    intro n p v
    have h1 : ‖T ∘L (J n).toContinuousLinearMap - (J n).toContinuousLinearMap ∘L 𝔗.T n‖ ≤
        2 * 𝔗.τ (n + 1) :=
      ContinuousLinearMap.opNorm_le_bound _ (by linarith [𝔗.τ_pos (n + 1)]) (fun w => hi n w)
    have h2 := norm_aeval_intertwine T (𝔗.T n) (J n).toContinuousLinearMap hT
      (𝔗.norm_T_le_one n) p
    have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (ell_nonneg p))
    have h4 := ContinuousLinearMap.le_of_opNorm_le _ h3 v
    calc _ ≤ ell p * (2 * 𝔗.τ (n + 1)) * ‖v‖ := h4
      _ = _ := by ring
  refine ⟨hT, hinter, fun n p => ?_⟩
  set C := ‖aeval (𝔗.T n) p‖ + 2 * (ell p * 𝔗.τ (n + 1)) with hCdef
  have hC : 0 ≤ C := by
    have := mul_nonneg (ell_nonneg p) (𝔗.τ_pos (n + 1)).le
    have := norm_nonneg (aeval (𝔗.T n) p)
    linarith
  have hlev : ∀ m, n ≤ m → ∀ v : 𝔗.K m, ‖aeval T p (J m v)‖ ≤ C * ‖J m v‖ := by
    intro m hm v
    have h1 := hinter m p v
    have h2 := ContinuousLinearMap.le_of_opNorm_le _ (𝔗.aeval_chain p n m hm) v
    have h3 := norm_sub_norm_le (aeval T p (J m v)) (J m (aeval (𝔗.T m) p v))
    rw [LinearIsometry.norm_map] at h3 ⊢
    rw [← hCdef] at h2
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  have hclosed : IsClosed {x : H | ‖aeval T p x‖ ≤ C * ‖x‖} :=
    isClosed_le (aeval T p).continuous.norm (continuous_const.mul continuous_norm)
  have hx : x ∈ closure {x : H | ‖aeval T p x‖ ≤ C * ‖x‖} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
    obtain ⟨v, hv⟩ := hN (max N n) (le_max_left _ _)
    refine ⟨J _ v, hlev _ (le_max_right _ _) v, ?_⟩
    rw [dist_eq_norm]
    linarith
  rwa [hclosed.closure_eq] at hx

theorem exists_limit (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) :
    ∃ T : H →L[ℂ] H, 𝔗.IsLimit J T := by
  obtain ⟨T, hT, hi⟩ := 𝔗.exists_limit_op J hJ
  exact ⟨T, 𝔗.isLimit_of_inter J hJ T hT hi⟩

/-! ### The Limit step and the Theorem -/

omit [CompleteSpace H] in
theorem J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (n k : ℕ) (v : 𝔗.K n) :
    J (n + k) (𝔗.up n k v) = J n v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up_succ]; exact (hJ.comp (n + k) _).trans ih

/-- `P_N a = a` for `a ∈ K_n ⊂ K_N`: `J_N* (J_n a) = a` seen in `K_N`. -/
theorem adj_J_up (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (n k : ℕ) (v : 𝔗.K n) :
    adj (J (n + k)) (J n v) = 𝔗.up n k v := by
  rw [← 𝔗.J_up J hJ n k v, adj_J]

/-- Paper: "δ_N → 0": `‖x − P_N x‖ → 0`. -/
theorem proj_tendsto (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (x : H) :
    Tendsto (fun N => ‖x - proj (J N) x‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hJ.dense x (ε / 2) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt ((norm_sub_proj_le (J n) x v).trans hv) (by linarith)

omit [CompleteSpace H] in
private theorem aeval_mem (T : H →L[ℂ] H) (M : Submodule ℂ H) (hinv : ∀ x ∈ M, T x ∈ M)
    (p : ℂ[X]) (x : H) (hx : x ∈ M) : aeval T p x ∈ M := by
  have hpow : ∀ j : ℕ, (T ^ j) x ∈ M := by
    intro j
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [pow_succ']
      exact hinv _ ih
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact M.add_mem hp hq
  | monomial j a =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact M.smul_mem a (hpow j)

omit [CompleteSpace H] in
private theorem exists_unit (M : Submodule ℂ H) (h : M ≠ ⊥) : ∃ x ∈ M, ‖x‖ = 1 := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  refine ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, M.smul_mem _ hx, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
    inv_mul_cancel₀ hpos.ne']

/-- **Limit step** (paper), at base level `b` (the paper's `n − 1`) and height `k` (`N = b + 1 + k`): if
`⟨q(T)ξ, ζ⟩ = 0` for all `q`, `‖ξ‖ = ‖ζ‖ = 1`, and `P_b ξ, P_b ζ` are within `1/8` of `ξ, ζ`, then
`µ_{b+1}/4 ≤ 2 δ_N` where `δ_N = ‖ξ − P_Nξ‖ + ‖ζ − P_Nζ‖`.  In the proof, `a = P_bξ`, `b = P_bζ` are
`adj (J b) ξ`, `adj (J b) ζ` seen in `K_b`, and `v = P_Nξ`, `w = P_Nζ` are `adj (J N) ξ`, `adj (J N) ζ` in `K_N`. -/
theorem limit_step (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (ξ ζ : H) (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1)
    (horth : ∀ q : ℂ[X], ⟪ζ, aeval T q ξ⟫_ℂ = 0) (b : ℕ)
    (hb1 : ‖ξ - proj (J b) ξ‖ ≤ 1 / 8) (hb2 : ‖ζ - proj (J b) ζ‖ ≤ 1 / 8) (k : ℕ) :
    𝔗.μ (b + 1) / 4 ≤
      2 * (‖ξ - proj (J (b + 1 + k)) ξ‖ + ‖ζ - proj (J (b + 1 + k)) ζ‖) := by
  -- a = P_b ξ, b = P_b ζ : 7/8 ≤ ‖a‖ ≤ 1
  have ha1 : ‖adj (J b) ξ‖ ≤ 1 := (norm_adj_le (J b) ξ).trans hξ.le
  have hb1' : ‖adj (J b) ζ‖ ≤ 1 := (norm_adj_le (J b) ζ).trans hζ.le
  have ha2 : 7 / 8 ≤ ‖adj (J b) ξ‖ := by
    have := norm_sub_norm_le ξ (ξ - proj (J b) ξ)
    rw [sub_sub_cancel, norm_proj_eq, hξ] at this
    linarith
  have hb2' : 7 / 8 ≤ ‖adj (J b) ζ‖ := by
    have := norm_sub_norm_le ζ (ζ - proj (J b) ζ)
    rw [sub_sub_cancel, norm_proj_eq, hζ] at this
    linarith
  -- v = P_N ξ, w = P_N ζ : ‖v‖, ‖w‖ ≤ 1
  have hv1 : ‖adj (J (b + 1 + k)) ξ‖ ≤ 1 := (norm_adj_le _ ξ).trans hξ.le
  have hw1 : ‖adj (J (b + 1 + k)) ζ‖ ≤ 1 := (norm_adj_le _ ζ).trans hζ.le
  -- ‖v − a‖ ≤ 1/8 in K_N:  v − a = P_N (ξ − P_b ξ)
  have hup : ∀ x : H, adj (J (b + 1 + k)) (proj (J b) x) =
      𝔗.up (b + 1) k (𝔗.V b (adj (J b) x)) := by
    intro x
    rw [proj, ← hJ.comp b, 𝔗.adj_J_up J hJ (b + 1) k]
  have hva : ‖adj (J (b + 1 + k)) ξ - 𝔗.up (b + 1) k (𝔗.V b (adj (J b) ξ))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb1
  have hwb : ‖adj (J (b + 1 + k)) ζ - 𝔗.up (b + 1) k (𝔗.V b (adj (J b) ζ))‖ ≤ 1 / 8 := by
    rw [← hup, ← map_sub]
    exact (norm_adj_le _ _).trans hb2
  -- Fibers: the family A_s and C with Re⟨Cv, w⟩ ≥ µ/2
  obtain ⟨A, hA, hC⟩ := 𝔗.fibers b k _ _ ha1 ha2 hb1' hb2' _ _ hva hwb
  -- Splitting: A' ∈ I₁(T_N) with ‖A' − C‖ ≤ ρ_N
  obtain ⟨A', hA', hAC⟩ := 𝔗.splitting (b + 1) k A hA
  -- A' = q(T_N), q = z² p, Σ(i+1)|p_i| ≤ L_N
  obtain ⟨p, hp, hpL⟩ := (Lconst_spec (𝔗.T (b + 1 + k))).2 A' hA'
  have hellq : ell (X ^ 2 * p) ≤ 2 * Lconst (𝔗.T (b + 1 + k)) := (ell_X2_mul_le p).trans (by linarith)
  -- Paper, Limit: "(1), (4) give ‖q(T) − Â‖ ≤ 4 L_N τ_{N+1} ≤ γ_{N+1}" (here on K_N)
  have hγ : 2 * (ell (X ^ 2 * p) * 𝔗.τ (b + 1 + k + 1)) ≤ 𝔗.gam (b + 1 + k + 1) := by
    rw [gam_succ]
    have h1 := mul_le_mul_of_nonneg_right hellq (𝔗.τ_pos (b + 1 + k + 1)).le
    have h2 : 0 ≤ Lconst (𝔗.T (b + 1 + k)) * 𝔗.τ (b + 1 + k + 1) :=
      mul_nonneg (by linarith [one_le_Lconst (𝔗.T (b + 1 + k))]) (𝔗.τ_pos _).le
    linarith
  have hγ1 := 𝔗.gam_le (b + 1 + k)
  -- ‖q(T)‖ ≤ ‖Â‖ + γ_{N+1} ≤ 2
  have hqT : ‖aeval T (X ^ 2 * p)‖ ≤ 2 := by
    have h1 := hT.aeval_norm (b + 1 + k) (X ^ 2 * p)
    rw [← hp] at h1
    linarith [hA'.2]
  have hinter := hT.aeval_inter (b + 1 + k) (X ^ 2 * p) (adj (J (b + 1 + k)) ξ)
  rw [← hp] at hinter
  -- ⟨q(T)ξ, ζ⟩ = ⟨q(T)ξ, ζ − w⟩ + ⟨q(T)(ξ − v), w⟩ + ⟨(q(T) − Â)v, w⟩ + ⟨(A' − C)v, w⟩ + ⟨Cv, w⟩
  have hid : ⟪ζ, aeval T (X ^ 2 * p) ξ⟫_ℂ =
      ⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T (X ^ 2 * p) ξ⟫_ℂ +
      ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
        aeval T (X ^ 2 * p) (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ +
      ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
        aeval T (X ^ 2 * p) (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
          J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ +
      ⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ +
      ⟪adj (J (b + 1 + k)) ζ, 𝔗.Cop (b + 1) k A (adj (J (b + 1 + k)) ξ)⟫_ℂ := by
    rw [sub_apply, inner_sub_right (𝕜 := ℂ) (adj (J (b + 1 + k)) ζ),
      ← (J (b + 1 + k)).inner_map_map (adj (J (b + 1 + k)) ζ) (A' _)]
    simp only [inner_sub_left, inner_sub_right, map_sub]
    ring
  -- the four error terms
  have e1 : ‖⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T (X ^ 2 * p) ξ⟫_ℂ‖ ≤
      ‖ζ - proj (J (b + 1 + k)) ζ‖ * 2 := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have := (aeval T (X ^ 2 * p)).le_of_opNorm_le hqT ξ
    rwa [hξ, mul_one] at this
  have e2 : ‖⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 2 * p) (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ‖ ≤
      1 * (2 * ‖ξ - proj (J (b + 1 + k)) ξ‖) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(J _).norm_map]; exact hw1
    · exact (aeval T (X ^ 2 * p)).le_of_opNorm_le hqT _
  have e3 : ‖⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 2 * p) (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
        J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ‖ ≤ 1 * (𝔗.gam (b + 1 + k + 1) * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) zero_le_one)
    · rw [(J _).norm_map]; exact hw1
    · refine hinter.trans ?_
      exact mul_le_mul hγ hv1 (norm_nonneg _) (𝔗.gam_nonneg _)
  have e4 : ‖⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ‖ ≤
      1 * (𝔗.rho (b + 1) k * 1) := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul hw1 ?_ (norm_nonneg _) zero_le_one)
    exact ((A' - 𝔗.Cop (b + 1) k A).le_opNorm _).trans
      (mul_le_mul hAC hv1 (norm_nonneg _) ((norm_nonneg _).trans hAC))
  -- ρ_N + γ_{N+1} = Σ_{b+1 < m ≤ N+1} γ_m ≤ µ_{b+1}/4
  have hρ : 𝔗.rho (b + 1) k + 𝔗.gam (b + 1 + k + 1) ≤ 𝔗.μ (b + 1) / 4 := by
    have h := 𝔗.sum_gam_le (b + 1) (k + 1)
    rw [Finset.sum_range_succ, show b + 1 + 1 + k = b + 1 + k + 1 by ring] at h
    have : (0 : ℝ) < (1 / 2) ^ (k + 1 + 2) := by positivity
    rw [rho]
    nlinarith [𝔗.μ_pos (b + 1)]
  -- combine: 0 = Re⟨q(T)ξ, ζ⟩ ≥ µ/2 − ρ_N − γ_{N+1} − 2δ_N
  have h0 := horth (X ^ 2 * p)
  rw [hid] at h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re] at hre
  have r1 := Complex.abs_re_le_norm
    ⟪ζ - J (b + 1 + k) (adj (J (b + 1 + k)) ζ), aeval T (X ^ 2 * p) ξ⟫_ℂ
  have r2 := Complex.abs_re_le_norm ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 2 * p) (ξ - J (b + 1 + k) (adj (J (b + 1 + k)) ξ))⟫_ℂ
  have r3 := Complex.abs_re_le_norm ⟪J (b + 1 + k) (adj (J (b + 1 + k)) ζ),
      aeval T (X ^ 2 * p) (J (b + 1 + k) (adj (J (b + 1 + k)) ξ)) -
        J (b + 1 + k) (A' (adj (J (b + 1 + k)) ξ))⟫_ℂ
  have r4 := Complex.abs_re_le_norm
    ⟪adj (J (b + 1 + k)) ζ, (A' - 𝔗.Cop (b + 1) k A) (adj (J (b + 1 + k)) ξ)⟫_ℂ
  rw [abs_le] at r1 r2 r3 r4
  linarith [r1.1, r2.1, r3.1, r4.1]

/-- **The Theorem, for any tower**: the limit operator `T` on `H` has no closed invariant subspace
other than `{0}` and `H` (with `H = ℓ²` this is Theorem 1.1, `Minimal.Main`). -/
theorem no_invariant_subspace (J : ∀ n, 𝔗.K n →ₗᵢ[ℂ] H) (hJ : IsEmbed 𝔗.V J) (T : H →L[ℂ] H)
    (hT : 𝔗.IsLimit J T) (M : Submodule ℂ H) (hM : IsClosed (M : Set H))
    (hinv : ∀ x ∈ M, T x ∈ M) : M = ⊥ ∨ M = ⊤ := by
  -- "Let M be a closed subspace of ℓ² invariant under T, {0} ≠ M ≠ ℓ²; take unit vectors ξ ∈ M, ζ ⊥ M"
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hbot, htop⟩ := hcon
  have : CompleteSpace M := hM.completeSpace_coe
  have horth : Mᗮ ≠ ⊥ := fun h => htop (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨ξ, hξM, hξ⟩ := exists_unit M hbot
  obtain ⟨ζ, hζM, hζ⟩ := exists_unit Mᗮ horth
  -- "then ⟨q(T)ξ, ζ⟩ = 0 for all polynomials q"
  have hq : ∀ q : ℂ[X], ⟪ζ, aeval T q ξ⟫_ℂ = 0 := fun q =>
    Submodule.inner_left_of_mem_orthogonal (aeval_mem T M hinv q ξ hξM) hζM
  -- "Fix n ≥ 1 with a = P_{n−1}ξ, b = P_{n−1}ζ within 1/8 of ξ, ζ"
  have h1 := 𝔗.proj_tendsto J hJ ξ
  have h2 := 𝔗.proj_tendsto J hJ ζ
  obtain ⟨b, hb⟩ := ((h1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8))).and
    (h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1 / 8)))).exists
  -- "≥ µ/4 − δ_N > 0 for large N, a contradiction"
  have hμ := 𝔗.μ_pos (b + 1)
  have hshift : Tendsto (fun k : ℕ => b + 1 + k) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun n => ⟨n, fun k hk => by omega⟩
  have h3 : Tendsto (fun k => 2 * (‖ξ - proj (J (b + 1 + k)) ξ‖ + ‖ζ - proj (J (b + 1 + k)) ζ‖))
      atTop (𝓝 0) := by
    have := ((h1.comp hshift).add (h2.comp hshift)).const_mul 2
    simpa [Function.comp_def] using this
  have h4 := ge_of_tendsto' h3 fun k => 𝔗.limit_step J hJ T hT ξ ζ hξ hζ hq b hb.1.le hb.2.le k
  linarith

end Tower

end IspMinimal
