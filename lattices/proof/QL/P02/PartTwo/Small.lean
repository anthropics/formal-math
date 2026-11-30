/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
public import QL.Cited.Mic08.Exact
import QL.Close.Words.Shapes
public import QL.P02.PartTwo.Texts
import QL.P02.Haar.Hom
import QL.P02.Hidden
import QL.P02.Cut.Filtration
import QL.Prob.Test.Solvers
import QL.Num.Logs.Basic
public import QL.LinAlg.Euclid.Norm

/-! # Paper 2, first paragraph of Part 2: small dimensions

The exact problems are solved in a fixed dimension, and there the factors of the reductions are at least `1`; so the
programs solve the problem exactly in the dimensions below `nZero`. -/

public section

namespace QL.P02

open Common End Mic08 Real Matrix Euclid Submodule

/-! ## The exact problems -/

/-- An exact solution of the problem `i`. -/
@[expose] noncomputable def exactFive {n : ℕ} :
    Fin 5 → RatMatrix n n × RatVector n × List (RatVector n) →
      RatVector n ⊕ (Fin n → RatVector n)
  | 0 => fun x => .inl (exactSVP x.1)
  | 1 => fun x => .inr (exactSIVP x.1)
  | 2 => fun x => .inr (exactSMP x.1)
  | 3 => fun x => .inl (exactSAP x.1 x.2.2)
  | 4 => fun x => .inl (exactCVP x.1 x.2.1)

theorem exactFive_sol {n : ℕ} (hn : 1 ≤ n) :
    ∀ i x, (latticeProblem n 1 i).IsInstance x → (latticeProblem n 1 i).IsSolution x (exactFive i x)
  | 0, _, h => ⟨_, rfl, exactSVP_sol h hn⟩
  | 1, _, h => ⟨_, rfl, exactSIVP_sol h⟩
  | 2, _, h => ⟨_, rfl, exactSMP_sol h⟩
  | 3, _, h => ⟨_, rfl, exactSAP_sol h⟩
  | 4, x, h => ⟨_, rfl, exactCVP_sol h x.2.1⟩

theorem isBasis_of_five {n : ℕ} {γ : ℝ} : ∀ i x, (latticeProblem n γ i).IsInstance x → Common.HasIndependentColumns x.1
  | 0, _, h | 1, _, h | 2, _, h | 4, _, h => h
  | 3, _, h => h.1

theorem poly_exactFive {Γ : Ctx} {n : Γ.ι → ℕ}
    {x : ∀ j, RatMatrix (n j) (n j) × RatVector (n j) × List (RatVector (n j))}
    (h2 : PBd Γ fun j => 2 ^ n j) (hx : Poly Γ x) (b : ∀ j, Common.HasIndependentColumns (x j).1) :
    ∀ i, Poly Γ fun j => exactFive i (x j) :=
  have hn : PolyU Γ n := hx.fst.enum_of_matrix.un
  fun
  | 0 => .inl (poly_exactSVP hn hn h2 hx.fst b)
  | 1 => .inr (poly_exactSMP hn hn h2 hx.fst b)
  | 2 => .inr (poly_exactSMP hn hn h2 hx.fst b)
  | 3 => .inl (poly_exactSAP hn hn h2 hx.fst b hx.snd.snd)
  | 4 => .inl (poly_exactCVP hn hn h2 hx.fst b hx.snd.fst)

/-- First paragraph of Part 2: the problem `i` in the dimensions below `C`. -/
theorem exists_small (C : ℕ) (i : Fin 5) : ∃ᵈ s : Made, ∀ n, 1 ≤ n → n < C →
    s.oalg.Solves 0 () (latticeProblem n 1 i) 1 ∧
      ∀ x, (latticeProblem n 1 i).IsInstance x → s.oalg.NoCoin 0 ((), x) := by
  let A (k : {n // 1 ≤ n ∧ n < C}) := latticeProblem k.1 1 i
  let Γ := posed (fun _ => 0) (fun _ => ()) A
  have input : Poly Γ fun j => (UnaryNumber.mk 0, (), j.2.1) := .given
  have time : Poly Γ fun j => exactFive i j.2.1 :=
    poly_exactFive ((PBd.const (2 ^ C)).of_le fun j : Γ.ι => Nat.pow_le_pow_right two_pos j.1.2.2.le) input.snd.snd
      (fun j => isBasis_of_five i _ j.2.2) i
  obtain ⟨s, solves⟩ := time.exists_solves fun j => exactFive_sol j.1.2.1 i _ j.2.2
  exact ⟨s, fun n pos lt => ⟨(solves ⟨n, pos, lt⟩).1, fun x hx => ((solves ⟨n, pos, lt⟩).2 x hx).1⟩⟩

/-- A lattice vector lies in the span of those vectors `u i` that attain the minima and are not longer. -/
private theorem mem_span_short {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Submodule ℤ E} {n : ℕ} {u : Fin n → E} (indep : LinearIndependent ℝ u) (dim : Module.finrank ℝ E = n)
    (mem : ∀ i, u i ∈ L) (le : ∀ i, ‖u i‖ ≤ successiveMinimum L (i + 1)) {x : E} (hx : x ∈ L) :
    x ∈ spanOfShort u ‖x‖ := by
  by_contra outside
  have sub {k} {f : Fin k → Fin n} (short : ∀ i, ‖u (f i)‖ ≤ ‖x‖) : x ∉ span ℝ (Set.range (u ∘ f)) := by
    refine fun hx => outside (span_mono ?_ hx)
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, short i, rfl⟩
  by_cases all : ∀ i, ‖u i‖ ≤ ‖x‖
  · have top : span ℝ (Set.range u) = ⊤ :=
      eq_top_of_finrank_eq (by rw [finrank_span_eq_card indep, dim, Fintype.card_fin])
    exact sub (f := id) all (top ▸ mem_top)
  · obtain ⟨j, long, first⟩ :=
      WellFounded.has_min wellFounded_lt {i : Fin n | ‖x‖ < ‖u i‖} (by simpa [Set.Nonempty] using all)
    have short (i : Fin j) : ‖u (i.castLE j.2.le)‖ ≤ ‖x‖ := not_lt.1 fun long => first _ long i.2
    exact long.not_ge ((le j).trans
      (lam_succ_le (fun _ => mem _) (indep.comp _ (Fin.castLE_injective _)) short hx (sub short) le_rfl))

theorem minima_of_smp : ExactMinima := fun n B v ⟨⟨mem, indep⟩, le⟩ => by
  refine ⟨⟨mem, indep⟩, fun x hx => ?_⟩
  simp only [one_mul] at le ⊢
  exact mem_span_short (linearIndependent_pt.2 indep) (by simp) mem le hx

namespace Rand

variable {n N : ℕ} {H : IMat n} {g g' δ : ℚ} {B : QMat n}

/-! ## The factors are at least `1` -/

/-- A positive success probability on `𝒲_n` gives a solution for a matrix in the support. -/
private theorem exists_of_success {β : Type} {𝒪 : RandomFunction (QMat n) fun _ => β} {A : Search (QMat n) fun _ => β}
    (pos : 0 < δ) (h : δ ≤ 𝒪.success A (randomLattice n)) : ∃ H ∈ (WnZ n).support, ∃ y, A.IsSolution (ratM H) y := by
  by_contra! unsolved
  refine (((Rat.cast_pos (K := ℝ)).2 pos).trans_le (h.trans_eq (success_Wn ..))).not_ge (PMF.ex_le fun H hH => ?_)
  exact (wins_eq_zero (unsolved H hH) _).le

/-- A bound for `n det H`, for `H` in the support of `𝒲_n` and `n ≤ N`. -/
@[expose] def cLow (N : ℕ) : ℕ := N * (2 * dilation N ^ N)

private theorem det_le_cLow (one : 1 ≤ n) (hn : n ≤ N) (h : H ∈ (WnZ n).support) : (n : ℝ) * H.det ≤ cLow N := by
  have scale_le : dilation n ^ n ≤ dilation N ^ N := by logs [dilation, n * n ≤ N * N]
  grw [((mem_support_WnZ one).1 h).2.cast.2.le]
  exact_mod_cast Nat.mul_le_mul hn (Nat.mul_le_mul_left 2 scale_le)

section
variable (hn : 1 ≤ n) (hg : 0 < g) (h : IsHermiteForm H)
include hn h

private theorem nd_mem : 1 ≤ normalizedDet (latI H) ∧ normalizedDet (latI H) ≤ H.det := by
  have one_le_det : (1 : ℝ) ≤ H.det := mod_cast h.det_pos
  have pow_eq : normalizedDet (latI H) ^ n = H.det := (nd_latI_pow h.det_ne_zero).trans (abs_of_pos (by linarith))
  have one_le : 1 ≤ normalizedDet (latI H) :=
    (one_le_pow_iff_of_nonneg (nd_latI_pos h.det_ne_zero).le (by omega)).1 (pow_eq ▸ one_le_det)
  exact ⟨one_le, pow_eq ▸ le_self_pow₀ one_le (by omega)⟩

omit hn in
private theorem norm_col_le (j) : ‖(WithLp.toLp 2 ((realM H).col j) : Vec (Fin n))‖ ≤ n * H.det := by
  have det_pos : (0 : ℝ) < H.det := mod_cast h.det_pos
  have entry_le i : |(H i j : ℝ)| ≤ H.det := mod_cast h.abs_le_det i j
  grw [PiLp.norm_le_sqrt_card_mul det_pos.le entry_le, Fintype.card_fin, sqrt_natCast_le]

include hg

/-- This holds because a nonzero integer vector has norm at least `1`. -/
private theorem ShortIn.one_le {u} (ne : u ≠ 0) (s : ShortIn g H u) : (1 : ℝ) ≤ n * H.det * g := by
  obtain ⟨one_le_nd, nd_le⟩ := nd_mem hn h
  calc (1 : ℝ) ≤ ‖toSpace u‖ := one_le_norm_of_mem_intLat (latI_le_intLat H (lat_ratM H ▸ s.1)) (vecR_ne_zero ne)
    _ ≤ g * normalizedDet (latI H) := lat_ratM H ▸ s.2
    _ ≤ _ := by logs

/-- This holds because a nonzero dual vector has a nonzero integer inner product with a column. -/
private theorem ShortDual.one_le {u} (ne : u ≠ 0) (s : ShortDual g H u) : (1 : ℝ) ≤ n * H.det * g := by
  have det_pos : (0 : ℝ) < H.det := mod_cast h.det_pos
  rw [ShortDual, lat_ratM] at s
  obtain ⟨j, hj⟩ := exists_one_le_mul (Λ := dual (latI H)) (indep_col_iff.2 (det_realM_ne h.det_ne_zero))
    (fun j => (full_latI h.det_ne_zero).isLattice.dual_dual.symm ▸ col_mem_latM _ j) s.1 (vecR_ne_zero ne)
  have short : ‖toSpace u‖ ≤ g := s.2.trans (div_le_self (by positivity) (nd_mem hn h).1)
  exact hj.trans (mul_le_mul (norm_col_le h j) short (norm_nonneg _) (by positivity))

end

theorem one_le_of_HSVP (hn : 1 ≤ n) (le : n ≤ N) (hg : 0 < g) (pos : 0 < δ)
    {𝒪 : RandomFunction (QMat n) fun _ => QVec n} (h : δ ≤ 𝒪.success (HSVP n g) (randomLattice n)) :
    (1 : ℝ) ≤ cLow N * g := by
  obtain ⟨H, hH, _, sol⟩ := exists_of_success pos h
  grw [← det_le_cLow hn le hH]
  exact ShortIn.one_le hn hg ((mem_support_WnZ hn).1 hH).1 sol.2.1 ⟨sol.1, sol.2.2⟩

theorem one_le_of_hermiteSVPOrDual (hn : 1 ≤ n) (le : n ≤ N) (hg : 0 < g) (pos : 0 < δ)
    {𝒪 : RandomFunction (QMat n) fun _ => QVec n × Bool} (h : δ ≤ 𝒪.success (HermiteSVPOrDual n g) (randomLattice n)) :
    (1 : ℝ) ≤ cLow N * g := by
  obtain ⟨H, hH, ⟨u, b⟩, sol⟩ := exists_of_success pos h
  obtain ⟨ne, short⟩ := sol_hermiteSVPOrDual_iff.1 sol
  have hermite := ((mem_support_WnZ hn).1 hH).1
  grw [← det_le_cLow hn le hH]
  cases b
  exacts [ShortIn.one_le hn hg hermite ne short, ShortDual.one_le hn hg hermite ne short]

theorem one_le_of_primalDualPair (hn : 1 ≤ n) (pos : 0 < δ)
    {𝒪 : RandomFunction (QMat n) fun _ => QVec n × (Fin n → QVec n)}
    (h : δ ≤ 𝒪.success (PrimalDualPair n g g') (randomLattice n)) : 1 ≤ g * g' :=
  have ⟨_, hH, _, sol⟩ := exists_of_success pos h
  one_le_of_pair ((mem_support_WnZ hn).1 hH).1.det_ne_zero sol

/-! ## An exact solution of `SMP` serves for all problems -/

private theorem one_add_pow_sub_one_le {ε : ℝ} {r : ℕ} (hε : 0 < ε) (small : n * ε ≤ 0.001) (le : r ≤ n) :
    (1 + ε) ^ r - 1 ≤ 0.009 :=
  calc (1 + ε) ^ r - 1 ≤ (1 + ε) ^ n - 1 := by gcongr; linarith
    _ ≤ 2 * (n * ε) := Real.one_add_pow_sub_one_le hε.le (by linarith)
    _ ≤ 0.009 := by linarith

/-- An exact solution for the filtration by minima approximates the smoothing filtration within `√(2n)`. -/
private theorem filtered_of_minima {v} {ε γ : ℝ} (hB : Common.HasIndependentColumns B) (hε : 0 < ε)
    (small : n * ε ≤ 0.001) (hγ : √(2 * n) ≤ γ) (h : (MinimaFiltration n 1).IsSolution B v) :
    (SmoothingFiltration n ε γ).IsSolution B v := by
  refine ⟨h.1, fun s hs x hx => ?_⟩
  have lattice : IsDiscreteLattice (Common.latticeOf B) := Common.isLat_latP B
  obtain ⟨⟨sub, smooth⟩, -⟩ := isGreatest_smoothTerm hε lattice hs
  have rank_le : latticeRank (smoothTerm ε (Common.latticeOf B) s) ≤ n := (lattice.rk_mono sub).trans_eq hB.rk_latP
  obtain zero | rank_pos := (latticeRank (smoothTerm ε (Common.latticeOf B) s)).eq_zero_or_pos
  · rw [(lattice.mono sub).rk_eq_zero_iff.1 zero, mem_bot] at hx
    exact hx ▸ zero_mem _
  have spanned := smooth.span_short hε hs (lattice.mono sub) rank_pos (one_add_pow_sub_one_le hε small rank_le)
  refine span_le.2 ?_ (spanned.ge (subset_span hx))
  rintro y ⟨hy, short⟩
  refine spanLe_mono' _ ?_ (h.2 y (sub hy))
  grw [one_mul, short, ← hγ, rank_le]

theorem minima_exact {x : ℝ} (hB : Common.HasIndependentColumns B) (hx : 1 ≤ x) :
    (MinimaFiltration n x).IsSolution B (exactSMP B) :=
  minima_mono (minima_of_smp n B _ (exactSMP_sol hB)) hx

theorem sivp_exact {x : ℝ} (hB : Common.HasIndependentColumns B) (hx : 1 ≤ x) : (SIVP n x).IsSolution B (exactSMP B) :=
  sivp_mono (exactSIVP_sol hB) hx

theorem pairs_exact (hn : 2 ≤ n) (lt : n < nZero) (pos : 0 < δ) (le' : δ ≤ 1) (one : 1 ≤ g * g')
    (hB : Common.HasIndependentColumns B) :
    (SmoothingFiltration n ((δ / n) ^ cPair) (cPair * √n * g * g')).IsSolution B (exactSMP B) ∧
      (MinimaFiltration n (cPair * √(n * logb 2 (n / δ)) * g * g')).IsSolution B (exactSMP B) := by
  have ε_le : ((δ : ℝ) / n) ^ cPair ≤ 2⁻¹ ^ 20 := by logs [cPair]
  have n_le : (n : ℝ) ≤ 1000 := mod_cast lt.le
  have one_le : (1 : ℝ) ≤ g * g' := mod_cast one
  simp only [mul_assoc _ (g : ℝ)]
  generalize (g * g' : ℝ) = x at one_le
  exact ⟨filtered_of_minima hB (by positivity) (by grw [n_le, ε_le]; norm_num)
    (by logs [cPair]) (minima_exact hB le_rfl), minima_exact hB (by logs [cPair, 1 ≤ logb 2 (n / δ)])⟩

/-! ## The case distinction on the dimension, and the closing for all texts -/

open Alg

/-- The constant `C` of Theorem B and Corollaries 16.4, 16.6. -/
@[expose] def cB : ℕ := 2 ^ 32

/-- The constant of Theorem B for all dimensions. -/
@[expose] def cAll : ℕ := cB + cLow nZero ^ 2

/-- The constant `C` serves for the dimensions `n ≥ n₀`. -/
structure Fit (n₀ C : ℕ) : Prop where
  two : 2 ≤ n₀
  le : cB ≤ C
  low : n₀ < nZero → cLow nZero ^ 2 ≤ C

theorem fit_cB : Fit cB cB := ⟨by decide, le_rfl, fun h => absurd h (by decide)⟩

theorem fit_cAll : Fit 2 cAll := ⟨le_rfl, le_self_add, fun _ => le_add_self⟩

theorem pos_of_le {c : ℚ} (hc : 0 < c) (le : c * 2⁻¹ ^ n ≤ δ) : 0 < δ :=
  lt_of_lt_of_le (by positivity) le

variable {n₀ C : ℕ}

theorem Fit.one_le_of_cLow (hC : Fit n₀ C) (hn : n₀ ≤ n) (lt : n < nZero) (hg : 0 < g)
    (h : 1 ≤ n → (1 : ℝ) ≤ cLow nZero * g) : (1 : ℝ) ≤ C * √n * g := by
  have one_le_n : 1 ≤ n := one_le_two.trans (hC.two.trans hn)
  have low_le : (cLow nZero : ℝ) ≤ C := by
    have low := hC.low (hn.trans_lt lt)
    generalize cLow nZero = c at low ⊢
    exact_mod_cast (Nat.le_self_pow two_ne_zero c).trans low
  logs [h one_le_n]

theorem Fit.one_le_pm (hC : Fit n₀ C) (hn : n₀ ≤ n) (lt : n < nZero) (hg : 0 < g) (pos : 0 < δ)
    {𝒪 : RandomFunction (QMat n) fun _ => QVec n × Bool} (h : δ ≤ 𝒪.success (HermiteSVPOrDual n g) (randomLattice n)) :
    (1 : ℝ) ≤ C * √n * g :=
  hC.one_le_of_cLow hn lt hg fun one_le_n => one_le_of_hermiteSVPOrDual one_le_n lt.le hg pos h

theorem Fit.one_le_hsvp (hC : Fit n₀ C) (hn : n₀ ≤ n) (lt : n < nZero) (hg : 0 < g) (pos : 0 < δ) (le : δ ≤ 1)
    {𝒪 : RandomFunction (QMat n) fun _ => QVec n} (h : δ ≤ 𝒪.success (HSVP n g) (randomLattice n)) :
    (1 : ℝ) ≤ C * √n ^ 3 * √(logb 2 (n / δ)) * g ^ 2 := by
  have two_le_n : 2 ≤ n := hC.two.trans hn
  have low : (cLow nZero : ℝ) ^ 2 ≤ C := (Nat.cast_pow ..).symm.trans_le (Nat.cast_le.2 (hC.low (hn.trans_lt lt)))
  logs [one_le_of_HSVP (one_le_two.trans two_le_n) lt.le hg pos h, low, 1 ≤ logb 2 (n / δ)]

/-- The factor of Theorem B (b) is at least `1`. -/
theorem one_le_sameFactor (hn : 2 ≤ n) (hC : 1 ≤ C) {γ : ℚ} (hγ : 1 ≤ γ) :
    (1 : ℝ) ≤ C * √n ^ 3 * √(logb 2 n) * γ ^ 2 := by logs [1 ≤ logb 2 n]

/-- The closing for a text `t` that wins in large dimensions. -/
theorem finds_orElse {α β V : Type} [Enc α] [Enc β] [Enc V] {P : PolyOracleProgram} {u k : ℕ} {a : α} (y : QMat n → V)
    {t : QMat n → Alg (AskM n β) (Option V)} {𝒮 : Set (RandomFunction (QMat n) fun _ => β)}
    {A A' : Search (QMat n) fun _ => V} {ok : QMat n → Prop} {Q : ℕ∞}
    (h : ∀ B, Common.HasIndependentColumns B → Carries P u (a, B) (ansBd k) (orElse n (y B) (t B)))
    (small : n < nZero → ∀ 𝒪 ∈ 𝒮, ∀ B, A'.IsInstance B → A'.IsSolution B (y B))
    (clip : nZero ≤ n → ∀ 𝒪 ∈ 𝒮, 𝒪.clip (ansBd k) ∈ 𝒮) (wins : nZero ≤ n → ∀ B, A'.IsInstance B → Wins (t B) 𝒮 A B)
    (sub : ∀ B, A'.IsInstance B → ∀ v, A.IsSolution B v → A'.IsSolution B v)
    (asks : nZero ≤ n → ∀ B, A'.IsInstance B → ∀ ans, (t B).Asks ans (Sum.elim ⊤ ok) ∧
      (t B).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ Q := by exact fun _ _ _ _ => ⟨asks_top, le_top⟩)
    (basis : ∀ B, A'.IsInstance B → Common.HasIndependentColumns B := by exact fun _ => id)
    (untold : P.Untold := by exact rfl) :
    End.Finds P u a 𝒮 A' (1 - 2⁻¹ ^ n) ok Q ∧ Follows P u a k t := by
  refine ⟨finds_of_rarely (by simp) (fun B hB => h B (basis B hB)) (fun 𝒪 mem B hB => ?_) fun B hB => ?_, untold,
    fun B hB => ⟨(h B hB).halts, fun large => by simpa only [orElse, large.not_gt, ite_false] using (h B hB).executes⟩⟩
  all_goals
    unfold orElse
    split_ifs with lt
  · exact .pure fun bad => bad ⟨_, rfl, small lt 𝒪 mem B hB⟩
  · have large := not_lt.1 lt
    have clipped : RandomFunction.clip (ansBd k) '' 𝒮 ⊆ 𝒮 := Set.image_subset_iff.2 (clip large)
    exact (wins large B hB).mono clipped (fun _ bad ⟨v, e, hv⟩ => bad ⟨v, e, sub B hB v hv⟩) (by simp)
  · exact fun _ => ⟨.pure, zero_le⟩
  · exact asks (not_lt.1 lt) B hB

theorem clip_Wn {β : Type} [Enc β] {A : Search (QMat n) fun _ => β} {bd} (h : A.Fits bd)
    (inst : ∀ x, Common.HasIndependentColumns x → A.IsInstance x := by exact fun _ => id) (hn : nZero ≤ n) :
    ∀ 𝒪 ∈ {𝒪 : RandomFunction _ _ | δ ≤ 𝒪.success A (randomLattice n)},
      𝒪.clip bd ∈ {𝒪 : RandomFunction _ _ | δ ≤ 𝒪.success A (randomLattice n)} :=
  fun 𝒪 m => le_of_le_of_eq m (h.success_clip 𝒪 fun x hx => inst x (isBasis_of_mem_support_Wn hn x hx)).symm

theorem fits_SIVP_ansBd {γ : ℚ} : (SIVP n γ).Fits (ansBd (leafCount γ)) :=
  (fits_SIVP (le_two_pow_leafCount γ)).mono fun _ _ => le_ansBd ..

section
variable {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, QMat (n i)}

private theorem pbd_two_pow_small : PBd (Γ.sub fun i => n i < nZero) fun p => 2 ^ n p.1 :=
  (PBd.const (2 ^ nZero)).of_le fun p => Nat.pow_le_pow_right two_pos p.2.le

/-- In small dimensions, an exact solution of `SMP` is computed in polynomial time. -/
theorem poly_exactSMP_small (hB : Poly Γ B) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    Poly (Γ.sub fun i => n i < nZero) fun p => exactSMP (B p.1) := by poly [poly_exactSMP, pbd_two_pow_small]

/-- The same for `SVP`. -/
theorem poly_exactSVP_small (hB : Poly Γ B) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    Poly (Γ.sub fun i => n i < nZero) fun p => exactSVP (B p.1) := by poly [poly_exactSVP, pbd_two_pow_small]

end

/-- One program for each text of Part 2, with the exact solution `y` in small dimensions; answers are read up to the
size `ansBd k`. -/
theorem exists_carries {V : ℕ → Type} [∀ n, Enc (V n)] [∀ n, Enc.Injective (V n)] (y : ∀ n, QMat n → V n)
    (exact : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, QMat (n i)}, Poly Γ B → (∀ i, Common.HasIndependentColumns (B i)) →
      Poly (Γ.sub fun i => n i < nZero) fun p => y _ (B p.1))
    {ι : Type} {n u k : ι → ℕ} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Dec (β i)]
    {a : ∀ i, α i} {B : ∀ i, QMat (n i)} {t : ∀ i, Alg (AskM (n i) (β i)) (Option (V (n i)))}
    (basis : ∀ i, Common.HasIndependentColumns (B i))
    (hk : Given (told u fun i => (a i, B i)) u a B → PolyU (told u fun i => (a i, B i)) k)
    (dec : PolyFin (told u fun i => (a i, B i)) n → PolyDec (told u fun i => (a i, B i)) β)
    (h : let Δ := (told u fun i => (a i, B i)).sub fun i => ¬n i < nZero
      Given Δ (fun p => u p.1) (fun p => a p.1) (fun p => B p.1) → ∀ {ans}, (∀ ok, Common.Short Δ ok ans) →
        Brisk Δ (fun i => AllowedAnswers.add (S := coinSig) ⊤ (ans i)) fun p => t p.1)
    (found : Poly (.given a) a → Poly (.given a) u := by exact fun _ => by poly) :
    ∃ᵈ s : MadeAfter, ∀ i, Carries s.oalg (u i) (a i, B i) (ansBd (k i)) (orElse (n i) (y _ (B i)) (t i)) := by
  have G := given_told (u := u) (a := a) (B := B)
  have large := h ⟨G.u.weakenSub, G.a.weakenSub, G.B.weakenSub, G.n.weakenSub⟩ (shortOn_ansBd (hk G).weakenSub)
  refine Fast.exists_untold (.of_brisk (P := ⊤) ?_ ⟨polyU_ansBd (hk G).weaken .var, (dec (.fin G.n)).weaken⟩)
    ((found .given).le (Poly.given (x := fun i => (a i, B i))).fst.le_given)
  exact Feas.ite (by poly [G.n]) (.pure (exact G.B basis).some) large

/-- The parameters `n, g, δ` and the basis, with `c 2^(-n) ≤ δ ≤ 1`. -/
structure Inst (c : ℚ) : Type where
  (n : ℕ) (g δ : ℚ) (B : QMat n)
  pos : 0 < g
  le : c * 2⁻¹ ^ n ≤ δ
  le_one : δ ≤ 1
  basis : Common.HasIndependentColumns B

end Rand

end QL.P02
