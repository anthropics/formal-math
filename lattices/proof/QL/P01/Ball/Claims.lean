/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ball.Decoder.Main
public import QL.P01.Part1.Remarks
public import QLStatement.P01.Text.One.Dual
import QL.Num.Logs.Basic
import Mathlib.Data.Sym.Card
public import QL.LinAlg.Gram.Reversed
import QL.Data.Matrix.Det

/-! # Claims in the text of Sections 26 and 28 on decoding and sampling -/

public section

namespace QL.Ball

open Real Matrix Filter Topology Asymptotics QL.Sampler QL.Part1

/-- The least width that (Width for radius `1`) allows in rank `m` for `Σ = s²`. -/
@[expose] noncomputable def leastWidthOne (m : ℕ) (ε : ℝ) : ℝ := (√m + √(28 * log (2 / ε))) / √(8 * π)

private theorem log_two_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : 2 * log 2 ≤ log (2 / ε) := by
  have := log_le_log (by norm_num) (show 2 ^ 2 ≤ 2 / ε by rw [le_div_iff₀ h0]; linarith)
  rwa [log_pow] at this

private theorem sqrt_eight_pi : √(8 * π) = 2 * √(2 * π) := by
  rw [show 8 * π = 2 ^ 2 * (2 * π) by ring, sqrt_mul (by positivity), sqrt_sq zero_le_two]

/-- PAPER. Section 26.1, after Theorem 26.1: the condition for `Σ = s²`. -/
theorem traceCond_scalar_iff {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {s ε : ℝ} (hs : 0 < s) :
    TraceCond (s ^ 2 • (1 : Matrix ι ι ℝ)) ε √(8 * π) ↔
      (√(Fintype.card ι) + √(28 * log (2 / ε))) / √(8 * π) ≤ s :=
  Sampler.scalar_le_iff hs (by positivity)

/-- PAPER. Section 26.1, after Theorem 26.1: this bound is `((8π)^(-1/2) + o(1)) √m` if `log(1/ε) = o(m)`; it is
asymptotically half of the bound in Theorem 1.4 (c) (first paragraph of Section 26). -/
theorem tendsto_leastWidthOne {ε : ℕ → ℝ} (h0 : ∀ m, 0 < ε m)
    (h : (fun m => log (1 / ε m)) =o[atTop] fun m => (m : ℝ)) :
    let bound (m : ℕ) := (√m + √(28 * log (2 / ε m))) / √(8 * π)
    Tendsto (fun m => bound m / √m) atTop (𝓝 (√(8 * π))⁻¹) ∧
      Tendsto (fun m => bound m / ((√m + √(4 * log (8 / ε m))) / √(2 * π))) atTop (𝓝 (1 / 2)) := by
  change _ ∧ Tendsto (fun m => leastWidthOne m (ε m) / leastWidth m (ε m)) _ _
  have first : Tendsto (fun m => leastWidthOne m (ε m) / √m) atTop (𝓝 (√(8 * π))⁻¹) :=
    tendsto_width_div_sqrt h0 h 28 two_pos _
  refine ⟨first, ?_⟩
  convert (first.div (tendsto_leastWidth h0 h) (by positivity)).congr' ((eventually_gt_atTop 0).mono fun m hm =>
    div_div_div_cancel_right₀ (by positivity) ..) using 2
  rw [sqrt_eight_pi]
  field_simp

/-- PAPER. Section 26.1, after Theorem 26.1: for `Σ = s²`, `ε = 2^(-m)` and large `m` the condition is more restrictive
than (Width). -/
theorem eventually_leastWidth_lt : ∀ᶠ m : ℕ in atTop, let ε : ℝ := (2 ^ m)⁻¹
    (√m + √(4 * log (8 / ε))) / √(2 * π) < (√m + √(28 * log (2 / ε))) / √(8 * π) := by
  refine (eventually_ge_atTop 200).mono fun m hm => ?_
  have upper : √(4 * log (8 / (2 ^ m)⁻¹)) ≤ 1.68 * √m := by
    logs [4 * log (8 / (2 ^ m)⁻¹) ≤ 1.68 ^ 2 * m, 0 < log (8 / (2 ^ m)⁻¹)]
  have lower : 4.36 * √m < √(28 * log (2 / (2 ^ m)⁻¹)) := by logs [4.36 ^ 2 * m < 28 * log (2 / (2 ^ m)⁻¹)]
  dsimp only
  rw [sqrt_eight_pi, ← div_div, div_lt_div_iff_of_pos_right (by positivity)]
  linarith

/-- PAPER. Section 26.3: the bound exceeds `(8π)^(-1/2) √m`, and it is at least `(log(2m + 4)/π)^(1/2)`. -/
theorem le_leastWidthOne (m : ℕ) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    let bound := (√m + √(28 * log (2 / ε))) / √(8 * π)
    (√(8 * π))⁻¹ * √m < bound ∧ √(log (2 * m + 4) / π) ≤ bound := by
  dsimp only
  have log_ge := log_two_le h0 h1
  have log_two_pos := log_pos one_lt_two
  refine ⟨?_, ?_⟩
  · rw [inv_mul_eq_div]
    gcongr
    exact lt_add_of_pos_right _ (sqrt_pos.2 (by linarith))
  have log_le : log (2 * m + 4) ≤ m / 8 + 4 * log 2 := by
    logs [log_le_log_add (x := 2 * m + 4) (c := 2 ^ 4) (by positivity) (by norm_num)]
  rw [le_div_iff₀ (by positivity),
    ← sqrt_mul (div_nonneg (log_nonneg (by linarith [m.cast_nonneg (α := ℝ)])) pi_pos.le),
    sqrt_le_left (by positivity), add_sq, sq_sqrt m.cast_nonneg, sq_sqrt (by linarith),
    show log (2 * m + 4) / π * (8 * π) = 8 * log (2 * m + 4) by field_simp]
  nlinarith [mul_nonneg (sqrt_nonneg (m : ℝ)) (sqrt_nonneg (28 * log (2 / ε)))]

/-- PAPER. Section 26.3: if `λ₁(Λ) > 2`, there is at most one lattice point within distance `1` of the target. -/
theorem subsingleton_within {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G)
    (h : ∀ y, y ≠ 0 → 4 < quad G y)
    (t : Fin m → ℚ) : (within G 1 t).Subsingleton := by
  intro v hv w hw
  by_contra hne
  have far : (4 : ℚ) < quad (ratM G) (ratV (v - w)) := by
    rw [quad_map, eq_intCast]
    exact_mod_cast h _ (sub_ne_zero.2 hne)
  have parallelogram := quad_add_add_quad_sub (ratM G) (ratV v - t) (ratV w - t)
  have nonneg := hG.map_intCast.quad_nonneg (ratV v - t + (ratV w - t))
  rw [show ratV v - t - (ratV w - t) = ratV (v - w) by ext; simp [ratV]] at parallelogram
  simp only [within, Set.mem_ofPred_eq, one_pow] at hv hw
  linarith

/-- PAPER. Section 26.3: a point of `ℤ^m'` within distance `1` of `t` differs in at most four coordinates, each by
`± 1`, from the point obtained by rounding the coordinates of `t`. -/
theorem near_round {κ : Type} [Fintype κ] {t : κ → ℚ} {v : κ → ℤ} (h : (ratV v - t) ⬝ᵥ (ratV v - t) ≤ 1) :
    {j | v j ≠ round (t j)}.ncard ≤ 4 ∧ ∀ j, |v j - round (t j)| ≤ 1 := by
  have nonneg (j) : 0 ≤ (ratV v - t) j * (ratV v - t) j := mul_self_nonneg _
  refine ⟨?_, fun j => ?_⟩
  · have quarter_le j (ne : v j ≠ round (t j)) : 1 / 4 ≤ (ratV v - t) j * (ratV v - t) j := by
      have far := mt round_eq_iff.2 ne.symm
      simp only [Set.mem_Ico, not_and_or, not_le, not_lt] at far
      simp only [Pi.sub_apply, castVec_apply, eq_intCast]
      rcases far with far | far <;> nlinarith
    have count := ((Finset.card_nsmul_le_sum (Finset.univ.filter fun j => v j ≠ round (t j)) _ _
      fun j hj => quarter_le j (Finset.mem_filter.1 hj).2).trans (Finset.sum_le_univ_sum_of_nonneg nonneg)).trans h
    rw [nsmul_eq_mul] at count
    rw [← Finset.coe_filter_univ, Set.ncard_coe_finset, ← Nat.cast_le (α := ℚ)]
    push_cast
    linarith
  · have coordinate := (Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ j)).trans h
    have rounded := abs_le.1 (abs_sub_round (t j))
    simp only [Pi.sub_apply, castVec_apply, eq_intCast] at coordinate
    rw [← Int.lt_add_one_iff, ← Int.cast_lt (R := ℚ), Int.cast_abs, abs_lt]
    push_cast
    constructor <;> nlinarith

/-- One more coordinate is changed by `± 1`. -/
private abbrev widen {n : ℕ} (l : List (Fin n → ℤ)) : List (Fin n → ℤ) :=
  l ++ l.flatMap fun v => (List.finRange n).flatMap fun j => [v + Pi.single j 1, v - Pi.single j 1]

private theorem mem_iterate_widen {n : ℕ} {u : Fin n → ℤ} (k : ℕ) (v : Fin n → ℤ) (h1 : {j | v j ≠ u j}.ncard ≤ k)
    (h2 : ∀ j, |v j - u j| ≤ 1) : v ∈ widen^[k] [u] := by
  induction k generalizing v with
  | zero => simpa [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem, ← funext_iff] using h1
  | succ k ih =>
    rw [Function.iterate_succ_apply', List.mem_append]
    refine (em _).imp (ih v · h2) fun h => ?_
    obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero (show {j | v j ≠ u j}.ncard ≠ 0 by omega)
    refine List.mem_flatMap.2 ⟨Function.update v j (u j), ih _ ?_ fun i => ?_,
      List.mem_flatMap.2 ⟨j, List.mem_finRange j, ?_⟩⟩
    · rw [show {i | Function.update v j (u j) i ≠ u i} = {j | v j ≠ u j} \ {j} by ext; grind,
        Set.ncard_sdiff_singleton_of_mem hj]
      omega
    · grind
    · have := h2 j
      simp only [List.mem_cons, funext_iff, Pi.add_apply, Pi.sub_apply]
      grind

private theorem poly_widen {Γ : Ctx} {n : Γ.ι → ℕ} {l : ∀ i, List (Fin (n i) → ℤ)} (hn : PolyU Γ n) (hl : Poly Γ l) :
    Poly Γ fun i => widen (l i) := by
  refine hl.share fun held => ?_
  clear hl
  poly [widen]

private theorem mem_around {n : ℕ} {u w : Fin n → ℤ} :
    w ∈ around u ↔ {j | w j ≠ u j}.ncard ≤ 4 ∧ ∀ j, |w j - u j| ≤ 1 := by
  rw [around, Finset.mem_filter, and_comm, ← Finset.coe_filter_univ, Set.ncard_coe_finset, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le]
  exact and_congr_right' (forall_congr' fun j => by omega)

private theorem poly_around {Γ : Ctx} {n : Γ.ι → ℕ} {u : ∀ i, Fin (n i) → ℤ} (hn : PolyU Γ n) (hu : Poly Γ u) :
    Poly Γ fun i => around (u i) := by
  have wide : Poly Γ fun i => widen^[4] [u i] :=
    poly_widen hn (poly_widen hn (poly_widen hn (poly_widen hn (by poly))))
  have kept : Poly Γ fun i => {w ∈ (widen^[4] [u i]).toFinset |
      (∀ j, u i j - 1 ≤ w j ∧ w j ≤ u i j + 1) ∧ Finset.card {j | w j ≠ u i j} ≤ 4} := by poly
  refine kept.congr fun i => Finset.ext fun w => ?_
  simp only [Finset.mem_filter, List.mem_toFinset]
  have member : w ∈ around (u i) ↔ _ := Finset.mem_filter
  simp only [Fintype.mem_piFinset, Finset.mem_Icc] at member
  exact ⟨fun h => member.2 h.2, fun h => ⟨mem_iterate_widen 4 w (mem_around.1 h).1 (mem_around.1 h).2, member.1 h⟩⟩

private theorem rowCoords_vecMul {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ} (h : Matrix.PosDef (B * Bᵀ)) (v : Fin m → ℤ) :
    rowCoords B (v ᵥ* B) = v := by
  ext i
  rw [rowCoords, ← mulVec_transpose, mulVec_mulVec, castVec_mulVec,
    inv_mulVec_cancel _ h.map_intCast.isUnit_det]
  simp

/-- Section 26.3: for a sublattice of `ℤ^m'` rounding solves the problem of Theorem 26.1 (a); of a program this is
`SublatticeLists`. -/
theorem sure_roundPoints {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℤ} (h : Matrix.PosDef (B * Bᵀ)) (t : Fin m → ℚ)
    {S : Interface}
    {ans : AllowedAnswers S} : (roundPoints B t).Sure ans fun out => ∀ v, v ∈ out ↔ v ∈ within (B * Bᵀ) 1 t := by
  refine .step_bind (.step_bind (.step_bind (.step fun v => ?_)))
  rw [Finset.mem_filter, within, one_pow]
  refine ⟨And.right, fun hv => ⟨?_, hv⟩⟩
  have e : ratV (v ᵥ* B) - t ᵥ* ratM B = (ratV v - t) ᵥ* ratM B := by
    rw [sub_vecMul]
    ext
    simp [vecMul, dotProduct, ratV]
  have candidate := near_round (t := t ᵥ* ratM B) (v := v ᵥ* B) (by
    rw [e, dotProduct_comm, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
    simpa only [within, Set.mem_ofPred_eq, one_pow, quad_apply, ratM, Matrix.map_mul, transpose_map] using hv)
  exact Finset.mem_image.2 ⟨v ᵥ* B, Finset.mem_filter.2 ⟨mem_around.2 candidate, by rw [rowCoords_vecMul h]⟩,
    rowCoords_vecMul h v⟩

private theorem poly_rowCoords {Γ : Ctx} {m n : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {w : ∀ i, Fin (n i) → ℤ} (hB : Poly Γ B) (inverse : Poly Γ fun i => (ratM (B i * (B i)ᵀ))⁻¹) (hw : Poly Γ w) :
    Poly Γ fun i => rowCoords (B i) (w i) :=
  ((Poly.const 1).mulVec inverse ((Poly.const 1).mulVec hB hw).fun_intCast).fun_map (φ := fun _ => Rat.num)
    Poly.var.rat_num

/-- The coordinates of each candidate are computed once. -/
private theorem poly_members {Γ : Ctx} {m n : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {s : ∀ i, Finset (Fin (n i) → ℤ)} (hn : PolyU Γ n) (hB : Poly Γ B)
    (inverse : Poly Γ fun i => (ratM (B i * (B i)ᵀ))⁻¹) (hs : Poly Γ s) :
    Poly Γ fun i => {w ∈ s i | rowCoords (B i) w ᵥ* B i = w}.image (rowCoords (B i)) := by
  have columns := PolyEnum.fin hn
  have rows := hB.enum_of_matrix
  have pairs : Poly Γ fun i => {p ∈ (s i).image fun w => (w, rowCoords (B i) w) | p.2 ᵥ* B i = p.1}.image Prod.snd := by
    poly [poly_rowCoords]
  refine pairs.congr fun i => ?_
  rw [Finset.filter_image, Finset.image_image]
  rfl

/-- Section 26.3: this algorithm takes polynomial time. -/
theorem feas_roundPoints {Γ : Ctx} {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {m n : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    {t : ∀ i, Fin (m i) → ℚ} (hn : PolyU Γ n) (hB : Poly Γ B) (ht : Poly Γ t) :
    Feas Γ (pace := pace) ans fun i => roundPoints (B i) (t i) := by
  have he := ht.enum_of_fun
  refine Feas.share (a := fun i => B i * (B i)ᵀ) (by poly) ?_
  keep gram
  refine Feas.share gram.matrix_intCast.matrix_inv ?_
  keep inverse
  have columns := PolyEnum.fin hn
  have target : Poly Γ fun i => t i ᵥ* ratM (B i) := by poly
  have rounded := target.fun_map (φ := fun _ => round) Poly.var.rat_round
  unfold roundPoints
  refine .bind (.step _ rounded) ?_
  poly [quad, poly_around, poly_members]

/-- PAPER. Section 26.3: let `D` be the Gram matrix of a basis of `Λ♯` whose Gram-Schmidt vectors have norm at most
`R₁`, `R = R₁²`. On the dual basis of `Λ`, in the reverse order, Babai's algorithm decodes for distances less than
`1/(2 R₁)`. -/
theorem nearestPlane_dual {m : ℕ} {D : Matrix (Fin m) (Fin m) ℚ} (hD : D.PosDef) {R : ℚ} (short : ∀ i, gsSq D i ≤ R)
    {t : Fin m → ℚ} {v : Fin m → ℤ} (near : quad (D⁻¹.submatrix Fin.rev Fin.rev) (t - ratV v) < 1 / (4 * R)) :
    nearestPlane (D⁻¹.submatrix Fin.rev Fin.rev) t = v := by
  have dual := hD.inv.submatrix Fin.rev_injective
  refine nearestPlane_eq_of_lt dual fun i => ?_
  have pos := gsSq_pos hD i.rev
  calc _ < 4 * (1 / (4 * R)) := mul_lt_mul_of_pos_left near four_pos
    _ = R⁻¹ := by ring
    _ ≤ (gsSq D i.rev)⁻¹ := inv_anti₀ pos (short _)
    _ = _ := (gsSq_dual_rev hD.isSymm (gsSq_ne_zero hD) i).symm

private theorem shell_bound_of_card {m j : ℕ} (hj : 1 ≤ j) :
    (2 * (m + 2 * j - 2).choose (2 * j - 1) : ℝ) * (j : ℝ)⁻¹ ^ (2 * j - 1) ≤ 2 * (m : ℝ) ^ (2 * j - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h : (m + 2 * (j + 1) - 2).choose (2 * (j + 1) - 1) ≤ m ^ (2 * (j + 1) - 1) := by
    rw [show m + 2 * (j + 1) - 2 = m + (2 * (j + 1) - 1) - 1 by omega, ← Nat.multichoose_eq, ← Fintype.card_fin m,
      ← Sym.card_sym_eq_multichoose, ← card_vector]
    exact Fintype.card_le_of_surjective Sym.ofVector fun ⟨s, h⟩ => Quot.induction_on s (fun l h => ⟨⟨l, h⟩, rfl⟩) h
  grw [pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hj)), mul_one, h, Nat.cast_pow]

/-- PAPER. Section 28.1, after Lemma 28.1: the lemma for `⟨·,·⟩ = b` follows from the bound
`2 binom(m + 2j - 2, 2j - 1)` for the number of vectors of the shell. -/
theorem tsum_shell_le_of_card {m j : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} (hG : Matrix.PosDef G) (hj : 1 ≤ j)
    (h : {y | quad G y = j}.ncard ≤ 2 * (m + 2 * j - 2).choose (2 * j - 1)) :
    ∑' y : {y | quad G y = j}, (quad (realM G) fun i => (y.1 i : ℝ))⁻¹ ^ (2 * j - 1) ≤
      2 * ((realM G)⁻¹ * realM G).trace ^ (2 * j - 1) := by
  have e (y : shell G j) : (quad (realM G) fun i => (y.1 i : ℝ)) = j :=
    (quad_map (Int.castRingHom ℝ) G y.1).trans (by simp [show quad G y.1 = j from y.2])
  simp only [e, tsum_const, nonsing_inv_mul _ (posDef_realM hG).isUnit_det, trace_one, Fintype.card_fin,
    nsmul_eq_mul]
  refine le_trans ?_ (shell_bound_of_card hj)
  gcongr
  exact_mod_cast h

end QL.Ball
