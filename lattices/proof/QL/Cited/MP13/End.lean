/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
import QL.Prob.Tail.Growth
import QL.Algo.Draw.Quick
public import QL.Cited.MP13.Phases
import QL.Cited.MP13.Time
public import QLStatement.Cited.MP13
import QL.Close.Party.PartyOracle
import QL.Algo.Lattice.Basis.Solve
import QL.Prob.Test.Solvers
import QL.Comb.Sequence
import QL.Lattice.Smoothing.Bounds
import QL.Lattice.Reduce.Reduced
import QL.Prob.Tail.Span

/-! # [MP13] Theorem 3.8: the law of the output, the trusted machine, polynomially bounded parameters -/

public section

namespace QL.MP13

open P02 Alg Common Real Filter
open Euclid (smoothingParameter)

/-! ## The law of the output -/

section
variable {P : Par} [NeZero P.q] {O : ∀ x, PMF (P.Sg.Answer x)} {B : QMat P.n} {δ ε : ℝ} {e : ℚ}

/-- A bound for the number of basic steps of the reduction. -/
@[expose] def Par.N₃ (P : Par) : ℕ := 3 * P.n ^ 2 * (P.M * (2 * P.n ^ 2 * P.N₂ + 8 * P.n ^ 3)) + P.n + 200 * P.M

/-- After enough runs, the short vectors include `n` linearly independent ones. -/
private theorem pr_independent_none {n : ℕ} {μ : PMF (Option (Sample n))} {r : ℚ}
    (h : ∀ H : Submodule ℝ (P02.Vec (Fin n)), H ≠ ⊤ →
      μ.prob {o | ¬∃ x ∈ o, toSpace x.1 ∉ H ∧ P02.normSq x.1 ≤ r} ≤ 0.96) :
    (((List.range (3 * n ^ 2)).mapM fun _ => μ).map fun l =>
      independent (((l.filterMap id).map (·.1)).filter (P02.normSq · ≤ r))).prob {none} ≤ n * 0.96 ^ (3 * n) := by
  let kept (o : Option (Sample n)) : P02.Vec (Fin n) :=
    o.elim 0 fun x => if P02.normSq x.1 ≤ r then toSpace x.1 else 0
  have inside (H : Submodule ℝ (P02.Vec (Fin n))) (hH : H ≠ ⊤) : μ.prob {o | kept o ∈ H} ≤ 0.96 := by
    refine le_trans (PMF.pr_mono _ ?_) (h H hH)
    rintro _ mem ⟨x, rfl, outside, short⟩
    exact outside (by simpa [kept, short] using mem)
  have span := PMF.pr_pi_span_ne_top_le (K := ℝ) (v := kept) (fun _ : Fin (List.range (3 * n ^ 2)).length => μ)
    (t := 3 * n) (by norm_num) (fun _ => inside) (by simpa using le_of_eq (by ring))
  rw [PMF.mapM_eq_pi, PMF.pr_map, PMF.pr_map]
  refine le_trans (PMF.pr_mono _ ?_) (span.trans_eq (by simp))
  intro x fails spans
  refine independent_ne_none (top_unique (spans ▸ Submodule.span_le.2 ?_)) fails
  rintro _ ⟨i, rfl⟩
  rcases hi : x i with _ | y
  · simp [kept, hi]
  simp only [kept, hi, Option.elim]
  split_ifs with short
  · refine fam_mem_spanL (List.mem_filter.2 ⟨List.mem_map_of_mem ?_, decide_eq_true short⟩)
    exact List.mem_filterMap.2 ⟨_, List.mem_ofFn.2 ⟨i, hi⟩, rfl⟩
  · exact zero_mem _

/-- As long as `η = √e ≥ η(Λ)`, the procedure returns a set of vectors with overwhelming probability. -/
theorem pr_find_none (h : Ok P O δ ε) (hB : Fit B ε e) (hG : gsMaxSq (cols B) ≤ 4 ^ P.n * e) :
    ((find P B e).law (.one O)).prob {none} ≤ P.N₃ * P.unit ε := by
  have he : 0 < e := hB.pos h
  have unit_pos : 0 < P.unit ε := h.unit_pos
  have steps : (P.N₃ : ℝ) = 3 * P.n ^ 2 * (P.M * (2 * P.n ^ 2 * P.N₂ + 8 * P.n ^ 3)) + P.n + 200 * P.M := by
    simp [Par.N₃]
  rcases le_total 1 (200 * P.M * P.unit ε) with large | small
  · refine (PMF.pr_le_one ..).trans (large.trans ?_)
    rw [steps]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  have le_top : 2 * P.q ^ 2 * e ≤ P.top e ∧ 2 * P.b2 * P.bi ^ 2 * e ≤ P.top e := by
    rw [Par.top, max_mul_of_nonneg _ _ he.le]
    exact ⟨le_max_left .., le_max_right ..⟩
  have narrowed : Gives O B (Set.Icc (P.top e) (2 * P.top e)) _ (via P (short P B e) _ (narrow P B (P.top e))) :=
    (gives_short h hB hG).via (halts_narrow B _) fun w len hw =>
      mixed_narrow h hB len fun s hs => Set.Icc_subset_Icc (h.lo_mem he).1 (by linarith [le_top.2]) (hw s hs)
  obtain ⟨halts, ν, widths, near⟩ := narrowed.exists_via P.M (halts_combine B)
  have ideal := pr_independent_none (μ := ν.bind fun w => (gaussList B w).bind fun l => (combine P B l).law (.one O))
    (r := P.len e) fun H hH => PMF.pr_bind_le_of_forall fun w hw => by
      rw [show P.len e = 20 * P.b2 * P.n * (2 * P.top e) / P.q ^ 2 by rw [Par.len]; ring]
      exact (pr_combine_bad h hB (widths w hw).1
        (fun s hs => Set.Icc_subset_Icc_left le_top.1 ((widths w hw).2 s hs)) hH).trans (by linarith)
  have runs := (PMF.tv_map_le _ _ fun r => independent (((r.filterMap id).map (·.1)).filter
    (P02.normSq · ≤ P.len e))).trans (PMF.tv_mapM_le (l := List.range (3 * P.n ^ 2)) fun _ _ => near)
  have pow_le : (0.96 : ℝ) ^ (3 * P.n) ≤ P.unit ε := by
    rw [pow_mul]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans (le_add_of_nonneg_left h.ε_pos.le)
  rw [show (find P B e).law (.one O) = _ from ((Law.mapA fun _ _ => halts).map_step _).law_eq, steps]
  refine (PMF.pr_le_add_tv _ _ {none}).trans
    ((add_le_add (ideal.trans (mul_le_mul_of_nonneg_left pow_le P.n.cast_nonneg)) runs).trans ?_)
  rw [List.length_range]
  generalize P.M = M
  push_cast
  linarith [mul_nonneg M.cast_nonneg unit_pos.le]

/-- The approximation factor `γ = 26 max {1, β β_∞ / q} β √n`. -/
@[expose] noncomputable def Par.gamma (P : Par) : ℝ := 26 * max 1 (√P.b2 * P.bi / P.q) * (√P.b2 * √P.n)

/-- The LLL algorithm gives a `2^n`-approximation to `η(Λ)`: in the chosen unit, `η(Λ) ∈ [1, 2^n]`. -/
private theorem eta_mem (h : Ok P O δ ε) (hε : 2⁻¹ ^ P.n ≤ ε) (hB : Indep (cols B)) :
    unitSq (reduced B) ≤ Euclid.smoothingParameter ε (latB B) ^ 2 ∧ Euclid.smoothingParameter ε (latB B) ^ 2 ≤
      4 ^ P.n * unitSq (reduced B) := by
  obtain ⟨indep, len, span⟩ := basis_reduced hB
  have n1 : (1 : ℝ) ≤ P.n := mod_cast h.n_pos
  have ε0 := h.ε_pos
  have unit : (unitSq (reduced B) : ℝ) = P.n * gsMaxSq (cols (reduced B)) / 4 ^ P.n := by simp [unitSq]
  constructor
  · rw [unit, div_le_iff₀ (by positivity)]
    calc (P.n : ℝ) * gsMaxSq (cols (reduced B)) ≤
      P.n * (2 ^ P.n * P.n ^ 2 * Euclid.smoothingParameter ε (latB B) ^ 2) := by
          gcongr
          exact gsMaxSq_reduced_le h hB
      _ = Euclid.smoothingParameter ε (latB B) ^ 2 * (2 ^ P.n * P.n ^ 3) := by ring
      _ ≤ Euclid.smoothingParameter ε (latB B) ^ 2 * (2 ^ P.n * 2 ^ P.n) := by gcongr; exact h.cube_le
      _ = _ := by rw [← mul_pow]; norm_num
  have log_le : log (2 * P.n * (1 + 1 / ε)) / π ≤ P.n := by
    have inv : 1 / ε ≤ 2 ^ P.n := by rwa [one_div_le ε0 (by positivity), one_div, ← inv_pow]
    have twice : (2 * P.n : ℝ) ≤ 2 ^ P.n := Nat.two_mul_cast_le_two_pow h.n_pos
    have power : 2 * P.n * (1 + 1 / ε) ≤ 2 ^ (2 * P.n + 1) :=
      calc _ ≤ (2 : ℝ) ^ P.n * (2 ^ P.n + 2 ^ P.n) := by gcongr; exact one_le_pow₀ one_le_two
        _ = _ := by ring
    have := (log_le_log (by positivity) power).trans_eq (log_pow ..)
    rw [div_le_iff₀ pi_pos]
    push_cast at this
    nlinarith [log_le_sub_one_of_pos two_pos, pi_gt_three]
  have up := Euclid.eta_le_maxGramSchmidtNorm indep.isLat indep.rk_latL indep.isBasis.mem indep ε0
  rw [span, show ((cols (reduced B)).length : ℝ) = P.n from mod_cast len] at up
  calc _ ≤ (maxGramSchmidtNorm (fam (cols (reduced B))) * √P.n) ^ 2 := by
        gcongr
        exact up.trans (by gcongr)
    _ = _ := by rw [mul_pow, sq_sqrt (by positivity), ← indep.gsMaxSq_eq, unit]; field_simp

/-- One of the numbers `2^i`, `1 ≤ i ≤ n`, lies in `[x, 2x]` if `x ∈ [1, 2^n]`; here for the squares, in a unit `u`. -/
private theorem exists_pow_mem {u x : ℝ} {n : ℕ} (hn : 1 ≤ n) (lower : u ≤ x) (upper : x ≤ 4 ^ n * u) :
    ∃ j < n, x ≤ 4 ^ (1 + j) * u ∧ 4 ^ (1 + j) * u ≤ 4 * x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.lt_one_add_iff]
  refine Nat.exists_le_and_of_step upper (by simpa using lower) fun j _ minimal => ?_
  rw [← add_assoc, pow_succ]
  linarith

/-- The first output is good if all outputs up to `i` are good and run `i` does not fail. -/
private theorem le_pr_first {α : Type} {f : ℕ → PMF (Option α)} {k i : ℕ} (hi : i < k)
    {p : α → Prop} (h : ∀ j ≤ i, ∀ a, some a ∈ (f j).support → p a) :
    1 - (f i).prob {none} ≤ ((List.range k).mapM f).prob {r | ∃ a ∈ r.findSome? id, p a} := by
  have bad_le (u v : List ℕ) (hu : ∀ j ∈ u, j ≤ i) :
      ((u ++ i :: v).mapM f).prob {r | ∃ a ∈ r.findSome? id, p a}ᶜ ≤ (f i).prob {none} := by
    induction u with
    | nil =>
      rw [List.nil_append, PMF.mapM_cons]
      refine (PMF.pr_bind_le_add_pr (S := {none}) le_rfl ?_).trans_eq (zero_add _)
      rintro (_ | a) ha ne
      · exact absurd rfl ne
      · simp [Set.preimage, h i le_rfl a ha]
    | cons j u ih =>
      rw [List.cons_append, PMF.mapM_cons]
      refine PMF.pr_bind_le_of_forall ?_
      rintro (_ | a) ha
      · simpa [Set.preimage, Set.compl_def] using ih fun j hj => hu j (by simp [hj])
      · simp [Set.preimage, h j (hu j (by simp)) a ha, PMF.real_nonneg]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
  rw [List.range_add, List.range_succ, List.append_assoc, sub_le_comm, ← PMF.pr_compl]
  exact bad_le _ _ fun j hj => (List.mem_range.1 hj).le

private theorem len_le {x : ℝ} (he : 0 ≤ e) (h : e ≤ 4 * x ^ 2) : P.len e ≤ (P.gamma * x) ^ 2 := by
  set R := max (P.q ^ 2 : ℝ) (P.b2 * P.bi ^ 2) with hR
  have ratio : R / P.q ^ 2 = max 1 (√P.b2 * P.bi / P.q) ^ 2 := by
    rw [hR, ← max_div_div_right (by positivity), div_self (by positivity),
      (pow_left_monotoneOn (n := 2)).map_max (by norm_num) (by simp only [Set.mem_ofPred_eq]; positivity)]
    simp [div_pow, mul_pow]
  have top_eq : max (2 * P.q ^ 2 : ℝ) (2 * P.b2 * P.bi ^ 2) = 2 * R := by
    rw [hR, mul_max_of_nonneg _ _ zero_le_two, mul_assoc]
  rw [Par.len, Par.top, Par.gamma]
  push_cast
  calc _ = 80 * (R / P.q ^ 2) * (P.b2 * P.n) * e := by rw [top_eq]; ring
    _ ≤ 169 * (R / P.q ^ 2) * (P.b2 * P.n) * (4 * x ^ 2) := by gcongr; norm_num
    _ = _ := by
      simp only [ratio, mul_pow, sq_sqrt (Nat.cast_nonneg _)]
      ring

private theorem Full.sol {n : ℕ} {B : QMat n} {r : ℚ} {U : List (QVec n)} (h : Full B U)
    (short : ∀ u ∈ U, P02.normSq u ≤ r) {γ : ℝ} (hγ : 0 ≤ γ) (le : r ≤ (γ * Euclid.smoothingParameter ε (latB B)) ^ 2) :
    (Common.GIVP n γ (Euclid.smoothingParameter ε)).IsSolution B (toFn U) := by
  have mem (k : Fin n) : U.getD k 0 ∈ U := by simp [h.len]
  rw [latB, ← lat_eq_latL] at le
  exact ⟨h.isFull, fun k => le_of_sq_le_sq ((norm_vecR_sq _).trans_le ((Rat.cast_le.2 (short _ (mem k))).trans le))
    (mul_nonneg hγ (Euclid.eta_nonneg _ _))⟩

/-- The upper bounds in turn, for a basis whose unit of length approximates `η(Λ)`. -/
private theorem pr_guesses (h : Ok P O δ ε) (hB : Indep (cols B))
    (lower : unitSq B ≤ Euclid.smoothingParameter ε (latB B) ^ 2)
    (upper : Euclid.smoothingParameter ε (latB B) ^ 2 ≤ 4 ^ P.n * unitSq B) :
    1 - P.N₃ * P.unit ε ≤ (Common.GIVP P.n P.gamma (Euclid.smoothingParameter ε)).wins B
      ((guesses P B).law (.one O)) := by
  have unit_pos : 0 < unitSq B := unitSq_pos h.valid hB
  have fine := fine_guess h.valid hB h.sound
  have halts (i) := (fine i).halts (O := O)
  rw [show (guesses P B).law (.one O) = _ from ((Law.mapA fun i _ => (halts i).step_bind).map_step _).step_bind.law_eq,
    List.range'_eq_map_range, PMF.mapM_map]
  obtain ⟨i, hi, above, within⟩ := exists_pow_mem h.n_pos lower upper
  have first := le_pr_first (f := fun j => (find P B (4 ^ (1 + j) * unitSq B)).law (.one O))
    (p := fun U => (Common.GIVP P.n P.gamma (Euclid.smoothingParameter ε)).IsSolution B (toFn U)) hi fun j hj U hU => by
      obtain ⟨full, short⟩ := (fine _).sure _ ((halts _).out hU) U rfl
      refine full.sol short (by rw [Par.gamma]; positivity) (len_le (by positivity) (le_trans ?_ within))
      push_cast
      gcongr
      norm_num
  have found := pr_find_none h ⟨hB, mod_cast above⟩ (gsMaxSq_le_unitSq h.valid hB _)
  refine (sub_le_sub_left found 1).trans (first.trans (le_of_le_of_eq (PMF.pr_mono _ ?_) (PMF.pr_map _ _ _).symm))
  exact fun r ⟨U, hU, h⟩ => ⟨_, Option.mem_map_of_mem _ hU, h⟩

/-- [MP13] Theorem 3.8, with draws that are exact where the sampler is accurate. -/
theorem pr_reduced (h : Ok P O δ ε) (hε : 2⁻¹ ^ P.n ≤ ε) (hB : Common.HasIndependentColumns B) :
    1 - P.N₃ * P.unit ε ≤ (Common.GIVP P.n P.gamma (Euclid.smoothingParameter ε)).wins B
      ((guesses P (reduced B)).law (.one O)) := by
  have indep : Indep (cols B) := indep_cols.2 hB
  have basis := basis_reduced indep
  have same : latB (reduced B) = latB B := basis.span
  have same_lat : Common.latticeOf (reduced B) = Common.latticeOf B :=
    (lat_eq_latL _).trans (same.trans (lat_eq_latL B).symm)
  obtain ⟨lower, upper⟩ := eta_mem h hε indep
  refine (pr_guesses h basis.indep (same ▸ lower) (same ▸ upper)).trans (PMF.pr_mono _ ?_)
  exact fun _ ⟨v, hv, ⟨mem, full⟩, short⟩ => ⟨v, hv, ⟨same_lat ▸ mem, full⟩, same_lat ▸ short⟩

private theorem always_reduce {S : Interface} {n : ℕ} {B : QMat n} (hB : Indep (cols B)) :
    Always (reduce B : Alg S _) (reduced B) :=
  .bind ⟨(out_lllText hB.posDef).2 rfl⟩ .step

private theorem N₃_lt (P : Par) : P.N₃ + 3 ≤ P.u ^ 40 := by
  have hn : P.n ≤ P.u := le_of_add_le_left P.n_le_u
  have hr : 3 * P.n + 1 ≤ P.u ^ 2 := le_trans (by omega) P.rounds_le
  have ⟨hM, hc, hp⟩ : P.M ≤ P.u ^ 3 ∧ P.c ≤ P.u ∧ P.M ^ P.c ≤ P.u ^ 3 := ⟨P.M_le, P.c_le_u, P.M_pow_le⟩
  have mono (a b : ℕ) (h : a ≤ b := by omega) : P.u ^ a ≤ P.u ^ b := Nat.pow_le_pow_right (NeZero.pos _) h
  have absorb (k a b : ℕ) (h : k + a = b := by omega) : 2 ^ k * P.u ^ a ≤ P.u ^ b := by
    rw [← h, pow_add]
    gcongr
    exact P.two_le_u
  have N₁ : P.N₁ ≤ P.u ^ 12 :=
    calc _ ≤ P.u ^ 2 * (6 * P.u * P.u ^ 3 * P.u ^ 3 + 2 * P.u ^ 2) := by unfold Par.N₁; gcongr
      _ = 6 * P.u ^ 9 + 2 * P.u ^ 4 := by ring
      _ ≤ _ := by linarith [absorb 3 9 12, mono 4 9]
  have N₂ : P.N₂ ≤ P.u ^ 21 :=
    calc _ ≤ P.u ^ 3 * (2 * P.u ^ 2 * P.u ^ 12 + 8 * P.u ^ 3) + 6 * P.u * P.u ^ 3 := by unfold Par.N₂; gcongr
      _ = 2 * P.u ^ 17 + 8 * P.u ^ 6 + 6 * P.u ^ 4 := by ring
      _ ≤ _ := by linarith [absorb 4 17 21, mono 4 17, mono 6 17]
  calc _ ≤ 3 * P.u ^ 2 * (P.u ^ 3 * (2 * P.u ^ 2 * P.u ^ 21 + 8 * P.u ^ 3)) + P.u + 200 * P.u ^ 3 + 3 := by
        unfold Par.N₃; gcongr
    _ = 6 * P.u ^ 28 + 24 * P.u ^ 8 + P.u ^ 1 + 200 * P.u ^ 3 + 3 * P.u ^ 0 := by ring
    _ ≤ (6 + 24 + 1 + 200 + 3) * P.u ^ 28 := by linarith [mono 8 28, mono 1 28, mono 3 28, mono 0 28]
    _ ≤ _ := by linarith [absorb 8 28 36, mono 36 40, Nat.zero_le (P.u ^ 28)]

/-- The oracle as the program sees it: over-long answers do not arrive. -/
private noncomputable abbrev seen (P : Par) (𝒪 : RandomFunction (P.Mat P.m) fun _ => Fin P.m → ℤ) :=
  𝒪.clip fun _ => P.bd

/-- The smoothing errors of all draws, in the range in which the bound of the theorem is less than one. -/
private theorem smoothing_le (P : Par) (range : (P.u : ℝ) ^ 40 * 0.9 ^ P.n ≤ 1) :
    P.draws * (P.n * (4.02 * exp (-π * (P.n / 4)))) ≤ 0.9 ^ P.n := by
  have two_le : (2 : ℝ) ≤ P.u := mod_cast P.two_le_u
  have n_le : (P.n : ℝ) ≤ P.u := mod_cast le_of_add_le_left P.n_le_u
  have decay : exp (-π * (P.n / 4)) ≤ 0.9 ^ P.n * 0.9 ^ P.n * 0.9 ^ P.n :=
    calc _ ≤ (2⁻¹ : ℝ) ^ P.n := exp_neg_pi_mul_le_half_pow (by linarith [P.n.cast_nonneg (α := ℝ)])
      _ ≤ (0.9 * 0.9 * 0.9) ^ P.n := by gcongr; norm_num
      _ = _ := by rw [mul_pow, mul_pow]
  have factor : (4.02 : ℝ) ≤ P.u ^ 22 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two two_le 22)
  calc _ ≤ (P.u : ℝ) ^ 57 * (P.u * (P.u ^ 22 * (0.9 ^ P.n * 0.9 ^ P.n * 0.9 ^ P.n))) := by
        rw [Par.draws, Nat.cast_pow]
        gcongr
    _ = (P.u ^ 40 * 0.9 ^ P.n) * (P.u ^ 40 * 0.9 ^ P.n) * 0.9 ^ P.n := by ring
    _ ≤ 1 * 1 * 0.9 ^ P.n := by gcongr
    _ = _ := by ring

/-- The errors of all draws of a run. -/
private theorem draws_le (P : Par) (hε : 2⁻¹ ^ P.n ≤ ε) (range : (P.u : ℝ) ^ 40 * 0.9 ^ P.n ≤ 1) :
    P.draws * drawError P.n P.prec ≤ P.unit ε := by
  have bits : (P.draws : ℝ) * 2⁻¹ ^ P.prec ≤ ε :=
    calc _ ≤ (2 : ℝ) ^ P.draws.size * (2⁻¹ ^ P.n * 1 * 2⁻¹ ^ P.draws.size) := by
          rw [Par.prec, pow_add, pow_add]
          gcongr
          exacts [P.draws.cast_le_two_pow_size, by norm_num]
      _ = 2⁻¹ ^ P.n := by rw [mul_left_comm, ← mul_pow]; norm_num
      _ ≤ _ := hε
  rw [drawError, mul_add]
  exact add_le_add bits (smoothing_le P range)

private theorem wins_of_near {𝒪 : RandomFunction (P.Mat P.m) fun _ => Fin P.m → ℤ} (ok : Ok P (ideal (seen P 𝒪)) δ ε)
    (hε : 2⁻¹ ^ P.n ≤ ε) (range : (P.u : ℝ) ^ 40 * 0.9 ^ P.n ≤ 1) (hB : HasIndependentColumns B) {μ}
    (near : μ.totalVariation ((guesses P (reduced B)).law (.one (ideal (seen P 𝒪)))) ≤ P.draws * drawError P.n P.prec) :
    1 - (P.N₃ + 1) * P.unit ε ≤ (GIVP P.n P.gamma (smoothingParameter ε)).wins B μ := by
  have exact_draws := (pr_reduced ok hε hB).trans (PMF.pr_le_add_tv _ μ _)
  rw [Search.wins]
  linarith [PMF.tv_comm μ ((guesses P (reduced B)).law (.one (ideal (seen P 𝒪)))), draws_le P hε range]

private theorem wins_guesses {𝒪 : RandomFunction (P.Mat P.m) fun _ => Fin P.m → ℤ} (ok : Ok P (ideal (seen P 𝒪)) δ ε)
    (hε : 2⁻¹ ^ P.n ≤ ε) (range : (P.u : ℝ) ^ 40 * 0.9 ^ P.n ≤ 1) (hB : HasIndependentColumns B) {μ}
    (hμ : Below ((guesses P (reduced B)).subst (withBits P)) (askLaws (fun _ => P.bd) 𝒪.spec) μ) :
    1 - (P.N₃ + 1) * P.unit ε ≤ (GIVP P.n P.gamma (smoothingParameter ε)).wins B μ := by
  obtain ⟨ν, hν, near⟩ := exists_dist_guesses (seen P 𝒪) ok.valid (indep_cols.2 hB)
  rw [Cryptography.laws_spec] at hμ
  obtain rfl : μ = ν := hμ.eq_of_dist hν
  exact wins_of_near ok hε range hB (near (le_trans (by norm_num) ok.large))

private theorem normSq_le_longest {n : ℕ} (v : Fin n → QVec n) (k : Fin n) : P02.normSq (v k) ≤ longest v :=
  (Finset.le_fold_max _).2 (.inr ⟨k, Finset.mem_univ k, le_rfl⟩)

private theorem longest_le {n : ℕ} {v : Fin n → QVec n} {b : ℝ} (h : ∀ k, ‖toSpace (v k)‖ ≤ b) :
    (longest v : ℝ) ≤ b ^ 2 := by
  obtain zero | ⟨k, -, le⟩ := (Finset.le_fold_max _).1 (le_refl (longest v))
  · exact (Rat.cast_nonpos.2 zero).trans (sq_nonneg _)
  · exact (Rat.cast_le.2 le).trans ((norm_vecR_sq _).ge.trans (pow_le_pow_left₀ (norm_nonneg _) (h k) 2))

/-- The best of the outputs is as good as the output for any one divisor. -/
private theorem exists_dist_best {P : Par} (𝒪 : RandomFunction (P.Mat P.m) fun _ => Fin P.m → ℤ) {B : QMat P.n}
    {D : List ℕ} (valid : ∀ d ∈ D, Par.Valid { P with d := d }) (hB : HasIndependentColumns B) :
    ∃ μ, ((mapA D fun d => (guesses { P with d := d } (reduced B)).subst (withBits { P with d := d })).bind fun r =>
        Alg.step [201369, 3, 8, 4] ((r.filterMap id).argmin longest)).Dist (askLaws (fun _ => P.bd) 𝒪.spec) μ ∧
      ∀ d ∈ D, ∃ ν, Below ((guesses { P with d := d } (reduced B)).subst (withBits { P with d := d }))
        (askLaws (fun _ => P.bd) 𝒪.spec) ν ∧ ∀ γ φ, (GIVP P.n γ @φ).wins B ν ≤ (GIVP P.n γ @φ).wins B μ := by
  simp only [Cryptography.laws_spec]
  have halts (d hd) : ∃ ν : PMF (Option (Fin P.n → QVec P.n)),
      ((guesses { P with d := d } (reduced B)).subst (withBits { P with d := d })).Dist _ ν :=
    (exists_dist_guesses (P := { P with d := d }) (seen P 𝒪) (valid d hd) (indep_cols.2 hB)).imp fun _ => And.left
  choose! ν dist using halts
  refine ⟨_, (Law.mapA dist).map_step _, fun d hd => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hd
  refine ⟨_, (dist _ hd).below, fun γ φ => ?_⟩
  rw [Search.wins, Search.wins, PMF.pr_map, PMF.mapM_eq_pi, PMF.pr_map]
  refine (PMF.pr_pi_eval (fun i : Fin D.length => ν D[i]) j _).ge.trans
    (PMF.pr_le_of_support fun r hr ⟨v, hv, good⟩ => ?_)
  have mem {w} : w ∈ (List.ofFn r).filterMap id ↔ ∃ i, r i = some w := by simp [List.mem_ofFn]
  obtain ⟨w, listed, best, least⟩ := List.exists_argmin longest (List.ne_nil_of_mem (mem.2 ⟨j, hv⟩))
  obtain ⟨i, hi⟩ := mem.1 listed
  obtain ⟨U, full, rfl⟩ := sure_guesses (valid _ (List.getElem_mem i.2)) (indep_cols.2 hB) _ _
    ((dist _ (List.getElem_mem i.2)).out (PMF.mem_support_pi.1 hr i)) w hi
  refine ⟨_, best, full.isFull, fun k => le_of_sq_le_sq ?_ ((norm_nonneg _).trans (good.2 k))⟩
  have shorter := (normSq_le_longest _ k).trans (least v (mem.2 ⟨j, hv⟩))
  exact (norm_vecR_sq _).trans_le ((Rat.cast_le.2 shorter).trans (longest_le good.2))

/-- The text does not read the field `d`. -/
private theorem everyDivisor_with (P : Par) (B : QMat P.n) (a : ℕ) :
    everyDivisor { P with d := a } B = everyDivisor P B := by
  have calls : withBits { P with d := a } = withBits P := funext fun q => by cases q <;> rfl
  have candidates : divisors { P with d := a } = divisors P := rfl
  rw [everyDivisor, calls, candidates]
  rfl

/-- The candidates miss the divisor `d` with exponentially small probability; otherwise the output is as good as that
of the reduction for `d`. -/
private theorem wins_everyDivisor {𝒪 : RandomFunction (P.Mat P.m) fun _ => Fin P.m → ℤ}
    (ok : Ok P (ideal (seen P 𝒪)) δ ε) (hε : 2⁻¹ ^ P.n ≤ ε) (range : (P.u : ℝ) ^ 40 * 0.9 ^ P.n ≤ 1)
    (hB : HasIndependentColumns B) {μ} (hμ : Below (everyDivisor P B) (askLaws (fun _ => P.bd) 𝒪.spec) μ) :
    1 - (P.N₃ + 3) * P.unit ε ≤ (GIVP P.n P.gamma (smoothingParameter ε)).wins B μ := by
  obtain ⟨κ, hκ, near⟩ := exists_dist_divisors (seen P 𝒪)
  replace near := (near (le_trans (by norm_num) ok.large)).trans (draws_le P hε range)
  replace hκ : ((divisors P).subst (withBits P)).Dist (askLaws (fun _ => P.bd) 𝒪.spec) κ := by
    rwa [Cryptography.laws_spec]
  have valid (D) (hD : D ∈ κ.support) (d) (hd : d ∈ D) : Par.Valid { P with d := d } :=
    { ok.valid with dvd := sure_divisors_withBits _ D (hκ.out hD) d hd }
  choose! ν dist better using fun D hD => exists_dist_best 𝒪 (valid D hD) hB
  obtain rfl := hμ.eq_of_dist ((always_reduce (indep_cols.2 hB)).dist_bind (hκ.bind dist))
  have missed : κ.prob {D | P.d ∉ D} ≤ 2 * P.unit ε := by
    have pow_le : 0.9 ^ P.n ≤ P.unit ε := le_add_of_nonneg_left ok.ε_pos.le
    linarith [PMF.pr_le_add_tv κ ((divisors P).law (.one (ideal (seen P 𝒪)))) {D | P.d ∉ D}, ok.pr_divisors]
  have found (D) (hD : D ∈ κ.support) (hd : P.d ∈ D) :
      1 - (P.N₃ + 1) * P.unit ε ≤ (GIVP P.n P.gamma (smoothingParameter ε)).wins B (ν D) :=
    have ⟨_, below, le⟩ := better D hD _ hd
    (wins_guesses ok hε range hB below).trans (le ..)
  rw [Search.wins, ← sub_le_comm, ← PMF.pr_compl]
  refine (PMF.pr_bind_le_add (c := (P.N₃ + 1) * P.unit ε) missed (by num [ok.unit_pos]) fun D hD hd => ?_).trans_eq
    (by ring)
  rw [PMF.pr_compl, sub_le_comm]
  exact found D hD (not_not.1 hd)

end

/-! ## The trusted machine -/

variable {n m q : ℕ} [NeZero q] {β βi δ ε : ℝ} {d c T : ℕ}
  {𝒪 : RandomFunction (Matrix (Fin n) (Fin m) (ZMod q)) fun _ => Fin m → ℤ} {B : RatMatrix n n}

/-- The numbers of the reduction, for the divisor `d`. -/
noncomputable abbrev par (n m q : ℕ) (β βi : ℝ) (d c T : ℕ) : Par := ⟨n, m, q, ⌊β ^ 2⌋₊, ⌊βi⌋₊, d, c, T⟩

theorem Setting.one_le (h : Setting n m q β βi δ c T 𝒪) : 1 ≤ βi := by
  by_contra! lt
  refine (h.δ_pos.trans_le h.success).ne' ?_
  rw [RandomFunction.success, show {a | _} = ∅ from Set.eq_empty_of_forall_notMem ?_]
  · simp
  · rintro z ⟨y, -, hy, h0, -⟩
    exact h0 (funext fun j => Int.abs_lt_one_iff.1 (mod_cast (hy.2 j).trans_lt lt))

theorem Setting.valid (h : Setting n m q β βi δ c T 𝒪) (hd : d ∣ q) : (par n m q β βi d c T).Valid :=
  ⟨h.n_pos, NeZero.ne q, Nat.floor_pos.2 h.one_le, hd⟩

/-- The divisor `d` has its share of the success probability. -/
@[expose] def Setting.Share (_ : Setting n m q β βi δ c T 𝒪) (d : ℕ) : Prop :=
  d ∣ q ∧ δ ≤ (q.divisors.filter (· ≤ ⌊βi⌋₊)).card * (1 - (par n m q β βi d c T).miss fun A =>
    ((𝒪.clip fun _ => (par n m q β βi d c T).bd) A).map (·.map (normal q)))

/-- The divisor that the proof of Lemma 3.6 fixes. -/
theorem Setting.exists_share (h : Setting n m q β βi δ c T 𝒪) : ∃ d : ℕ, d ≤ βi ∧ h.Share d := by
  have βi_nonneg : 0 ≤ βi := zero_le_one.trans h.one_le
  let P := par n m q β βi 1 c T
  suffices success : δ ≤ (seen P 𝒪).success (SISIn n m q (P.S m)) (uniformLaw _) by
    obtain ⟨d, dvd, le, share⟩ := exists_divisor (P := P) h.δ_pos success
    exact ⟨d, (Nat.le_floor_iff βi_nonneg).1 le, dvd, share⟩
  refine h.success.trans ?_
  simp only [RandomFunction.success, RandomFunction.clip, PMF.pr_bind, PMF.pr_map]
  refine PMF.ex_le_ex fun A _ => PMF.pr_mono _ ?_
  rintro o ⟨z, ho, ⟨norm_le, abs_le⟩, solves⟩
  obtain rfl : o = some z := ho
  have hz : z ∈ P.S m := by
    refine ⟨?_, fun j => ?_⟩
    · rw [Int.natCast_floor_eq_floor (sq_nonneg β), Int.le_floor]
      exact (sqrt_le_left h.β_pos.le).1 norm_le
    · rw [Int.natCast_floor_eq_floor βi_nonneg, Int.le_floor]
      simpa using abs_le j
  exact ⟨z, by simp [clip, Option.filter, Par.leafCount_le (P := P) hz], hz, solves⟩

private theorem Setting.ok (h : Setting n m q β βi δ c T 𝒪) (hd : h.Share d) (large : 16 ≤ n) (ε_pos : 0 < ε)
    (ε_le : ε ≤ 1 / 100) (M_le : (T * m : ℕ) * ε ≤ 1) :
    Ok (par n m q β βi d c T) (ideal (seen (par n m q β βi d c T) 𝒪))
      (δ / (q.divisors.filter (· ≤ ⌊βi⌋₊)).card) ε := by
  have card : (0 : ℝ) < (q.divisors.filter (· ≤ ⌊βi⌋₊)).card := mod_cast Finset.card_pos.2
    ⟨1, by simp [NeZero.ne, Nat.succ_le_iff, Nat.floor_pos, h.one_le]⟩
  have gap : (n ^ 2 * ⌊β ^ 2⌋₊ ^ c : ℝ) ≤ q ^ (2 * c) :=
    calc _ ≤ (n ^ 2 * (β ^ 2) ^ c : ℝ) := by gcongr; exact Nat.floor_le (sq_nonneg _)
      _ = (n * β ^ c) ^ 2 := by ring
      _ ≤ (q ^ c) ^ 2 := pow_le_pow_left₀ (mul_nonneg n.cast_nonneg (pow_pos h.β_pos c).le) h.gap 2
      _ = _ := by ring
  refine ⟨large, hd.1, sound_ideal _, fun _ => ideal_of_accurate _, div_pos h.δ_pos card, ?_, ?_, mod_cast gap,
    ε_pos, ε_le, M_le⟩
  · simp only [(dist_collide _).law_eq]
    exact (div_le_iff₀' card).2 hd.2
  · rw [mul_div_assoc', le_div_iff₀ card]
    exact h.tries

/-- Outside the range of the lemmas the bound for the error is at least one. -/
private theorem one_le_error (ε_pos : 0 < ε)
    (out : ¬(16 ≤ n ∧ ε ≤ 1 / 100 ∧ (T * m : ℕ) * ε ≤ 1 ∧ (scale n m c T : ℝ) ^ 40 * 0.9 ^ n ≤ 1)) :
    1 ≤ scale n m c T ^ 40 * (ε + 0.9 ^ n) := by
  let P : Par := ⟨n, m, 0, 0, 0, 0, c, T⟩
  have two_le : (2 : ℝ) ≤ scale n m c T := mod_cast P.two_le_u
  have hundred_le : (100 : ℝ) ≤ scale n m c T ^ 40 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two two_le 40)
  have M_le : ((T * m : ℕ) : ℝ) ≤ scale n m c T ^ 40 :=
    le_trans (mod_cast P.M_le) (pow_le_pow_right₀ (by linarith) (by norm_num : 3 ≤ 40))
  have pow_pos : (0 : ℝ) < 0.9 ^ n := by positivity
  simp only [not_and_or, not_le] at out
  obtain small | large | large | large := out
  · have pow_ge : (0.9 : ℝ) ^ 16 ≤ 0.9 ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) small.le
    calc (1 : ℝ) ≤ 100 * (0 + 0.9 ^ 16) := by norm_num
      _ ≤ _ := by gcongr
  · calc (1 : ℝ) = 100 * (1 / 100 + 0) := by norm_num
      _ ≤ _ := by gcongr
  · calc (1 : ℝ) ≤ (T * m : ℕ) * (ε + 0) := by linarith
      _ ≤ _ := by gcongr
  · calc (1 : ℝ) ≤ scale n m c T ^ 40 * (0 + 0.9 ^ n) := by linarith
      _ ≤ _ := by gcongr

/-- From the bound in the range of the lemmas to the two claims of the theorem. -/
private theorem Setting.wins_of_range (h : Setting n m q β βi δ c T 𝒪) (hd : h.Share d) (hε : 2⁻¹ ^ n ≤ ε)
    (hB : HasIndependentColumns B) {μ}
    (wins : ∀ {δ'}, Ok (par n m q β βi d c T) (ideal (seen (par n m q β βi d c T) 𝒪)) δ' ε →
      (scale n m c T : ℝ) ^ 40 * 0.9 ^ n ≤ 1 → 1 - ((par n m q β βi d c T).N₃ + 3) * (ε + 0.9 ^ n) ≤
        (GIVP n (par n m q β βi d c T).gamma (smoothingParameter ε)).wins B μ) :
    1 - scale n m c T ^ 40 * (ε + 0.9 ^ n) ≤ (GIVP n (factor n q β βi) (smoothingParameter ε)).wins B μ ∧
    1 - scale n m c T ^ 40 * (ε + 0.9 ^ n) ≤
      (SIVP n (factor n q β βi * √(log (2 * n * (1 + 1 / ε)) / π))).wins B μ := by
  have ε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε
  have β_pos : 0 < β := h.β_pos
  have βi_nonneg : 0 ≤ βi := zero_le_one.trans h.one_le
  have gamma_le : (par n m q β βi d c T).gamma ≤ factor n q β βi := by
    have root_le : √(⌊β ^ 2⌋₊ : ℝ) ≤ β := sqrt_le_iff.2 ⟨β_pos.le, Nat.floor_le (sq_nonneg _)⟩
    unfold Par.gamma factor
    gcongr
    exact Nat.floor_le βi_nonneg
  have givp : 1 - scale n m c T ^ 40 * (ε + 0.9 ^ n) ≤ (GIVP n (factor n q β βi) (smoothingParameter ε)).wins B μ := by
    by_cases range : 16 ≤ n ∧ ε ≤ 1 / 100 ∧ (T * m : ℕ) * ε ≤ 1 ∧ (scale n m c T : ℝ) ^ 40 * 0.9 ^ n ≤ 1
    · obtain ⟨large, ε_le, M_le, small⟩ := range
      refine le_trans ?_ ((wins (h.ok hd large ε_pos ε_le M_le) small).trans
        ((sub_GIVP fun B _ => mul_le_mul_of_nonneg_right gamma_le (Euclid.eta_nonneg ε _)).wins_le hB _))
      gcongr
      exact_mod_cast N₃_lt (par n m q β βi d c T)
    · exact (sub_nonpos.2 (one_le_error ε_pos range)).trans (PMF.pr_nonneg ..)
  refine ⟨givp, givp.trans ((sub_SIVP_GIVP fun B hB => ?_).wins_le hB μ)⟩
  have eta_le := Euclid.eta_le_lam (isLat_latP B) ε_pos
  rw [hB.rk_latP] at eta_le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left eta_le (by unfold factor; positivity)

/-- [MP13] Theorem 3.8 on the trusted machine; the program runs the reduction for each candidate for the divisor `d`. -/
theorem exists_reduces : ∃ᵈ s : MadeAfter, Reduces s.oalg := by
  let ι := {x : Σ P : Par, QMat P.n // Par.Valid { x.1 with d := 1 } ∧ Indep (cols x.2)}
  let x (i : ι) := ((i.1.1.n, i.1.1.m, i.1.1.q, i.1.1.b2, i.1.1.bi, i.1.1.c, i.1.1.T), i.1.2)
  have given : Poly (told (fun i : ι => i.1.1.u) x) fun i => (UnaryNumber.mk i.1.1.u, x i) := .given
  have numbers := given.snd.fst
  have rest := numbers.snd.snd.snd.snd
  have u := PolyU.bd given.fst
  obtain ⟨s, hs⟩ := (fast_everyDivisor (Γ := told (fun i : ι => i.1.1.u) x) (P := fun i : ι => { i.1.1 with d := 1 })
    (B := fun i => i.1.2) (fun i => i.2.1) (fun i => i.2.2) (PolyEnum.un given.snd.snd.enum_of_matrix)
    (.of_bd numbers.snd.fst (u.of_le fun i => i.1.1.m_le_u)) numbers.snd.snd.fst numbers.snd.snd.snd.fst rest.fst
    (.const 1) (.of_bd rest.snd.fst (u.of_le fun i => i.1.1.c_le_u))
    (.of_bd rest.snd.snd (u.of_le fun i => i.1.1.T_le_u)) u given.snd.snd).exists_oalg
  have input := (poly_untold (u := fun i : ι => i.1.1.u) (x := x)).fst
  have last := input.snd.snd.snd.snd.snd
  obtain ⟨g, finds⟩ := exists_ticker (u := fun i : ι => i.1.1.u) (x := x)
    ((((input.fst.nat_add input.snd.fst).nat_add last.snd).nat_add (.const 2)).nat_pow
      (PolyU.of_bd last.fst (pbd_untold.of_le fun i => i.1.1.c_le_u)).un_succ)
  refine ⟨(g, s), rfl, inferInstance, Draw.Reals.quick, fun n m q _ β βi δ c T 𝒪 h B hB => ?_⟩
  have carries := (hs ⟨⟨par n m q β βi 1 c T, B⟩, h.valid (one_dvd q), indep_cols.2 hB⟩).after (finds _)
  refine ⟨carries.executes, fun ε hε => carries.law fun μ hμ => ?_⟩
  obtain ⟨d, -, share⟩ := h.exists_share
  exact h.wins_of_range share hε hB fun ok range =>
    wins_everyDivisor ok hε range hB ((everyDivisor_with (par n m q β βi d c T) B 1).subst
      (motive := fun t => Below t _ μ) hμ)

/-! ## Polynomially bounded parameters -/

/-- The hypothesis `q ≥ β n^a` of the theorem gives `Setting.gap` for `c ≥ 1/a`. -/
theorem gap_of {n q c : ℕ} {β a : ℝ} (hn : 1 ≤ n) (hβ : 0 < β) (h : β * (n : ℝ) ^ a ≤ q) (hc : 1 ≤ a * c) :
    n * β ^ c ≤ (q : ℝ) ^ c := by
  have n1 : (1 : ℝ) ≤ n := mod_cast hn
  calc n * β ^ c = β ^ c * (n : ℝ) ^ (1 : ℝ) := by rw [rpow_one, mul_comm]
    _ ≤ β ^ c * (n : ℝ) ^ (a * c) := by gcongr
    _ = (β * (n : ℝ) ^ a) ^ c := by rw [mul_pow, rpow_mul (by linarith), rpow_natCast]
    _ ≤ _ := by gcongr

end QL.MP13
