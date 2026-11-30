/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MP13.Lattice
public import QL.Prob.Distance.NearMix
import QL.Lattice.Smoothing.Subspace
import QL.Lattice.Gauss.Tail.Basic
import QL.Prob.Tail.Span

/-! # [MP13] Section 3.2: samples whose vector is a discrete Gaussian of the stated width -/

public section

namespace QL.MP13

open P02 Euclid Real Draw

variable {n : ℕ} {α : Type} {B : QMat n} {W W' : Set ℚ} {e e' ε : ℝ} {r s : ℚ} {w : List ℚ} {l : List (Sample n)}

/-- `(y, s²)` with `y ∼ D_(Λ,s)`; the argument is `s²`. -/
@[expose] noncomputable def gaussS (B : QMat n) (s : ℚ) : PMF (Sample n) := (exact (cols B) √s 0).map (·, s)

/-- Independent samples; `w` lists the squares of the widths. -/
@[expose] noncomputable def gaussList (B : QMat n) (w : List ℚ) : PMF (List (Sample n)) := w.mapM (gaussS B)

/-- Up to statistical distance `e`, the output is a sample `(y, s²)` with `s² ∈ W` and `y ∼ D_(Λ,s)`. -/
abbrev Mixed (B : QMat n) : Set ℚ → ℝ → PMF (Option (Sample n)) → Prop := PMF.NearMix fun s => (gaussS B s).map some

/-! ## Independent samples -/

/-- A sublist that is chosen by the widths. -/
theorem map_filter_gaussList (w : List ℚ) (p : ℚ → Bool) :
    (gaussList B w).map (·.filter fun x => p x.2) = gaussList B (w.filter p) := by
  induction w with
  | nil => simp [gaussList, pmf]
  | cons s w ih =>
    simp only [gaussList] at ih ⊢
    cases hp : p s <;> simp [gaussS, hp, ← ih, pmf]

/-- A member that is chosen by the widths. -/
theorem map_find_gaussList {p : ℚ → Bool} (h : w.find? p = some s) :
    (gaussList B w).map (·.find? fun x => p x.2) = (gaussS B s).map some := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    simp only [gaussList, PMF.mapM_cons, PMF.map_bind, PMF.map_map, gaussS, PMF.bind_map'] at ih ⊢
    cases hp : p a with
    | true =>
      obtain rfl : a = s := by simpa [hp] using h
      simp only [List.find?_cons, hp]
      exact congrArg (PMF.bind _) (funext fun _ => PMF.map_const _ _)
    | false => simp only [List.find?_cons, hp, ih (by simpa [hp] using h), PMF.bind_const]

theorem map_snd_of_mem_gaussList (h : l ∈ (gaussList B w).support) : l.map (·.2) = w := by
  replace h := PMF.mem_support_mapM.1 h
  induction h with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    simp [ih]

theorem mem_of_mem_gaussList (hB : Indep (cols B)) (hw : ∀ s ∈ w, 0 < s) (h : l ∈ (gaussList B w).support) :
    ∀ x ∈ l, x.1 ∈ listSpan ℤ (cols B) := by
  intro x hx
  obtain ⟨s, hs, drawn⟩ := PMF.exists_of_mem_support_mapM h hx
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 drawn
  simpa using (mem_support_exact hB (sqrt_pos.2 (mod_cast hw s hs))).1 hy

/-- Theorem 3.3 as the proof of Lemma 3.5 uses it. -/
theorem tv_sum_gaussList (hn : 1 ≤ n) (hB : Indep (cols B)) (hε : 0 < ε) (ne_nil : w ≠ [])
    (hw : ∀ s ∈ w, 2 * smoothingParameter ε (latB B) ^ 2 ≤ s) :
    ((gaussList B w).map fun l => (l.map (·.1)).sum).totalVariation (exact (cols B) √(w.sum : ℚ) 0) ≤
      4 * n * w.length * ε := by
  obtain ⟨m, v, rfl⟩ : ∃ m, ∃ v : Fin m → ℚ, w = List.ofFn v := ⟨_, w.get, w.ofFn_get.symm⟩
  have j₀ : Fin m := ⟨0, by simpa using List.length_pos_iff.2 ne_nil⟩
  rw [List.forall_mem_ofFn_iff] at hw
  have pos (j) : (0 : ℝ) < v j := lt_of_lt_of_le (by positivity) (hw j)
  have wide (j) : √2 * 1 * smoothingParameter ε (latB B) ≤ √(v j) :=
    le_sqrt_of_sq_le (by rw [mul_one, mul_pow, sq_sqrt zero_le_two]; exact hw j)
  have coprime : (Finset.univ.gcd fun _ : Fin m => (1 : ℤ)) = 1 := by
    rw [← content_eq]
    exact Int.eq_one_of_dvd_one (by positivity) (content_dvd _ j₀)
  have width : ∑ j, (((1 : ℤ) : ℝ) * √(v j)) ^ 2 = ((List.ofFn v).sum : ℚ) := by
    simp [List.sum_ofFn, sq_sqrt (pos _).le]
  have width_pos : (0 : ℝ) < ((List.ofFn v).sum : ℚ) := by
    rw [List.sum_ofFn, Rat.cast_sum]
    exact Finset.sum_pos (fun j _ => pos j) ⟨j₀, Finset.mem_univ _⟩
  have close := convolution_of_gcd_eq_one (c := fun _ => toSpace 0) hB.isLat (latB_ne_bot hn hB) hε coprime (by simp)
    (by simp) (by simp) wide
  rw [width, (spans_latB hB).rk_eq_fin, ← map_pi_exact hB fun j => sqrt_pos.2 (pos j)] at close
  rw [← PMF.tv_map_of_injective _ _ toSpace_injective, map_exact hB (sqrt_pos.2 width_pos),
    map_zero toSpace,
    List.length_ofFn]
  convert close using 2
  simp only [gaussList, PMF.mapM_ofFn, gaussS, ← PMF.map_pi, PMF.map_map]
  simp [List.map_ofFn, List.sum_ofFn]

private theorem pr_gaussS (hB : Indep (cols B)) (hs : (0 : ℝ) < s) (A : Set (Vec (Fin n))) :
    (gaussS B s).prob {a | toSpace a.1 ∈ A} = (latticeGaussian (latB B) √s 0).prob {y | (y : Vec (Fin n)) ∈ A} :=
  calc _ = ((exact (cols B) √s 0).map toSpace).prob A := by
        simp only [gaussS, PMF.pr_map, Set.preimage, Set.mem_ofPred_eq]
    _ = _ := by rw [map_exact hB (sqrt_pos.2 hs), map_zero toSpace, cosetLaw_zero, PMF.pr_map]; rfl

private theorem pr_gaussS_mem (hn : 1 ≤ n) (hB : Indep (cols B)) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hs : 2 * smoothingParameter ε (latB B) ^ 2 ≤ s) {H : Submodule ℝ (Vec (Fin n))} (hH : H ≠ ⊤) :
    (gaussS B s).prob {a | toSpace a.1 ∈ H} ≤ 0.9 := by
  have outside : 1 / 10 ≤ (latticeGaussian (latB B) √s 0).prob {y : latB B | (y : Vec (Fin n)) ∈ (H : Set _)}ᶜ :=
    outside_subspace hB.isLat hε hε' (le_sqrt_of_sq_le (by rwa [mul_pow, sq_sqrt zero_le_two]))
      (by rwa [(spans_latB hB).top, top_le_iff])
  rw [PMF.pr_compl] at outside
  exact (pr_gaussS hB (lt_of_lt_of_le (by positivity) hs) H).trans_le (by linarith)

private theorem pr_gaussS_long (hB : Indep (cols B)) (hs : (0 : ℝ) < s) (hr : n * s ≤ r) :
    (gaussS B s).prob {a | r < P02.normSq a.1} ≤ 0.9 ^ n :=
  calc _ ≤ (gaussS B s).prob {a | toSpace a.1 ∈ {y | √n * √s ≤ ‖y‖}} := by
        refine PMF.pr_mono _ fun a long => le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [mul_pow, sq_sqrt hs.le, sq_sqrt (Nat.cast_nonneg _), norm_vecR_sq]
        exact_mod_cast hr.trans (le_of_lt long)
    _ ≤ 0.9 ^ n := by
        rw [pr_gaussS hB hs]
        exact pr_latticeGaussian_tail_one hB.isLat (sqrt_pos.2 hs) (spans_latB hB).rk_eq_fin.le

/-- The vectors of the samples have squared lengths at most `r`, and they include `n` linearly independent ones. -/
@[expose] def Spanning (r : ℚ) (l : List (Sample n)) : Prop :=
  (∀ x ∈ l, P02.normSq x.1 ≤ r) ∧ independent (l.map (·.1)) ≠ none

theorem Spanning.short {U} (h : Spanning r l) (hU : independent (l.map (·.1)) = some U) :
    ∀ u ∈ U, P02.normSq u ≤ r := by
  intro u hu
  obtain ⟨-, -, sub⟩ := independent_spec hU
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (sub u hu)
  exact h.1 x hx

/-- With overwhelming probability, `n²` samples are all short and include `n` linearly independent vectors. -/
theorem pr_not_spanning (hn : 1 ≤ n) (hB : Indep (cols B)) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (len : n ^ 2 ≤ w.length)
    (hw : ∀ s ∈ w, 2 * smoothingParameter ε (latB B) ^ 2 ≤ s ∧ n * s ≤ r) :
    (gaussList B w).prob {l | ¬Spanning r l} ≤ (w.length + n) * 0.9 ^ n := by
  obtain ⟨m, v, rfl⟩ : ∃ m, ∃ v : Fin m → ℚ, w = List.ofFn v := ⟨_, w.get, w.ofFn_get.symm⟩
  rw [List.forall_mem_ofFn_iff] at hw
  rw [List.length_ofFn] at len ⊢
  have long := PMF.pr_pi_exists_le_card_mul (μ := fun j => gaussS B (v j)) fun j =>
    pr_gaussS_long hB (lt_of_lt_of_le (by positivity) (hw j).1) (hw j).2
  have deficient := PMF.pr_pi_span_ne_top_le (K := ℝ) (v := fun a : Sample n => toSpace a.1) (t := n)
    (fun j => gaussS B (v j)) (by norm_num) (fun j H hH => pr_gaussS_mem hn hB hε hε' (hw j).1 hH)
    (by simpa [sq] using len)
  rw [gaussList, PMF.mapM_ofFn, PMF.pr_map]
  refine (PMF.pr_mono _ fun x bad => ?_).trans
    ((PMF.pr_union_le ..).trans ((add_le_add long deficient).trans_eq (by simp [add_mul])))
  refine or_iff_not_imp_left.2 fun short spans => bad ⟨by simpa using short, independent_ne_none ?_⟩
  rw [← top_le_iff, ← spans, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact fam_mem_spanL (List.mem_map_of_mem (List.mem_ofFn.2 ⟨j, rfl⟩))

/-! ## Mixtures -/

theorem mixed_gaussS (h : s ∈ W) : Mixed B W 0 ((gaussS B s).map some) := .single h

/-- Independent samples: first the widths, then the vectors. -/
theorem Mixed.each {l : List α} {f : α → PMF (Option (Sample n))} (h : ∀ a ∈ l, Mixed B W e (f a)) :
    ∃ ν : PMF (List ℚ), (∀ w ∈ ν.support, w.length = l.length ∧ ∀ s ∈ w, s ∈ W) ∧
      ((l.mapM f).map allSome).totalVariation ((ν.bind (gaussList B)).map some) ≤ l.length * e := by
  choose! ν widths near using h
  simp only [← PMF.map_bind] at near
  refine ⟨l.mapM ν, fun w hw => ⟨PMF.length_of_mem_support_mapM hw, fun s hs => ?_⟩, ?_⟩
  · obtain ⟨a, ha, drawn⟩ := PMF.exists_of_mem_support_mapM hw hs
    exact widths a ha drawn
  · have interchange : ((l.mapM ν).bind (gaussList B)).map some =
        (l.mapM fun a => ((ν a).bind (gaussS B)).map some).map allSome := by
      rw [← PMF.map_mapM, ← PMF.bind_mapM, PMF.map_map]
      congr 1
      funext r
      simp [allSome]
    rw [interchange]
    exact (PMF.tv_map_le ..).trans (PMF.tv_mapM_le near)

/-! ## Texts that produce samples -/

variable {P : Par} {O : ∀ x, PMF (P.Sg.Answer x)} {B : QMat P.n} {t : Alg P.Sg (Option (Sample P.n))} {k : ℕ}

/-- The text halts, and its output is a sample as in `Mixed`. -/
structure Gives (O : ∀ x, PMF (P.Sg.Answer x)) (B : QMat P.n) (W : Set ℚ) (e : ℝ)
    (t : Alg P.Sg (Option (Sample P.n))) : Prop where
  halts : t.HasLaw O
  mixed : Mixed B W e (t.law (.one O))

theorem Gives.exists_via {f : List (Sample P.n) → Alg P.Sg (Option α)} (h : Gives O B W e t) (k : ℕ)
    (hf : ∀ l, (f l).HasLaw O) : (via P t k f).HasLaw O ∧
      ∃ ν : PMF (List ℚ), (∀ w ∈ ν.support, w.length = k ∧ ∀ s ∈ w, s ∈ W) ∧
        ((via P t k f).law (.one O)).totalVariation (ν.bind fun w => (gaussList B w).bind fun l => (f l).law (.one O)) ≤
          k * e := by
  let rest (o : Option (List (Sample P.n))) := o.elim (.pure none) fun l => (f l).law (.one O)
  have dist : (via P t k f).Dist (.one O)
      (((List.range k).mapM fun _ => t.law (.one O) : PMF _).bind fun r => rest (allSome r)) := by
    refine .bind (.mapA fun _ _ => h.halts) fun r _ => ?_
    cases allSome r
    exacts [.pure _, hf _]
  obtain ⟨ν, widths, near⟩ := Mixed.each (l := List.range k) (f := fun _ => t.law (.one O)) fun _ _ => h.mixed
  rw [List.length_range] at widths near
  refine ⟨dist.halts, ν, widths, ?_⟩
  replace near := (PMF.tv_bind_left _ _ rest).trans near
  rwa [PMF.bind_map', PMF.bind_map', PMF.bind_bind, ← dist.law_eq] at near

theorem Gives.via {f : List (Sample P.n) → Alg P.Sg (Option (Sample P.n))} (h : Gives O B W e t)
    (halts : ∀ l, (f l).HasLaw O) (hf : ∀ w : List ℚ, w.length = k → (∀ s ∈ w, s ∈ W) →
      Mixed B W' e' ((gaussList B w).bind fun l => (f l).law (.one O))) : Gives O B W' (k * e + e') (via P t k f) := by
  obtain ⟨stops, ν, widths, near⟩ := h.exists_via k halts
  exact ⟨stops, (PMF.NearMix.bind fun w hw => hf w (widths w hw).1 (widths w hw).2).of_tv near⟩

end QL.MP13
