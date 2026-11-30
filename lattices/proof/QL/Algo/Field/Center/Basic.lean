/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Tail.Growth
public import QL.Algo.Field.Center.Move
import QL.Algo.Field.Center.Compare
import QL.Run.Party.Texts.Lines
import QL.Algo.Lattice.Rat.Chol
import QL.Algo.Lattice.Data.Basis
public import QL.Close.Party.Next
import QL.Prob.Pmf.Bits
import QL.Data.Real.Fun
import QL.Num.Round.Log

/-! # The oracle hidden center problem [PRS17, Proposition 4.4], in every dimension

The algorithm `find k κ s` is given `s = ϱ²`. A query `(z, i)` stands for the call `𝒪(z, i Δ)`. -/

public section

namespace QL.OHCP

section
open Real Common

/-- The hypotheses of [PRS17, Proposition 4.4] on the oracle `O`, for the scale `ϱ`, the center `c = z*`, the function
`p`, `pInf = p_∞` and `a = a*`; `peak`, `decay`, `lipschitz` are the items (1) to (3). The clause on acceptance is
needed for rational points and multiples of `Δ` only, (2) for `t ≥ 0` only; the query `(z, i)` stands for the call
`𝒪(z, i Δ)`. -/
structure HiddenAt {k : ℕ} (κ ϱ Δ : ℝ) (O : (Fin k → ℚ) × ℕ → PMF Bool) (c : EuclideanSpace ℝ (Fin k)) (p : ℝ → ℝ)
    (pInf a : ℝ) : Prop where
  lower : exp (-κ) * ϱ ≤ ‖c‖
  upper : ‖c‖ ≤ ϱ
  mem : ∀ t, p t ∈ Set.Icc 0 1
  accepts : ∀ z i, toSpace z ≠ c → ‖toSpace z - c‖ ≤ (1 + 1 / κ) * ϱ →
    (O (z, i)).prob {true} = p (i * Δ + log ‖toSpace z - c‖)
  inf_mem : pInf ∈ Set.Icc 0 1
  nonneg : 0 ≤ a
  peak : 1 / κ ≤ p (a + log ‖c‖) - pInf
  decay : ∀ t, 0 ≤ t → |p (t + log ‖c‖) - pInf| ≤ 2 * exp (-t / κ)
  lipschitz : ∀ t t', |p (t + log ‖c‖) - p (t' + log ‖c‖)| ≤ κ * |t - t'|

/-- The same for a natural number `κ` and the number `Δ` of the algorithm. -/
abbrev Hidden {k : ℕ} (κ : ℕ) (ϱ : ℝ) (O : (Fin k → ℚ) × ℕ → PMF Bool) (c : EuclideanSpace ℝ (Fin k)) (p : ℝ → ℝ)
    (pInf a : ℝ) : Prop := HiddenAt κ ϱ (Delta k κ) O c p pInf a

end

open Cryptography

/-- The algorithm as a party. -/
@[expose] noncomputable def find [∀ q : ℚ, HasApp (Real.exp q)] (k κ : ℕ) (s : ℚ) : Process (sig k) (Fin k → ℚ) :=
  (findText k κ s).party

theorem Delta_nonneg (k κ : ℕ) : 0 ≤ Delta k κ := one_div_nonneg.2 (Nat.cast_nonneg _)

theorem Delta_le_one (k κ : ℕ) : Delta k κ ≤ 1 := (one_div _).trans_le (Nat.cast_inv_le_one _)

/-! ## The algorithm for the oracle hidden center problem runs in polynomial time -/

section Eff

variable {Γ : Ctx} {k κ K : Γ.ι → ℕ} {s : Γ.ι → ℚ}

derive_poly unary prec tmax grid last reps rounds steps depth conf imax calls
derive_poly Delta
@[poly] theorem poly_scale (hk : PolyU Γ k) (hκ : PolyU Γ κ) (hs : Poly Γ s) :
    Poly Γ fun i => scale (k i) (κ i) (s i) :=
  sqrtBelow.poly (by poly) (by poly : Poly Γ fun i => s i / (κ i ^ 2 * k i))

variable {X : Γ.ι → Type} [∀ i, Enc (X i)] {ex : Γ.ι → Bool}

derive_poly freq as EffT _ ⊤
derive_poly peak [Poly.rat_foldr_max]
derive_poly height as EffT _ ⊤

/-- The running time in [PRS17, Lemma 4.2]. -/
@[poly] theorem effT_compare {x y : ∀ i, X i} (hK : PolyU Γ K) (hx : Poly Γ x) (hy : Poly Γ y) :
    EffT Γ ex (fun _ => ⊤) fun i => compare (K i) (x i) (y i) := by
  poly [compare]

derive_poly vec

theorem ceil_mul_Delta_le (k κ j : ℕ) : ⌈((j * Delta k κ : ℚ) : ℝ)⌉₊ ≤ j :=
  Nat.ceil_le.2 (mod_cast mul_le_of_le_one_right j.cast_nonneg (Delta_le_one k κ))

@[poly] theorem poly_growth {j : Γ.ι → ℕ} (hk : PolyU Γ k) (hκ : PolyU Γ κ) (hj : PolyU Γ j) :
    Poly Γ fun i => growth (k i) (κ i) (j i) := by
  have : PolyA Γ fun i => app (Real.exp (j i * Delta (k i) (κ i) : ℚ)) :=
    PolyA.expRat (by poly) (hj.bd.of_le fun _ => ceil_mul_Delta_le ..)
  poly [growth]

@[poly] theorem poly_shrink {u : Γ.ι → ℕ} (hk : PolyU Γ k) (hκ : PolyU Γ κ) (hu : Poly Γ u) :
    Poly Γ fun i => shrink (k i) (κ i) (u i) := by
  have : PolyA Γ fun i => app (Real.exp (-(2 * κ i * u i / 2 ^ depth (k i) (κ i)) : ℚ)) :=
    PolyA.expRat (by poly) ((PBd.const 0).of_le fun _ => Nat.ceil_le.2 (mod_cast neg_nonpos.2 (by positivity)))
  poly [shrink]

derive_poly advance as EffT false ⊤ given unary k, unary κ

private theorem abs_shrink_le (k κ u : ℕ) : |shrink k κ u| ≤ 2 ^ depth k κ + 2 := by
  have near := abs_le.1 (app_spec (Real.exp (-(2 * κ * u / 2 ^ depth k κ) : ℚ)) (depth k κ))
  have le_one : Real.exp (-(2 * κ * u / 2 ^ depth k κ) : ℚ) ≤ 1 :=
    Real.exp_le_one_iff.2 (mod_cast neg_nonpos.2 (by positivity))
  have pos := Real.exp_pos (-(2 * κ * u / 2 ^ depth k κ) : ℚ)
  rw [shrink]
  generalize app (Real.exp (-(2 * κ * u / 2 ^ depth k κ) : ℚ)) (depth k κ) = a at near ⊢
  have unit : (2⁻¹ : ℝ) ^ depth k κ * 2 ^ depth k κ = 1 := by simp
  have scale_pos : (0 : ℝ) < 2 ^ depth k κ := by positivity
  have lo : -1 ≤ ⌊a * 2 ^ depth k κ⌋ := Int.le_floor.2 (by rw [← Rat.cast_le (K := ℝ)]; push_cast; nlinarith)
  have hi : ⌊a * 2 ^ depth k κ⌋ ≤ 2 ^ depth k κ + 1 :=
    Int.cast_le.1 ((Int.floor_le _).trans (by rw [← Rat.cast_le (K := ℝ)]; push_cast; nlinarith))
  have int_pos : (0 : ℤ) < 2 ^ depth k κ := by positivity
  rw [abs_le]
  omega

/-- The coordinates of `z` are multiples of one number, as small as after `m` steps. -/
private def OnGrid (k κ : ℕ) (d : ℚ) (m : ℕ) (z : Fin k → ℚ) : Prop :=
  ∀ j, ∃ n : ℤ, |n| ≤ m * (2 ^ depth k κ + 2) ∧ z j = d / 2 ^ depth k κ * n

section
variable {k κ m m' : ℕ} {d : ℚ} {z : Fin k → ℚ}

private theorem OnGrid.mono (h : OnGrid k κ d m z) (le : m ≤ m') : OnGrid k κ d m' z :=
  fun j => (h j).imp fun _ hn => ⟨hn.1.trans (by gcongr), hn.2⟩

private theorem OnGrid.move (h : OnGrid k κ d m z) (i σ u) :
    OnGrid k κ d (m + 1) (z + vec k i σ (d / 2 ^ depth k κ * shrink k κ u)) := fun j => by
  obtain ⟨n, hn, e⟩ := h j
  obtain ⟨n', hn', e'⟩ : ∃ n' : ℤ, |n'| ≤ 2 ^ depth k κ + 2 ∧
      vec k i σ (d / 2 ^ depth k κ * shrink k κ u) j = d / 2 ^ depth k κ * n' := by
    by_cases place : j.1 = i
    · cases σ
      · exact ⟨_, (abs_neg _).trans_le (abs_shrink_le k κ u), by simp [place, vec]⟩
      · exact ⟨_, abs_shrink_le k κ u, by simp [place, vec]⟩
    · exact ⟨0, by positivity, by simp [place, vec]⟩
  refine ⟨n + n', (abs_add_le ..).trans ?_, by rw [Pi.add_apply, e', e]; push_cast; ring⟩
  push_cast
  linarith

private theorem out_walk :
    ∀ {m z}, (Process.iter (fun _ => advance k κ d) 0 m).CanReturn (AllowedAnswers.add ⊤ ⊤) z → OnGrid k κ d m z
  | 0, z, h => fun _ => ⟨0, by simp, by rw [h]; simp⟩
  | m + 1, z, h => by
    simp only [Process.iter, advance, Process.bind_eq, Process.out_bind, Process.out_step] at h
    obtain ⟨y, before, i, -, u, -, σ, -, v, rfl, yes, -, rfl⟩ := h
    cases yes
    · exact (out_walk before).mono m.le_succ
    · exact (out_walk before).move i σ u

end

private theorem small_grid {d : Γ.ι → ℚ} (hk : PolyU Γ k) (hκ : PolyU Γ κ) (hd : Poly Γ d) :
    Small Γ (fun i => Fin (k i) → ℚ) fun i => OnGrid (k i) (κ i) (d i) (steps (k i) (κ i)) :=
  .pi (.fin hk) ((Small.int_abs_le (a := fun i => steps (k i) (κ i) * (2 ^ depth (k i) (κ i) + 2)) (by poly)).image
    (f := fun i (n : ℤ) => d i / 2 ^ depth (k i) (κ i) * (n : ℚ)) (by poly))

private theorem small_walk {d : Γ.ι → ℚ} (hk : PolyU Γ k) (hκ : PolyU Γ κ) (hd : Poly Γ d) :
    Small Γ (fun i => Fin (k i) → ℚ) fun i z => ∃ m ≤ steps (k i) (κ i),
      (Process.iter (fun _ => advance (k i) (κ i) (d i)) 0 m).CanReturn (AllowedAnswers.add ⊤ ⊤) z :=
  (small_grid hk hκ hd).mono fun _ _ ⟨_, le, h⟩ => (out_walk h).mono le

/-- The running time in [PRS17, Proposition 4.4]. -/
@[poly] theorem effT_findText (hk : PolyU Γ k) (hκ : PolyU Γ κ) (hs : Poly Γ s) :
    EffT Γ (fun _ => false) (fun _ => ⊤) fun i => findText (k i) (κ i) (s i) := by
  poly [findText]
  exact (small_walk hk.weaken⁺ hκ.weaken⁺ Poly.var.weaken).mono fun p _ o => Process.eq_of_out_step p.2.2 ▸ o

theorem small_findText (hk : PolyU Γ k) (hκ : PolyU Γ κ) (hs : Poly Γ s) :
    Small Γ (fun i => Fin (k i) → ℚ) fun i => (findText (k i) (κ i) (s i)).CanReturn (AllowedAnswers.add ⊤ ⊤) :=
  (small_walk hk hκ (poly_scale hk hκ hs)).mono fun _ _ o =>
    have ⟨_, first, rest⟩ := Process.out_bind.1 o
    have ⟨_, start, rest⟩ := Process.out_bind.1 rest
    ⟨_, le_rfl, Process.eq_of_out_step first ▸ Process.eq_of_out_step start ▸ rest⟩

end Eff

open Real Common Process

/-! ## Markov chains -/

section Chain

variable {σ : Type} {g : σ → PMF σ} {I : Set σ} {count : σ → ℕ} {p : ℝ}

/-- The law of the state after `n` steps with the transition laws `g`. -/
private noncomputable abbrev chain (g : σ → PMF σ) (n : ℕ) (x : σ) : PMF σ := (List.range n).foldlM (fun x _ => g x) x

/-- [PRS17, Lemma 2.17]: a count that grows with probability at least `p`, given the past. -/
private theorem pr_count_le (stay : ∀ x ∈ I, ∀ y ∈ (g x).support, y ∈ I ∧ count x ≤ count y)
    (grow : ∀ x ∈ I, p ≤ (g x).prob {y | count x < count y}) (hp : 0 ≤ p) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) {x}
    (hx : x ∈ I) :
    (chain g N x).prob {y | t ≤ N * p - (count y - count x)} ≤ exp (-t ^ 2 / (2 * N)) := by
  have mem : p ∈ Set.Icc 0 1 := ⟨hp, (grow x hx).trans (PMF.pr_le_one ..)⟩
  have lower : IsLowerSet {j : ℕ | t ≤ N * p - (j - count x)} := fun _ _ le few =>
    few.out.trans (by gcongr)
  calc _ ≤ _ := PMF.pr_foldlM_le lower mem (fun _ _ => stay) (fun _ _ y hy _ => grow y hy) hx
    _ ≤ exp (-2 * t ^ 2 / N) := by
        simpa [(PMF.real_bernoulliReal mem).1, le_sub_comm] using (PMF.bernoulliReal p).pr_successes_le N ht
    _ ≤ _ := by
        rw [exp_le_exp, ← div_div]
        gcongr
        linarith [sq_nonneg t]

end Chain

/-! ## The guided random walk -/

attribute [local irreducible] move

section Walk

variable {k κ : ℕ} {s : ℚ} {O : (Fin k → ℚ) × ℕ → PMF Bool} {c : EuclideanSpace ℝ (Fin k)} {p : ℝ → ℝ}
  {pInf a : ℝ} {d : ℚ} {z v : Fin k → ℚ}

variable (O κ s) in
/-- The law of the vector `v_i` and the answer of the subprocedure. -/
private noncomputable def draw [∀ q : ℚ, HasApp (exp q)] (z : Fin k → ℚ) : PMF ((Fin k → ℚ) × Bool) :=
  (move k κ (scale k κ s)).bind fun v => ((compare (conf k κ) z (z + v)).party.call O).map (v, ·)

private theorem call_advance [∀ q : ℚ, HasApp (exp q)] (z : Fin k → ℚ) :
    (advance k κ (scale k κ s) z).party.call O = (draw κ s O z).map fun e => if e.2 then z + e.1 else z := by
  simp only [advance, draw, move, party_bind, party_sample, party_step, ret_bind, call_bind, call_lift, call_ret,
    bind, pure, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.map_comp]
  rfl

variable (κ c) in
/-- The answer `b`, corrected: NO if `s₁ ≤ s₂`, and YES if `s₂ ≤ s₁ - 1/λ`. -/
private noncomputable def corrected (z v : Fin k → ℚ) (b : Bool) : Bool :=
  if ‖toSpace z - c‖ ≤ ‖toSpace (z + v) - c‖ then false
  else if ‖toSpace (z + v) - c‖ ≤ exp (-(1 / depth k κ)) * ‖toSpace z - c‖ then true else b

/-- `exp(-1/(4 κ k^(3/2)))` -/
private noncomputable abbrev factor (k κ : ℕ) : ℝ := exp (-(1 / (4 * κ * (k * √k))))

variable (κ s c) in
/-- A step of the walk with correct answers; the second component is the sum of the `X_i`. -/
private noncomputable def idealStep (x : (Fin k → ℚ) × ℕ) (e : (Fin k → ℚ) × Bool) : (Fin k → ℚ) × ℕ :=
  let z := if corrected κ c x.1 e.1 e.2 then x.1 + e.1 else x.1
  (z, if ‖toSpace z - c‖ ≤ factor k κ * ‖toSpace x.1 - c‖ ∨ ‖toSpace x.1 - c‖ ≤
    exp (-κ) * √s then
    x.2 + 1
    else x.2)

/-- With correct answers the distance to the center does not increase. -/
private theorem norm_idealStep_le (x : (Fin k → ℚ) × ℕ) (e) :
    ‖toSpace (idealStep κ s c x e).1 - c‖ ≤ ‖toSpace x.1 - c‖ := by
  by_cases farther : ‖toSpace x.1 - c‖ ≤ ‖toSpace (x.1 + e.1) - c‖
  · simp [idealStep, corrected, farther, -map_add]
  · simp only [idealStep]
    split
    exacts [(not_le.1 farther).le, le_rfl]

private theorem add_sub (z v : Fin k → ℚ) :
    toSpace z - c + toSpace v = toSpace (z + v) - c := by
  rw [map_add toSpace]
  abel

namespace Hidden

variable (h : Hidden κ √s O c p pInf a) (hκ : Confident k κ) (hs : 0 < s)
include h hκ

private theorem shape : Shape (conf k κ) (fun t => p (t + log ‖c‖)) pInf := by
  have hK : (κ : ℝ) ≤ conf k κ := by exact_mod_cast Nat.le_add_right ..
  have large : (200 : ℝ) ≤ conf k κ := by
    rw [conf, Nat.cast_add]
    linarith [hκ.mul_le_depth, hκ.thirteen_le]
  refine ⟨mod_cast large, fun _ => h.mem _, h.inf_mem, fun t => ?_, fun t t' => (h.lipschitz ..).trans (by gcongr)⟩
  rcases le_total 0 t with ht | ht
  · refine (h.decay t ht).trans ?_
    rw [neg_div, neg_div]
    gcongr
  · have trivial_bound : 1 ≤ exp (-t / conf k κ) := one_le_exp (div_nonneg (by linarith) (by positivity))
    rw [abs_le]
    constructor <;> linarith [(h.mem (t + log ‖c‖)).1, (h.mem (t + log ‖c‖)).2, h.inf_mem.1, h.inf_mem.2]

omit hκ in
include hs in
/-- The oracle `𝒪(z, ·)` is a shift of `𝒪(0, ·)`. -/
private theorem shift (h₁ : exp (-depth k κ) * √s ≤ ‖toSpace z - c‖)
    (h₂ : ‖toSpace z - c‖ ≤ (1 + 1 / κ) * √s) :
    -(conf k κ : ℝ) ≤ log ‖toSpace z - c‖ - log ‖c‖ ∧
      ∀ i : ℕ, (O (z, i)).prob {true} = p (log ‖toSpace z - c‖ - log ‖c‖ + i * mesh (conf k κ) + log ‖c‖) := by
  have off_center : 0 < ‖toSpace z - c‖ := lt_of_lt_of_le (by positivity) h₁
  refine ⟨?_, fun i => ?_⟩
  · have point_ge : -depth k κ + log √s ≤ log ‖toSpace z - c‖ := by
      rw [← log_exp (-depth k κ), ← log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity) h₁
    have center_le : log ‖c‖ ≤ log √s := log_le_log (lt_of_lt_of_le (by positivity) h.lower) h.upper
    have depth_le : (depth k κ : ℝ) ≤ conf k κ := mod_cast Nat.le_add_left ..
    linarith
  · rw [h.accepts z i (sub_ne_zero.1 (norm_pos_iff.1 off_center)) h₂]
    simp only [Delta, mesh]
    push_cast
    ring_nf

include hs

/-- The subprocedure answers correctly, except with probability `exp(-λ)`. -/
private theorem pr_wrong (lo : exp (-depth k κ) * √s ≤ ‖toSpace z - c‖) (hi : ‖toSpace z - c‖ ≤ ‖c‖)
    (lo' : exp (-depth k κ) * √s ≤ ‖toSpace (z + v) - c‖) (short : ‖toSpace v‖ ≤ 1 / κ * √s) :
    ((compare (conf k κ) z (z + v)).party.call O).prob {b | corrected κ c z v b ≠ b} ≤ exp (-depth k κ) := by
  have large := hκ.thirteen_le
  have depth_pos : (0 : ℝ) < depth k κ := by linarith [hκ.mul_le_depth]
  have pos : 0 < ‖toSpace z - c‖ := lt_of_lt_of_le (by positivity) lo
  have depth_le : (depth k κ : ℝ) ≤ conf k κ := mod_cast Nat.le_add_left ..
  obtain ⟨range₁, shift₁⟩ := h.shift hs lo (by linarith [h.upper, show 0 ≤ 1 / κ * √s by positivity])
  obtain ⟨range₂, shift₂⟩ :=
    h.shift hs lo' (by rw [← add_sub]; linarith [norm_add_le (toSpace z - c) (toSpace v), h.upper])
  refine le_trans ?_ (exp_le_exp.2 (neg_le_neg depth_le))
  unfold corrected
  split_ifs with no yes
  · refine le_trans (PMF.pr_mono _ fun b hb => by simpa using hb) (compare_no (h.shape hκ) range₁ ?_ shift₁ shift₂)
    gcongr
  · have closer := log_le_log (lt_of_lt_of_le (by positivity) lo') yes
    rw [log_mul (by positivity) pos.ne', log_exp] at closer
    have margin : (1 : ℝ) / conf k κ ≤ 1 / depth k κ := by gcongr
    have peak : (1 : ℝ) / conf k κ ≤ 1 / κ := by gcongr; exact Nat.le_add_right ..
    exact le_trans (PMF.pr_mono _ fun b hb => by simpa using hb) (compare_yes (h.shape hκ) range₂ (by linarith) (a := a)
      (by linarith [log_le_log pos hi, h.nonneg]) (peak.trans h.peak) shift₁ shift₂)
  · simpa using (exp_pos _).le

/-- Part (1), one step: but for `10 exp(-λ/2)` the answer is right and the walk stays in range. -/
private theorem pr_agree [∀ q : ℚ, HasApp (exp q)] (x : (Fin k → ℚ) × ℕ)
    (lo : exp (-depth k κ) * √s ≤ ‖toSpace x.1 - c‖) (hi : ‖toSpace x.1 - c‖ ≤ ‖c‖) :
    (draw κ s O x.1).prob {e | (idealStep κ s c x e).1 = (if e.2 then x.1 + e.1 else x.1) ∧ (idealStep κ s c x e).1 ∈
      {z | exp (-depth k κ) * √s ≤ ‖toSpace z - c‖ ∧ ‖toSpace z - c‖ ≤ ‖c‖}}ᶜ ≤ 10 * tiny k κ := by
  have near := hκ.pr_move_near hs (toSpace x.1 - c)
  have error_le : exp (-depth k κ) ≤ tiny k κ := exp_le_exp.2 (by linarith [(depth k κ).cast_nonneg (α := ℝ)])
  refine (PMF.pr_bind_le_add near (exp_pos (-depth k κ)).le fun v hv far => ?_).trans (by linarith [tiny_pos k κ])
  rw [Set.mem_ofPred_eq, add_sub, not_lt] at far
  rw [PMF.pr_map]
  refine le_trans (PMF.pr_mono _ fun b hb => ?_) (h.pr_wrong hκ hs lo hi far (hκ.norm_move_le hs hv))
  refine fun right => hb ?_
  refine ⟨by simp [idealStep, right], ?_, (norm_idealStep_le ..).trans hi⟩
  simp only [idealStep]
  split_ifs <;> assumption

omit h in
/-- Part (2) of the proof, one step: `Pr[X_i = 1] ≥ 1/(10 κ k)`. -/
private theorem le_pr_gain [∀ q : ℚ, HasApp (exp q)] (x : (Fin k → ℚ) × ℕ) (inside : ‖toSpace x.1 - c‖ ≤ √s) :
    1 / (10 * κ * k) ≤ ((draw κ s O x.1).map (idealStep κ s c x)).prob {y | x.2 < y.2} := by
  have large := hκ.thirteen_le
  have dim := hκ.one_le
  rw [PMF.pr_map]
  rcases le_or_gt ‖toSpace x.1 - c‖ (exp (-κ) * √s) with done | far
  · refine le_trans ?_ (PMF.pr_mono _ (A := Set.univ) fun e _ => by simp [idealStep, done])
    rw [PMF.pr_univ, div_le_one (by positivity)]
    nlinarith
  refine (hκ.le_pr_move hs _ far inside).trans ((one_mul _).ge.trans (PMF.mul_pr_le_pr_bind fun v _ closer => ?_))
  rw [Set.mem_ofPred_eq, add_sub] at closer
  have pos : 0 < ‖toSpace x.1 - c‖ := lt_of_le_of_lt (by positivity) far
  have factor_le : factor k κ ≤ exp (-(1 / depth k κ)) := by
    have root : √k ≤ k := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have denominator : 4 * κ * (k * √k) ≤ 4 * κ * (k * k) := by gcongr
    unfold factor
    gcongr
    nlinarith [hκ.le_depth]
  have factor_lt : factor k κ < 1 := exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  have yes (b) : corrected κ c x.1 v b = true := by
    rw [corrected, ite_eq_right (by nlinarith), ite_eq_left (closer.trans (by gcongr))]
  rw [PMF.pr_map]
  exact (PMF.pr_univ _).ge.trans (PMF.pr_mono _ fun b _ => by simp [idealStep, yes, -one_div, -map_add, closer])

omit h hs in
/-- `(T+1)/(10 κ k) - 2 √(κ T) ≥ 10 κ² k^(3/2)`. -/
private theorem enough_gains : 10 * κ ^ 2 * (k * √k) ≤ steps k κ * (1 / (10 * κ * k)) - 2 * √(κ * rounds k κ) := by
  have dim := hκ.one_le
  have root : √k ≤ k := sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  have mean : 200 * κ ^ 2 * (k : ℝ) ^ 2 ≤ steps k κ * (1 / (10 * κ * k)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), steps, rounds]
    push_cast
    nlinarith [show (κ : ℝ) ^ 3 * k ^ 3 ≤ κ ^ 3 * k ^ 4 by gcongr; norm_num]
  have deviation : √(κ * rounds k κ) ≤ 45 * κ ^ 2 * k ^ 2 := by
    rw [sqrt_le_left (by positivity), rounds]
    push_cast
    nlinarith [show (0 : ℝ) ≤ κ ^ 4 * k ^ 4 by positivity]
  nlinarith [show 10 * κ ^ 2 * (k * √k) ≤ 10 * κ ^ 2 * (k * k) by gcongr, show (0 : ℝ) ≤ κ ^ 2 * k ^ 2 by positivity]

/-- Part (2) of the proof: the walk with correct answers ends near the center. -/
private theorem pr_ideal_far [∀ q : ℚ, HasApp (exp q)] :
    (chain (fun x => (draw κ s O x.1).map (idealStep κ s c x)) (steps k κ) (0, 0)).prob
      (Prod.fst ⁻¹' {z | exp (-κ) * √s < ‖toSpace z - c‖}) ≤ exp (-κ) / 2 := by
  have large := hκ.thirteen_le
  have long : (2000 : ℝ) ≤ rounds k κ := mod_cast hκ.le_rounds
  let I : Set ((Fin k → ℚ) × ℕ) :=
    {x | ‖toSpace x.1 - c‖ ≤ √s ∧
      (‖toSpace x.1 - c‖ ≤ exp (-κ) * √s ∨ ‖toSpace x.1 - c‖ ≤ factor k κ ^ x.2 * √s)}
  have start : (0, 0) ∈ I := by simp [I, h.upper]
  have stay x (hx : x ∈ I) y (hy : y ∈ ((draw κ s O x.1).map (idealStep κ s c x)).support) : y ∈ I ∧ x.2 ≤ y.2 := by
    obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    have mono := norm_idealStep_le (κ := κ) (s := s) (c := c) x e
    refine ⟨⟨mono.trans hx.1, ?_⟩, by simp only [idealStep]; split_ifs <;> omega⟩
    refine (le_or_gt ‖toSpace x.1 - c‖ (exp (-κ) * √s)).imp mono.trans fun far => ?_
    have bound := hx.2.resolve_left far.not_ge
    by_cases gain : ‖toSpace (idealStep κ s c x e).1 - c‖ ≤ factor k κ * ‖toSpace x.1 - c‖
    · rw [show (idealStep κ s c x e).2 = x.2 + 1 from ite_eq_left (.inl gain), pow_succ', mul_assoc]
      exact gain.trans (by gcongr)
    · rw [show (idealStep κ s c x e).2 = x.2 from ite_eq_right (not_or.2 ⟨gain, far.not_ge⟩)]
      exact mono.trans bound
  have few := pr_count_le (count := Prod.snd) stay (fun x hx => le_pr_gain hκ hs x hx.1) (by positivity)
    (steps k κ) (t := 2 * √(κ * rounds k κ)) (by positivity) start
  refine le_trans (PMF.pr_le_of_support fun y hy far => ?_) (few.trans ?_)
  · have bound := (PMF.foldlM_inv (fun x hx _ _ y hy => (stay x hx y hy).1) start y hy).2.resolve_left (not_le.2 far)
    by_contra many
    refine not_le.2 far (bound.trans ?_)
    rw [← exp_nat_mul]
    gcongr
    rw [mul_neg, mul_one_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    simp only [Set.mem_ofPred_eq, not_le, Nat.cast_zero, sub_zero] at many
    nlinarith [enough_gains hκ, show (0 : ℝ) ≤ κ ^ 2 * (k * √k) by positivity]
  · rw [mul_pow, sq_sqrt (by positivity)]
    calc _ ≤ exp (-κ - 1) := by
          rw [steps, exp_le_exp, div_le_iff₀ (by positivity)]
          push_cast
          nlinarith
      _ ≤ _ := by
          rw [exp_sub]
          gcongr
          linarith [add_one_le_exp 1]

end Hidden

/-- `δ_(T+1) ≤ exp(-κ)/2` -/
private theorem Confident.errors_le (h : Confident k κ) : steps k κ * (10 * tiny k κ) ≤ exp (-κ) / 2 := by
  have large := h.thirteen_le
  have long : (2000 : ℝ) ≤ rounds k κ := mod_cast h.le_rounds
  set L := Nat.clog 2 (rounds k κ)
  have le_exp : rounds k κ ≤ exp L := (log_le_iff_le_exp (by positivity)).1 (log_natCast_le_clog _)
  have one_le : (1 : ℝ) ≤ L := mod_cast Nat.clog_pos one_lt_two (by linarith [h.le_rounds])
  have exponent : tiny k κ * exp L ^ 2 ≤ exp (-κ) := by
    have depth_ge : 10 * κ * 1 * (L : ℝ) ≤ 10 * κ * k ^ 2 * L := by gcongr; exact one_le_pow₀ h.one_le
    rw [tiny, ← exp_nat_mul, ← exp_add, exp_le_exp, depth]
    push_cast
    nlinarith
  calc _ = tiny k κ * (20 * (rounds k κ + 1)) / 2 := by rw [steps]; push_cast; ring
    _ ≤ tiny k κ * exp L ^ 2 / 2 := by gcongr; exacts [(tiny_pos k κ).le, by nlinarith]
    _ ≤ _ := by gcongr

variable [∀ q : ℚ, HasApp (exp q)]

private theorem advance_calls : (advance k κ d z).party.Calls (2 * ((imax k κ + 1) * reps (conf k κ))) := by
  simp only [advance, bind_eq, party_bind, party_sample, party_step, ret_bind]
  simpa only [zero_add, add_zero, imax] using
    (Costs.lift (n := 0)).bind fun _ _ => (Costs.lift (n := 0)).bind fun _ _ =>
    (Costs.lift (n := 0)).bind fun _ _ => (compare_calls ..).bind fun _ _ => Costs.ret (n := 0)

private theorem advance_asked {q} (h : (advance k κ d z).party.Asked ⊤ q) :
    (q.1 = z ∨ ∃ i σ u, q.1 = z + vec k i σ (d / 2 ^ depth k κ * shrink k κ u)) ∧ q.2 ≤ imax k κ := by
  simp only [advance, bind_eq, party_bind, party_sample, party_step, ret_bind, asked_bind, not_asked_ret,
    not_asked_lift, and_false, exists_false, or_false, false_or] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  exact (compare_asked h).imp_left (.imp_right fun e => ⟨_, _, _, e⟩)

private theorem find_eq : find k κ s = iter (fun _ z => (advance k κ (scale k κ s) z).party) 0 (steps k κ) := by
  simp [find, findText]

end Walk

/-! ## The algorithm -/

variable {k κ : ℕ} {s : ℚ}

theorem one_le_exp_mul_Delta (k κ i : ℕ) : 1 ≤ exp (i * Delta k κ) :=
  one_le_exp (mul_nonneg i.cast_nonneg (mod_cast Delta_nonneg k κ))

theorem le_depth (hk : 1 ≤ k) (hκ : 1 ≤ κ) : 10 * κ * k ^ 2 ≤ depth k κ :=
  Nat.le_mul_of_pos_right _ (Nat.clog_pos one_lt_two (by
    have : 0 < κ ^ 3 * k ^ 4 := by positivity
    rw [rounds]
    linarith))

private theorem last_reps_mono {K K' : ℕ} (h : K ≤ K') : last K ≤ last K' ∧ reps K ≤ reps K' := by
  have prec_le : prec K ≤ prec K' := by
    have clog_le := Nat.clog_mono_right 2 h
    unfold prec
    gcongr
  have tmax_le : tmax K ≤ tmax K' := by
    have clog_le := Nat.clog_mono_right 2 (Nat.mul_le_mul h prec_le)
    unfold tmax
    gcongr
  have last_le : last K ≤ last K' := by
    unfold last grid
    gcongr
  have clog_le := Nat.clog_mono_right 2 last_le
  refine ⟨last_le, ?_⟩
  unfold reps
  gcongr

/-- Explicit bounds, from a bound `K` for the confidence parameter of the comparisons. -/
theorem imax_calls_le_of_conf_le {K : ℕ} (hK : 100 ≤ K) (h : conf k κ ≤ K) :
    imax k κ + 1 ≤ 10 ^ 11 * K ^ 9 ∧ calls k κ ≤ steps k κ * (10 ^ 29 * K ^ 23) := by
  have clog_le {x c e : ℕ} (hc : c ≤ K) (hx : x ≤ 2 ^ c * K ^ e) : Nat.clog 2 x ≤ (e + 1) * K := by
    refine Nat.clog_le_of_le_pow (hx.trans ?_)
    rw [add_one_mul, pow_add, mul_comm e, pow_mul, mul_comm]
    gcongr
    exact K.lt_two_pow_self.le
  have one_le (e) : 1 ≤ K ^ e := Nat.one_le_pow _ _ (by omega)
  have prec_le : prec K ≤ 404 * K ^ 4 :=
    calc prec K ≤ 4 * K ^ 2 * (K ^ 2 + 100 * K * K) := by
          unfold prec
          gcongr
          exacts [one_le 2, Nat.clog_le_of_le_pow K.lt_two_pow_self.le]
      _ = _ := by ring
  have tmax_le : tmax K ≤ 100 * K * (6 * K) :=
    Nat.mul_le_mul_left _ (clog_le (c := 9) (e := 5) (by omega) (by nlinarith [Nat.mul_le_mul_left K prec_le]))
  have last_le : last K + 1 ≤ 10 ^ 11 * K ^ 9 :=
    calc last K + 1 ≤ 100 * K * (404 * K ^ 4) * (100 * K * (6 * K)) * (100 * K * (6 * K)) + K ^ 9 := by
          unfold last grid
          gcongr
          exact one_le _
      _ = 14544000001 * K ^ 9 := by ring
      _ ≤ _ := by gcongr; norm_num
  have reps_le : reps K ≤ 500 ^ 2 * (100 * K * (6 * K)) ^ 2 * K * (404 * K ^ 4) ^ 2 * (10 * K) := by
    have clog_last : Nat.clog 2 (last K) ≤ 10 * K := clog_le (c := 37) (e := 9) (by omega) (by omega)
    unfold reps
    gcongr
  obtain ⟨last_mono, reps_mono⟩ := last_reps_mono h
  have imax_le : imax k κ + 1 ≤ 10 ^ 11 * K ^ 9 := (Nat.succ_le_succ last_mono).trans last_le
  refine ⟨imax_le, Nat.mul_le_mul_left _ ?_⟩
  calc _ ≤ 2 * (10 ^ 11 * K ^ 9 * (500 ^ 2 * (100 * K * (6 * K)) ^ 2 * K * (404 * K ^ 4) ^ 2 * (10 * K))) := by
        gcongr
        exact reps_mono.trans reps_le
    _ = 2 * 10 ^ 11 * 500 ^ 2 * 600 ^ 2 * 404 ^ 2 * 10 * K ^ 23 := by ring
    _ ≤ _ := by gcongr; norm_num

theorem imax_calls_le_pow (hκ : 100 ≤ κ) (hk : 25 * k ^ 2 ≤ κ) : imax k κ + 1 ≤ κ ^ 35 ∧ calls k κ ≤ κ ^ 95 := by
  have steps_le : steps k κ ≤ κ ^ 6 := by
    have dim_le : 625 * k ^ 4 * κ ^ 3 ≤ κ ^ 2 * κ ^ 3 := by gcongr; nlinarith
    have const_le : 100 * κ ^ 5 ≤ κ * κ ^ 5 := by gcongr
    have pow_pos : 0 < κ ^ 5 := by positivity
    rw [steps, rounds]
    nlinarith
  have clog_le : Nat.clog 2 (rounds k κ) ≤ κ * 6 := Nat.clog_le_of_le_pow <|
    (show _ ≤ κ ^ 6 by rw [steps] at steps_le; omega).trans
      ((Nat.pow_le_pow_left κ.lt_two_pow_self.le 6).trans_eq (pow_mul ..).symm)
  have conf_le : conf k κ ≤ 3 * κ ^ 3 := by
    have depth_le : 25 * k ^ 2 * Nat.clog 2 (rounds k κ) * κ ≤ κ * (κ * 6) * κ := by gcongr
    have cube_ge : 100 * 100 * κ ≤ κ * κ * κ := by gcongr
    rw [conf, depth]
    nlinarith
  obtain ⟨imax_le, calls_le⟩ := imax_calls_le_of_conf_le (by nlinarith [Nat.le_self_pow three_ne_zero κ]) conf_le
  constructor
  · calc _ ≤ 10 ^ 11 * (3 * κ ^ 3) ^ 9 := imax_le
      _ = 10 ^ 11 * 3 ^ 9 * κ ^ 27 := by ring
      _ ≤ κ ^ 8 * κ ^ 27 := by gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left hκ 8)
      _ = _ := by ring
  · calc _ ≤ κ ^ 6 * (10 ^ 29 * (3 * κ ^ 3) ^ 23) := calls_le.trans (by gcongr)
      _ = 10 ^ 29 * 3 ^ 23 * κ ^ 75 := by ring
      _ ≤ κ ^ 20 * κ ^ 75 := by gcongr; exact le_trans (by norm_num) (Nat.pow_le_pow_left hκ 20)
      _ = _ := by ring

variable [∀ q : ℚ, HasApp (exp q)]

/-- Before the rounding, the error is at most a quarter of the last place. -/
private theorem abs_scaled_sub_le (i : ℕ) : |(app (exp (i * Delta k κ : ℚ)) (depth k κ + 2) * 2 ^ depth k κ : ℚ) -
    exp (i * Delta k κ) * 2 ^ depth k κ| ≤ 1 / 4 := by
  have near := app_spec (exp (i * Delta k κ : ℚ)) (depth k κ + 2)
  push_cast at near ⊢
  rw [← sub_mul, abs_mul, abs_of_pos (a := 2 ^ depth k κ) (by positivity)]
  refine (mul_le_mul_of_nonneg_right near (by positivity)).trans_eq ?_
  rw [pow_add, mul_right_comm, ← mul_pow]
  norm_num

theorem abs_growth_sub_le (k κ i : ℕ) : |growth k κ i - exp (i * Delta k κ)| ≤ 2⁻¹ ^ depth k κ := by
  have scaled := abs_le.1 (abs_scaled_sub_le (k := k) (κ := κ) i)
  rw [growth]
  generalize (app (exp (i * Delta k κ : ℚ)) (depth k κ + 2) * 2 ^ depth k κ : ℚ) = a at scaled ⊢
  have rounded := abs_le.1 (abs_sub_round (a : ℝ))
  rw [Rat.round_cast] at rounded
  push_cast
  rw [div_sub' (by positivity), abs_div, abs_of_pos (a := 2 ^ depth k κ) (by positivity), inv_pow, ← one_div]
  gcongr
  rw [abs_le]
  constructor <;> linarith

@[sign] theorem one_le_growth (k κ i : ℕ) : 1 ≤ growth k κ i := by
  have scaled := abs_le.1 (abs_scaled_sub_le (k := k) (κ := κ) i)
  have unit := le_mul_of_one_le_left (b := (2 : ℝ) ^ depth k κ) (by positivity) (one_le_exp_mul_Delta k κ i)
  rw [growth, one_le_div (by positivity), round_eq]
  exact_mod_cast Int.le_floor.2 (by rw [← Rat.cast_le (K := ℝ)]; push_cast at scaled ⊢; linarith)

theorem growth_zero (k κ : ℕ) : growth k κ 0 = 1 := by
  have scaled := abs_le.1 (abs_scaled_sub_le (k := k) (κ := κ) 0)
  rw [growth, div_eq_one_iff_eq (by positivity), round_eq]
  generalize (app (exp ((0 : ℕ) * Delta k κ : ℚ)) (depth k κ + 2) * 2 ^ depth k κ : ℚ) = a at scaled ⊢
  rw [Nat.cast_zero, zero_mul, exp_zero, one_mul] at scaled
  have near : |a - 2 ^ depth k κ| ≤ 1 / 4 := by
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact abs_le.2 scaled
  rw [abs_le] at near
  exact_mod_cast Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩

private theorem abs_log_growth_div_le (k κ i : ℕ) :
    |log (exp (i * Delta k κ) / growth k κ i)| ≤ 2⁻¹ ^ depth k κ := by
  have near := abs_le.1 (abs_growth_sub_le k κ i)
  have one_le : (1 : ℝ) ≤ growth k κ i := mod_cast one_le_growth k κ i
  have one_le' := one_le_exp_mul_Delta k κ i
  have log_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (le : x - y ≤ 2⁻¹ ^ depth k κ) : log (x / y) ≤ 2⁻¹ ^ depth k κ := by
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    exact le.trans (le_mul_of_one_le_right (by positivity) hy)
  rw [abs_le, neg_le, ← log_inv, inv_div]
  exact ⟨log_le one_le one_le' near.2, log_le one_le' one_le (by linarith)⟩

/-- The rounding of `exp(i Δ)` changes the logarithm of a width by at most `2^(-k)/(2 k)`. -/
theorem mul_abs_log_growth_div_le (hk : 1 ≤ k) (hκ : 1 ≤ κ) (i : ℕ) :
    2 * k * |log (exp (i * Delta k κ) / growth k κ i)| ≤ 1 / 2 ^ k := by
  have digits : 2 * k + 1 ≤ depth k κ := le_trans (by nlinarith [Nat.mul_le_mul hκ hk]) (le_depth hk hκ)
  rw [← half_pow_eq]
  refine (mul_le_mul_of_nonneg_left (abs_log_growth_div_le ..) (by positivity)).trans
    (mul_half_pow_le (a := k + 1) ?_ (by omega))
  rw [pow_succ']
  gcongr
  exact k.cast_le_two_pow

/-- [PRS17, Proposition 4.4], the number of calls. -/
theorem find_calls : (find k κ s).Calls (calls k κ) := find_eq ▸ costs_iter fun _ _ _ => advance_calls

/-- [PRS17, Proposition 4.4]: each call has the form `𝒪(·, i Δ)` with `0 ≤ i ≤ i_max`. -/
theorem find_asked {x} (h : (find k κ s).Asked ⊤ x) : x.2 ≤ imax k κ :=
  have ⟨_, _, _, _, h⟩ := asked_iter (find_eq ▸ h)
  (advance_asked h).2

/-- The output law does not change if the answers of the oracle are negated. -/
theorem call_find_not (k κ : ℕ) (s : ℚ) (O : (Fin k → ℚ) × ℕ → PMF Bool) :
    ((find k κ s).call fun y => (O y).map not) = (find k κ s).call O := by
  simp only [find_eq, call_iter, call_advance, draw, call_compare_not]

/-- [PRS17, Proposition 4.4] -/
theorem find_spec (hκ : 20 * log (k + 1) ≤ κ) (hk : 1 ≤ k) (hs : 0 < s) {O c p pInf a} (h : Hidden κ √s O c p pInf a) :
    ((find k κ s).call O).prob {z | exp (-κ) * √s < ‖toSpace z - c‖} ≤ exp (-κ) := by
  have conf : Confident k κ := ⟨hk, hκ⟩
  have start : exp (-depth k κ) * √s ≤ ‖c‖ :=
    le_trans (by gcongr exp (-?_) * _; linarith [conf.mul_le_depth, conf.thirteen_le]) h.lower
  have part_one := PMF.pr_chain_le (μ := draw κ s O) (real := fun z e => if e.2 then z + e.1 else z)
    (G := {z | exp (-depth k κ) * √s ≤ ‖toSpace z - c‖ ∧ ‖toSpace z - c‖ ≤ ‖c‖})
      (B := {z | exp (-κ) * √s < ‖toSpace z - c‖})
    (mul_pos (by norm_num) (tiny_pos k κ)).le (fun x hx => h.pr_agree conf hs x hx.1 hx.2)
    (List.range (steps k κ)) (0, 0) (by simpa)
  simp only [find_eq, call_iter, call_advance]
  rw [List.length_range] at part_one
  exact part_one.trans ((add_le_add (h.pr_ideal_far conf hs) conf.errors_le).trans_eq (add_halves _))

/-- The same if the answers near the center are within `η` of those of an instance `I`. -/
theorem find_of_near (hκ : 20 * log (k + 1) ≤ κ) (hk : 1 ≤ k) (hs : 0 < s) {O I c p pInf a} {η : ℝ} (hη : 0 ≤ η)
    (h : Hidden κ √s I c p pInf a) (near : ∀ z, ∀ i ≤ imax k κ, toSpace z ≠ c →
      ‖toSpace z - c‖ ≤ (1 + 1 / κ) * √s → (O (z, i)).totalVariation (I (z, i)) ≤ η) :
    ((find k κ s).call O).prob {z | exp (-κ) * √s < ‖toSpace z - c‖} ≤ exp (-κ) + calls k κ * η := by
  classical
  let ideal (y : (Fin k → ℚ) × ℕ) :=
    if toSpace y.1 ≠ c ∧ ‖toSpace y.1 - c‖ ≤ (1 + 1 / κ) * √s then I y
    else O y
  have hidden : Hidden κ √s ideal c p pInf a :=
    { h with accepts z i ne le := (congrArg (PMF.prob · {true}) (ite_eq_left ⟨ne, le⟩)).trans (h.accepts z i ne le) }
  refine (PMF.pr_le_add_tv _ _ _).trans (add_le_add (find_spec hκ hk hs hidden) ?_)
  refine tv_call_le_of_asked find_calls hη fun y asked => ?_
  simp only [ideal]
  split_ifs with close
  exacts [near y.1 y.2 (find_asked asked) close.1 close.2, (PMF.tv_self _).trans_le hη]

/-! ## The trivial cases of the hypotheses of [PRS17, Proposition 4.4] -/

section

variable {x y t L : ℝ}

omit [∀ q : ℚ, HasApp (exp q)]

/-- Hypothesis (2) is trivial for `t ≤ κ ln 2`. -/
theorem decay_of_late {κ : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hκ : 1 ≤ κ) (hL : L ≤ κ)
    (late : κ * log 2 ≤ t → |x - y| ≤ L * exp (-t)) : |x - y| ≤ 2 * exp (-t / κ) := by
  rcases le_total t (κ * log 2) with early | h
  · have half_le : exp (-log 2) ≤ exp (-t / κ) := exp_le_exp.2 (by rw [le_div_iff₀ (by linarith)]; linarith)
    rw [exp_neg, exp_log two_pos] at half_le
    linarith [Real.dist_eq x y, Real.dist_le_of_mem_Icc_01 hx hy]
  have gain : κ ≤ 2 * exp (t - t / κ) := by
    have exponent : (κ - 1) / 2 ≤ t - t / κ := by
      have half_le : κ / 2 ≤ t := by nlinarith [log_two_gt_d9]
      rw [le_sub_comm, div_le_iff₀ (by linarith)]
      nlinarith
    linarith [add_one_le_exp (t - t / κ)]
  calc _ ≤ 2 * exp (t - t / κ) * exp (-t) := (late h).trans (by gcongr; exact hL.trans gain)
    _ = _ := by rw [mul_assoc, ← exp_add]; ring_nf

/-- Hypothesis (3), from a bound in the ratio `e^d` of the error rates; trivial for `e^d ≥ 2`. -/
theorem lipschitz_of_ratio {κ : ℝ} {f : ℝ → ℝ} (mem : ∀ t, f t ∈ Set.Icc 0 1) (hκ : 2 ≤ κ) (hL : 0 ≤ L)
    (hL' : 2 * L ≤ κ) (ratio : ∀ t t', t ≤ t' → |f t - f t'| ≤ L * (exp (t' - t) - 1)) (t t' : ℝ) :
    |f t - f t'| ≤ κ * |t - t'| := by
  wlog le : t ≤ t' generalizing t t'
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this t' t (le_of_not_ge le)
  rw [abs_sub_comm t, abs_of_nonneg (sub_nonneg.2 le)]
  rcases le_total 2 (exp (t' - t)) with far | close
  · have log_le : log 2 ≤ t' - t := (log_le_iff_le_exp two_pos).2 far
    exact (Real.dist_le_of_mem_Icc_01 (mem t) (mem t')).trans (by nlinarith [log_two_gt_d9])
  have exp_sub_one_le : exp (t' - t) - 1 ≤ 2 * (t' - t) := by
    have tangent := mul_le_mul_of_nonneg_right (add_one_le_exp (-(t' - t))) (exp_pos (t' - t)).le
    rw [← exp_add, neg_add_cancel, exp_zero] at tangent
    nlinarith
  calc _ ≤ L * (2 * (t' - t)) := (ratio t t' le).trans (by gcongr)
    _ ≤ _ := by rw [← mul_assoc, mul_comm L]; gcongr

end

end QL.OHCP
