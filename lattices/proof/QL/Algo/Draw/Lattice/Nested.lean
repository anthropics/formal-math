/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Draw.Gaussian.Half
public import QL.Algo.Draw.Lattice.Bits
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Algo.Draw.Klein.Rules
import QL.Text.Alg.Course.Meets
import QL.Num.Logs.Basic

/-! # The sampler of [BLPRS13, Section 5.2]: nested loops of rejection sampling, exact or stopped -/

public section

namespace QL.BLPRS

open Alg Draw Klein Real Matrix

variable {S : Interface} {α β : Type} [Zero β] [Enc β] {k : ℕ} {N : Option ℕ} {I : Fin k → (Fin k → β) →
  Alg S (Option β)} {C : (Fin k → β) → Alg S Bool}

/-! ## Laws -/

section
variable {L : Laws S} {t : Alg S (Option α)} {ν : PMF α} {a b : ℝ} {d : α} {e : ℕ → ℝ}

/-- A round is the last one with probability `a ≥ b`. -/
theorem close_rounds (h : Close L t (thinned ν a) (N.elim 0 e)) (hb : 0 < b) (ha : a ∈ Set.Icc b 1) :
    Close L (rounds N t d) ν (N.elim 0 fun m => m * e m + (1 - b) ^ m) := by
  have pos := hb.trans_le ha.1
  obtain ⟨μ, dist, near⟩ := h
  cases N with
  | none => exact .of_dist ((dist.congr (PMF.eq_of_tv_le_zero near)).retry_thinned ⟨pos, ha.2⟩)
  | some m =>
    have failure : (PMF.firstOf (thinned ν a) m d).totalVariation ν ≤ (1 - b) ^ m :=
      (tv_firstOf (fun _ => ⟨pos.le, ha.2⟩) (fun _ => mul_comm ..) m d).trans
        (by gcongr; exacts [sub_nonneg.2 ha.2, ha.1])
    exact .trans ⟨_, (dist.tries m).map _, tv_firstOf_le near m d⟩ failure

/-- An iteration is the last one with probability at least `1/2`. -/
theorem close_integer {T : Alg S (Option ℤ)} {r x : ℝ} (hr : 0 < r) (h : Close L T (Draw.trial r x) (N.elim 0 e)) :
    Close L (integer N T) ((integerGaussianAt r x).map some) (N.elim 0 fun m => m * e m + 2⁻¹ ^ m) := by
  obtain ⟨a, ha, trial_eq⟩ := trial_eq_thin hr x
  simpa only [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using! close_rounds (d := none)
    (((h.congr trial_eq).map (Option.map some)).congr (map_thinned some)) (by norm_num) ha

variable {s : Fin k → ℝ} {c : (Fin k → ℤ) → Fin k → ℝ} {ε ε' : ℝ}

theorem close_sampleD {K : Fin k → (Fin k → β) → PMF β} (hI : ∀ i z, Close L (I i z) ((K i z).map some) ε) :
    Close L (sampleD I) ((inTurn K (List.finRange k).reverse).map some) (k * ε) := by
  let κ (i : Fin k) (o : Option (Fin k → β)) : PMF (Option (Fin k → β)) :=
    o.elim (.pure none) fun z => ((K i z).map some).map (Option.map (Function.update z i))
  refine ((Close.forEach (κ := κ) (ε := ε) ?_).congr ?_).mono (by simp)
  · rintro i (_ | z)
    exacts [.pure _ (hI i 0).nonneg, (hI i z).map_step _]
  exact (PMF.map_foldlM (fun i _ z => by simp [κ, PMF.map_comp, Function.comp_def]) 0).symm

/-- In a round the vector `v` is output with probability `ρ_r(v) / ∏ ρ_r(‖b̃_i‖ℤ)`. The integers `z` are held as
`φ z`. -/
theorem close_round_map {φ : (Fin k → ℤ) → Fin k → β} {θ : (Fin k → β) → ℝ}
    (drawn : Close L (sampleD I) (((Klein.law s c).map φ).map some) ε)
    (hC : ∀ w, Close L (C w) (PMF.bernoulliReal (θ w)) ε') (same : ∀ z, θ (φ z) = keep s c z) (pos : ∀ i, 0 < s i)
    {ν : PMF (Fin k → ℤ)} (ha : a ∈ Set.Icc 0 1) (key : ∀ z, (Klein.law s c).real z * keep s c z = a * ν.real z) :
    Close L (round I C) (thinned (ν.map φ) a) (ε + ε') := by
  let κ (o : Option (Fin k → β)) : PMF (Option (Fin k → β)) :=
    o.elim (.pure (some 0)) fun w => (PMF.bernoulliReal (θ w)).map fun b => if b then some w else none
  refine (drawn.bind (κ := κ) ?_).congr ?_
  · rintro (_ | w) -
    exacts [.pure _ (hC 0).nonneg, (hC w).map_step _]
  rw [← map_thinned, ← attempt_eq_thinned ha (keep_mem pos) key]
  simp [κ, attempt, same, PMF.map_bind, PMF.map_comp, Function.comp_def, apply_ite (Option.map φ)]

end

/-- A round of the outer loop is the last one with probability at least `e⁻²`. -/
theorem close_sampler_map {L : Laws S} {q : Fin k → ℝ} {c Q} {e e' : ℕ → ℝ} {φ : (Fin k → ℤ) → Fin k → β}
    {θ : (Fin k → β) → ℝ} (split : Splits (fun i => √(q i)) c Q) (wide : ∀ i, log (2 * k + 4) / π ≤ q i)
    (drawn : Close L (sampleD I) (((Klein.law (fun i => √(q i)) c).map φ).map some) (k * N.elim 0 e))
    (hC : ∀ w, Close L (C w) (PMF.bernoulliReal (θ w)) (N.elim 0 e'))
    (same : ∀ z, θ (φ z) = keep (fun i => √(q i)) c z) :
    Close L (sampler N I C) ((gaussianLaw Q).map φ) (N.elim 0 fun m => m * (k * e m + e' m) + (1 - exp (-2)) ^ m) := by
  obtain ⟨a, ha, accept⟩ := split.exists_accept wide
  have round := close_round_map drawn hC same split.pos ⟨(exp_pos _).le.trans ha.1, ha.2⟩ accept
  exact close_rounds (e := fun m => k * e m + e' m) (round.mono (by cases N <;> simp)) (exp_pos _) ha

private theorem stopped_le_five_eighths {n : ℕ} (hk : k ≤ n) (hn : 2 ≤ n) :
    (5 * (n + 1) : ℕ) * ((k : ℝ) * 2⁻¹ ^ (5 * (n + 1))) + (1 - exp (-2)) ^ (5 * (n + 1)) ≤ 5 / 8 * 2⁻¹ ^ n := by
  have inner : (5 * (n + 1) : ℕ) * ((k : ℝ) * 2⁻¹ ^ (5 * (n + 1))) ≤ 2⁻¹ ^ (n + 3) := by logs [k ≤ n + 1]
  have outer := Klein.one_sub_pow_le ⟨le_rfl, exp_le_one_iff.2 (by norm_num)⟩ (n + 1)
  rw [pow_add] at inner outer
  linarith

/-! ## Random bits -/

variable {G : Matrix (Fin k) (Fin k) ℚ} {t : Fin k → ℚ} {sq : ℚ} {n L : ℕ}

theorem close_sampleFrom (hG : G.PosDef) (h0 : 0 < sq) (wide : ∀ i, log (2 * k + 4) / π ≤ sqAt G sq i) :
    Close .fair (sampleFrom t n L (ortho G sq))
      (gaussianLaw fun z : Fin k → ℤ => (quad G fun j => t j + z j : ℚ) / (sq : ℝ))
      (n * (k * (n * (19 * 2⁻¹ ^ L) + 2⁻¹ ^ n) + 2 * 2⁻¹ ^ L) + (1 - exp (-2)) ^ n) := by
  have split := splits_rat (t := t) hG h0
  have draw i (w : WithCenters k) : Close .fair (drawCentered t n L (ortho G sq) i w)
      (((integerGaussianAt √(sqAt G sq i : ℚ) (ctr G t w.ints i : ℚ)).map (·, ctr G t w.ints i)).map some)
      (n * (19 * 2⁻¹ ^ L) + 2⁻¹ ^ n) := by
    have line : Close .fair (onLine (sqAt G sq i) (ctr G t w.ints i) L n) _ _ := .step (close_integer (N := some n)
      (e := fun _ => 19 * 2⁻¹ ^ L) (split.pos i) (close_trial (le_of_log_le i.pos (wide i))))
    exact .step ((line.map _).congr (by simp [PMF.map_comp, Function.comp_def]; rfl))
  have drawn := (close_sampleD draw).congr (congrArg (PMF.map some) (inTurn_centered
    (K := fun i z => integerGaussianAt √(sqAt G sq i : ℚ) (ctr G t z i : ℚ)) fun _ _ _ => ctr_congr))
  have coin (w : WithCenters k) : Close .fair (bern (app (keepAt (sqAt G sq) w.ctrs) L) L)
      (PMF.bernoulliReal (keepAt (sqAt G sq) w.ctrs)) (2 * 2⁻¹ ^ L) :=
    ⟨_, dist_bern _ L, (tv_bernApx (keep_mem (c := fun _ i => w.ctrs i) split.pos 0)
      (app_spec (keepAt ..) L) L).trans_eq (two_mul _).symm⟩
  exact ((close_sampler_map (N := some n) (e := fun m => m * (19 * 2⁻¹ ^ L) + 2⁻¹ ^ m) (e' := fun _ => 2 * 2⁻¹ ^ L)
    split wide drawn coin fun _ => rfl).map _).congr ((PMF.map_comp ..).trans (PMF.map_id _))

/-- With `5 (n + 1)` rounds and `5 (n + 3)` binary places, the distance from the Gaussian is at most `3/4 · 2⁻ⁿ`. -/
theorem close_sampleFrom_le (hG : G.PosDef) (h0 : 0 < sq) (wide : ∀ i, log (2 * k + 4) / π ≤ sqAt G sq i) (hk : k ≤ n)
    (hn : 2 ≤ n) : Close .fair (sampleFrom t (5 * (n + 1)) (5 * (n + 3)) (ortho G sq))
      (gaussianLaw fun z : Fin k → ℤ => (quad G fun j => t j + z j : ℚ) / (sq : ℝ)) (3 / 4 * 2⁻¹ ^ n) := by
  have count : 5 * (n + 1) * (k * (5 * (n + 1) * 19) + 2) ≤ 2 ^ (4 * n + 12) := by
    have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    calc _ ≤ 5 * (n + 1) * ((n + 1) * (5 * (n + 1) * 20)) :=
          Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right (5 * (n + 1) * 19) hk])
      _ ≤ 5 * 2 ^ n * (2 ^ n * (5 * 2 ^ n * 20)) := by gcongr
      _ ≤ 2 ^ 9 * 2 ^ (3 * n) := by ring_nf; omega
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  have rounding := mul_half_pow_le (K := ℝ) (a := 4 * n + 12) (b := 5 * (n + 3)) (c := n + 3)
    (Nat.cast_le.2 count |>.trans_eq (by simp)) (by omega)
  refine (close_sampleFrom hG h0 wide).mono ?_
  have stopped := stopped_le_five_eighths hk hn
  rw [pow_add _ n 3] at rounding
  push_cast at rounding stopped ⊢
  linarith

theorem close_sampleZ_le (hG : G.PosDef) (h0 : 0 < sq) (wide : ∀ i, log (2 * k + 4) / π ≤ sqAt G sq i) (hk : k ≤ n)
    (hn : 2 ≤ n) : Close .fair (sampleZ G t sq (5 * (n + 1)) (5 * (n + 3)))
      (gaussianLaw fun z : Fin k → ℤ => (quad G fun j => t j + z j : ℚ) / (sq : ℝ)) (2 * 2⁻¹ ^ n) :=
  .step ((close_sampleFrom_le hG h0 wide hk hn).mono (by gcongr; norm_num))

theorem sure_integer {ans : AllowedAnswers S} {T : Alg S (Option ℤ)} {P : ℤ → Prop}
    (h : T.Sure ans fun o => ∀ v ∈ o, P v) :
    (integer (some n) T).Sure ans fun o => ∀ v ∈ o, P v := by
  rintro _ ⟨_ | o, out, rfl⟩ v hv
  · cases hv
  · obtain ⟨_ | w, last, ⟨⟩⟩ := out_tries out
    exact h _ last v hv

theorem sure_onLine {ans} {x : ℚ} :
    (onLine sq x L n).Sure ans fun o => ∀ v ∈ o, |v - x| ≤ (L + 22) * sqrtUp sq + 1 :=
  .step_bind (sure_integer sure_trial)

/-- The radius of the draws of `z_i`. -/
abbrev radius (G : Matrix (Fin k) (Fin k) ℚ) (sq : ℚ) (L : ℕ) (i : Fin k) : ℚ := (L + 22) * sqrtUp (sqAt G sq i) + 1

/-- One more integer is drawn, with its center. -/
private theorem sure_next {ans u l v} {o : Option (WithCenters k)} (split : (List.finRange k).reverse = u ++ l :: v)
    (h : ∀ w ∈ o, Drawn (AtCenter G t (radius G sq L)) u w) :
    (o.elim (.pure none) fun w => (drawCentered t n L (ortho G sq) l w).bind fun x =>
      Alg.step [2013, 5, 2, 1] (x.map (Function.update w l))).Sure ans
        fun o => ∀ w ∈ o, Drawn (AtCenter G t (radius G sq L)) (u ++ [l]) w := by
  intro _ out
  obtain _ | w := o
  · cases out
    nofun
  obtain ⟨_, drawn, _, -, rfl⟩ := out
  obtain ⟨_ | x, line, rfl⟩ := out_step_bind.1 drawn
  · nofun
  rintro _ ⟨⟩
  exact (h w rfl).step later_atCenter split ⟨rfl, sure_onLine _ line x rfl⟩

variable {Γ : Ctx} {k n L : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℚ} {t : ∀ i, Fin (k i) → ℚ}
  {sq : Γ.ι → ℚ}

theorem swift_integer {T : Γ.ι → Alg coinSig (Option ℤ)} (hn : PolyU Γ n) (hT : Brisk Γ (fun _ => ⊤) T) :
    Brisk Γ (fun _ => ⊤) fun i => integer (some (n i)) (T i) :=
  (Feas.tries hn (hT.bind (.pure (by poly)))).bind (.pure (by poly))

theorem swift_onLine {x : Γ.ι → ℚ} (hs : Poly Γ sq) (hx : Poly Γ x) (hL : PolyU Γ L) (hn : PolyU Γ n)
    (wide : ∀ i, (0.49 : ℝ) ≤ sq i) : Brisk Γ (fun _ => ⊤) fun i => onLine (sq i) (x i) (L i) (n i) :=
  (Feas.step _ (poly_cases hs hL wide hx)).bind
    (swift_integer hn.weaken (swift_trial hs.weaken hL.weaken (fun p => wide p.1) hx.weaken .var))

/-- The loops read `G`, `t` and the numbers `hg`; the caller keeps them. -/
theorem swift_sampleFrom (hk : PolyU Γ k) (hG : Poly Γ G) (ht : Poly Γ t) (hn : PolyU Γ n) (hL : PolyU Γ L)
    (pd : ∀ i, (G i).PosDef) (h0 : ∀ i, 0 < sq i) (wide : ∀ i l, log (2 * k i + 4) / π ≤ sqAt (G i) (sq i) l)
    (hg : Poly Γ fun i => ortho (G i) (sq i)) :
    Brisk Γ (fun _ => ⊤) fun i => sampleFrom (t i) (n i) (L i) (ortho (G i) (sq i)) := by
  have ne i := gsSq_ne_zero (pd i)
  have hE := PolyEnum.fin hk
  have hq : Poly (Γ.all fun i => Fin (k i)) fun p => sqAt (G p.1) (sq p.1) p.2.1 := hg.fst.weaken.app .var
  have hR : Poly Γ fun i => radius (G i) (sq i) (L i) := .lam hE (by poly)
  have half i l : 1 / 2 ≤ radius (G i) (sq i) (L i) l :=
    one_half_lt_one.le.trans (le_add_of_nonneg_left (by positivity))
  have draw {Δ : Ctx} {φ} (o : Δ.Le Γ φ) {l : ∀ p, Fin (k (φ p))} {w : ∀ p, WithCenters (k (φ p))} (hl : Poly Δ l)
      (hw : Poly Δ w) : Brisk Δ (fun _ => ⊤) fun p =>
        drawCentered (t (φ p)) (n (φ p)) (L (φ p)) (ortho (G (φ p)) (sq (φ p))) (l p) (w p) :=
    brisk_drawAt (hG.le o) (fun _ => ne _) (hg.le o) (ht.le o) (poly_ints hw) hl fun width center =>
      (swift_onLine width center (hL.le o.ext) (hn.le o.ext) fun p => le_of_log_le (l p.1).pos (wide ..)).bind
        (.pure (by poly))
  have pass : Brisk Γ (fun _ => ⊤) fun i => sampleD (drawCentered (t i) (n i) (L i) (ortho (G i) (sq i))) :=
    .forEach (fun i u o => ∀ w ∈ o, Drawn (AtCenter (G i) (t i) (radius (G i) (sq i) (L i))) u w)
      (fun _ _ h => by cases h; exact drawn_nil) (fun _ _ _ _ _ => sure_next)
      ((small_centered hG ne hk ht hR pd half).option.mono fun i o ⟨u, v, e, h⟩ w hw => ⟨u, v, e, h w hw⟩) (by poly)
      (by poly) (.option_elim Poly.var.snd (.pure .none)
        ((draw Ctx.Le.refl.ext⁺ (by poly) .var).bind (.step _ (by poly))))
  have coin : Poly (Γ.all fun i => WithCenters (k i)) fun p =>
      app (keepAt (sqAt (G p.1) (sq p.1)) p.2.1.ctrs) (L p.1) :=
    have centers := poly_ctrs .var
    (polyA_keepAt hg.fst.weaken centers
      fun _ l => div_pos (h0 _) (gsSq_pos (pd _) l)).at hL.weaken
  refine ((Feas.tries hn (pass.bind (.option_elim .var (.pure (by poly))
    ((swift_bern (coin.le Ctx.Le.refl.ext.all) hL.weaken⁺).bind (.step _ ?_))))).bind (.pure ?_)).bind
      (.pure (poly_ints .var))
  all_goals poly

theorem swift_sampleZ (hk : PolyU Γ k) (hG : Poly Γ G) (ht : Poly Γ t) (hs : Poly Γ sq) (hn : PolyU Γ n)
    (hL : PolyU Γ L) (pd : ∀ i, (G i).PosDef) (h0 : ∀ i, 0 < sq i)
    (wide : ∀ i l, log (2 * k i + 4) / π ≤ sqAt (G i) (sq i) l) :
    Brisk Γ (fun _ => ⊤) fun i => sampleZ (G i) (t i) (sq i) (n i) (L i) := by
  exact .step_share (poly_ortho hG (fun i => gsSq_ne_zero (pd i)) hs) (swift_sampleFrom hk.weaken hG.weaken ht.weaken
    hn.weaken hL.weaken (fun _ => pd _) (fun _ => h0 _) fun _ => wide _)

end QL.BLPRS
