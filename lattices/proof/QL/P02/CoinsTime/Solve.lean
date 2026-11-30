/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Solutions
public import QL.P02.Coins.Law
public import QL.P02.Trial.Poly
public import QL.Algo.Problems.Det
import QL.Num.Logs.Basic
public import QL.P02.Trial.Closest
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2: the algorithms of Theorems 6.6 and 8.3 with trials that use random bits

The rational numbers of the algorithms, and the success probability for an oracle and for a stateful oracle. -/

public section

namespace QL.P02

open Euclid Real Common Alg Draw

variable {n m k : ℕ}

/-- The conclusions of Theorems A (a) and 10.2 from Lemma 3.9. -/
theorem ApproxSmooth.minima_covers {B : RatMatrix n n} {v : Fin n → QVec n} {ε ε' c c' γ : ℝ}
    (h : ApproxSmooth ε (latL (cols B)) c fun i => toSpace (v i)) (pos : 0 < ε') (le : ε' ≤ ε) (lt : ε < 1)
    (hc : 0 ≤ c) (hc' : c ≤ c') (hγ : c * integerSmoothing ε ≤ γ) :
    (MinimaFiltration n γ).IsSolution B v ∧ End.Covers B c' ε' v := by
  have hε := pos.trans_le le
  have lattice := isLat_latP B
  have span_le {r r' : ℝ} (l : r ≤ r') :
      spanOfShort (fun i => toSpace (v i)) r ≤ spanOfShort (fun i => toSpace (v i)) r' :=
    spanLe_mono' _ l
  rw [← lat_eq_latL] at h
  refine ⟨⟨⟨h.mem, linearIndependent_pt.1 h.indep⟩, fun x hx => ?_⟩, fun X hX h0 x hx => ?_⟩
  · exact span_le (mul_le_mul_of_nonneg_right hγ (norm_nonneg _)) ((h.approxMinima hε lt lattice).span_le x hx)
  · refine span_le ?_ (h.sub hε lt lattice hX h0 x hx)
    exact mul_le_mul hc' (eta_anti (lattice.mono hX) pos le) (eta_nonneg ..) (hc.trans hc')

theorem ApproxSmooth.filtered {B : RatMatrix n n} {v : Fin n → QVec n} {ε γ : ℝ}
    (h : ApproxSmooth ε (latL (cols B)) γ fun i => toSpace (v i)) : (SmoothingFiltration n ε γ).IsSolution B v := by
  rw [← lat_eq_latL] at h
  exact ⟨⟨h.mem, linearIndependent_pt.1 h.indep⟩, h.span_le⟩

/-! ## The numbers -/

theorem etaApx_mem {ε : ℚ} (pos : (0 : ℝ) < ε) (small : (ε : ℝ) ≤ 1 / 12) :
    integerSmoothing ε ≤ etaApx ε ∧ etaApx ε ≤ 2 * integerSmoothing ε := by
  obtain ⟨le_eta, eta_le⟩ := etaZ_mem pos small
  have one_le := one_le_etaZ pos small
  obtain ⟨le_apx, apx_le⟩ := abs_le.1 (app_spec _ (h := Reals.eta ε) 3)
  have root_le : √(log (2.001 / ε) / π) ≤ integerSmoothing ε + 1 / 2 := by
    refine sqrt_le_iff.2 ⟨by linarith, ?_⟩
    logs [(sqrt_le_left (by linarith)).1 le_eta, log (2.001 / ε) / π ≤ log (2 / ε) / π + 1]
  unfold etaApx
  push_cast
  constructor <;> linarith

theorem rootApx_mem {x : ℚ} (h : 1 ≤ x) : √x ≤ rootApx x ∧ rootApx x ≤ 1.01 * √x := by
  have one_le : (1 : ℝ) ≤ √x := one_le_sqrt.2 (mod_cast h)
  obtain ⟨le_apx, apx_le⟩ := abs_le.1 (app_spec _ (h := Reals.root x) 8)
  unfold rootApx
  push_cast
  constructor <;> linarith

/-- The numbers `P = 3/2` and `η̂` of the algorithms. -/
theorem params_etaApx {h : ℝ} {ε δ b : ℚ} (hn : 2 ≤ n) (pos : 0 < δ) (le : δ ≤ 1) (hε : 0 < ε) (hε' : ε ≤ epsOf n m δ)
    (hh : 1 ≤ h) (hb : h * √n ≤ b) : Params n m h ε δ b (3 / 2) (etaApx ε) := by
  have one_le : 1 ≤ m := Nat.pos_of_ne_zero fun e => hε.not_ge (by simpa [epsOf, e] using hε')
  obtain ⟨le_eta, eta_le⟩ := etaApx_mem (ε := ε) (mod_cast hε) (by logs [epsOf])
  exact ⟨hn, one_le, mod_cast pos, mod_cast le, mod_cast hε, by simpa [epsOf] using (Rat.cast_le (K := ℝ)).2 hε', hh,
    hb, (sqrt_le_left (by norm_num)).2 (by norm_num), le_eta, eta_le⟩

theorem epsPow_le_epsOf {e : ℕ} {δ : ℚ} (hn : 2 ≤ n) (hm : 1 ≤ m) (pos : 0 < δ) (le : δ ≤ 1) (he : 20 ≤ e) :
    epsPow n m δ e ≤ epsOf n m δ := by
  logs [epsPow, epsOf]

/-- The condition of Fact 2.3 (e), for `b ≤ c √n`. -/
theorem two_mul_mul_sqrt_le {b c : ℝ} (hn : 2 ≤ n) (hc : 0 ≤ c) (hb : b ≤ c * √n) :
    2 * b * √(log (2 * n + 4) / π) ≤ 2 * c * √(n * logb 2 n) := by
  grw [hb, Draw.log_div_pi_le_logb hn, sqrt_mul n.cast_nonneg]
  exact le_of_eq (by ring)

theorem etaZ_le_sqrt_logb {ε x c : ℝ} {e : ℕ} (hε : 0 < ε) (hε' : ε ≤ 1 / 12) (hx : 2 ≤ x) (le : ε⁻¹ ≤ x ^ e)
    (hc : 0 ≤ c) (he : (e + 2) * 0.7 ≤ c ^ 2 * 3.14) : integerSmoothing ε ≤ c * √(logb 2 x) := by
  have log_le : log (2.001 / ε) ≤ (e + 2) * log x := by logs
  refine (etaZ_mem hε hε').2.trans (sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  rw [mul_pow, sq_sqrt (by positivity)]
  logs

/-- P02, proof of Theorem A (a): `8 b P ≤ 32 β √n`. -/
theorem factor_le_thirtyTwo {β b P : ℝ} (hb : b ∈ Set.Icc (β * √n) (2 * (β * √n))) (hP : P ∈ Set.Icc √2 2) :
    8 * b * P ≤ 32 * β * √n :=
  have nonneg : 0 ≤ β * √n := by linarith [hb.1, hb.2]
  calc 8 * b * P ≤ 8 * (2 * (β * √n)) * 2 := by gcongr; exacts [(sqrt_nonneg 2).trans hP.1, hb.2, hP.2]
    _ = _ := by ring

/-- P02, proof of Theorem A (a): `32 η_ε(ℤ) ≤ C √(lg (n m / δ))` for `ε = (δ / (n m))^C` and large `C`. -/
theorem mul_etaZ_le {C : ℕ} (hC : 256 ≤ C) (hn : 2 ≤ n) (hm : 1 ≤ m) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    32 * integerSmoothing ((δ / (n * m)) ^ C) ≤ C * √(logb 2 (n * m / δ)) := by
  have pos := hδ.1
  have small : (δ / (n * m)) ^ C ≤ 1 / 12 := by logs
  have bound := etaZ_le_sqrt_logb (x := n * m / δ) (c := C / 32) (e := C) (by positivity) small (by logs)
    (by rw [← inv_pow, inv_div]) (by positivity) (by logs)
  linarith

/-- The hypotheses of Theorems A and 10.2 on the numbers, with the constant `C`. -/
@[sign] structure RootNumbers (C n m q bsq : ℕ) (δ : ℚ) : Prop where
  two_le : 2 ≤ n
  one_le : 1 ≤ m
  one_le_bsq : 1 ≤ bsq
  pos : 0 < δ
  le_one : δ ≤ 1
  le_q : C * √bsq * √(n * logb 2 n) ≤ q

theorem rootApx_mul_mem {x : ℚ} (hx : 1 ≤ x) (hn : 2 ≤ n) :
    √x * √n ≤ rootApx (x * n) ∧ rootApx (x * n) ≤ 1.01 * √x * √n := by
  have := rootApx_mem (one_le_mul_of_one_le_of_one_le hx (mod_cast one_le_two.trans hn : (1 : ℚ) ≤ n))
  rwa [Rat.cast_mul, Rat.cast_natCast, sqrt_mul (mod_cast zero_le_one.trans hx), ← mul_assoc] at this

namespace RootNumbers

variable {C q bsq e : ℕ} {δ δ' : ℚ} (h : RootNumbers C n m q bsq δ)
include h

theorem le_root : √bsq * √n ≤ rootApx (bsq * n) := by
  simpa using (rootApx_mul_mem (x := bsq) (mod_cast h.one_le_bsq) h.two_le).1

theorem root_le : rootApx (bsq * n) ≤ 1.01 * √bsq * √n := by
  simpa using (rootApx_mul_mem (x := bsq) (mod_cast h.one_le_bsq) h.two_le).2

theorem params (pos : 0 < δ') (le : δ' ≤ 1) (he : 20 ≤ e) :
    Params n m √bsq (epsPow n m δ' e) δ' (rootApx (bsq * n)) (3 / 2) (etaApx (epsPow n m δ' e)) :=
  params_etaApx h.two_le pos le (by unfold epsPow; positivity) (epsPow_le_epsOf h.two_le h.one_le pos le he)
    (one_le_sqrt.2 (mod_cast h.one_le_bsq)) h.le_root

theorem klein (hC : 3 ≤ C) : 2 * rootApx (bsq * n) * √(log (2 * n + 4) / π) ≤ q := by
  grw [two_mul_mul_sqrt_le h.two_le (by positivity) h.root_le, ← h.le_q]
  logs

/-- `8 b P ≤ 32 β √n` for the numbers `b` and `P = 3/2` of the algorithms. -/
theorem factor_le : 12 * rootApx (bsq * n) ≤ 32 * √bsq * √n := by
  have root_mem : (rootApx (bsq * n) : ℝ) ∈ Set.Icc (√bsq * √n) (2 * (√bsq * √n)) :=
    ⟨h.le_root, h.root_le.trans (by rw [mul_assoc]; gcongr; norm_num)⟩
  have printed := factor_le_thirtyTwo root_mem (P := 3 / 2) ⟨sqrt_le_iff.2 (by norm_num), by norm_num⟩
  linarith

/-- The end of the proofs of Theorems A (a) and 10.2. -/
theorem minima_covers (hC : 256 ≤ C) {B : RatMatrix n n} {v : Fin n → QVec n}
    (hv : ApproxSmooth (epsPow n m δ C) (latL (cols B)) (12 * rootApx (bsq * n)) fun i => toSpace (v i)) :
    (MinimaFiltration n (C * √bsq * √(n * logb 2 (n * m / δ)))).IsSolution B v ∧
      End.Covers B (C * √bsq * √n) ((δ / (n * m)) ^ C) v := by
  have hp := h.params h.pos h.le_one (e := C) (by omega)
  have cast : (epsPow n m δ C : ℝ) = (δ / (n * m)) ^ C := by simp [epsPow]
  have eta_le : 32 * integerSmoothing (epsPow n m δ C) ≤ C * √(logb 2 (n * m / δ)) :=
    cast ▸ mul_etaZ_le hC h.two_le h.one_le ⟨mod_cast h.pos, mod_cast h.le_one⟩
  have le_C : (32 : ℝ) ≤ C := mod_cast le_trans (by norm_num) hC
  refine (hv.mono h.factor_le).minima_covers (cast ▸ hp.eps_pos) cast.ge (by linarith [hp.eps_small]) (by positivity)
    (by gcongr) ?_
  calc _ = √bsq * √n * (32 * integerSmoothing (epsPow n m δ C)) := by ring
    _ ≤ √bsq * √n * (C * √(logb 2 (n * m / δ))) := by gcongr
    _ = _ := by rw [sqrt_mul n.cast_nonneg]; ring

end RootNumbers

/-! ## The algorithms -/

variable {I : Type} {O : I → Type}

variable {ε : ℝ} {b P κ K η : ℚ} {diff : Prop}

theorem ApproxSmooth.toFn {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {γ : ℝ} {l : List (QVec n)}
    (h : ApproxSmooth ε (latL (cols B)) γ (fam l)) :
    ApproxSmooth ε (latL (cols B)) γ fun i => toSpace (toFn l i) := by
  have length_eq : l.length = n := (lat_eq_latL B ▸ h.toIsFull).length_eq hB
  have reindex {k k' : ℕ} (e : k' = k) {v : Fin k → Vec (Fin n)} (h : ApproxSmooth ε (latL (cols B)) γ v) :
      ApproxSmooth ε (latL (cols B)) γ fun i => v (i.cast e) := by
    subst e
    exact h
  simpa only [vecR_toFn length_eq] using reindex length_eq.symm h

theorem sol_CVP_of_le {x : RatMatrix k k × QVec k} {v : QVec k} {c : ℝ} (hc : 0 < c) (mem : v ∈ listSpan ℤ (cols x.1))
    (h : ∀ y ∈ latL (cols x.1), ‖toSpace v - toSpace x.2‖ ≤ c * ‖y - toSpace x.2‖) :
    (CVP k c).IsSolution x v := by
  refine ⟨(lat_eq_latL x.1).ge (mem_spanZ.1 mem), ?_⟩
  rw [← div_le_iff₀' hc]
  refine (Metric.le_infDist ⟨0, zero_mem _⟩).2 fun y hy => ?_
  rw [div_le_iff₀' hc, dist_comm, dist_eq_norm]
  exact h y ((lat_eq_latL x.1).le hy)

namespace FromTrials

variable {α : Type} {t : Alg (trialSig n) α} {tr : ∀ _ : (trialSig n).Query, Alg (Ask I O) (QOut n)} {J : ℕ}
  {ok : (trialSig n).Query → Prop} {form good : α → Prop} (h : FromTrials ε b P κ K η ok diff J t form good)
include h

theorem sure_subst : (t.subst (S := trialSig n) tr).Sure ⊤ form := .subst (fun _ _ _ => trivial) h.form

variable (hη : η ≤ 2 * integerSmoothing ε)
include hη

/-- The trials are run, independently, by algorithms whose outputs are distributed as trials. -/
theorem prob_subst {L : Laws (Ask I O)} (law : ∀ x, ok x → ∃ ν ∈ trialLaws n ε b P κ K diff x, (tr x).Dist L ν) :
    (t.subst (S := trialSig n) tr).prob L (¬good ·) ≤ .ofReal (2⁻¹ ^ (n + 2)) := by
  have (x : (trialSig n).Query) : Nonempty (PMF ((trialSig n).Answer x)) := ⟨.pure (0, none)⟩
  choose! T trial dist using law
  obtain ⟨μ, output, likely⟩ := h.finds hη T trial
  have form (x) (asked : t.Asked (trialAns b) x) (a) : (Laws.one T).ans x a → trialAns b x a := by
    rintro ⟨_, rfl, out⟩
    exact (trial x (h.asks x asked)).1.trialAns out
  calc _ ≤ t.prob (.one T) (¬good ·) := by
        refine prob_subst_le fun x asked f => (dist x (h.asks x ((mono_of_asked form).2 x asked)) f).trans_le ?_
        simpa using Laws.le_fn (L := .one T) (p := 0) (f := f) rfl
    _ = .ofReal (μ.prob {a | good a}ᶜ) := output.prob _
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [μ.pr_compl {a | good a}])

/-- Remark 8.6: the same with a stateful oracle, for trials that make one query each. -/
theorem le_pr_subst [∀ x, Enc (O x)] {bd : I → ℕ} {𝒮 : Set (RandomFunction I O)} {μ} (one : ∀ x, OneState bd (tr x))
    (law : ∀ x, ok x → ∀ 𝒪 ∈ 𝒮, ∃ ν ∈ trialLaws n ε b P κ K diff x, (tr x).Dist (askLaws bd 𝒪.spec) ν)
    (hμ : BelowIn (t.subst (S := trialSig n) tr) bd 𝒮 μ) : 1 - 2⁻¹ ^ (n + 2) ≤ μ.prob {a | good a} :=
  (BelowIn.subst (t := t) (h := tr) (k := id) (by exact hμ) one fun x asked => law x (h.asks x
    (asked.mono fun _ _ ⟨_, law, mem⟩ => law.1.trialAns mem))).le_pr (sub_le_self 1 (by positivity))
    ((sub_sub_cancel (1 : ℝ) _).symm ▸ h.stateful hη _ fun _ _ => le_rfl)

end FromTrials

/-- Theorem 6.6 for a basis matrix. -/
theorem FromTrials.toFn {ok J} {t : Alg (trialSig n) _} {B : RatMatrix n n} {γ : ℝ}
    (h : FromTrials ε b P κ K η ok diff J t (fun v => IsFull (latL (cols B)) (fam v))
      fun v => ApproxSmooth ε (latL (cols B)) γ (fam v)) (hB : Common.HasIndependentColumns B) :
    FromTrials ε b P κ K η ok diff J (t.bind fun l => .pure (some (toFn l)))
      (fun o => ∀ v ∈ o, ∀ i, toSpace (v i) ∈ Common.latticeOf B)
      fun o => ∃ v ∈ o, ApproxSmooth ε (latL (cols B)) γ fun i => toSpace (v i) :=
  h.map _ (by rintro _ full _ ⟨⟩; exact ((lat_eq_latL B ▸ full).toFn hB).1) fun _ h => ⟨_, rfl, h.toFn hB⟩

/-- Theorem 8.3 for a basis matrix. -/
theorem cvp_spec (hη : integerSmoothing ε ≤ η) (hp : TrialParams (k + 1) ε b P κ K) {x : RatMatrix k k × QVec k}
    (hx : Common.HasIndependentColumns x.1) :
    FromTrials ε b P κ K η (fun q => TrialPair b q.1 q.2) True (closestJ (k + 1) b P κ K η)
      ((closest b P κ K η (cols x.1) x.2).bind fun v => .pure (some v))
      (fun o => ∀ v ∈ o, toSpace v ∈ Common.latticeOf x.1)
      fun o => ∃ v ∈ o, (CVP k (20 * b * P * integerSmoothing ε)).IsSolution x v :=
  have pos : 0 < 20 * b * P * integerSmoothing ε := by positivity [hp.b_pos, hp.P_pos, etaZ_pos hp.eps_pos]
  (closest_spec hp hη (indep_cols.2 hx) List.length_ofFn).map _
    (by rintro _ mem _ ⟨⟩; exact (lat_eq_latL x.1).ge (mem_spanZ.1 mem))
    fun _ ⟨mem, near⟩ => ⟨_, rfl, sol_CVP_of_le pos (mem_spanZ.2 mem) near⟩

variable [∀ x, Enc (O x)] {bd : I → ℕ} {𝒪 : RandomFunction I O}

/-- One number `K` for all pairs `(B, s)`. -/
theorem CoinTrial.exists_law {t} {x : (trialSig n).Query} {δ : ℚ} {K : ℝ} {k : ℕ}
    (h : CoinTrial bd 𝒪 t ε b P (0.4 * δ) K x.1 x.2 diff) (le : K ≤ k) :
    ∃ ν ∈ trialLaws n ε b P (0.4 * δ) (2 * k) diff x, t.Dist (askLaws bd 𝒪.spec) ν := by
  obtain ⟨ν, dist, trial⟩ := h.mono le id
  exact ⟨ν, by simpa [trialLaws] using trial, dist⟩

/-- The samples that the algorithms with random bits return; answers of size at most `bd x`. -/
@[expose] def coinAns (n p : ℕ) (bd : I → ℕ) : AllowedAnswers (Ideal n I O) :=
  AllowedAnswers.add (S := drawSig n) (S' := askSig I O) (fun q => (sampler p q).Out ⊤) (Common.shortAns bd)

end QL.P02
