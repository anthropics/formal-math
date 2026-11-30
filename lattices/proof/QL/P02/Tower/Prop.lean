/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.P02.PartOne.Time
public import QL.P02.Tower.Levels
public import QL.P02.Tower.Time
import QL.Algo.Lattice.Basis.Solve
import QL.P02.CoinsTime.Sis
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Proposition 11.6: success probability and running time -/

public section

namespace QL.P02

open Real Common Alg End

/-- A value that suffices for the constant of Proposition 11.6. -/
@[expose] def cTower : ℕ := 320

section
variable {n m q : ℕ}

/-- The factor of Proposition 11.6. -/
@[expose] noncomputable def Tw.factor (T : Tw n m q) : ℝ := cTower * √T.bsq * √(n * logb 2 (n * m / (T.δ₁ * T.ω)) / T.ω)

section
variable {T : Tw n m q} (h : T.Valid)
include h

private theorem root_mem : √T.hsq * √n ≤ rootApx (T.hsq * n) ∧ rootApx (T.hsq * n) ≤ 1.01 * √T.hsq * √n :=
  rootApx_mul_mem h.one_le_hsq h.two_le_n

private theorem one_le_mb : 1 ≤ T.mb := (h.μ_pos.trans_le h.μ_le_p).trans_le (by unfold Tw.mb; omega)

@[sign] private theorem eps_pos : 0 < epsOf n T.mb (9 / 10) := by
  unfold epsOf
  positivity [h.two_le_n, one_le_mb h]

private theorem params : Params n T.mb √T.hsq (epsOf n T.mb (9 / 10)) (9 / 10 : ℚ) (rootApx (T.hsq * n)) (3 / 2)
    (etaApx (epsOf n T.mb (9 / 10))) :=
  params_etaApx h.two_le_n (by norm_num) (by norm_num) (eps_pos h) le_rfl (one_le_sqrt.2 (mod_cast h.one_le_hsq))
    (root_mem h).1

/-- The step «The trials»: the numbers satisfy the hypotheses of Proposition 11.5. -/
theorem Tw.Valid.comb [NeZero q] : CombNumbers n T.modulus T.width √T.hsq (epsOf n T.mb (9 / 10)) (9 / 10)
    (rootApx (T.hsq * n)) (3 / 2) (etaApx (epsOf n T.mb (9 / 10))) T.rs where
  toParams := params h
  rs_pos := by
    unfold Tw.rs
    positivity [h.two_le_q]
  rs_le l := (h.width_mem l).1
  r_le l := (h.width_mem l).2
  klein l := by
    refine (h.klein ?_).trans (mod_cast h.le_modulus_mul l)
    logs [(root_mem h).2]

theorem Tw.Valid.ceil_root_le : ⌈rootApx (T.hsq * n)⌉₊ ≤ 6 * q ^ 2 * (⌈1 / T.ω⌉₊ * n) := by
  rw [Nat.ceil_le]
  logs [(root_mem h).2, h.one_le_hsq, h.hsq_le, h.lt, h.ω_pos, h.two_le_n, (params h).one_le_b]

/-- `η_ε(ℤ) = O(√(lg x))` if `n m̄ ≤ x²⁴`, as `ε ≥ 1/(C n³ m̄²)`. -/
private theorem etaZ_eps_le {x : ℝ} (hx : 16 ≤ x) (size : n * T.mb ≤ x ^ 24) :
    integerSmoothing (epsOf n T.mb (9 / 10)) ≤ 4.2 * √(logb 2 x) := by
  have hm : (1 : ℝ) ≤ T.mb := mod_cast one_le_mb h
  refine etaZ_le_sqrt_logb (e := 77) (params h).eps_pos (params h).eps_small (by linarith) ?_ (by norm_num)
    (by norm_num)
  calc (epsOf n T.mb (9 / 10) : ℝ)⁻¹ = 10 ^ 6 / 9 * (n ^ 3 * T.mb ^ 2) := by
        rw [epsOf]
        push_cast
        field_simp
    _ ≤ 16 ^ 5 * (n ^ 3 * T.mb ^ 3) := by gcongr <;> norm_num
    _ ≤ x ^ 5 * (x ^ 24) ^ 3 := by
        rw [← mul_pow]
        gcongr
    _ = x ^ 77 := by ring

/-- The step «The approximation factors»: they are `O(h √n η_ε(ℤ))`, hence as claimed. -/
theorem Tw.Valid.factor_le : 30 * rootApx (T.hsq * n) * integerSmoothing (epsOf n T.mb (9 / 10)) ≤ T.factor := by
  set x : ℝ := n * m / (T.δ₁ * T.ω) with hx
  have x16 : 16 ≤ x := (Tw.Below.mk h hx.ge).sixteen_le
  have η_le := etaZ_eps_le h x16 (Tw.Below.mk h hx.ge).n_mul_mb_le
  have hsq_le : (T.hsq : ℝ) ≤ 11 / 2 * T.bsq / T.ω := by simpa using (Rat.cast_le (K := ℝ)).2 h.hsq_le
  calc _ ≤ 30 * (1.01 * √T.hsq * √n) * integerSmoothing (epsOf n T.mb (9 / 10)) := by grw [(root_mem h).2]
    _ ≤ 30 * (1.01 * √(11 / 2 * T.bsq / T.ω) * √n) * (4.2 * √(logb 2 x)) := by gcongr
    _ = 30 * 1.01 * 4.2 * √(11 / 2) * (√T.bsq * √(n * logb 2 x / T.ω)) := by
        simp (disch := positivity) only [sqrt_div', sqrt_mul]
        ring
    _ ≤ cTower * (√T.bsq * √(n * logb 2 x / T.ω)) := by
        gcongr
        logs [cTower]
    _ = T.factor := by rw [Tw.factor, mul_assoc]

end

theorem success_clip_coprime [NeZero q] {T : Tw n m q} {𝒪 : SisOrc n m q}
    (h𝒪 : T.δ ≤ 𝒪.success (SISIn n m q (coprimeSet m q T.bsq)) (uniformLaw _)) :
    T.δ ≤ (𝒪.clip fun _ => sisBd m T.bsq).success (SISIn n m q (coprimeSet m q T.bsq)) (uniformLaw _) :=
  h𝒪.trans_eq (success_clip (fun z hz => by exact_mod_cast (sqrt_le_sqrt_iff (Nat.cast_nonneg _)).1 hz.1) 𝒪 _).symm

/-- Lemma 11.9 and Propositions 11.5 and A.4: the trials. -/
private theorem Tw.Valid.trials [NeZero m] [NeZero q] {T : Tw n m q} {𝒪 : SisOrc n m q} (h : T.Valid)
    (h𝒪 : T.δ ≤ 𝒪.success (SISIn n m q (coprimeSet m q T.bsq)) (uniformLaw _)) (x : (trialSig n).Query)
    (pair : TrialPair (rootApx (T.hsq * n)) x.1 x.2) :
    let (ε, b) := (epsOf n T.mb (9 / 10), rootApx (T.hsq * n))
    ∃ ν ∈ trialLaws n ε b (3 / 2) (0.4 * (9 / 10)) (2 * trialK 1 n T.mb (9 / 10) b (etaApx ε) T.rs) True x,
      (combTrial T.width (T.text (Tw.units q)) (9 / 10) b (etaApx ε) T.rs T.steps x).Dist
        (askLaws (fun _ => sisBd m T.bsq) 𝒪.spec) ν :=
  have ⟨_, _, _, dist, hp⟩ := Tw.isCombining_output h (success_clip_coprime h𝒪)
  (IsCombining.coinTrial (by simpa using hp) (Tw.combSteps h) h.comb dist pair).exists_law (h.comb.le_trialK pair)

end

/-- The two algorithms of Proposition 11.6: success probability and running time. -/
structure CoprimeTexts : Prop where
  minima : ∀ {n m q : ℕ} [NeZero m] [NeZero q] {T : Tw n m q} {𝒪 : SisOrc n m q} {B : RatMatrix n n}, T.Valid →
    T.δ ≤ 𝒪.success (SISIn n m q (coprimeSet m q T.bsq)) (uniformLaw _) → Common.HasIndependentColumns B →
    (T.minima B).prob (askLaws (fun _ => sisBd m T.bsq) 𝒪.spec)
      (fun o => ¬∃ v ∈ o, (MinimaFiltration n T.factor).IsSolution B v) ≤
      .ofReal (2⁻¹ ^ (n + 1))
  closest : ∀ {k m q : ℕ} [NeZero m] [NeZero q] {T : Tw (k + 1) m q} {𝒪 : SisOrc (k + 1) m q}
    {x : RatMatrix k k × QVec k}, T.Valid → T.δ ≤ 𝒪.success (SISIn (k + 1) m q (coprimeSet m q T.bsq)) (uniformLaw _) →
      Common.HasIndependentColumns x.1 →
    (T.closest x).prob (askLaws (fun _ => sisBd m T.bsq) 𝒪.spec) (fun o => ¬∃ v ∈ o, (CVP k T.factor).IsSolution x v) ≤
      .ofReal (2⁻¹ ^ (k + 1 + 1))
  minima_time : ∀ {Γ : Ctx} {n m q : Γ.ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (q i)] {T : ∀ i, Tw (n i) (m i) (q i)}
    {B : ∀ i, RatMatrix (n i) (n i)}, Tw.Given Γ T → Poly Γ B → (∀ i, Common.HasIndependentColumns (B i)) →
    Fast Γ (fun i _ => sisBd (m i) (T i).bsq) fun i => (T i).minima (B i)
  closest_time : ∀ {Γ : Ctx} {k m q : Γ.ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (q i)]
    {T : ∀ i, Tw (k i + 1) (m i) (q i)} {x : ∀ i, RatMatrix (k i) (k i) × QVec (k i)}, Tw.Given Γ T → Poly Γ x →
    (∀ i, Common.HasIndependentColumns (x i).1) → Fast Γ (fun i _ => sisBd (m i) (T i).bsq) fun i => (T i).closest (x i)

/-- P02 Proposition 11.6. -/
theorem prop_tower : CoprimeTexts where
  minima {n _ _ _ _ T _ _} h h𝒪 hB := by
    refine (h.prob_prepared ..).trans_le <| le_trans (prob_mono fun o _ ho ⟨v, hv, hs⟩ => ho ⟨v, hv, ?_⟩)
      (((h.comb.minima hB).prob_subst h.comb.eta_le (h.trials h𝒪)).trans
        (ENNReal.ofReal_le_ofReal (half_pow_le (by omega))))
    have ε₀ : (0 : ℝ) < epsOf n T.mb (9 / 10) := h.comb.eps_pos
    have root₀ : (0 : ℝ) ≤ rootApx (T.hsq * n) := le_trans (by positivity) (root_mem h).1
    exact (hs.minima_covers ε₀ le_rfl (h.comb.eps_small.trans_lt (by norm_num)) (by positivity) le_rfl
      (le_trans (by gcongr; norm_num) h.factor_le)).1
  closest {_ _ _ _ _ _ _ x} h h𝒪 hx :=
    (h.prob_prepared ..).trans_le <|
      le_trans (prob_mono fun o _ ho ⟨v, hv, hs⟩ => ho ⟨v, hv, (sub_CVP h.factor_le x hx).2 v hs⟩)
        (((h.comb.closest hx).prob_subst h.comb.eta_le (h.trials h𝒪)).trans
          (ENNReal.ofReal_le_ofReal (half_pow_le (by omega))))
  minima_time {_ _ _ _ _ _ _ B} g hB basis := by
    refine .of_brisk (g.prepared fun {_ ψ} φ k => Fast.brisk ?_) (readable_sis g.m g.bsq)
    exact fast_withTrials (T := fun i b κ K η tr => minimaText b (3 / 2) κ K η tr (B (ψ i))) (by poly) k.n k.mb
      (.const (9 / 10)) (.const _) (by poly) k.rs k.steps k.modulus k.width (readable_sis k.m k.bsq)
      (fun i => (k.valid i).comb) (fun i => Tw.combText (k.valid i)) (k.text (bd_sisBd k.m k.bsq))
      fun χ given _ => given.brisk_minimaText ((hB.le φ).le χ) fun _ => basis _
  closest_time {_ _ _ _ _ _ _ x} g hx basis := by
    have root := (((PBd.const 6).mul (g.q.bd.pow 2)).mul (g.inv_ω.mul g.n.bd)).of_le fun i => (g.valid i).ceil_root_le
    refine .of_brisk (g.prepared fun {_ ψ} φ k => Fast.brisk ?_) (readable_sis g.m g.bsq)
    have dim := hx.snd.enum_of_fun.un.le φ
    have bound := bd_mul_eta (by poly) (root.le φ) fun i => (k.valid i).comb.toParams
    exact fast_withTrials (T := fun i b κ K η tr => closestText b (3 / 2) κ K η tr (x (ψ i))) (by poly) k.n k.mb
      (.const (9 / 10)) (.const _) (by poly) k.rs k.steps k.modulus k.width (readable_sis k.m k.bsq)
      (fun i => (k.valid i).comb) (fun i => Tw.combText (k.valid i)) (k.text (bd_sisBd k.m k.bsq))
      fun χ given e => given.brisk_closestText ((hx.le φ).le χ) (fun _ => basis _) (funext e ▸ bound.le χ)

end QL.P02
