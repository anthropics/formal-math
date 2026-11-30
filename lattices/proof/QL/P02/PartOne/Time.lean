/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartOne.TheoremA
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Basis.Solve
public import QL.P02.CoinsTime.Time
import QL.P02.CoinsTime.Sis
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Theorem A: running times; Remark 8.6: stateful oracles -/

public section

namespace QL.P02

open Euclid Real Matrix Common Alg Draw End

/-! ## Theorems 6.6 and 8.3 with the trials from a combining procedure -/

section
variable {Γ : Ctx} {n m l : Γ.ι → ℕ} {q : ∀ i, Fin (m i) → ℕ} {r : ∀ i, Fin (m i) → ℚ} {h : Γ.ι → ℝ}
  {ε δ b η rs : Γ.ι → ℚ}

theorem bd_mul_eta (hε : Poly Γ ε) (hb : PBd Γ fun i => ⌈b i⌉₊)
    (params : ∀ i, Params (n i) (m i) (h i) (ε i) (δ i) (b i) (3 / 2) (η i)) :
    PBd Γ fun i => ⌈b i * (3 / 2) * η i⌉₊ := by
  have root := ((PBdR.div (PLog.ratCast ((Poly.const (2.001 : ℚ)).rat_div hε)) (g := fun _ => π)
    fun _ => .inr (by num)).sqrt).ceil
  refine (((PBd.const 3).mul hb).mul root).of_le fun i => Nat.ceil_le.2 ((Rat.cast_le (K := ℝ)).1 ?_)
  have eta_le := (etaZ_mem (params i).eps_pos (params i).eps_small).2.trans (Nat.le_ceil _)
  push_cast
  generalize ⌈√_⌉₊ = k at eta_le ⊢
  logs [(params i).eta_le, (params i).one_le_eta, (params i).one_le_b, etaZ_pos (params i).eps_pos]

variable {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)]
  {bd : ∀ i, I i → ℕ} [∀ i l, NeZero (q i l)]

/-- An algorithm `T` is run with the trials of Proposition A.4 from procedures whose outputs are correct for every
oracle. -/
theorem fast_withTrials {t : ∀ i, Input (n i) (q i) → Alg (Ideal (n i) (I i) (O i)) (Option (Fin (m i) → ℤ))}
    {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {T : ∀ i, (b κ K η : ℚ) → ((trialSig (n i)).Query → Alg (Ask (I i) (O i)) (QOut (n i))) →
      Alg (Ask (I i) (O i)) (γ i)}
    (hε : Poly Γ ε) (hn : PolyU Γ n) (hm : PolyU Γ m) (hδ : Poly Γ δ) (hδ' : PBd Γ fun i => ⌈1 / δ i⌉₊)
    (hb : Poly Γ b) (hrs : Poly Γ rs) (hl : Poly Γ l) (hq : Poly Γ q) (hr : Poly Γ r)
    (read : Readable Γ O bd fun _ _ => True)
    (num : ∀ i, CombNumbers (n i) (q i) (r i) (h i) (ε i) (δ i) (b i) (3 / 2) (etaApx (ε i)) (rs i))
    (text : ∀ i, CombText (bd i) (r i) (l i) (t i))
    (timed : Brisk (Γ.all fun i => Input (n i) (q i)) (fun x => idealAns (n x.1) (bd x.1)) fun x => t x.1 x.2.1)
    (hT : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {κ K η tr}, Δ.Le Γ φ →
      TrialsGiven Δ (n <| φ ·) (fun j => ε (φ j)) (b <| φ ·) (fun _ => 3 / 2) κ K η → (∀ j, η j = etaApx (ε (φ j))) →
      TimedTrial Δ (fun j => askAns (bd (φ j))) (b <| φ ·) (fun j x => TrialPair (b (φ j)) x.1 x.2) tr →
      Brisk Δ (fun j => askAns (bd (φ j))) fun j => T (φ j) (b (φ j)) (κ j) (K j) (η j) (tr j)) :
    Fast Γ bd fun i => withNumbers 1 (n i) (m i) (ε i) (δ i) (b i) (rs i) fun b κ K η =>
      T i b κ K η (combTrial (r i) (t i) (δ i) b η (rs i) (l i)) := by
  refine .of_brisk (brisk_withNumbers (fun i => (num i).toParams) (fun _ => le_rfl) (.const _) hn hm hε hδ hδ' hb hrs
    fun {Δ φ} hφ given => hT hφ given (fun _ => rfl)
      ⟨fun _ _ => (num _).sure_combTrial (text _).sure, fun _ _ => Scheme.event_text, ?_⟩) read
  exact timed_combTrial (fun j => num (φ j)) (fun j => (text (φ j)).runs) (hn.le hφ) (hm.le hφ) (hl.le hφ) (hδ.le hφ)
    given.hb given.hη (hrs.le hφ) (hq.le hφ) (hr.le hφ) (read.le hφ).bound.bd (by poly)

end

/-! ## Theorem A -/

section
variable {Γ : Ctx} {n m q bsq : Γ.ι → ℕ} {δ : Γ.ι → ℚ} [∀ i, NeZero (q i)]
  (hm : PolyU Γ m) (hq : Poly Γ q) (hb : Poly Γ bsq) (hδ : Poly Γ δ) (hδ' : PBd Γ fun i => ⌈1 / δ i⌉₊)
include hm hq hb hδ hδ'

/-- P02 Theorem A (a); P03 Theorem 4.5: the running time. -/
theorem fast_thmA₁ {B : ∀ i, RatMatrix (n i) (n i)} (hn : PolyU Γ n) (hB : Poly Γ B)
    (h : ∀ i, SisNumbers (n i) (m i) (q i) (bsq i) (δ i)) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    Fast Γ (fun i _ => sisBd (m i) (bsq i)) fun i => thmA₁ (n i) (m i) (q i) (bsq i) (δ i) (B i) := by
  refine fast_withTrials (q := fun i _ => q i) (T := fun i b κ K η tr => minimaText b (3 / 2) κ K η tr (B i)) (by poly)
    hn hm hδ hδ' (by poly) (.const 1) (.const 0) (by poly) (by poly) (readable_sis hm hb) (fun i => (h i).comb_minima)
    (fun _ => combText_sisText _) (timed_sisText hn.weaken hq.weaken hb.weaken .var (by poly))
    fun φ given _ => given.brisk_minimaText (hB.le φ) fun _ => basis _

/-- P02 Theorem A (b); P03 Theorem 4.5: the running time. -/
theorem fast_thmA₂ [∀ i, NeZero (m i)] {x : ∀ i, RatMatrix (n i) (n i) × QVec (n i)} (hn : PolyU Γ n) (hx : Poly Γ x)
    (hb' : PBd Γ fun i => (bsq i).sqrt) (h : ∀ i, SisNumbers (n i + 1) (m i) (q i) (bsq i) (δ i))
    (basis : ∀ i, Common.HasIndependentColumns (x i).1) :
    Fast Γ (fun i _ => sisBd (m i) (bsq i)) fun i => thmA₂ (n i) (m i) (q i) (bsq i) (δ i) (x i) := by
  have hδ₀ : Poly Γ fun i => unitDelta (m i) (bsq i) (δ i) := by poly [unitDelta]
  have bd_inv : PBd Γ fun i => ⌈1 / unitDelta (m i) (bsq i) (δ i)⌉₊ := by
    refine .of_le (n := fun i => 2 * m i * (bsq i).sqrt * ⌈1 / δ i⌉₊) (by poly) fun i => ?_
    simpa [unitDelta] using Nat.ceil_div_le (2 * m i * (bsq i).sqrt) (δ i)
  have bd_root : PBd Γ fun i => ⌈rootApx (bsq i * (n i + 1 : ℕ))⌉₊ := by
    refine .of_le (n := fun i => 2 * ((bsq i).sqrt + 1) * (n i + 1)) (by poly) fun i =>
      Nat.ceil_le.2 ((Rat.cast_le (K := ℝ)).1 ?_)
    grw [(h i).root_le, real_sqrt_le_nat_sqrt_succ]
    logs
  have bound := bd_mul_eta (by poly) bd_root fun i => (h i).comb_closest.toParams
  refine fast_withTrials (q := fun i _ => q i) (T := fun i b κ K η tr => closestText b (3 / 2) κ K η tr (x i)) (by poly)
    hn.un_succ hm hδ₀ bd_inv (by poly) (.const 1) (by poly) (by poly) (by poly) (readable_sis hm hb)
    (fun i => (h i).comb_closest) (fun i => combText_unitText (h i).one_le_bsq _)
    (timed_unitText hn.un_succ.weaken hm.weaken hq.weaken hb.weaken .var (by poly) fun x => (h x.1).one_le_bsq)
    fun φ given e => given.brisk_closestText (hx.le φ) (fun _ => basis _) (funext e ▸ bound.le φ)

end

/-! ## Stateful oracles -/

variable {n m : ℕ} {I Z α β : Type} {O : I → Type} [∀ x, Enc (O x)] {bd : I → ℕ}

/-- One query, after the draws are replaced. -/
abbrev OneQuery (bd : I → ℕ) (t : Alg (Ideal n I O) α) : Prop := ∀ p, OneState bd (t.subst (withCoins p))

theorem Free.oneQuery_bind {t : Alg (Ideal n I O) α} {k : α → Alg (Ideal n I O) β} (h : Free t)
    (hk : ∀ a, OneQuery bd (k a)) : OneQuery bd (t.bind k) := fun p => by
  refine OneState.bind (.subst (ans := ⊤) (fun _ _ _ => trivial) h ?_) fun a => hk a p
  rintro (q | x) o
  exacts [.inl fun _ _ => trivial, o.elim]

theorem oneQuery_consult [Enc α] (x : I) {l} (g : Option (O x) → α) :
    OneQuery bd ((consult (n := n) x).bind fun o => Alg.step l (g o)) := fun _ => (OneState.query x).map g

private theorem oneQuery_text {S : Scheme n m Z} {B} {run : (Fin m → QVec n) → Alg (Ideal n I O) (Option Z)}
    (h : ∀ y, OneQuery bd (run y)) {δ b η rs s p} : OneState bd (S.text B run δ b η rs s p) :=
  have rest (p ρ T σ bit) : OneQuery bd (S.atWidth B run T b s ρ σ p bit) :=
    Scheme.atWidth_of_free (Φ := OneQuery bd) Free.oneQuery_bind (fun g h p => by exact (h p).map g)
      (fun h q => by
        exact (h q).map fun w => Scheme.truncate T b s (S.gram σ w.y) (S.gram σ w.y') (projL B)
          (S.matrixRat B ρ σ p bit w) (S.formed bit w)) h
  .bind .step fun p => .bind .step fun _ => .bind .step fun _ => .bind (.inl fun _ _ => trivial) fun _ =>
    .bind .step fun _ => rest p.n _ _ _ _ p.n

/-- Remark 8.6: each run makes one query. -/
theorem oneState_combTrial {q : Fin m → ℕ} {t : Input n q → Alg (Ideal n I O) (Option (Fin m → ℤ))}
    (h : ∀ a, OneQuery bd (t a)) {r δ b η rs l} (x) : OneState bd (combTrial r t δ b η rs l x) :=
  oneQuery_text fun _ => free_pickInput.oneQuery_bind fun _ => Free.oneQuery_bind .step h

variable {k q bsq : ℕ} [NeZero q] {δ : ℚ}

/-- P02 Remark 8.6: Theorem A (a) for stateful oracles. -/
theorem le_pr_thmA₁ (h : SisNumbers n m q bsq δ) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {μ}
    (hμ : BelowIn (thmA₁ n m q bsq δ B) (fun _ => sisBd m bsq) {𝒪 | δ ≤ 𝒪.success (SIS n m q √bsq) (uniformLaw _)} μ) :
    1 - 2⁻¹ ^ (n + 2) ≤ μ.prob
      {o | ∃ v ∈ o, (MinimaFiltration n (cA * √bsq * √(n * logb 2 (n * m / δ)))).IsSolution B v ∧
        Covers B (cA * √bsq * √n) ((δ / (n * m)) ^ cA) v} := by
  refine ((h.comb_minima.minima hB).le_pr_subst h.comb_minima.eta_le (oneState_combTrial fun _ => oneQuery_consult _ _)
    (fun x pair 𝒪 h𝒪 => h.trials_sis h𝒪 x pair) hμ).trans
    (μ.pr_mono fun _ ⟨v, e, hv⟩ => ⟨v, e, h.minima_of_approxSmooth hv⟩)

/-- P02 Remark 8.6: Theorem A (b) for stateful oracles. -/
theorem le_pr_thmA₂ [NeZero m] (h : SisNumbers (k + 1) m q bsq δ) {x : RatMatrix k k × QVec k}
    (hx : Common.HasIndependentColumns x.1) {μ} (hμ : BelowIn (thmA₂ k m q bsq δ x) (fun _ => sisBd m bsq)
      {𝒪 | δ ≤ 𝒪.success (SIS (k + 1) m q √bsq) (uniformLaw _)} μ) :
    1 - 2⁻¹ ^ (k + 3) ≤ (CVP k (cA * √bsq * √((k + 1 : ℕ) * logb 2 ((k + 1 : ℕ) * m * √bsq / δ)))).wins x μ := by
  have one (a : Input (k + 1) fun _ : Fin m => q) : OneQuery (fun _ => sisBd m bsq) (unitText bsq a) :=
    (free_pick _).oneQuery_bind fun _ => (free_pick _).oneQuery_bind fun _ => Free.oneQuery_bind .step fun _ =>
      Free.oneQuery_bind .step fun _ => Free.oneQuery_bind (.tab fun _ => free_pick _) fun _ =>
        Free.oneQuery_bind .step fun _ => oneQuery_consult _ _
  exact ((h.comb_closest.closest hx).le_pr_subst h.comb_closest.eta_le (oneState_combTrial one)
    (fun x pair 𝒪 h𝒪 => h.trials_unit h𝒪 x pair) hμ).trans
    (μ.pr_mono fun _ ⟨v, e, hv⟩ => ⟨v, e, (sub_CVP h.cvp_factor_le x hx).2 v hv⟩)

end QL.P02
