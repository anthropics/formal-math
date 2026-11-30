/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Quantum
public import QL.P02.LweCircuit
public import QL.P02.Cut.Poly
public import QLStatement.P02.Text.Three.Lwe
import QL.Run.Texts.Course
import QL.P02.Iterate.Coins
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Sections 22.2 and 23.1: the subroutine Sub, quantum and classical -/

public section

namespace QL.P02

open Alg Real Euclid Common
open scoped ENNReal

/-- A rational number in `[1, 3/2] η_ε(ℤ)`. -/
noncomputable abbrev etaUp (ε : ℚ) : ℚ := etaQ 0 ε

/-- The number `ϱ ∈ [2, 3] η_ε(ℤ) d`. -/
@[expose] noncomputable def stepRho (ε d : ℚ) : ℚ := 2 * etaUp ε * d

/-- The constant `C` of Theorem C. -/
@[expose] def constC : ℕ := 1000

/-- A rational number `ε̃ ∈ [ε, 1.5 ε]`. -/
@[expose] noncomputable def End.Lwe.epsQ (I : End.Lwe) (n : ℕ) : ℚ :=
  (I.δ / (n * I.m * (QL.app (log (2 / I.α)) 16 - 2⁻¹ ^ 16))) ^ constC

/-- The number `d` with `s ≤ η_ε(ℤ) d ≤ 2 s`. -/
@[expose] noncomputable def sideScale (ε s : ℚ) : ℚ := 3 / 2 * s / etaUp ε

/-- A rational number in `[0.99, 1] / (1.5 γ √m)`. -/
@[expose] def gapAlpha (m : ℕ) (γ : ℚ) : ℚ := 100 / (1.5 * γ * (Nat.sqrt (10000 * m) + 1))

noncomputable instance Picks.bits : Picks :=
  ⟨End.Lwe.epsQ, stepRho, sideScale, solverCount, fun α => cosLast α, gapAlpha⟩

theorem etaUp_mem {ε : ℚ} (pos : 0 < ε) (small : ε ≤ 1 / 12) :
    integerSmoothing ε ≤ etaUp ε ∧ etaUp ε ≤ 3 / 2 * integerSmoothing ε := by
  obtain ⟨lower, upper⟩ := above_etaQ 0 pos small
  exact ⟨lower, by linarith [etaZ_pos (ε := ε) (mod_cast pos)]⟩

theorem stepRho_mem {ε d : ℚ} (pos : 0 < ε) (small : ε ≤ 1 / 12) (hd : 0 < d) :
    2 * (integerSmoothing ε * d) ≤ stepRho ε d ∧ stepRho ε d ≤ 3 * (integerSmoothing ε * d) := by
  logs [stepRho, etaUp_mem pos small, etaZ_pos (ε := ε) (mod_cast pos)]

theorem sideScale_mem {ε s : ℚ} (pos : 0 < ε) (small : ε ≤ 1 / 12) (hs : 0 < s) :
    0 < sideScale ε s ∧ s ≤ integerSmoothing ε * sideScale ε s ∧ integerSmoothing ε * sideScale ε s ≤ 2 * s := by
  obtain ⟨lower, upper⟩ := etaUp_mem pos small
  have eta_pos : (0 : ℝ) < etaUp ε := (etaZ_pos (ε := ε) (mod_cast pos)).trans_le lower
  logs [sideScale, etaZ_pos (ε := ε) (mod_cast pos)]

theorem gapAlpha_mem {m : ℕ} {γ : ℚ} (hm : 50 ≤ m) (hγ : 1 ≤ γ) :
    0.99 / (1.5 * γ * √m) ≤ gapAlpha m γ ∧ gapAlpha m γ ≤ 1 / (1.5 * γ * √m) := by
  have floor_le : (Nat.sqrt (10000 * m) : ℝ) ≤ 100 * √m := nat_sqrt_le_real_sqrt.trans (by logs)
  have le_succ : 100 * √m ≤ Nat.sqrt (10000 * m) + 1 := le_trans (by logs) real_sqrt_le_nat_sqrt_succ
  have succ_le : (Nat.sqrt (10000 * m) + 1 : ℝ) ≤ 100 / 0.99 * √m := by logs [7 ≤ √m]
  logs [gapAlpha]

/-- Admissible pairs with `d > 0`. -/
@[expose] def PairOk {n : ℕ} (x : List (QVec n) × ℚ) : Prop := Admissible x.1 x.2 ∧ 0 < x.2

/-- The hypothesis on `n` of Proposition 22.2 (b), for a pair. -/
@[expose] def PairLarge {n : ℕ} (ε : ℚ) (x : List (QVec n) × ℚ) : Prop :=
  largeC * log (logb 2 (4 + maxGramSchmidtNorm (fam x.1) / stepRho ε x.2) / ε) ≤ n

/-- The hypotheses on the numbers. -/
structure Par.Ok (P : Par) (n : ℕ) : Prop extends Nums n P.m P.q P.α P.δ P.ε P.ε₁ where
  le_k : n ≤ P.k

/-- The input of the algorithm of Proposition 22.2 for a pair. -/
noncomputable abbrev Par.step {n : ℕ} (P : Par) (x : List (QVec n) × ℚ) : Job n := P.job x.1 (stepRho P.ε x.2)

/-- What is known of the distributions `O` of the answers of Sub, with `3/4` of the printed error bounds. -/
structure SubLaw {n : ℕ} (α ε ε₁ : ℚ) (good : AllowedAnswers (subSig n)) (O : ∀ x, PMF ((subSig n).Answer x)) :
    Prop where
  right : ∀ x, PairOk x → (O x).prob {y | ¬good x y} ≤ 3 / 4 * ε₁
  sound : ∀ x, PairOk x → PairLarge ε x → ∀ ε' : ℝ, 2 / 3 * ε ≤ ε' →
    ¬IsSmooth ε' (√(2 * n) * stepRho ε x.2 / α) (latL x.1) → (O x).prob {y | ∃ U, y = some (.inl U)} ≤ 3 / 4 * 8⁻¹ ^ n

namespace Par.Ok

variable {n : ℕ} {P : Par} (h : P.Ok n) {x : List (QVec n) × ℚ}
include h

theorem small : 0 < P.ε ∧ P.ε ≤ 1 / 12 := by
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact ⟨mod_cast h.ε_pos, by linarith [h.ε_small]⟩

theorem etaUp_mem : integerSmoothing P.ε ≤ etaUp P.ε ∧ etaUp P.ε ≤ 3 / 2 * integerSmoothing P.ε :=
  P02.etaUp_mem h.small.1 h.small.2

theorem sideScale_mem {s : ℚ} (hs : 0 < s) :
    0 < sideScale P.ε s ∧ s ≤ integerSmoothing P.ε * sideScale P.ε s ∧ integerSmoothing P.ε * sideScale P.ε s ≤ 2 * s :=
  P02.sideScale_mem h.small.1 h.small.2 hs

theorem rho_mem {d : ℚ} (hd : 0 < d) :
    2 * (integerSmoothing P.ε * d) ≤ stepRho P.ε d ∧ stepRho P.ε d ≤ 3 * (integerSmoothing P.ε * d) :=
  stepRho_mem h.small.1 h.small.2 hd

theorem eta_mul_pos {d : ℚ} (hd : 0 < d) : 0 < integerSmoothing P.ε * d := mul_pos (etaZ_pos h.ε_pos) (mod_cast hd)

theorem step (hx : PairOk x) : (P.step x).Ok where
  toNums := h.toNums
  ne := hx.1.ne
  indep := hx.1.indep
  rank := hx.1.indep.length_le.trans h.le_k
  ϱ_pos := re_pos.1 (by linarith [h.rho_mem hx.2, h.eta_mul_pos hx.2] : (0 : ℝ) < stepRho P.ε x.2)
  prec := le_rfl

/-- The outputs that Proposition 22.2 (a) allows are correct answers of Sub, with the factor `6 n / α`. -/
theorem correct [Rounding] (hx : PairOk x) {y : Answer n} (hy : (P.step x).iter.Right y) :
    Correct P.ε (6 * n / P.α) x.1 x.2 y := by
  obtain ⟨le_rho, rho_le⟩ := h.rho_mem hx.2
  have α_pos := h.α_pos
  match y, hy with
  | some (.inl U), ⟨full, short⟩ =>
    refine ⟨fun u hu => ⟨?_, ?_⟩, Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_⟩
    · obtain ⟨i, rfl⟩ := List.get_of_mem hu
      exact full.mem i
    · calc ‖toSpace u‖ ≤ 2 * n * (stepRho P.ε x.2 : ℝ) / P.α := short u hu
        _ ≤ 2 * n * (3 * (integerSmoothing P.ε * x.2)) / P.α := by gcongr
        _ = _ := by ring
    · rintro _ ⟨i, rfl⟩
      exact sp_latL x.1 ▸ Submodule.subset_span (full.mem i)
    · rw [Indep.finrank_spanL full.indep, hx.1.indep.finrank_spanL, full.card, hx.1.indep.rk_latL]
  | some (.inr a), ⟨ne, mem, orth⟩ =>
    have half : integerSmoothing P.ε * x.2 ≤ (stepRho P.ε x.2 : ℝ) / 2 := by linarith
    exact ⟨ne, mem, fun y hy => orth y
      (Submodule.span_mono (smoothTerm_mono h.ε_pos hx.1.indep.isLat (h.eta_mul_pos hx.2) half) hy)⟩

/-- For `q ≥ 2^(n/2)` the condition `q ϱ ≥ 1.01 P₁ ‖B̃‖` for one round holds, by the printed `q ϱ ≥ 2 √2 P₁ ‖B̃‖`; the
factor `1.01` is for the rounding of `P₁ ‖B̃‖`. -/
theorem one_round (hq : √2 ^ n ≤ P.q) (hx : PairOk x) :
    1.01 * √(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam x.1) ≤ P.q * stepRho P.ε x.2 := by
  have le_eta : √(log (2 * n + 4) / π) ≤ integerSmoothing P.ε :=
    calc √(log (2 * n + 4) / π) ≤ √(log (2 / P.ε) / π) := by
          gcongr
          logs [h.mul_ε_le, h.ε_small, h.ε_pos]
      _ ≤ integerSmoothing P.ε := (etaZ_mem h.ε_pos (h.ε_small.trans (by norm_num))).1
  have gs_le : maxGramSchmidtNorm (fam x.1) ≤ √2 ^ (n - 1) * x.2 := hx.1.bounded.le
  have le_rho : 2 * (integerSmoothing P.ε * x.2) ≤ stepRho P.ε x.2 := (h.rho_mem hx.2).1
  have eta_pos := etaZ_pos h.ε_pos
  have width_pos := h.eta_mul_pos hx.2
  have gs_nonneg := maxGramSchmidtNorm_nonneg (fam x.1)
  calc 1.01 * √(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam x.1) ≤
    2 * √2 * √(log (2 * n + 4) / π) * maxGramSchmidtNorm (fam x.1) := by
        gcongr
        interval
    _ ≤ 2 * √2 * integerSmoothing P.ε * (√2 ^ (n - 1) * x.2) := by gcongr
    _ = √2 ^ (n - 1 + 1) * (2 * (integerSmoothing P.ε * x.2)) := by ring
    _ ≤ P.q * stepRho P.ε x.2 := by
        rw [Nat.sub_add_cancel (one_le_two.trans h.two_le)]
        gcongr

end Par.Ok

variable {Γ : Ctx} {n a o : Γ.ι → ℕ} {P : Γ.ι → Par} {γ γ' : Γ.ι → Type} [∀ i, Enc (γ i)] [∀ i, Enc (γ' i)]

/-- The situations with an admissible pair. -/
abbrev pairCtx (Γ : Ctx) (n : Γ.ι → ℕ) : Ctx := Γ.ext (fun i => List (QVec (n i)) × ℚ) fun _ => PairOk

theorem Par.Given.job (h : Par.Given Γ n P) {B : ∀ i, List (QVec (n i))} {ϱ : Γ.ι → ℚ} (hB : Poly Γ B) (hϱ : Poly Γ ϱ)
    (ok : ∀ i, ((P i).job (B i) (ϱ i)).Ok) : Job.Given Γ fun i => (P i).job (B i) (ϱ i) :=
  Par.Given.withBasis h hB hϱ ok (polyU_precOf h.hp h.hn h.hε hϱ (poly_gsMaxSq hB fun i => (ok i).indep))
    fun le => polyU_precOf (h.hp.le le) (h.hn.le le) (h.hε.le le) (hϱ.le le)

/-- The numbers that are the same in all calls of Sub. -/
noncomputable abbrev Par.numbers (P : Par) : (UnaryNumber × UnaryNumber × UnaryNumber × ℕ) × (ℚ × ℚ) × ℚ × ℚ × ℚ :=
  ((⟨P.m⟩, ⟨P.p⟩, ⟨P.k⟩, P.q), (P.α, P.δ), P.ε₁, P.ε, etaUp P.ε)

theorem Par.Given.numbers (h : Par.Given Γ n P) : Poly Γ fun i => (P i).numbers :=
  (Poly.mk h.hm (Poly.mk h.hp (Poly.mk h.hk h.hq))).mk
    ((h.hα.mk h.hδ).mk (h.hε₁.mk (h.hε.share fun eps => eps.mk (by poly))))

/-- The situations in which these numbers are kept. -/
abbrev keptCtx (Γ : Ctx) (P : Γ.ι → Par) : Ctx := Γ.ext _ fun i y => y = (P i).numbers

/-- A call of Sub reads the kept numbers. -/
theorem Par.Given.step (h : Par.Given Γ n P) (le_k : ∀ i, n i ≤ (P i).k) :
    Job.Given (pairCtx (keptCtx Γ P) (n ·.1)) fun x => (P x.1.1).step x.2.1 :=
  have kept : Poly (keptCtx Γ P) fun x => (P x.1).numbers := Poly.var.congr fun x => x.2.2
  have given : Par.Given (keptCtx Γ P) (n ·.1) (P ·.1) :=
    { h.weaken with
      hm := kept.fst.fst.resize (Poly.leafCount h.hm).weaken
      hp := kept.fst.snd.fst.resize (Poly.leafCount h.hp).weaken
      hk := kept.fst.snd.snd.fst.resize (Poly.leafCount h.hk).weaken
      hq := kept.fst.snd.snd.snd.resize h.hq.leafCount.weaken
      hα := kept.snd.fst.fst.resize h.hα.leafCount.weaken
      hδ := kept.snd.fst.snd.resize h.hδ.leafCount.weaken
      hε₁ := kept.snd.snd.fst.resize h.hε₁.leafCount.weaken
      hε := kept.snd.snd.snd.fst.resize h.hε.leafCount.weaken }
  have eta : Poly (keptCtx Γ P) fun x => etaUp (P x.1).ε := kept.snd.snd.snd.snd
  given.weaken.job Poly.var.fst (by poly [stepRho]) fun x => Par.Ok.step ⟨h.nums x.1.1, le_k x.1.1⟩ x.2.2

/-! ## Algorithms that call Sub -/

/-- A polynomial-time algorithm that calls Sub on admissible pairs of polynomial size only. -/
structure Caller (Γ : Ctx) {n : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] (t : ∀ i, Alg (subSig (n i)) (γ i)) :
    Prop where
  swift : ∀ ans, SmallAns Γ ans → Brisk Γ ans t
  asks : ∀ i, (t i).Asks ⊤ PairOk
  pairs : Small Γ (fun i => List (QVec (n i)) × ℚ) fun i x => (t i).Asked ⊤ x

/-- An object is computed first. -/
theorem Caller.keeping {t : ∀ i, Alg (subSig (n i)) (γ i)} (ht : Caller Γ t) {v : ∀ i, γ' i} (hv : Poly Γ v) :
    Caller (Γ.ext _ fun i y => y = v i) (t ·.1) := by
  have first : Γ.Le (Γ.ext _ fun i y => y = v i) fun i => ⟨i, _, rfl⟩ :=
    Ctx.Le.refl.cut (P := fun i y => y = v i) hv fun _ => rfl
  refine ⟨fun ans small => ?_, fun x => ht.asks x.1, ht.pairs.weaken⟩
  exact (ht.swift _ (small.le first)).weaken.mono fun ⟨_, _, rfl⟩ _ _ => id

/-- A computation without calls follows. -/
theorem Caller.bind {t : ∀ i, Alg (subSig (n i)) (γ i)} (h : Caller Γ t) {k : ∀ i, γ i → Alg (subSig (n i)) (γ' i)}
    (hk : ∀ ans : ∀ i, AllowedAnswers (subSig (n i)), Brisk (Γ.all γ) (fun x => ans x.1) fun x => k x.1 x.2.1)
    (free : ∀ i y, (k i y).Asks ⊤ ⊥) : Caller Γ fun i => (t i).bind (k i) :=
  ⟨fun ans hs => .bind (h.swift ans hs) ((hk ans).le Ctx.Le.refl.all),
    fun i => .bind (h.asks i) fun y _ => (free i y).mono fun _ => False.elim,
    h.pairs.mono fun i => Asks.bind (fun _ => id) fun y _ => (free i y).mono fun _ => False.elim⟩

theorem Caller.map {t : ∀ i, Alg (subSig (n i)) (γ i)} (h : Caller Γ t) {g : ∀ i, γ i → γ' i}
    (hg : Poly (Γ.all γ) fun x => g x.1 x.2.1) : Caller Γ fun i => (t i).bind fun y => .pure (g i y) :=
  h.bind (fun _ => .pure hg) fun _ _ => .pure

section
variable {S : Γ.ι → Interface} {s : ∀ x : (pairCtx Γ n).ι, Alg (S x.1) (Answer (n x.1))}
  {t : ∀ i, Alg (subSig (n i)) (γ i)} {ans : ∀ i, AllowedAnswers (S i)}

/-- The answers that the procedures can give to the calls of `t`. -/
@[expose] def pairAns (t : ∀ i, Alg (subSig (n i)) (γ i)) (s : ∀ x : (pairCtx Γ n).ι, Alg (S x.1) (Answer (n x.1)))
    (ans : ∀ i, AllowedAnswers (S i)) (i : Γ.ι) : AllowedAnswers (subSig (n i)) :=
  fun x y => (t i).Asked ⊤ x ∧ ∃ h : PairOk x, (s ⟨i, x, h⟩).Out (ans i) y

theorem Caller.ok (ht : Caller Γ t) {i x} {ans} (h : (t i).Asked ans x) : PairOk x :=
  ht.asks i x (h.mono fun _ _ _ => trivial)

theorem Caller.le_pairCtx (ht : Caller Γ t) (ans : ∀ i, AllowedAnswers (subSig (n i))) :
    (Γ.query (fun i => subSig (n i)) fun i x => (t i).Asked (ans i) x).Le (pairCtx Γ n) fun x =>
      ⟨x.1, x.2.1, ht.ok x.2.2⟩ := by poly

theorem Caller.brisk [∀ i, InterfaceCode (S i)] (ht : Caller Γ t) (h : Feas (pairCtx Γ n) (fun x => ans x.1) s) :
    Brisk Γ (pairAns t s ans) t :=
  ht.swift _ (smallAns_of_pairs ht.pairs ((h.small.le (ht.le_pairCtx fun _ => ⊤)).mono fun _ _ out => out.2))

end

/-- The numbers of Sub are computed once; the calls are answered by the algorithm of Proposition 22.2, with the box as
the test. -/
theorem Caller.realized [HMode] [Phase] [Among] [Rounding] [Rounding.Fast] [Turns] [Turns.Built]
    {t : ∀ i, Alg (subSig (n i)) (γ i)} (ht : Caller Γ t) (hΓ : (QCtx.of Γ).Ok) (h : Par.Given Γ n P)
    (le_k : ∀ i, n i ≤ (P i).k) (ha : PolyU Γ a) (ho : PolyU Γ o) :
    Realized Γ a o (fun i => (P i).subP (t i)) fun i β μ =>
      IsDist (β.test (Query (P i).k (P i).m (P i).q (P i).p)) (P i).α (P i).δ →
        ∃ O, SubLaw (P i).α (P i).ε (P i).ε₁ (correctAns (P i).ε (6 * n i / (P i).α)) O ∧ (t i).Dist (.one O) μ := by
  replace ht : Caller (keptCtx Γ P) (t ·.1) := ht.keeping h.numbers
  obtain ⟨_, short⟩ := exists_short (Γ := pairCtx (keptCtx Γ P) (n ·.1)) ((hΓ.extPar ..).extPar ..) (h.step le_k)
    (tester_runTest (f := fun _ y => y) ha.weaken.weaken ho.weaken.weaken .var)
  obtain ⟨c, served⟩ := HDoes.AnswerUncounted.calling (Γ := keptCtx Γ P) (S := fun i => subSig (n i.1))
    (a := (a ·.1)) (o := (o ·.1)) (ans := fun _ => ⊤) (Q := fun i _ x => ((P i.1).step x).shortP (runTest (a i.1)))
    (L := fun i β x => ((P i.1).step x).Runs (β.test _))
    ⟨_, short.imp fun _ β _ runs => runs _ (dist_runTest β)⟩ ht.asks
    (fun le small => ht.swift _ ((smallAns_of_pairs ht.pairs (Small.le small (.query_mono fun _ _ _ => trivial))).mono
      fun i y ⟨x, out⟩ => ⟨x, (le i x y out).1, out⟩)) fun _ _ => none
  replace served := served.calls (c' := fun x : (keptCtx Γ P).ι => c ⟨x.1, _, rfl⟩) fun ⟨_, _, rfl⟩ => le_rfl
  refine ⟨fun i => c ⟨i, _, rfl⟩, .share h.numbers (.text (served.imp ?_) fun _ _ _ _ => id)⟩
  rintro ⟨i, _⟩ β μ ⟨O, runs, dist⟩ hT
  have ok : (P i).Ok (n i) := ⟨h.nums i, le_k i⟩
  exact ⟨O, ⟨fun x hx => (PMF.pr_mono _ fun _ => mt (ok.correct hx)).trans ((runs x hx).alg hT),
    fun x hx => (runs x hx).sound⟩, dist⟩

/-- The same with tests `T` that are built from the box and written down first. -/
theorem Caller.realized_written [HMode] [Phase] {a' : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i) 1} {B : Γ.ι → Construction}
    {t : ∀ i, Alg (subSig (n i)) (γ i)} (ht : Caller Γ t) (hΓ : (QCtx.of Γ).Ok) (h : Par.Given Γ n P)
    (le_k : ∀ i, n i ≤ (P i).k) (hT : Once.Classical Γ a o T) (builds : ∀ i, Builds (a i) (o i) (B i) (T i))
    (line : List ℕ) [Among] [Rounding] [Rounding.Fast] [Turns] [Turns.Built] :
    Realized Γ a o (fun i => ((P i).subP (t i)).afterChain line 1 (B i)) fun i β μ =>
      IsDist (((T i).box (hT.wf i) β).test (Query (P i).k (P i).m (P i).q (P i).p)) (P i).α (P i).δ →
        ∃ O, SubLaw (P i).α (P i).ε (P i).ε₁ (correctAns (P i).ε (6 * n i / (P i).α)) O ∧ (t i).Dist (.one O) μ :=
  Realized.viaTest hT builds line (A := fun i => (P i).subP (t i)) (G := fun i T μ => IsDist T (P i).α (P i).δ →
    ∃ O, SubLaw (P i).α (P i).ε (P i).ε₁ (correctAns (P i).ε (6 * n i / (P i).α)) O ∧ (t i).Dist (.one O) μ)
    fun record ins => (ht.keeping record).realized (hΓ.extPar ..) h.weaken (le_k ·.1) ins (.const (UnaryNumber.mk 1))

/-! ## Classical algorithms with an oracle -/

section
variable {n k m q p r : ℕ}

/-- With `T` as the oracle, the coins and the runs of the test have their laws. -/
theorem prob_viaAsk {γ : Type} {t : Alg (finSig n k m q p r) γ} (classical : t.Asks ⊤ (·.isLeft)) (T : Test k m q p)
    (O) : (t.subst viaAsk).prob (askLaws (fun _ => 8) T.spec) ≤ t.prob (finLaws T O) := fun _ => prob_subst_le fun
  | .inl (.inl j), _, f => (dist_toss j f).trans_le (Law.ask (L := .fair) rfl f).ge
  | .inl (.inr y), _, f => ((((dist_query y).map _).congr (congrArg _ (RandomFunction.clip_eq fun b _ => by
    cases b <;> decide))) f).trans_le (Law.ask (L := .one T.law) rfl f).ge
  | .inr _, asked, _ => nomatch classical _ (asked.mono fun _ _ _ => trivial)

/-- `t`, whose calls to Sub are answered by the classical procedures `s`. -/
@[expose] noncomputable def Par.withAsk {γ : Type} (P : Par) (s : ∀ J : Job n, Alg J.Sig (Answer n))
    (t : Alg (subSig n) γ) : Alg (Ask (Query P.k P.m P.q P.p) fun _ => Bool) γ :=
  t.subst fun x => tick.bind fun _ => (s (P.step x)).subst viaAsk

/-- The ticks are not shown: the run is that of Proposition 23.1. -/
theorem Par.shown_classical {γ : Type} {P : Par} {t : Alg (subSig n) γ} {s : ∀ J : Job n, Alg J.Sig (Answer n)}
    {E : Type} {D : Display _ E} (starts : D.Starts) {l y} (run : (P.withAsk s t).Shown D l y) :
    (t.subst (S' := Ask (Query P.k P.m P.q P.p) fun _ => Bool) fun x => (s (P.step x)).subst viaAsk).Shown D l y := by
  rw [withAsk, shown_subst] at run
  exact shown_subst ▸ run.of_calls fun _ _ _ => .of_tick starts

/-- Bounds for the probabilities of the outputs of `s`, run with the test `T`, hold for the answers `O` of Sub. -/
@[expose] def Par.RunsAsk (P : Par) (s : ∀ J : Job n, Alg J.Sig (Answer n)) (T : Test P.k P.m P.q P.p)
    (O : ∀ x, PMF ((subSig n).Answer x)) : Prop :=
  ∀ x, PairOk x → ∀ R {e}, 0 ≤ e → (s (P.step x)).prob (finLaws T fun _ => .pure (0 : Coefficients _)) R ≤ .ofReal e →
    (O x).prob {y | R y} ≤ e

end

theorem brisk_viaAsk {k m q p r : Γ.ι → ℕ} {t : ∀ i, Alg (finSig (n i) (k i) (m i) (q i) (p i) (r i)) (γ i)}
    (h : Brisk Γ (fun _ => finAns) t) (classical : ∀ i, (t i).Asks ⊤ (·.isLeft)) :
    Brisk Γ (fun _ => askAns fun _ => 8) fun i => (t i).subst viaAsk := by
  have left {i x} (asked : (t i).Asked finAns x) : x.isLeft := classical i x (asked.mono fun _ _ _ => trivial)
  refine .subst h (.query_add (S := fun x : Γ.ι => coinSig ⊞ testSig (k x) (m x) (q x) (p x))
    (S' := fun x => stepSig (n x) (k x) (m x) (q x) (r x)) (h := fun _ => viaAsk) (ans := fun _ => askAns fun _ => 8)
    (.query_add (S := fun _ => coinSig) (S' := fun x : Γ.ι => testSig (k x) (m x) (q x) (p x))
      (h := fun y x => viaAsk (n := n y) (r := r y) (.inl x)) (ans := fun _ => askAns fun _ => 8)
        (QuickCoins.query (quick_ask (Γ := Γ)
        (I := fun x => Query (k x) (m x) (q x) (p x)) (O := fun _ _ => Bool) (bd := fun _ _ => 8)))
      (.bind (feas_query .var (.const 8)) (.pure (.beq .var (.const _)))))
    (.of_empty fun x => nomatch left x.2.2)) (fun i x asked => ?_) fun i x => ?_
  · rcases x with _ | _
    exacts [fun _ _ => trivial, nomatch left asked]
  · rcases x with (_ | _) | _ <;> trivial

private theorem Caller.withAsk_given {t : ∀ i, Alg (subSig (n i)) (γ i)} (ht : Caller Γ t)
    {s : ∀ i (J : Job (n i)), Alg J.Sig (Answer (n i))}
    (hs : Brisk (pairCtx Γ n) (fun _ => finAns) fun x => s x.1 ((P x.1).step x.2.1))
    (classical : ∀ i x, PairOk x → (s i ((P i).step x)).Asks ⊤ (·.isLeft)) :
    Brisk Γ (fun _ => askAns fun _ => 8) (fun i => (P i).withAsk (s i) (t i)) ∧ ∀ i T, ∃ O, (P i).RunsAsk (s i) T O ∧
      ((P i).withAsk (s i) (t i)).prob (askLaws (fun _ => 8) T.spec) ≤ (t i).prob (.one O) := by
  have hu : Brisk (pairCtx Γ n) (fun _ => askAns fun _ => 8) fun x =>
      tick.bind fun _ => (s x.1 ((P x.1).step x.2.1)).subst viaAsk :=
    .bind .tick (brisk_viaAsk hs fun x => classical _ _ x.2.2).weaken
  have timed := ht.brisk (S := fun i => Ask (Query (P i).k (P i).m (P i).q (P i).p) fun _ => Bool)
    (ans := fun _ => askAns fun _ => 8) hu.feas
  refine ⟨.subst timed (hu.le (ht.le_pairCtx _))
    (fun i x asked _ out => ⟨asked.mono fun _ _ _ => trivial, ht.ok asked, out⟩) fun _ _ => trivial, fun i T => ?_⟩
  obtain ⟨E, -, hE⟩ := hu.events
  have ends (x : (subSig (n i)).Query) : ∃ μ : PMF (Answer (n i)), PairOk x → (tick.bind fun _ =>
      (s i ((P i).step x)).subst viaAsk).Dist (askLaws (fun _ => 8) T.spec) μ :=
    (em (PairOk x)).elim (fun hx => (exists_dist_ask (hE ⟨i, x, hx⟩) T).imp fun _ h _ => h) fun no =>
      ⟨.pure none, (no · |>.elim)⟩
  choose O hO using ends
  exact ⟨O, fun x hx R _ he le => (hO x hx).below.pr_le he
    (((wp_tick_bind ..).trans_le (prob_viaAsk (classical i x hx) T _ R)).trans le),
    prob_subst_dist fun x asked => hO x (ht.ok asked)⟩

/-- The numbers of Sub are computed once; the calls are answered by classical procedures. -/
theorem Caller.withAsk {t : ∀ i, Alg (subSig (n i)) (γ i)} (ht : Caller Γ t) (h : Par.Given Γ n P)
    {s : ∀ i (J : Job (n i)), Alg J.Sig (Answer (n i))}
    (hs : Brisk (pairCtx (keptCtx Γ P) (n ·.1)) (fun _ => finAns) fun x => s x.1.1 ((P x.1.1).step x.2.1))
    (classical : ∀ i x, PairOk x → (s i ((P i).step x)).Asks ⊤ (·.isLeft)) :
    Brisk Γ (fun _ => askAns fun _ => 8) (fun i => (P i).withAsk (s i) (t i)) ∧ ∀ i T, ∃ O, (P i).RunsAsk (s i) T O ∧
      ((P i).withAsk (s i) (t i)).prob (askLaws (fun _ => 8) T.spec) ≤ (t i).prob (.one O) :=
  have ⟨fast, laws⟩ := (ht.keeping h.numbers).withAsk_given (P := fun i : (keptCtx Γ P).ι => P i.1)
    (s := fun i => s i.1) hs fun i => classical i.1
  ⟨.share h.numbers fun _ => fast, fun i => laws ⟨i, _, rfl⟩⟩

end QL.P02
