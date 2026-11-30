/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Peel.Coupling
public import QL.P03.Peel.Rational
public import QL.Lattice.Haar.Short
import QL.Text.Alg.Value.Compute
import QL.Text.Alg.Course.Plain
import QL.Num.Logs.Basic

/-! # Paper 3, Proposition B.4 and Lemma 17.12: the peeling of `X` that Peel defines -/

public section

namespace QL.P03

open MeasureTheory P02 Euclid Real Haar Matrix
open PMF (Coupled)
open scoped ENNReal Matrix.Norms.L2Operator

variable {F V K : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ} {S : Interface}

/-- The distribution of the output of each text, for answers with the laws `L`. -/
noncomputable abbrev lawUnder (L : Laws S) : OutLaw S := fun _ _ t => t.law L

namespace Desk

variable (d : Desk F V K) (u : Subs S V K) (P : PeelPar n) (L : Laws S)

/-- The computations are correct and the numbers follow the rules. -/
structure Apt (t ε η : ℝ) (X : Submodule ℤ F) (g : ℝ) : Prop where
  valid : P.Valid
  sound : d.Sound n X g
  near : d.Near P t ε η X

/-- The situation of Proposition B.4. -/
structure Ready (t ε η γ : ℝ) (X : Submodule ℤ F) (g : ℝ) : Prop extends d.Apt P t ε η X g where
  tol : Tol P ε η γ
  good : u.Good d P L γ η

variable {d u P L} {t ε η γ g : ℝ} {X M : Submodule ℤ F} {h : Hist V} {C : List V} {ς : Bool}

/-! ## The choices of Peel as functions of the history -/

private theorem Sound.eq_of_hist_eq (hd : d.Sound n X g) :
    ∀ {h h'}, d.Kept h → d.Kept h' → d.hist h = d.hist h' → h = h'
  | [], [], _, _, _ => rfl
  | (ς, v) :: h, (ς', v') :: h', ⟨kept, x, drawn, lift⟩, ⟨kept', x', drawn', lift'⟩, e => by
    obtain ⟨head, tail⟩ := List.cons.inj e
    obtain ⟨rfl, same⟩ := Prod.mk.inj head
    obtain rfl := hd.eq_of_hist_eq kept kept' tail
    obtain rfl := hd.inj (drawn.trans (same.trans drawn'.symm))
    exact congrArg (fun v => (ς, v) :: h) ((rep_eq lift).symm.trans (rep_eq lift'))

private theorem Sound.record_hist (hd : d.Sound n X g) (hh : d.Kept h) : d.record (d.hist h) = h :=
  have ⟨kept, e⟩ := Classical.epsilon_spec (p := fun h' => d.Kept h' ∧ d.hist h' = d.hist h) ⟨h, hh, rfl⟩
  hd.eq_of_hist_eq kept hh e

private theorem Sound.exists_hist (hd : d.Sound n X g) :
    ∀ {h}, Defined X h → ∃ h', Held d.φ X h' ∧ d.Kept h' ∧ d.hist h' = h
  | [], _ => ⟨[], trivial, trivial, rfl⟩
  | (ς, x) :: h, hh => by
    obtain ⟨h, held, kept, rfl⟩ := hd.exists_hist hh.1
    obtain ⟨x, rfl⟩ := hd.surj _ x ((hd.side h ς held).spannedLattice_eq.ge (IsPrim.mem hh.2))
    obtain ⟨mem, drawn⟩ := hd.rep held (IsPrim.mem hh.2)
    exact ⟨(ς, d.rep h ς x) :: h, ⟨held, mem, drawn.symm ▸ hh.2⟩, ⟨kept, x, drawn.symm, hd.out_rep ..⟩,
      congrArg (fun x => (ς, x) :: d.hist h) drawn⟩

private theorem Sound.strat_s (hd : d.Sound n X g) (hh : d.Kept h) :
    (d.strat P).s (d.hist h) ς = √(d.val (d.widthAt P h ς)) := by
  simp only [strat, hd.record_hist hh]

private theorem Sound.strat_p (hd : d.Sound n X g) (hh : d.Kept h) : (d.strat P).p (d.hist h) = d.p P h := by
  simp only [strat, hd.record_hist hh]

/-- The recorded lift represents the vector that was drawn. -/
private theorem Inv.hist_cons (hh : d.Inv P X h) (hd : d.Sound n X g) {x}
    (prim : IsPrim (P03.side (block X (d.hist h)) ς) (d.φ x)) :
    d.hist ((ς, d.rep h ς x) :: h) = (ς, d.φ x) :: d.hist h :=
  congrArg (fun x => (ς, x) :: d.hist h) (hd.rep hh.held prim.mem).2

private theorem strategy_s_nonneg (hX : IsDiscreteLattice X) (hn : latticeRank X = n) {h : Hist F}
    (hh : Defined X h) (ς) :
    0 ≤ (P.strategy t 0 (covolume X)).s h ς := by
  rw [strategy_s hX hn hh]
  positivity

/-- P03 Appendix B.3, Section 17.2. `s ≥ ω ‖C̃‖`: by the assumption on `B` in step 1, by the check in step 2. -/
theorem Apt.le_width [Enc V] (H : d.Apt P t ε η X g) {ans} (hg : g ≤ P.input t ε X) (hh : d.Inv P X h)
    (lt : h.length < n) (hς : P.r₁ < n - h.length → ς = true) (o : (d.basis u P h ς).Out ans (some C)) :
    omega P.nb ^ 2 * maxGramSchmidtNorm (d.fam C) ^ 2 ≤ d.val (d.widthAt P h ς) := by
  have le := (hh.out_basis H.sound hς o).2
  split_ifs at le with first
  swap
  · exact (mul_le_mul_of_nonneg_right H.near.om2.1 (sq_nonneg _)).trans le
  refine le_trans ?_ (H.near.width h ς hh.held lt).1
  rw [strategy_s H.sound.isLat H.sound.rk hh.held.defined, Hist.length_vectors, ite_eq_left first]
  have nd_pos := H.sound.isLat.nd_pos
  have step_one :
      omega P.nb * maxGramSchmidtNorm (d.fam C) ≤ exp (-ε) * (2 ^ t * normalizedDet X / √(n - h.length : ℕ)) :=
    calc omega P.nb * maxGramSchmidtNorm (d.fam C) ≤ omega P.nb * P.input t ε X := by gcongr; exact le.trans hg
      _ = exp (-ε) * (2 ^ t * normalizedDet X / √n) := by rw [PeelPar.input]; field_simp
      _ ≤ _ := by gcongr; exacts [sqrt_pos.2 (Nat.cast_pos.2 (by omega)), Nat.sub_le ..]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (omega_pos _).le (maxGramSchmidtNorm_nonneg _)) step_one 2

private theorem go_hist (go : (d.strat P).go (d.hist h)) : h.length + rstar P.nb ≤ n := Hist.length_vectors d.φ h ▸ go

variable (H : d.Ready u P L t ε η γ X g)
include H

/-- The signs and widths are chosen by functions of the rank, `det X`, the coins and `U`, up to the tolerances. -/
theorem Ready.nearStrat : NearStrat P t ε η X (d.strat P) := by
  have lt {h : Hist V} (go : (d.strat P).go (d.hist h)) : h.length < n := by
    have le := go_hist go
    have rank : 16 ≤ rstar P.nb := sixteen_le_rstar P.nb
    omega
  refine ⟨fun _ => .rfl, fun h hh go => ?_, fun h ς hh go => ?_⟩ <;>
    obtain ⟨h, held, kept, rfl⟩ := H.sound.exists_hist hh
  · exact H.sound.strat_p kept ▸ H.near.prob h held (lt go)
  · obtain ⟨lo, hi⟩ := H.near.width h ς held (lt go)
    rw [H.sound.strat_s kept]
    exact ⟨le_sqrt_of_sq_le lo, sqrt_le_iff.2 ⟨strategy_s_nonneg H.sound.isLat H.sound.rk hh ς, hi⟩⟩

/-- The tolerances are at most those of Appendix B.3. -/
private theorem Ready.nearStrat_epsB : NearStrat P t (epsB n) (2⁻¹ ^ (5 * n)) X (d.strat P) := by
  refine ⟨H.nearStrat.go, fun h hh go => ?_, fun h ς hh go => ?_⟩
  · refine (H.nearStrat.p h hh go).imp_left (le_trans ?_)
    simp only [PeelPar.strategy]
    split
    · rfl
    · gcongr
      exact H.tol.eta.2
  · have nonneg : 0 ≤ (P.strategy t 0 (covolume X)).s h ς := strategy_s_nonneg H.sound.isLat H.sound.rk hh ς
    refine (H.nearStrat.s h ς hh go).imp_left (le_trans ?_)
    gcongr
    exact H.tol.eps.2

/-! ## The samples are close to exact ones -/

private theorem Ready.dist_basis [Enc V] (hh : Held d.φ X h) (lt : h.length < n) (ς) :
    (d.basis u P h ς).Dist L ((d.basis u P h ς).law L) := by
  refine Alg.Lawful.dist ?_
  unfold basis
  split
  · obtain ⟨C, computed⟩ := H.sound.ends h
    exact computed.computed.lawful_bind (.pure _)
  · have hC := H.sound.side h ς hh
    have len := H.sound.length_side hh hC
    obtain ⟨⟨μ, hμ⟩, -⟩ := H.good.sivp _ hC.indep (List.ne_nil_of_length_pos (by omega)) (by omega)
    classical
    let checked (o : Option (List V)) := ((o.filter fun v => IsFull (spannedLattice (d.fam (d.side h ς))) (d.fam v)).map
      (d.ofFull (d.side h ς))).filter fun C => d.val d.om2 * maxGramSchmidtNorm (d.fam C) ^ 2 ≤ d.val (d.widthAt P h ς)
    exact ⟨μ.map checked, fun f => hμ.map checked f⟩

private theorem Ready.draw_near [Enc V] (hg : g ≤ P.input t ε X) (hh : d.Inv P X h) (lt : h.length < n)
    (hς : P.r₁ < n - h.length → ς = true) (o : (d.basis u P h ς).Out L.ans (some C)) :
    ∃ ν, (u.draw C (d.widthAt P h ς)).Dist L ν ∧ d.sampleLaw u (lawUnder L) C (d.widthAt P h ς) = ν.map d.φ ∧
      (ν.map d.φ).totalVariation (cosetLaw (P03.side (block X (d.hist h)) ς) ((d.strat P).s (d.hist h) ς) 0) ≤ η := by
  have hC := (hh.out_basis H.sound hς o).1
  have len := H.sound.length_side hh.held hC
  have le : n ≤ P.nb := H.valid.le
  obtain ⟨ν, hν, tv⟩ := H.good.draw C _ hC.indep (List.ne_nil_of_length_pos (by omega)) (by omega)
    (H.le_width hg hh lt hς o)
  rw [H.sound.strat_s hh.kept, ← hC.spannedLattice_eq]
  exact ⟨ν, hν, (hν.map _).law_eq, tv⟩

/-- Proof of Lemma 17.12, first sentence: given the block, the sign and the width, the samples do not depend on the
basis (up to `η`). -/
private theorem Ready.nearSamples [Enc V] {a : Bool} (hg : a = true → g ≤ P.input t ε X) : NearSamples X (d.strat P)
    (fun h ς => bif a then d.drawLaw u P (lawUnder L) (d.record h) ς else .pure none) η := by
  rintro ⟨h, live⟩ ς hh go (_ | κ) ho
  · exact (PMF.tv_self _).trans_le H.tol.eta.1
  obtain ⟨rfl, rfl⟩ : live = true ∧ a = true := by cases live <;> cases a <;> simp_all
  obtain ⟨h, held, kept, rfl⟩ := H.sound.exists_hist hh
  replace go := go_hist go
  have rank : 16 ≤ rstar P.nb := sixteen_le_rstar P.nb
  simp only [Bool.cond_true, H.sound.record_hist kept, drawLaw] at ho
  split_ifs at ho with plus
  · obtain ⟨_ | C, hC, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 ho
    obtain ⟨ν, -, e, tv⟩ := H.draw_near (hg rfl) ⟨held, kept, by omega, (plus · |>.2)⟩ (by omega) (plus · |>.1)
      ((H.dist_basis held (by omega) ς).out hC)
    exact (congrArg (PMF.totalVariation · _) e).trans_le tv
  · cases (PMF.mem_support_pure_iff ..).1 ho

/-- Given the block, the sign and the width, the vector does not depend on the basis that the sampling algorithm uses,
up to `η`. -/
private theorem Ready.tv_till_le [Enc V] {a : Bool} (hg : a = true → g ≤ P.input t ε X) (p : Hist F × Bool) :
    ((d.till u P (lawUnder L) X a p).map Prod.fst).totalVariation ((d.strat P).step X p.1) ≤ η := by
  rw [till, stepTill, RandStrategy.step]
  split_ifs with go
  · simp only [PMF.map_bind, PMF.map_comp]
    exact PMF.tv_bind_le_of_forall fun ς _ => PMF.tv_bind_const_le fun o ho =>
      (PMF.tv_map_le ..).trans (H.nearSamples hg p ς go.1 go.2 o ho)
  · rw [PMF.pure_map, PMF.tv_self]
    exact H.tol.eta.1

/-- Proof of Lemma 17.12, first claim: the vectors are those of a peeling of `X`, exactly if the samples are exact
(`η = 0`), and up to `η` for each step under the rules of Appendix B.3. -/
theorem Ready.tv_peelTraj_le [Enc V] {a : Bool} (hg : a = true → g ≤ P.input t ε X) :
    ((d.strat P).law X P.steps).totalVariation (d.peelTraj u P (lawUnder L) X a) ≤ P.steps * η := by
  rw [peelTraj, RandStrategy.law_eq_markov, PMF.tv_comm]
  induction P.steps with
  | zero => exact ((congrArg (PMF.totalVariation · _) (PMF.pure_map ..)).trans (PMF.tv_self _)).trans_le (by simp)
  | succ i ih =>
    rw [markov_succ, markov_succ, PMF.map_bind, Nat.cast_succ, add_one_mul, add_comm]
    refine (PMF.tv_triangle _ (((markov (d.till u P (lawUnder L) X a) i ([], true)).map Prod.fst).bind
      ((d.strat P).step X)) _).trans (add_le_add ?_ ((PMF.tv_bind_left ..).trans ih))
    rw [PMF.bind_map]
    exact PMF.tv_bind_le_of_forall fun p _ => H.tv_till_le hg p

/-! ## `⊥` because of an output of `𝒜` -/

/-- `8.28 < 8.3` leaves room for the roundings, and `2^w ≥ 8.3 ω r₁ γ`, «as `r ≤ r₁`». -/
private theorem Ready.factor_le {r : ℕ} (hr : r ≤ P.r₁) : exp ε ^ 3 * 8.28 * omega P.nb * r * P.γ ≤ 2 ^ P.w := by
  have ranks := H.valid.ranks
  have γ_nonneg : 0 ≤ P.γ := zero_le_one.trans H.valid.one_le
  have small : ε ≤ 0.0001 := by logs [H.tol.eps.2, epsB, 40 ≤ n]
  have room : exp ε ^ 3 * 8.28 ≤ 8.3 := by logs
  calc exp ε ^ 3 * 8.28 * omega P.nb * r * P.γ ≤ 8.3 * omega P.nb * P.r₁ * P.γ := by gcongr
    _ ≤ 2 ^ P.w := H.valid.pow

/-- Gram-Schmidt norms at most `8.27 γ √r nd(Λ) ≤ 2^w nd(Λ)/(ω √r)`, with the roundings. -/
private theorem Ready.gs_bound_le {r : ℕ} {ν : ℝ} (pos : 0 < r) (hr : r ≤ P.r₁) (hν : 0 < ν) :
    exp ε * omega P.nb * (exp ε * P.γ * (8.28 * √r * ν)) ≤ exp (-ε) * (2 ^ P.w * ν / √r) :=
  calc _ = exp (-ε) * (exp ε ^ 3 * 8.28 * omega P.nb * r * P.γ * ν / √r) := by logs [H.valid.one_le]
    _ ≤ _ := by gcongr; exact H.factor_le hr

/-- If `λ_r(M) ≤ 8.28 √r nd(M)` and the run of `𝒜` succeeds, the basis passes the check. -/
private theorem Ready.withSivp_le [Enc V] {a b : ℝ} (hC : IsBasis (d.fam C) M) (len : 1 ≤ C.length ∧ C.length ≤ P.r₁)
    (bal : Balanced 8.28 M) (ha : 0 ≤ a) (le : a * (exp ε * P.γ * (8.28 * √C.length * normalizedDet M)) ^ 2 ≤ b) :
    (d.withSivp u C a b).prob L (· = none) ≤ 2⁻¹ ^ C.length := by
  refine le_trans (Alg.prob_mono (t := u.sivp C) ?_) (H.good.sivp C hC.indep (List.ne_nil_of_length_pos len.1) len.2).2
  rintro _ - none solves
  obtain ⟨v, rfl, full, -⟩ := id solves
  have hγ : 1 ≤ P.γ := H.valid.one_le
  rw [Balanced, hC.latticeRank_eq] at bal
  have gs : maxGramSchmidtNorm (d.fam (d.ofFull C v)) ≤ exp ε * P.γ * (8.28 * √C.length * normalizedDet M) := by
    refine (H.sound.ofFull_of_isSivp hC.indep solves).2.trans ?_
    rw [hC.spannedLattice_eq]
    exact mul_le_mul H.tol.gamma bal (lam_nonneg ..) (by positivity)
  have check := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (maxGramSchmidtNorm_nonneg _) gs 2) ha).trans le
  simp [Option.filter, full, check] at none

/-- In a dual or primal step the bound is `s/ω`. -/
private theorem Ready.basis_le [Enc V] (hh : Held d.φ X h) (lt : h.length < n)
    (bal : Balanced 8.28 (P03.side (block X (d.hist h)) ς)) :
    (d.basis u P h ς).prob L (· = none) ≤ 2⁻¹ ^ (n - h.length) := by
  unfold basis
  split_ifs with first
  · obtain ⟨C, computed⟩ := H.sound.ends h
    simp [computed.computed.prob_bind]
  have hC := H.sound.side h ς hh
  have len := H.sound.length_side hh hC
  refine len ▸ H.withSivp_le hC (by omega) bal ((sq_nonneg _).trans H.near.om2.1)
    (((mul_le_mul_of_nonneg_right H.near.om2.2 (sq_nonneg _)).trans ?_).trans (H.near.width h ς hh lt).1)
  have hγ : 1 ≤ P.γ := H.valid.one_le
  rw [strategy_s H.sound.isLat H.sound.rk hh.defined, Hist.length_vectors, ite_eq_right first, len, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (H.gs_bound_le (by omega) (not_lt.1 first) hC.isLat.nd_pos) 2

/-- In step 3 the bound is `2^w nd(M)`. -/
private theorem Ready.last_le [Enc V] (hh : Held d.φ X h) (len : h.length + rstar P.nb = n + 1)
    (bal : Balanced 8.28 (block X (d.hist h))) :
    (d.withSivp u (d.side h true) 1 (d.val (d.lastAt h))).prob L (· = none) ≤ 2⁻¹ ^ (n - h.length) := by
  have ranks := H.valid.ranks
  have hC : IsBasis _ (block X (d.hist h)) := H.sound.side h true hh
  have lenC := H.sound.length_side (ς := true) hh hC
  have hω : 1 ≤ omega P.nb := H.valid.one_le_omega
  have hγ : 1 ≤ P.γ := H.valid.one_le
  have rank_pos : 0 < (d.side h true).length := by omega
  have nd_pos := hC.isLat.nd_pos
  refine lenC ▸ H.withSivp_le hC (by omega) bal zero_le_one (le_trans ?_ (H.near.last h hh (by omega)).1)
  refine (one_mul _).trans_le (pow_le_pow_left₀ (by positivity) ?_ 2)
  calc _ ≤ exp ε * omega P.nb * (exp ε * P.γ * (8.28 * √(d.side h true).length * normalizedDet (block X (d.hist h)))) :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_exp H.tol.eps.1) hω)
    _ ≤ exp (-ε) * (2 ^ P.w * normalizedDet (block X (d.hist h)) / √(d.side h true).length) :=
        H.gs_bound_le rank_pos (by omega) nd_pos
    _ ≤ _ := by gcongr; exact div_le_self (by positivity) (one_le_sqrt.2 (Nat.one_le_cast.2 rank_pos))

/-! ## The run of Peel is the peeling up to the first `⊥`, followed by step 3 -/

omit H

open Classical in
variable (d u P L X) in
/-- The probability of failure after the peeling. -/
private noncomputable def after [Enc V] [Enc K] (q : Hist F × Bool) : ℝ≥0∞ :=
  if q.2 = true ∧ Defined X q.1 then (d.stepThree u (d.record q.1)).prob L (d.Fails P) else 1

variable (d u P L X) in
/-- The expectation of `f` at the end of the peeling, if `k` steps remain. -/
private noncomputable def atEnd [Enc V] (f : Hist F × Bool → ℝ≥0∞) (k : ℕ) (p : Hist F × Bool) : ℝ≥0∞ :=
  ∑' q, markov (d.till u P (lawUnder L) X true) k p q * f q

variable {f : Hist F × Bool → ℝ≥0∞}

private theorem atEnd_succ [Enc V] (hd : d.Sound n X g) (hh : d.Inv P X h) (go : rstar P.nb ≤ n - h.length) (k) :
    d.atEnd u P L X f (k + 1) (d.hist h, true) = ∑' ς, P03.sign ((d.strat P).p (d.hist h)) ς *
      ∑' o, d.drawLaw u P (lawUnder L) h ς o * ∑' x,
        o.getD (cosetLaw (P03.side (block X (d.hist h)) ς) ((d.strat P).s (d.hist h) ς) 0) x *
          d.atEnd u P L X f k ((ς, x) :: d.hist h, o.isSome) := by
  have rank : 16 ≤ rstar P.nb := sixteen_le_rstar P.nb
  have goes : Defined X (d.hist h) ∧ (d.strat P).go (d.hist h) :=
    ⟨hh.held.defined, by simp only [strat, Hist.length_vectors]; omega⟩
  simp only [atEnd, markov, PMF.tsum_bind_mul]
  rw [till, stepTill, ite_eq_left goes]
  simp only [PMF.tsum_bind_mul, PMF.tsum_map_mul, Bool.cond_true, hd.record_hist hh.kept]

/-- A property `bad` that the steps preserve and that forces the value `1`. -/
private theorem atEnd_eq_one [Enc V] {bad : Hist F × Bool → Prop} (one : ∀ p, bad p → f p = 1)
    (step : ∀ p ς x (a : Bool), Defined X p.1 → (p.2 = false → a = false) → bad p → bad ((ς, x) :: p.1, a)) :
    ∀ k {p}, bad p → d.atEnd u P L X f k p = 1
  | 0, p, hp => (PMF.tsum_pure_mul ..).trans (one p hp)
  | k + 1, p, hp => by
    rw [atEnd, markov, PMF.tsum_bind_mul]
    refine (PMF.tsum_mul_congr fun q hq => atEnd_eq_one one step k ?_).trans (PMF.tsum_mul_const ..)
    rw [till, stepTill] at hq
    split_ifs at hq with go
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hq
      obtain ⟨ς, -, o, ho, x, -, rfl⟩ := hq
      refine step p ς x _ go.1 (fun stopped => ?_) hp
      simp_all
    · rwa [(PMF.mem_support_pure_iff ..).1 hq]

private theorem atEnd_after_eq_one [Enc V] [Enc K] (k) {p : Hist F × Bool} (hp : ¬(p.2 = true ∧ Defined X p.1)) :
    d.atEnd u P L X (d.after u P L X) k p = 1 :=
  atEnd_eq_one (bad := fun p => ¬(p.2 = true ∧ Defined X p.1)) (fun _ bad => ite_eq_right bad)
    (fun p _ _ a defined stopped bad live => bad ⟨by cases p.2 <;> simp_all, defined⟩) k hp

private theorem atEnd_after_le_one [Enc V] [Enc K] (k p) : d.atEnd u P L X (d.after u P L X) k p ≤ 1 :=
  PMF.tsum_mul_le fun q _ => by
    unfold after
    split
    exacts [Alg.prob_le_one, le_rfl]

include H

private theorem Ready.dist_sign (hh : d.Kept h) : (d.sign u P h).Dist L (P03.sign ((d.strat P).p (d.hist h))) := by
  rw [H.sound.strat_p hh]
  unfold sign p
  split
  · exact (Alg.Law.pure true).congr (PMF.ext fun ς => by cases ς <;> simp [P03.sign])
  · exact H.good.flip h

open Classical in
/-- Peel draws the vectors of this process, up to the first `⊥`: a bound `f` for the probability of `Q` in step 3 and
after `⊥` gives a bound for the whole run. -/
private theorem Ready.runFrom_le [Enc V] [Enc K] (hg : g ≤ P.input t ε X) {Q : Option (Hist V × List V) → Prop}
    (last : ∀ h, d.Inv P X h → (d.stepThree u h).prob L Q ≤ f (d.hist h, true))
    (bot : ∀ k p, ¬(p.2 = true ∧ Defined X p.1) → (if Q none then 1 else 0) ≤ d.atEnd u P L X f k p) :
    ∀ k {h}, d.Inv P X h → h.length + k = P.steps → (d.runFrom u P h).prob L Q ≤ d.atEnd u P L X f k (d.hist h, true)
  | 0, h, hh, len => by
    have ranks := H.valid.ranks
    rw [PeelPar.steps] at len
    refine (H.sound.wp_runFrom_le H.valid.rstar_le).trans ?_
    rw [ite_eq_right (by omega), atEnd, markov, PMF.tsum_pure_mul]
    exact last h hh
  | k + 1, h, hh, len => by
    have ranks := H.valid.ranks
    rw [PeelPar.steps] at len
    have go : rstar P.nb ≤ n - h.length := by omega
    refine (H.sound.wp_runFrom_le H.valid.rstar_le).trans ?_
    rw [ite_eq_left go, atEnd_succ H.sound hh go, ← H.dist_sign hh.kept]
    refine Alg.wp_mono (t := d.sign u P h) (L.good 0) fun ς hς => ?_
    rw [drawLaw, ite_eq_left fun first => ⟨sign_first first hς, hh.plus first⟩, PMF.tsum_map_mul,
      ← H.dist_basis hh.held (by omega) ς]
    refine Alg.wp_mono (t := d.basis u P h ς) (L.good 0) ?_
    rintro (_ | C) out
    · exact PMF.le_tsum_mul fun x _ => bot k _ (by simp)
    obtain ⟨ν, draw, law, -⟩ := H.draw_near hg hh (by omega) (sign_first · hς) out
    rw [Option.map_some, Option.getD_some, law, PMF.tsum_map_mul, ← draw]
    refine H.sound.wp_drawStep.trans_le (Alg.wp_mono (L.good 0) fun x hx => ?_)
    by_cases prim : IsPrim (spannedLattice (d.fam C)) (d.φ x)
    · rw [ite_eq_left prim,
        ← hh.hist_cons H.sound ((hh.out_basis H.sound (sign_first · hς) out).1.spannedLattice_eq ▸ prim)]
      exact runFrom_le hg last bot k (hh.draws H.sound ⟨go, hς, out, hx, prim⟩)
        (by rw [List.length_cons, PeelPar.steps]; omega)
    · have stopped : ¬Defined X ((ς, d.φ x) :: d.hist h) :=
        fun defined => prim ((hh.out_basis H.sound (sign_first · hς) out).1.spannedLattice_eq ▸ defined.2)
      rw [ite_eq_right prim]
      exact bot k _ fun live => stopped live.2

/-- A run of Peel that does not return `⊥` draws the vectors of the peeling. -/
theorem Ready.prob_hist_le [Enc V] [Enc K] (hg : g ≤ P.input t ε X) (A : Set (Hist F)) :
    (d.runFrom u P []).prob L (fun o => ∃ p ∈ o, d.hist p.1 ∈ A) ≤
      (d.peelTraj u P (lawUnder L) X true).toOuterMeasure A := by
  classical
  have last (h) (_ : d.Inv P X h) : (d.stepThree u h).prob L (fun o => ∃ p ∈ o, d.hist p.1 ∈ A) ≤
      if d.hist h ∈ A then 1 else 0 := by
    split_ifs with mem
    · exact Alg.prob_le_one
    · refine (Alg.prob_mono (t := d.withSivp ..) (Q := ⊥) ?_).trans_eq (Alg.prob_eq_zero fun _ _ => id)
      rintro (_ | C) - ⟨_, ⟨⟩, mem'⟩
      exact mem mem'
  refine (H.runFrom_le hg (f := fun q => if q.1 ∈ A then 1 else 0) last (fun _ _ _ => by simp) _
    (.nil H.valid) (zero_add _)).trans_eq ?_
  rw [peelTraj, PMF.toOuterMeasure_map_apply, ← PMF.ofReal_pr]
  exact PMF.tsum_mul_ite ..

/-! ## The union bound over the ranks -/

open Classical in
variable (d P X) in
/-- The peeling is not fair. -/
private noncomputable def unfair (q : Hist F × Bool) : ℝ≥0∞ := if ¬AllFair P.steps (d.strat P) X q.1 then 1 else 0

omit H in
private theorem atEnd_unfair_eq_one [Enc V] (k) {p : Hist F × Bool} (hp : ¬AllSteps FairStep (d.strat P) X p.1) :
    d.atEnd u P L X (d.unfair P X) k p = 1 :=
  atEnd_eq_one (bad := fun p => ¬AllSteps FairStep (d.strat P) X p.1)
    (fun _ bad => ite_eq_left fun fair => bad fair.2.1)
    (fun _ _ _ _ _ _ bad fair => bad fair.1) k hp

private theorem Ready.flat : ∀ {h : Hist V}, Held d.φ X h → d.Kept h → h.length ≤ n →
    AllSteps FairStep (d.strat P) X (d.hist h) → d.Flat P h
  | [], _, _, _, _ => trivial
  | p :: h, ⟨held, _⟩, ⟨kept, _⟩, le, ⟨fair, step⟩ => by
    have conc : Conc ((d.strat P).s (d.hist h) p.1 ^ 2) (latticeRank (P03.side (block X (d.hist h)) p.1))
      (Hist.drawn d.φ h p.1 p.2) := step.conc
    rw [H.sound.strat_s kept, sq_sqrt ((sq_nonneg _).trans (H.near.width h _ held le).1),
      (Held.defined held).rk_side H.sound.isLat H.sound.rk, Hist.length_vectors] at conc
    exact ⟨flat held kept (Nat.le_of_succ_le le) fair, conc⟩

/-- In a balanced block of rank `r`, Peel returns `⊥` with probability at most `2^(-r)`. -/
private theorem Ready.pr_drawLaw_none_le [Enc V] (hh : d.Inv P X h) (lt : h.length < n)
    (hς : P.r₁ < n - h.length → ς = true) (bal : Balanced 8.28 (P03.side (block X (d.hist h)) ς)) :
    ENNReal.ofReal ((d.drawLaw u P (lawUnder L) h ς).prob {none}) ≤ 2⁻¹ ^ (n - h.length) := by
  rw [drawLaw, ite_eq_left fun first => ⟨hς first, hh.plus first⟩, PMF.pr_map]
  refine le_trans (le_of_eq ?_) (H.basis_le hh.held lt bal)
  rw [(H.dist_basis hh.held lt ς).prob]
  congr 2
  ext o
  simp

private theorem Ready.after_le [Enc V] [Enc K] : ∀ k {h}, d.Inv P X h → h.length + k = P.steps →
    d.atEnd u P L X (d.after u P L X) k (d.hist h, true) ≤
      ∑ r ∈ Finset.Icc (rstar P.nb - 1) (n - h.length), 2⁻¹ ^ r + d.atEnd u P L X (d.unfair P X) k (d.hist h, true)
  | 0, h, hh, len => by
    have ranks := H.valid.ranks
    rw [PeelPar.steps] at len
    simp only [atEnd, markov, PMF.tsum_pure_mul]
    rw [after, ite_eq_left ⟨rfl, hh.held.defined⟩, H.sound.record_hist hh.kept, unfair]
    split_ifs with fair
    · have flat := H.flat hh.held hh.kept (by omega) fair.2.1
      rw [show rstar P.nb - 1 = n - h.length by omega, Finset.Icc_self, Finset.sum_singleton, add_zero]
      refine le_trans (Alg.prob_mono (t := d.withSivp ..) ?_) (H.last_le hh.held (by omega) fair.2.2)
      rintro (_ | C) - fails
      exacts [rfl, (fails ⟨_, rfl, flat⟩).elim]
    · exact Alg.prob_le_one.trans le_add_self
  | k + 1, h, hh, len => by
    have ranks := H.valid.ranks
    rw [PeelPar.steps] at len
    have go : rstar P.nb ≤ n - h.length := by omega
    rw [atEnd_succ H.sound hh go, atEnd_succ H.sound hh go,
      ← PMF.tsum_mul_const (P03.sign _) (∑ r ∈ _, _), ← PMF.tsum_mul_add,
      ← Finset.insert_Icc_sub_one_right_eq_Icc (by omega), Finset.sum_insert (by simp; omega)]
    refine PMF.tsum_mul_mono fun ς hς => ?_
    have plus (first : P.r₁ < n - h.length) : ς = true := sign_first first ((H.dist_sign hh.kept).out hς)
    by_cases fair : AllSteps FairStep (d.strat P) X (d.hist h) ∧ Balanced 8.28 (P03.side (block X (d.hist h)) ς)
    swap
    · refine le_add_left (PMF.tsum_mul_mono fun o _ => PMF.tsum_mul_mono fun x _ => ?_)
      have lost : ¬AllSteps FairStep (d.strat P) X ((ς, x) :: d.hist h) := fun steps => fair ⟨steps.1, steps.2.bal⟩
      exact (atEnd_after_le_one ..).trans (atEnd_unfair_eq_one k lost).ge
    rw [add_assoc, ← PMF.tsum_mul_const (d.drawLaw u P (lawUnder L) h ς) (∑ r ∈ _, _), ← PMF.tsum_mul_add]
    refine le_trans ?_ (add_le_add_left (H.pr_drawLaw_none_le hh (by omega) plus fair.2) _)
    rw [← mul_one (ENNReal.ofReal _), ← PMF.tsum_mul_indicator, ← PMF.tsum_mul_add]
    refine PMF.tsum_mul_mono ?_
    rintro (_ | κ) -
    · exact le_add_right (PMF.tsum_mul_le fun x _ => (atEnd_after_le_one ..).trans (by simp))
    rw [Option.getD_some, ← PMF.tsum_mul_const κ (∑ r ∈ _, _), ← PMF.tsum_mul_add]
    refine le_add_left (PMF.tsum_mul_mono fun x _ => ?_)
    by_cases prim : IsPrim (P03.side (block X (d.hist h)) ς) x
    · obtain ⟨x, rfl⟩ := H.sound.surj _ x ((H.sound.side h ς hh.held).spannedLattice_eq.ge prim.mem)
      rw [← hh.hist_cons H.sound prim]
      exact after_le k (hh.cons H.sound go plus prim) (by rw [List.length_cons, PeelPar.steps]; omega)
    · have lost : ¬AllSteps FairStep (d.strat P) X ((ς, x) :: d.hist h) := fun steps => prim steps.2.prim
      exact (atEnd_after_le_one ..).trans (le_add_left (atEnd_unfair_eq_one k lost).ge)

/-- End of the proof of Lemma 17.12: Peel fails only if the peeling is not fair or a run of `𝒜` fails. -/
theorem Ready.run_prob_le [Enc V] [Enc K] (hg : g ≤ P.input t ε X) : (d.runFrom u P []).prob L (d.Fails P) ≤
    (d.peelTraj u P (lawUnder L) X true).toOuterMeasure {h | ¬AllFair P.steps (d.strat P) X h} +
      ∑ r ∈ Finset.Icc (rstar P.nb - 1) n, 2⁻¹ ^ r := by
  classical
  have start := Inv.nil (d := d) (X := X) H.valid
  have last (h) (hh : d.Inv P X h) : (d.stepThree u h).prob L (d.Fails P) ≤ d.after u P L X (d.hist h, true) := by
    rw [after, ite_eq_left ⟨rfl, hh.held.defined⟩, H.sound.record_hist hh.kept]
  have bot (k p) (stopped : ¬(p.2 = true ∧ Defined X p.1)) :
      (if d.Fails P none then 1 else 0) ≤ d.atEnd u P L X (d.after u P L X) k p := by
    rw [atEnd_after_eq_one k stopped]
    split <;> simp
  refine ((H.runFrom_le hg last bot _ start (zero_add _)).trans (H.after_le _ start (zero_add _))).trans_eq ?_
  rw [add_comm, peelTraj, PMF.toOuterMeasure_map_apply, ← PMF.ofReal_pr]
  exact congrArg (· + _) (PMF.tsum_mul_ite ..)

end Desk

section
variable {d : Desk (Vec (Fin n)) V K} {u : Subs S V K} {P : PeelPar n} {L : Laws S} {t ε η γ g : ℝ}
  {X Y : Submodule ℤ (Vec (Fin n))} {T : Matrix (Fin n) (Fin n) ℝ} (H : d.Ready u P L t ε η γ X g)
  (hY : IsDiscreteLattice Y) (hrk : latticeRank Y = n) (hT : ‖T - 1‖ ≤ 2⁻¹ ^ (5 * n))
  (hX : X = linearImage (lin T) Y)
include H hY hrk hT hX

/-- P03 Proposition B.4, given `Y`, `T`, `Θ` and `B`; `a = false` stands for `B = ⊥`. The rules of Appendix B.3 are the
case `ε = epsB n`, `η = 2^(-5n)`; the case `ε = η = 0` serves for Lemma 17.12. -/
theorem peel_coupling [Enc V] {a : Bool} (hg : a = true → g ≤ P.input t ε X) :
    Coupled (Corr (epsB n) Y X) ((P.strategy t 0 (covolume Y)).law Y P.steps) (d.peelTraj u P (lawUnder L) X a)
      (2⁻¹ ^ (3 * n)) := by
  have ranks := H.valid.ranks
  have steps : P.steps ≤ n := by unfold PeelPar.steps; omega
  refine (coupled_law H.valid hY H.sound.isLat hrk H.nearStrat_epsB ((H.nearSamples hg).mono H.tol.eta.2)
    (hX ▸ (exists_biLip_act (by omega) hT).imp fun _ => And.left) P.steps).le ?_
  refine le_trans ?_ (mul_stepError_le (by omega))
  gcongr

/-- P03, proof of Lemma 17.12, the step «The general case» in the proof of Lemma 17.12: under this coupling, except with
probability `2^(-3n)`, the ratios `‖x‖/s` and `λ_r(Λ)/nd(Λ)` for corresponding steps and for the last blocks differ by
factors in `[1 - 2^(-4n), 1 + 2^(-4n)]`. -/
theorem peel_coupling_near [Enc V] {a : Bool} (hg : a = true → g ≤ P.input t ε X) :
    Coupled (NearPeelings n (P.strategy t 0 (covolume Y)) (d.strat P) Y X) ((P.strategy t 0 (covolume Y)).law Y P.steps)
      (d.peelTraj u P (lawUnder L) X a) (2⁻¹ ^ (3 * n)) :=
  (peel_coupling H hY hrk hT hX hg).imp fun _ _ co => co.near H.valid hY H.sound.isLat hrk H.nearStrat_epsB

/-- The step «The general case» and the end of Appendix B.3, given `Y`, `T`, `Θ` and `B`. -/
theorem run_prob_le_badProb [Enc V] [Enc K] (hg : g ≤ P.input t ε X) : (d.runFrom u P []).prob L (d.Fails P) ≤
    badProb P t Y + 2⁻¹ ^ (3 * n) + ∑ r ∈ Finset.Icc (rstar P.nb - 1) n, 2⁻¹ ^ r := by
  have coupled := (peel_coupling_near H hY hrk hT hX (a := true) fun _ => hg).symm.pr_le_add
    (A := {h | ¬AllFair P.steps (d.strat P) X h}) (B := {h | ¬AllGood P.steps (P.strategy t 0 (covolume Y)) Y h})
    fun h h' near bad good => bad (near.allFair H.valid hY H.sound.isLat hrk H.sound.rk good)
  refine (H.run_prob_le hg).trans (add_le_add_left ?_ _)
  rw [badProb, ← RandStrategy.law_eq_markov, ← PMF.ofReal_pr, ← PMF.ofReal_pr, ← ofReal_inv_two_pow,
    ← ENNReal.ofReal_add (PMF.pr_nonneg ..) (by positivity)]
  exact ENNReal.ofReal_le_ofReal coupled

end

variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
  {Y : Ω → Submodule ℤ (Vec (Fin n))} {T : Ω → Matrix (Fin n) (Fin n) ℝ} {Θ : Ω → QMat n} {P : PeelPar n} {L : Laws S}
  {t ε η γ : ℝ}

/-- P03 Lemma 17.12 for numbers that are rounded up to `ε` and samples within `η` of the exact ones. The case
`ε = η = 0` is Algorithm 17.9 (`ready_ideal`); the rules of Appendix B.3 have `ε = epsB n`, `η = 2^(-5n)`. The supremum
covers every dependence of the input basis on the random variables and on independent coins. -/
theorem lintegral_run_le [Enc V] [Enc K] {ι : Type} {d : Ω → ι → Desk (Vec (Fin n)) V K} {u : Subs S V K}
    {I : Ω → ι → Prop} (hP : P.Valid) (ht : P.w ≤ t) (hΘ : Perturbed Q Y T Θ)
    (H : ∀ ω i, I ω i → (d ω i).Ready u P L t ε η γ (latL (cols (Θ ω))) (P.input t ε (latL (cols (Θ ω))))) :
    ∫⁻ ω, ⨆ (i) (_ : I ω i), ((d ω i).runFrom u P []).prob L ((d ω i).Fails P) ∂Q ≤
      .ofReal (6 * 0.74 ^ rstar P.nb) := by
  have prob : IsProbabilityMeasure Q := hΘ.prob
  have ranks := hP.ranks
  have main := lintegral_badProb_le hP (by simp) ht hΘ.haar
  obtain ⟨_, ι, v, x, -, -, -, hY, -⟩ := hΘ.haar
  have small : (2⁻¹ ^ (3 * n) : ℝ≥0∞) ≤ .ofReal (0.7 * 0.74 ^ rstar P.nb) := by
    rw [← ofReal_inv_two_pow]
    exact ENNReal.ofReal_le_ofReal (by logs)
  calc _ ≤ ∫⁻ ω, badProb P t (Y ω) + (∑ r ∈ Finset.Icc (rstar P.nb - 1) n, 2⁻¹ ^ r + 2⁻¹ ^ (3 * n)) ∂Q := by
        refine lintegral_mono fun ω => iSup₂_le fun i hi => ?_
        obtain ⟨pos, e⟩ := hY ω
        exact (run_prob_le_badProb (H ω i hi) (e ▸ isLat_place ι pos _) (e ▸ (rk_place ι pos _).trans (by simp))
          (hΘ.near ω) (hΘ.basis ω).spannedLattice_eq le_rfl).trans_eq (by ring)
    _ ≤ .ofReal (5.3 * 0.74 ^ rstar P.nb) + .ofReal (0.7 * 0.74 ^ rstar P.nb) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, ← add_assoc]
        exact add_le_add main small
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]; norm_num

/-- Algorithm 17.9 on the bases of Lemma 17.12 is the case `ε = η = 0`. The hypothesis `hu` is met by
`good_idealSubs`. -/
theorem ready_ideal [Enc ℝ] [∀ h k, (smithTask h k).Method]
    {u : Subs S (QVec n) ℝ} (hP : P.Valid) {Θ B : List (QVec n)} (hΘ : Indep Θ)
    (len : Θ.length = n) (hB : IsBasis (fam B) (latL Θ))
    (short : maxGramSchmidtNorm (fam B) ≤ 2 ^ t * normalizedDet (latL Θ) / (omega P.nb * √n))
    (hu : u.Good (.rat (.ideal P t (latL Θ) toSpace) Θ B) P L P.γ 0) :
    (Desk.rat (.ideal P t (latL Θ) toSpace) Θ B).Ready u P L t 0 0 P.γ (latL Θ) (P.input t 0 (latL Θ)) :=
  have sound := sound_rat hΘ len hB
  ⟨⟨hP, sound.mono (short.trans_eq (by simp [PeelPar.input])), sound.near_ideal rfl⟩, .ideal P, hu⟩

end QL.P03
