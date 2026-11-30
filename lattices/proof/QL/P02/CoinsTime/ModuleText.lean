/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.ModuleTrial.Trial
import QL.Data.Algebra.Negacyclic
import QL.Data.Matrix.F2
public import QL.P02.CoinsTime.Time
import QL.P02.CoinsTime.Sis
import QL.Data.Number.Root
import QL.Comb.Sequence

/-! # Paper 2, Algorithm 10.9 with random bits: its law and its running time -/

public section

open scoped ENNReal

namespace QL.P02

open Euclid Module Real Submodule Matrix MeasureTheory Common Alg Draw End

section
variable {N d m p q : ℕ}

theorem primeOf_pow {e : ℕ} (hp : p.Prime) (he : 1 ≤ e) : primeOf (p ^ e) = p := by
  have root : e.nthRoot (p ^ e) = p := Nat.nthRoot_pow (by omega) p
  have greatest : ((Nat.log 2 (p ^ e)).findGreatest fun e' => e'.nthRoot (p ^ e) ^ e' = p ^ e) = e := by
    refine Nat.findGreatest_eq_iff.2 ⟨?_, fun _ => by rw [root], fun e' lt _ power => ?_⟩
    · exact Nat.le_log_of_pow_le one_lt_two (Nat.pow_le_pow_left hp.two_le e)
    · have exponents : e' * (e'.nthRoot (p ^ e)).factorization p = e := by
        simpa [hp.factorization_self] using congrArg (·.factorization p) power
      exact (Nat.le_of_dvd he ⟨_, exponents.symm⟩).not_gt lt
  rw [primeOf, greatest, root]

instance [NeZero q] : NeZero (primeOf q) := ⟨fun zero => by
  unfold primeOf at zero
  generalize greatest : ((Nat.log 2 q).findGreatest fun e => e.nthRoot q ^ e = q) = k at zero
  rcases k with _ | k
  · simp at zero
  · exact NeZero.ne q (by rw [← Nat.findGreatest_of_ne_zero greatest k.succ_ne_zero, zero, zero_pow k.succ_ne_zero])⟩

section
variable {R : ℕ} {B : List (QVec (N * d))} {𝒪 : MsisOrc N d m q} {bd : MsisInst N d m q → ℕ}

private theorem tries_map {α β : Type} (μ : PMF (Option α)) (f : α → β) (R : ℕ) :
    (μ.map (Option.map f)).tries R = (μ.tries R).map (Option.map f) := by
  induction R with
  | zero => simp [PMF.tries_zero, PMF.pure_map]
  | succ R ih =>
    rw [PMF.tries_succ, PMF.tries_succ, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun | none => ih | some a => (PMF.pure_map (Option.map f) (some a)).symm)

theorem dist_frameText [NeZero p] :
    (frameText p R B).Dist (idealLaws _ 𝒪) ((frameLaw N p B R).map (Option.map fun g => (g, g.mat))) := by
  rw [frameLaw, ← tries_map, PMF.map_comp]
  refine .tries (dist_pickInput.bind fun (g : Frame N p B) _ => .step_bind ?_) R
  by_cases good : g.Good
  · simpa [good, show IsCoprime g.mat.det p from good] using .step (some (g, g.mat))
  · simpa [good, show ¬IsCoprime g.mat.det p from good] using .step none

theorem sure_frameText {ans} :
    (frameText (m := m) (q := q) p R B).Sure ans fun o => ∀ g ∈ o, g.1.Good ∧ g.2 = g.1.mat := by
  rintro _ o g rfl
  obtain ⟨g', -, kept⟩ := out_tries o
  obtain ⟨_, matrix, kept⟩ := kept
  obtain rfl := out_step.1 matrix
  replace kept := out_step.1 kept
  split_ifs at kept with good
  exact Option.some.inj kept ▸ ⟨good, rfl⟩

theorem draws_frameText [NeZero p] (hB : Indep B) : ∃ e, DrawBound bd (R * (N * d * (N * d))) e (frameText p R B) :=
  ⟨_, (Meets.tries (P := ⊤)
      (by exact draws_pickInput.bind (c' := 0) (e' := 0) fun _ _ => .step_bind (.step (by simp)))).mono
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.div_le_self B.length N).trans hB.length_le) hB.length_le)) le_rfl
    fun _ _ => trivial⟩

end

/-- GUARD. Reading of `triesOf`: it is the number `frameTries` of the idealized trial, for `C = cM`. -/
theorem frameTries_eq (n m : ℕ) (δ : ℚ) : frameTries cM n m δ = triesOf n m δ := by
  rw [frameTries, triesOf, ← Int.floor_toNat, ← Int.floor_toNat, ← Rat.floor_cast (α := ℝ)]
  push_cast
  rfl

theorem fits_moduleSIS {bsq : ℕ} : (ModuleSIS N d m q √bsq).Fits fun _ => msisBd N m bsq := fun _ z _ hz => by
  have bits := le_mul_size (c := N * m) (by simpa only [Nat.cast_mul] using bits_msis_le hz)
  grw [leafCount_le_sum, Finset.sum_le_sum fun i _ => leafCount_le_bits (z i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at bits ⊢
  unfold msisBd
  nlinarith

variable {a bsq : ℕ} {ε : ℝ} {δ b P η s : ℚ} {B : List (QVec (2 ^ a * d))}
  {𝒪 : MsisOrc (2 ^ a) d m q} {bd : MsisInst (2 ^ a) d m q → ℕ}

namespace MsisNumbers

variable [NeZero q] (h : MsisNumbers a d m p q √bsq δ ε b P η) (pair : TrialPair b B s)
include h pair

private theorem precise (l : ℕ) : (msisScheme (2 ^ a) (2 ^ a * d) m q).Precise B √bsq ε δ b P η 1 s (2 ^ a) l
    (coinP (2 ^ a * d) m (trialK (2 ^ a) (2 ^ a * d) m δ b η 1) l δ) := ⟨h.numbers pair, Nat.one_le_two_pow, le_rfl⟩

private theorem bound_nonneg : 0 ≤ (2 ^ a : ℕ) * trialBound cT (2 ^ a * d) m δ (ups η 1 B s) := by
  linarith [(precise h pair 0).le_bound, (h.numbers pair).ups_nonneg]

end MsisNumbers

theorem MsisNumbers.sure_mtrialCoins [NeZero q] (h : MsisNumbers a d m p q √bsq δ ε b P η)
    (pair : TrialPair b B s) (hm : IsMod (xMatrix (2 ^ a) _) (latL B)) {ans} :
    (mtrialCoins (2 ^ a) d m p q bsq δ b η (B, s)).Sure (AllowedAnswers.add (S := coinSig) ⊤ ans)
      (WellFormed b B s ((2 ^ a : ℕ) * trialBound cT (2 ^ a * d) m δ (ups η 1 B s))) := by
  refine .step_bind <| .step_bind <| Sure.bind (sure_withCoins sure_frameText) fun
    | none, _ => .pure ⟨nofun, fun _ => zero_mem _, fun _ _ => ?_⟩
    | some g, hg => .step_bind ((precise h pair _).sure_text ?_)
  · simpa only [Matrix.zero_apply, Rat.cast_zero, abs_zero] using mul_nonneg zero_le_two (bound_nonneg h pair)
  · refine fun y hy => .bind (P := ⊤) (fun _ _ => trivial) fun w _ => .step_bind (.step_bind
      (.bind (P := ⊤) (fun _ _ => trivial) fun o _ => .step fun z hz => ?_))
    rw [(hg g rfl).2] at hz
    exact h.answer pair.indep hm (hg g rfl).1 hy (by simpa [Frame.iota] using (Option.filter_eq_some_iff.1 hz).2)

/-- P02 Proposition A.4 for Proposition 10.10. The running time is `timed_mtrialCoins`. -/
theorem MsisNumbers.coinTrial [NeZero p] [NeZero q] (h : MsisNumbers a d m p q √bsq δ ε b P η)
    (hq : 2 * b * √(log (2 * (2 ^ a * d : ℕ) + 4) / π) ≤ q)
    (h𝒪 : δ ≤ 𝒪.success (ModuleSIS (2 ^ a) d m q √bsq) (uniformLaw _)) (pair : TrialPair b B s)
    (hm : IsMod (xMatrix (2 ^ a) _) (latL B)) :
    CoinTrial (fun _ => msisBd (2 ^ a) m bsq) 𝒪 (mtrialCoins (2 ^ a) d m p q bsq δ b η (B, s)) ε b P (0.4 * δ)
      ((2 ^ a : ℕ) * trialBound cT (2 ^ a * d) m δ (ups η 1 B s)) B s False := by
  replace h𝒪 := h𝒪.trans_eq (fits_moduleSIS.success_clip _ fun _ _ => trivial).symm
  generalize (fun _ => msisBd (2 ^ a) m bsq) = bd at h𝒪 ⊢
  set R := triesOf (2 ^ a * d) m δ
  set k := coinP (2 ^ a * d) m (trialK (2 ^ a) (2 ^ a * d) m δ b η 1) (msisDraws (2 ^ a * d) m R) δ
  set S := msisScheme (2 ^ a) (2 ^ a * d) m q
  have hn : S.Precise B √bsq ε δ b P η 1 s (2 ^ a) (msisDraws (2 ^ a * d) m R) k := precise h pair _
  have strong := h.isStrong h𝒪 pair hm le_rfl hn.nearCutoff_cutFn
  have ideal : mtrialWith p R √bsq (𝒪.clip bd) b η B s (Scheme.cutFn m δ η 1 B s k) =
      ((frameLaw _ p B R).map (Option.map fun g => (g, g.mat))).mix (β := TrialOut _) fun o =>
        o.elim (.dirac (0, none)) fun g =>
        S.trial B (combRun B (msisStep √bsq (𝒪.clip bd) g.1)) b s (ups η 1 B s) (Scheme.cutFn m δ η 1 B s k) := by
    rw [PMF.mix_map, mtrialWith]
    exact PMF.mix_congr fun | none, _ => rfl | some _, _ => rfl
  rw [frameTries_eq, ideal] at strong
  obtain ⟨_, frame_draws⟩ := draws_frameText (p := p) (R := R) (bd := bd) pair.indep
  obtain ⟨G, hG, frames_close⟩ :=
    frame_draws.exists_dist (le_of_coinP_le hn.le_p) (dist_frameText (𝒪 := 𝒪.clip bd))
  have good (g) (hg : some g ∈ G.support) : g.1.Good ∧ g.2 = g.1.mat :=
    sure_frameText (ans := ⊤) _ ((out_subst.1 (hG.out hg)).mono fun _ _ _ => trivial) g rfl
  choose! ν hν coupled using fun (g : Frame (2 ^ a) p B) (hg : g.Good) =>
    hn.coupledWith_text (runT := combRunText (msisText bsq (g.iota q)) B) (fun _ => by simpa [S, msisScheme] using hq)
      (fun y _ => draws_combRunText (fun _ => .step_bind (DrawBound.consult _)) y) (h.sound pair hm hg)
      fun y _ => dist_combRunText (fun _ => .step_bind ((dist_consult _).map_step _)) y
  have bound_nonneg : 0 ≤ (2 ^ a : ℕ) * trialBound cT (2 ^ a * d) m δ (ups η 1 B s) := bound_nonneg h pair
  obtain ⟨matrix_le, prob_le⟩ := hn.errors_le
  refine .of_coupledWith (ν := G.bind fun o => o.elim (.pure (0, none)) (ν ·.1))
    (hn.trialParams (by linarith [hn.le_bound, hn.ups_nonneg])) strong False.elim
    (.step_bind <| .step_bind <|
      hG.bind fun | none, _ => .pure _ | some g, hg => .step_bind ((good g hg).2 ▸ hν g.1 (good g hg).1))
    (.step (e := 4 * (2 ^ a * d : ℕ) * m * epsWidth (ups η 1 B s) k + (0 + m * (2 ^ a * d) + 2 * m : ℕ) * 2⁻¹ ^ k)
      frames_close fun o ho => ?_) matrix_le (le_trans ?_ prob_le) (h.sure_mtrialCoins pair hm)
  · obtain ⟨_ | g, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    · refine .dirac (by positivity) ⟨?_, rfl⟩
      refine le_of_eq_of_le (b := 0) (by simp [QOut.real]) ?_
      positivity
    · exact coupled g (good_of_mem_frameLaw drawn)
  · rw [add_assoc, ← add_mul, ← Nat.cast_add]
    gcongr
    unfold msisDraws
    omega

end

/-! ## The running time -/

variable {Γ : Ctx} {N n d m p q bsq : Γ.ι → ℕ} {δ b η : Γ.ι → ℚ}

@[poly] theorem poly_primeOf (hq : Poly Γ q) : Poly Γ fun i => primeOf (q i) := by
  have range : PolyU Γ fun i => Nat.log 2 (q i) + 1 := by poly
  have exponent : PolyU (Γ.ext (fun _ => ℕ) fun i e => e ∈ Finset.range (Nat.log 2 (q i) + 1)) fun x => x.2.1 := by poly
  have powers : Poly Γ fun i => (Finset.range (Nat.log 2 (q i) + 1)).filter fun e => e.nthRoot (q i) ^ e = q i := by
    poly
  have greatest : Poly Γ fun i => (Nat.log 2 (q i)).findGreatest fun e => e.nthRoot (q i) ^ e = q i :=
    (powers.finset_sup_nat (f := fun _ e => e) .var).congr fun _ => (Nat.findGreatest_eq_sup ..).symm
  exact .nthRoot (.of_bd greatest (range.bd.of_le fun _ => (Nat.findGreatest_le _).trans (Nat.le_succ _))) hq

@[poly] theorem poly_xMatrix (hN : Poly Γ N) (hn : PolyU Γ n) : Poly Γ fun i => xMatrix (N i) (n i) := by poly [xMatrix]

derive_poly actMat
derive_poly conjCoef given (α := ℤ)

section
variable {z : ∀ i, Fin (m i) → Fin (N i) → ℤ} (hz : Poly Γ z)
include hz

@[poly] theorem poly_coefSq : Poly Γ fun i => coefSq (z i) := by
  have row : Poly (Γ.ext (fun i => Fin (m i)) fun _ l => l ∈ Finset.univ) fun x => z x.1 x.2.1 := by poly
  exact .finset_sum (.const 1) (.finset_univ hz.enum_of_fun)
    (.finset_sum (.const 1) (.finset_univ row.enum_of_fun) (by poly))

derive_poly sigmaMat

theorem poly_msisSol [∀ i, NeZero (N i)] {A : ∀ i, MsisInst (N i) (d i) (m i) (q i)} (hN : PolyU Γ N) (hd : PolyU Γ d)
    (hq : Poly Γ q) (hb : Poly Γ bsq) (hA : Poly Γ A) :
    Poly Γ fun i => (ModuleSIS (N i) (d i) (m i) (q i) √(bsq i)).IsSolution (A i) (z i) := by
  have test : Poly Γ fun i => z i ≠ 0 ∧
      (∀ k, ∑ l, Negacyclic.ofCoefficients (fun j => (z i l j : ZMod (q i))) * Negacyclic.ofCoefficients (A i l k) =
        0) ∧ coefSq (z i) ≤ bsq i := by
    poly
  refine test.congr_iff fun i => and_congr_right' (and_congr_right' ?_)
  rw [sqrt_le_sqrt_iff (Nat.cast_nonneg _), coefSq]
  norm_cast

end

theorem polyScheme_msis (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) :
    PolyScheme Γ fun i => msisScheme (N i) (n i) (m i) (q i) := by poly [msisScheme]

section
variable {B : ∀ i, List (QVec (n i))} {g : ∀ i, Frame (N i) (p i) (B i)} (hn : PolyU Γ n) (hB : Poly Γ B)
  (dual : Poly Γ fun i => (gramL (B i))⁻¹ * rowsOf (B i)) (hN : PolyU Γ N) (hg : Poly Γ g)
include hn hB dual hN hg

/-- The matrix of `x` is formed once. -/
theorem poly_frameMat : Poly Γ fun i => (g i).mat := by
  have root := poly_xMatrix hN.toPoly hn
  have generators : Poly Γ fun i l => (g i).vec l := by poly [Frame.vec]
  have vectors := generators.let_ (f := fun i v (r : Fin (B i).length) => if h : r.1 / N i < (B i).length / N i then
    (xMatrix (N i) (n i) ^ (r.1 % N i)) *ᵥ v ⟨r.1 / N i, h⟩ else 0) (by poly)
  have rows := (poly_coords_family dual vectors).matrix_of
  refine (rows.let_ (f := fun _ M => M.map Rat.num) (by poly)).congr fun i => ?_
  ext r l
  by_cases h : r.1 / N i < (B i).length / N i <;> simp [Frame.mat, coords, Common.coords, h, -mulVec_mulVec]

end

private theorem poly_invMod {M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hq : Poly Γ q) (hM : Poly Γ M) :
    Poly Γ fun i => ((M i).map (Int.cast : ℤ → ZMod (q i)))⁻¹ := by poly

derive_poly unary msisBd

theorem readable_msis (hN : PolyU Γ N) (hm : PolyU Γ m) (hb : Poly Γ bsq) :
    Readable Γ (I := fun i => MsisInst (N i) (d i) (m i) (q i)) (fun i _ => Fin (m i) → Fin (N i) → ℤ)
      (fun i _ => msisBd (N i) (m i) (bsq i)) fun _ _ => True := by poly [PolyDec.int, PolyDec.pi]

derive_poly unary triesOf given unary m, unary n

variable {B : ∀ i, List (QVec (N i * d i))} {k : Γ.ι → ℕ} {ι : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (ZMod (q i))}
  (hN : PolyU Γ N) (hd : PolyU Γ d) (hm : PolyU Γ m) (hq : Poly Γ q)
include hN hd hm hq

omit hm in
/-- The product with `ι` is formed once for each element. -/
private theorem poly_msisInst {a : ∀ i, Input (N i * d i) fun _ : Fin (m i) => q i} (hι : Poly Γ ι) (ha : Poly Γ a) :
    Poly Γ fun i => msisInst (ι i) (a i) := by
  have images : Poly Γ fun i l =>
      (fun r : Fin (k i) => if h' : r.1 < N i * d i then a i l ⟨r, h'⟩ else 0) ᵥ* ι i := by poly
  refine images.let_ (f := fun i c l (r : Fin (d i)) (j : Fin (N i)) =>
    if h : r * N i + j < k i then c l ⟨_, h⟩ else a i l ⟨r * N i + j, index_lt r j⟩) ?_
  clear images
  poly

omit hm hq in
theorem timed_frameText [∀ i, NeZero (p i)] {R : Γ.ι → ℕ} {bd : ∀ i, MsisInst (N i) (d i) (m i) (q i) → ℕ}
    (hp : Poly Γ p) (hR : PolyU Γ R) (hB : Poly Γ B) (dual : Poly Γ fun i => (gramL (B i))⁻¹ * rowsOf (B i)) :
    Brisk Γ (fun i => idealAns (N i * d i) (bd i)) fun i => frameText (m := m i) (q := q i) (p i) (R i) (B i) := by
  refine .tries hR (.bind (timed_pickInput (by poly) (by poly))
    (.step_let (poly_frameMat (by poly) hB.weaken dual.weaken hN.weaken .var) (.step _ (.ite' ?_ (by poly) .none))))
  simp only [Int.isCoprime_iff_gcd_eq_one]
  poly

omit hm in
private theorem timed_msisText [∀ i, NeZero (N i)] {a : ∀ i, Input (N i * d i) fun _ : Fin (m i) => q i} {bd}
    (hb : Poly Γ bsq) (hι : Poly Γ ι) (ha : Poly Γ a) (hbd : PBd Γ bd) :
    Brisk Γ (fun i => idealAns (N i * d i) fun _ => bd i) fun i => msisText (bsq i) (ι i) (a i) := by
  refine .step_share (poly_msisInst hN hd hq hι ha) fun inst => (timed_consult inst hbd.weaken).bind (.step _ ?_)
  exact .option_filter .var (poly_msisSol .var (by poly) (by poly) (by poly) (by poly) inst.weaken⁺)

omit hN in
private theorem timed_msisTrial [∀ i, NeZero (q i)] {a j : Γ.ι → ℕ} {ε : Γ.ι → ℝ} {P s : Γ.ι → ℚ} {bd}
    {B : ∀ i, List (QVec (2 ^ a i * d i))} (hN : PolyU Γ fun i => 2 ^ a i)
    (hs : Poly Γ bsq) (hδ : Poly Γ δ) (hb : Poly Γ b) (hη : Poly Γ η) (hbd : PBd Γ bd) (hj : PolyU Γ j)
    (hB : Prepared Γ (fun i => msisScheme (2 ^ a i) (2 ^ a i * d i) (m i) (q i)) B) (hs' : Poly Γ s) (hι : Poly Γ ι)
    (h : ∀ i, MsisNumbers (a i) (d i) (m i) (p i) (q i) √(bsq i) (δ i) (ε i) (b i) (P i) (η i))
    (le : ∀ i, 2 * b i * √(log (2 * (2 ^ a i * d i : ℕ) + 4) / π) ≤ q i) (pair : ∀ i, TrialPair (b i) (B i) (s i)) :
    Brisk Γ (fun i => askAns fun _ => bd i) fun i =>
      (msisScheme (2 ^ a i) (2 ^ a i * d i) (m i) (q i)).text (B i) (combRunText (msisText (bsq i) (ι i)) (B i))
        (δ i) (b i) (η i) 1 (s i) (j i) := by
  refine Scheme.timed_text (fun i => (h i).numbers (pair i)) (fun i _ => by simpa [msisScheme] using le i)
    (polyScheme_msis (by poly) hm hq) hj hB (timed_combRunText (by poly) (by poly) (hB.le Ctx.Le.refl.ext) .var ?_)
    hs' hb (fun _ => ⟨_, _, draws_combRunText fun _ => .step_bind (DrawBound.consult _)⟩) hbd.weaken hδ hη (.const 1)
  poly [timed_msisText]

omit hN in
/-- The trial for a pair `(B, s)` whose basis is prepared. -/
private theorem timed_mtrialAt [∀ i, NeZero (p i)] [∀ i, NeZero (q i)] {a : Γ.ι → ℕ} {ε : Γ.ι → ℝ} {P s : Γ.ι → ℚ}
    {bd} {B : ∀ i, List (QVec (2 ^ a i * d i))} (hp : Poly Γ p) (hN : PolyU Γ fun i => 2 ^ a i) (hs : Poly Γ bsq)
    (hδ : Poly Γ δ) (hb : Poly Γ b) (hη : Poly Γ η) (hbd : PBd Γ bd)
    (hB : Prepared Γ (fun i => msisScheme (2 ^ a i) (2 ^ a i * d i) (m i) (q i)) B) (hs' : Poly Γ s)
    (h : ∀ i, MsisNumbers (a i) (d i) (m i) (p i) (q i) √(bsq i) (δ i) (ε i) (b i) (P i) (η i))
    (le : ∀ i, 2 * b i * √(log (2 * (2 ^ a i * d i : ℕ) + 4) / π) ≤ q i) (pair : ∀ i, TrialPair (b i) (B i) (s i)) :
    Brisk Γ (fun i => askAns fun _ => bd i) fun i =>
      mtrialCoins (2 ^ a i) (d i) (m i) (p i) (q i) (bsq i) (δ i) (b i) (η i) (B i, s i) := by
  have hn := hN.un_mul hd
  have he := PolyEnum.fin hn
  refine .step_share (triesOf.polyU hδ hm hn) fun {Q₂} tries => ?_
  have χ : (Γ.ext _ Q₂).Le Γ (·.1) := Ctx.Le.refl.ext
  have draws := ((PolyU.toPoly tries).nat_mul ((hn.toPoly.nat_mul hn.toPoly).le χ)).nat_add
    ((((hm.toPoly.nat_mul hn.toPoly).nat_add ((Poly.const 2).nat_mul hm.toPoly)).nat_add (.const 2)).le χ)
  refine .step_share (coinP.polyU (hn.toPoly.le χ) (hm.toPoly.le χ)
    ((trialK.polyU hN hn hm hδ hb hη (.const 1)).toPoly.le χ) draws (hδ.le χ)) fun {Q₃} precision => ?_
  have ψ := χ.ext (P := Q₃)
  refine .bind (timed_withCoins (hn.le ψ) precision
    (brisk_coinAns (timed_frameText (hN.le ψ) (hd.le ψ) (hp.le ψ) tries.weaken (hB.basis.le ψ) (hB.dual.le ψ)))
    (fun x => (draws_frameText (pair _).indep).elim fun _ draws => draws.asks) (hbd.le ψ.ext))
    (.option_elim .var (.pure (((Poly.matrix_zero he he (.const (0 : ℚ))).le ψ).weaken.weakenSub.mk .none)) ?_)
  refine .step_share (poly_invMod (hq.le ψ.ext⁺) Poly.var.snd) fun iota => ?_
  exact timed_msisTrial (hd.le ψ.ext⁺) (hm.le ψ.ext⁺) (hq.le ψ.ext⁺) (hN.le ψ.ext⁺)
    (hs.le ψ.ext⁺) (hδ.le ψ.ext⁺) (hb.le ψ.ext⁺) (hη.le ψ.ext⁺) (hbd.le ψ.ext.ext.ext)
    precision.weaken⁺ (hB.le ψ.ext⁺) (hs'.le ψ.ext⁺) iota (fun _ => h _) (fun _ => le _) fun _ => pair _

omit hN in
/-- P02 Proposition A.4: the running time of the trial for Module-SIS, for every oracle. -/
theorem timed_mtrialCoins [∀ i, NeZero (p i)] [∀ i, NeZero (q i)] {a : Γ.ι → ℕ} {ε : Γ.ι → ℝ} {P : Γ.ι → ℚ} {bd}
    (hp : Poly Γ p) (hN : PolyU Γ fun i => 2 ^ a i) (hs : Poly Γ bsq) (hδ : Poly Γ δ) (hb : Poly Γ b) (hη : Poly Γ η)
    (hbd : PBd Γ bd)
    (h : ∀ i, MsisNumbers (a i) (d i) (m i) (p i) (q i) √(bsq i) (δ i) (ε i) (b i) (P i) (η i))
    (le : ∀ i, 2 * b i * √(log (2 * (2 ^ a i * d i : ℕ) + 4) / π) ≤ q i) :
    Brisk (Γ.query (fun i => trialSig (2 ^ a i * d i)) fun i x => TrialPair (b i) x.1 x.2 ∧
      IsMod (xMatrix (2 ^ a i) _) (latL x.1)) (fun x => askAns fun _ => bd x.1) fun x =>
      mtrialCoins (2 ^ a x.1) (d x.1) (m x.1) (p x.1) (q x.1) (bsq x.1) (δ x.1) (b x.1) (η x.1) x.2.1 := by
  let Δ := Γ.ext (fun i => List (QVec (2 ^ a i * d i)) × ℚ) fun i x => TrialPair (b i) x.1 x.2 ∧
    IsMod (xMatrix (2 ^ a i) _) (latL x.1)
  have hn := hN.un_mul hd
  refine Prepared.brisk (Γ := Δ) (S := fun x => msisScheme (2 ^ a x.1) (2 ^ a x.1 * d x.1) (m x.1) (q x.1)) hn.weaken
    (polyScheme_msis (N := (2 ^ a ·)) hn hm hq).q.weaken Poly.var.fst fun {Θ ψ} hψ hB => ?_
  have φ : Θ.Le Γ fun x => (ψ x).1 := hψ.trans Ctx.Le.refl.ext
  exact timed_mtrialAt (hd.le φ) (hm.le φ) (hq.le φ) (hp.le φ) (hN.le φ) (hs.le φ) (hδ.le φ) (hb.le φ) (hη.le φ)
    (hbd.le φ) hB (Poly.var.snd.le hψ) (fun _ => h _) (fun _ => le _) fun x => (ψ x).2.2.1

omit hN in
/-- The same for a single trial that is not given `p`. -/
theorem timed_withPrime [∀ i, NeZero (q i)] {a : Γ.ι → ℕ} {ε : Γ.ι → ℝ} {P : Γ.ι → ℚ} {bd}
    (hN : PolyU Γ fun i => 2 ^ a i) (hs : Poly Γ bsq) (hδ : Poly Γ δ) (hb : Poly Γ b) (hη : Poly Γ η) (hbd : PBd Γ bd)
    (h : ∀ i, MsisNumbers (a i) (d i) (m i) (primeOf (q i)) (q i) √(bsq i) (δ i) (ε i) (b i) (P i) (η i))
    (le : ∀ i, 2 * b i * √(log (2 * (2 ^ a i * d i : ℕ) + 4) / π) ≤ q i) :
    Brisk (Γ.query (fun i => trialSig (2 ^ a i * d i)) fun i x => TrialPair (b i) x.1 x.2 ∧
      IsMod (xMatrix (2 ^ a i) _) (latL x.1)) (fun x => askAns fun _ => bd x.1) fun x => withPrime (q x.1) fun p =>
      mtrialCoins (2 ^ a x.1) (d x.1) (m x.1) p (q x.1) (bsq x.1) (δ x.1) (b x.1) (η x.1) x.2.1 := by
  refine .step_share (poly_primeOf hq).weaken fun prime => ?_
  have φ := Ctx.Le.refl (Γ := Γ) |>.ext (P := fun i (x : List (QVec (2 ^ a i * d i)) × ℚ) => TrialPair (b i) x.1 x.2 ∧
    IsMod (xMatrix (2 ^ a i) _) (latL x.1))
  exact (timed_mtrialCoins (hd.le φ.ext) (hm.le φ.ext) (hq.le φ.ext) prime (hN.le φ.ext) (hs.le φ.ext) (hδ.le φ.ext)
    (hb.le φ.ext) (hη.le φ.ext) (hbd.le φ.ext) (fun _ => h _) fun _ => le _).le
      (Ctx.Le.refl.cut Poly.var.weaken fun x => x.1.2.2)

end QL.P02
