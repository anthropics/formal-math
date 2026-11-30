/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Party.Untold
public import QL.Cited.MP12.Search
public import QLStatement.Cited.Lemmas.MP12
import QL.Cited.Reg09.Quantum.Texts
import QL.Algo.Draw.Laws
import QL.Data.Real.Closure
import QL.Algo.Lattice.LweDigits
import QL.Cited.Reg09.Eff.LWE
import QL.Algo.Problems.NonAdaptive
import QL.Prob.Test.Planted
import QL.Gauss.Int.Mass
public import QL.Crypto.Game
import QL.Prob.Test.Solvers

/-! # MP12, Theorem 3.1 for Gaussian errors: the solver and its running time -/

public section

namespace QL

open Common Cryptography Process Reg09 Real MeasureTheory Filter
open PRS17 (distSig)

namespace MP12

/-! ## The solver -/

/-- The smoothing lemma: a Gaussian of width at least `B ω` is close to uniform modulo `B`. -/
private theorem tv_floorLaw_mod_le {B : ℕ} [NeZero B] {s ω : ℝ} (hω : 1 ≤ ω) (h : B * ω ≤ s) :
    ((floorLaw s 0).map (Int.cast : ℤ → ZMod B)).totalVariation (uniformLaw _) ≤ 2 * exp (-π * ω ^ 2) := by
  have modulus : (0 : ℝ) < B := Nat.cast_pos.2 (NeZero.pos B)
  have wide : ω ≤ s / B := (le_div_iff₀' modulus).2 h
  have cells : ((floorLaw s 0).map (Int.cast : ℤ → ZMod B)).toMeasure = (Lwe.torusNoise (s / B)).map (cell B 0) := by
    conv_lhs => rw [← mul_div_cancel₀ s modulus.ne']
    rw [← PMF.toMeasure_map _ _ (by fun_prop), toMeasure_floorLaw_mul, Lwe.torusNoise,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    exact congrArg (Measure.map · _) (funext fun e => by simp [cell_coe])
  rw [← PMF.tv_toMeasure, cells, ← volume_map_cell B 0]
  calc _ ≤ (Lwe.torusNoise (s / B)).totalVariation volume := Measure.tv_map_le _ _ (by fun_prop)
    _ ≤ 2.01 * exp (-π * (s / B) ^ 2) / 2 := tv_torusNoise_le (by linarith) (intMass_inv_sub_one_le (hω.trans wide))
    _ ≤ 2.01 * exp (-π * ω ^ 2) / 2 := by simp only [neg_mul]; gcongr
    _ ≤ 2 * exp (-π * ω ^ 2) := by linarith [exp_pos (-π * ω ^ 2)]

section
variable {n m e p P N κ a : ℕ} {α α' ω : ℝ} (h : Setting α α' ω m e N)
include h

/-- If `α' ≥ ω/2^j`, then `A^j` is close to uniform; `j = e - a`. -/
private theorem Setting.smooth (le : a ≤ e) (hp : e ≤ p) (wide : ω * 2 ^ a / 2 ^ e ≤ α') :
    m * (level (2 ^ e) ((floorLaw (2 ^ p * α') 0).map (Int.cast : ℤ → ZMod (2 ^ p))) a).totalVariation (uniformLaw _) ≤
      1 / (8 * N) := by
  have : Fact (2 ^ e ∣ 2 ^ p) := ⟨pow_dvd_pow 2 hp⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
  have pos : (0 : ℝ) < N := mod_cast h.gap
  have width : (2 ^ (a + d) : ℕ) * ω ≤ 2 ^ (e + d) * α' :=
    calc ((2 ^ (a + d) : ℕ) * ω : ℝ) = 2 ^ (e + d) * (ω * 2 ^ a / 2 ^ e) := by push_cast; field
      _ ≤ _ := by gcongr
  have close :=
    (tv_level_le_mod (q := 2 ^ e) (a := a) (by rw [Nat.pow_div hp two_pos, Nat.add_sub_cancel_left, pow_add])
    (pow_dvd_pow 2 (by omega)) _).trans (tv_floorLaw_mod_le h.slack width)
  rw [le_div_iff₀' (by positivity)]
  calc _ ≤ 8 * N * (m * (2 * exp (-π * ω ^ 2))) := by gcongr
    _ = 16 * N * m * exp (-π * ω ^ 2) := by ring
    _ ≤ 1 := h.tail

/-- If `α' < ω/2^(j-1)`, then the multiples of `2^(a+1)/q` are more than `α ω` apart, and the noise is
rarely above `α ω/2`; `j = e - a`. -/
private theorem Setting.short (hP : e ≤ P) (narrow : α' < ω * 2 ^ (a + 1) / 2 ^ e) : (floorLaw (2 ^ P * α) 0).prob
    {z | ¬(-2 ^ (P + a) ≤ z * 2 ^ e ∧ z * 2 ^ e < 2 ^ (P + a))} ≤ 2 * exp (-π * (ω / 2) ^ 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hP
  have rate := h.rate
  have slack := one_pos.trans_le h.slack
  have apart : α * ω < 2 ^ (a + 1) / 2 ^ e :=
    lt_of_mul_lt_mul_left (a := ω) (by linarith [h.noise, mul_div_assoc ω (2 ^ (a + 1)) (2 ^ e)]) slack.le
  have bound : ω / 2 * (2 ^ (e + d) * α) ≤ 2 ^ (d + a) :=
    calc _ = 2 ^ (e + d) / 2 * (α * ω) := by ring
      _ ≤ 2 ^ (e + d) / 2 * (2 ^ (a + 1) / 2 ^ e) := by gcongr
      _ = _ := by field
  rw [pr_floorLaw]
  refine le_trans (measureReal_mono ?_) (realGaussian_abs_tail (t := ω / 2) (by positivity) (by positivity))
  refine fun x wrong => by_contra fun large => wrong ?_
  obtain ⟨lower, upper⟩ := abs_lt.1 ((not_le.1 large).trans_le bound)
  rw [zero_add, show (2 : ℤ) ^ (e + d + a) = 2 ^ (d + a) * 2 ^ e by ring, ← neg_mul]
  constructor <;> gcongr
  exacts [Int.le_floor.2 (by exact_mod_cast lower.le), Int.floor_lt.2 (by exact_mod_cast upper)]

/-- MP12 Theorem 3.1, the success probability of `solver`. -/
theorem Setting.solves {γ : ℚ} {W : Samples (ZMod (2 ^ e)) (ZMod (2 ^ p)) m n → PMF Bool} (hγ : 0 < γ) (hp : e ≤ p)
    (hP : p ≤ P) (raised : α' = √(α ^ 2 + γ))
    (advantage : (e + 1) / N ≤ testAdvantage W (lweTorus n m (2 ^ e) p α') (uniformLaw _))
    (secret) : 1 - failure γ ω n m e P N κ ≤
      ((lweTorusAt _ (2 ^ e) P α secret).bind fun x => (solver γ N κ x).party.call W).prob {some secret} := by
  have : Fact (2 ^ e ∣ 2 ^ p) := ⟨pow_dvd_pow 2 hp⟩
  have : Fact (2 ^ e ∣ 2 ^ P) := ⟨pow_dvd_pow 2 (hp.trans hP)⟩
  have pos : (0 : ℝ) < N := mod_cast h.gap
  have noisy (s : Secret n (2 ^ e)) := tv_addNoise_le hP hγ α s
  simp only [← raised, sample_eq_row] at noisy
  have random : lweTorus n m (2 ^ e) p α' = random n m (2 ^ e) ((floorLaw (2 ^ p * α') 0).map Int.cast) := by
    simp only [lweTorus, random, ← sample_eq_row, pack_samples]
  have found := search_spec (κ := κ) h.gap (hp.trans hP) (by positivity) (random ▸ advantage) noisy
    ((h.smooth e.zero_le hp (by simpa using h.wide)).trans_lt (by gcongr; linarith))
    fun a lt far => h.short (hp.trans hP) (not_le.1 fun wide => far.not_ge (h.smooth lt hp wide))
  simp only [solver, party_bind, party_fed, party_ret]
  refine Finds.le_pr_given (S := distSig n m (2 ^ e) p) (fun s => ?_) costs_search secret
  rw [sample_eq_row]
  refine (found s).trans ?_
  have tests : residueErr n e N κ ≤ (n + 1) * (e + 1) * (64 * N * κ + 2) * exp (-κ) :=
    calc residueErr n e N κ = ((e + 1) * 2 + n * e * (64 * N * κ + 2)) * exp (-κ) := by
          rw [residueErr, worstErr]
          push_cast
          ring
      _ ≤ ((e + 1) * (64 * N * κ + 2) + n * (e + 1) * (64 * N * κ + 2)) * exp (-κ) := by gcongr <;> num
      _ = _ := by ring
  have first : (lowSamples n m e N κ : ℝ) ≤ solverSamples n m e N κ := mod_cast Nat.le_add_right ..
  have last : (n + κ : ℕ) ≤ (solverSamples n m e N κ : ℝ) := mod_cast Nat.le_add_left ..
  grw [failure, tests, first, last]
  exact le_of_eq (by ring)

end

theorem overwhelming : Overwhelming := fun γ ω n m e P N hn hm he hN hω digits => by
  have tail : Crypto.Negligible fun l => exp (-π * ω l ^ 2) := by asymp
  have half : Crypto.Negligible fun l => exp (-π * (ω l / 2) ^ 2) := by asymp
  have cut : Crypto.Negligible fun l => 1 / (2 ^ P l * √(γ l)) := by
    refine Crypto.Negligible.inv_two_pow.of_eventually_le (digits.mono fun l enough => ?_)
    rw [abs_of_nonneg (by positivity)]
    gcongr
  refine ⟨by negl [failure, solverSamples, lowSamples], ?_⟩
  filter_upwards [(tail.growth_mul (p := fun l => (16 * N l * m l : ℕ)) (by negl)).eventually_lt_const one_pos]
    with l small
  exact_mod_cast (le_abs_self _).trans small.le

/-! ## The running time -/

section
variable {Γ : Ctx} {n m q e p P N κ M a : Γ.ι → ℕ}

private derive_poly measure as EffT given (h : EffT Γ ex ans t)
private derive_poly frac shift apart nearestMultiple

section
variable [∀ i, NeZero (q i)] (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hp : PolyU Γ p)

/-- All answers of the oracle and all samples are allowed. -/
private abbrev anything (n m q p P : ℕ) : AllowedAnswers (distSig n m q p ⊞ sampleSig n q P) :=
  AllowedAnswers.add (S := distSig n m q p) (S' := sampleSig n q P) ⊤ ⊤

include hn hq in
@[poly]
private theorem effT_transformed [Γ.Metered] {β : Γ.ι → Type} [∀ i, Enc (β i)] {P' : Γ.ι → ℕ} {line}
    {t : ∀ i, Text (distSig (n i) (m i) (q i) (p i) ⊞ sampleSig (n i) (q i) (P' i)) (β i)}
    {f : ∀ i, Sample (n i) (q i) (P i) → PMF (Sample (n i) (q i) (P' i))} (hP : PolyU Γ P)
    (h : EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (P' i)) t)
    (hf : Eff (Γ.all fun i => Sample (n i) (q i) (P i)) (fun _ => false) fun x => f x.1 x.2.1) :
    EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (P i)) fun i => (t i).transformed line (f i) :=
  .transformed (by size) (small_sample hn hq hP) hf h

include hn hm hq hp

@[poly]
private theorem effT_shifted {t : ∀ i, Secret (n i) (q i)} (ht : Poly Γ t) :
    EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (p i)) fun i => shifted (t i) := by
  poly [shifted]

variable [Γ.Metered]

@[poly]
private theorem effT_blurred {t : ∀ i, Secret (n i) (q i)} (ht : Poly Γ t) (ha : PolyU Γ a) :
    EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (p i)) fun i =>
      (shifted (t i)).transformed [2012, 3, 1, 6] (blur (2 ^ a i)) :=
  effT_transformed hn hq hp (effT_shifted hn hm hq hp ht) (by poly [blur, spread])

private theorem effT_findLevel (he : PolyU Γ e) (hN : PolyU Γ N) (hκ : PolyU Γ κ) :
    EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (p i)) fun i =>
      findLevel (e i) (N i) (κ i) := by
  poly [findLevel, onLevel]

private theorem effT_test (ha : PolyU Γ a) (hN : PolyU Γ N) (hκ : PolyU Γ κ) :
    EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (p i)) fun i => test (a i) (N i) (κ i) := by
  poly [test, trial]

private theorem effT_low (ha : PolyU Γ a) (hN : PolyU Γ N) (hκ : PolyU Γ κ) :
    EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (p i)) fun i => low (a i) (N i) (κ i) := by
  have tested := effT_test hn hm hq hp ha hN hκ
  refine effT_transformed hn hq hp (.bind (.mapM (by poly) ?_) (by poly)) (by poly [blur, spread])
  refine .iter' (fun p k _ => True) (by poly) (by poly) (fun _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (by size) ?_
  exact .bind (.mapM (by poly) (effT_transformed hn.weaken⁺ hq.weaken⁺ hp.weaken⁺ tested.weaken⁺ (by poly [twist])))
    (by poly)

private theorem effT_residue (he : PolyU Γ e) (hN : PolyU Γ N) (hκ : PolyU Γ κ) :
    EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (p i)) fun i => residue (e i) (N i) (κ i) := by
  let Δ := Γ.ext (fun _ => ℕ) fun i =>
    (findLevel (e i) (N i) (κ i)).CanReturn ((anything (n i) (m i) (q i) (p i) (p i)).add ⊤)
  have ha : PolyU Δ fun x => x.2.1 := .of_le .var he.weaken fun x => le_of_out_findLevel x.2.2
  exact (effT_findLevel hn hm hq hp he hN hκ).bind
    (.bind (effT_low (Γ := Δ) hn.weaken hm.weaken hq.weaken hp.weaken ha (by poly) hκ.weaken) (by poly))

omit hm hp [Γ.Metered] in
private theorem effT_rest {v : ∀ i, Secret (n i) (q i)} (hP : PolyU Γ P) (hM : PolyU Γ M) (ha : PolyU Γ a)
    (hv : Poly Γ v) : EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (P i)) fun i =>
      rest (M i) (a i) (v i) := by poly [rest]

private theorem effT_search {γ : Γ.ι → ℚ} (hP : PolyU Γ P) (hγ : Poly Γ γ) (he : PolyU Γ e) (hN : PolyU Γ N)
    (hκ : PolyU Γ κ) : EffT Γ (fun _ => false) (fun i => anything (n i) (m i) (q i) (p i) (P i)) fun i =>
      search (γ i) (e i) (N i) (κ i) := by
  refine (effT_transformed hn hq hP (effT_residue hn hm hq hp he hN hκ) (by poly [addNoise])).bind
    (effT_rest hn.weaken hq.weaken hP.weaken (by poly) (.of_le Poly.var.fst he.weaken fun x => ?_) Poly.var.snd)
  exact le_of_out_residue x.2.2

end

theorem polyU_solverSamples (hn : PolyU Γ n) (hm : PolyU Γ m) (he : PolyU Γ e) (hN : PolyU Γ N) (hκ : PolyU Γ κ) :
    PolyU Γ fun i => solverSamples (n i) (m i) (e i) (N i) (κ i) := by
  poly [solverSamples, lowSamples]

/-- MP12 Theorem 3.1, the running time. -/
theorem effT_solver [Γ.Metered] {γ : Γ.ι → ℚ}
    {x : ∀ i, Samples (ZMod (2 ^ e i)) (ZMod (2 ^ P i)) (solverSamples (n i) (m i) (e i) (N i) (κ i)) (n i)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (he : PolyU Γ e) (hp : PolyU Γ p) (hP : PolyU Γ P) (hN : PolyU Γ N)
    (hκ : PolyU Γ κ) (hγ : Poly Γ γ) (hx : Poly Γ x) :
    EffT Γ (S := fun i => distSig (n i) (m i) (2 ^ e i) (p i)) (fun _ => false) (fun _ => ⊤) fun i =>
      solver (γ i) (N i) (κ i) (x i) := by
  have hq : Poly Γ fun i => 2 ^ e i := (Poly.const 2).nat_pow he
  have count := polyU_solverSamples hn hm he hN hκ
  exact .bind (.fed (by poly [rows]) ((Poly.pi_zero (.fin hn) (by poly)).mk (by poly)) (by size)
    ((effT_search hn hm hq hp hP hγ he hN hκ).anti (by rintro _ ((_ | _) | _) _ - <;> trivial))) (by poly)

end

/-! ## The program -/

/-- The numbers that the program is given. -/
private structure Par : Type where
  (n m e p P N κ : ℕ)
  γ : ℚ

/-- [MP12] Theorem 3.1 for `q = 2^e`. -/
theorem exists_searchToDecision : ∃ᵈ s : MadeAfter, SearchToDecision s.oalg := by
  let ι := Σ y : Par, Samples (ZMod (2 ^ y.e)) (ZMod (2 ^ y.P)) (solverSamples y.n y.m y.e y.N y.κ) y.n
  let u (i : ι) := i.1.n + i.1.m + i.1.e + i.1.p + i.1.P + i.1.N + i.1.κ
  let x (i : ι) := ((i.1.n, i.1.m, i.1.e, i.1.p, i.1.P, i.1.N, i.1.κ, i.1.γ), i.2)
  have input : Poly (told u x) fun i => (UnaryNumber.mk (u i), x i) := .given
  have numbers := input.snd.fst
  have rest := numbers.snd.snd.snd.snd
  have count (f : Par → ℕ) (hf : Poly (told u x) fun i => f i.1) (le : ∀ i, f i.1 ≤ u i := by intro; unfold u; omega) :
      PolyU (told u x) fun i => f i.1 := .of_le hf input.fst le
  have hκ := count Par.κ rest.snd.snd.fst
  have time := (effT_solver (count Par.n numbers.fst) (count Par.m numbers.snd.fst) (count Par.e numbers.snd.snd.fst)
    (count Par.p numbers.snd.snd.snd.fst) (count Par.P rest.fst) (count Par.N rest.snd.fst) hκ rest.snd.snd.snd
    input.snd.snd).answered (h := fun _ => putTest) (ans' := fun _ => ⊤)
    (fun _ _ => True) (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) effT_putTest
  obtain ⟨s, -, hs⟩ := EffT.exists_oalg (O := fun _ _ => Bool) (bd := fun _ _ => 4)
    (time.anti (by rintro _ (_ | _) _ - <;> trivial)) (.un_const 4) (PolyDec.bool.app .var) hκ
  have data := (Poly.given (x := x)).fst
  have last := data.snd.snd.snd.snd
  obtain ⟨g, finds⟩ := exists_ticker_given (u := u) (x := x) ((((((data.fst.nat_add data.snd.fst).nat_add
    data.snd.snd.fst).nat_add data.snd.snd.snd.fst).nat_add last.fst).nat_add last.snd.fst).nat_add last.snd.snd.fst)
  refine ⟨(g, s), rfl, overwhelming, fun n m e p P N κ γ => ?_⟩
  have run y := (hs ⟨⟨n, m, e, p, P, N, κ, γ⟩, y⟩).after (finds ⟨⟨n, m, e, p, P, N, κ, γ⟩, y⟩)
  refine ⟨fun y => (run y).enacts, fun 𝒪 => ⟨fun y => ?_, fun α ω hγ hp hP setting advantage W near secret => ?_⟩⟩
  · refine (run y).runs 𝒪 ⊤ ⊤ (fun _ _ => trivial) nofun _ fun μ _ near => ?_
    rwa [𝒪.clip_bool fun _ => show 2 ≤ 4 by norm_num] at near
  · have solves :=
      setting.solves (κ := κ) (W := 𝒪.test) hγ hp hP rfl (by rwa
        [testAdvantage, Cryptography.signedAdvantage, 𝒪.acc_test, 𝒪.acc_test]) secret
    simp only [party_answered, call_subst, call_putTest] at near
    exact sub_le_iff_le_add.2 (solves.trans ((PMF.pr_le_add_tv _ _ _).trans
      (add_le_add le_rfl (PMF.tv_bind_le_of_forall fun y _ => (PMF.tv_comm ..).trans_le (near y)))))

end MP12

end QL
