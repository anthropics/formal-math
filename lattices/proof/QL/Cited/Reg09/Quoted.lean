/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Lemmas.Reg09
public import QLStatement.Base.Lattice.LWE
public import QL.Close.Party.Oracle
public import QL.Cited.Reg09.Quantum.Programs
import QL.Algo.Lattice.LweDigits
import QL.Algo.Lattice.Data.Size
import QL.Lattice.Euclid.Short.Minima
import QL.Run.Party.Texts.Lines
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Smooth

/-! # Reg09: the results that are quoted on their own, in trusted notions -/

public section

namespace QL.Reg09

open Common Cryptography Process Real MeasureTheory
open Euclid (successiveMinimum smoothingParameter)

variable {n m q p k : ℕ}

/-- PAPER. [Reg09] Claim 2.2 (paper 2, Section 20; paper 3); the distance of the source is twice the statistical
distance. -/
theorem tv_torusNoise_le_of_le_two_mul {α β : ℝ} (hα : 0 < α) (le : α ≤ β) (le' : β ≤ 2 * α) :
    2 * (Lwe.torusNoise α).totalVariation (Lwe.torusNoise β) ≤ 9 * (β / α - 1) := by
  have reduced := (Measure.tv_map_le _ _ (f := ((↑) : ℝ → UnitAddCircle)) (by fun_prop)).trans
    (tv_realGaussian_le_of_le_two_mul hα le le')
  rw [Lwe.torusNoise, Lwe.torusNoise]
  linarith

/-- PAPER. [Reg09] Lemma 3.6, with `k` samples from `A_(s,Ψ_α)` that have `p ≥ 10` binary digits: the test says whether
`s = s'` (printed: `α < 1`). The value; the time of the test is `effT_verify`. -/
theorem verifyText_spec [NeZero q] [Cosines] {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (hp : 10 ≤ p) (s s' : Secret n q) :
    ((verifyText k s').party.call fun _ => (uniformLaw (Secret n q)).bind fun a =>
      (floorLaw (2 ^ p * α) (2 ^ p * ((a ⬝ᵥ s).val / q))).map fun b => (a, (b : ZMod (2 ^ p)))).prob
        {b | b ≠ decide (s = s')} ≤ exp (-k / 20000) :=
  verify_spec h0 h1 hp s s'

/-! ## Lemma 4.3 and Theorem 1.1 -/

section
variable {α : ℝ} (W : RandomFunction (Samples (ZMod q) (ZMod q) m n) fun _ => Secret n q)

/-- PAPER. [Reg09] Lemma 4.3 for `Ψ_α` (paper 2, Section 20; paper 3): an algorithm for samples that are rounded to
multiples of `1/q` is applied to samples with `p` binary digits by rounding the numbers `b_i`. -/
theorem pr_rounded_sub_le [NeZero q] (hα : 0 < α) (s : Secret n q) :
    ((lweSamplesAt (iid (psiBar q α) m) s).bind W).prob {some s} - m * (1 + 1 / α) * (2 * q / 2 ^ p) ≤
      ((lweTorusAt m q p α s).bind fun x => W (x.1, roundDigits q ∘ x.2)).prob {some s} := by
  have near := (PMF.tv_bind_left _ _ W).trans (tv_lweTorusAt_round_le (m := m) (p := p) s hα)
  rw [PMF.bind_map, PMF.tv_comm] at near
  exact sub_le_iff_le_add.2 ((PMF.pr_le_add_tv ..).trans (add_le_add_right near _))

/-- PAPER. [Reg09] Theorem 1.1 from Theorem 3.1, by Lemma 4.3: a solver for `LWE` with the errors `Ψ̄_α` meets the
hypotheses of Theorem 3.1 after rounding. -/
theorem Setting.of_rounded [NeZero q] {a : ℚ} (n_pos : 1 ≤ n) (α_pos : 0 < α) (lt : α < 1) (le : α ≤ a)
    (le_one : a ≤ 1) (large : 2 * √n < α * q)
    (finds : ∀ s, 2 / 3 + m * (a / α - 1) + m * (1 + 1 / α) * (2 * q / 2 ^ p) ≤
      ((lweSamplesAt (iid (psiBar q α) m) s).bind W).prob {some s}) :
    Setting (p := p) α a fun x => W (x.1, roundDigits q ∘ x.2) :=
  ⟨n_pos, α_pos, lt, le, le_one, large, fun s =>
    (le_sub_iff_add_le.2 (finds s)).trans (pr_rounded_sub_le W α_pos s)⟩

end

/-! ## Lemma 3.14 -/

/-- Below `λ₁/2` the closest point is unique. -/
theorem exists_closest {D : RatMatrix n n} {d : ℝ} (h : HasIndependentColumns D)
    (hd : d < successiveMinimum (latticeOf D) 1 / 2) :
    ∃ f : RatVector n → Coef n, ∀ y c, gap D y c ≤ d → f y = c := by
  classical
  refine ⟨fun y => if near : ∃ c, gap D y c ≤ d then near.choose else 0, fun y c hc => ?_⟩
  have near : ∃ c, gap D y c ≤ d := ⟨c, hc⟩
  have short : ‖toSpace (point D near.choose) - toSpace (point D c)‖ <
      successiveMinimum (latticeOf D) 1 :=
    calc _ ≤ gap D y near.choose + gap D y c := norm_sub_le_norm_sub_add_norm_sub _ (toSpace y) _ |>.trans_eq
          (by rw [norm_sub_rev]; rfl)
      _ < _ := by linarith [near.choose_spec]
  exact (dite_eq_left near).trans (point_injective h (toSpace_injective (sub_eq_zero.1
    (Euclid.eq_zero_of_norm_lt_lam (sub_mem (point_mem D _) (point_mem D c)) short))))

/-- The law `K` of the output, if the circuit answers as `𝒪`. -/
private def Decoded (x : Query n Unit) (𝒪 : RandomFunction (RatVector n) fun _ => Coef n) (K : PMF (Coef n)) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → √n / (√2 * √x.w) < successiveMinimum (latticeOf (dualB x.B)) 1 / 2 →
    (∀ t c, gap (dualB x.B) (x.target t) c ≤ √n / (√2 * √x.w) → 1 - δ ≤ (𝒪 (x.target t)).prob {some c}) →
    K.totalVariation (gauss x.B √x.w) ≤ √(2 * δ) + 11 / 2 ^ n + 1 / 2 ^ x.k

/-- An answer that is read is the answer that the step uses. -/
private theorem pr_answer_le {a o : ℕ} (β : HBox a o) (y : RatVector n) (c : Coef n) :
    (β.answer reading y).prob {some c} ≤
    ((β.law (padTo _ (bitsOf y))).map fun z => (reading (.ofFn z)).getD 0).prob {c} := by
  rw [HBox.answer]
  split_ifs
  · rw [PMF.pr_map, PMF.pr_map]
    exact PMF.pr_mono _ fun z (read : _ = _) => by simp [read]
  · exact le_trans (by simp [PMF.real]) (PMF.pr_nonneg ..)

private theorem decoded_of_isRun {x : Query n Unit} {a o : ℕ} (valid : x.Valid) (β : HBox a o) {K}
    (run : x.IsRun (fun y => (β.law (padTo _ (bitsOf y))).map fun z => (reading (.ofFn z)).getD 0) K) :
    Decoded x (β.answer reading) K := fun δ hδ promise solves => by
  classical
  obtain ⟨f, closest⟩ := exists_closest (isBasis_dualB valid.basis) promise
  let C (y : RatVector n) : PMF (Coef n) :=
    if x.Input y then (β.law (padTo _ (bitsOf y))).map fun z => (reading (.ofFn z)).getD 0 else .pure (f y)
  have step : IsStep (· = x) (fun _ => C) fun _ => K :=
    ⟨fun _ e => e ▸ valid, fun _ e => e ▸ ⟨_, fun y hy => by simp [C, hy], run⟩⟩
  have decodes : Decodes (dualB x.B) (√n / (√2 * √x.w)) δ C := fun y c near => by
    rw [PMF.pr_compl, sub_le_comm]
    unfold C
    split_ifs with input
    · obtain ⟨a, rfl⟩ := input
      rw [Query.residue_eq] at near ⊢
      exact (solves _ c near).trans (pr_answer_le ..)
    · simp [closest y c near, PMF.real, hδ]
  have radius : √n / (2 * √x.w) ≤ √n / (√2 * √x.w) := by
    have width : 0 < √x.w := sqrt_pos.2 (mod_cast valid.width)
    gcongr
    exact sqrt_le_self_iff.2 (.inr one_le_two)
  simpa using step.ex_tv_le (μ := .pure ()) (fun _ _ => rfl) promise radius (by simpa using decodes)

/-- [Reg09] Lemma 3.14 by a program. -/
theorem exists_samplesFromDecoder (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ s : MadeBoxAfter, SamplesFromDecoder 𝒢.Gate s.prog := by
  have := fits.kitted
  obtain ⟨cnot, _⟩ := Gates.Kitted.exists_cnot (G := 𝒢.Gate)
  let ι := Σ n, {x : Query n Unit // x.Valid}
  let x (i : ι) := (i.2.1.B, i.2.1.w, i.2.1.k)
  have input : Poly (told (fun i : ι => i.2.1.k) x) fun i => (UnaryNumber.mk i.2.1.k, x i) := .given
  have hκ : PolyU (told (fun i : ι => i.2.1.k) x) fun i => i.2.1.k := input.fst
  have head : Poly (told (fun i : ι => i.2.1.k) x) fun i => i.2.1.head :=
    poly_query input.snd.fst input.snd.snd.fst hκ .unit
  have steered : Steered (told (fun i : ι => i.2.1.k) x) (fun i => stepping i.2.1)
      (fun i _ _ β => Decoded i.2.1 (β.answer reading)) fun i => i.2.1.k + 1 := by
    refine ⟨fun {Δ _ φ a o} le ok ha ho => ?_⟩
    let _ := HMode.plain
    obtain ⟨T, fast, spec⟩ := exists_stepping (x := fun j => (φ j).2.1) ok (head.le le) (fun j => (φ j).2.2) ha ho
    refine ⟨_, T, .const 2, fast.mono (.const 9) (fun _ => le_rfl) fun _ => le_rfl, nofun,
      fun j => ⟨(spec j).follows, fun β => ?_⟩⟩
    obtain ⟨K, law, run⟩ := (spec j).law β
    exact ⟨K, K, decoded_of_isRun (φ j).2.2 β run, (PMF.tv_self _).trans_le (by positivity), law⟩
  have reads (i : ι) := reads_orc (G := 𝒢.Gate) (I := RatVector i.1) (O := Coef i.1)
  have given : Poly (.given x) x := .given
  obtain ⟨s, H⟩ := steered.exists_over_untold (G := 𝒢.Gate) hκ given.snd.snd
    (Claim := fun i b => Decoded i.2.1 b.orc)
    (fun i C wf σ _ spec => by rwa [(reads i).calls]) (fun i C wf _ spec => by rwa [(reads i).given])
    fun i D σ hσ _ _ same spec => by rwa [(reads i).device, ← same]
  refine ⟨s, s.untold, cnot, inferInstance, fun n κ B w hn hB hw => ?_⟩
  obtain ⟨follows, runs⟩ := H ⟨n, ⟨B, w, κ, ()⟩, hn, hB, hw⟩
  refine ⟨follows, fun b δ hδ promise solves => ?_⟩
  obtain ⟨K, decoded, near⟩ := runs b
  refine near _ fun ν close => ?_
  have total : ν.totalVariation (gauss B √w) ≤ √(2 * δ) + 11 / 2 ^ n + 2 / 2 ^ κ :=
    (PMF.tv_triangle ..).trans ((add_le_add close (decoded δ hδ promise solves)).trans_eq (by ring))
  rw [PMF.map_comp]
  exact nearGauss_of_tv hB (sqrt_pos.2 (mod_cast hw)) total

/-! ## Lemma 3.17 -/

section
variable {B : RatMatrix n n} {w : ℚ} {δ : ℝ}

private theorem call_putWidth (𝒪 : RandomFunction ℚ fun _ => RatVector n) (w : ℚ) :
    (putWidth w).party.call 𝒪 = (𝒪 w).map (·.getD 0) := by
  rw [putWidth, party_bind, call_bind, party_put, call_query]
  rfl

/-- A lattice vector of norm at most `√n √w` is read whole. -/
private theorem leafCount_point_le {a : Coef n} (short : ‖toSpace (point B a)‖ ≤ √n * √w) :
    leafCount (point B a) ≤ solBd n (B, w) := by
  have both : leafCount (B, w) = leafCount B + leafCount w := rfl
  have width : √w ≤ 2 ^ leafCount w := sqrt_le_iff.2
    ⟨by positivity, (le_two_pow_leafCount w).trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)⟩
  have rank : √n ≤ 2 ^ n := by logs
  refine (leafCount_le_vecBd_of_norm (g := n + leafCount w) (point_mem B a) (short.trans ?_)).trans
    (vecBd_le_solBd (by omega) (by omega))
  rw [pow_add]
  gcongr

/-- The answers as they are read: only vectors longer than `√n √w` may be lost (Lemma 2.5). -/
private theorem tv_read_le (h : HasIndependentColumns B) (hw : 0 < √w) {μ : PMF (Option (RatVector n))}
    (near : NearGaussian B 0 √w δ μ) :
    ((μ.map (clip (solBd n (B, w)))).map (·.getD 0)).totalVariation ((gauss B √w).map (point B)) ≤ δ + 1 / 4 ^ n := by
  let read (o : Option (RatVector n)) : RatVector n := (clip (solBd n (B, w)) o).getD 0
  have lost : ((gauss B √w).map fun a => read (some (point B a))).totalVariation ((gauss B √w).map (point B)) ≤
      1 / 4 ^ n :=
    (PMF.tv_map_map_le_pr _ fun a _ short => by
      simp [read, clip, Option.filter, leafCount_point_le (not_lt.1 short)]).trans (pr_gauss_tail h hw)
  rw [h.nearGauss_iff hw, cosetLaw_zero_eq h hw] at near
  have close := (PMF.tv_map_le _ _ read).trans near
  rw [PMF.map_comp, PMF.map_comp] at close
  rw [PMF.map_comp]
  exact (PMF.tv_triangle ..).trans (add_le_add close lost)

/-- The probability of success, by `givpVec_spec`. -/
private theorem le_wins_putWidth {φ : ∀ {d}, Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ} {ε : ℝ}
    (h : HasIndependentColumns B)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (hφ : √2 * smoothingParameter ε (latticeOf B) ≤ φ (latticeOf B))
    {𝒪 : RandomFunction ℚ fun _ => RatVector n}
    (samples : ∀ w : ℚ, φ (latticeOf B) < √w → NearGaussian B 0 √w δ (𝒪 w)) :
    1 - givpErr n (δ + 1 / 4 ^ n) ≤ (GIVP n (2 * √n) φ).wins B
      ((party (some <$> (givpVecText B).answered (S := functionInterface ℚ (RatVector n)) putWidth)).call
        (𝒪.clip fun w => solBd n (B, w))) := by
  have nonneg : 0 ≤ φ (latticeOf B) := le_trans (mul_nonneg (sqrt_nonneg _) (Euclid.eta_nonneg ..)) hφ
  let read (w : ℚ) := (𝒪.clip (fun w => solBd n (B, w)) w).map (·.getD 0)
  have close w u (wide : φ (latticeOf B) < √(w : ℚ)) :
      (((read w).map (·, u)).map (Prod.fst (β := Unit))).totalVariation ((gauss B √w).map (point B)) ≤
        δ + 1 / 4 ^ n := by
    rw [PMF.map_comp]
    exact (congrArg (PMF.totalVariation · _) (PMF.map_id _)).trans_le
      (tv_read_le h (nonneg.trans_lt wide) (samples w wide))
  have rare : ((givpVecText B).party.call read).prob {v | ¬(GIVP n (2 * √n) φ).IsSolution B v} ≤
      givpErr n (δ + 1 / 4 ^ n) := by
    rw [call_eq_run, PMF.pr_map]
    exact givpVec_spec h hε hε' hφ close ()
  have law : (party (some <$> (givpVecText B).answered (S := functionInterface ℚ (RatVector n)) putWidth)).call
      (𝒪.clip fun w => solBd n (B, w)) = ((givpVecText B).party.call read).map some := by
    simp only [map_eq, party_bind, call_bind, party_answered, call_subst, call_putWidth]
    rfl
  rw [law]
  exact (Search.le_wins (PMF.tv_self _).le rare).trans_eq' (by rw [add_zero])

end

/-- The running time, for answers up to the size `solBd`, read with one inverse of the basis. -/
private theorem effT_putWidth {Γ : Ctx} [Γ.Metered] {n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B)
    (h : ∀ i, HasIndependentColumns (B i)) : EffT Γ (S := fun i => askSig ℚ fun _ => RatVector (n i)) (fun _ => true)
      (fun i => shortAns fun w => solBd (n i) (B i, w))
      fun i => (givpVecText (B i)).answered (S := functionInterface ℚ (RatVector (n i))) putWidth := by
  have rank := hB.enum_of_matrix
  have inverse := hB.matrix_inv
  have answers {ok} := small_short (Γ := Γ) (I := fun _ => ℚ) (O := fun i _ => RatVector (n i))
    (bd := fun i w => solBd (n i) (B i, w)) (P := ok) (polyU_solBd rank.un.weaken (hB.weaken.mk .var))
  let G i (w : ℚ) (z : Coef (n i)) :=
    ∃ o, shortAns (O := fun _ => RatVector (n i)) (fun w => solBd (n i) (B i, w)) w o ∧ z = coefOf (B i) (o.getD 0)
  have reduction := effT_givp (ex := fun _ => true) (G := G) hB h
    (answers.image (poly_coefOf hB.weaken⁺ inverse.weaken⁺ (by poly)))
  simp only [givpVecText, putWidth, answered_answered, answered_bind, answered_put (S := functionInterface ℚ _),
    answered_ret, bind_assoc', ret_bind]
  refine reduction.answered (fun _ _ => True) (fun _ _ _ => trivial) (fun i w _ z o => ?_)
    (.bind (.put (by exact Poly.var) answers) (.ret (poly_coefOf hB.weaken⁺ inverse.weaken⁺ (by poly))))
  obtain ⟨v, answer, rfl⟩ := out_bind.1 o
  exact ⟨v, out_put.1 answer, rfl⟩

/-- [Reg09] Lemma 3.17 by a program. -/
theorem exists_independentFromSamples : ∃ᵈ s : Made, IndependentFromSamples s.oalg := by
  let ι := Σ n, {B : RatMatrix n n // HasIndependentColumns B}
  have input : Poly (told (fun _ : ι => 0) fun i => i.2.1) fun i => (UnaryNumber.mk 0, i.2.1) := .given
  have hB : Poly (told (fun _ : ι => 0) fun i => i.2.1) fun i => i.2.1 := input.snd
  have rank := hB.enum_of_matrix
  have size {ok} : PolyU ((told (fun _ : ι => 0) fun i => i.2.1).ext (fun _ => ℚ) ok) fun p =>
      solBd p.1.1 (p.1.2.1, p.2.1) := polyU_solBd rank.un.weaken (hB.weaken.mk .var)
  obtain ⟨s, -, hs⟩ := EffT.exists_oalg_some (I := fun _ => ℚ) (O := fun (i : ι) _ => RatVector i.1)
    (bd := fun i w => solBd i.1 (i.2.1, w)) (L := fun _ => 0) (effT_putWidth hB (·.2.2)) size
    ((PolyDec.pi rank.weaken.weaken .rat).app .var) (.un_const 0)
  refine ⟨s, fun n B h => ⟨(hs ⟨n, B, h⟩).enacts, fun φ ε δ hε hε' hφ 𝒪 samples => ?_⟩⟩
  refine (hs ⟨n, B, h⟩).runs 𝒪 ⊤ ⊤ (fun _ _ => trivial) nofun _ fun μ _ exact => ?_
  rw [PMF.eq_of_tv_le_zero exact]
  exact le_wins_putWidth h hε hε' hφ samples

end QL.Reg09
