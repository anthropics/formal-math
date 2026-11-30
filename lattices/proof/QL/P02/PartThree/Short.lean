/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartThree.Problem
import QL.P02.Cut.Text
import QL.Text.Alg.Law.Chance
public import QL.P02.Iterate.Coins
import QL.Quantum.Texts.Close.Bounds
import QL.P02.QKit
public import QL.P02.PartThree.Input
import QL.P02.PartThree.Classical
import QL.Num.Logs.Basic

/-! # Paper 2: Proposition 22.2, and Proposition B.2 for Propositions 22.2 and 23.1, on the trusted machine

The hypothesis `kit.Fits 𝒢` says that the kit describes the set of gates `𝒢`.
`Rounding.Fast` says that the choices of Appendix B.2 are allowed and are computed in polynomial time. -/

public section

namespace QL.P02

open Common End Real

variable {n r : ℕ} {I : Lwe} {B : RatMatrix n r} {ε ε₁ ϱ : ℚ} {G : Type} [Gates G]

/-- The input of the algorithm of Proposition 22.2. -/
noncomputable abbrev shortJob (I : Lwe) (B : RatMatrix n r) (ε ε₁ ϱ : ℚ) : Job n :=
  Par.job ⟨I.k, I.m, I.q, I.p, I.α, I.δ, ε, ε₁⟩ (cols B) ϱ

private theorem gsNorm_cols (B : RatMatrix n r) :
    maxGramSchmidtNorm (fam (cols B)) = maxGramSchmidtNorm fun j => toSpace (B.col j) :=
  (congrArg maxGramSchmidtNorm (fam_ofFn _)).trans (Euclid.maxGramSchmidtNorm_comp_cast ..)

private theorem ok_shortJob (h : ShortNumbers I n r B ε ε₁ ϱ) : (shortJob I B ε ε₁ ϱ).Ok :=
  have nums : Nums n I.m I.q I.α I.δ ε ε₁ := ⟨h.m_pos, h.two_le, h.q_ge, mod_cast h.α_mem.1, mod_cast h.α_mem.2,
    mod_cast h.δ_mem.1, mod_cast h.δ_mem.2, h.rate, mod_cast h.ε_mem.1, h.ε_mem.2, mod_cast h.ε₁_mem.1,
    mod_cast h.ε₁_mem.2⟩
  ⟨nums, List.length_pos_iff.1 (h.rank.1.trans_eq List.length_ofFn.symm), indep_cols.2 h.basis,
    List.length_ofFn.trans_le h.rank.2, h.ϱ_pos, le_rfl⟩

private theorem le_inv (h : ShortNumbers I n r B ε ε₁ ϱ) : n ≤ ⌈1 / ε⌉₊ ∧ I.m ≤ ⌈1 / ε⌉₊ := by
  obtain ⟨n_le, m_le, -⟩ := (ok_shortJob h).toNums.numbers_le_inv
  have ceil : (ε : ℝ)⁻¹ ≤ ⌈1 / ε⌉₊ := by rw [one_div]; exact_mod_cast Nat.le_ceil ε⁻¹
  exact ⟨mod_cast n_le.trans ceil, mod_cast m_le.trans ceil⟩

/-- The answer in the form of the trusted statement. -/
@[expose] def shortOut (r : ℕ) (o : Answer n) : Option ((Fin r → QVec n) ⊕ QVec n) :=
  o.map (Sum.map (fun U i => U.getD i 0) id)

private theorem allowed_of_right [Rounding] (hB : Common.HasIndependentColumns B) {o : Answer n}
    (h : (shortJob I B ε ε₁ ϱ).iter.Right o) :
    ∃ y ∈ shortOut r o, ShortAllowed I B ε ϱ y := by
  match o, h with
  | some (.inl U), ⟨full, le⟩ =>
    obtain ⟨vectors, mem⟩ := IsFull.getD hB full
    exact ⟨_, rfl, vectors, fun i => le _ (mem i)⟩
  | some (.inr a), ⟨h₀, mem, orth⟩ =>
    refine ⟨_, rfl, h₀, ?_, fun w hw => orth w ?_⟩
    · rw [lat_eq_latL]; exact (sp_latL (cols B)).ge mem
    · rwa [lat_eq_latL] at hw

section
variable [Rounding] {T μ} (runs : (shortJob I B ε ε₁ ϱ).Runs T μ) (h : ShortNumbers I n r B ε ε₁ ϱ)
include runs h

private theorem wrong_le (hT : I.Distinguishes T) :
    (μ.map (shortOut r)).prob {o | ¬∃ y ∈ o, ShortAllowed I B ε ϱ y} ≤ 3 / 4 * ε₁ :=
  (PMF.pr_map ..).trans_le ((PMF.pr_mono _ fun _ => mt (allowed_of_right h.basis)).trans (runs.alg hT))

private theorem vectors_le {C : Common.QuantumCircuit G} (rough : Rough largeC I B ε ϱ C) :
    (μ.map (shortOut r)).prob {o | ∃ v, o = some (.inl v)} ≤ 3 / 4 * 8⁻¹ ^ n := by
  have e₀ : (0 : ℝ) < ε := mod_cast h.ε_mem.1
  have sound := runs.sound (by simpa only [Iter.bits, gsNorm_cols, re_rat] using rough.large) ε (by linarith)
    (lat_eq_latL B ▸ rough.rough)
  refine (PMF.pr_map ..).trans_le ((PMF.pr_mono _ ?_).trans sound)
  rintro (_ | U | _) ⟨v, e⟩
  · cases e
  · exact ⟨U, rfl⟩
  · cases e

end

/-- The number of binary digits to which the law of the output is kept if the machine executes the circuit. -/
@[expose] def shortDigits (n : ℕ) (ε₁ : ℚ) : ℕ := leafCount ε₁ + 3 * n + 2

private theorem error_shortDigits_le (pos : 0 < ε₁) :
    (2⁻¹ : ℝ) ^ shortDigits n ε₁ ≤ ε₁ / 4 ∧ (2⁻¹ : ℝ) ^ shortDigits n ε₁ ≤ 8⁻¹ ^ n / 4 := by
  have le_error : (2⁻¹ : ℝ) ^ leafCount ε₁ ≤ ε₁ := (inv_pow ..).trans_le (inv_two_pow_le_of_leafCount pos le_rfl)
  logs [shortDigits]

variable (G)

/-- An instance of Proposition 22.2, with the circuit. -/
private structure InstShort : Type where
  (n r : ℕ)
  I : Lwe
  B : RatMatrix n r
  (ε ε₁ ϱ : ℚ)
  C : Common.QuantumCircuit G
  num : ShortNumbers I n r B ε ε₁ ϱ
  reads : I.Reads C

/-- P02 Proposition 22.2 on the machine: (a), (b). -/
theorem exists_shortOrOrthogonal [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ s : MadeBoxAfter, ShortOrOrthogonal 𝒢.Gate s.prog largeC := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let G := 𝒢.Gate
  let Γ := boxCtx (fun z : InstShort G => ⌈1 / z.ε⌉₊) (fun z => (z.I, z.ε, z.ε₁, z.n, z.r, z.B, z.ϱ)) (·.C)
  obtain ⟨ok, hu, hx, ha, ho⟩ : BoxGiven Γ _ _ _ := boxCtx_given
  have hI : Poly Γ InstShort.I := hx.fst
  have hε : Poly Γ InstShort.ε := hx.snd.fst
  have hε₁ : Poly Γ InstShort.ε₁ := hx.snd.snd.fst
  have lattice : Poly Γ fun z : InstShort G => (z.n, z.r, z.B, z.ϱ) := hx.snd.snd.snd
  have hn : PolyU Γ InstShort.n := .of_bd lattice.fst (hu.bd.of_le fun z => (le_inv z.num).1)
  have hr : PolyU Γ InstShort.r := .of_bd lattice.snd.fst (ha.bd.of_le fun z => z.num.rank.2.trans z.reads.k_le)
  have hB : Poly Γ InstShort.B := lattice.snd.snd.fst
  have hϱ : Poly Γ InstShort.ϱ := lattice.snd.snd.snd
  have par : Par.Given Γ _ fun z : InstShort G => (shortJob z.I z.B z.ε z.ε₁ z.ϱ).toPar :=
    { hn, hε, hε₁
      hk := .of_bd (Lwe.poly_k hI) (ha.bd.of_le (·.reads.k_le))
      hm := .of_bd (Lwe.poly_m hI) (hu.bd.of_le fun z => (le_inv z.num).2)
      hq := Lwe.poly_q hI
      hp := .of_bd (Lwe.poly_p hI) (ha.bd.of_le (·.reads.p_le))
      hα := Lwe.poly_α hI
      hδ := Lwe.poly_δ hI
      inv := hu.bd.of_le fun z => by rw [one_div]
      nums z := (ok_shortJob z.num).toNums }
  have real [HMode] [Phase] [Among] [Turns] [Turns.Built] :
      Realized Γ (·.C.inputQubits) (·.C.outputQubits) (fun z : InstShort G => shortOn z.I z.B z.ε z.ε₁ z.ϱ)
        fun (z : InstShort G) β ν =>
        ∃ μ, (shortJob z.I z.B z.ε z.ε₁ z.ϱ).Runs (β.test _) μ ∧ ν = μ.map (shortOut z.r) := by
    obtain ⟨c, short⟩ := exists_short ok (par.job (poly_cols hr hB) hϱ fun z => ok_shortJob z.num)
      (tester_runTest (f := fun _ y => y) ha ho .var)
    have read := (short.imp fun _ β _ runs => runs _ (dist_runTest β)).map (f := fun z => shortOut z.r)
      (by poly [shortOut])
    exact ⟨c, .text (read.imp (fun _ _ _ => id) fun _ _ _ => trivial) fun _ _ _ _ => id⟩
  obtain ⟨Q, H⟩ := Realized.exists_prog worded (A := fun _ (z : InstShort G) => shortOn z.I z.B z.ε z.ε₁ z.ϱ) real
    (·.reads.wf) (L := fun z => shortDigits z.n z.ε₁) (by poly [shortDigits])
  refine ⟨Q, inferInstance, inferInstance, ⟨τ, .machine⟩, inferInstance, inferInstance,
    fun n r I B ε ε₁ ϱ C f h wf =>
      ⟨fun hk hp => (H ⟨n, r, I, B, ε, ε₁, ϱ, C, h, wf, hk, hp⟩).1, fun hT => ?_, fun rough => ?_⟩⟩
  · refine (H ⟨n, r, I, B, ε, ε₁, ϱ, C, h, hT.reads wf h.m_pos h.δ_mem.1⟩).2 f _ fun _ _ near =>
      near.likely (error_shortDigits_le h.ε₁_mem.1).1 ?_
    rintro _ ⟨_, runs, rfl⟩
    rw [f.test_box] at runs
    exact wrong_le runs h hT
  · have reads : I.Reads C :=
      ⟨wf, (Nat.le_mul_of_pos_left _ h.m_pos).trans (le_self_add.trans rough.fit), le_add_self.trans rough.fit⟩
    refine (H ⟨n, r, I, B, ε, ε₁, ϱ, C, h, reads⟩).2 f _ fun _ _ near =>
      near.pr_le (error_shortDigits_le h.ε₁_mem.1).2 ?_
    rintro _ ⟨_, runs, rfl⟩
    exact vectors_le runs h rough

/-- If `X` is `ϱ/2`-smooth, no nonzero vector of `span X` is nearly orthogonal to `X_(ϱ/2) = X`. -/
private theorem End.ShortAllowed.of_smooth (hn : 1 ≤ n) (smooth : Euclid.IsSmooth ε (ϱ / 2) (latticeOf B)) {y}
    (h : ShortAllowed I B ε ϱ y) :
    ∃ v, y = .inl v ∧ AreIndependentLatticeVectors B v ∧ ∀ i, ‖toSpace (v i)‖ ≤ 2 * n * ϱ / I.α := by
  obtain v | a := y
  · exact ⟨v, rfl, h⟩
  obtain ⟨ne, mem, orth⟩ := h
  have whole : smoothTerm ε (latticeOf B) (ϱ / 2) = latticeOf B :=
    (smoothTerm_le ..).antisymm (le_smoothTerm_of_isSmooth le_rfl smooth)
  exact absurd (NearOrth.eq_zero_of_smoothTerm_eq hn whole mem orth) (mt toSpace_eq_zero.1 ne)

private theorem End.Form.access_mono [Gates.Matrices G] [Enc G] {C : Common.QuantumCircuit G} {f : Form C} {Q u}
    {α γ : Type} [Enc α] [Enc γ] {x : α} {Φ Φ' : PMF (Option γ) → Prop} (h : f.access Q u x Φ) (imp : ∀ μ, Φ μ → Φ' μ) :
    f.access Q u x Φ' := by
  cases f
  exacts [PolyOracleProgram.CoherentWithState.mono h (fun _ => id) le_rfl le_rfl imp,
    PolyQuantumProgram.Returns.mono h imp, PolyOracleProgram.Runs.imp h imp]

/-- PAPER. P02, after Proposition 22.2: if `X` is `ϱ/2`-smooth, then `n'` vectors are returned, except with probability
`ε₁`. -/
theorem End.ShortOrOrthogonal.vectors_of_smooth [Rounding] (G : Type) [Gates G] [Gates.Matrices G] [Enc G] {Q c}
    (hQ : ShortOrOrthogonal G Q c) {n r : ℕ} {I : Lwe} {B : RatMatrix n r} {ε ε₁ ϱ : ℚ} {C : Common.QuantumCircuit G}
    {f : Form C} (h : ShortNumbers I n r B ε ε₁ ϱ) (wf : C.WellFormed) (hT : I.Distinguishes f.test)
    (smooth : Euclid.IsSmooth ε (ϱ / 2) (latticeOf B)) : f.access Q ⌈1 / ε⌉₊ (I, ε, ε₁, n, r, B, ϱ)
      (Likely (1 - ε₁) fun y : (Fin r → QVec n) ⊕ QVec n =>
        ∃ v, y = .inl v ∧ AreIndependentLatticeVectors B v ∧ ∀ i, ‖toSpace (v i)‖ ≤ 2 * n * ϱ / I.α) := by
  obtain ⟨_, _, _, _, _, short⟩ := hQ
  refine Form.access_mono G ((short n r I B ε ε₁ ϱ C f h wf).2.1 hT) fun μ likely => likely.trans (μ.pr_mono ?_)
  exact fun _ ⟨y, hy, allowed⟩ => ⟨y, hy, allowed.of_smooth (one_le_two.trans h.two_le) smooth⟩

theorem Precision.Realized.makes [Rounding] {R : Precision} (h : R.Realized) : Rounding.Makes R := fun J ok =>
  have ⟨same, dist⟩ := h J ok
  ⟨same, fun x => (dist.factor x).distributed, fun x => (dist.noise x).distributed, dist.bit.distributed,
    dist.rerand.distributed, fun x => (dist.onX x).distributed, fun l s => (dist.onG l s).distributed⟩

theorem rounded_bits {Φ : ∀ [Rounding], Prop} (h : @Φ .bits) : Rounded Φ :=
  let := Rounding.bits
  ⟨⟨fun J => J.bits.toFigures, Job.laws⟩, .bits, _, fun _ ok => ⟨ok.changeReal, ok.allowed_laws⟩,
    Precision.Realized.makes fun J _ => ⟨rfl, J.dist_laws⟩,
    ⟨_, fun J => ⟨fun _ => rfl, fun _ _ => rfl, rfl, ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩,
      fun a => expAt J.j (a / 2 ^ J.j), fun _ => rfl⟩⟩, h⟩

/-- P02 Proposition B.2 for Propositions 22.2 and 23.1 on the machine: for all numbers and laws `R` that the changes
(i)–(iv) allow and all programs `W` that compute and draw them. -/
theorem exists_anyPrecision (kit : Kit) (W : Makers) (𝒢 : GateSet) (fits : kit.Fits 𝒢) (R : Precision)
    (allowed : R.Allowed) (computed : R.ComputedBy W) : ∃ᵈ (Q : MadeBoxAfter) (P : MadeAfter) (P' : MadeAfter),
    ∃ _ : Rounding, Rounding.Makes R ∧ Rounding.RunBy W ∧ ShortOrOrthogonal 𝒢.Gate Q.prog largeC ∧
        End.Classical P.oalg P'.oalg constC constC' 24 := by
  obtain ⟨_, _, realized, runs⟩ := R.exists_rounding W allowed computed
  obtain ⟨Q, short⟩ := exists_shortOrOrthogonal kit 𝒢 fits
  obtain ⟨P, P', classical⟩ := exists_classical
  exact ⟨Q, P, P', _, realized.makes, runs, short, classical⟩

end QL.P02
