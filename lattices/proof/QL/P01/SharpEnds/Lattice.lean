/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.SharpEnds.Frames
public import QL.P01.Ball.Theorem
import QL.Quantum.Long.Closings.Given
import QL.Data.Sizes.Rules
import QL.Data.ZModule.Vectors
import QL.P01.PartOneEnd
import QL.P01.Sharp.Circuit.Written
import QL.Machine.Runs.Halting
import QL.Quantum.Staged.Long.Run
import QL.Quantum.Staged.Long.CTrial
import QL.P01.SharpEnds.Words
import QL.P01.Sampler.Sizes
import QL.Num.Logs.Basic

/-! # Theorem 38.3 (a) to (c) and Corollary 38.4 on the trusted machine -/

public section

namespace QL.Iso

open QL.Sharp QL.Long QL.Ball QL.Regev Matrix Program
open IntLat (Forms IsWideFor same_rank)
open scoped Function

private theorem read_gram : let Γ := Ctx.given fun p : Forms => p.1.2
    PolyU Γ (·.1.1) ∧ Gauge Γ (fun p => T 0 1 p.1.1 1) (fun p => front 1 p.1.1) (Eq on fun p => enc p.1.1) :=
  have hm := (Poly.given (x := fun p : Forms => p.1.2)).enum_of_matrix.un
  ⟨hm, gauge_front (.un_const 1) hm (fun p => ⟨le_rfl, p.2.1⟩) _ (same_rank.comp (1, ·))⟩

/-- Theorem 38.3, part (a), on the machine. -/
theorem exists_dualVectors [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) :
    ∃ᵈ (s : Resumed) (C₀ : ℕ), ∀ C ≥ C₀, DualVectors s.prog C := by
  obtain ⟨hm, size⟩ := read_gram
  obtain ⟨timed, sure⟩ := two_dual h.solves_dual hm .given (·.2.1) (·.2.2)
  obtain ⟨s, C₀, books, H⟩ := exists_vegasRuns h.answersOn
    (u := fun p : Forms => (dualBases p.1.2).subst Five.calls.dual)
    (by simpa only [Circuits.via_dual.subst] using timed) size (by simpa only [Circuits.via_dual.subst] using sure)
  refine ⟨s, C₀, fun C le => ⟨books, fun m hm G ok =>
    (H ⟨⟨m, G⟩, hm, ok⟩ C le).mono (fun _ _ _ => le_rfl) fun p hp => ?_⟩⟩
  refine ⟨hp.short, (isUnit_iff_isUnit_det _).2 hp.unit,
    (isFrame_sharp_iff ok).2 ⟨hp.unit.ne_zero, fun i => le_of_eq_of_le ?_ (hp.gs i)⟩⟩
  rw [rowsGram_eq]

/-- `(k m)^(lg R)` has few digits, since `k ≤ m + 1` and `R ≤ (12 m)²`. -/
private theorem powLog_le_two_pow {m k : ℕ} {τ Rsq : ℚ} (hm : 1 ≤ m) (hk : k ≤ m + 1) (le : Rsq ≤ (12 * m) ^ 2) :
    powLog (k * m) (bigR m τ Rsq) ≤ 2 ^ ((m + 1) * (2 * m + 8)) := by
  have pairs (n : ℕ) : (n + 1) * n ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ n ih => nlinarith [n.lt_two_pow_self, pow_succ 2 n, pow_succ 2 (n + 1)]
  have base : k * m ≤ 2 ^ (m + 1) := (Nat.mul_le_mul_right _ hk).trans (pairs m)
  have radius : bigR m τ Rsq ≤ (2 ^ (2 * m + 8) : ℕ) := (bigR_le hm le).1.trans (by logs)
  have exponent : Nat.log 2 ⌊bigR m τ Rsq⌋₊ ≤ 2 * m + 8 :=
    (Nat.log_mono_right (Nat.floor_le_of_le radius)).trans_eq (Nat.log_pow one_lt_two _)
  rw [pow_mul]
  exact (Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) exponent)

private theorem gauge_steps {Γ : Ctx} {q : Γ.ι → UnitsQuery} {τ : Γ.ι → ℚ} (hq : Poly Γ q) (hτ : Poly Γ τ)
    (hk : PolyU Γ fun i => kForm (q i).G) (valid : ∀ i, IsDualInput (q i)) (same : Γ.ι → Γ.ι → Prop)
    (blind : Indifferent same fun i => (kForm (q i).G, (q i).r, τ i, (q i).R)) :
    Gauge Γ (fun i => leadAt (kForm (q i).G) (q i).r (bigR (q i).r (τ i) (q i).R)) (fun i => dualSteps 0 (q i) (τ i) 1)
      same :=
  have hm := Sieve.UnitsQuery.polyU_r hq
  have digits : PBd Γ fun i => 2 * (((q i).r + 1) * (2 * (q i).r + 8)) + 3 := by poly
  have lead := (poly_powLog (hk.un_mul hm).toPoly (poly_bigR hm hτ (Sieve.UnitsQuery.poly_R hq))).resize
    (digits.of_le fun i => leafCount_nat_le_of_le (powLog_le_two_pow (valid i).rank kForm_le (valid i).le))
  gauge_leadAt hk hm lead (fun i => ⟨Nat.succ_pos _, (valid i).rank⟩)
    (fun i => le_max_of_le_left (valid i).one_le) ((hm.bd.add (.const 2)).pow 24)
    (fun i => (valid i).one_le_steps _) (fun i => leadAt_le_steps (valid i).rank _) same
    (blind.comp fun (k, m, τ, R) => (k, m, bigR m τ R))

/-- The rank is read off the Gram matrix. -/
private theorem poly_query {Γ : Ctx} {q : Γ.ι → UnitsQuery} {τ : Γ.ι → ℚ} {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {y : ∀ i, β i} (h : Poly Γ fun i => ((q i).G, (q i).W, (q i).R, τ i, (q i).ε, y i)) :
    Poly Γ fun i => (q i, τ i, y i) :=
  have rest := h.snd.snd.snd
  (Sieve.UnitsQuery.poly_of h.fst.enum_of_matrix.un h.fst h.snd.fst h.snd.snd.fst rest.snd.fst).mk
    (rest.fst.mk rest.snd.snd)

/-- The inputs of Theorem 38.3 (b) and (c), without `t`, `Σ`, `c`. -/
private structure Inp : Type where
  q : UnitsQuery
  τ : ℚ
  ok : IsDualInput q
  tau : 0 ≤ τ ∧ τ ≤ 1 / 2

/-- The parameters `m`, `β`, `k`, `ε`, `τ`, `R₁²` of the circuit `𝒞₀` of Theorem 38.3 (b). -/
private abbrev ballPars : Ctx := (IntLat.given fun (_ : UnaryNumber × ℚ × ℚ × ℚ) _ => True).sub fun i =>
  BallRange i.r i.β i.p.1.n i.p.2.1 i.p.2.2.1 i.p.2.2.2 ∧ leafCount i.p.2.2.2 ≤ i.β

/-- The inputs for these parameters. -/
private abbrev BallData (i : ballPars.ι) : Type := SharpData i.1.r i.1.β i.1.p.1.n i.1.p.2.2.2

/-- The bound `β` of `𝒞₀`: the length of its input and its parameters. -/
private noncomputable abbrev Inp.bound (p : Inp) (t : Fin p.q.r → ℚ) : ℕ :=
  leafCount ((p.q.G, p.q.W, t), UnaryNumber.mk (kForm p.q.G), p.q.ε, p.τ, p.q.R)

private theorem parts_le {α β : Type} [Enc α] [Enc β] (G : α) (X : β) {m : ℕ} (t : Fin m → ℚ) (k : UnaryNumber)
    (ε τ R : ℚ) :
    let β := leafCount ((G, X, t), k, ε, τ, R)
    m ≤ β ∧ leafCount (k, ε, τ, R) ≤ 6 * β ∧ leafCount τ ≤ β ∧ leafCount R ≤ β := by
  have rank := (Enumeration.card_fin m).ge.trans (card_lt_leafCount t).le
  have numbers : leafCount (k, ε, τ, R) = leafCount k + (leafCount ε + (leafCount τ + leafCount R)) := rfl
  have all : leafCount ((G, X, t), k, ε, τ, R) = leafCount G + (leafCount X + leafCount t) + leafCount (k, ε, τ, R) :=
    rfl
  omega

private noncomputable def Inp.pars (p : Inp) (t : Fin p.q.r → ℚ) : ballPars.ι :=
  have le := parts_le p.q.G p.q.W t ⟨kForm p.q.G⟩ p.q.ε p.τ p.q.R
  ⟨⟨p.q.r, p.bound t, (⟨kForm p.q.G⟩, p.q.ε, p.τ, p.q.R), p.ok.rank, le.1, le.2.1, trivial⟩,
    ⟨⟨p.ok.eps.1, ⟨p.ok.one_le, p.ok.le⟩, p.tau, Nat.succ_pos _, kForm_le⟩, ⟨p.ok.rank, le.1⟩, le.2.2.1⟩, le.2.2.2⟩

private noncomputable def Inp.data (p : Inp) (t : Fin p.q.r → ℚ) : BallData (p.pars t) :=
  ⟨p.q.G, p.q.W, t, Nat.le_add_right .., p.ok.form, p.ok.frame, le_rfl⟩

/-- Theorem 38.3, part (b) and the last sentence, on the machine. -/
theorem exists_listDecodes : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, ListDecodes s.prog C := by
  let ι := Σ p : Inp, Fin p.q.r → ℚ
  have written := poly_query (Poly.given (x := fun p : ι => (p.1.q.G, p.1.q.W, p.1.q.R, p.1.τ, p.1.q.ε, p.2)))
  have parameter := un_kForm (Sieve.UnitsQuery.polyU_r written.fst) (Sieve.UnitsQuery.poly_G written.fst)
  have hk := parameter.held
  have words := written.le (.holding (v := fun p : ι => enc (UnaryNumber.mk (kForm p.1.q.G))))
  have hm := Sieve.UnitsQuery.polyU_r words.fst
  have hG := Sieve.UnitsQuery.poly_G words.fst
  obtain ⟨rank, bound, pars⟩ := IntLat.poly_given (ok := fun (_ : UnaryNumber × ℚ × ℚ × ℚ) _ => True)
  have fine : ((QCtx.of ballPars).reg BallData).Fine :=
    (QCtx.Fine.of bound.weakenSub IntLat.fine_given.short.weakenSub).ext (.of_le .sz fun _ x _ => x.bits)
  have held : Poly ((QCtx.of ballPars).reg BallData).all fun j => (j.2.1.G, j.2.1.W, j.2.1.t) :=
    Poly.var.of_enc fun _ => rfl
  obtain ⟨circ, spec⟩ := two_decoder fine rank.weakenSub bound.weakenSub pars.fst.weakenSub pars.snd.fst.weakenSub
    pars.snd.snd.fst.weakenSub pars.snd.snd.snd.weakenSub held.fst held.snd.fst held.snd.snd
    (fun ⟨⟨i, range, short⟩, x, _⟩ => x.input i.one_le i.le range.two.1 (one_pos.trans_le range.radius.1) short) (·.2.1)
  have data := hG.mk ((Sieve.UnitsQuery.poly_W words.fst).mk words.snd.snd)
  have numbers := hk.mk
    ((Sieve.UnitsQuery.poly_ε words.fst).mk (words.snd.fst.mk (Sieve.UnitsQuery.poly_R words.fst)))
  have length := (data.mk numbers).un_leafCount
  have told := Ctx.Le.of_sz (Γ := ballPars) (φ := fun p : ι => p.1.pars p.2) (hm.mk (length.mk numbers)).1
    (length.bd.of_le fun _ => le_rfl)
  have input := data.of_enc (b := fun p : ι => p.1.data p.2) fun _ => rfl
  obtain ⟨J, out, feas, sized, _, runs⟩ := CTrial.run_input (X := BallData) (f := fun _ l => l)
    (dec := fun _ => Dec.dec)
    (R := fun i x => (ballDecoder i.1.β i.1.p.1.n i.1.p.2.1 i.1.p.2.2.1 i.1.p.2.2.2 x.G x.W x.t).compute (toPoints x.t))
    circ (PolyDec.pi (.fin (fine.ok.poly rank.weakenSub)) .int).list (fun _ => dec_enc) told input
  choose μ law sure all using fun p : ι => spec ⟨_, p.1.data p.2, trivial⟩
  have small := (circ.small.le (told.cut input fun _ => trivial)).mono fun p _ hl => (law p).mem_support.1 hl
  have size := gauge_steps words.fst words.snd.fst hk (·.1.ok) (Eq on fun p : ι => p.1.pars p.2)
    fun _ _ => congrArg fun i : ballPars.ι => (i.1.p.1.n, i.1.r, i.1.p.2.2)
  obtain ⟨s, C₀, plans, H⟩ := exists_runsCircuit (.holding parameter) size.floor
    ((Gauge.one _).mono (by simp) fun _ => le_rfl) (fun p => p.1.ok.one_le_steps _) feas sized runs
    (fun p p' same => Subtype.ext (IntLat.Par.eq_of_range (X := BallData (p.1.pars p.2))
      (X' := BallData (p'.1.pars p'.2)) (p.1.data p.2) same)) law small
  obtain ⟨d, short⟩ := exists_short (small.le (.on (Computes.inp.cons parameter.computes)))
  refine ⟨s, max C₀ d, fun C le => ⟨plans, fun q τ t ok nonneg half => ?_⟩⟩
  let p : ι := ⟨⟨q, τ, ok, nonneg, half⟩, t⟩
  exact (H p C (le_of_max_le_left le)).mono (Set.singleton_subset_iff.2 ⟨p.1.data t, rfl, rfl⟩)
    (fun _ _ _ => (steps_eq ..).ge) (fun _ _ _ => (one_mul _).le) fun _ e => e ▸ oneSided_map (fun l hl =>
      ⟨short C (le_of_max_le_right le) p l hl, sure p l hl⟩) (all p)

/-- A bound for the size of the circuit of Theorem 38.3 (c), up to a polynomial factor, that is computed. -/
private abbrev wideCount (k m : ℕ) (τ Rsq : ℚ) : ℕ := powLog (k * m) (bigR m τ Rsq)

private theorem gauge_wideCount {Γ : Ctx} {k m : Γ.ι → ℕ} {τ Rsq : Γ.ι → ℚ} {S : Γ.ι → ℝ} {same}
    (h : Gauge Γ (fun i => leadAt (k i) (m i) (bigR (m i) (τ i) (Rsq i))) S same) (base : ∀ i, 1 ≤ k i * m i)
    (radius : ∀ i, 1 ≤ Rsq i) : Gauge Γ (fun i => wideCount (k i) (m i) (τ i) (Rsq i) + 1) S same := by
  refine h.floor.mono (fun i => ?_) fun _ => le_rfl
  exact add_le_add_left (Nat.cast_le.2 (Nat.le_floor (powLog_le (base i) (le_max_of_le_left (radius i))))) 1

/-- The range of the parameters `k`, `τ`, `R₁²` and `ε`. -/
private abbrev SharpRange (i : Pars (UnaryNumber × ℚ × ℚ)) : Prop := DualRange i.r i.p.1.1.n i.p.2 i.p.1.2.1 i.p.1.2.2

private abbrev SharpOk {m : ℕ} (p : (UnaryNumber × ℚ × ℚ) × ℚ) (y : WideInput m) : Prop :=
  IsSharpInput p.1.1.n p.1.2.1 p.1.2.2 p.2 y

private theorem SharpOk.range {m β p} {y : WideInput m} (h : SharpOk p y) (bits : leafCount (y, p) ≤ β) :
    SharpRange (y.pars h.rank bits) := ⟨h.eps.1, h.radius, h.slack, (Nat.succ_pos _).trans_le h.two.1, h.two.2⟩

/-- Part (c) of Theorem 38.3, under (Width for radius `1 - τ`): the circuits for all parameters. -/
private theorem sharpFamily [Extra] [Extra.Had] [Four.Sixteenth] [Four.Sixteenth.Ok] :
    WideFamily SharpRange @SharpOk (1 - ·.2.1) (fun e => wideDecoding e.1.n e.2.1 e.2.2)
      fun m e => wideCount e.1.n m e.2.1 e.2.2 := by
  obtain ⟨fine, rank, bound, further, eps⟩ := bounded_wide SharpRange @SharpOk
  have steps := polys_wideSteps SharpRange @SharpOk (1 - ·.2.1)
  have valid (j : (boundedWide SharpRange @SharpOk).all.ι) :
      (j.2.1.1.draw (1 - j.1.1.p.1.2.1) j.1.1.p.2 j.1.1.β).Valid := have h := j.2.1.2.1
    WideInput.valid_draw h.rank h.form (by linarith [h.slack.2]) (by linarith [h.slack.1]) h.eps h.wide (bits_input j)
  have hk : PolyU (boundedWide SharpRange @SharpOk).par (·.1.p.1.1.n) := further.fst
  have hτ := further.snd.fst
  have hR := further.snd.snd
  have input (j : (boundedWide SharpRange @SharpOk).all.ι) :=
    IsSharpInput.input j.2.1.2.1 (le_of_add_le_left (bits_input j))
  refine samples_wide (ϱ := fun j => 1 - j.1.1.p.1.2.1) (C₀ := fun j => ballDecoder _ j.1.1.p.1.1.n
    (j.1.1.p.2 ^ 2 / 2 ^ 8) j.1.1.p.1.2.1 j.1.1.p.1.2.2 j.2.1.1.G j.2.1.1.X) steps fine
    (poly_powLog (hk.un_mul rank).toPoly (poly_bigR rank hτ hR)) (fun _ => Nat.zero_le _)
    (poly_read (poly_input SharpRange @SharpOk)) (·.snd.snd) (valid · |>.step) (fun j _ => (valid j).samples)
    fun cosets known target => ?_
  have ball := ballSpec cosets rank (un_ballBits ((polys_wideSize rank bound eps).un_decBits bound) hk eps hτ hR) hk
    ((eps.rat_pow (.const (UnaryNumber.mk 2))).rat_div (.const (2 ^ 8))) hτ hR known.fst known.snd.fst target
    (fun p => input p.1.1 p.2.1) fun i => i.2.ballRange i.1.one_le
  exact ⟨ball.1.absorb (hk.bd.mul rank.bd) fun i =>
    floor_le_powLog (Nat.mul_pos i.2.two.1 i.1.one_le) (le_max_of_le_left i.2.radius.1), ball.2⟩

private theorem SharpOk.valid {m p} {y : WideInput m} (h : SharpOk p y) :
    Matrix.PosDef y.G ∧ (ratM y.G * y.Sg).PosDef :=
  ⟨h.form, h.wide.posDef⟩

/-- The inputs of Theorem 38.3 (c). -/
private structure WideInp extends Inp where
  Sg : Matrix (Fin q.r) (Fin q.r) ℚ
  c : Fin q.r → ℚ
  wide : IsWideFor q.G Sg q.ε ((1 - τ : ℚ) * √(8 * Real.pi))

private abbrev WideInp.data (p : WideInp) : WideInput p.q.r := .of p.q.G p.q.W p.Sg p.c

private noncomputable abbrev WideInp.pars (p : WideInp) : (UnaryNumber × ℚ × ℚ) × ℚ :=
  ((⟨kForm p.q.G⟩, p.τ, p.q.R), p.q.ε)

/-- The number `k` is computed once and held beside the input. -/
private theorem read_wide : let d (p : WideInp) := (p.q.G, p.q.W, p.q.R, p.τ, p.q.ε, p.Sg, p.c)
    let Γ := (Ctx.given d).holding fun p => enc (UnaryNumber.mk (kForm p.q.G))
    Ready d Γ.inp ∧ PolyU Γ (·.q.r) ∧ Poly Γ (·.data) ∧ Poly Γ (·.pars) ∧
    Gauge Γ (fun p => wideCount p.pars.1.1.n p.q.r p.pars.1.2.1 p.pars.1.2.2 + 1)
      (fun p => dualSteps 0 p.q p.τ 1) (Eq on fun p => (p.q.r, p.pars.1)) :=
  have written := poly_query (Poly.given (x := fun p : WideInp => (p.q.G, p.q.W, p.q.R, p.τ, p.q.ε, p.Sg, p.c)))
  have parameter := un_kForm (Sieve.UnitsQuery.polyU_r written.fst) (Sieve.UnitsQuery.poly_G written.fst)
  have hk := parameter.held
  have words := written.le (.holding (v := fun p : WideInp => enc (UnaryNumber.mk (kForm p.q.G))))
  have hm := Sieve.UnitsQuery.polyU_r words.fst
  ⟨.holding parameter, hm, WideInput.poly_of hm (Sieve.UnitsQuery.poly_G words.fst) (Sieve.UnitsQuery.poly_W words.fst)
      words.snd.snd.fst words.snd.snd.snd,
    (hk.mk (words.snd.fst.mk (Sieve.UnitsQuery.poly_R words.fst))).mk (Sieve.UnitsQuery.poly_ε words.fst),
    gauge_wideCount (gauge_steps words.fst words.snd.fst hk (·.ok) _ fun _ _ =>
      congrArg fun i : ℕ × UnaryNumber × ℚ × ℚ => (i.2.1.n, i.1, i.2.2))
      (fun p => Nat.mul_pos (Nat.succ_pos _) p.ok.rank) (·.ok.one_le)⟩

private theorem WideInp.sharp (p : WideInp) : SharpOk p.pars p.data := p.ok.isSharpInput p.tau p.wide

/-- Theorem 38.3 (c) under (Width for radius 1-), and the last sentence, on the machine: the algorithm. -/
theorem exists_wideSamples : ∃ᵈ (s : Source) (C₀ : ℕ), ∀ C ≥ C₀, WideSamples s.prog C := by
  obtain ⟨ready, hm, hx, hp, size⟩ := read_wide
  obtain ⟨s, C₀, plans, H⟩ := sharpFamily.exists_runs (·.rank) SharpOk.valid SharpOk.range ready hm hx hp
    (·.sharp) (by exact size)
  refine ⟨s, C₀, fun C le => ⟨plans, fun q τ Sg c ok nonneg half w => ?_⟩⟩
  refine (H ⟨⟨q, τ, ok, nonneg, half⟩, Sg, c, w⟩ C le).mono subset_rfl (fun _ _ _ => (steps_eq ..).ge)
    (fun _ _ _ => (steps_eq ..).ge) fun _ ⟨short, close⟩ => ⟨short, fun A => ?_⟩
  rw [WideInput.of_Sg ok.form, WideInput.of_c ok.form] at close
  exact IntLat.gaussProb_eq ok.form w.posDef _ A ▸ close A

attribute [local instance] Four.Sixteenth.printed in
/-- Theorem 38.3 (c): the programs that list and write the unitary circuit. -/
theorem exists_wideSuperposes {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    ∃ᵈ (L : Tape.Source) (W : Printer) (C₀ : ℕ), ∀ C ≥ C₀, WideSuperposes W.prog C 𝒢 L.det := by
  let := 𝒢.extra
  have := words.had
  have := Four.Sixteenth.ok_printed words.isPhase16
  obtain ⟨ready, hm, hx, hp, size⟩ := read_wide
  obtain ⟨L, W, C₀, F, written⟩ := sharpFamily.exists_writes (·.rank) SharpOk.valid SharpOk.range ready hm hx hp
    (·.sharp) (by exact size) words
  refine ⟨L, W, C₀, fun C le => ⟨F, fun m k τ Rsq => (written C le).1 m (⟨k⟩, τ, Rsq),
    fun q τ Sg c ok nonneg half w => ?_⟩⟩
  let p : WideInp := ⟨⟨q, τ, ok, nonneg, half⟩, Sg, c, w⟩
  exact ⟨p.sharp, funext (steps_eq q C τ) ▸ (written C le).2 p⟩

/-- The input of the circuit that `𝒜₁` runs. -/
private abbrev halved {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (χ : Matrix (Fin m) (Fin m) ℤ)
    (Sg : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) : WideInput m :=
  .of ((2 : ℤ) • G) χ ((1 / 2 : ℚ) • Sg) ((1 / 2 : ℚ) • c)

/-- Its parameters. -/
private noncomputable abbrev halvedPars {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ) : (UnaryNumber × ℚ × ℚ) × ℚ :=
  ((⟨kForm ((2 : ℤ) • G)⟩, 0, (12 * m) ^ 2), ε)

/-- Corollary 38.4 (a) and (b), on the machine. -/
theorem exists_sharpSampler [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) :
    ∃ᵈ (s₀ : Resumed) (s₁ : Source) (C₀ : ℕ) (e : ℕ), ∀ C ≥ C₀, SharpSampler C e s₀.prog s₁.prog := by
  obtain ⟨hm₀, size₀⟩ := read_gram
  obtain ⟨timed, sure⟩ := sampler_prep h.solves_dual hm₀ .given (·.2.1) (·.2.2)
  obtain ⟨s₀, C₀, books, H₀⟩ := exists_vegasRuns h.answersOn
    (u := fun p : Forms => (prepare p.1.2).subst Five.calls.dual)
    (by simpa only [Circuits.via_dual.subst] using timed) size₀ (by simpa only [Circuits.via_dual.subst] using sure)
  obtain ⟨e, short⟩ := IntLat.exists_shortData
  replace short := short e le_rfl
  let ι := Σ x : IntLat.Inp,
    {p : Matrix (Fin x.m) (Fin x.m) ℚ × (Fin x.m → ℚ) // IsWideFor x.G p.1 x.ε √(4 * Real.pi)}
  have input := Poly.given (x := fun p : ι => (p.1.G, p.1.X, p.1.ε, p.2.1.1, p.2.1.2))
  have hm := input.fst.enum_of_matrix.un
  have halves (p : ι) :=
    sampler_sample (c := p.2.1.2) p.1.hm p.1.ok.form p.1.ok.short ⟨p.1.ok.pos, p.1.ok.le⟩ p.2.2.1 p.2.2.2
  obtain ⟨form, shape, center⟩ := poly_halves input.fst input.snd.snd.snd.fst input.snd.snd.snd.snd
  have radius := ((Poly.const 12).rat_mul hm.toPoly.rat_natCast).rat_pow (.const (UnaryNumber.mk 2))
  have lead := (gauge_front (.un_const 1) hm (fun p => ⟨le_rfl, p.1.hm⟩) (Eq on (·.1.m))
    fun _ _ => congrArg (1, ·)).absorb ((hm.bd.add (.const 2)).pow 24)
    (fun p => (halves p).2.2) fun _ => le_mul_of_one_le_left (by positivity) (mod_cast Nat.one_le_pow _ _ (by simp))
  have size := gauge_wideCount lead (fun p => Nat.mul_pos (Nat.succ_pos _) p.1.hm) fun p => (halves p).1.radius.1
  let Γ := Ctx.given fun p : ι => (p.1.G, p.1.X, p.1.ε, p.2.1.1, p.2.1.2)
  have hx : Poly Γ fun p => halved p.1.G p.1.X p.2.1.1 p.2.1.2 := WideInput.poly_of hm form input.snd.fst shape center
  have one : Poly Γ fun p => UnaryNumber.mk (kForm ((2 : ℤ) • p.1.G)) :=
    (Poly.const (UnaryNumber.mk 1)).congr fun _ => congrArg UnaryNumber.mk kForm_two_smul.symm
  have hp : Poly Γ fun p => halvedPars p.1.G p.1.ε :=
    (one.mk ((Poly.const (0 : ℚ)).mk radius)).mk input.snd.snd.fst
  obtain ⟨s₁, C₁, plans, H₁⟩ := sharpFamily.exists_runs (·.rank) SharpOk.valid SharpOk.range
    (d := fun p : ι => (p.1.G, p.1.X, p.1.ε, p.2.1.1, p.2.1.2)) .now hm hx hp (halves · |>.1)
    (by exact size.apart fun _ _ => congrArg Prod.fst)
  refine ⟨s₀, s₁, max C₀ (C₁ * (e + 2)), e, fun C le =>
    ⟨⟨books, fun m hm G ok => H₀ ⟨⟨m, G⟩, hm, ok⟩ C (le_of_max_le_left le)⟩, short,
    plans, fun m hm G χ ε Sg c ok w => ?_⟩⟩
  let p : ι := ⟨⟨m, G, χ, ε, hm, ok⟩, (Sg, c), w⟩
  have raised := le_of_max_le_right le
  have le₁ : C₁ ≤ C := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans raised
  have law {C μ} (h : Samples (G, χ, ε, Sg, c) C id (gaussInts (halved G χ Sg c).G (halved G χ Sg c).Sg
      (halved G χ Sg c).c).prob ε μ) : Samples (G, χ, ε, Sg, c) C id (IntLat.gaussProb G Sg c) ε μ := ⟨h.1, fun A => by
    have close := h.2
    have form : Matrix.PosDef ((2 : ℤ) • G) := (halves p).1.form
    rw [WideInput.of_Sg form, WideInput.of_c form] at close
    have near : |_ - (gaussInts ..).prob A| ≤ _ := (halves p).2.1 ▸ close A
    exact IntLat.gaussProb_eq ok.form w.1 _ A ▸ near⟩
  exact ⟨(H₁ p C le₁).mono subset_rfl (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) fun _ => law,
    (ReturnsGiven.after (fun κ input given => (H₁ p C₁ le_rfl κ input given).2) (by positivity) (short.after ok _)
      raised).imp fun _ h => (law h).mono le₁⟩

end QL.Iso
