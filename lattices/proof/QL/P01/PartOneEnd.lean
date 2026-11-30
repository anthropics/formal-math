/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Classical
import QL.Data.ZModule.Subgroup
public import QL.P01.Part1.Machine.Circuits
import QL.P01.LongCircuits.Draws
import QL.Quantum.Built.OneCircuit.Program
import QL.Machine.Runs.Halting
import QL.P01.Part1.Inputs
public import QL.P01.LongCircuits.Sampler
import QL.Data.Read.Spells

/-! # Programs that call the sampler of Proposition 7.3

Propositions 7.3 to 7.5, Theorem 1.4 (a), (c), Corollary 1.5, (Sampler) of Section 9.3 and Theorem 1.1 on the trusted
machine. The results of Section 1 are proved for every bound `N` with `Allows C N`; the constant `C_T` is chosen in
`QL/Named/PartOne` (`constT`). The programs do not depend on the input. -/

public section

namespace QL

open Matrix Alg Long Sieve Sampler Program
open Crypto (toWords Prog)
open scoped Function
open scoped ENNReal

namespace IntLat

/-! ## Short dual vectors -/

/-- Corollary 1.5 (a), Proposition 7.5 and Proposition 38.2 (b): the full-rank set has `poly(β)` bits. -/
theorem exists_shortData : ∃ᵈ e₀ : ℕ, ∀ e ≥ e₀, ShortData e :=
  (exists_short (small_short (Poly.given (x := fun p : {p : Σ m, Matrix (Fin m) (Fin m) ℤ // Matrix.PosDef p.2} =>
    p.1.2))
    (·.2))).imp fun _ short e le m G χ form => short e le ⟨⟨m, G⟩, form⟩ χ

/-- Proposition 7.4 on the machine. -/
theorem prop_shape : ∃ᵈ (P : Source) (C : ℕ), PropShape P.prog C := by
  obtain ⟨t, ht⟩ := exists_server
  have input := Poly.given (x := fun p : Inp => (p.G, p.X, p.ε))
  have hm := input.fst.enum_of_matrix.un
  have size := gauge_copies_decoder hm _ same_rank
  obtain ⟨P, C, books, H⟩ := exists_runsGiven ht.answersOn (u := fun p : Inp => shape p.G p.X p.ε)
    (ht.timed_shape hm input.fst (·.hm) (·.ok.form) input.snd.snd input.snd.fst (·.ok.short)) size size fun _ => le_rfl
  exact ⟨P, C, books, fun m hm G X ε ok => (H ⟨m, G, X, ε, hm, ok⟩ C le_rfl).imp fun _ below => succeeds_of_below below
    (mod_cast ok.pos.le) (ht.refinesTop.sure_subst (shape_spec.sure hm))
    (by simpa using ht.prob_shape hm ok.form ok.short ok.pos ok.le)⟩

/-- Proposition 7.5 on the machine. -/
theorem prop_dual : ∃ᵈ (P : Source) (C : ℕ), PropDual P.prog C := by
  obtain ⟨t, ht⟩ := exists_server
  have input := Poly.given (x := fun p : DualInp => (p.G, p.ε))
  have hm := input.fst.enum_of_matrix.un
  have size := gauge_copies_decoder hm _ same_rank
  obtain ⟨P, C, books, H⟩ := exists_runsGiven ht.answersOn (u := fun p : DualInp => dual p.G p.ε)
    (ht.timed_dual hm input.fst (·.hm) (·.form) input.snd) size size fun _ => le_rfl
  obtain ⟨e, short⟩ := exists_shortData
  exact ⟨P, max C e, short _ (le_max_right ..), books, fun m hm G ε form pos le =>
    (H ⟨m, G, ε, hm, form, pos, le⟩ _ (le_max_left ..)).imp fun _ below => succeeds_of_below below (mod_cast pos.le)
      (ht.refinesTop.sure_subst (dual_spec.sure hm)) (by simpa using ht.prob_dual hm form pos le)⟩

/-- Theorem 1.4 (a), on the machine. -/
theorem thm_shortDual : ∃ᵈ (P : Resumed) (C : ℕ), ∀ N, Allows C N → ThmShortDual P.prog N := by
  obtain ⟨t, ht⟩ := exists_server
  have hG := Poly.given (x := fun p : Forms => p.1.2)
  have hm := hG.enum_of_matrix.un
  obtain ⟨P, C, books, H⟩ := exists_vegasRuns ht.answersOn (u := fun p : Forms => prepare p.1.2)
    (ht.timed_prepare hm hG (·.2.1) (·.2.2)) (gauge_copySum_decoder hm _ same_rank) fun p => ht.sure_prepare p.2.1
  exact ⟨P, C, fun N allows => ⟨books, fun m hm G form => (H ⟨⟨m, G⟩, hm, form⟩ C le_rfl).mono (allows.given hm G)⟩⟩

theorem ShortData.after {e m : ℕ} (h : ShortData e) {G χ : Matrix (Fin m) (Fin m) ℤ} {ε} (ok : IsInput G χ ε) {ρ : Type}
    [Enc ρ] (rest : ρ) : leafCount (G, χ, rest) ≤ leafCount (G, rest) + (leafCount (G, rest) + 2) ^ e := by
  have := (h m G χ ok.form ok.short).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right (leafCount G) (leafCount rest)) 2) e)
  change leafCount G + (leafCount χ + leafCount rest) ≤ leafCount G + leafCount rest +
    (leafCount G + leafCount rest + 2) ^ e
  omega

/-! ## Samples -/

/-- Proposition 7.3 on the machine: the measurement. -/
theorem prop_samples : ∃ᵈ (P : Source) (C : ℕ), PropSamples P.prog C := by
  obtain ⟨t, ht⟩ := exists_server
  have hq := Poly.given (x := fun q : {q : Draw // q.Valid} => q.1)
  have hm : PolyU (.given fun q : {q : Draw // q.Valid} => q.1) (·.1.m) := by poly
  have size := gauge_copies_decoder hm _ same_rank
  have timed := ht.timed_call hq (·.2) hm.bd
  obtain ⟨e, short⟩ := exists_short timed.feas.small
  obtain ⟨P, C, books, H⟩ := exists_runsGiven ht.answersOn
    (u := fun q : {q : Draw // q.Valid} => .ask (S := drawSig) q.1)
    (timed :) size size fun _ => le_rfl
  refine ⟨P, max C e, books, fun q hm ok => (H ⟨q, ok.valid hm⟩ _ (le_max_left ..)).imp fun _ below => ?_⟩
  obtain ⟨ν, law, near, -⟩ := ht.law _ (ok.valid hm)
  exact funext (pr_law ok.posDef ok.width_pos) ▸
    samples_of_outLaw below law near (short _ (le_max_right ..) ⟨q, ok.valid hm⟩)

/-- The inputs of Theorem 1.4 (c). -/
private structure GaussInp extends Inp where
  Sg : Matrix (Fin m) (Fin m) ℚ
  c : Fin m → ℚ
  wide : IsWide G Sg ε

/-- Theorem 1.4 (c), on the machine. -/
theorem thm_sampler : ∃ᵈ (P : Source) (C : ℕ) (e : ℕ), ∀ N, Allows C N → ThmSampler P.prog N e := by
  obtain ⟨t, ht⟩ := exists_server
  have input := Poly.given (x := fun p : GaussInp => (p.G, p.X, p.ε, p.Sg, p.c))
  have hm := input.fst.enum_of_matrix.un
  have valid (p : GaussInp) :=
    gauss_spec.valid (c := p.c) p.hm p.ok.form p.ok.short p.wide.posDef p.ok.pos p.ok.le p.wide.width
  have size := gauge_copySum_decoder hm _ same_rank
  have rest := input.snd.snd
  have timed :=
    ht.timed_gauss hm input.fst input.snd.fst (by poly [rest.snd.fst]) (by poly [rest.snd.snd]) rest.fst valid
  obtain ⟨e, short⟩ := exists_short timed.feas.small
  obtain ⟨P, C, books, H⟩ := exists_runsGiven ht.answersOn (u := fun p : GaussInp => Sampler.gauss p.G p.X p.Sg p.c p.ε)
    timed size size fun _ => le_rfl
  refine ⟨P, C, e, fun N allows => ⟨books, fun m hm G X ε Sg c ok wide => ?_⟩⟩
  let p : GaussInp := ⟨⟨m, G, X, ε, hm, ok⟩, Sg, c, wide⟩
  refine (H p C le_rfl).mono (allows.given hm G) (allows.given hm G) fun _ below => ?_
  obtain ⟨ν, law, near, -⟩ := ht.law _ (valid p)
  have target : gaussProb G Sg c = (gaussDraw G X Sg c ε).law.prob := funext fun A => by
    rw [gaussProb_eq ok.form wide.posDef, gauss_spec.law ok.form wide.posDef]
    rfl
  exact target ▸ samples_of_outLaw below (.step_bind (.step_bind law)) near (short e le_rfl p)

/-- Corollary 1.5 (a) and (b), of the programs of Theorem 1.4 (a) and (c). -/
theorem cor_sampler {A₀ A₁ C₀ C₁ e₀ e} (dual : ∀ N, Allows C₀ N → ThmShortDual A₀ N) (short : ShortData e₀)
    (samples : ∀ N, Allows C₁ N → ThmSampler A₁ N e) (N) (allows : Allows (C₀ + C₁ * (e₀ + 2)) N) :
    CorSampler A₀ A₁ N e₀ e := by
  have second : Allows (C₁ * (e₀ + 2)) N := allows.mono (Nat.le_add_left ..)
  refine ⟨dual N (allows.mono (Nat.le_add_right ..)), short,
    samples N (second.mono (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))), fun m hm G χ ε Sg c ok wide => ?_⟩
  have given := (samples _ (allows_copySum le_rfl)).choose_spec m hm G χ ε Sg c ok wide
  have after := ReturnsGiven.after (fun κ input h => (given κ input h).2) (by positivity) (short.after ok _) le_rfl
  exact after.mono (second.given hm G) (second.given hm G) fun _ => id

end IntLat

/-! ## (Sampler) (Section 9.3, Lemma 9.6 (c)) -/

/-- The input of `𝒜₁` for a sampling instance. -/
private structure IntLat.InstInp (e₀ : ℕ) : Type where
  I : SamplingInstance
  valid : I.Valid
  one_le : 1 ≤ I.D
  (κ₀ κ : ℕ)
  b : MatrixInMemory κ₀ I.D I.D
  ε : RatWord κ 1 1
  S : RatWord κ I.D I.D
  c : RatWord κ 1 I.D
  χ : MatrixInMemory (bits (toWords b) ^ e₀) I.D I.D
  hκ₀ : 1 ≤ κ₀
  hb : b.mat = I.b
  hS : S.mat = I.S
  hc : c.mat 0 = I.c
  hε : ε.mat 0 0 = I.eps
  short : IsShortDual I.b χ.mat ((12 * I.D) ^ 2)

/-- Lemma 9.6 (c) on the machine: the algorithms of Corollary 1.5, with matrices as tables of words, satisfy (Sampler),
with `T(D, β)`; the stored string spells the full-rank set, and as `e₀ < C` it has at most `T(D, β)` bits
(`matBits_storedWords_le`). -/
theorem IntLat.hyp_sampler : ∃ᵈ (P₀ : Resumed) (P₁ : Source) (C : ℕ) (e₀ : ℕ) (e : ℕ),
    (RunsInstance P₀.prog P₁.prog C e₀ e ∧ e₀ < C) ∧ HypSampler P₀.prog P₁.prog C (0, e₀) e := by
  obtain ⟨t, ht⟩ := exists_server
  obtain ⟨P₀, C₀, e₀, τ, first⟩ :=
    exists_writesGram (ok := Matrix.PosDef) (N := fun m => parN (m + 1) (145 * m ^ 2) + 1)
    (good := fun {m} G X => IsShortDual G X ((12 * m) ^ 2)) (fun hm _ blind => gauge_copySum_decoder hm _ blind)
    ht.timed_prepare fun hm _ => ht.sure_prepare hm
  have form (p : InstInp e₀) : Matrix.PosDef p.I.b := isForm_of_valid p.valid
  obtain ⟨o, hm, hb, hε, hS, hc, hχ⟩ := opens_second (ι := InstInp e₀) (more := fun p => [p.κ]) (·.one_le) (·.hκ₀)
    (fun _ => List.prefix_rfl) (numbers_par 2) (·.b) (·.ε) (·.S) (·.c) (·.χ) (fun p => p.hb ▸ form p)
    fun p => p.hb ▸ p.short
  have draws (p : InstInp e₀) : (instDraw p.I p.χ.mat).Valid :=
    valid_instDraw p.valid (Nat.ne_of_gt p.one_le) p.short
  have size := gauge_front_decoder hm (·.one_le) _ (indifferent_head (more := fun p : InstInp e₀ => [p.κ₀, p.κ]))
  obtain ⟨e, H⟩ := o.close (fun _ _ => id) size size (fun _ => le_rfl)
    (t := fun p : InstInp e₀ => (gaussFor p.I.b p.χ.mat p.I.S p.I.c p.I.eps).subst t)
    (ht.timed_gaussFor (Γ := reading ..) (I := fun p : InstInp e₀ => p.I) hm (hb.congr (·.hb))
      (hS.congr (·.hS)) (hc.congr (·.hc)) (hε.congr (·.hε)) hχ (·.valid) draws :)
    (.fixed (w := fun _ => replicateRow (Fin 1)) (.un_const 1) hm (.replicateRow .const .var))
  obtain ⟨P₁, C₁, _, levels, H⟩ := H e le_rfl
  obtain ⟨books, second⟩ := levels.exists_books ht.answersOn
  obtain ⟨books₀, runs₀⟩ := τ.exists_books ht.answersOn
  replace first := first _ (allows_TT (C' := C₀ + 81 + C₁ + (e₀ + 1)) (by omega))
  refine ⟨P₀, P₁, C₀ + 81 + C₁ + (e₀ + 1), e₀, e, ⟨⟨⟨books₀, ?prepares⟩, books, ?executes⟩, by omega⟩, ?hypothesis⟩
  case prepares => exact fun m κ hm hκ G form => (first m κ hm hκ G form).imp (runs₀ ·) (.imp_left (·.qubits))
  case executes =>
    intro I valid hD κ₀ κ hκ₀ _ b ε S c χ hb hS hc hε short
    obtain ⟨writes, -, within⟩ := H ⟨I, valid, hD, κ₀, κ, b, ε, S, c, χ, hκ₀, hb, hS, hc, hε, short⟩
    obtain ⟨qubits, T, le, halts, -⟩ := within (C₀ + 81 + C₁ + (e₀ + 1)) (by omega)
    exact ⟨hε ▸ second _ writes.of_map, halts.mono (Nat.le_floor le), qubits⟩
  have width : storedWords (0, e₀) = fun _ β => β ^ e₀ := by
    funext
    simp [storedWords]
  rw [HypSampler, width]
  refine ⟨fun {m _} G χ => IsShortDual G.mat (MatrixInMemory.mat χ) ((12 * m) ^ 2), ?stores, ?samples⟩
  case stores =>
    intro m κ hm hκ G form
    have vegas := (first m κ hm hκ G form).2.1
    exact ⟨vegas.toLasVegasIn, vegas.qubits.used⟩
  intro I valid hD κ₀ κ hκ₀ _ b ε S c χ hb hS hc hε short
  let p : InstInp e₀ := ⟨I, valid, hD, κ₀, κ, b, ε, S, c, χ, hκ₀, hb, hS, hc, hε, hb ▸ short⟩
  obtain ⟨qubits, T, le, halts, renders⟩ := (H p).2.2 (C₀ + 81 + C₁ + (e₀ + 1)) (by omega)
  obtain ⟨ν, law, near, -⟩ := ht.law _ (draws p)
  have steps := Nat.le_floor le
  refine ⟨(halts.mono steps).endsWithin, fun fuel r hr _ => Nat.cast_le.2 (Nat.le_floor (qubits fuel r hr)),
    fun A => ?_⟩
  have written := renders.law (.step_bind (.step_bind (.step_bind (.step_bind (.step_bind law))))) (· 0 ∈ A)
  have close := (PMF.abs_pr_sub_le_tv _ _ A).trans near
  rw [← law_instDraw valid (MatrixInMemory.mat χ)]
  exact (halts.outputWeight_eq steps _).symm ▸ written ▸ close

namespace Sieve

/-! ## The algorithm of Corollary 5.3 as a subroutine -/

/-- The algorithms `u q` execute the circuit of Corollary 5.3. -/
structure UnitServer (u : ∀ q, Alg runSig (unitsSig.Answer q)) : Prop where
  served : Served (S := unitsSig) UnitsQuery.Valid (fun _ q => UnitsOk q.G) u (fun q => parN q.r q.R + 1)
    fun q => parN q.r q.R + 1
  runs : ∃ τ, ∀ q, q.Valid → ∃ F ∈ IntLat.amplifying q, ∃ J out, u q = Stream.run J out ∧ J.RunsUnder τ out F ∧
    J.law.map out = q.law
  idle : ∀ q, ¬q.Valid → u q = .stuck

theorem exists_unitServer : ∃ u, UnitServer u := by
  have hq : Poly (.asked unitsSig UnitsQuery.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  obtain ⟨J, out, feas, sized, small, τ, after⟩ := IntLat.exists_runsOn (Γ := .asked unitsSig UnitsQuery.Valid)
    (X := fun i : IntLat.AmplifyPar => IntLat.UnitsData i.r i.β i.p.1) (N := fun i => parN i.r i.p.1)
    (R := fun i x => amplifyTrial i.β i.p.1 i.p.2 x.G x.W) IntLat.ctrial_amplify
    (PolyDec.intSub IntLat.poly_ranked.1.weaken).list (par := fun q => q.2.par) (UnitsQuery.polyU_r hq) hq.un_leafCount
    ((UnitsQuery.poly_R hq).mk (UnitsQuery.poly_ε hq)) (x := fun q => q.2.data)
    (((UnitsQuery.poly_G hq).mk (UnitsQuery.poly_W hq)).of_enc fun _ => rfl)
  have runs q := (after q).runsOn
  have law q : (J q).law.map (out q) = q.1.law := (runs q).hasLaw.unique (amplify_spec.law q.2.unitsInput)
  obtain ⟨u, served, -, eq, idle⟩ := exists_served (S := unitsSig) (ans := fun _ q => UnitsOk q.G) (ans₀ := ⊤)
    (L := fun _ => Set.univ) (M := fun q => parN q.r q.R + 1) (W' := fun q => parN q.r q.R + 1) feas sized
    (small.mono fun q _ hl => (runs q).hasLaw.mem_support.1 hl) (fun _ => le_rfl) (fun _ => le_rfl) 0
    (fun q l hl => q.2.unitsOk l (law q ▸ hl)) (fun _ _ _ => trivial) fun _ => trivial
  exact ⟨u, served, ⟨τ, fun q valid =>
    ⟨_, ⟨valid.data, rfl, rfl⟩, _, _, eq ⟨q, valid⟩, after ⟨q, valid⟩, law ⟨q, valid⟩⟩⟩, idle⟩

variable {t : ∀ q, Alg runSig (drawSig.Answer q)} {u : ∀ q, Alg runSig (unitsSig.Answer q)}

theorem UnitServer.outLaw (hu : UnitServer u) {q : UnitsQuery} (h : q.Valid) : (u q).OutLaw q.law := by
  obtain ⟨-, -, J, out, run, -, law⟩ := hu.runs.choose_spec q h
  exact run ▸ law ▸ J.outLaw_run out

theorem UnitServer.answersOn (hu : UnitServer u) : AnswersOn (S := unitsSig) IntLat.amplifying u :=
  have ⟨_, runs⟩ := hu.runs
  .of_runs fun q => (em q.Valid).symm.imp (hu.idle q) fun valid =>
    have ⟨F, mem, J, out, run, runs, _⟩ := runs q valid
    ⟨F, mem, J, out, run, runs⟩

/-! ## The algorithm of Theorem 1.1 -/

private theorem subst_frame {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) : (frame G).subst (either t u) =
    ((prepare G).subst t).bind fun X => retry ((lines G X).subst u) := by
  simp only [frame, bind_eq, subst, inl, inr, subst_subst]
  rfl

section
variable {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} (hu : UnitServer u) (hm : 1 ≤ m) (hG : IsRotation G)
include hu hm hG

private theorem sure_lines (hX : IsShortDual G X ((12 * m) ^ 2)) :
    ((lines G X).subst u).Sure runLaws.ans fun o => ∀ U ∈ o, Uᵀ * G * U = 1 := by
  rintro _ ⟨l, out, mark⟩ U found
  obtain rfl := out_step.1 mark
  have spec := summands_spec hm hG.isForm hX one_half_pos one_half_lt_one
  exact orthonormal_of_generators hG.isForm (spec.sure l ((hu.outLaw spec.valid).sure l out)) found

/-- An execution fails with probability at most `1/2`, as the list of all indecomposable unimodular summands consists of
`m` summands of rank one. -/
private theorem prob_lines (hX : IsShortDual G X ((12 * m) ^ 2)) :
    ((lines G X).subst u).prob runLaws (· = none) ≤ 1 / 2 := by
  have spec := summands_spec hm hG.isForm hX one_half_pos one_half_lt_one
  set μ := (summandsQuery G X (1 / 2)).law
  have fails : (μ.map generators).prob {none} ≤ 1 / 2 :=
    calc (μ.map generators).prob {none} = μ.prob (generators ⁻¹' {none}) := PMF.pr_map ..
      _ ≤ μ.prob {l | UnitsAll G l}ᶜ :=
        PMF.pr_le_of_support fun l hl none all => hG.generators_ne_none (spec.sure l hl) all none
      _ ≤ 1 / 2 := by
        have complete : 1 - ((1 / 2 : ℚ) : ℝ) ≤ μ.prob {l | UnitsAll G l} := spec.complete
        rw [PMF.pr_compl]
        push_cast at complete
        linarith
  have law := (hu.outLaw spec.valid).map (generators (m := m))
  refine law.prob (· = none) |>.trans_le ?_
  rw [ ← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
  exact (ENNReal.ofReal_le_ofReal fails).trans_eq (by simp)

theorem sure_frame (ht : Server t) :
    ((frame G).subst (either t u)).Sure runLaws.ans fun U => IsUnit U ∧ Uᵀ * G * U = 1 :=
  subst_frame G ▸ (ht.sure_prepare hm).bind fun _ hX => .retry fun _ out =>
    have orthonormal := sure_lines hu hm hG hX _ out _ rfl
    ⟨isUnit_of_orthonormal orthonormal, orthonormal⟩

end

/-- Theorem 1.1: the expected number of steps and the number of qubits. -/
theorem timed_frame (ht : Server t) (hu : UnitServer u) {Γ : Ctx} {m : Γ.ι → ℕ}
    {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} (hm : PolyU Γ m) (hG : Poly Γ G) (pos : ∀ i, 1 ≤ m i)
    (rot : ∀ i, IsRotation (G i)) : Timed Γ runLaws (fun i => (frame (G i)).subst (either t u))
      (fun i => parN (m i + 1) (145 * m i ^ 2) + 1 + (parN (m i) (144 * m i ^ 2) + 1))
      fun i => parN (m i + 1) (145 * m i ^ 2) + 1 + (parN (m i) (144 * m i ^ 2) + 1) := by
  let Δ := Γ.ext _ fun i => ((prepare (G i)).subst t).Out runLaws.ans
  have short (p : Δ.ι) : IsShortDual (G p.1) p.2.1 ((12 * m p.1) ^ 2) := ht.sure_prepare (pos _) _ p.2.2
  have query : Poly Δ fun p => summandsQuery (G p.1) p.2.1 (1 / 2) :=
    IntLat.poly_summandsQuery hm.weaken hG.weaken .var (.const _)
  have dual := ht.timed_prepare hm hG pos fun i => (rot i).isForm
  have units := (hu.served.call query fun p =>
    (summands_spec (pos _) (rot _).isForm (short p) one_half_pos one_half_lt_one).valid).mean
  have first i : (parN (m i + 1) (145 * m i ^ 2) + 1 : ℝ) ≤ _ + (parN (m i) (144 * m i ^ 2) + 1) :=
    le_add_of_nonneg_right (by positivity)
  have second i : (parN (m i) (144 * m i ^ 2) + 1 : ℝ) ≤ parN (m i + 1) (145 * m i ^ 2) + 1 + _ :=
    le_add_of_nonneg_left (by positivity)
  simp only [subst_frame]
  refine .bind (fun _ _ => id) (dual.mono first first) (.retry ?_ fun p => prob_lines hu (pos _) (rot _) (short p))
  exact (units.mono (second ·.1) (second ·.1)).bind (fun _ _ => id) (.step _ (.generators hm.weaken⁺ .var))

/-- The two kinds of calls of the algorithm. -/
theorem answersOn_frame (ht : Server t) (hu : UnitServer u) :
    AnswersOn (S := drawSig ⊞ unitsSig) (Sum.rec Draw.runs IntLat.amplifying) (either t u) (Sum.elim 0 1) :=
  ht.answersOn.add (hu.answersOn.numbered 1) fun _ _ => zero_ne_one

end Sieve

/-- Theorem 1.1 on the machine. -/
theorem IntLat.thm_rotations : ∃ᵈ (P : Resumed) (C : ℕ), ∀ N, Allows C N → ThmRotations P.prog N := by
  obtain ⟨t, ht⟩ := exists_server
  obtain ⟨u, hu⟩ := exists_unitServer
  let Rotations := {p : Σ m, Matrix (Fin m) (Fin m) ℤ // 1 ≤ p.1 ∧ IsRotation p.2}
  have hG := Poly.given (x := fun p : Rotations => p.1.2)
  have hm := hG.enum_of_matrix.un
  obtain ⟨P, C, books, H⟩ := exists_vegasRuns (answersOn_frame ht hu) (u := fun p : Rotations => frame p.1.2)
    (timed_frame ht hu hm hG (·.2.1) (·.2.2))
    ((gauge_copies_decoder hm _ same_rank).add (gauge_copies_units hm (·.2.1) _ same_rank))
    fun p => sure_frame hu p.2.1 p.2.2 ht
  exact ⟨P, C, fun N allows => ⟨books, fun m hm G rot => (H ⟨⟨m, G⟩, hm, rot⟩ C le_rfl).mono (allows.given hm G)⟩⟩

end QL
