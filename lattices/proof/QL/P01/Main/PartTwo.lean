/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Main.ThmB
import QL.P01.NTRU.RankTwo
import QL.P01.LS15.Main
import QL.P01.SIS.Text
import QL.P01.NTRU.Text
import QL.P01.KEM.InRange
import QL.P01.Claims.AnyText
import QL.P01.Text.Abstract
import QL.P01.Claims.Numbers.Rates
public import QLStatement.P01.Side.NTRU.UniqueSVP
public import QL.P01.Main.Search

/-! # Theorems 9.1, B, C, D from Corollary 9.9; Theorem D (b) and Proposition 13.5 (a) from Corollary 9.9 and
Theorem B (b) -/

public section

namespace QL

open Machine MLWE Sampler

/-- A program that is told parameters of its input, the bound for its steps and qubits, and the constant in that
bound. -/
structure ToldProg (T : Type) : Type where
  source : Source
  steps : T
  C : ℕ

namespace ModuleLattices

section
open Euclid (IsModLat IsDenseLine)
open Crypto

/-- PAPER. Definition 9.3, lines: the lines of a module lattice that is given by its data are the lines of `(M, ζ)`. -/
theorem isLine_iff {Λ : ModuleLattice} {ζ} (hq : Λ.query.q.Realizes Λ.b (spannedLattice Λ.b) ζ) {k}
    (hM : IsModLat Λ.n k (spannedLattice Λ.b) ζ) {L} : Λ.IsLine L ↔ Euclid.IsLine Λ.n ζ L (spannedLattice Λ.b) := by
  refine ⟨fun h => ⟨hM.isSubmod_of_le h.le fun x hx => ?_, ⟨h.le, h.saturated⟩, h.rank⟩,
    fun h => ⟨h.le, h.isSat.mem, fun x => ?_, h.rk_eq⟩⟩
  · obtain ⟨y, -, rfl⟩ := (lat_eq_latOf _).le (h.le hx)
    rw [← pt_intCast] at hx ⊢
    exact hq.zeta _ ▸ (h.submodule _).1 hx
  · rw [show rationalPoint Λ.b _ = _ from hq.zeta x]
    refine ⟨h.apply_mem, fun mem => ?_⟩
    obtain ⟨_, hy, same_image⟩ := Euclid.mem_act.1 (h.act_eq.ge mem)
    exact ζ.injective same_image ▸ hy

/-- The lines of a module lattice of rank two, in the words of Corollary 13.6. -/
private theorem exists_two (Λ : ModuleLattice) (hk : Λ.k = 2) : ∃ ζ, IsModLat Λ.n 2 (spannedLattice Λ.b) ζ ∧
    (∀ L, Λ.IsLine L ∧ normalizedDet L < normalizedDet (spannedLattice Λ.b) ↔
      IsDenseLine Λ.n ζ L (spannedLattice Λ.b)) ∧ (Λ.NoDenseLine ↔ Euclid.Semistable (spannedLattice Λ.b)) := by
  obtain ⟨ζ, hq, hM⟩ := Λ.exists_realizes
  rw [hk] at hM
  refine ⟨ζ, hM, fun L => ?_, ?_⟩ <;> simp only [ModuleLattice.NoDenseLine, isLine_iff hq hM]
  exacts [⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩, hM.semistable_iff_lines.symm]

variable {P V : Prog Empty Empty} {C : ℕ}

/-- Theorem D (b): Corollary 13.6 (c) with Corollary 9.9. -/
theorem Filtration.rankTwo (hP : Filtration P V C) (hV : Verifier V C) : RankTwo P V C where
  solves Λ κ hk hκ := (hk ▸ hP Λ κ hκ :).mono le_rfl fun o ⟨⟨_, filtration⟩, certified⟩ => by
    obtain ⟨ζ, hM, dense, semistable_iff⟩ := exists_two Λ hk
    obtain ⟨L, three, line⟩ | ⟨two, lines⟩ := hM.chain_two filtration
    · obtain ⟨B₀, _, head, -, rest⟩ := List.map_eq_cons_iff.1 three
      obtain ⟨B, _, rfl, rfl, last⟩ := List.map_eq_cons_iff.1 rest
      obtain ⟨B₂, rfl, -⟩ := List.map_eq_singleton_iff.1 last
      exact .inl ⟨B₀, B, B₂, head, fun L' => ((dense L').trans (line.only L')).symm⟩
    · refine .inr ⟨semistable_iff.2 (hM.semistable_iff_lines.2 lines), ?_, certified⟩
      simpa using congrArg List.length two
  time := hV.time
  sound Λ Y w hk two_terms has_line := hV.only Λ Y w fun filtration => by
    obtain ⟨ζ, hM, -, semistable_iff⟩ := exists_two Λ hk
    obtain ⟨L, three, -⟩ | ⟨-, lines⟩ := hM.chain_two filtration
    · simpa [two_terms] using congrArg List.length three
    · exact has_line (semistable_iff.2 (hM.semistable_iff_lines.2 lines))
  semistable Λ hk :=
    have ⟨_, _, _, semistable_iff⟩ := exists_two Λ hk
    semistable_iff

/-- If there is a dense line, the algorithm of Theorem D (b) returns the densest submodule of rank one. -/
private theorem RankTwo.densest (h : RankTwo P V C) {Λ : ModuleLattice} {ζ κ} (hk : Λ.k = 2) (hκ : 1 ≤ κ)
    (hq : Λ.query.q.Realizes Λ.b (spannedLattice Λ.b) ζ) (hM : IsModLat Λ.n 2 (spannedLattice Λ.b) ζ)
    (dense : ¬Λ.NoDenseLine) :
    SolvesWithin P κ Λ.data (steps C Λ.n 2 κ) fun o : List (List (Fin Λ.r → ℤ)) × List Bool =>
      ∃ B₀ B B₂, o.1 = [B₀, B, B₂] ∧ Euclid.IsDensest Λ.n ζ (sublattice Λ.b B) (spannedLattice Λ.b) := by
  refine (h.solves Λ κ hk hκ).mono le_rfl ?_
  rintro o (⟨B₀, B, B₂, e, middle⟩ | ⟨none, -⟩)
  · obtain ⟨line, lt⟩ := (middle _).1 rfl
    exact ⟨B₀, B, B₂, e, hM.isDensest ⟨(isLine_iff hq hM).1 line, lt⟩⟩
  · exact absurd none dense

/-- The abstract, rank two. -/
theorem RankTwo.densestInRankTwo (h : RankTwo P V C) : DensestInRankTwo P C := fun a κ Λ degree ha hk hκ => by
  obtain ⟨ζ, hq, hM⟩ := Λ.exists_realizes
  rw [hk] at hM
  refine ⟨ζ, hq, fun L densest lt => ?_⟩
  have ne : L ≠ ⊥ := (hM.isLat.mono densest.le).rk_eq_zero_iff.not.1 (densest.rk_eq ▸ hM.pos.ne')
  have unstable (semistable : Euclid.Semistable (spannedLattice Λ.b)) : False :=
    lt.not_ge ((hM.semistable_iff.1 semistable).2 _ densest.toIsSubmod ne)
  obtain ⟨X, line, -⟩ := hM.exists_denseLine unstable
  refine (h.densest hk hκ hq hM (mt (h.semistable Λ hk).1 unstable)).mono
    (degree ▸ steps_le_quasiSteps (k := 1) κ ha (pow_zero a).ge le_rfl) fun _ ⟨B₀, B, B₂, chain, found⟩ => ?_
  exact ⟨B₀, B, B₂, chain, (hM.eq_of_isDensest line found).trans (hM.eq_of_isDensest line densest).symm⟩

/-- Text after Corollary 13.6: the algorithm of Theorem D (b) solves `γ`-wc-uSVP_mod and certifies `γ(M) ≤ 1`. -/
theorem RankTwo.uniqueSVP (h : RankTwo P V C) : UniqueSVP P V C := fun Λ κ hk hκ => by
  obtain ⟨ζ, hq, hM⟩ := Λ.exists_realizes
  rw [hk] at hM
  have gap_le : Λ.NoDenseLine ↔ Euclid.gap Λ.n ζ (spannedLattice Λ.b) ≤ 1 :=
    (h.semistable Λ hk).trans hM.semistable_iff_gap_le
  have densest (large : 1 < Euclid.gap Λ.n ζ (spannedLattice Λ.b)) := h.densest hk hκ hq hM (mt gap_le.1 large.not_ge)
  refine ⟨ζ, hq, densest, fun γ hγ short => densest (hγ.trans_le (hM.le_gap (one_pos.trans hγ) short)),
    fun small => (h.solves Λ κ hk hκ).mono le_rfl ?_, fun Y w hY large =>
      h.sound Λ Y w hk hY (mt gap_le.1 large.not_ge)⟩
  rintro o (⟨B₀, B, B₂, -, dense⟩ | ⟨-, certified⟩)
  · exact absurd ((dense _).1 rfl).2 (gap_le.2 small _ ((dense _).1 rfl).1).not_gt
  · exact certified

/-- The factor `γ` is large, and vectors as in Theorem B (b) solve Mod-GIVP. -/
theorem ModuleLattice.solvesGIVP_of_short (Λ : ModuleLattice) {f α ε : ℝ} (hN : 9 ≤ Λ.r) (hα : 0 < α)
    (hf : α ≤ f / √Λ.n) (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    √8 * Λ.r ≤ LS15.gamma Λ.n Λ.k f α ∧ 3 / 2 * Phi Λ.r ≤ √8 * Λ.r ∧ ∀ y, Λ.IsFull y →
      (∀ j : Fin y.length, ‖latticePoint Λ.b y[j]‖ ≤ Phi Λ.r * successiveNormalizedDet (spannedLattice Λ.b) (j + 1)) →
        Λ.SolvesGIVP ε (LS15.gamma Λ.n Λ.k f α) y := by
  have rank : Λ.r = Λ.n * Λ.k := Λ.rank.trans (mul_comm ..)
  obtain ⟨large, wide⟩ := LS15.le_gamma hα (rank ▸ hN) hf
  exact ⟨rank ▸ large, rank ▸ wide, fun y full short =>
    LS15.isGIVP_of_le Λ.isLat (Λ.rk_lattice.trans rank) (full.1.trans rank) hα (rank ▸ hN) hf hε hε'
      (fun _ => (lat_eq_latOf _).ge ⟨_, trivial, rfl⟩) full.2
      fun j => (short j).trans_eq (congrArg (fun m => Phi m * _) rank)⟩

/-- Proposition 13.5 (a): the algorithm of Theorem B (b) solves Mod-GIVP. -/
theorem SIVP.covered (hP : SIVP P C) : LS15.Covered P C := fun Λ _ _ _ κ hN hα hf hε hε' hκ =>
  have ⟨large, wide, solves⟩ := Λ.solvesGIVP_of_short hN hα hf hε hε'
  ⟨large, wide, (hP Λ κ hκ).mono le_rfl fun y ⟨full, short⟩ => solves y full fun j => (short j).1⟩

open LS15 in
/-- PAPER. Proposition 13.5 (a) with the hypotheses as printed, for the algorithm of Theorem B (b); `ε ≤ 1/2` covers
`ε = N^(-ω(1))`. -/
theorem SIVP.covered_printed (hP : SIVP P C) :
    ∀ f, IsOmegaSqrtLog f → ∀ (Λ : ModuleLattice) (q κ : ℕ) (α ε : ℝ), InRange Λ.k q (f Λ.n) α → 9 ≤ Λ.r → 0 < ε →
      ε ≤ 1 / 2 → 1 ≤ κ → α ≤ f Λ.n / √Λ.n → √8 * Λ.r ≤ gamma Λ.n Λ.k (f Λ.n) α ∧ 3 / 2 * Phi Λ.r ≤ √8 * Λ.r ∧
        SolvesWithin P κ Λ.data (steps C Λ.n (Λ.k + 1) κ) (Λ.SolvesGIVP ε (gamma Λ.n Λ.k (f Λ.n) α)) :=
  fun _ _ Λ _ κ α ε range nine hε hε' hκ rate => hP.covered Λ _ α ε κ nine range.pos rate hε hε' hκ

end

/-- The inputs of Theorem D (a). -/
private structure Kernel : Type where
  (a d k q : ℕ)
  A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)
  one_le : 1 ≤ d
  lt : d < k
  two_le : 2 ≤ q

private theorem un_sizes {Γ : Ctx} {x : Γ.ι → Kernel} (hA : Poly Γ fun i => (x i).A) :
    (PolyU Γ fun i => 2 ^ (x i).a) ∧ (PolyU Γ fun i => (x i).d) ∧ PolyU Γ fun i => (x i).k :=
  have row := hA.matrix_app (j := fun i => ⟨0, (x i).one_le⟩) (.const (0 : ℕ))
  ⟨(row.app (j := fun i => ⟨0, (x i).lt.pos⟩) (.const (0 : ℕ))).cyc_degree, hA.enum_of_matrix.un, row.un_dim⟩

/-- Theorem D (a), on the machine. -/
theorem exists_solution [Supplier] {stop T δ dgs} (paper : Budgeted stop T) (samples : QL.Samples dgs)
    (drawing : SeenAs (S := dgsSig) dgs DgsQuery.Valid (@Drawing _ (settings T) δ) {0}) :
    ∃ᵈ (s : Long.Source) (C : ℕ), @End.Solution _ (settings T) δ s.prog C := by
  have hs := paper.certifies.stops
  have input : Poly (budgeted (2 ^ ·.a) (·.k + 1) fun x : Kernel => enc (x.q, x.A)) fun x => (x.q, x.A) :=
    polyT_budgeted
  obtain ⟨degree, rows, columns⟩ := un_sizes input.snd
  obtain ⟨degree', -, columns'⟩ := un_sizes (Poly.given (x := fun x : Kernel => (x.q, x.A))).snd
  obtain ⟨s, C, runs⟩ := (SIS.prompt_solve hs samples degree input.fst rows columns input.snd (·.one_le) (·.lt)
    (·.two_le) pbd_budgeted).carries (key := fun x => enc (2 ^ x.a, x.k)) (fun _ => Nat.one_le_two_pow)
    (fun _ => Nat.le_add_left ..) 1 degree'.toPoly columns'.toPoly.nat_succ (fun _ => le_rfl) (fun _ => (one_mul _).ge)
    (.of_enc (p := fun x : Kernel => (2 ^ x.a, x.k)) fun (n, k) => (n, k + 1))
  replace runs := runs C le_rfl
  obtain ⟨books, performs⟩ := (seen_both paper drawing).performsAll (served_both paper) runs
    fun x => (SIS.find_abides x.one_le x.lt x.two_le x.A).asks.mono Both.valid
  have solves : SIS.Solves s.prog (16 * C) := fun a d k q A κ hd hk hq hκ =>
    (runs.solvesWithin (i := ⟨a, d, k, q, A, hd, hk, hq⟩) hκ (SIS.noError_solve hs samples hd hk hq A)).mono
      (steps_succ_le Nat.one_le_two_pow hk.pos hκ) fun _ => id
  exact ⟨s, 16 * C, solves, solves.nearMinkowski, inferInstance, books, quickWidths,
    fun a d k q A κ hd hk hq => performs ⟨a, d, k, q, A, hd, hk, hq⟩ κ⟩

/-- The programs of Part 2. -/
structure Programs : Type where
  filtration : CheckedProg
  (decoder lister secretLister bound : ReportingProg)
  (sivp cvp dgs short close solution line normalForm : Long.Source × ℕ)
  (searcher sis : ToldProg (ℕ → ℕ → ℕ → ℕ → ℕ))

/-- The programs of the machine and their constant. -/
@[expose] def _root_.QL.ReportingProg.verified (x : ReportingProg) : End.Verified := ⟨⟨x.prog, x.C⟩, x.verifier⟩

@[inherit_doc ReportingProg.verified, expose] def _root_.QL.ToldProg.timed {T : Type} (x : ToldProg T) : End.Timed T :=
  ⟨⟨x.source.long, x.C⟩, x.steps⟩

/-- The families of programs: Corollary 9.11, Module-LWE, ML-KEM and ML-DSA. -/
structure Families : Type 1 where
  answering : Common.PolyOracleProgram → End.Verified
  moduleKey : ℕ → ℕ → ℕ → End.Quasi
  moduleList : ℕ → ℕ → ℚ → End.Quasi
  (keys messages signingKeys : ℕ → End.Quasi)

/-- Their trusted statements. -/
structure Families.Hold [Supplier] [Settings] (y : Families) : Prop where
  answering : ∀ A, Answering (y.answering A).P (y.answering A).V (y.answering A).C A
  moduleKey : End.ModuleKey y.moduleKey
  moduleList : End.ModuleList y.moduleList
  keys : End.KeysInFamilies y.keys
  messages : End.MessagesInFamilies y.messages
  signingKeys : End.SigningKeysInFamilies y.signingKeys

/-- The programs of Part 2, with the families `y`. -/
@[expose] def Programs.solvers (x : Programs) (y : Families) : End.Solvers where
  __ := y
  filtration := ⟨⟨x.filtration.prog, x.filtration.C⟩, x.filtration.verifier⟩
  decoding := x.decoder.verified
  bound := x.bound.verified
  list := x.lister.verified
  secret := x.secretLister.verified
  sivp := ⟨x.sivp.1.prog, x.sivp.2⟩
  cvp := ⟨x.cvp.1.prog, x.cvp.2⟩
  dgs := ⟨x.dgs.1.prog, x.dgs.2⟩
  short := ⟨x.short.1.prog, x.short.2⟩
  close := ⟨x.close.1.prog, x.close.2⟩
  solution := ⟨x.solution.1.prog, x.solution.2⟩
  normalForm := ⟨x.normalForm.1.prog, x.normalForm.2⟩
  search := x.searcher.timed
  sis := x.sis.timed
  line := ⟨x.line.1.prog, x.line.2⟩

/-- The theorems of Part 2 from Corollary 9.9, through Corollary 9.11 and Lemma 13.1; Corollary 13.2 draws its samples
by the algorithm of Theorem B (d) (`DgsJobs.samples`). -/
theorem exists_programs [Supplier] {stop T} (paper : Budgeted stop T) : ∃ᵈ x : Programs, letI := settings T
    ∃ δ, ∀ y : Families, y.Hold → End.Hold δ (x.solvers y) ∧ HoldsInRuns (x.solvers y).filtration.P := by
  have hs := paper.certifies
  obtain ⟨J, circuits⟩ := hs.stops.exists_dgsJobs
  have samples : QL.Samples (dgsDraw J) := circuits.samples hs.stops
  obtain ⟨δ, drawing⟩ := circuits.drawing paper
  obtain ⟨filtration, filters, holds⟩ := paper.exists_filters
  obtain ⟨decoder, decoding⟩ := feasible_decodingProblem.exists_solver hs
  obtain ⟨lister, list⟩ := feasible_samplesProblem.exists_solver hs
  obtain ⟨secretLister, secret⟩ := feasible_secretProblem.exists_solver hs
  obtain ⟨B₀, b₀, sivp, sivpText⟩ := exists_sivp samples drawing paper
  obtain ⟨B₁, b₁, bound, cvp, verified⟩ := exists_cvp samples drawing paper
  obtain ⟨B₂, b₂, dgs⟩ := exists_dgs samples drawing
  obtain ⟨B₃, b₃, short⟩ := exists_shortVectors samples drawing
  obtain ⟨B₄, b₄, close⟩ := exists_closeVector samples drawing
  obtain ⟨B₅, b₅, solution⟩ := exists_solution paper samples drawing
  obtain ⟨B₆, b₆, normalForm, reads⟩ := exists_normalForm hs
  obtain ⟨P₁, N₁, C₁, search, searches⟩ := exists_searchMLWE hs
  obtain ⟨P₂, N₂, C₂, sis, sisRuns⟩ := SIS.exists_moduleSIS hs.stops samples
  obtain ⟨P₃, C₃, line, lineRuns⟩ := NTRU.exists_ntruLine hs.stops
  let _ := settings T
  have lists := listMLWE_of list hs
  have families := KEM.familiesFrom30_of lists
  refine ⟨{ filtration, decoder, lister, secretLister, bound
            sivp := (B₀, b₀), cvp := (B₁, b₁), dgs := (B₂, b₂), short := (B₃, b₃), close := (B₄, b₄)
            solution := (B₅, b₅), normalForm := (B₆, b₆)
            searcher := ⟨P₁, N₁, C₁⟩, sis := ⟨P₂, N₂, C₂⟩, line := (P₃, C₃) }, δ, fun y further => ⟨?_, ?holds⟩⟩
  on_goal 1 => constructor
  any_goals dsimp only [Programs.solvers, ReportingProg.verified, ToldProg.timed]
  case holds => exact holds
  case numbers => exact ⟨quickDense, quickHalfGap, quickRadius⟩
  case filtration => exact filters
  case rankTwo => exact filters.2.1.rankTwo filters.1
  case smallRanks => exact smallRanks filters.2.1 sivp cvp.1
  case zeroError => exact findHasZeroError T
  case anyAlgorithm => exact anyAlgorithm T
  case sivp => exact ⟨sivp, sivp.covered, LS15.allRates sivp.covered, sivpText⟩
  case cvp => exact cvp
  case dgs => exact dgs
  case short => exact short
  case close => exact close
  case solution => exact solution
  case bound => exact verified
  case decoding =>
    obtain ⟨books, queries⟩ := decoding.queries paper indifferent_key_listProblem
    exact ⟨decoding_of decoding hs, inferInstance, books, quickGap, fun Λ t γ κ hγ _ => queries ⟨⟨Λ, t, γ⟩, hγ⟩ κ⟩
  case list => exact ⟨lists, families, KEM.identifiedFrom30_of lists, families.publicKeys,
    (list.queries paper indifferent_key_listProblem).imp fun _ queries p κ _ => queries p κ⟩
  case secret => exact ⟨secretMLWE_of secret hs,
    (secret.queries paper indifferent_key_listProblem).imp fun _ queries p κ _ => queries p κ⟩
  case normalForm =>
    obtain ⟨books, queries⟩ := reads.queriesRead paper fun _ _ => id
    exact ⟨normalForm, Text.abstract_mlwe normalForm, books, fun a D m q A b κ hD hm hq =>
      queries ⟨a, D, m, q, A, b, hD, hm, hq⟩ κ⟩
  case search =>
    exact ⟨search, fun a κ D m hD hm => (searches.consults a κ D m hD hm).queries paper (searches.room ..)⟩
  case sis =>
    refine ⟨sis, inferInstance, quickWidths, fun a κ d k pos lt => ?_⟩
    obtain ⟨input, output, run⟩ := sisRuns a κ d k pos lt
    exact performsTold_both paper drawing run (max_le input output) (SIS.sisText_asks pos lt)
  case line =>
    obtain ⟨books, performs⟩ := paper.trying.performsAll (fun y v => hs.stops.sure y v.1 v.2) lineRuns
      fun x => NTRU.lineText_asks x.two_le x.h
    exact ⟨line, books, fun a q h κ hq => performs ⟨a, q, h, hq⟩ κ⟩
  exacts [further.answering, further.moduleKey, further.moduleList, further.keys, further.messages,
    further.signingKeys]

end ModuleLattices

end QL
