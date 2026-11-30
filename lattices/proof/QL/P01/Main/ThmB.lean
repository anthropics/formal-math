/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Programs.Performed
public import QLStatement.P01.Ends
import QL.P01.Decode.Lattice.VJ
import QL.Lattice.Filtration.NdMax
import QL.Lattice.Gauss.Mass.Basic

/-! # Corollary 13.2 and Theorem B (b), (c), (d) on the trusted machine

ONE program for each part; it is told the number `κ` of machine words of the input. -/

public section

namespace QL

open Alg Machine Euclid

/-- If no event is more likely for `t` than for `ν`, up to `ε`, the program draws from `ν` up to `ε`. -/
private theorem Long.Runs.samplesWithin {α β : Type} [Enc α] [Enc β] [Enc.Injective β] {s κ T levels} {x : α}
    {t : Alg runSig β} (h : Runs s κ (enc x) (t.bind fun y => .pure (some y)) T levels) {ν : PMF β} {ε N : ℝ}
    (hε : 0 ≤ ε) (hν : ∀ P : β → Prop, t.prob runLaws P ≤ .ofReal (ν.prob {y | P y} + ε)) (le : T ≤ N) :
    ModuleLattices.SamplesWithin s.prog [κ] κ x N ν.prob ε := by
  intro input given
  obtain ⟨qubits, halts⟩ := h.halts input given.1 given.begins
  let p (A : Set β) : ℝ := outputWeight s.prog [κ] T input fun r : BitVec T => ∃ y ∈ A, Says r y
  have lower (A : Set β) : ν.prob A - ε ≤ p A := by
    have hit := h.le_says (m := T) (good := (· ∈ A)) given.1 given.begins (fun _ _ => id)
      (add_nonneg (PMF.pr_nonneg ..) hε)
      ((prob_bind_pure _).le.trans ((prob_mono fun y _ out => by simpa using out).trans (hν (· ∉ A))))
    linarith! [ν.pr_compl A]
  have disjoint (A : Set β) : p A + p Aᶜ ≤ 1 := by
    refine le_trans (add_le_add_right (outputWeight_mono ?_) _) (outputWeight_add_not_le _)
    rintro r ⟨y, notMem, writes⟩ ⟨y', mem, writes'⟩
    exact notMem (writes'.unique writes ▸ mem)
  refine ⟨fun fuel r hr => (qubits fuel r hr).trans le, T, T, le, le, halts, le_antisymm (outputWeight_le_one _) ?_,
    fun A => ?_⟩
  · simpa using h.le_says (m := T) (good := fun _ => True) given.1 given.begins (fun _ _ => id) le_rfl
      ((prob_bind_pure _).le.trans ((prob_eq_zero fun _ _ => by simp).le.trans zero_le))
  · have lower_compl : 1 - ν.prob A - ε ≤ p Aᶜ := by simpa [PMF.pr_compl] using lower Aᶜ
    exact abs_le.2 ⟨by linarith [lower A], by linarith [disjoint A]⟩

namespace ModuleLattices

/-- The trusted discrete Gaussian on coordinate vectors is `D_{Λ,ς,c}`. -/
theorem ModuleLattice.gauss_eq (Λ : ModuleLattice) {s : ℝ} (hs : 0 < s) {sq : ℚ} (e : s ^ 2 = sq) (c ε) :
    Λ.gauss s c = (DgsQuery.mk Λ.n Λ.r Λ.query.q c ε sq).law.prob := by
  have pos : (0 : ℝ) < sq := e ▸ pow_pos hs 2
  have exponent (x : Fin Λ.r → ℤ) : ‖latticePoint Λ.b x - rationalPoint Λ.b c‖ ^ 2 / s ^ 2 =
      quad ((sq : ℝ)⁻¹ • Λ.G.map (↑)) fun i => (x i - c i : ℝ) := by
    rw [← pt_intCast, ← map_sub, Λ.isGram.norm_pt_sq, e, map_smul, div_eq_inv_mul, ← Rat.coe_castHom, ← quad_map]
    exact congrArg (_ * quad _ ·) (funext fun i => by simp)
  funext A
  rw [ModuleLattice.gauss, funext exponent]
  exact (pr_gaussianLaw
    (gaussSummable_form ((Matrix.posDef_map_ratCast_iff.2 Λ.isGram.posDef).smul (inv_pos.2 pos)) _) A).symm

/-- The data of Corollary 13.2: the number `λ = l ≥ nd_max(Λ)` is given by `a ≥ 1` and `L = λ^(2a)`. -/
private structure Capped : Type where
  Λ : ModuleLattice
  (a : ℕ)
  (L : ℚ)
  (l : ℝ)
  one_le : 1 ≤ a
  pow_eq : l ^ (2 * a) = L
  le : determinantSmoothing (spannedLattice Λ.b) ≤ l

private theorem Capped.data (x : Capped) :
    ∃ ζ, DenseData x.Λ.n x.Λ.k x.Λ.query.q x.Λ.b (spannedLattice x.Λ.b) ζ x.a x.L x.l ∧
    determinantSmoothing (spannedLattice x.Λ.b) ≤ x.l :=
  have ⟨ζ, realizes, isModLat⟩ := x.Λ.exists_realizes
  ⟨ζ, ⟨realizes, isModLat, x.Λ.one_le, x.one_le, (x.Λ.isLat.etaDet_pos x.Λ.lattice_ne_bot).trans_le x.le,
    x.pow_eq⟩, x.le⟩

/-- The data as an input of the algorithms of Corollary 13.2. -/
private abbrev Capped.query (x : Capped) : DenseQuery := ⟨⟨x.Λ.n⟩, x.Λ.r, x.Λ.query.q, ⟨x.a⟩, x.L⟩

private theorem Capped.valid (x : Capped) : x.query.Valid :=
  have ⟨_, data, bound⟩ := x.data
  ⟨_, (data.validAt bound).1⟩

private theorem Capped.cost_le (x : Capped) : x.query.cost ≤ budget x.Λ.n (x.Λ.k + 1) := x.Λ.query_k ▸ le_rfl

private theorem valid (Λ : ModuleLattice) : Λ.query.q.Valid Λ.n Λ.k := Λ.query_k ▸ Λ.valid

section
variable {ι : Type} (Λ : ι → ModuleLattice) {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] (x : ∀ i, α i)

/-- Time is polynomial in the input `x` and in `2^(log² m_*)`. -/
private abbrev timed : Ctx := budgeted (fun i => (Λ i).n) (fun i => (Λ i).k + 1) fun i => enc (x i)

variable {Λ}

private theorem un_degree {Γ : Ctx} {Λ : Γ.ι → ModuleLattice} (h : Poly Γ fun i => (Λ i).data) :
    PolyU Γ fun i => (Λ i).n := (Poly.filtQuery h).un_filtQuery_n (fun i => (Λ i).valid) fun i => (Λ i).one_le_k

private theorem un_rank {Γ : Ctx} {Λ : Γ.ι → ModuleLattice} (h : Poly Γ fun i => (Λ i).data) :
    PolyU Γ fun i => (Λ i).k := (Poly.filtQuery h).un_filtQuery_k.congr fun i => congrArg UnaryNumber.mk (Λ i).query_k

private theorem poly_query {Γ : Ctx} {x : Γ.ι → Capped} (hΛ : Poly Γ fun i => (x i).Λ.data)
    (ha : Poly Γ fun i => List.replicate (x i).a false) (hL : Poly Γ fun i => (x i).L) : Poly Γ fun i => (x i).query :=
  .denseQuery_mk (un_degree hΛ) (FiltQuery.poly_q (.filtQuery hΛ)) (ha.of_enc fun _ => enc_replicate_false _) hL

/-- One program carries out the algorithms `t i`: it computes `n`, `k` and the bound for its steps from the input. -/
private theorem exists_runsAll {t : ∀ i, Alg runSig (Option (β i))}
    (reads : Poly (.given x) x → Poly (.given x) fun i => (Λ i).data)
    (prompt : Poly (timed Λ x) x → Long.Prompt (timed Λ x) t) : ∃ᵈ (s : Long.Source) (C : ℕ),
      Long.RunsAll (fun i => (Λ i).n) (fun i => (Λ i).k + 1) x t (fun i => enc ((Λ i).n, (Λ i).k)) s C :=
  have ⟨s, C, runs⟩ := (prompt polyT_budgeted).carries (fun i => (Λ i).one_le_n) (fun _ => Nat.le_add_left ..) 1
    (reads .given).ringDegree (un_rank (reads .given)).toPoly.nat_succ (fun _ => le_rfl) (fun _ => (one_mul _).ge)
    (.of_enc (p := fun i => ((Λ i).n, (Λ i).k)) fun (n, k) => (n, k + 1))
  ⟨s, C, runs C le_rfl⟩

end

/-! ## The lower bound `𝖫` of Theorem B (c) is verified classically (the remark after Example 13.3) -/

/-- The computation of the number `𝖫²` of Theorem B (c) (`exists_cvpBound`); it asks at most `k + 1` queries. -/
@[expose, reducible] noncomputable def boundProblem :
    FiltProblem (fun p : Σ Λ : ModuleLattice, Fin Λ.r → ℚ => type_of% (p.1.data, p.2)) fun _ => ℚ where
  n p := p.1.n
  k p := p.1.k + 1
  queries p := p.1.k + 1
  ρ _ := 1
  data p := (p.1.data, p.2)
  text p := cvpBound p.1.n p.1.query.q p.2
  key p := enc (p.1.n, p.1.k + 1)

theorem feasible_boundProblem : boundProblem.Feasible := by
  have input : Poly (roomy boundProblem.ρ boundProblem.data) boundProblem.data := poly_roomy
  have given : Poly (.given boundProblem.data) boundProblem.data := .given
  have query := Poly.filtQuery input.fst
  have degree := un_degree input.fst
  have queries := (un_rank input.fst).un_succ
  choose ζ realizes isModLat using fun p : Σ Λ : ModuleLattice, Fin Λ.r → ℚ => p.1.exists_realizes
  have feas := Feas.cvpBound degree (FiltQuery.poly_q query) input.snd fun p => (realizes p).valid (isModLat p)
  exact
    { oracular :=
        { queries
          brisk := feas.brisk ⟨_, queries.bd.mul (.const 3), fun p =>
            (cvpBound_wp _ (realizes p) (isModLat p) 1 1).trans_eq (by push_cast; norm_num)⟩
          within p := cvpBound_asks _ (realizes p) (isModLat p) p.1.one_le
          pos _ := Nat.le_add_left ..
          count p := (cvpBound_wp _ (realizes p) (isModLat p) 1 0).trans_eq (by simp) }
      n_pos p := p.1.one_le_n
      two_le p := Nat.succ_le_succ p.1.one_le
      room_pos _ := le_rfl
      room_le _ := Nat.one_le_two_pow
      room_le_rpow _ := Nat.cast_one.trans_le (Real.one_le_rpow one_le_two (sq_nonneg _))
      degree := given.fst.ringDegree
      rank := ⟨_, (un_rank given.fst).toPoly.nat_succ, fun _ => ⟨le_rfl, Nat.le_mul_of_pos_left _ (by norm_num)⟩,
        .of_enc id⟩ }

/-! ## The programs -/

variable [Sampler.Supplier] {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))} {T : Stopping}
  {δ : Decoder} {dgs : ∀ x : DgsQuery, Alg runSig (dgsSig.Answer x)} (hd : QL.Samples dgs)
  (drawing : SeenAs (S := dgsSig) dgs DgsQuery.Valid (@Drawing _ (settings T) δ) {0})
include hd drawing

section
variable (paper : Budgeted stop T)
include paper

/-- Theorem B (b). -/
theorem exists_sivp : ∃ᵈ (s : Long.Source) (C : ℕ), SIVP s.prog C ∧ @SIVPText _ (settings T) s.prog δ _ := by
  have hs := paper.certifies.stops
  obtain ⟨s, C, runs⟩ := exists_runsAll (Λ := id) (·.data) id fun hx =>
    hs.prompt_sivp hd (un_degree hx) (FiltQuery.poly_q (.filtQuery hx)) valid (·.one_le) pbd_budgeted
  choose ζ realizes isModLat using ModuleLattice.exists_realizes
  have solves : SIVP s.prog C := fun Λ κ hκ =>
    (runs.solvesWithin hκ (hs.noError_sivp hd (realizes Λ) (isModLat Λ) Λ.one_le)).mono le_rfl fun _ => and_assoc.2
  exact ⟨s, C, solves, (seen_both paper drawing).performsAll (served_both paper) runs
    fun Λ => (sivp_asks (realizes Λ) (isModLat Λ) Λ.one_le).mono Both.valid⟩

/-- Theorem B (c). A second program returns the number `𝖫²` with answers and certificates, from which it is verified by
Corollary 9.11 (b). -/
theorem exists_cvp : ∃ᵈ (s : Long.Source) (C : ℕ) (x : ReportingProg), @End.CVP _ (settings T) _ _ δ s.prog C ∧
    @End.Bound _ (settings T) _ x.prog x.verifier x.C s.prog C := by
  have hs := paper.certifies.stops
  obtain ⟨s, C, runs⟩ := exists_runsAll (ι := Σ Λ : ModuleLattice, Fin Λ.r → ℚ) (Λ := (·.1)) (fun p => (p.1.data, p.2))
    (·.fst) fun hx => hs.prompt_cvp hd (un_degree hx.fst) (FiltQuery.poly_q (.filtQuery hx.fst)) (valid ·.1)
      (·.1.one_le) pbd_budgeted hx.snd
  obtain ⟨x, solved⟩ := feasible_boundProblem.exists_solver paper.certifies
  choose ζ realizes isModLat using ModuleLattice.exists_realizes
  have asks Λ τ := cvp_asks τ (realizes Λ) (isModLat Λ) Λ.one_le
  have solves : CVP s.prog C := fun Λ τ κ hκ => by
    refine (runs.solvesWithin (i := ⟨Λ, τ⟩) hκ (hs.noError_cvp hd (realizes Λ) (isModLat Λ) Λ.one_le τ)).mono le_rfl ?_
    rintro y ⟨L, sq_eq, close⟩
    refine ⟨L, close.nonneg, sq_eq, close.le_dist, close.dist_le, ?_, ?_, close.closest⟩
    · simpa only [Λ.rk_lattice] using! close.ratio
    · simpa only [Λ.rk_lattice] using! close.cover
  have performs : @CVPText _ (settings T) s.prog δ _ _ :=
    ((seen_both paper drawing).performsAll (served_both paper) runs fun p => (asks p.1 p.2).mono Both.valid).imp
      fun _ performs Λ τ => performs ⟨Λ, τ⟩
  have verified : BoundVerified s.prog C x.prog x.verifier x.C := fun Λ τ => by
    obtain ⟨l, le_dist, computed, returned⟩ := exists_cvpBound τ (realizes Λ) (isModLat Λ)
    refine ⟨l, le_dist, fun κ hκ => ⟨?_, solved.solvesVerifiably (i := ⟨Λ, τ⟩) paper.certifies hκ computed⟩⟩
    exact runs.solvesWithin (i := ⟨Λ, τ⟩) hκ
      (hs.noError hd Λ.one_le (asks Λ τ) returned (cvp_prob τ (realizes Λ) (isModLat Λ)))
  have queries : @BoundText _ (settings T) x.prog x.verifier _ :=
    (solved.queries paper fun _ _ => id).imp fun _ queries Λ t κ _ => queries ⟨Λ, t⟩ κ
  exact ⟨s, C, x, ⟨solves, performs⟩, verified, queries⟩

end

/-- Theorem B (d), on the machine. -/
theorem exists_dgs : ∃ᵈ (s : Long.Source) (C : ℕ), @End.DGS _ (settings T) δ s.prog C := by
  let query (p : Σ Λ : ModuleLattice, (Fin Λ.r → ℚ) × ℚ × ℚ) : DgsQuery :=
    ⟨p.1.n, p.1.r, p.1.query.q, p.2.1, p.2.2.1, p.2.2.2⟩
  let ι := {p // (query p).Valid}
  let u (p : ι) := (ask (S := dgsSig) (query p.1)).bind fun y => .pure (some y)
  obtain ⟨s, C, runs⟩ := exists_runsAll (Λ := fun p : ι => p.1.1) (fun p => (p.1.1.data, p.1.2))
    (t := fun p => (u p).subst dgs) (·.fst) fun hx => (hd.prompt _ (fun p : ι => query p.1) (fun p : ι => p.2)
      (Poly.dgsQuery_mk hx.fst.ringDegree (FiltQuery.poly_q hx.fst.filtQuery) hx.snd.fst hx.snd.snd.fst
        hx.snd.snd.snd)
      (pbd_budgeted.of_le fun p : ι => p.1.1.query_k ▸ le_rfl)).map (.some .var)
  have input {Λ c ε sq l} ε_pos ε_le sq_eq wide : (query ⟨Λ, c, ε, sq⟩).Valid :=
    isDgsInput_iff.1 ⟨Λ, c, ε, sq, l, rfl, ε_pos, ε_le, sq_eq, wide⟩
  have performs := drawing.performsAll (ans := ⊤) (fun _ _ _ _ => trivial) runs
    fun p => .bind (.ask p.2) fun _ _ => .pure
  refine ⟨s, C, fun Λ c ε sq l κ ε_pos ε_le sq_eq wide hκ => ?_, performs.imp
    fun _ performs Λ c ε sq l κ ε_pos ε_le sq_eq wide => performs ⟨_, input ε_pos ε_le sq_eq wide⟩ κ⟩
  have valid := input (c := c) ε_pos ε_le sq_eq wide
  obtain ⟨_, run, le⟩ := runs.choose_spec ⟨_, valid⟩ κ
  rw [Λ.gauss_eq (Λ.pos_of_wide wide) sq_eq c ε]
  refine run.samplesWithin (Rat.cast_nonneg.2 ε_pos.le) (fun E => (hd.law _ valid _).trans ?_) (le hκ)
  exact prob_ask_le (L := dgsLaws) fun μ hμ => (μ.pr_le_add_tv _ _).trans (add_le_add_right (hμ.2 valid) _)

/-- Corollary 13.2 (a), on the machine. -/
theorem exists_shortVectors : ∃ᵈ (s : Long.Source) (C : ℕ), @End.ShortVectors _ (settings T) _ δ s.prog C := by
  choose ζ data bound using Capped.data
  obtain ⟨s, C, runs⟩ := exists_runsAll (Λ := Capped.Λ) (fun x => (x.Λ.data, List.replicate x.a false, x.L))
    (t := fun x => x.query.short.subst dgs) (·.fst) fun hx => hd.serves_short.prompt (timed ..) Capped.query
      Capped.valid (poly_query hx.fst hx.snd.fst hx.snd.snd :) (pbd_budgeted.of_le Capped.cost_le)
  have asks x := shortVectors_asks (data x) (bound x)
  have solves : ShortVectors s.prog C := fun Λ a L l κ ha hL hl hκ => by
    let x : Capped := ⟨Λ, a, L, l, ha, hL, hl⟩
    have noError := hd.noError (asks x) (shortVectors_sure (data x)) (shortVectors_prob (data x) (bound x))
    exact (runs.solvesWithin (i := x) hκ noError).mono le_rfl fun _ => and_assoc.2
  obtain ⟨books, performs⟩ := drawing.performsAll (ans := ⊤) (fun _ _ _ _ => trivial) runs
    fun x => (asks x).mono fun _ => And.left
  exact ⟨s, C, solves, books, fun Λ a L l κ ha hL hl => performs ⟨Λ, a, L, l, ha, hL, hl⟩ κ⟩

omit [Sampler.Supplier] drawing in
private theorem prompt_close {Γ : Ctx} {x : Γ.ι → Capped} {t : ∀ i, Fin (x i).Λ.r → ℚ}
    (hx : Poly Γ fun i => (x i).query) (ht : Poly Γ t) (hb : PBd Γ fun i => budget (x i).Λ.n ((x i).Λ.k + 1)) :
    Long.Prompt Γ fun i => (closeVector (x i).Λ.n (x i).Λ.query.q (x i).a (x i).L (t i)).subst dgs :=
  hd.serves_close.prompt Γ (fun i => ⟨(x i).query, t i⟩) (fun i => (x i).valid) (hx.closeQuery_mk ht)
    (hb.of_le fun i => (x i).cost_le)

/-- Corollary 13.2 (b), on the machine. -/
theorem exists_closeVector : ∃ᵈ (s : Long.Source) (C : ℕ), @End.CloseVector _ (settings T) _ δ s.prog C := by
  choose ζ data bound using Capped.data
  obtain ⟨s, C, runs⟩ := exists_runsAll (ι := Σ x : Capped, Fin x.Λ.r → ℚ) (Λ := (·.1.Λ))
    (fun p => (p.1.Λ.data, List.replicate p.1.a false, p.1.L, p.2))
    (·.fst) fun hx => prompt_close hd (poly_query hx.fst hx.snd.fst hx.snd.snd.fst) hx.snd.snd.snd pbd_budgeted
  have asks x t := closeVector_asks (data x) (bound x) t
  have solves : CloseVector s.prog C := fun Λ a L l t κ ha hL hl hκ => by
    let x : Capped := ⟨Λ, a, L, l, ha, hL, hl⟩
    have noError := hd.noError (asks x t) (closeVector_sure (data x) t) (closeVector_prob (data x) (bound x) t)
    exact runs.solvesWithin (i := ⟨x, t⟩) hκ noError
  obtain ⟨books, performs⟩ := drawing.performsAll (ans := ⊤) (fun _ _ _ _ => trivial) runs
    fun p => (asks p.1 p.2).mono fun _ => And.left
  exact ⟨s, C, solves, books, fun Λ a L l t κ ha hL hl => performs ⟨⟨Λ, a, L, l, ha, hL, hl⟩, t⟩ κ⟩

end ModuleLattices

end QL
