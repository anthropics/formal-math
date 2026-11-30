/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import PaperDetails.Common.Letters
public import PaperDetails.P01.PartTwo
import QL.Papers.P01.Sis
import QL.Papers.P01.Runs
import QL.P01.Zero.Around
import QL.Papers.P01.ModuleLWE
import QL.P01.Main.PartTwo
import QL.P01.Text.Abstract
import QL.P01.Claims.Numbers.Rates
import QL.P01.NTRU.RankTwo
import QL.P01.MLWE.Lattice
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! # Paper 1: the sentences of the abstract on small ranks, from the end theorems -/

public section

namespace QL.P01

open Crypto ModuleLattices Euclid

private theorem le_quasiPolynomial {x y z c a κ : ℕ} (ha : 1 ≤ a) (hκ : 1 ≤ κ) (hc : x + y + z ≤ c) :
    (2 : ℝ) ^ (x * a ^ y) * (64 * κ) ^ z ≤ quasiPolynomial c a κ := by
  have words : (1 : ℝ) ≤ 64 * κ := mod_cast (by omega)
  unfold quasiPolynomial
  gcongr <;> first | omega | norm_num

private theorem quasiSteps_le {C b c a κ : ℕ} (ha : 1 ≤ a) (hκ : 1 ≤ κ) (hc : 576 * C ^ 3 + (8 * b + 2) + C ≤ c) :
    quasiSteps C b a κ ≤ quasiPolynomial c a κ := le_quasiPolynomial ha hκ hc

private theorem exists_programs : (∃ P V C, Verifier V C ∧ Filtration P V C) ∧ (∃ P C, SIVP P C) ∧ (∃ P C, CVP P C) ∧
    (∃ P C, NearMinkowski P C) ∧ ∃ P C, SolvesNormalForm P C := by
  obtain ⟨stop, T, paper⟩ := exists_budgeted
  have stops := paper.certifies.stops
  obtain ⟨J, circuits⟩ := stops.exists_dgsJobs
  obtain ⟨_, drawing⟩ := circuits.drawing paper
  obtain ⟨P, V, C, verifier, filtration, -⟩ := paper.filters
  obtain ⟨_, _, sivp, -⟩ := exists_sivp (circuits.samples stops) drawing paper
  obtain ⟨_, _, _, ⟨cvp, -⟩, -⟩ := exists_cvp (circuits.samples stops) drawing paper
  obtain ⟨_, _, -, near, -⟩ := exists_solution paper (circuits.samples stops) drawing
  obtain ⟨_, _, normal, -⟩ := MLWE.exists_normalForm paper.certifies
  exact ⟨⟨P, V, C, verifier, filtration⟩, ⟨_, _, sivp⟩, ⟨_, _, cvp⟩, ⟨_, _, near⟩, _, _, normal⟩

/-- The canonical filtration without a certificate. -/
private theorem exists_chain : ∃ P C, ∀ (Λ : ModuleLattice) κ,
    SolvesWithin P κ Λ.data (steps C Λ.n Λ.k κ) (IsFiltrationOf Λ) := by
  obtain ⟨⟨Q, _, C, -, filtration⟩, -⟩ := exists_programs
  have query := Poly.filtQuery (Poly.given (x := fun Λ : ModuleLattice => Λ.data))
  obtain ⟨P, C', first⟩ := SolvesWithin.exists_first Q C (·.one_le_n) (·.one_le) 1 (FiltQuery.poly_n query)
    query.un_filtQuery_k.toPoly (·.query_k.ge) fun Λ => Λ.query_k.le.trans_eq (one_mul _).symm
  exact ⟨P, C', fun Λ => first Λ _ _ _ fun κ hκ => (filtration Λ κ hκ).mono le_rfl fun _ h => h.1.2⟩

theorem abstract_smallRanks : Abstract_smallRanks := by
  obtain ⟨-, ⟨P₁, C₁, sivp⟩, ⟨Q, C, cvp⟩, -⟩ := exists_programs
  obtain ⟨P₀, C₀, chain⟩ := exists_chain
  have query := Poly.filtQuery (Poly.given (x := fun p : Σ Λ : ModuleLattice, Fin Λ.r → ℚ => (p.1.data, p.2))).fst
  obtain ⟨P₂, C₂, first⟩ := SolvesWithin.exists_first Q C (k := (·.1.k + 1)) (·.1.one_le_n) (fun _ => Nat.succ_pos _) 1
    (FiltQuery.poly_n query) query.un_filtQuery_k.toPoly.nat_succ (fun p => Nat.succ_le_succ p.1.query_k.ge)
    fun p => (Nat.succ_le_succ p.1.query_k.le).trans_eq (one_mul _).symm
  refine ⟨P₀, P₁, P₂, 22, fun b => ⟨576 * (C₀ ^ 3 + C₁ ^ 3 + C₂ ^ 3) + (8 * b + 2) + (C₀ + C₁ + C₂),
    fun a ha Λ degree rank κ => ⟨.of_pos fun hκ => ?_, .of_pos fun hκ => ?_, fun t => .of_pos fun hκ => ?_⟩⟩⟩
  all_goals have small : Λ.IsSmall b a := ⟨degree, ha, rank⟩
  · exact (chain Λ κ).mono ((small.steps_le Λ.k.le_succ ..).trans (quasiSteps_le ha hκ (by omega))) fun _ => id
  · refine (sivp.factor Λ hκ).mono ((small.steps_le le_rfl ..).trans (quasiSteps_le ha hκ (by omega)))
      fun y h => ⟨h.1, fun j => (h.2 j).trans ?_⟩
    have := lam_nonneg (spannedLattice Λ.b) (j + 1)
    gcongr
    norm_num
  · exact (first ⟨Λ, t⟩ _ _ _ (fun _ => cvp.factor Λ t) κ).mono
      ((small.steps_le le_rfl ..).trans (quasiSteps_le ha hκ (by omega))) fun _ => id

theorem abstract_allNoiseRates : Abstract_allNoiseRates := by
  obtain ⟨-, ⟨P, C, sivp⟩, -⟩ := exists_programs
  refine ⟨P, fun b => ⟨576 * C ^ 3 + (8 * b + 2) + C, fun f hf e e' => ?_⟩⟩
  filter_upwards [LS15.allRates sivp.covered f hf b e' e, Filter.eventually_ge_atTop 1]
    with a solves ha Λ q κ α ε degree rank pos lt modulus samples hε hε'
  have factor : √(8 * Λ.r * Λ.k) * f Λ.n / α = LS15.gamma Λ.n Λ.k (f Λ.n) α := by
    rw [LS15.gamma, Λ.rank, Nat.cast_mul, mul_comm (Λ.k : ℝ)]
  refine .of_pos fun hκ => (solves Λ q κ α ε ⟨degree, ha, rank⟩ ⟨pos, lt, degree ▸ modulus⟩
    (determined samples) hε hε' hκ).mono (quasiSteps_le ha hκ le_rfl)
    fun y h => ⟨⟨h.card.trans Λ.rk_lattice, h.indep⟩, fun v hv => ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hv
  exact factor ▸ h.le j

private theorem isSubmod_iff {Λ : ModuleLattice} {ζ} (hq : Λ.query.q.Realizes Λ.b (spannedLattice Λ.b) ζ) {k}
    (hM : IsModLat Λ.n k (spannedLattice Λ.b) ζ) {L} :
    IsRankOneSubmodule Λ L ↔ IsSubmod ζ L (spannedLattice Λ.b) ∧ latticeRank L = Λ.n := by
  refine ⟨fun ⟨le, closed, rank⟩ => ⟨hM.isSubmod_of_le le fun x hx => ?_, rank⟩,
    fun ⟨h, rank⟩ => ⟨h.le, fun x => ?_, rank⟩⟩
  · obtain ⟨y, -, rfl⟩ := (lat_eq_latOf _).le (le hx)
    rw [← pt_intCast] at hx ⊢
    exact hq.zeta _ ▸ (closed _).1 hx
  · rw [show rationalPoint Λ.b _ = _ from hq.zeta x]
    refine ⟨h.apply_mem, fun mem => ?_⟩
    obtain ⟨_, hy, same_image⟩ := Euclid.mem_act.1 (h.act_eq.ge mem)
    exact ζ.injective same_image ▸ hy

theorem abstract_densestSubmodule : Abstract_densestSubmodule := by
  obtain ⟨P, C, filtration⟩ := exists_chain
  refine ⟨⟨P, 576 * C ^ 3 + (8 * 0 + 2) + C, fun a ha Λ degree hk L sub densest lt κ => .of_pos fun hκ => ?_⟩,
    fun a q h f g hq ne mem short => ?_⟩
  · obtain ⟨ζ, realizes, module⟩ := Λ.exists_realizes
    rw [hk] at module
    obtain ⟨submodule, rank⟩ := (isSubmod_iff realizes module).1 sub
    have nonzero : L ≠ ⊥ := (module.isLat.mono sub.1).rk_eq_zero_iff.not.1 (rank ▸ module.pos.ne')
    obtain ⟨X, dense, -⟩ := module.exists_denseLine fun semistable =>
      lt.not_ge ((module.semistable_iff.1 semistable).2 _ submodule nonzero)
    obtain rfl := module.eq_of_isDensest dense
      ⟨submodule, rank, fun N hN rank => densest N ((isSubmod_iff realizes module).2 ⟨hN, rank⟩)⟩
    refine (filtration Λ κ).mono (le_trans ?_ (quasiSteps_le ha hκ le_rfl)) fun o h => ?_
    · rw [degree, hk]
      exact steps_le_quasiSteps (k := 1) κ ha (pow_zero a).ge le_rfl
    · exact ((isCanonicalList_iff module.isLat).1 h).trans (module.terms_eq_of_denseLine dense)
  · have pos : q ≠ 0 := by omega
    have norm := NTRU.norm_rpow_lt (pair_ne_zero ne) (pairPoint_eq f g ▸ short)
    have chain := corollary_13_8 a q h f g hq ne mem norm
    simp only [ntruSubmodule_eq pos mem ne, ntruLattice_eq, pairPoint_eq] at chain ⊢
    exact ⟨((NTRU.eq_line_iff pos mem (pair_ne_zero ne)).1 rfl).2,
      NTRU.nd_lat pos h ▸ (NTRU.isDenseLine_line pos mem (pair_ne_zero ne) norm).nd_lt, NTRU.nd_lat pos h, chain⟩

theorem abstract_moduleLWE : Abstract_moduleLWE := by
  obtain ⟨-, -, -, -, Q, C, normal⟩ := exists_programs
  obtain ⟨P, C', rings⟩ := ModuleLWE.exists_overRings Q C
  refine ⟨P, (18 : ℕ), fun b => ⟨576 * C' ^ 3 + (8 * (b + 1) + 2) + C', ?_⟩⟩
  filter_upwards [(Text.abstract_mlwe normal b).large, Filter.eventually_ge_atTop 2]
    with a solves ha d q σ hd rank prime hσ large small Ω _ μ _ A p uniform independent bounded
  have := NeZero.mk prime.ne_zero
  have one_le : 1 ≤ a := by omega
  refine le_trans (MeasureTheory.measureReal_mono fun ω => mt fun outputs κ => .of_pos fun hκ => ?_)
    (solves d hd rank Ω μ q σ (fun ω => tables.symm (A ω)) _ _ (fun ω => residues (ModuleLWE.sample (A ω) (p ω)))
      ⟨prime, hσ, large, small, ModuleLWE.hasLaw_tables uniform, independent.rows.1, independent.rows.2,
        fun | (.inl i, t) => bounded (.inl i, t) | (.inr i, t) => bounded (.inr i, t),
        fun ω => ModuleLWE.solves_iff.1 (ModuleLWE.rows_tables (A ω) ▸ ModuleLWE.solves_rowsOf.2 rfl)⟩).2
  refine (rings a d d q _ _ _ hd hd (fun κ hκ => ?_) κ).mono ((steps_le_quasiSteps (k := d + d) κ one_le
    (by rw [pow_succ]; nlinarith) le_rfl).trans (quasiSteps_le one_le hκ le_rfl)) fun _ => id
  exact (ModuleLWE.solvesWithin_and (normal.answers a d d q _ _ κ hd hd prime.two_le hκ)
    (ModuleLWE.rows_tables (A ω) ▸ outputs κ hκ :)).mono le_rfl fun _ same _ e =>
      ModuleLWE.rowsOf_injective (e.symm.trans same.2)

theorem abstract_moduleSIS_detailed : Abstract_moduleSIS_detailed := by
  obtain ⟨-, -, -, ⟨P, C, near⟩, -⟩ := exists_programs
  exact ⟨P, 11, fun b => ⟨_, fun a ha d k q A hd hk rank hq κ hκ => (near.finds b a d k q A κ ha hd hk rank hq hκ).mono
    (quasiSteps_le ha hκ le_rfl) fun y h => ⟨h.ne_zero, h.kernel, h.two_le⟩⟩, near.large⟩

theorem abstract_moduleSIS : Abstract_moduleSIS :=
  have ⟨P, K, solves, _⟩ := abstract_moduleSIS_detailed
  ⟨P, K, fun b => (solves b).imp fun _ h a ha d k q A hd hk rank hq κ => .of_pos (h a ha d k q A hd hk rank hq κ)⟩

/-- There are module lattices of rank two in every degree, and `2 ≤ a^1` for `a ≥ 2`. -/
example (a : ℕ) (ha : 2 ≤ a) : ∃ Λ : ModuleLattice, Λ.n = 2 ^ a ∧ Λ.k = 2 ∧ Λ.k ≤ a ^ 1 := by
  obtain ⟨valid, rank⟩ := (MLWE.realizes_givenA (ωsq := 1) (n := 2 ^ a) (q := 2) !![0] one_ne_zero
    (by simp)).valid_two (MLWE.isModLat_latA (d := 1) (m := 1) two_ne_zero one_ne_zero _)
  exact ⟨.ofValid valid (one_le_two.trans_eq rank.symm), rfl, rank, rank.trans_le (by simpa)⟩

end QL.P01
