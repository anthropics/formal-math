/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Cited.ALNS20.Analysis
import QL.Cited.MV13.Basic
import QL.Lattice.Euclid.Short.Minima
import QL.Algo.Lattice.Rat.Reduce
import QL.Text.Alg.Law.Weights
public import QLStatement.Base.Routines.Draw
import QL.Algo.Lattice.Basis.FullRank
import QL.Algo.Lattice.Basis.Solve
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
import QL.Close.Short.FP
import QL.Run.Texts.Repeat
public import QL.Ket.Operator.Fourier
public import QL.Ket.Method.Rotate
public import Mathlib.GroupTheory.SemidirectProduct
import QL.Algo.Problems.DetClose
import QL.Data.Sizes.Rules
import QL.Num.Logs.Basic
import QL.Analysis.Asymp.Tactic.Rules
public import QL.Cited.ALNS20.Closed
public import QL.P02.Side.Projecting

/-! # Paper 2, Section 12.3: SIVP reduces to Hermite-SVP -/

public section

section

open scoped ENNReal

namespace QL.HSVP

/-! ## The test for solutions -/

open Common Alg Matrix Euclid

variable {d β H : ℕ}

theorem accept_iff {q : Bases d} (hq : (Hsvp d β √H).IsInstance q) {x : RatVector d} :
    Accept H q x ↔ (Hsvp d β √H).IsSolution q x := by
  have hL : Euclid.IsDiscreteLattice (latticeOf q.2) := isLat_latP _
  have e := hL.nd_pow
  rw [HasIndependentColumns.rk_latP hq.2] at e
  have : (x ⬝ᵥ x) ^ q.1 ≤ H ^ q.1 * (colGram q.2).det ↔
      ‖toSpace x‖ ≤ √H * Euclid.normalizedDet (latticeOf q.2) := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hL.nd_pos.le)
      (show 2 * q.1 ≠ 0 by have := hq.1.1; omega), pow_mul, norm_pt_two_sq, mul_pow, pow_mul,
        Real.sq_sqrt H.cast_nonneg, pow_mul', e, HasIndependentColumns.covol_sq hq.2]
    norm_cast
  rw [Accept, this, ← mem_latP_iff_qlat]
  exact and_left_comm

end QL.HSVP

end

open scoped ENNReal

namespace QL.HSVP

open Tape (shown)
open Real Filter Common Asymptotics Topology Euclid

/-! ## The reduction -/

open Alg Matrix
variable {d n g : ℕ} {γ p : ℝ} {B : RatMatrix d n}

/-- The algorithm for an oracle that does not err. -/
private noncomputable abbrev columns (B : RatMatrix d n) : Alg (hSig d) (Option (Fin n → RatVector d)) :=
  (extract B).bind fun Y => .pure (some Y.col)

private theorem abides_columns (hγ : 0 ≤ γ) (hB : HasIndependentColumns B) :
    (columns B).Abides (Hsvp d n γ).ans (Hsvp d n γ).IsInstance
      fun o => ∃ v ∈ o, (SIVP n (√(n + 3) / 2 * γ) d).IsSolution B v := by
  refine (abides_extract hB le_rfl hγ fun _ _ h => h.nd_proj_le_lam hB).map fun Y hY =>
    ⟨_, rfl, ⟨fun j => mem_latP_iff_qlat.2 (hY.mem j), hY.isBasis⟩, fun j => ?_⟩
  have lam_nonneg := lam_nonneg (latticeOf B) n
  refine (abs_le_of_sq_le_sq' ((hY.norm_col_sq_le j).trans_eq ?_) (by positivity)).2
  logs

private theorem queries_columns (B : RatMatrix d n) : Queries (answered (columns B)) ⊤ n :=
  .answered (meets_extract.calls.map fun _ _ => trivial)

open Classical in
/-- The test for the answers. -/
private noncomputable abbrev passes (g : ℕ) (q : Bases d) (x : RatVector d) : Bool := decide (Accept (4 ^ g) q x)

private theorem passes_iff {q : Bases d} (inst : (Hsvp d n γ).IsInstance q) {x} :
    passes g q x ↔ (Hsvp d n (2 ^ g)).IsSolution q x := by
  classical rw [passes, decide_eq_true_iff, accept_iff inst, show √(4 ^ g : ℕ) = 2 ^ g by logs]

private theorem ans_of_passes (q : Bases d) (y) (h : ∀ x ∈ some y, passes g q x) : (Hsvp d n (2 ^ g)).ans q (some y) :=
  fun inst => ⟨y, rfl, (passes_iff inst).1 (h y rfl)⟩

private theorem asks_columns (hB : HasIndependentColumns B) :
    (answered (columns B)).Asks (fun q (o : Option _) => ∀ x ∈ o, passes g q x) (Hsvp d n γ).IsInstance :=
  asks_answered ans_of_passes (abides_columns (by positivity) hB).asks

private theorem ranked_hsvp (le : γ ≤ 2 ^ g) : (Hsvp d n γ).Ranked (passes g) (svpCost ·.2) := by
  rintro q y inst ⟨mem, ne, short⟩
  refine ⟨(passes_iff inst).2 ⟨mem, ne, short.trans ?_⟩, fun y' passed shorter => ?_⟩
  · exact mul_le_mul_of_nonneg_right le (isLat_latP _).nd_pos.le
  · obtain ⟨mem', ne', -⟩ := (passes_iff inst).1 passed
    exact ⟨mem', ne', (norm_pt_le_iff_dot.2 shorter).trans short⟩

/-- With probability at least `p` all answers that are kept are solutions. -/
private theorem prob_findAndProject (hγ : 0 ≤ γ) (le : γ ≤ 2 ^ g) (hp : p ∈ Set.Icc (2 / 3 : ℝ) 1)
    (hB : HasIndependentColumns B) :
    ((findAndProject g B).inr.prob (askLaws (solBd g) ((Hsvp d n γ).spec p))
      fun o => ¬∃ v ∈ o, (SIVP n (√(n + 3) / 2 * γ) d).IsSolution B v) ≤ .ofReal (1 - p) := by
  have sound := abides_columns hγ hB
  have solves q y (sol : ∃ x ∈ some y, (Hsvp d n γ).IsSolution q x) : (Hsvp d n γ).ans q (some y) := fun _ => sol
  have fits : (Hsvp d n γ).Fits (solBd g) := .all fun _ _ => fits_HSVP le
  have det : Det (answered (columns B)) (Hsvp d n γ) n fun o => ∃ v ∈ o, (SIVP n (√(n + 3) / 2 * γ) d).IsSolution B v :=
    fun _ _ _ _ solved => prob_subst_le_of_good solved (asks_answered solves sound.asks)
      (wp_on_le_top.trans (queries_columns B).calls_le) (sure_answered solves (fun _ _ => by simp) sound.sure)
  exact (det.prob_again fits (ranked_hsvp le)).trans (mul_pow_clog_le hp.1 hp.2 n)

/-- The lattice and the determinant of the Gram matrix are formed once for all answers to a query. -/
private theorem poly_filter_passes {Γ : Ctx} {d g : Γ.ι → ℕ} {q : ∀ i, Bases (d i)}
    {l : ∀ i, List (RatVector (d i))} (hg : PolyU Γ g) (rank : PolyU Γ fun i => (q i).1) (hq : Poly Γ q)
    (hl : Poly Γ l) :
    Poly Γ fun i => (l i).filter (passes (g i) (q i)) := by
  classical
  have basis : Poly Γ fun i => (q i).2 := Poly.sigma_snd (τ := fun i k => RatMatrix (d i) k) hq
  have volume : Poly Γ fun i => (colGram (q i).2).det := by poly
  refine (poly_qlat (.fin rank) basis).share fun lattice => volume.weaken.share fun volume => ?_
  refine .list_filter hl.weaken⁺ (.decide (.and ?_ (.and ?_ ?_)))
  · poly
  · exact poly_mem_qlat_of basis.weaken⁺ lattice.weaken⁺ Poly.var.weakenSub
  · clear basis hq
    poly

private theorem fast_findAndProject {Γ : Ctx} {d n g : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)} (hg : PolyU Γ g)
    (hB : Poly Γ B) (basis : ∀ i, HasIndependentColumns (B i)) :
    Fast Γ (fun i => solBd (g i)) fun i => (findAndProject (g i) (B i)).inr := by
  have ⟨hd, hn⟩ := shape_of_isBasis hB basis
  have read : Readable Γ _ _ fun i => (Hsvp (d i) (n i) 1).IsInstance := readable_vec hg (.fin hd)
  have run : Brisk Γ (fun i => (Hsvp (d i) (n i) (2 ^ g i)).ans) fun i => columns (B i) :=
    (brisk_extract hB basis (fun _ => le_rfl) hg.bd ((PBd.const 2).mul hB.leafCount) (fun _ => ⟨by positivity, le_rfl⟩)
      (fun i => ⟨lam_nonneg .., (basis i).lam_le_leafCount le_rfl⟩) fun i _ _ h => h.nd_proj_le_lam (basis i)).bind
        (.pure (Poly.some (.cols (.fin hn.weaken) .var)))
  have ranks : Ranks Γ (O := fun i _ => RatVector (d i)) (fun i => (Hsvp (d i) (n i) 1).IsInstance)
      (fun i => passes (g i))
      fun _ => (svpCost ·.2) := by
    have rank :=
      polyU_rank (Γ := Γ.ext (fun i => Bases (d i)) fun i => (Hsvp (d i) (n i) 1).IsInstance) .var fun p => p.2.2.2
    exact ⟨poly_filter_passes hg.weaken⁺ rank.weaken Poly.var.weaken .var, by poly [svpCost]⟩
  refine fast_inr (brisk_again_of_test (fun _ short tested => ?_) (fun i => asks_columns (basis i))
    (.of_bd read.bound.bd) ((Poly.const 2).un_clog hn.toPoly).un_succ ranks)
    (fun i => asks_again_of_test (asks_columns (basis i))) read
  exact brisk_answered run (fun i => (abides_columns (by positivity) (basis i)).asks) short
    fun i q y answer => ans_of_passes q y (tested i q _ answer)

/-- P02 Section 12.3, «Reductions to Hermite-SVP», second sentence (by the proof of [SD16, Lemma 4.1]). -/
theorem exists_sivpFromHermite : ∃ᵈ s : MadeAfter, SivpFromHermite s.oalg := by
  let Input := Σ (d n _ : ℕ), {B : RatMatrix d n // HasIndependentColumns B}
  have ⟨hg, given⟩ := poly_told (u := fun i : Input => i.2.2.1) (x := fun i => (i.2.2.1, i.2.2.2.1))
  obtain ⟨s, hs⟩ := (fast_findAndProject hg given.snd (·.2.2.2.2)).exists_untold (by poly)
  refine ⟨s, s.untold, fun d n g γ one le => ⟨fun large => Search.total_all fun m hm =>
    total_HSVP hm.1 ((sqrt_le_sqrt (Nat.cast_le.2 hm.2)).trans large), fun B hB => ?_⟩⟩
  have carries : Common.Carries s.oalg g (g, B) (solBd g) (findAndProject g B).inr := hs ⟨d, n, g, B, hB⟩
  refine ⟨carries.noCoin (asks_inr_elim fun _ _ => trivial), carries.executes, fun total p hp => ?_⟩
  have := total.spec hp.2
  refine carries.runs _ _ _ _ (asks_inr_elim (asks_again_of_test (asks_columns hB)))
    ((Queries.inr_le (ok := ⊤) (m := n * ((Nat.clog 2 n + 1) * (1 + 0) + 0)) ?_ _).trans_eq ?_)
    fun _ hμ => hμ.le_pr hp.2 (prob_findAndProject (zero_le_one.trans one) le hp hB)
  · exact (queries_columns B).subst_mul fun q _ =>
      (Spends.collect (P := ⊤) fun _ _ => (Spends.call trivial).imp fun _ _ => trivial).map fun _ _ => trivial
  · simp

end QL.HSVP
