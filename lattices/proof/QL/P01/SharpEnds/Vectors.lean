/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.SharpTexts
import QL.P01.PartOneEnd
import QL.Quantum.Long.Closings.Given
import QL.P01.SharpEnds.Close
import QL.P01.Ideal.Server
import QL.P01.LongCircuits.Draws
import QL.Machine.Runs.Halting

/-! # Proposition 38.2 on the trusted machine -/

public section

namespace QL.Iso

open QL.Sharp QL.Long QL.Pair IntLat Matrix Alg Program Sampler
open scoped Function

variable [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good)
include h

/-- Proposition 38.2 (a) on the machine: the measurement. -/
theorem exists_sharpSamples : ∃ᵈ (P : Source) (C₀ : ℕ), ∀ C ≥ C₀, SharpSamples P.prog C := by
  let ι := {q : Draw // q.Valid}
  have hq := Poly.given (x := fun q : ι => q.1)
  have hm : PolyU (.given fun q : ι => q.1) (·.1.m) := by poly
  have hG : Poly (.given fun q : ι => q.1) (·.1.G) := by poly
  have hk := un_kForm hm hG
  have size := Iso.gauge_front hk.held (hm.le .holding) (fun q => ⟨Nat.succ_pos _, q.2.pos⟩)
    (Eq on fun q => enc (q.1.m, rankTwo q.1.G)) fun _ _ e =>
      congrArg (fun p : ℕ × ℕ => (p.2 + 1, p.1)) (Enc.Injective.inj e)
  have asked := (Ctx.Le.holding (v := fun q : ι => enc (UnaryNumber.mk (kForm q.1.G)))).trans (le_draws hq (·.2) hm.bd)
  have timed := h.draw.held.le (Δ := (Ctx.given fun q : ι => q.1).holding fun q => enc (UnaryNumber.mk (kForm q.1.G)))
    (φ := fun q => q) ⟨.inp, asked.bounds⟩
  obtain ⟨e, short⟩ := exists_short (timed.feas.small.le (.on (Computes.inp.cons hk.computes)))
  obtain ⟨P, C₀, books, H⟩ := (Ready.holding hk).exists_runsGiven h.answersOn
    (u := fun q : ι => Five.calls.draw q.1) (timed :) size size fun _ => le_rfl
  refine ⟨P, max C₀ e, fun C le => ⟨books, fun q k hm hk _ ok rank => ?_⟩⟩
  have bound (β : ℕ) : front (kForm q.G) q.m * β ^ C ≤ T C k q.m β :=
    mul_le_mul_of_nonneg_right (front_le (show rankTwo q.G + 1 ≤ k by omega)) (by positivity)
  refine (H ⟨q, ok.valid hm⟩ C (le_of_max_le_left le)).mono (fun β _ _ => bound β) (fun β _ _ => bound β)
    fun _ below => ?_
  obtain ⟨μ, output, near, -⟩ := h.draw.law _ (ok.valid hm)
  exact funext (pr_law ok.posDef ok.width_pos) ▸
    samples_of_outLaw below output near (short C (le_of_max_le_right le) ⟨q, ok.valid hm⟩)

/-- Proposition 38.2 (b) on the machine. -/
theorem exists_sharpDual : ∃ᵈ (P : Source) (C₀ : ℕ), ∀ C ≥ C₀, SharpDual P.prog C := by
  have input := Poly.given (x := fun p : DualInp => (p.G, p.ε))
  have hm := input.fst.enum_of_matrix.un
  have valid (p : DualInp) : dualTask.Valid ⟨p.m, p.G, p.ε⟩ := ⟨p.hm, p.form, p.pos, p.le⟩
  have size := gauge_front (.un_const 1) hm (fun p => ⟨le_rfl, p.hm⟩) _ (same_rank.comp (1, ·))
  obtain ⟨P, C₀, books, H⟩ := exists_runsGiven h.answersOn (u := fun p : DualInp => Five.calls.dual ⟨p.m, p.G, p.ε⟩)
    (by simpa only [Circuits.via_dual _] using
      h.solves_dual.served.call (FormQuery.poly_of hm input.fst input.snd) valid) size size fun _ => le_rfl
  obtain ⟨e, short⟩ := exists_shortData
  refine ⟨P, max C₀ e, fun C le => ⟨short C (le_of_max_le_right le), books, fun m hm G ε form eps => ?_⟩⟩
  let p : DualInp := ⟨m, G, ε, hm, form, eps.1, eps.2⟩
  exact (H p C (le_of_max_le_left le)).imp fun _ below => succeeds_of_below (Circuits.via_dual _ ▸ below)
    (mod_cast eps.1.le)
    (h.solves_dual.implements.sure _ (valid p)) (h.solves_dual.implements.prob _ (valid p))

/-- Proposition 38.2 (c) on the machine. -/
theorem exists_sharpShape : ∃ᵈ (P : Source) (C₀ : ℕ), ∀ C ≥ C₀, SharpShape P.prog C := by
  let ι := {q : NumberFields.ShapeQuery // q.Valid ∧ rankTwo q.G = 0}
  have query := Poly.given (x := fun q : ι => q.1)
  have hm := NumberFields.ShapeQuery.polyU_m query
  have keeps := (NumberFields.solves_shape h.draw.toDraws).implements
  have via := Circuits.via_draw (𝒞 := 𝒞).answeredBy (S' := NumberFields.shapeSig) NumberFields.ShapeQuery.alg
  have size := gauge_front (.un_const 1) hm (fun q => ⟨le_rfl, q.2.1.pos⟩) _ (same_rank.comp (1, ·))
  obtain ⟨P, C₀, books, H⟩ := exists_runsGiven h.answersOn
    (u := fun q : ι => answeredBy (S₂ := NumberFields.shapeSig) NumberFields.ShapeQuery.alg Five.calls.draw q.1)
    (by simp only [via _]; exact h.draw.sharp_shape.2.call query (·.2)) size size fun _ => le_rfl
  exact ⟨P, C₀, fun C le => ⟨books, fun q hm ok even => (H ⟨q, ok.valid hm, even⟩ C le).imp fun _ below =>
    succeeds_of_below (by rwa [via] at below) (mod_cast ok.eps.1.le)
      (keeps.sure _ (ok.valid hm)) (keeps.prob _ (ok.valid hm))⟩⟩

end QL.Iso
