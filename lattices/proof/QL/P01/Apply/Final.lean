/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.SharpEnds.Words
import QL.P01.SharpEnds.Close
import QL.P01.LongCircuits.Bridge
import QL.Machine.Runs.Halting
import QL.P01.Apply.Trusted
public import QL.P01.Apply.Text
import QL.P01.Apply.Solves
public import QL.P01.Eight.Isometry.SharpTexts
import QL.Num.Logs.Basic

/-! # The algorithms of Sections 41 and 42 on the trusted machine

ONE program for each statement; it carries out the algorithm of the paper, call by call.
Theorem 41.3 (b), Remark 41.7 and Theorem 31.7 (b) are in `EndIsoms`, Corollary 42.6 (a) in `EndSolver`. -/

public section

namespace QL.Iso

open Matrix QL.Pair QL.Long QL.Sharp Real
open scoped Function

variable {𝒞 : Circuits}

/-- Theorem 41.3 (a) on the trusted machine. -/
theorem exists_twGenerators [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source) (C₀ : ℕ), ∀ C ≥ C₀, TwGenerators P.prog C := by
  let ι := {i : Σ q : FormQuery, Matrix (Fin q.m) (Fin q.m) ℚ // TwQuery.Valid ⟨i.1, rows i.2⟩}
  have hx := Poly.given (x := fun i : ι => (i.1.1, i.1.2))
  have hn := FormQuery.polyU_m hx.fst
  obtain ⟨steps, space, le⟩ := gauges_front hn hn (fun i => ⟨i.2.pos, i.2.pos⟩) (same := Eq on (·.1.1.m))
    fun _ _ e => congrArg₂ _ e e
  have hq := TwQuery.poly_of (Γ := .given _) (x := fun i : ι => ⟨i.1.1, rows i.1.2⟩) hx.fst
    (.zspan_range (.pi_zero (.fin hn) (.const 0)) hx.snd.rows)
  obtain ⟨P, C₀, books, H⟩ := h.solvesTask _ Circuits.via_tw h.solves_tw hq (·.2) steps space le
  exact ⟨P, C₀, fun C hC => ⟨books, fun q B hn over eps => H C hC ⟨⟨q, B⟩, over.valid hn eps⟩⟩⟩

/-- Remark 42.2 on the trusted machine. -/
theorem exists_fromResidue [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source) (C₀ : ℕ), ∀ C ≥ C₀, FromResidue P.prog C := by
  have hq := Poly.given (x := fun q : {q : ResidueQuery // q.Valid} => q.1)
  have rank := (Poly.un_const 2).un_mul (ResidueQuery.polyU_m hq)
  obtain ⟨steps, space, le⟩ := gauges_front rank rank (fun q => by have : 1 ≤ q.1.m := q.2.pos; omega)
    (same := Eq on (·.1.m)) fun _ _ => congrArg fun m => (2 * m, 2 * m)
  obtain ⟨P, C₀, books, H⟩ := h.solvesTask _ Circuits.via_recover h.solves_recover hq (·.2) steps space le
  refine ⟨P, C₀, fun C hC => ⟨books, fun q U hm form₁ form₂ isom three residue eps => ?_⟩⟩
  have solves := solves_residue (ε := q.ε) form₁ form₂ isom three residue
  exact (H C hC ⟨q, hm, ⟨U, solves⟩, eps⟩).mono (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => id)
    fun _ good => good U solves

/-- Remark 42.3 on the trusted machine. -/
theorem exists_summandsInImage [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source) (C₀ : ℕ), ∀ C ≥ C₀, SummandsInImage P.prog C := by
  have hq := Poly.given (x := fun q : {q : ImageQuery // q.Valid} => q.1)
  have hr := GramQuery.polyU_m (ImageQuery.poly_toGramQuery hq)
  obtain ⟨steps, space, le⟩ := gauges_front (ImageQuery.polyU_k hq) hr (fun q => ⟨q.2.one_le, q.2.pos⟩)
    (same := Eq on fun q => (q.1.k, q.1.m)) fun _ _ => id
  obtain ⟨P, C₀, books, H⟩ := h.findsSummands (x := fun q : {q : ImageQuery // q.Valid} => q.1) _ Circuits.via_image
    h.solves_image .now hq (·.2) steps space le hr (l := fun _ l => l) .var
    (L := fun q => Codes.preimage q.1.space.toAddSubgroup) (fun _ _ ok => ok.1)
    fun _ _ good P => (good P).trans <| and_congr_right fun hP => and_congr_right' (ImageQuery.inside_iff hP)
  exact ⟨P, C₀, fun C hC => ⟨books, fun q hr hk posDef eps indep => H C hC ⟨q, ⟨hr, posDef, eps⟩, hk, indep⟩⟩⟩

/-! ## Corollary 42.4 -/

/-- `(m² + 1)^(⌊lg g⌋ + 1 + c)` -/
private def level (c m : ℕ) (g : ℚ) : ℕ := (m ^ 2 + 1) ^ (Nat.log 2 ⌊g⌋.toNat + 1 + c)

private theorem le_level {c m : ℕ} {g : ℚ} (hg : 1 ≤ g) : shortSteps c m g 1 ≤ level c m g := by
  rw [shortSteps, level, Int.floor_toNat]
  have : g ≤ 2 ^ (Nat.log 2 ⌊g⌋₊ + 1) :=
    mod_cast ((Nat.floor_lt (by positivity)).1 (Nat.lt_pow_succ_log_self one_lt_two ⌊g⌋₊)).le
  logs [logb 2 (g : ℝ) ≤ Nat.log 2 ⌊g⌋₊ + 1]

private theorem level_le {c C m : ℕ} {g g' : ℚ} (hg : 1 ≤ g) (le : g ≤ g') (hC : c + 1 ≤ C) :
    level c m g ≤ ((m : ℝ) ^ 2 + 1) ^ (logb 2 g' + C) := by
  rw [level, Int.floor_toNat]
  logs [(Nat.log 2 ⌊g⌋₊ : ℝ) ≤ logb 2 (g' : ℝ)]

/-- Corollary 42.4 on the trusted machine. -/
theorem exists_decomposesShort [Lagrange.Program] (h : 𝒞.Good) :
    ∃ᵈ (P : Source) (C₀ : ℕ), ∀ C ≥ C₀, DecomposesShort P.prog C := by
  obtain ⟨c, solves⟩ := h.solves_short
  let ι := {q : FormQuery // q.Valid}
  have input := Poly.given (x := fun q : ι => (q.1.G, q.1.ε))
  have hq : Poly (.given _) fun q : ι => q.1 := FormQuery.poly_of input.fst.enum_of_matrix.un input.fst input.snd
  have both : Poly (.given fun q : ι => (q.1.G, q.1.ε)) fun q => (q.1, q.1.frames, q.1.frames.prepared) :=
    hq.mk ((FormQuery.poly_frames hq).share fun call => call.mk (FrameQuery.poly_prepared call (·.1.2.frames.1)))
  have held := both.held
  have hm := FormQuery.polyU_m held.fst
  have hg := (GenPar.poly_R₁sq (GenQuery.poly_par held.snd.snd.fst)).congr (a' := fun q : ι => q.1.g) fun _ => rfl
  have one (q : ι) : (1 : ℝ) ≤ level c q.1.m q.1.g := mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
  have size :=
    (Gauge.of_le (S := fun q : ι => level c q.1.m q.1.g)
    (show Poly ((Ctx.given _).holding _) fun q : ι => level c q.1.m q.1.g by poly [level])
    (.const 1) (fun q => by simpa using one q) (by simp) (Eq on fun q => (q.1.m, Nat.log 2 ⌊q.1.g⌋.toNat))
    fun _ _ => congrArg fun (m, j) => (m ^ 2 + 1) ^ (j + 1 + c)).mono
    (fun q => (le_level q.2.one_le_g).trans (le_add_of_nonneg_right zero_le_one)) fun _ => le_rfl
  obtain ⟨P, C₀, books, H⟩ := h.solvesReady _ Circuits.via_short solves (.holding both) (q := fun q : ι => q.1) held
    (·.2) size (.one _) one
  refine ⟨P, C₀ + (c + 1), fun C hC => ⟨books, fun q g hm form eps frame => ?_⟩⟩
  have valid : q.Valid := ⟨hm, form, eps⟩
  exact (H C (by omega) ⟨q, valid⟩).mono (fun _ _ => mul_le_mul_of_nonneg_right
    (level_le valid.one_le_g (le_of_isFrame valid.form frame hm) (by omega)) (by positivity)) fun _ _ => (one_mul _).le

end QL.Iso
