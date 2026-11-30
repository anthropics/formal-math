/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Overview
public import QL.P01.Sharp.Circuit.Samples
public import QL.P01.Ideal.Long
public import QL.P01.Trace.Deviation
import QL.P01.Sharp.Circuit.Bridge
import QL.Num.Logs.Basic

/-! # Theorem 38.5 on the trusted machine -/

public section

/-! ## The calls of Section 30 are answered by the algorithms of Proposition 38.2 (proof of Theorem 38.5) -/

namespace QL.Sharp

open Alg NumberFields Sampler

private theorem rankTwo_of_even {m} {G : Matrix (Fin m) (Fin m) ℤ} (even : ∃ G', G = 2 • G') : rankTwo G = 0 := by
  obtain ⟨G, rfl⟩ := even
  rw [two_nsmul, ← two_zsmul]
  exact rankTwo_two_mul_smul 1 G

private theorem asks_texts_one {n : ℕ} : ∀ q, Part1.Ok n q → (Part1.texts true q).Asks ⊤ fun q => kForm q.G = 1
  | .inl _, ok => Asks.tick.bind fun _ _ => asks_dual_one ok.1 ok.2.2
  | .inr (.inl _), ok => .ask (congrArg (· + 1) (rankTwo_of_even ok.2.2))
  | .inr (.inr q), ok => Asks.tick.bind fun _ _ y asked =>
    ((short_dual_vectors.2.1 q ok.1).asks y (asked.mono fun _ _ _ => trivial)).1 ▸
      congrArg (· + 1) (rankTwo_of_even ok.2.2)

/-- Table 31.1, caption, fifth row. -/
theorem idealsAskEven {C₂ : ℕ} (hC : 1 ≤ C₂) : Text.IdealsAskEven C₂ :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ hb => .subst (sure_texts true) (shortVectors_asks hC hb) asks_texts_one

variable {draw : ∀ q : Draw, Alg runSig (Fin q.m → ℤ)} (h : Draws draw)
include h

/-- All forms for which samples are drawn have the form `2 b'`; so `k = 1`. -/
theorem Draws.served_runs : Served (S := Part1) (fun q => Part1.Ok (callRank q) q) part1Bits (Part1.runs true draw)
    (fun q => Iso.T 0 1 (callRank q) 1) fun q => Iso.T 0 1 (callRank q) 1 := by
  have dual : Served (S := NumberFields.dualSig) (fun q => 1 ≤ q.1 ∧ Matrix.PosDef q.2) (fun _ => dualAns)
      (fun q => tick.bind fun _ => (dual q.2 (1 / 2)).subst draw) (fun q => Iso.T 0 1 q.1 1) fun q => Iso.T 0 1 q.1 1 :=
    have hq : Poly (.asked NumberFields.dualSig fun q => 1 ≤ q.1 ∧ Matrix.PosDef q.2) fun q =>
      (UnaryNumber.mk q.1.1, q.1.2) :=
      ⟨.inp, .sz⟩
    ⟨h.solves_dual.served.call (Γ := .asked NumberFields.dualSig fun q => 1 ≤ q.1 ∧ Matrix.PosDef q.2)
      (q := fun q => ⟨q.1.1, q.1.2, 1 / 2⟩) (by poly) fun q => ⟨q.2.1, q.2.2, one_half_pos, le_rfl⟩,
        ⟨0, fun q _ => h.refinesTop.sure_subst (sure_texts true (.inl q))⟩, fun _ => trivial⟩
  rw [Part1.runs_eq]
  refine (dual.add ((h.served_of_le (k := fun _ => 1)).add h.sharp_shape.2)).mono ?_
    (fun c => ⟨c.unpair.2, fun _ _ _ => id⟩) ?_ ?_ <;> rintro (q | q | q) o
  exacts [⟨o.1, o.2.2⟩, ⟨o.1, (congrArg (· + 1) (rankTwo_of_even o.2.2)).le⟩, ⟨o.1, rankTwo_of_even o.2.2⟩, le_rfl,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl]

theorem Draws.refines_runs : StandsFor (S := Part1) runLaws.ans runLaws (Part1.runs true draw) part1Ans part1Laws
    fun q => Part1.Ok (callRank q) q := by
  have dual : StandsFor (S := NumberFields.dualSig) runLaws.ans runLaws
      (fun q => tick.bind fun _ => (dual q.2 (1 / 2)).subst draw)
      dualAns dualLaws fun q => 1 ≤ q.1 ∧ Matrix.PosDef q.2 :=
    ⟨fun _ _ ⟨_, hμ, e⟩ => hμ.1 _ e, fun q => h.refinesTop.sure_subst (sure_texts true (.inl q)), fun q o f =>
      have v : Pair.FormQuery.Valid ⟨q.1, q.2, 1 / 2⟩ := ⟨o.1, o.2, one_half_pos, le_rfl⟩
      (h.solves_dual.refines.wp ⟨q.1, q.2, 1 / 2⟩ v f).trans (add_le_add le_rfl (biSup_mono fun μ hμ =>
        ⟨(hμ v).1, fun _ _ => by simpa [Pair.dualTask] using (hμ v).2⟩))⟩
  rw [Part1.runs_eq]
  refine (dual.add (h.refinesTop.add h.sharp_shape.1)).mono ?_
  rintro (q | q | q) o
  exacts [⟨o.1, o.2.2⟩, o.1, o.1]

end QL.Sharp

namespace QL.Iso

open QL.Sharp QL.NumberFields

variable {draw} (h : Draws draw)
include h

private theorem serves :
    Serves (Part1.runs true draw) (Iso.T 0 1 · 1) (fun n => n ^ 2 * leadNat 1 n) (Iso.T 0 1 · 1) where
  served := h.served_runs
  refines := h.refines_runs
  le m n pos le := (T_zero_le le_rfl pos).trans (by
    have := leadNat_mono (k := 1) le_rfl le_rfl le
    push_cast; rw [one_mul]; gcongr)
  poly hn := (hn.toPoly.nat_pow (.const (UnaryNumber.mk 2))).nat_mul (poly_leadNat (.const 1) hn.toPoly)
  bound := ⟨2, fun n _ => by logs [leadNat_le (k := 1) (m := n) le_rfl, one_le_T_zero (k := 1) (m := n)]⟩

/-- The case of the fields for which Lemma 29.11 holds with the constant `C₂`. -/
private theorem exists_costs (C₂ : ℕ) (hC : 1 ≤ C₂) {𝒦 : Fields}
    (dev : ∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K], 𝒦 K → deviating C₂ K) :
    ∃ᵈ (P : Programs) (C₀ : ℕ), ∀ C ≥ C₀,
      IdealCost C 𝒦 P.forms.prog P.vectors.prog P.subfields.prog P.aux.prog P.sample.prog (idealC C₂) C₂ := by
  obtain ⟨P, C₀, H⟩ := Serves.onIdeals (𝓢 := .sharp C₂) h.answersOn (serves h) hC dev
  refine ⟨P, C₀, fun C le => ?_⟩
  have bounds := H C le
  unfold longSteps longQubits at bounds
  simp only [← T_eq_mul] at bounds
  exact bounds

/-- Theorem 38.5, parts (a), (b), (c), (d). The programs carry out the algorithms of Section 30 with the algorithms of
Proposition 38.2. -/
theorem exists_idealCost : ∃ᵈ (P : Programs) (C₀ : ℕ), ∀ C ≥ C₀, IdealCost C (fun _ _ _ => True)
    P.forms.prog P.vectors.prog P.subfields.prog P.aux.prog P.sample.prog (idealC devC) devC :=
  exists_costs h devC one_le_devC fun _ _ _ _ _ K _ _ _ _ => deviation K

/-- The same for the fields with one complex conjugation, the totally real and CM fields ((b)), for which Lemma 29.11
holds with the constant `2`. -/
theorem exists_idealCost_unique :
    ∃ᵈ (P : Programs) (C₀ : ℕ), ∀ C ≥ C₀, IdealCost C (fun K _ _ => conjugationCount K = 1)
    P.forms.prog P.vectors.prog P.subfields.prog P.aux.prog P.sample.prog (idealC 2) 2 :=
  exists_costs h 2 one_le_two fun _ _ _ _ h _ _ _ _ φ => deviation_of_unique (conjCount_congr φ ▸ h)

end QL.Iso
