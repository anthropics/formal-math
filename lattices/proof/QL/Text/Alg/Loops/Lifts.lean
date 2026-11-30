/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Trials
public import QL.Text.Alg.Law.Upper
import QL.Prob.Coupling.LiftsLaw

/-! # Algorithms and measures

A call that draws from a measure is valued by the upper integral; `pr E t P` is then an upper bound for the probability
that the output of `t` satisfies `P`, without measurability conditions. Couplings of algorithms with measures. -/

public section

open scoped ENNReal

namespace QL

open MeasureTheory Alg

variable {S : Interface} {E : Fn S} {ans : AllowedAnswers S} {α α' β β' γ : Type} [MeasurableSpace β]
  [MeasurableSpace β'] {t : Alg S α} {ν : Measure β} {ν' : Measure β'} {R : α → β → Prop} {δ δ' : ℝ} {N : ℕ}

/-- Calls that are answered by samples from the probability measures `ν q`, which are concentrated on `ans q`. -/
theorem Alg.Upper.of_measures [∀ q, MeasurableSpace (S.Answer q)] (ν : ∀ q, Measure (S.Answer q))
    [∀ q, IsProbabilityMeasure (ν q)] (h : ∀ q, ∀ᵐ a ∂ν q, ans q a) :
    Upper (fun q => upper (ν q)) ans := by
  refine ⟨⟨fun q f g c e => ?_⟩, fun q c f => ?_, fun q f => ?_⟩
  · obtain ⟨g', m, le, eq⟩ := exists_upper_eq (ν q) g
    refine (upper_le (m.const_add c) ?_).trans_eq (by simp [lintegral_add_left, eq])
    filter_upwards [h q, le] with a h₁ h₂ using (e a h₁).trans (add_le_add_right h₂ c)
  · obtain ⟨g, m, le, eq⟩ := exists_upper_eq (ν q) f
    refine (upper_le (m.const_mul c) ?_).trans_eq (by rw [lintegral_const_mul c m, eq])
    filter_upwards [le] with a h using mul_le_mul_right h c
  · choose g m le eq using fun i => exists_upper_eq (ν q) (f i)
    refine (upper_le (Measurable.tsum m) ?_).trans_eq
      ((lintegral_tsum fun i => (m i).aemeasurable).trans (tsum_congr eq))
    filter_upwards [ae_all_iff.2 le] with a h using ENNReal.tsum_le_tsum h

theorem Alg.Law.lifts {μ : PMF α} (h : Law E t μ) (h' : Lifts μ.lex ν R δ) : Lifts (t.wp E 0) ν R δ := h.wp_eq ▸ h'

namespace Lifts

theorem pure [IsProbabilityMeasure ν] {a : α} (h : ∀ b, R a b) : Lifts ((Alg.pure a).wp E 0) ν R δ :=
  const (.of_forall h)

/-- Every law of the answer is close to `μ`. -/
theorem ask {L : Laws S} {q : S.Query} {μ : PMF (S.Answer q)} {R} (h : ∀ μ' ∈ L q, μ'.totalVariation μ ≤ δ)
    (h' : Lifts μ.lex ν R 0) : Lifts ((Alg.ask q).wp (L.fn 0) 0) ν R δ := fun f g hg h1 hf =>
  (Laws.fn_le fun μ' mem => zero_add δ ▸ h'.pmf_of_tv le_rfl (h μ' mem) f g hg h1 hf).trans_eq (zero_add _)

theorem map (h : Lifts (t.wp E 0) ν R δ) (φ : α → α') {Q : α' → β → Prop} (hQ : ∀ a b, R a b → Q (φ a) b) :
    Lifts ((t.bind fun a => .pure (φ a)).wp E 0) ν Q δ := h.comap φ hQ

variable (hE : Upper E ans)
include hE

theorem and_sure (h : Lifts (t.wp E 0) ν R δ) {P : α → Prop} (hP : t.Sure ans P) :
    Lifts (t.wp E 0) ν (fun a b => R a b ∧ P a) δ := fun f g hg h1 hf =>
  (wp_mono hE.good fun a o => (Set.indicator_of_mem (s := {a | P a}) (hP a o) f).ge).trans
    (h _ g hg (fun a => (Set.indicator_le_self _ _ a).trans (h1 a)) fun a b r =>
      Set.indicator_apply_le' (fun ha => hf a b ⟨r, ha⟩) fun _ => zero_le)

theorem mapA (h0 : 0 ≤ δ) {x : Fin N → γ} {k : γ → Alg S α} {ν : Fin N → Measure β} [∀ j, IsProbabilityMeasure (ν j)]
    {R : Fin N → α → β → Prop} (h : ∀ j, Lifts ((k (x j)).wp E 0) (ν j) (R j) δ) :
    Lifts ((mapA (List.ofFn x) k).wp E 0) (Measure.pi ν)
      (fun l y => ∃ a : Fin N → α, l = List.ofFn a ∧ ∀ j, R j (a j) (y j)) (N * δ) :=
  hE.wp_mapA_ofFn x k ▸ (seq (fun _ => hE.sub) h0 h).comap List.ofFn fun a _ r => ⟨a, rfl, r⟩

theorem tab (h0 : 0 ≤ δ) {ι : Type} [Fintype ι] [Enumeration ι] [DecidableEq ι] {k : ι → Alg S α} {ν : ι → Measure β}
    [∀ i, IsProbabilityMeasure (ν i)] {R : ι → α → β → Prop} (h : ∀ i, Lifts ((k i).wp E 0) (ν i) (R i) δ) :
    Lifts ((tab k).wp E 0) (Measure.pi ν) (fun a y => ∀ i, R i (a i) (y i)) (Fintype.card ι * δ) := by
  let e := List.Nodup.getEquivOfForallMemList Enumeration.list Enumeration.nodup (Enumeration.complete (ι := ι))
  rw [hE.wp_tab e (List.ofFn_get _).symm, ← Fintype.card_congr e, Fintype.card_fin]
  refine ((seq (fun _ => hE.sub) h0 fun j => h (e j)).comap (· ∘ e.symm)
    (Q := fun a y => ∀ j, R (e j) (a (e j)) (y j)) fun a y r j => by simpa using r j).map_right
      (measurePreserving_piCongrLeft ν e) fun a y r i => ?_
  obtain ⟨j, rfl⟩ := e.surjective i
  simpa [MeasurableEquiv.piCongrLeft] using r j

variable [IsProbabilityMeasure ν] (h : Lifts (t.wp E 0) ν R δ) (h0 : 0 ≤ δ)
include h h0

theorem bind [SFinite ν'] (h0' : 0 ≤ δ') {k : α → Alg S γ} {Q : γ → β × β' → Prop}
    (hk : ∀ a b, R a b → Lifts ((k a).wp E 0) ν' (fun c b' => Q c (b, b')) δ') :
    Lifts ((t.bind k).wp E 0) (ν.prod ν') Q (δ + δ') := h.comp_prod (fun _ => hE.sub) h0 h0' hk

theorem bind_kernel (h0' : 0 ≤ δ') {k : α → Alg S γ} {K : β → Measure β'} (hK : Measurable K) {Q : γ → β' → Prop}
    (hk : ∀ a b, R a b → Lifts ((k a).wp E 0) (K b) Q δ') : Lifts ((t.bind k).wp E 0) (ν.bind K) Q (δ + δ') :=
  h.comp (fun _ => hE.sub) h0 h0' hK hk

end Lifts

end QL
