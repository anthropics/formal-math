/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.CoinMap
public import QL.Algo.Draw.Gaussian.Cont
public import QL.Prob.Coupling.Lifts
import QL.Prob.Measure.Interval
import QL.Prob.Coupling.LiftsLaw

/-! # Values that are computed from a string of random bits, and their couplings with exact variables -/

public section

namespace QL

open MeasureTheory Set

namespace CoinMap

variable {α α' β β' : Type} [MeasurableSpace β] [MeasurableSpace β']
  {s : CoinMap α} {t : CoinMap α'} {R S : α → β → Prop} {R' : α' → β' → Prop} {ν : Measure β} {ν' : Measure β'}
  {ε ε' : ℝ}

private theorem bits_singleton {len : ℕ} (ω : Fin len → Bool) : bits len {ω} = 2⁻¹ ^ len := by
  simp [ENNReal.inv_pow]

private theorem measurePreserving_equiv {len : ℕ} [DiscreteMeasurableSpace β] (e : β ≃ (Fin len → Bool))
    (h : ∀ y, ν {y} = 2⁻¹ ^ len) : MeasurePreserving e ν (bits len) :=
  ⟨.of_discrete, Measure.ext_of_singleton fun ω => by
    rw [Measure.map_apply .of_discrete (.singleton ω), bits_singleton, ← e.image_symm_eq_preimage, image_singleton, h]⟩

namespace Near

theorem map (h : s.Near R ν ε) {f : α → α'} {g : β → β'} (hg : MeasurePreserving g ν ν')
    (hR : ∀ a b, R a b → R' (f a) (g b)) : (s.map f).Near R' ν' ε :=
  Measure.Coupled.map h (.id _) hg fun _ _ => hR _ _

theorem map_right {S : α → β' → Prop} (h : s.Near R ν ε) {g : β → β'} (hg : MeasurePreserving g ν ν')
    (hR : ∀ a b, R a b → S a (g b)) : s.Near S ν' ε := h.map (f := id) hg hR

theorem mono (h : s.Near R ν ε) (hR : ∀ a b, R a b → S a b) (le : ε ≤ ε') : s.Near S ν ε' :=
  Measure.Coupled.mono h (fun _ _ => hR _ _) le

theorem and_notMem (h : s.Near R ν ε) {A : Set β} (hA : ν.real A ≤ ε') :
    s.Near (fun a b => R a b ∧ b ∉ A) ν (ε + ε') := Measure.Coupled.and_notMem h hA

theorem prod (h : s.Near R ν ε) (h' : t.Near R' ν' ε') :
    (s.prod t).Near (fun a b => R a.1 b.1 ∧ R' a.2 b.2) (ν.prod ν') (ε + ε') := by
  have join : MeasurePreserving (Fin.appendEquiv s.len t.len) ((bits _).prod (bits _)) (bits _) :=
    measurePreserving_equiv _ fun ω => by
      rw [← singleton_prod_singleton, Measure.prod_prod, bits_singleton, bits_singleton, pow_add]
  exact (Measure.Coupled.prod h h').map join (.id _) fun _ _ => by simp [CoinMap.prod]

theorem pi (h : s.Near R ν ε) (r : ℕ) :
    (s.pi r).Near (fun a b => ∀ i, R (a i) (b i)) (.pi fun _ => ν) (r * ε) := by
  have := Measure.Coupled.isProbabilityMeasure_right h
  have join : MeasurePreserving ((Equiv.curry ..).symm.trans (finProdFinEquiv.arrowCongr (.refl Bool)))
      (.pi fun _ : Fin r => bits s.len) (bits _) :=
    measurePreserving_equiv _ fun ω => by simp [ENNReal.inv_pow, ← pow_mul, mul_comm]
  refine ((Measure.Coupled.pi fun _ : Fin r => h).map join (.id _) fun _ _ => ?_).mono (fun _ _ => id) (by simp)
  simp [CoinMap.pi]

theorem lifts (h : s.Near R ν ε) : Lifts (lintegral (bits s.len)) ν (fun ω y => R (s.run ω) y) ε := .of_coupled h

end Near

theorem near_bit : bit.Near Eq (ProbabilityTheory.uniformOn univ) 0 := by
  have join : MeasurePreserving (Equiv.funUnique (Fin 1) Bool).symm (ProbabilityTheory.uniformOn univ) (bits 1) :=
    measurePreserving_equiv _ fun b => by
      rw [ProbabilityTheory.uniformOn_univ]
      simp
  exact Measure.Coupled.refl.map join (.id _) fun _ _ => id

/-- The bits are the first binary digits of a uniform number in `[0, 1)`. -/
theorem near_unif (c : ℕ) :
    (unif c).Near (fun q u => u ∈ Ico (0 : ℝ) 1 ∧ q = (⌊2 ^ c * u⌋₊ / 2 ^ c : ℝ)) (volume.restrict (Ico 0 1)) 0 := by
  have : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨digits, uniform, num⟩ := Draw.exists_digits c
  refine .of_map (f := digits) uniform ?_
  rw [measureReal_restrict_apply' measurableSet_Ico]
  refine (measureReal_mono (fun u hu => hu.1 ⟨hu.2, ?_⟩) (by simp)).trans_eq measureReal_empty
  simp [unif, num u hu.2, mul_comm]

theorem near_gauss {c : ℕ} (hc : 8 ≤ c) :
    (gauss c).Near (fun q (x : ℝ) => |x - q| ≤ 2⁻¹ ^ c) (gaussianMeasure ℝ 1) (2⁻¹ ^ c) := by
  obtain ⟨γ, _, fst, snd, bad⟩ := Draw.exists_coupling_contOf hc
  exact .of_measure (α := Fin (5 * c) → Bool) fst snd (by simpa only [not_le, gauss] using bad)

end CoinMap

theorem Draw.lifts_contLaw {p : ℕ} (hp : 8 ≤ p) :
    Lifts (Draw.contLaw p).lex (gaussianMeasure ℝ 1) (fun a x => |x - a| ≤ 2⁻¹ ^ p) (2⁻¹ ^ p) := by
  have coupled := (CoinMap.near_gauss hp).lifts
  rw [← PMF.lex_eq_lintegral] at coupled
  exact coupled.pmf_map _ fun _ _ => id

/-- The number of bits and the value are computed in polynomial time. -/
structure PolyCoins (Γ : Ctx) {α : Γ.ι → Type} [∀ i, Enc (α i)] (s : ∀ i, CoinMap (α i)) : Prop where
  len : PolyU Γ fun i => (s i).len
  run : Poly (Γ.all fun i => Fin (s i).len → Bool) fun p => (s p.1).run p.2.1

namespace PolyCoins

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {s : ∀ i, CoinMap (α i)}
  {t : ∀ i, CoinMap (β i)} {c : Γ.ι → ℕ}

private theorem of {l : Γ.ι → ℕ} {F : ∀ i, (Fin (l i) → Bool) → α i} (len : PolyU Γ l)
    (run : Poly (Γ.all fun i => Fin (l i) → Bool) fun p => F p.1 p.2.1) : PolyCoins Γ fun i => ⟨l i, F i⟩ := ⟨len, run⟩

@[poly] theorem prod (h : PolyCoins Γ s) (h' : PolyCoins Γ t) : PolyCoins Γ fun i => (s i).prod (t i) := by
  obtain ⟨len, run⟩ := h
  obtain ⟨len', run'⟩ := h'
  exact of (by poly) (by poly)

@[poly] theorem pi (h : PolyCoins Γ s) (hc : PolyU Γ c) : PolyCoins Γ fun i => (s i).pi (c i) := by
  obtain ⟨len, run⟩ := h
  exact of (by poly) (.lam (.fin hc.weaken)
    (run.feed (f := fun i => (s i).run) Ctx.Le.refl.ext⁺ (by poly) fun _ => trivial))

@[poly] theorem bit : PolyCoins Γ fun _ => CoinMap.bit := of (by poly) (by poly)

@[poly] theorem unif (hc : PolyU Γ c) : PolyCoins Γ fun i => CoinMap.unif (c i) := of hc (by poly)

end PolyCoins

end QL
