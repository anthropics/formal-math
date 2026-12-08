/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Residue calculus on rectangles beyond one simple pole.
Used for the weighted contour integral ∮ H·Λ'/Λ and for the Riemann–von Mangoldt count
N(T₁,T₂) = (1/2πi)∮ Λ'/Λ.

* `residueTheorem_finset`: f holomorphic on Rectangle z w minus a finite set S of interior points, with
  f − A p/(s − p) bounded near each p ∈ S  ⟹  RectangleIntegral' f z w = Σ_{p∈S} A p.
  (Induction on S: subtract one principal part, remove the singularity, recurse.)
* `rectangleIntegral'_mul_logDeriv` (the "argument principle with weight"): f, g analytic on a
  neighbourhood of each point of Rectangle z w, f ≠ 0 on the border, Z = the (finite) zero set of
  f in the rectangle  ⟹  RectangleIntegral' (g · f'/f) z w = Σ_{ρ∈Z} ord_ρ(f) · g(ρ).
* `finite_zeros_rectangle`, `rectangleIntegral'_mul_logDeriv'`: the zero set is finite; self-contained form.
-/
import Zeta23.FromPNTPlus.ResidueCalcOnRectangles
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv

open Complex Set Topology Filter Asymptotics Real

noncomputable section

namespace Zeta23
namespace Analytic

/-- **Residue theorem on a rectangle for finitely many simple poles.** -/
theorem residueTheorem_finset {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (S : Finset ℂ) (A : ℂ → ℂ)
    (hS : ∀ p ∈ S, Rectangle z w ∈ 𝓝 p)
    (fHolo : HolomorphicOn f (Rectangle z w \ (S : Set ℂ)))
    (near : ∀ p ∈ S, (f - fun s => A p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = ∑ p ∈ S, A p := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp only [Finset.coe_empty, sdiff_empty] at fHolo
    rw [Finset.sum_empty]
    change (1 / (2 * π * I)) • RectangleIntegral f z w = 0
    rw [fHolo.vanishesOnRectangle subset_rfl, smul_zero]
  | @insert p S hpS ih =>
    have hp : Rectangle z w ∈ 𝓝 p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Rectangle z w ∈ 𝓝 q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set P : ℂ → ℂ := fun s => A p / (s - p) with hP
    set f₁ : ℂ → ℂ := f - P with hf₁
    set f₂ : ℂ → ℂ := Function.update f₁ p (limUnder (𝓝[≠] p) f₁) with hf₂
    have hPdiff : ∀ s, s ≠ p → DifferentiableAt ℂ P s := fun s hs => by
      have : s - p ≠ 0 := sub_ne_zero.mpr hs; simp only [hP]; fun_prop (disch := assumption)
    have hf₁holo : HolomorphicOn f₁ (Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ)) :=
      fHolo.sub fun s hs => (hPdiff s fun h => hs.2 (by simp [h])).differentiableWithinAt
    have hsdiff : Rectangle z w \ ((insert p S : Finset ℂ) : Set ℂ) = (Rectangle z w \ (S : Set ℂ)) ∩ {p}ᶜ := by
      ext x; simp only [Finset.coe_insert, Set.mem_sdiff, mem_insert_iff, Finset.mem_coe, not_or,
        mem_inter_iff, mem_compl_iff, mem_singleton_iff]; tauto
    obtain ⟨U, hU, hbdd⟩ := IsBigO_to_BddAbove (near p (Finset.mem_insert_self p S))
    have hV : U ∩ (Rectangle z w \ (S : Set ℂ)) ∈ 𝓝 p :=
      Filter.inter_mem hU (Filter.inter_mem hp (S.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simpa using hpS)))
    have hf₂V : DifferentiableOn ℂ f₂ (U ∩ (Rectangle z w \ (S : Set ℂ))) :=
      differentiableOn_update_limUnder_of_bddAbove hV
        (hf₁holo.mono fun s ⟨⟨_, hs⟩, hsp⟩ => hsdiff.symm ▸ ⟨hs, hsp⟩)
        (hbdd.mono (image_mono (Set.sdiff_subset_sdiff_left inter_subset_left)))
    have hf₂eq : ∀ s, s ≠ p → f₂ s = f₁ s := fun s hs => Function.update_of_ne hs _ _
    have hf₂holo : HolomorphicOn f₂ (Rectangle z w \ (S : Set ℂ)) := fun s hs => by
      by_cases hsp : s = p
      · rw [hsp]; exact (hf₂V.differentiableAt hV).differentiableWithinAt
      · have hpc : {p}ᶜ ∈ 𝓝[Rectangle z w \ (S : Set ℂ)] s :=
          mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hsp)
        have h1 : DifferentiableWithinAt ℂ f₁ ((Rectangle z w \ (S : Set ℂ)) ∩ {p}ᶜ) s :=
          hsdiff ▸ hf₁holo s (hsdiff.symm ▸ ⟨hs, hsp⟩)
        exact ((differentiableWithinAt_inter' hpc).mp h1).congr_of_eventuallyEq
          (by filter_upwards [hpc] with x hx using hf₂eq x hx) (hf₂eq s hsp)
    have near₂ : ∀ q ∈ S, (f₂ - fun s => A q / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := fun q hq => by
      have hqp : q ≠ p := fun h => hpS (h ▸ hq)
      have hev : ((f - fun s => A q / (s - q)) - P) =ᶠ[𝓝[≠] q] (f₂ - fun s => A q / (s - q)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hqp)] with s hs
        simp only [Pi.sub_apply, hf₂eq s hs, hf₁]; ring
      exact ((near q (Finset.mem_insert_of_mem hq)).sub
        (((hPdiff q hqp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ)).congr' hev EventuallyEq.rfl
    have hborder : EqOn f (f₂ + P) (RectangleBorder z w) := fun s hs => by
      have hsp : s ≠ p := fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)
      simp only [Pi.add_apply, hf₂eq s hsp, hf₁, Pi.sub_apply, sub_add_cancel]
    have hi₂ : RectangleBorderIntegrable f₂ z w := ContinuousOn.rectangleBorder_integrable (hf₂holo.continuousOn.mono
      fun s hs => ⟨rectangleBorder_subset_rectangle z w hs, fun hsS => not_mem_rectangleBorder_of_rectangle_mem_nhds (hS' s hsS) hs⟩)
    have hiP : RectangleBorderIntegrable P z w := ContinuousOn.rectangleBorder_integrable fun s hs =>
      (hPdiff s fun h => not_mem_rectangleBorder_of_rectangle_mem_nhds hp (h ▸ hs)).continuousAt.continuousWithinAt
    rw [RectangleIntegral'_congr hborder, Finset.sum_insert hpS]
    show (1 / (2 * π * I)) • RectangleIntegral (f₂ + P) z w = _
    rw [RectangleBorderIntegrable.add hi₂ hiP, smul_add]
    show RectangleIntegral' f₂ z w + RectangleIntegral' P z w = _
    rw [ih hS' hf₂holo near₂, ResidueTheoremInRectangle hre him hp, add_comm]

/-- The zero set of a function analytic on a neighbourhood of every point of a rectangle and
nonvanishing at one of its points is finite. -/
theorem finite_zeros_rectangle {f : ℂ → ℂ} {z w : ℂ} (hf : AnalyticOnNhd ℂ f (Rectangle z w))
    {x : ℂ} (hx : x ∈ Rectangle z w) (hfx : f x ≠ 0) :
    (Rectangle z w ∩ f ⁻¹' {0}).Finite := by
  have hcomp : IsCompact (Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  refine (hcomp.of_isClosed_subset
    (hf.continuousOn.preimage_isClosed_of_isClosed hcomp.isClosed isClosed_singleton)
    inter_subset_left).finite ?_
  rw [inter_comm]
  exact isDiscrete_of_codiscreteWithin
    (hf.preimage_zero_mem_codiscreteWithin hfx hx
      ⟨⟨x, hx⟩, (by rw [rectangle_eq_convexHull]; exact convex_convexHull ℝ _ : Convex ℝ (Rectangle z w)).isPreconnected⟩)

/-! ## Meromorphic version: finitely many zeros AND poles inside the rectangle

Intended for f = completedRiemannZeta (simple poles at 0 and 1, residues ∓1):
(1/2πi) ∮ g·(f'/f) = Σ_{zeros ρ} ord_ρ(f)·g(ρ) − Σ_{poles p} m_p·g(p).
A pole of order m at p is witnessed elementarily by  (s − p)^m · f(s) → c ≠ 0  (s → p, s ≠ p),
which is the shape of Mathlib's `completedRiemannZeta_residue_one` (m = 1). -/

private lemma logDeriv_sub_pow (q : ℂ) (k : ℕ) (s : ℂ) :
    logDeriv (fun s : ℂ => (s - q) ^ k) s = (k : ℂ) / (s - q) := by
  rw [show (fun s : ℂ => (s - q) ^ k) = (fun x : ℂ => x ^ k) ∘ (fun s => s - q) from rfl,
    logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]; simp

private lemma tendsto_slope_nhdsNE {g : ℂ → ℂ} {q : ℂ} (hg : AnalyticAt ℂ g q) :
    Tendsto (fun s => (g s - g q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv g q)) := by
  simpa only [slope_fun_def_field] using hasDerivAt_iff_tendsto_slope.mp hg.differentiableAt.hasDerivAt

private lemma tendsto_mul_logDeriv_nhdsNE {g h : ℂ → ℂ} {q : ℂ}
    (hg : AnalyticAt ℂ g q) (hh : AnalyticAt ℂ h q) (hh0 : h q ≠ 0) :
    Tendsto (fun s => g s * logDeriv h s) (𝓝[≠] q) (𝓝 (g q * logDeriv h q)) :=
  (hg.continuousAt.mul (hh.deriv.continuousAt.div hh.continuousAt hh0) :
    ContinuousAt (fun s => g s * logDeriv h s) q).tendsto.mono_left nhdsWithin_le_nhds

/-- **Weighted argument principle with poles.** f analytic on a neighbourhood of every point of
the closed rectangle except at the finitely many interior points P, where (s − p)^{m p} f(s) → c_p ≠ 0;
g analytic on a neighbourhood of every point; f ≠ 0 on the border; Z = zero set of f in the
rectangle (off P). Then (1/2πi)∮ g·f'/f = Σ_{ρ∈Z} ord_ρ(f) g(ρ) − Σ_{p∈P} m_p g(p). -/
theorem rectangleIntegral'_mul_logDeriv_of_poles {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (Z P : Finset ℂ) (hZP : Disjoint Z P)
    (hPint : ∀ p ∈ P, Rectangle z w ∈ 𝓝 p)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w \ (P : Set ℂ)))
    (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (hZ : ∀ s ∈ Rectangle z w \ (P : Set ℂ), f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w)
    (m : ℂ → ℕ)
    (hpole : ∀ p ∈ P, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun s => (s - p) ^ m p * f s) (𝓝[≠] p) (𝓝 c)) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ - ∑ p ∈ P, (m p : ℂ) * g p := by
  classical
  have hZnotP : ∀ ρ ∈ Z, ρ ∉ P := fun ρ hρ => Finset.disjoint_left.mp hZP hρ
  have hZmem : ∀ ρ ∈ Z, ρ ∈ Rectangle z w \ (P : Set ℂ) := fun ρ hρ => ⟨hZsub hρ, by simpa using hZnotP ρ hρ⟩
  have hZint : ∀ ρ ∈ Z, Rectangle z w ∈ 𝓝 ρ := fun ρ hρ =>
    rectangle_mem_nhds_of_mem_of_not_mem_border hre him (hZsub hρ)
      (fun h => hborder ρ h ((hZ ρ (hZmem ρ hρ)).mpr hρ))
  let A : ℂ → ℂ := fun q => if q ∈ P then -((m q : ℂ) * g q) else (analyticOrderNatAt f q : ℂ) * g q
  have key := residueTheorem_finset (f := fun s => g s * logDeriv f s) hre him (Z ∪ P) A
    (fun q hq => (Finset.mem_union.mp hq).elim (hZint q) (hPint q)) ?holo ?near
  · rw [key, Finset.sum_union hZP, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun q hq => by simp [A, hZnotP q hq])
      (Finset.sum_congr rfl fun q hq => by simp [A, hq])
  case holo =>
    intro s hs
    have hsRP : s ∈ Rectangle z w \ (P : Set ℂ) := ⟨hs.1, by simp [show s ∉ P from fun h => hs.2 (by simp [h])]⟩
    have hfs : f s ≠ 0 := fun h => hs.2 (by simp [(hZ s hsRP).mp h])
    exact ((hg s hs.1).differentiableAt.mul ((hf s hsRP).deriv.differentiableAt.div (hf s hsRP).differentiableAt hfs)).differentiableWithinAt
  case near =>
    intro q hq
    rcases Finset.mem_union.mp hq with hρ | hp
    · have hga := hg q (hZsub hρ)
      by_cases htop : analyticOrderAt f q = ⊤
      · refine (isBigO_zero (1 : ℂ → ℂ) (𝓝[≠] q)).congr' ?_ EventuallyEq.rfl
        filter_upwards [mem_nhdsWithin_of_mem_nhds (analyticOrderAt_eq_top.mp htop).eventually_nhds] with s hs
        have hds : deriv f s = 0 := by have h0 : f =ᶠ[𝓝 s] fun _ => (0 : ℂ) := hs; rw [h0.deriv_eq]; simp
        simp [A, hZnotP q hρ, logDeriv_apply, hds, analyticOrderNatAt, htop]
      obtain ⟨h, hh, hh0, hfh⟩ := (hf q (hZmem q hρ)).analyticOrderAt_ne_top.mp htop
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          (analyticOrderNatAt f q : ℂ) * ((g s - g q) / (s - q)) + g s * logDeriv h s
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hfh.eventually_nhds,
          mem_nhdsWithin_of_mem_nhds (hh.continuousAt.eventually_ne hh0),
          mem_nhdsWithin_of_mem_nhds hh.eventually_analyticAt] with s hs hfs hhs hhas
        have hfs' : f =ᶠ[𝓝 s] fun x => (x - q) ^ analyticOrderNatAt f q • h x := hfs
        have hld : logDeriv f s = (analyticOrderNatAt f q : ℂ) / (s - q) + logDeriv h s := by
          rw [show logDeriv f s = logDeriv (fun s => (s - q) ^ analyticOrderNatAt f q * h s) s by
                simp only [logDeriv_apply, hfs'.deriv_eq, hfs'.self_of_nhds, smul_eq_mul],
              logDeriv_mul (f := fun s : ℂ => (s - q) ^ analyticOrderNatAt f q) (g := h) s
                (pow_ne_zero _ (sub_ne_zero.mpr (by simpa using hs))) hhs (by fun_prop) hhas.differentiableAt, logDeriv_sub_pow]
        simp only [Pi.sub_apply, hld, A, if_neg (hZnotP q hρ)]; ring
      exact ((((tendsto_slope_nhdsNE hga).const_mul (analyticOrderNatAt f q : ℂ)).add
        (tendsto_mul_logDeriv_nhdsNE hga hh hh0)).isBigO_one ℂ).congr' hexp EventuallyEq.rfl
    · obtain ⟨c, hc, hT⟩ := hpole q hp
      have hga := hg q (mem_of_mem_nhds (hPint q hp))
      set F : ℂ → ℂ := fun s => (s - q) ^ m q * f s with hF
      set G : ℂ → ℂ := Function.update F q c with hG
      have hnear : ∀ᶠ s in 𝓝[≠] q, s ≠ q ∧ s ∈ Rectangle z w \ (P : Set ℂ) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hPint q hp),
          mem_nhdsWithin_of_mem_nhds ((P.finite_toSet.subset (Set.sdiff_subset (t := {q}))).isClosed.isOpen_compl.mem_nhds (by simp)),
          self_mem_nhdsWithin] with s h1 h2 h3
        exact ⟨h3, h1, fun hsP => h2 ⟨hsP, h3⟩⟩
      have hGan : AnalyticAt ℂ G q :=
        analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
          (by filter_upwards [hnear] with s ⟨hsq, hsRP⟩
              exact (((differentiableAt_id.sub_const q).pow _).mul (hf s hsRP).differentiableAt).congr_of_eventuallyEq
                (by filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx using Function.update_of_ne hx _ _))
          (by rw [hG, continuousAt_update_same]; exact hT)
      have hexp : ∀ᶠ s in 𝓝[≠] q,
          g s * logDeriv G s - (m q : ℂ) * ((g s - g q) / (s - q))
            = ((fun s => g s * logDeriv f s) - fun s => A q / (s - q)) s := by
        filter_upwards [hnear, hT.eventually_ne hc, mem_nhdsWithin_of_mem_nhds hGan.eventually_analyticAt]
          with s ⟨hsq, hsRP⟩ hFs _
        have hldF : logDeriv F s = (m q : ℂ) / (s - q) + logDeriv f s := by
          rw [hF, logDeriv_mul (f := fun s : ℂ => (s - q) ^ m q) (g := f) s
            (pow_ne_zero _ (sub_ne_zero.mpr hsq)) (fun h => hFs (by simp [hF, h])) (by fun_prop) (hf s hsRP).differentiableAt,
            logDeriv_sub_pow]
        have hGFs : G =ᶠ[𝓝 s] F := by
          filter_upwards [isOpen_compl_singleton.mem_nhds hsq] with x hx using Function.update_of_ne hx _ _
        simp only [Pi.sub_apply, A, if_pos hp, show logDeriv G s = logDeriv F s by
          simp only [logDeriv_apply, hGFs.deriv_eq, hGFs.self_of_nhds], hldF]; ring
      exact (((tendsto_mul_logDeriv_nhdsNE hga hGan (by simpa [G] using hc)).sub
        ((tendsto_slope_nhdsNE hga).const_mul (m q : ℂ))).isBigO_one ℂ).congr' hexp EventuallyEq.rfl

/-- **Weighted argument principle on a rectangle.** For f, g analytic on a neighbourhood of every
point of the closed rectangle, f nonvanishing on its border, and Z the zero set of f in the
rectangle (as a Finset):  (1/2πi) ∮ g·(f'/f) = Σ_{ρ ∈ Z} ord_ρ(f)·g(ρ). -/
theorem rectangleIntegral'_mul_logDeriv {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w)) (hg : AnalyticOnNhd ℂ g (Rectangle z w))
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle z w, f s = 0 ↔ s ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ := by
  simpa using rectangleIntegral'_mul_logDeriv_of_poles hre him Z ∅ (Finset.disjoint_empty_right _)
    (by simp) (by simpa using hf) hg hborder (by simpa using hZ) hZsub (fun _ => 0) (by simp)

/-- **Strip zero count as a contour integral**: for any function `f` analytic on `[-1, 2] × [T₁, T₂]`
whose zeros `P` all lie in `0 < Re s < 1`, have finite intersection with `(T₁, T₂]`, and avoid the
horizontal edges `Im s = T₁, T₂`, `(1/2πi) ∮_{∂([-1,2]×[T₁,T₂])} f'/f = ∑_{ρ ∈ P, T₁ < Im ρ ≤ T₂} mult ρ`. -/
theorem rectangleIntegral'_logDeriv_strip_eq_finsum {f : ℂ → ℂ} {P : ℂ → Prop} {mult : ℂ → ℕ}
    {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (hf : AnalyticOnNhd ℂ f (Rectangle (-1 + T₁ * I) (2 + T₂ * I)))
    (hfin : ({ρ | P ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}).Finite)
    (hzero : ∀ s, f s = 0 ↔ P s)
    (hstrip : ∀ ρ, P ρ → 0 < ρ.re ∧ ρ.re < 1)
    (hgood₁ : ∀ ρ, P ρ → ρ.im ≠ T₁)
    (hgood₂ : ∀ ρ, P ρ → ρ.im ≠ T₂)
    (hmult : ∀ ρ, P ρ → analyticOrderNatAt f ρ = mult ρ) :
    RectangleIntegral' (logDeriv f) (-1 + T₁ * I) (2 + T₂ * I)
      = ((∑ᶠ ρ ∈ {ρ | P ρ} ∩ {ρ | T₁ < ρ.im ∧ ρ.im ≤ T₂}, mult ρ : ℕ) : ℂ) := by
  classical
  set z : ℂ := -1 + T₁ * I
  set w : ℂ := 2 + T₂ * I
  have ⟨hzre, hzim, hwre, hwim⟩ : z.re = -1 ∧ z.im = T₁ ∧ w.re = 2 ∧ w.im = T₂ := by simp [z, w]
  have hmem : ∀ s : ℂ, s ∈ Rectangle z w ↔ (-1 ≤ s.re ∧ s.re ≤ 2) ∧ (T₁ ≤ s.im ∧ s.im ≤ T₂) := fun s => by
    simp only [Rectangle, mem_reProdIm, hzre, hzim, hwre, hwim,
      uIcc_of_le (show (-1 : ℝ) ≤ 2 by norm_num), uIcc_of_le hT, mem_Icc]
  have hZ : ∀ s ∈ Rectangle z w, f s = 0 ↔ s ∈ hfin.toFinset := fun s hs => by
    obtain ⟨_, hi1, hi2⟩ := (hmem s).mp hs
    rw [Set.Finite.mem_toFinset, hzero]
    exact ⟨fun hp => ⟨hp, lt_of_le_of_ne hi1 (fun h' => hgood₁ s hp h'.symm), hi2⟩, fun h => h.1⟩
  have hZsub : ((hfin.toFinset : Finset ℂ) : Set ℂ) ⊆ Rectangle z w := fun s hs => by
    obtain ⟨hp, hi1, hi2⟩ := (Set.Finite.mem_toFinset hfin).mp hs
    exact (hmem s).mpr ⟨⟨by linarith [(hstrip s hp).1], by linarith [(hstrip s hp).2]⟩, hi1.le, hi2⟩
  have hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0 := fun s hs h0 => by
    have hp := (hzero s).mp h0
    simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, hzre, hzim, hwre, hwim] at hs
    rcases hs with ((⟨_, h'⟩ | ⟨h', _⟩) | ⟨_, h'⟩) | ⟨h', _⟩ <;>
      first | exact hgood₁ s hp h' | exact hgood₂ s hp h' | linarith [(hstrip s hp).1, (hstrip s hp).2]
  have key := rectangleIntegral'_mul_logDeriv (g := fun _ => (1 : ℂ))
    (by rw [hzre, hwre]; norm_num) (by rw [hzim, hwim]; exact hT)
    hf (fun _ _ => analyticAt_const) hborder hfin.toFinset hZ hZsub
  simp only [one_mul, mul_one] at key
  rw [show logDeriv f = fun s => logDeriv f s from rfl, key, finsum_mem_eq_finite_toFinset_sum _ hfin, Nat.cast_sum]
  exact Finset.sum_congr rfl fun ρ hρ => by rw [hmult ρ ((Set.Finite.mem_toFinset hfin).mp hρ).1]

end Analytic
end Zeta23
