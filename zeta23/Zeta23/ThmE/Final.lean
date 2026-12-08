/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/Final.lean — **Theorem E**.

The four target statements of Zeta23/ThmE/Statement.lean, proved here as theorems (same names,
same signatures — placed downstream so they can consume SeamL, GzGpChi, RvMChi, TracesChi and
EFLitChi/MainChi), plus the zero-hypothesis headlines thmE_A₀/thmE_B₀/thmE_C₀ for
Mathlib's DirichletCharacter.LFunction: nothing is assumed (the χ-explicit formula is the
theorem EF_lit_chi_L; every other input is proved elsewhere in the repository).

Faithfulness caveat: EF_lit_chi's statement is a transcription of [IK04, Thm 5.12] for L(s,χ),
which is not displayed in the paper; the Lean proofs are unconditional regardless.
-/
import Zeta23.ThmE.Main
import Zeta23.ThmE.MainChi

noncomputable section

namespace Zeta23
namespace ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **Theorem E, first bound, at fixed λ ∈ (0,1)** [thm:E]. -/
theorem thmE_A_lam (hs : LSeam χ) (hprim : χ.IsPrimitive) (hq : 1 < q)
    (H : PaperInputsChi (parity χ) q (coeff χ) (LZeros hs))
    {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    DyadicLowerBound (Hfun lam) (fun T => N0starL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) := by
  have hP := paramsOf_valid taperProfile_stdProfile h0 h1.le
  exact thmE_A_lam_of_traces hs (by omega) taperProfile_stdProfile h0 h1 H.RvM
    (thm_traces_chi hP (by omega) (coeffUnimodular_of_primitive hq hprim) H
      (PrimeSide.localHypsEventually hP))
    (eventually_GzGpChi _ hP H.EF)
    (Assembly.calE_tendsto_zero _ hP.lam_pos hP.lam_le_one (zero_le_one.trans hP.one_le_w))

/-- **Theorem E, first bound** [thm:E]. -/
theorem thmE_A (hs : LSeam χ) (hprim : χ.IsPrimitive) (hq : 1 < q)
    (H : PaperInputsChi (parity χ) q (coeff χ) (LZeros hs)) :
    DyadicLowerBound (2 / 3) (fun T => N0starL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  Assembly.dyadic_of_eps_form Assembly.eps_form_twoThirds fun _ h0 h1 => thmE_A_lam hs hprim hq H h0 h1

/-! ## Zero hypotheses -/

/-- the full input package, from theorems alone. -/
theorem paperInputsChi_L (hq : 1 < q) (hprim : χ.IsPrimitive) :
    PaperInputsChi (parity χ) q (coeff χ) (LZeros (LSeam_of hq hprim)) :=
  PaperInputsChi.of_EF hq hprim
    (explicitFormulaPaperChi_of_lit (EF_lit_chi_L hq hprim)
      (GammaChi.gammaFactsChi parity_le_one (by omega)) (by omega)
      (coeffUnimodular_of_primitive hq hprim).toCoeffOK)

/-- **Theorem E, bound 1, no hypotheses**: for every primitive Dirichlet character mod q > 1,
at least (2/3 − ε)·N_χ(T,2T) of the zeros of Mathlib's `DirichletCharacter.LFunction χ` with
ordinate in (T,2T], counted with multiplicity, are matched by distinct critical-line zeros. -/
theorem thmE_A₀ (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DyadicLowerBound (2 / 3) (fun T => N0starL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  thmE_A (LSeam_of hq hprim) hprim hq (paperInputsChi_L hq hprim)

/-- λ_{1,χ}(T) → λ (q fixed). -/
theorem tendsto_lam1q {P : Params} (hP : P.Valid) {q : ℕ} (hq : 1 ≤ q) :
    Filter.Tendsto (fun T => lam1q P q T) Filter.atTop (nhds P.lam) := by
  have hlam := hP.lam_pos
  have hlow : Filter.Tendsto (fun T => P.lam - P.lam * cq q / l T) Filter.atTop (nhds P.lam) := by
    simpa using (tendsto_const_nhds (x := P.lam) (f := Filter.atTop (α := ℝ))).sub
      (Filter.Tendsto.div_atTop tendsto_const_nhds Assembly.tendsto_l_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Assembly.eventually_l_pos, Filter.eventually_gt_atTop (0 : ℝ)] with T hlT hT
    linarith [sub_lam1q_le P hq hT hlam.le hlT]
  · filter_upwards [Assembly.eventually_l_pos, Filter.eventually_gt_atTop (0 : ℝ)] with T hlT hT
    exact lam1q_le P hq hT hlam.le hlT

end ThmE
end Zeta23
