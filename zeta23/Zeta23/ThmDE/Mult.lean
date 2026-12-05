/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmDE/Mult.lean — the multiplicity-aware Theorem D for Dirichlet L-functions ([thm:E]'s last
clause, "Theorem D holds likewise", with the paper's stated constants): for every primitive χ mod
q > 1 and Mathlib's
DirichletCharacter.LFunction χ, NO hypotheses,
  thmE_D₀_simple_mult : (HD 1 − ε)·N_χ(T,2T) ≤ N^s_{0,χ}(T,2T)   [HD 1 = 0.6725…, simple ∧ on-line]
  thmE_D₀_dist_mult   : (GD 1 − ε)·N_χ(T,2T) ≤ N_{d,χ}(T,2T)     [GD 1 = 0.83625…, distinct].
Pattern: Zeta23/ThmD/Mult.lean (ζ) — the ThmDE Endgame (thmDChi_abstract) with seamA ↦ seamA_mult2 /
seamA_mult3 (+ Nd_lower_c3), then the ThmDE/Final wiring and eps_form_HD / the GD = (HD+1)/2 trick.
Credits: the multiplicity-aware zero side / seams are Assembly/SeamMult.lean and ZeroSide/Mult.lean;
the ζ template is ThmD/Mult.lean.
-/
import Zeta23.ThmDE.Final
import Zeta23.ThmD.Mult

noncomputable section

open Filter Asymptotics Topology Real
open RHLinalg

namespace Zeta23
namespace ThmDE

open Assembly ThmD ThmE

/-- both mult lines at fixed λ ∈ (0,1), abstract zero configuration with the χ-inputs. -/
theorem thmDChi_mult_lam_abstract (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ)
    (hcu : CoeffUnimodular q cf) (H : PaperInputsChi κ q cf Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) :
    DyadicLowerBound (HD P.lam) (fun T => Z.N0s T (2 * T)) (fun T => Z.N T (2 * T)) ∧
    DyadicLowerBound (GD P.lam) (fun T => Z.Nd T (2 * T)) (fun T => Z.N T (2 * T)) :=
  (concreteDChiSetup Z κ hq cf hcu H P hP).thmD_mult_pair hP hlam
    (tendsto_N_atTop_chi q Z hq H.RvM)
    (fun _ h => isLittleO_N_of_isLittleO_Tl_chi q Z hq H.RvM h)

/-! ## L(s,χ): fixed λ, then λ → 1⁻ — NO hypotheses -/

section Dirichlet

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem thmE_D_mult_lam (hq : 1 < q) (hprim : χ.IsPrimitive) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) :
    DyadicLowerBound (HD lam) (fun T => N0simpleL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) ∧
    DyadicLowerBound (GD lam) (fun T => NdistL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) := by
  have hP := paramsOf_valid taperProfile_stdProfile h0 h1.le
  simpa [paramsOf] using thmDChi_mult_lam_abstract (LZeros (LSeam_of hq hprim)) (parity χ)
    (by omega) (coeff χ) (coeffUnimodular_of_primitive hq hprim) (paperInputsChi_L hq hprim)
    (paramsOf stdProfile lam) hP h1

/-- **0.6725… of the zeros of L(s,χ) are SIMPLE AND ON THE CRITICAL LINE, UNCONDITIONAL** (every
primitive χ mod q > 1; multiplicity-aware Theorem D: HD 1 = 2 − 1/c₁* = 3/2 − cot(1/√2)/√2). -/
theorem thmE_D₀_simple_mult (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DyadicLowerBound (HD 1) (fun T => N0simpleL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  eps_form_HD (N := fun T => (NcountL χ T (2 * T) : ℝ))
    (lower := fun T => (N0simpleL χ T (2 * T) : ℝ))
    (fun _ => Nat.cast_nonneg _) fun _ hl1 hl2 => (thmE_D_mult_lam hq hprim (by linarith) hl2).1

/-- **(3 − 1/c₁*)/2 = 0.83625… of the zeros of L(s,χ) are DISTINCT, UNCONDITIONAL.** -/
theorem thmE_D₀_dist_mult (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DyadicLowerBound (GD 1) (fun T => NdistL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  eps_form_GD (N := fun T => (NcountL χ T (2 * T) : ℝ))
    (lower := fun T => (NdistL χ T (2 * T) : ℝ))
    (fun _ => Nat.cast_nonneg _) fun _ hl1 hl2 => (thmE_D_mult_lam hq hprim (by linarith) hl2).2

end Dirichlet

end ThmDE
end Zeta23

end
