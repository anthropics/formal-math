/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Coins
public import QL.Text.Alg.Ask.Sampling
import QL.Run.Short.Subst

/-! # The time of the calls of a sampling oracle (P01 Definition 9.5) -/

public section

namespace QL

variable {Γ : Ctx} {cs : ℕ}

theorem Poly.samplingInstance {D : Γ.ι → ℕ} {b : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℤ}
    {S : ∀ i, Matrix (Fin (D i)) (Fin (D i)) ℚ} {c : ∀ i, Fin (D i) → ℚ} {e : Γ.ι → Bool} (hb : Poly Γ b)
    (hS : Poly Γ S) (hc : Poly Γ c) (he : Poly Γ e) : Poly Γ fun i => (⟨D i, b i, S i, c i, e i⟩ : SamplingInstance) :=
  (hb.mk (hS.mk (hc.mk he))).of_enc fun _ => rfl

section
variable {I : Γ.ι → SamplingInstance} (h : Poly Γ I)
include h

theorem Poly.instance_b : Poly Γ fun i => (I i).b :=
  (h.of_enc (b := fun i => ((I i).b, (I i).S, (I i).c, (I i).eighth)) fun _ => rfl).fst
theorem Poly.instance_S : Poly Γ fun i => (I i).S :=
  (h.of_enc (b := fun i => ((I i).b, (I i).S, (I i).c, (I i).eighth)) fun _ => rfl).snd.fst
theorem Poly.instance_c : Poly Γ fun i => (I i).c :=
  (h.of_enc (b := fun i => ((I i).b, (I i).S, (I i).c, (I i).eighth)) fun _ => rfl).snd.snd.fst
theorem Poly.instance_eighth : Poly Γ fun i => (I i).eighth :=
  (h.of_enc (b := fun i => ((I i).b, (I i).S, (I i).c, (I i).eighth)) fun _ => rfl).snd.snd.snd

/-- After P01 Definition D.2: a call is one step and returns at most `b ^ c_s` bits. -/
theorem Feas.sample : Feas Γ (fun _ => baseAns cs) fun i => sample (I i) :=
  .ask ((PolyT.const _).cons h) (.of_le (h.leafCount.pow cs) fun _ _ h => h)

end

/-- After P01 Definition D.2: random bits. -/
theorem Feas.coins {n : Γ.ι → ℕ} (h : PolyU Γ n) : Feas Γ (fun _ => baseAns cs) fun i => coins (n i) :=
  .inr (t := fun i => .ask (S := coinSig) (n i)) (.coin h)

end QL
