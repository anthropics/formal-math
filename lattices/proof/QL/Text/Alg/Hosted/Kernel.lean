/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Basic
import QL.Text.Alg.Hosted.Basic
import QL.Text.Alg.Law.Weights

/-! # Oracles that draw their answer and their next state -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α ω : Type} {ans : AllowedAnswers S} {t : Alg S α} {τ : ℝ≥0∞}

/-- An oracle that draws its answer and its next state. -/
@[expose] noncomputable def _root_.QL.Fn.ofKernel (K : ∀ p : S.Query × ω, PMF (S.Answer p.1 × ω)) : FnT S ω :=
  fun q f m => ∑' z, K (q, m) z * f z.1 z.2

variable {K : ∀ p : S.Query × ω, PMF (S.Answer p.1 × ω)}

theorem good_ofKernel (h : ∀ q m, ∀ z ∈ (K (q, m)).support, ans q z.1) : (Fn.ofKernel K).Good ans :=
  .of_apply fun q _ _ _ le m => PMF.tsum_mul_le_add fun z hz => le z.1 (h q m z hz) z.2

instance good_kernel : (Fn.ofKernel K).Good ⊤ := good_ofKernel fun _ _ _ _ => trivial

/-- Queries with the state, answers with the next state. -/
private abbrev stated (S : Interface) (ω : Type) : Interface := ⟨S.Query × ω, fun p => S.Answer p.1 × ω⟩

/-- The host that asks for the answer and the next state. -/
private def drawing : Host S (stated S ω) ω := fun q m => (ask (S := stated S ω) (q, m)).bind fun z => pure (some z)

private theorem wp_drawing (g : Option (α × ω) → ℝ≥0∞) (m) :
    (t.hosted drawing m).wp ((Laws.one (S := stated S ω) K).fn 0) τ g =
      t.wp (.ofKernel K) τ (fun a m => g (some (a, m))) m := by
  have same : drawing.fn ((Laws.one (S := stated S ω) K).fn 0) τ (g none) = .ofKernel K :=
    funext₃ fun q f m => Law.ask (L := .one (S := stated S ω) K) (q := (q, m)) rfl fun z => f z.1 z.2
  exact same ▸ wp_hosted rfl

variable (K) in
/-- The expectation is linear. -/
theorem exists_weights_kernel (t : Alg S α) (m : ω) :
    ∃ ν : α × ω → ℝ≥0∞, ∑' z, ν z ≤ 1 ∧ ∀ f, t.wp (.ofKernel K) 0 f m = ∑' z, ν z * f z.1 z.2 := by
  obtain ⟨ν, h⟩ := exists_weights (S := stated S ω) (O := K) (t.hosted drawing m)
  have linear f : t.wp (.ofKernel K) 0 f m = ∑' z, ν (some z) * f z.1 z.2 :=
    (wp_drawing (·.elim 0 fun z => f z.1 z.2) m).symm.trans ((h _).trans
      ((Option.some_injective _).tsum_eq (by rintro (_ | _) <;> simp)).symm)
  refine ⟨_, le_trans (by simp [linear]) (wp_le_one (t := t) (f := 1) (good_kernel (K := K)) ?_ le_rfl m), linear⟩
  simp [Fn.ofKernel, PMF.tsum_coe]

/-- If the expected number of rounds is finite, the run ends. -/
theorem one_le_wp_of_rounds {m : ω} (h : t.wp (.ofKernel K) 1 0 m ≠ ⊤) : 1 ≤ t.wp (.ofKernel K) 0 (fun _ _ => 1) m := by
  obtain ⟨ν, -, law⟩ := exists_weights_kernel K t m
  refine one_le_of_halts (t := t.hosted drawing m) (L := .one (S := stated S ω) K) (fun q _ => ⟨K q, rfl⟩)
    ((wp_drawing 0 m).trans_ne h) fun c => ((wp_drawing (fun _ => c) m).trans ?_).le
  simp only [law, mul_one, ENNReal.tsum_mul_right]

/-- If the run ends, the output and the next state have a law. -/
theorem exists_law_kernel {m : ω} (h : 1 ≤ t.wp (.ofKernel K) 0 (fun _ _ => 1) m) :
    ∃ ρ : PMF (α × ω), ∀ f, t.wp (.ofKernel K) 0 f m = ∑' z, ρ z * f z.1 z.2 :=
  have ⟨ν, le, law⟩ := exists_weights_kernel K t m
  ⟨⟨ν, ENNReal.summable.hasSum_iff.2 (le.antisymm (h.trans_eq (by simp [law])))⟩, law⟩

end QL.Alg
