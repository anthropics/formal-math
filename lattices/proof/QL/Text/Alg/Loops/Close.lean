/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Tab
import QL.Prob.Sampling.Retry
import QL.Prob.Distance.Rules
public import QL.Text.Alg.Loops.Attempts

/-! # Algorithms whose output has a law near a given one -/

public section

namespace QL.Alg

variable {S S' : Interface} {α β ι : Type} {L : Laws S} {L' : Laws S'}

/-- The output of `t` has a law within statistical distance `ε` of `μ`. -/
@[expose] def Close (L : Laws S) (t : Alg S α) (μ : PMF α) (ε : ℝ) : Prop := ∃ ν, t.Dist L ν ∧ ν.totalVariation μ ≤ ε

namespace Close

variable {t : Alg S α} {μ μ' : PMF α} {ε ε' : ℝ}

theorem mono (h : Close L t μ ε) (le : ε ≤ ε') : Close L t μ ε' := h.imp fun _ h => ⟨h.1, h.2.trans le⟩

theorem of_dist (h : t.Dist L μ) : Close L t μ 0 := ⟨μ, h, μ.tv_self.le⟩

theorem nonneg (h : Close L t μ ε) : 0 ≤ ε := h.elim fun ν h => (ν.tv_nonneg μ).trans h.2

theorem pure (a : α) (hε : 0 ≤ ε) : Close L (.pure a) (.pure a) ε := (of_dist (.pure a)).mono hε

theorem congr (h : Close L t μ ε) (e : μ = μ') : Close L t μ' ε := e ▸ h

theorem trans (h : Close L t μ ε) (h' : μ.totalVariation μ' ≤ ε') : Close L t μ' (ε + ε') :=
  h.imp fun ν h => ⟨h.1, (ν.tv_triangle μ μ').trans (add_le_add h.2 h')⟩

/-- The errors add up. -/
theorem bind {k : α → Alg S β} {κ : α → PMF β} (h : Close L t μ ε)
    (hk : ∀ a, t.Out L.ans a → Close L (k a) (κ a) ε') : Close L (t.bind k) (μ.bind κ) (ε + ε') := by
  obtain ⟨ν, dist, close⟩ := h
  have next (a) (ha : a ∈ ν.support) : Close L (k a) (κ a) ε' := hk a (dist.out ha)
  have : Nonempty (PMF β) := ⟨μ.bind κ⟩
  choose! ν' dist' close' using next
  exact ⟨ν.bind ν', dist.bind dist', PMF.tv_bind_bind_le close close'⟩

theorem map (h : Close L t μ ε) (g : α → β) : Close L (t.bind fun a => .pure (g a)) (μ.map g) ε := by
  obtain ⟨ν, dist, close⟩ := h
  exact ⟨ν.map g, dist.map g, (ν.tv_map_le μ g).trans close⟩

theorem map_step [Enc β] {l} (h : Close L t μ ε) (g : α → β) :
    Close L (t.bind fun a => .step l (g a)) (μ.map g) ε := h.map g

/-- What follows is deterministic. -/
theorem bind_pure {k : α → Alg S β} {g : α → β} (h : Close L t μ ε) (hk : ∀ a, (k a).Dist L (.pure (g a))) :
    Close L (t.bind k) (μ.map g) ε :=
  (h.bind fun a _ => of_dist (hk a)).mono (add_zero ε).le

theorem step [Enc β] {l} {b : β} {k : β → Alg S α} (h : Close L (k b) μ ε) : Close L ((Alg.step l b).bind k) μ ε := h

theorem inl (h : Close L t μ ε) : Close (L.add L') t.inl μ ε := h.imp fun _ h => ⟨h.1.inl, h.2⟩

theorem tab [Enumeration ι] [DecidableEq ι] [Fintype ι] {f : ι → Alg S β} {κ : ι → PMF β} {ε : ι → ℝ}
    (h : ∀ i, Close L (f i) (κ i) (ε i)) : Close L (tab f) (.pi κ) (∑ i, ε i) := by
  choose ν dist close using h
  exact ⟨.pi ν, .tab dist, (PMF.tv_pi_le ν κ).trans (Finset.sum_le_sum fun i _ => close i)⟩

theorem forEach {l : List β} {s : α} {k : β → α → Alg S α} {κ : β → α → PMF α}
    (h : ∀ x s, Close L (k x s) (κ x s) ε) :
    Close L (forEach l s k) (l.foldlM (fun s x => κ x s) s) (l.length * ε) := by
  choose ν dist close using h
  exact ⟨_, .forEach fun x _ => dist x, PMF.tv_foldlM_le (fun x _ => close x) _⟩

/-- If an attempt fails with probability at most `1 - 1 / c`, the errors of all attempts add up to at most `c ε`. -/
theorem tries {t : Alg S (Option α)} {μ : PMF (Option α)} {c : ℝ} (h : Close L t μ ε) (hc : 0 < c)
    (fails : μ.real none ≤ 1 - c⁻¹) (n : ℕ) : Close L (tries n t) (μ.tries n) (c * ε) := by
  obtain ⟨ν, dist, close⟩ := h
  refine ⟨ν.tries n, dist.tries n, (PMF.tv_tries_le_sum ..).trans ?_⟩
  have lt : μ.real none < 1 := fails.trans_lt (sub_lt_self _ (by positivity))
  have geom : ∑ j ∈ Finset.range n, μ.real none ^ j ≤ c :=
    calc _ ≤ (1 - μ.real none)⁻¹ :=
          sum_le_hasSum _ (fun _ _ => pow_nonneg (μ.real_nonneg _) _) (hasSum_geometric_of_lt_one (μ.real_nonneg _) lt)
      _ ≤ c := inv_le_of_inv_le₀ hc (by linarith)
  rw [← Finset.sum_mul]
  exact mul_le_mul geom close (PMF.tv_nonneg ..) hc.le

end Close

end QL.Alg
