/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QL.Tactic.Small
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Functions of the form `(b + o(1)) E` along a filter -/

public section

namespace QL

open Filter Real Topology

variable {ι : Type*} {l : Filter ι} {E f g e : ι → ℝ} {a b c : ℝ}

/-- The scale `E` tends to infinity along `l`. -/
class Scale (l : Filter ι) (E : ι → ℝ) : Prop where
  top : Tendsto E l atTop

instance : Scale atTop fun n : ℕ => (n : ℝ) := ⟨tendsto_natCast_atTop_atTop⟩

theorem Scale.pos (l : Filter ι) (E : ι → ℝ) [h : Scale l E] : ∀ᶠ x in l, 0 < E x := h.top.eventually_gt_atTop 0

/-- `e = (b + o(1)) E` along `l`. -/
@[expose] def Slope (l : Filter ι) (E e : ι → ℝ) (b : ℝ) : Prop := Tendsto (fun x => e x / E x) l (𝓝 b)

namespace Slope

theorem congr' (h : Slope l E e b) (eq : ∀ᶠ x in l, f x = e x) : Slope l E f b :=
  Tendsto.congr' (eq.mono fun _ eq => by simp only [eq]) h

theorem add (hf : Slope l E f a) (hg : Slope l E g b) : Slope l E (fun x => f x + g x) (a + b) := by
  simpa only [Slope, add_div] using Tendsto.add hf hg

theorem neg (h : Slope l E f a) : Slope l E (fun x => -f x) (-a) := by
  simpa only [Slope, neg_div] using Tendsto.neg h

theorem const_mul (h : Slope l E f a) (c : ℝ) : Slope l E (fun x => c * f x) (c * a) := by
  simpa only [Slope, mul_div_assoc] using Tendsto.const_mul c h

variable [Scale l E]

theorem const (c : ℝ) : Slope l E (fun _ => c) 0 := Scale.top.const_div_atTop c

theorem self : Slope l E E 1 := tendsto_const_nhds.congr' ((Scale.pos l E).mono fun _ h => (div_self h.ne').symm)

end Slope

end QL
