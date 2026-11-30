/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Laws
public import QL.Run.Texts.Draw
import QL.Poly.Tactic.Reuse.Keep

/-! # Uniform laws are sampled, exactly for powers of two and to any precision otherwise; approximate Bernoulli laws -/

public section

namespace QL.Eff

open PMF Draw

variable {Γ : Ctx} {β J : Γ.ι → Type} [∀ i, Enc (β i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
  {ex : Γ.ι → Bool} {k n : Γ.ι → ℕ}

@[poly] theorem uniform_bool [Fintype Bool] [Nonempty Bool] : Eff Γ ex fun _ => uniformOfFintype Bool :=
  fair.congr fun _ => by unfold Cryptography.fair; congr!

@[poly] theorem uniform_fun [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] [∀ i, Fintype (J i → β i)]
    [∀ i, Nonempty (J i → β i)] (hJ : PolyEnum Γ J) (h : Eff Γ ex fun i => uniformOfFintype (β i)) :
    Eff Γ ex fun i => uniformOfFintype (J i → β i) := by
  classical
  let _ i : Fintype (J i) := .ofList _ Enumeration.complete
  exact (pi hJ h.weaken).congr fun _ => by rw [pi_uniform]; congr!

/-! ## Numbers -/

@[poly high] theorem uniformBelow_two_pow (hk : PolyU Γ k) : Eff Γ ex fun i => uniformBelow (2 ^ k i) :=
  ((uniform_fun (.fin hk) uniform_bool).map (poly_num .var)).congr fun _ => map_num _

@[poly] protected theorem uniformBelow (hn : Poly Γ n) : Eff Γ (fun _ => false) fun i => uniformBelow (n i) := by
  have hm : Poly Γ.prec fun p => n p.1 - 1 + 1 := (hn.weaken.nat_sub (.const 1)).nat_succ
  have approx : Eff Γ.prec (fun _ => false) fun p => unifApx (n p.1 - 1 + 1) p.2.1.n :=
    (uniformBelow_two_pow (((Poly.const 2).un_clog hm).un_add Poly.var.un_n)).map (Poly.var.nat_mod hm.weaken)
  refine limit (K := fun i => uniformBelow (n i - 1 + 1)) approx fun p => ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨y, -, rfl⟩ := (mem_support_map_iff ..).1 hx
    exact (mem_support_uniformBelow (by omega)).2 (Nat.mod_lt _ (by omega))
  · exact (tv_unifApx (by omega) _).trans_eq (by simp)

/-- A function of a uniform number below `n`. -/
private theorem map_uniformBelow_lt {f : ∀ i, ℕ → β i} (pos : ∀ i, 0 < n i) (h : Eff Γ ex fun i => uniformBelow (n i))
    (hf : Poly (Γ.ext (fun _ => ℕ) fun i x => x < n i) fun p => f p.1 p.2.1) :
    Eff Γ ex fun i => (uniformBelow (n i)).map (f i) :=
  h.map (hf.feed Ctx.Le.refl.ext .var fun p => (mem_support_uniformBelow (pos _)).1 p.2.2)

/-- The type is numbered by `0, …, n - 1`. -/
theorem uniform_of_uniformBelow [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] {f : ∀ i, ℕ → β i}
    (h : Eff Γ ex fun i => uniformBelow (n i)) (hf : Poly (Γ.ext (fun _ => ℕ) fun i x => x < n i) fun p => f p.1 p.2.1)
    (e : ∀ i, (fun j : Fin (n i) => f i j).Bijective) : Eff Γ ex fun i => uniformOfFintype (β i) := by
  have pos (i) : 0 < n i := ((e i).2 (Classical.arbitrary _)).elim fun j _ => j.pos
  exact (map_uniformBelow_lt pos h hf).congr fun i => map_uniformBelow (pos i).ne' (e i)

private theorem bijective_natCast {q : ℕ} [Finite (ZMod q)] : (fun j : Fin q => ((j : ℕ) : ZMod q)).Bijective := by
  cases q with
  | zero => exact (not_finite (ZMod 0)).elim
  | succ q =>
    refine Finite.injective_iff_bijective.1 fun a b e => Fin.ext ?_
    simpa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] using congrArg ZMod.val e

theorem uniform_zmod_of [∀ i, Fintype (ZMod (n i))] [∀ i, Nonempty (ZMod (n i))] (hn : Poly Γ n)
    (h : Eff Γ ex fun i => uniformBelow (n i)) : Eff Γ ex fun i => uniformOfFintype (ZMod (n i)) :=
  uniform_of_uniformBelow (f := fun _ x => x) h (hn.weaken.zmod_natCast .var) fun _ => bijective_natCast

@[poly] theorem uniform_zmod [∀ i, Fintype (ZMod (n i))] [∀ i, Nonempty (ZMod (n i))] (hn : Poly Γ n) :
    Eff Γ (fun _ => false) fun i => uniformOfFintype (ZMod (n i)) := uniform_zmod_of hn (.uniformBelow hn)

/-! ## Bernoulli laws -/

theorem _root_.QL.Draw.mem_support_bernoulliReal {θ : ℝ} {b : Bool} :
    b ∈ (PMF.bernoulliReal θ).support ↔ bif b then 0 < θ else θ < 1 := by
  cases b <;> simp [PMF.bernoulliReal, tsub_eq_zero_iff_le]

@[poly] theorem bernApx {θ : Γ.ι → ℚ} (h : Poly Γ θ) (hk : PolyU Γ k) : Eff Γ ex fun i => bernApx (θ i) (k i) := by
  poly [Draw.bernApx]

end QL.Eff
