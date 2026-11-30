/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Long.Scaled
public import QL.P01.Stab.Conversion.Staged
import QL.Quantum.Stages.Rules.Forms
import QL.P01.Stab.Conversion.Prepared

/-! # The circuits of Section 32.5, if `Prep` is multiplied by a number -/

public section

namespace QL.Stab

open Matrix Staged Sieve F2

variable {R R' Z Z' : Type} {z : ℂ}

/-- An operation on the first register keeps a factor, also if the states of the second register are renamed. -/
theorem mat_onFst_scaled {C : Staged Unit (R × Z)} {C' : Staged Unit (R × Z')} {e : Z ≃ Z'}
    (h : ∀ r y, C'.mat (r, e y) () = z * C.mat (r, y) ()) (V : Staged R R') (r y) :
    (C' ⨾ onFst fun _ => V).mat (r, e y) () = z * (C ⨾ onFst fun _ => V).mat (r, y) () := by
  simp only [mat, of_apply, mul_finsum]
  rw [← finsum_comp_equiv ((Equiv.refl R).prodCongr e)]
  refine finsum_congr fun ⟨r', y'⟩ => ?_
  classical
  simp [mat_onFst, Ket.ctl, h, mul_left_comm]

namespace Preparation

/-- The basis states correspond, and the amplitudes of `P'` are `z` times those of `P`. -/
@[expose] def Scaled (z : ℂ) (P P' : Preparation R) : Prop :=
  ∃ e : P.Z ≃ P'.Z, ∀ r y, P'.circuit.mat (r, e y) () = z * P.circuit.mat (r, y) ()

variable {P P' : Preparation R}

theorem Scaled.node [Fintype R] {C : Type} [Enc C] (h : Scaled z P P') (w : ℕ) (V : Staged (Fin w → R) (R' × C)) :
    Scaled (z ^ w) (P.node w V) (P'.node w V) := by
  obtain ⟨e, same⟩ := h
  refine ⟨(Equiv.refl C).prodCongr (.piCongrRight fun _ => e), fun r ⟨c, y⟩ => ?_⟩
  refine (congrFun (state_node V) (r, c, fun j => e (y j))).trans
    (.trans ?_ (congrArg _ (congrFun (state_node V) (r, c, y)).symm))
  simp [onFirst, gather, state, same, mulVec, dotProduct, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]

end Preparation

open Preparation

variable {n ℓ d : ℕ} {μ : ℕ → ℕ}

theorem scaled_embedded {Λ : Type} [Enc Λ] (U : Action (V n) Λ) {prep prep' : Staged Unit Λ}
    (h : prep'.mat = z • prep.mat) : Scaled z (embedded U prep) (embedded U prep') :=
  ⟨.refl _, fun r y => congrFun₂ (mat_smul_seq (D := named prepName prep) (D' := named prepName prep')
    (by simpa only [mat] using h) _) (r, y) ()⟩

namespace Strings

variable (S : Strings n)

theorem scaled_sample {m : ℕ} {𝒰 𝒰' : Preparation (V n)} (h : Scaled z 𝒰 𝒰') (F : V m → V n) :
    Trial.Scaled z (S.sample 𝒰 F) (S.sample 𝒰' F) := by
  obtain ⟨e, same⟩ := h
  refine .measured (.leaving ⟨(Equiv.refl (V m × V n)).prodCongr e, fun x => ⟨rfl, ?_⟩⟩ ..) _
  exact mat_onFst_scaled same _ x.1 x.2

/-- Algorithm 32.14 applies `𝒰_(j+1)` exactly `μ̄ (1 + μ_(<j+1))` times. -/
theorem scaled_find (φ : ∀ j, V (μ j) → V n) {𝒰 𝒰' : ℕ → Preparation (V n)} {h : ℕ → ℕ}
    (each : ∀ j, Scaled (z ^ h j) (𝒰 j) (𝒰' j)) :
    Trial.Scaled (z ^ ∑ j ∈ Finset.range ℓ, muBar ℓ μ * (1 + muBelow μ j) * h j) (S.find ℓ φ 𝒰) (S.find ℓ φ 𝒰') := by
  have round j 𝓛 : Trial.Scaled (z ^ (muBar ℓ μ * (1 + muBelow μ j) * h j))
      (S.round (muBar ℓ μ) (𝒰 j) (φ j) (muBelow μ j) 𝓛) (S.round (muBar ℓ μ) (𝒰' j) (φ j) (muBelow μ j) 𝓛) := by
    have outcomes g : Trial.Scaled ((z ^ h j) ^ muBar ℓ μ) (S.outcomes _ (𝒰 j) (φ j) g) (S.outcomes _ (𝒰' j) (φ j) g) :=
      .each fun _ => S.scaled_sample (each j) _
    have factor : z ^ (muBar ℓ μ * (1 + muBelow μ j) * h j) =
        (z ^ h j) ^ muBar ℓ μ * (((z ^ h j) ^ muBar ℓ μ) ^ muBelow μ j * 1) := by ring
    exact factor ▸ (outcomes _).bind fun _ => (Trial.Scaled.each fun _ => outcomes _).bind fun _ => .refl _
  unfold find
  generalize muBar ℓ μ = c at round ⊢
  induction ℓ with
  | zero => exact .refl _
  | succ l ih =>
    rw [Finset.sum_range_succ, pow_add]
    exact ih.bind (round l)

variable (φ : ∀ j, V (μ j) → V n) (central : Bool)

private theorem scaled_tower {start start' : Preparation (V n)} (h : Scaled z start start') :
    ∀ k, Scaled (z ^ towerCount ℓ μ d k) (S.tower ℓ φ central d start k) (S.tower ℓ φ central d start' k)
  | 0 => (pow_one z).symm ▸ h
  | k + 1 => by
    rw [towerCount, Finset.prod_range_succ, pow_mul]
    exact (scaled_tower h k).node ..

/-- The circuit of Theorem 32.16 is multiplied by one factor for each application of `Prep`. -/
theorem scaled_stabilizer {Λ : Type} [Enc Λ] (U : Action (V n) Λ) {prep prep' : Staged Unit Λ}
    (h : prep'.mat = z • prep.mat) : Trial.Scaled (z ^ prepCount ℓ μ d) (S.stabilizer ℓ φ central d U prep)
      (S.stabilizer ℓ φ central d U prep') :=
  S.scaled_find φ fun _ => S.scaled_tower φ central (scaled_embedded U h) _

end Strings

end QL.Stab
