/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Measure.Born
public import QL.Ket.State.Root

/-! # The distance of a state of finitely many qubits from a vector with infinitely many coordinates

P01 Convention A.9 (Distances, Registers): a vector `∑ Φ z |z⟩`, `z` in a countable set `Z`, is compared with a state
`ψ` of the qubits, whose basis states form the finite set `S`. The contents `y : Y` of a register stand for the
elements `enc y` of `Z`, and `emb y` is the basis state in which the register holds `y` and all other qubits are
zero. -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix

variable {S Y Z : Type} [Fintype S] [DecidableEq S] [Fintype Y]

/-- The squared norm of the part of `Φ` that the register does not represent. -/
@[expose] noncomputable def tail (enc : Y → Z) (Φ : Z → ℂ) : ℝ := ∑' z : ((Set.range enc)ᶜ : Set Z), ‖Φ z‖ ^ 2

/-- The distance between `ψ` and `∑ Φ z |z⟩ ⊗ |0⟩` (Convention A.9, Registers). -/
@[expose] noncomputable def gap (emb : Y → S) (enc : Y → Z) (ψ : S → ℂ) (Φ : Z → ℂ) : ℝ :=
  √(nsq (ψ - funMatrix emb *ᵥ (Φ ∘ enc)) + tail enc Φ)

variable {emb : Y → S} {enc : Y → Z} {ψ : S → ℂ} {Φ Φ' : Z → ℂ}

omit [Fintype Y] in
theorem tail_nonneg (enc : Y → Z) (Φ : Z → ℂ) : 0 ≤ tail enc Φ := tsum_nonneg fun _ => sq_nonneg _

theorem gap_nonneg : 0 ≤ gap emb enc ψ Φ := Real.sqrt_nonneg _

/-- The represented part of `Φ` is at least as close. -/
theorem knorm_le_gap : knorm (ψ - funMatrix emb *ᵥ (Φ ∘ enc)) ≤ gap emb enc ψ Φ :=
  Real.sqrt_le_sqrt (le_add_of_nonneg_right (tail_nonneg ..))

/-- The represented part and the tail make up the squared norm. -/
theorem nsq_comp_add_tail (henc : enc.Injective) {a : ℝ} (hΦ : HasSum (fun z => ‖Φ z‖ ^ 2) a) :
    nsq (Φ ∘ enc) + tail enc Φ = a := by
  rw [← hΦ.tsum_eq, ← hΦ.summable.tsum_subtype_add_tsum_subtype_compl (Set.range enc),
    tsum_range (fun z => ‖Φ z‖ ^ 2) henc, tsum_fintype]
  rfl

omit [DecidableEq S] in
/-- A vector on the qubits and a vector on further basis states. -/
private theorem hasSum_elim {T : Type} (v : S → ℂ) {w : T → ℂ} {a : ℝ} (hw : HasSum (fun t => ‖w t‖ ^ 2) a) :
    HasSum (fun i => ‖Sum.elim v w i‖ ^ 2) (nsq v + a) := .sum (hasSum_fintype _) hw

omit [DecidableEq S] in
/-- Minkowski's inequality for such vectors. -/
private theorem sqrt_nsq_add_le {T : Type} (v v' : S → ℂ) {w w' : T → ℂ} {a a' b : ℝ}
    (hw : HasSum (fun t => ‖w t‖ ^ 2) a) (hw' : HasSum (fun t => ‖w' t‖ ^ 2) a')
    (h : HasSum (fun t => ‖(w + w') t‖ ^ 2) b) : √(nsq (v + v') + b) ≤ √(nsq v + a) + √(nsq v' + a') := by
  rw [← (hasSum_elim (v + v') h).tsum_eq, Sum.elim_add_add]
  exact ((L2Le.of_hasSum (hasSum_elim v hw)).add (.of_hasSum (hasSum_elim v' hw'))).sqrt_tsum_le

omit [Fintype Y] in
private theorem hasSum_tail (enc : Y → Z) (hΦ : Summable fun z => ‖Φ z‖ ^ 2) :
    HasSum (fun z : ((Set.range enc)ᶜ : Set Z) => ‖Φ z‖ ^ 2) (tail enc Φ) := (hΦ.subtype _).hasSum

/-- The triangle inequality in the state. -/
theorem gap_le_knorm_add (ψ' : S → ℂ) : gap emb enc ψ Φ ≤ knorm (ψ - ψ') + gap emb enc ψ' Φ := by
  have rest : HasSum (fun _ : Unit => ‖(√(tail enc Φ) : ℂ)‖ ^ 2) (tail enc Φ) := by simp [tail_nonneg]
  have h := sqrt_nsq_add_le (ψ - ψ') (ψ' - funMatrix emb *ᵥ (Φ ∘ enc)) (w := 0) (a := 0) (by simp) rest
    (by simpa only [zero_add] using rest)
  rwa [add_zero, sub_add_sub_cancel] at h

/-- The triangle inequality in the vector. -/
theorem gap_le_add_sqrt (hemb : emb.Injective) (henc : enc.Injective) (hΦ : Summable fun z => ‖Φ z‖ ^ 2)
    (hΦ' : Summable fun z => ‖Φ' z‖ ^ 2) :
    gap emb enc ψ Φ ≤ gap emb enc ψ Φ' + √(∑' z, ‖Φ' z - Φ z‖ ^ 2) := by
  classical
  have hd := summable_norm_sub_sq hΦ' hΦ
  have h := sqrt_nsq_add_le (ψ - funMatrix emb *ᵥ (Φ' ∘ enc)) (funMatrix emb *ᵥ ((Φ' - Φ) ∘ enc))
    (w := fun z : ((Set.range enc)ᶜ : Set Z) => -Φ' z) (by simpa using hasSum_tail enc hΦ')
    (hasSum_tail (Φ := Φ' - Φ) enc hd) (by simpa [neg_add_eq_sub] using hasSum_tail enc hΦ)
  rwa [nsq_mulVec_of_isometry _ (funMatrix_isometry hemb), nsq_comp_add_tail (Φ := Φ' - Φ) henc hd.hasSum,
    Pi.sub_comp, mulVec_sub, sub_add_sub_cancel] at h

/-- Through a vector `Φ'` that the register represents completely. -/
theorem gap_le_of_support (hemb : emb.Injective) (henc : enc.Injective) (hΦ : Summable fun z => ‖Φ z‖ ^ 2)
    (supp : ∀ z ∉ Set.range enc, Φ' z = 0) :
    gap emb enc ψ Φ ≤ knorm (ψ - funMatrix emb *ᵥ (Φ' ∘ enc)) + √(∑' z, ‖Φ' z - Φ z‖ ^ 2) := by
  have fin : (Function.support fun z => ‖Φ' z‖ ^ 2).Finite :=
    (Set.finite_range enc).subset fun z hz => by_contra fun e => by simp [supp z e] at hz
  refine (gap_le_add_sqrt hemb henc hΦ (summable_of_hasFiniteSupport fin)).trans_eq ?_
  rw [gap, show tail enc Φ' = 0 by simp [tail, fun z : ((Set.range enc)ᶜ : Set _) => supp z z.2], add_zero, knorm]

/-- The squared distance is `‖ψ‖² + ‖Φ‖² - 2 Re ⟨Φ, ψ⟩`. -/
theorem gap_sq (hemb : emb.Injective) (henc : enc.Injective) {a : ℝ} (hΦ : HasSum (fun z => ‖Φ z‖ ^ 2) a) :
    gap emb enc ψ Φ ^ 2 = nsq ψ + a - 2 * (star (Φ ∘ enc) ⬝ᵥ (ψ ∘ emb)).re := by
  classical
  rw [gap, Real.sq_sqrt (add_nonneg (nsq_nonneg _) (tail_nonneg ..)), sub_eq_neg_add, nsq_add, nsq_neg, star_neg,
    neg_dotProduct, star_mulVec, ← dotProduct_mulVec, conjTranspose_funMatrix_mulVec,
    nsq_mulVec_of_isometry _ (funMatrix_isometry hemb), ← nsq_comp_add_tail henc hΦ, Complex.neg_re,
    Function.comp_def ψ]
  ring

/-- A register may be placed among more qubits. -/
theorem gap_funMatrix {S' : Type} [Fintype S'] [DecidableEq S'] {p : S → S'} (hp : p.Injective) :
    gap (p ∘ emb) enc (funMatrix p *ᵥ ψ) Φ = gap emb enc ψ Φ := by
  rw [gap, gap, Function.comp_def p, ← funMatrix_mul emb, ← mulVec_mulVec, ← mulVec_sub,
    nsq_mulVec_of_isometry _ (funMatrix_isometry hp)]

/-- Basis states on which the vector vanishes need not be named. -/
theorem gap_of_vanish {Y' : Type} [Fintype Y'] {emb' : Y' → S} {enc' : Y' → Z} {g : Y → Y'}
    (hemb' : emb'.Injective) (henc' : enc'.Injective) (hg : g.Injective) (h : ∀ u ∉ Set.range g, ψ (emb' u) = 0)
    (hΦ : Summable fun z => ‖Φ z‖ ^ 2) : gap emb' enc' ψ Φ = gap (emb' ∘ g) (enc' ∘ g) ψ Φ := by
  classical
  have named : ψ ∘ emb' = funMatrix g *ᵥ (ψ ∘ emb' ∘ g) := eq_funMatrix_of_support hg h
  rw [← sq_eq_sq₀ gap_nonneg gap_nonneg, gap_sq hemb' henc' hΦ.hasSum,
    gap_sq (hemb'.comp hg) (henc'.comp hg) hΦ.hasSum, named, dotProduct_mulVec,
    ← conjTranspose_conjTranspose (funMatrix g), ← star_mulVec, conjTranspose_funMatrix_mulVec]
  rfl

/-- A larger register that represents the same elements in the same basis states gives the same distance from a state
that vanishes on the further basis states. -/
theorem gap_eq_of_factor {Y' : Type} [Fintype Y'] {emb' : Y' → S} {enc' : Y' → Z} {g : Y → Y'}
    (hemb' : emb'.Injective) (henc' : enc'.Injective) (hg : g.Injective) (hΦ : Summable fun z => ‖Φ z‖ ^ 2)
    (φ : Y → ℂ) :
    gap emb' enc' (funMatrix (emb' ∘ g) *ᵥ φ) Φ = gap (emb' ∘ g) (enc' ∘ g) (funMatrix (emb' ∘ g) *ᵥ φ) Φ :=
  gap_of_vanish hemb' henc' hg (fun _ hu => funMatrix_mulVec_of_ne (fun y e => hu ⟨y, (hemb' e).symm⟩) φ) hΦ

/-- Proof of B.2, Step 5: Fact A.10(c) for the measurement `rd` of a register and the vector `∑ μ(z)^(1/2) |z⟩ ⊗ |0⟩`,
in the Hilbert space that has a further basis state for every `z` that the register does not represent. -/
theorem tv_map_born_le_gap [Nonempty S] (hemb : emb.Injective) (henc : enc.Injective)
    {rd : S → Z} (hrd : ∀ y, rd (emb y) = enc y) (h : nsq ψ = 1) (μ : PMF Z) :
    ((born ψ).map rd).totalVariation μ ≤ gap emb enc ψ (squareRootState μ) := by
  classical
  have tails := hasSum_tail enc (hasSum_norm_root_sq μ).summable
  have state := hasSum_elim ψ (w := fun _ : ((Set.range enc)ᶜ : Set Z) => 0) (a := 0) (by simp)
  have target := hasSum_elim (funMatrix emb *ᵥ (squareRootState μ ∘ enc)) tails
  rw [h, add_zero] at state
  rw [nsq_mulVec_of_isometry _ (funMatrix_isometry hemb), nsq_comp_add_tail henc (hasSum_norm_root_sq μ)] at target
  let x := L2.mk _ state.summable
  let y := L2.mk _ target.summable
  have dist : ‖x - y‖ = gap emb enc ψ (squareRootState μ) :=
    L2.norm_eq_sqrt ((hasSum_elim (ψ - funMatrix emb *ᵥ (squareRootState μ ∘ enc)) tails).congr_fun
      (by rintro (s | z) <;> simp [x, y]))
  have law_state : (born ψ).map .inl = L2.law x (L2.norm_eq_one state) := PMF.eq_of_real_le <| by
    rintro (s | z)
    · exact ((L2.law_real ..).trans (born_real h s).symm).trans_le (PMF.real_le_real_map ..)
    · simp [L2.law_real, x, PMF.real_nonneg]
  have law_target : (L2.law y (L2.norm_eq_one target)).map (Sum.elim rd Subtype.val) = μ :=
    PMF.eq_of_real_le fun z => by
    by_cases hz : z ∈ Set.range enc
    · obtain ⟨u, rfl⟩ := hz
      refine le_of_eq_of_le ?_ ((PMF.real_le_real_map _ _ (Sum.inl (emb u))).trans_eq (congrArg _ (by exact hrd u)))
      simp [L2.law_real, y, funMatrix_mulVec_apply hemb, norm_root_sq]
    · refine le_of_eq_of_le ?_ (PMF.real_le_real_map _ (Sum.elim rd Subtype.val) (.inr ⟨z, hz⟩))
      simp [L2.law_real, y, norm_root_sq]
  have close : (L2.law x (L2.norm_eq_one state)).totalVariation (L2.law y (L2.norm_eq_one target)) ≤ _ :=
    (L2.measure _).tv_le_norm _ _ dist.le
  replace close := (PMF.tv_map_le _ _ (Sum.elim rd Subtype.val)).trans close
  rwa [law_target, ← law_state, PMF.map_comp] at close

end QL.Ket
