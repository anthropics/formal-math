/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Simon.Hides
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QL.Algebra.AddChar.Signs
import QL.LinAlg.Field.Rank
import QL.Prob.Pmf.Weighted
import QL.LinAlg.Field.Perp
public import QL.Ket.Method.First
public import PaperDetails.P01.Lifting
public import QLStatement.Base.Math.Perp

/-! # Fourier sampling and Simon's algorithm (4.7, 4.8) -/

public section

namespace QL.Sieve

open F2 Crypto.Quantum Matrix QL.Ket Module

variable {Γ Y : Type} [Group Γ] [Fintype Y] [DecidableEq Y] {n : ℕ} {S : Submodule (ZMod 2) (V n)}

theorem component_mulVec (Δ : Representation Γ Y) (F : V n → Γ) (o : V n) (Φ : Y → ℂ) :
    component Δ F o *ᵥ Φ = ((2 : ℂ) ^ n)⁻¹ • ∑ v, (sgn (o ⬝ᵥ v) : ℂ) • Δ.act (F v) *ᵥ Φ := by
  simp [component, smul_mulVec, sum_mulVec]

/-! ## Hyperplanes -/

/-- The hyperplanes of `W`, the subspaces of index two. -/
private def hyperplanes (W : Submodule (ZMod 2) (V n)) : Set (Submodule (ZMod 2) (V n)) :=
  {U | U ≤ W ∧ 2 * Nat.card U = Nat.card W}

private theorem card_sup_span {t : V n} (ht : t ∉ S) :
    Nat.card ↥(S ⊔ .span (ZMod 2) {t}) = 2 * Nat.card S := by
  have e (W : Submodule (ZMod 2) (V n)) : Nat.card W = 2 ^ Module.finrank (ZMod 2) W :=
    (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := W)).trans (by rw [Nat.card_zmod])
  rw [e, e, Submodule.finrank_sup_span_singleton ht, pow_succ']

/-- The vectors of `S^⊥` that are orthogonal to a vector outside `S` form a hyperplane. -/
private theorem perp_sup_mem {t : V n} (ht : t ∉ S) :
    (S ⊔ .span (ZMod 2) {t}).perp ∈ hyperplanes S.perp := by
  refine ⟨Submodule.perp_anti (le_sup_left (a := S)), mul_right_cancel₀ (Nat.card_pos (α := S)).ne' ?_⟩
  rw [Submodule.card_perp_mul_card, ← Submodule.card_perp_mul_card (S ⊔ .span (ZMod 2) {t}), card_sup_span ht]
  ring

/-- Proof of 4.8: the space `S^⊥` has fewer than `2^D` hyperplanes, … -/
private theorem ncard_hyperplanes_lt {D : ℕ} (hD : n ≤ Module.finrank (ZMod 2) S + D) :
    (hyperplanes S.perp).ncard < 2 ^ D := by
  obtain ⟨T, hT⟩ := S.exists_isCompl
  have sub : hyperplanes S.perp ⊆
      (fun t => (S ⊔ .span (ZMod 2) {t}).perp) '' ((T : Set (V n)) \ {0}) := fun U ⟨le, card⟩ => by
    have hS : S ≤ U.perp := (Submodule.perp_perp _).ge.trans (Submodule.perp_anti le)
    have two : Nat.card U.perp = 2 * Nat.card S := mul_right_cancel₀ (Nat.card_pos (α := U)).ne' (by
      rw [Submodule.card_perp_mul_card, ← Submodule.card_perp_mul_card S, ← card]; ring)
    obtain ⟨z, hz, hz'⟩ := SetLike.exists_of_lt (hS.lt_of_ne fun e => by
      have := Nat.card_pos (α := U.perp)
      grind)
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.1 (hT.sup_eq_top.ge (Submodule.mem_top (x := z)))
    have tS : t ∉ S := fun h => hz' (add_mem hs h)
    have tU : t ∈ U.perp := (add_mem_cancel_left (hS hs)).1 hz
    refine ⟨t, ⟨ht, fun e => tS (e ▸ S.zero_mem)⟩, ?_⟩
    have le : S ⊔ .span (ZMod 2) {t} ≤ U.perp := sup_le hS ((Submodule.span_singleton_le_iff_mem ..).2 tU)
    beta_reduce
    rw [SetLike.coe_injective (Set.Finite.eq_of_subset_of_card_le (Set.toFinite _) le
      (two.trans (card_sup_span tS).symm).le), Submodule.perp_perp]
  have hd := Submodule.finrank_add_eq_of_isCompl hT
  calc _ ≤ ((T : Set (V n)) \ {0}).ncard := (Set.ncard_le_ncard sub).trans (Set.ncard_image_le ..)
    _ < (T : Set (V n)).ncard := Set.ncard_sdiff_singleton_lt_of_mem T.zero_mem
    _ = 2 ^ Module.finrank (ZMod 2) T :=
      (Module.natCard_eq_pow_finrank (K := ZMod 2) (V := T)).trans (by rw [Nat.card_zmod])
    _ ≤ 2 ^ D := Nat.pow_le_pow_right two_pos (by simp at hd; omega)

/-- If the outcomes lie in `S^⊥` and the space of the vectors orthogonal to them is not `S`, a hyperplane contains
them. -/
private theorem exists_hyperplane {J : Type} {o : J → V n} (ho : ∀ l, o l ∈ S.perp) (ne : orth o ≠ S) :
    ∃ U ∈ hyperplanes S.perp, ∀ l, o l ∈ U := by
  have le : S ≤ orth o := fun s hs => mem_orth.2 fun l => (dotProduct_comm ..).trans (ho l s hs)
  obtain ⟨z, hz, hz'⟩ := SetLike.exists_of_lt (le.lt_of_ne ne.symm)
  exact ⟨_, perp_sup_mem hz', fun l w hw => (dotProduct_comm ..).trans
    (mem_orth.1 (sup_le le ((Submodule.span_singleton_le_iff_mem ..).2 hz) hw) l)⟩

/-! ## The outcomes -/

/-- P01 Definition 4.7: the outcome of Fourier sampling on a register in the state `Φ`; `sampleOp Δ F` consists of
Hadamard gates, `|v⟩|Ξ⟩ ↦ |v⟩ Δ(F v) |Ξ⟩` and Hadamard gates. -/
@[expose] noncomputable def fourierLaw [Nonempty Y] (Δ : Representation Γ Y) (F : V n → Γ) (Φ : Y → ℂ) : PMF (V n) :=
  (born (sampleOp Δ F *ᵥ tensorOfTwo (ket 0) Φ)).map Prod.fst

omit [Group Γ] [DecidableEq Y] in
private theorem fourierState_apply (Δ : Γ → Matrix Y Y ℂ) (F : V n → Γ) (Φ : Y → ℂ) (o : V n) (y : Y) :
    fourierState Δ F Φ (o, y) = ((2 : ℂ) ^ n)⁻¹ * ∑ v, sgn (o ⬝ᵥ v) * (Δ (F v) *ᵥ Φ) y := by
  simp only [fourierState, walsh, of_apply, dotProduct_zero, mulVec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← walsh_norm]
  exact Finset.sum_congr rfl fun v _ => by rw [show sgn 0 = 1 from rfl]; push_cast; ring

/-- The state and the law in the words of `PaperDefs`. -/
theorem fourierState_eq (Δ : Representation Γ Y) (F : V n → Γ) (Φ : Y → ℂ) :
    fourierState Δ.act F Φ = sampleOp Δ F *ᵥ tensorOfTwo (ket 0) Φ := by
  ext ⟨o, y⟩
  simp [fourierState_apply, sampleOp_mulVec, component_mulVec]

theorem fourierOutcome_eq [Nonempty Y] (Δ : Representation Γ Y) (F : V n → Γ) {Φ : Y → ℂ} (unit : nsq Φ = 1) :
    fourierOutcome Δ.act F Φ = fourierLaw Δ F Φ := by
  have unit' : nsq (sampleOp Δ F *ᵥ tensorOfTwo (ket 0) Φ) = 1 :=
    (nsq_mulVec_of_isometry _ (isUnitary_sampleOp ..) _).trans (by simp [unit])
  have weights o : ENNReal.ofReal (∑ y, ‖fourierState Δ.act F Φ (o, y)‖ ^ 2) = fourierLaw Δ F Φ o := by
    rw [fourierState_eq, ← ENNReal.ofReal_toReal ((fourierLaw Δ F Φ).apply_ne_top o)]
    exact congrArg _ (real_map_born_fst unit' Function.injective_id o).symm
  simp only [fourierOutcome, weights, PMF.weighted_coe]

/-- The registers may be prepared first. -/
theorem first_fourierLaw [Nonempty Y] {A : Type} {Φ Ψ : Y → ℂ} {δ : ℝ} (unit : nsq Φ = 1) (unit' : nsq Ψ = 1)
    (near : knorm (Φ - Ψ) ≤ δ) (Δ : Representation Γ Y) (F : A → V n → Γ) (c : ℕ) :
    PreparedFirst (c * δ) (fun a => PMF.pi fun _ : Fin c => fourierLaw Δ (F a) Φ)
      fun a => PMF.pi fun _ : Fin c => fourierLaw Δ (F a) Ψ := by
  have one := PreparedFirst.born (ψ := tensorOfTwo (ket 0) Φ) (ψ' := tensorOfTwo (ket 0) Ψ) (by simp [unit])
    (by simp [unit'])
    ((knorm_tensorOfTwo_ket_sub ..).trans_le near) fun a => isUnitary_sampleOp Δ (F a)
  simpa only [Fintype.card_fin] using PreparedFirst.pi (J := Fin c) (one.map Prod.fst fun _ => Prod.fst)

variable [Nonempty Y] {Δ : Representation Γ Y} {K : Subgroup Γ} {Φ : Y → ℂ} (h : Hides Δ K Φ) {F : V n → Γ}
  (hF : ∀ v v', (F v)⁻¹ * F v' ∈ K ↔ v + v' ∈ S)
include h hF

omit [Nonempty Y] in
open Classical in
/-- Proof of 4.8: `4^(-n) ∑ (-1)^(o·(v+v')) ⟨Φ, Δ(F(v)⁻¹ F(v')) Φ⟩ = 2^(-n) ∑_(z ∈ S) (-1)^(o·z)`. -/
private theorem nsq_component_eq_sum (o : V n) :
    (nsq (component Δ F o *ᵥ Φ) : ℂ) = (2 ^ n : ℂ)⁻¹ * (∑ z with z ∈ S, sgn (o ⬝ᵥ z) : ℤ) := by
  have shift (v : V n) : (sgn (o ⬝ᵥ v) : ℂ) * ∑ v', (sgn (o ⬝ᵥ v') : ℂ) * (if v' + v ∈ S then 1 else 0) =
      (∑ z with z ∈ S, sgn (o ⬝ᵥ z) : ℤ) := by
    rw [Int.cast_sum, Finset.sum_filter, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight v) _ _ fun v' => ?_
    simp [dotProduct_add, AddChar.map_add_eq_mul, mul_comm]
  rw [← braket_self]
  simp only [component_mulVec, braket_smul_left, braket_smul_right, braket_sum_left, braket_sum_right, h.braket_act,
    hF, star_intCast, mul_left_comm (sgn _ : ℂ) (star _), shift]
  simp

omit [Nonempty Y] in
open Classical in
/-- … which is `2^(-n) |S| = 1 / |S^⊥|` for `o ∈ S^⊥`, and `0` otherwise. -/
private theorem nsq_component (o : V n) : nsq (component Δ F o *ᵥ Φ) =
    if o ∈ S.perp then (Nat.card S.perp : ℝ)⁻¹ else 0 := by
  have card : (Nat.card S.perp : ℂ) * Nat.card S = 2 ^ n := by
    exact_mod_cast (Submodule.card_perp_mul_card S).trans (by simp)
  have pos : (Nat.card S.perp : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [← Complex.ofReal_inj, nsq_component_eq_sum h hF, sum_sgn]
  split
  · simp [-Nat.card_eq_fintype_card]
    field_simp
    exact (mul_comm _ _).trans card
  · simp

open Classical in
/-- The outcome is uniformly distributed on `S^⊥`. -/
private theorem real_fourierLaw (o : V n) : (fourierLaw Δ F Φ).real o =
    if o ∈ S.perp then (Nat.card S.perp : ℝ)⁻¹ else 0 := by
  have unit : nsq (sampleOp Δ F *ᵥ tensorOfTwo (ket 0) Φ) = 1 := by
    rw [nsq_mulVec_of_isometry _ (isUnitary_sampleOp _ _), nsq_tensorOfTwo, nsq_ket, h.nsq_eq, mul_one]
  rw [← PMF.pr_singleton, fourierLaw, PMF.pr_map, pr_born unit, sampleOp_mulVec]
  exact (weight_fst ..).trans (nsq_component h hF o)

private theorem pr_fourierLaw {U : Submodule (ZMod 2) (V n)} (hU : U ≤ S.perp) :
    (fourierLaw Δ F Φ).prob U = Nat.card U / Nat.card S.perp := by
  have fin := Set.toFinite (U : Set (V n))
  rw [PMF.pr_eq_finsum _ fin, finsum_mem_eq_finite_toFinset_sum _ fin, Finset.sum_congr rfl fun o ho =>
    (real_fourierLaw h hF o).trans (ite_eq_left (hU (fin.mem_toFinset.1 ho))), Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ fin, nsmul_eq_mul, div_eq_mul_inv]
  rfl

/-- … and each of them contains an outcome with probability `1/2`. -/
private theorem pr_hyperplane {U : Submodule (ZMod 2) (V n)} (hU : U ∈ hyperplanes S.perp) :
    (fourierLaw Δ F Φ).prob U = 2⁻¹ := by
  rw [pr_fourierLaw h hF hU.1, ← hU.2]
  push_cast
  field_simp

/-- The second part of P01 Lemma 4.8 for `ε = 2^(-c)`. -/
private theorem le_pr_orth_eq {D c : ℕ} (hD : n ≤ finrank (ZMod 2) S + D) :
    1 - (2 ^ c : ℝ)⁻¹ ≤ (PMF.pi fun _ : Fin (D + c) => fourierLaw Δ F Φ).prob {o | orth o = S} := by
  set μ := PMF.pi fun _ : Fin (D + c) => fourierLaw Δ F Φ
  have all (U : Set (V n)) : μ.prob (Set.univ.pi fun _ => U) = (fourierLaw Δ F Φ).prob U ^ (D + c) := by
    simp [μ, PMF.pr_pi_univ_pi, -Set.pi_univ]
  have outside : μ.prob (Set.univ.pi fun _ => (S.perp : Set (V n)))ᶜ = 0 := by
    rw [PMF.pr_compl, all, pr_fourierLaw h hF le_rfl, div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne'), one_pow, sub_self]
  have fin : (hyperplanes S.perp).Finite := .of_finite_image (f := SetLike.coe) (Set.toFinite _)
    SetLike.coe_injective.injOn
  have planes : μ.prob (⋃ U ∈ fin.toFinset, Set.univ.pi fun _ => (U : Set (V n))) ≤ (2 ^ c : ℝ)⁻¹ :=
    calc _ ≤ fin.toFinset.card • (2⁻¹ : ℝ) ^ (D + c) := (μ.pr_biUnion_le ..).trans (Finset.sum_le_card_nsmul _ _ _
          fun U hU => by rw [all, pr_hyperplane h hF (fin.mem_toFinset.1 hU)])
      _ ≤ (2 : ℝ) ^ D * 2⁻¹ ^ (D + c) := by
          rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ fin]
          gcongr
          exact_mod_cast (ncard_hyperplanes_lt hD).le
      _ = _ := by rw [pow_add, inv_pow, inv_pow]; field_simp
  rw [sub_le_comm, ← PMF.pr_compl]
  refine (μ.pr_mono fun o ho => or_iff_not_imp_left.2 fun hn => ?_).trans
    ((μ.pr_union_le ..).trans ((add_le_add outside.le planes).trans_eq (zero_add _)))
  obtain ⟨U, hU, mem⟩ := exists_hyperplane (fun l => not_not.1 hn l trivial) ho
  exact Set.mem_biUnion (fin.mem_toFinset.2 hU) fun l _ => mem l

open Classical in
/-- P01 Lemma 4.8. -/
theorem simon {D : ℕ} (hD : finrank (ZMod 2) (V n ⧸ S) ≤ D) :
    (∀ o, (fourierLaw Δ F Φ).real o =
      if ∀ z ∈ S, o ⬝ᵥ z = 0 then (Nat.card {o : V n | ∀ z ∈ S, o ⬝ᵥ z = 0} : ℝ)⁻¹ else 0) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → 1 - ε ≤ (PMF.pi fun _ : Fin (D + ⌈Real.logb 2 (1 / ε)⌉₊) => fourierLaw Δ F Φ).prob
      {o | {z | ∀ l, o l ⬝ᵥ z = 0} = (S : Set (V n))} := by
  have perp (o : V n) : o ∈ S.perp ↔ ∀ z ∈ S, o ⬝ᵥ z = 0 := by simp only [Submodule.mem_perp, dotProduct_comm o]
  refine ⟨fun o => (real_fourierLaw h hF o).trans (by simp only [← perp]; rfl), fun ε pos _ => ?_⟩
  have dim := S.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at dim
  refine le_trans (sub_le_sub_left ?_ 1) ((le_pr_orth_eq h hF (by omega)).trans_eq
    (congrArg _ (Set.ext fun x => by simp only [← mem_orth]; exact SetLike.ext'_iff)))
  rw [inv_le_comm₀ (by positivity) pos, ← one_div, ← Real.rpow_natCast,
    ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
  exact Nat.le_ceil _

/-- P01 Lemma 4.8 as the algorithms use it, with `ε = 1/m`. -/
theorem simon_clog {D m : ℕ} (hD : finrank (ZMod 2) (V n ⧸ S) ≤ D) (hm : 2 ≤ m) :
    1 - (m : ℝ)⁻¹ ≤ (PMF.pi fun _ : Fin (D + Nat.clog 2 m) => fourierLaw Δ F Φ).prob {o | orth o = S} := by
  have bound := (simon h hF hD).2 (m : ℝ)⁻¹ (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast hm))
  rw [one_div, inv_inv, ← Nat.cast_ofNat, Real.natCeil_logb_natCast] at bound
  exact bound.trans_eq (congrArg _ (Set.ext fun x => by
    simp only [← mem_orth]; exact (SetLike.ext'_iff (p := orth x)).symm))

end QL.Sieve
