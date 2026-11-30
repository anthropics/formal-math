/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Adjoint.Chains.Ring
import QL.P01.Pair.Signs
public import QL.P01.Pair.Spec
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.IndexNSmul
import Mathlib.RingTheory.Localization.Finiteness
public import QL.P01.Pair.Idem
public import QL.P01.Pair.Basic
public import QLStatement.P01.Lemmas.Five.Rings

/-! # Admissible chains (Definition 35.2) and the group `O(L; 𝔮)` -/

public section

namespace QL.Pair

open Matrix Adjoint
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The chain of powers of `𝔮` (Definition 35.2); its length is `Nat.clog 2 (nilIndex r q)`. -/
@[expose] noncomputable def powChain (r q : Submodule ℤ (Matrix ι ι ℚ)) (j : ℕ) : Submodule ℤ (Matrix ι ι ℚ) :=
  q ^ 2 ^ j ⊔ (2 : ℤ) • r

private theorem exists_dim (Q : Type) [AddCommGroup Q] [Module.Finite ℤ Q] (h : ∀ x : Q, 2 • x = 0) :
    ∃ d, Nat.card Q = 2 ^ d ∧ ∀ μ, d ≤ μ ↔ ∃ X : Fin μ → Q, Submodule.span ℤ (Set.range X) = ⊤ := by
  let _ : Module (ZMod 2) Q := AddCommMonoid.zmodModule h
  have := Module.Finite.of_restrictScalars_finite ℤ (ZMod 2) Q
  have e (s : Set Q) : Submodule.span ℤ s = ⊤ ↔ Submodule.span (ZMod 2) s = ⊤ := by
    rw [← Submodule.restrictScalars_span ℤ (ZMod 2) (ZMod.ringHom_surjective _), Submodule.restrictScalars_eq_top_iff]
  refine ⟨Module.finrank (ZMod 2) Q, by rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod], fun μ => ?_⟩
  simp only [e]
  refine ⟨fun hμ => ?_, fun ⟨X, hX⟩ => by simpa using finrank_le_of_span_eq_top hX⟩
  let b := Module.finBasis (ZMod 2) Q
  refine ⟨fun i => if h : i.1 < _ then b ⟨i, h⟩ else 0, eq_top_iff.2 (b.span_eq ▸ Submodule.span_mono ?_)⟩
  rintro _ ⟨i, rfl⟩
  exact ⟨⟨i, i.2.trans_le hμ⟩, by simp⟩

private theorem exists_dim_quot {M : Type} [AddCommGroup M] {q q' : Submodule ℤ M} (hq : q.FG) (h : (2 : ℤ) • q ≤ q') :
    ∃ d, q'.toAddSubgroup.relIndex q.toAddSubgroup = 2 ^ d ∧
      ∀ μ, d ≤ μ ↔ ∃ X : Fin μ → q ⧸ q'.submoduleOf q, Submodule.span ℤ (Set.range X) = ⊤ := by
  have := Module.Finite.iff_fg.2 hq
  refine exists_dim (q ⧸ q'.submoduleOf q) ?_
  rintro ⟨x⟩
  exact (Submodule.Quotient.mk_eq_zero _ (x := 2 • x)).2
    (h (by simpa [two_smul] using Submodule.smul_mem_pointwise_smul x.1 (2 : ℤ) q x.2))

/-- PAPER. Definition 35.4, `2^D₂ = [𝔯 : 𝔮]`: for `2𝔮 ⊆ 𝔮'` the index is a power of two. -/
theorem relIndex_eq_two_pow {M : Type} [AddCommGroup M] {q q' : Submodule ℤ M} (hq : q.FG) (h : (2 : ℤ) • q ≤ q') :
    q'.toAddSubgroup.relIndex q.toAddSubgroup = 2 ^ dimTwo q q' := by
  obtain ⟨d, hd, -⟩ := exists_dim_quot hq h
  rw [dimTwo, hd, Nat.log_pow one_lt_two]

/-- PAPER. Theorem 36.3, the input: `dimTwo` is the dimension over `𝔽₂`, the least number of elements whose classes span
`𝔮/𝔮'`. -/
theorem dimTwo_le_iff {M : Type} [AddCommGroup M] {q q' : Submodule ℤ M} (hq : q.FG) (h : (2 : ℤ) • q ≤ q')
    (le : q' ≤ q) {μ : ℕ} :
    dimTwo q q' ≤ μ ↔ ∃ X : Fin μ → M, (∀ t, X t ∈ q) ∧ Submodule.span ℤ (Set.range X) ⊔ q' = q := by
  obtain ⟨d, hd, hs⟩ := exists_dim_quot hq h
  rw [dimTwo, hd, Nat.log_pow one_lt_two, hs]
  have key (X : Fin μ → q) : Submodule.span ℤ (Set.range ((q'.submoduleOf q).mkQ ∘ X)) = ⊤ ↔
      Submodule.span ℤ (Set.range (q.subtype ∘ X)) ⊔ q' = q := by
    rw [Set.range_comp, Set.range_comp, ← Submodule.map_span, ← Submodule.map_span, Submodule.map_mkQ_eq_top,
      ← (Submodule.map_injective_of_injective q.injective_subtype).eq_iff, Submodule.map_sup,
      Submodule.map_subtype_top, Submodule.submoduleOf, Submodule.map_comap_subtype, inf_eq_right.2 le, sup_comm]
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨Y, rfl⟩ := (q'.submoduleOf q).mkQ_surjective.comp_left X
    exact ⟨_, fun t => (Y t).2, (key Y).1 hX⟩
  · rintro ⟨X, hX, e⟩
    exact ⟨_, (key fun t => ⟨X t, hX t⟩).2 e⟩

/-- The dimension in coordinates: the members of `A` are those whose coordinates in `s` are even. -/
theorem dimTwo_range {M κ : Type} [AddCommGroup M] [Fintype κ] {A : Submodule ℤ M} (φ : (κ → ℤ) →ₗ[ℤ] M)
    (s : Finset κ) (h : ∀ u, φ u ∈ A ↔ ∀ t ∈ s, 2 ∣ u t) : dimTwo (LinearMap.range φ) A = s.card := by
  let ψ : (κ → ℤ) →+ (s → ZMod 2) := ⟨⟨fun u t => u t, by ext; simp⟩, fun _ _ => by ext; simp⟩
  have hs : ψ.range = ⊤ := AddMonoidHom.range_eq_top.2 fun z =>
    ⟨Function.extend Subtype.val (fun t => (z t).val) 0, funext fun t => by simp [ψ]⟩
  have e : A.toAddSubgroup.comap φ.toAddMonoidHom = ψ.ker := AddSubgroup.ext fun u =>
    (h u).trans (by simp [ψ, funext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd])
  rw [dimTwo, LinearMap.range_toAddSubgroup, ← AddSubgroup.index_comap, e, AddSubgroup.index_ker, hs]
  simp [Nat.card_fun, Nat.log_pow]

instance : Module.IsTorsionFree ℤ (Matrix ι ι ℚ) := inferInstanceAs (Module.IsTorsionFree ℤ (ι → ι → ℚ))

theorem dimTwo_le_finrank {M : Type} [AddCommGroup M] [Module.IsTorsionFree ℤ M] {q q' : Submodule ℤ M} (hq : q.FG)
    (h : (2 : ℤ) • q ≤ q') (le : q' ≤ q) : dimTwo q q' ≤ Module.finrank ℤ q := by
  have := Module.Finite.of_fg hq
  let e := Module.finBasis ℤ q
  refine (dimTwo_le_iff hq h le).2 ⟨q.subtype ∘ e, fun t => (e t).2, ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, e.span_eq, Submodule.map_subtype_top, sup_eq_left.2 le]

theorem relIndex_two_smul {M : Type} [AddCommGroup M] [Module.IsTorsionFree ℤ M] {q : Submodule ℤ M} (hq : q.FG) :
    ((2 : ℤ) • q).toAddSubgroup.relIndex q.toAddSubgroup = 2 ^ Module.finrank ℤ q := by
  have : Module.Finite ℤ q.toAddSubgroup.toIntSubmodule := .of_fg hq
  convert AddSubgroup.relIndex_map_nsmul 2 q.toAddSubgroup using 2
  exact AddSubgroup.ext fun _ => exists_congr fun x => and_congr_right' (Eq.congr_left (natCast_zsmul x 2))

/-- The dimension of `P/T` is strictly monotone in `P`. -/
private theorem dimTwo_lt {M : Type} [AddCommGroup M] {T P P' : Submodule ℤ M} (fg : P.FG) (two : (2 : ℤ) • P ≤ T)
    (le : T ≤ P') (lt : P' < P) : dimTwo P' T < dimTwo P T := by
  have product := AddSubgroup.relIndex_mul_relIndex T.toAddSubgroup P'.toAddSubgroup P.toAddSubgroup le lt.le
  rw [relIndex_eq_two_pow fg two, relIndex_eq_two_pow (fg.of_le lt.le) ((smul_mono_right _ lt.le).trans two)] at product
  refine lt_of_le_of_ne ((Nat.pow_dvd_pow_iff_le_right one_lt_two).1 ⟨_, product.symm⟩) fun same => lt.not_ge ?_
  rwa [same, mul_eq_left₀ (by positivity), AddSubgroup.relIndex_eq_one] at product

theorem pow_smul_anti {M : Type} [AddCommGroup M] {q : Submodule ℤ M} {i j : ℕ} (h : i ≤ j) :
    (2 : ℤ) ^ j • q ≤ (2 : ℤ) ^ i • q := by
  rw [← Nat.add_sub_cancel' h, pow_add, mul_smul]
  exact smul_mono_right _ (Submodule.smul_le_self_of_tower ..)

variable {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι} {r q' : Submodule ℤ (Matrix ι ι ℚ)}
  {q : ℕ → Submodule ℤ (Matrix ι ι ℚ)} {j₀ f : ℕ}

private theorem IsChain.le_of_le (h : IsChain r q j₀) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ j₀) : q j ≤ q i := by
  induction hi with
  | refl => rfl
  | step _ ih => exact (h.anti _ hj).trans (ih (Nat.le_of_succ_le hj))

theorem IsChain.congr (h : IsChain r q j₀) {q' : ℕ → Submodule ℤ (Matrix ι ι ℚ)} (e : ∀ j ≤ j₀, q' j = q j) :
    IsChain r q' j₀ where
  le := e 0 j₀.zero_le ▸ h.le
  anti j hj := e j hj.le ▸ e _ hj ▸ h.anti j hj
  last := e _ le_rfl ▸ h.last
  ideal j hj := e 0 j₀.zero_le ▸ e j hj ▸ h.ideal j hj
  sq j hj := e j hj.le ▸ e _ hj ▸ h.sq j hj

theorem IsChain.term_le (h : IsChain r q j₀) {j : ℕ} (hj : j ≤ j₀) : q j ≤ r := (h.le_of_le j.zero_le hj).trans h.le

theorem IsChain.two_smul_le (h : IsChain r q j₀) {j : ℕ} (hj : j ≤ j₀) : (2 : ℤ) • r ≤ q j :=
  h.last ▸ h.le_of_le hj le_rfl

/-- `dim 𝔮_j / 𝔮_(j+1)` is at most the rank of `𝔯`. -/
theorem IsChain.dimTwo_le_finrank (h : IsChain r q j₀) (fg : r.FG) {j : ℕ} (hj : j < j₀) :
    dimTwo (q j) (q (j + 1)) ≤ Module.finrank ℤ r := by
  have := Module.Finite.of_fg fg
  have two := (smul_mono_right (2 : ℤ) (h.term_le hj.le)).trans (h.two_smul_le hj)
  exact (Pair.dimTwo_le_finrank (fg.of_le (h.term_le hj.le)) two (h.anti j hj)).trans
    (Submodule.finrank_mono (h.term_le hj.le))

/-! ## The remarks after Definition 35.2 -/

/-- PAPER. After Definition 35.2: `𝔮₀^(2^j) ⊆ 𝔮_j`. -/
theorem IsChain.pow_le (h : IsChain r q j₀) {j : ℕ} (hj : j ≤ j₀) : q 0 ^ 2 ^ j ≤ q j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul, pow_two]
    exact (mul_le_mul' (ih (by omega)) (ih (by omega))).trans (h.sq j hj)

/-- PAPER. After Definition 35.2: the first term of an admissible chain satisfies (31.2) with `f = 2^j₀`. -/
theorem IsChain.isNil (h : IsChain r q j₀) : IsNil r (q 0) (2 ^ j₀) :=
  ⟨h.le, h.two_smul_le j₀.zero_le, le_sup_left.trans (h.ideal 0 j₀.zero_le), Nat.one_le_two_pow,
    h.last ▸ h.pow_le le_rfl⟩

/-- PAPER. Definition 35.2, second item: `nilIndex` is the least `f` in (31.2). -/
theorem IsNil.nilIndex (h : IsNil r q' f) : IsNil r q' (nilIndex r q') ∧ nilIndex r q' ≤ f := by
  have hf : f ∈ {f | 1 ≤ f ∧ q' ^ f ≤ (2 : ℤ) • r} := ⟨h.one_le, h.pow_le⟩
  have := Nat.sInf_mem ⟨f, hf⟩
  exact ⟨⟨h.le, h.two_le, h.mul_le, this.1, this.2⟩, Nat.sInf_le hf⟩

theorem IsNil.powChain_zero (h : IsNil r q' f) : powChain r q' 0 = q' := by
  simpa [powChain] using h.two_le

private theorem IsNil.pow_le_self (h : IsNil r q' f) (j : ℕ) : q' ^ 2 ^ j ≤ q' := by
  simpa using pow_anti h.mul_le le_rfl Nat.one_le_two_pow

theorem IsNil.powChain_le (h : IsNil r q' f) (j : ℕ) : powChain r q' j ≤ r :=
  sup_le ((h.pow_le_self j).trans h.le) (h.two_le.trans h.le)

/-- PAPER. After Definition 35.2: `(𝔮^c + 2𝔯)² ⊆ 𝔮^(2c) + 2𝔯` for `c ≥ 1`. -/
theorem IsNil.sup_mul_sup_le (hr : r * r ≤ r) (h : IsNil r q' f) {c : ℕ} (hc : 1 ≤ c) :
    (q' ^ c ⊔ (2 : ℤ) • r) * (q' ^ c ⊔ (2 : ℤ) • r) ≤ q' ^ (2 * c) ⊔ (2 : ℤ) • r := by
  have power : q' ^ c ≤ r := le_trans (by simpa using pow_anti h.mul_le le_rfl hc) h.le
  have term_mul : (q' ^ c ⊔ (2 : ℤ) • r) * (2 : ℤ) • r ≤ (2 : ℤ) • r :=
    le_sup_left.trans (mul_smul_le hr (sup_le power (h.two_le.trans h.le)) 2)
  have mul_power : (2 : ℤ) • r * q' ^ c ≤ (2 : ℤ) • r := le_sup_right.trans (mul_smul_le hr power 2)
  rw [Submodule.mul_sup, two_mul, pow_add]
  refine sup_le ?_ (le_sup_of_le_right term_mul)
  rw [Submodule.sup_mul]
  exact sup_le_sup_left mul_power _

private theorem IsNil.powChain_sq (hr : r * r ≤ r) (h : IsNil r q' f) (j : ℕ) :
    powChain r q' j * powChain r q' j ≤ powChain r q' (j + 1) := by
  simpa only [powChain, pow_succ' 2] using h.sup_mul_sup_le hr Nat.one_le_two_pow

theorem IsNil.isChain (hr : r * r ≤ r) (h : IsNil r q' f) :
    IsChain r (powChain r q') (Nat.clog 2 (Pair.nilIndex r q')) where
  le := h.powChain_zero.trans_le h.le
  anti j _ := sup_le_sup_right (pow_anti h.mul_le Nat.one_le_two_pow (Nat.pow_le_pow_right two_pos j.le_succ)) _
  last := sup_eq_right.2
    ((pow_anti h.mul_le h.nilIndex.1.one_le (Nat.le_pow_clog one_lt_two _)).trans h.nilIndex.1.pow_le)
  ideal j _ := by
    have even : q' * (2 : ℤ) • r ⊔ (2 : ℤ) • r * q' ≤ (2 : ℤ) • r := mul_smul_le hr h.le 2
    have next : q' ^ (2 ^ j + 1) ≤ q' ^ 2 ^ j := pow_anti h.mul_le Nat.one_le_two_pow (Nat.le_succ _)
    rw [h.powChain_zero, powChain, Submodule.mul_sup, Submodule.sup_mul, ← pow_succ, ← pow_succ']
    exact sup_le (sup_le_sup next (le_sup_left.trans even)) (sup_le_sup next (le_sup_right.trans even))
  sq j _ := h.powChain_sq hr j

/-- PAPER. After Definition 35.2: the chain of powers is admissible. -/
theorem IsNil.isChain_powers (hP : IsPair S N L) (h : IsNil (rr L N Ω) q' f) :
    IsChain (rr L N Ω) (fun j => q' ^ 2 ^ j ⊔ (2 : ℤ) • rr L N Ω) (Nat.clog 2 (Pair.nilIndex (rr L N Ω) q')) :=
  h.isChain (rr_mul_rr hP.le)

/-- The recursion in the proof of Theorem 31.4. -/
theorem IsNil.powChain_succ (hr : r * r ≤ r) (h : IsNil r q' f) (j : ℕ) :
    powChain r q' (j + 1) = powChain r q' j * powChain r q' j ⊔ (2 : ℤ) • r := by
  refine le_antisymm (sup_le_sup_right ?_ _) (sup_le ((h.powChain_sq hr j)) le_sup_right)
  rw [pow_succ, pow_mul, sq]
  exact mul_le_mul' le_sup_left le_sup_left

/-- PAPER. After Definition 35.2: for `j₀ = 0` an admissible chain consists of `2𝔯` alone. -/
theorem isChain_zero_iff (hr : r * r ≤ r) : IsChain r q 0 ↔ q 0 = (2 : ℤ) • r := by
  refine ⟨fun h => h.last, fun h => ⟨h ▸ Submodule.smul_le_self_of_tower _ _, nofun, h, fun j hj => ?_, nofun⟩⟩
  obtain rfl := Nat.le_zero.1 hj
  rw [sup_idem, h]
  exact le_sup_left.trans (mul_smul_le hr (Submodule.smul_le_self_of_tower _ _) 2)

/-! ## The extended chain -/

theorem IsChain.extChain_of_le (h : IsChain r q j₀) {j : ℕ} (hj : j ≤ j₀) : extChain r q j₀ j = q j := by
  rcases hj.eq_or_lt with rfl | hj
  · simp [extChain, h.last]
  · simp [extChain, hj]

theorem extChain_add (i : ℕ) : extChain r q j₀ (j₀ + i) = (2 : ℤ) ^ (i + 1) • r := by
  simp [extChain]

section
variable (hr : r * r ≤ r) (h : IsChain r q j₀)
include h

/-- Proof of 35.3 (b): `𝔮_(j+1) ⊆ 𝔮_j`. -/
theorem IsChain.extChain_anti : Antitone (extChain r q j₀) := by
  refine antitone_nat_of_succ_le fun j => ?_
  rcases lt_or_ge j j₀ with hj | hj
  · rw [h.extChain_of_le hj, h.extChain_of_le hj.le]; exact h.anti j hj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_assoc, extChain_add, extChain_add]; exact pow_smul_anti (Nat.le_succ _)

theorem IsChain.extChain_le (j : ℕ) : extChain r q j₀ j ≤ q 0 := by
  exact h.extChain_of_le j₀.zero_le ▸ h.extChain_anti j.zero_le

/-- Proof of 35.3 (b): `2 𝔮_j ⊆ 𝔮_(j+1)`. -/
theorem IsChain.two_smul_extChain_le (j : ℕ) : (2 : ℤ) • extChain r q j₀ j ≤ extChain r q j₀ (j + 1) := by
  rcases lt_or_ge j j₀ with hj | hj
  · rw [h.extChain_of_le (j := j + 1) hj]
    exact (smul_mono_right _ ((h.extChain_le j).trans h.le)).trans (h.two_smul_le hj)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_assoc, extChain_add, extChain_add, smul_smul, ← pow_succ']

/-- Proof of 35.3 (b): `2^κ 𝔯 ⊆ 𝔮_j` for `j ≤ ℓ`. -/
theorem IsChain.smul_le_extChain {κ j : ℕ} (hκ : 1 ≤ κ) (hj : j + 1 ≤ j₀ + κ) :
    (2 : ℤ) ^ κ • r ≤ extChain r q j₀ j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hκ
  rw [← extChain_add (q := q) (j₀ := j₀)]
  exact h.extChain_anti (by omega)

include hr

/-- Proof of 35.3 (b): `𝔮 𝔮_j + 𝔮_j 𝔮 ⊆ 𝔮_j`. -/
theorem IsChain.extChain_ideal (j : ℕ) :
    q 0 * extChain r q j₀ j ⊔ extChain r q j₀ j * q 0 ≤ extChain r q j₀ j := by
  rcases lt_or_ge j j₀ with hj | hj
  · rw [h.extChain_of_le hj.le]; exact h.ideal j hj.le
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [extChain_add]; exact mul_smul_le hr h.le _

/-- Proof of 35.3 (b): `𝔮_j 𝔮_j ⊆ 𝔮_(j+1)`. -/
theorem IsChain.extChain_sq (j : ℕ) : extChain r q j₀ j * extChain r q j₀ j ≤ extChain r q j₀ (j + 1) := by
  rcases lt_or_ge j j₀ with hj | hj
  · rw [h.extChain_of_le hj.le, h.extChain_of_le (j := j + 1) hj]; exact h.sq j hj
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_assoc, extChain_add, extChain_add, smul_mul_smul_comm, ← pow_add]
    exact (smul_mono_right _ hr).trans (pow_smul_anti (by omega))

/-- Proof of 35.3 (b): `𝔮 𝔮_j + 𝔮_j 𝔮 ⊆ 𝔮_(j+1)` for `j₀ = 0`. -/
theorem IsChain.extChain_central (h0 : j₀ = 0) (j : ℕ) :
    q 0 * extChain r q j₀ j ⊔ extChain r q j₀ j * q 0 ≤ extChain r q j₀ (j + 1) := by
  subst h0
  simp only [extChain, Nat.not_lt_zero, ite_false, Nat.sub_zero, h.last, smul_mul_smul_comm, ← pow_succ,
    ← pow_succ', sup_idem]
  exact smul_mono_right _ hr

end

/-- Proof of 35.3 (b): `𝔮^(f κ) ⊆ (2𝔯)^κ ⊆ 2^κ 𝔯`. -/
theorem IsNil.pow_mul_le (hr : r * r ≤ r) (h : IsNil r q' f) {κ : ℕ} (hκ : 1 ≤ κ) :
    q' ^ (f * κ) ≤ (2 : ℤ) ^ κ • r := by
  induction hκ with
  | refl => simpa using h.pow_le
  | step _ ih =>
    rw [Nat.mul_succ, pow_add, pow_succ]
    exact (mul_le_mul' ih h.pow_le).trans ((smul_mul_smul_comm ..).trans_le (smul_mono_right _ hr))

/-! ## Proposition 35.3 (a), first sentence; (c), first sentence; (d); (e) -/

/-- The columns of `P` form a basis of the lattice `M`. -/
theorem exists_columns {M : Submodule ℤ (ι → ℚ)} (_ : M.IsLattice ℚ) : ∃ P : Matrix ι ι ℚ, IsUnit P.det ∧
    act P (integerVectors ι) = M ∧ ∀ X : Matrix ι ι ℚ, act X (integerVectors ι) ≤ M → ∃ A, P * ratM A = X := by
  obtain ⟨P, E, left, right, rfl⟩ := exists_act_std (ι' := ι) M rfl
  refine ⟨P, isUnit_det_of_right_inverse right, rfl, fun X le => ?_⟩
  obtain ⟨A, hA⟩ := exists_int_of_mulVec_mem_std (X := E * X) fun y hy => by
    obtain ⟨z, hz, same⟩ := le (mulVec_mem_act hy)
    rwa [← mulVec_mulVec, ← show _ *ᵥ z = X *ᵥ y from same, mulVec_mulVec, left, one_mulVec]
  exact ⟨A, by rw [show ratM A = E * X from hA, ← Matrix.mul_assoc, right, Matrix.one_mul]⟩

variable (hP : IsPair S N L)
include hP

omit [DecidableEq ι] in
theorem IsPair.fg_rr : (rr L N Ω).FG := by
  classical
  have := hP.latL
  have := hP.latN
  exact (Submodule.IsLattice.fg (A := ℚ)).of_le rr_le_nn

omit [DecidableEq ι] in
theorem IsPair.dimTwo_le_card : dimTwo (N ⊔ (2 : ℤ) • L) ((2 : ℤ) • L) ≤ Fintype.card ι := by
  have := hP.latL
  have : Module.Finite ℤ L := .of_fg hP.latL.fg
  have le : N ⊔ (2 : ℤ) • L ≤ L := sup_le hP.le (Submodule.smul_le_self_of_tower ..)
  exact (dimTwo_le_finrank (hP.latL.fg.of_le le) (Submodule.map_mono le) le_sup_right).trans
    ((Submodule.finrank_mono le).trans_eq (Submodule.IsLattice.finrank_of_pi ℚ _))

/-- 35.3 (a), first claim: `1 ≤ D ≤ r²`, as `𝔯` lies in `𝔫` and contains a multiple of `1`. -/
theorem IsPair.finrank_rr : 1 ≤ Module.finrank ℤ (rr L N Ω) ∧ Module.finrank ℤ (rr L N Ω) ≤ Fintype.card ι ^ 2 := by
  have := hP.latL
  have := hP.latN
  have := hP.pos
  have := Module.Finite.iff_fg.2 (hP.fg_rr (Ω := Ω))
  refine ⟨Submodule.one_le_finrank_iff.2 fun h0 => ?_, finrank_nn (L := L) (N := N) ▸ Submodule.finrank_mono rr_le_nn⟩
  obtain ⟨c, hc⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ (nn L N : Set (Matrix ι ι ℚ)) 1
    (Submodule.IsLattice.span_eq_top (A := ℚ) (M := nn L N) ▸ trivial)
  rw [Submodule.span_eq] at hc
  have multiple : c.1 • (1 : Matrix ι ι ℚ) ∈ rr L N Ω :=
    ⟨hc, fun ω _ => by rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]⟩
  rw [h0, Submodule.mem_bot, smul_eq_zero] at multiple
  exact multiple.elim (nonZeroDivisors.coe_ne_zero c) one_ne_zero

omit hP in
/-- 35.3 (a), second claim: `𝔯 ∩ c 𝔫 = c 𝔯`. -/
theorem rr_inf_smul {c : ℤ} (hc : 1 ≤ c) : rr L N Ω ⊓ c • nn L N = c • rr L N Ω := by
  refine le_antisymm ?_ (le_inf (Submodule.smul_le_self_of_tower _ _) (smul_mono_right _ rr_le_nn))
  rintro _ ⟨hr, Y, hY, rfl⟩
  refine ⟨Y, ⟨hY, fun ω hω => smul_right_injective _ (show c ≠ 0 by omega) ?_⟩, rfl⟩
  exact (smul_mul_assoc c Y ω).symm.trans ((hr.2 ω hω).trans (mul_smul_comm c ω Y))

omit hP in
/-- Proof of 35.3 (c): `h h' - 1 = (h - 1)(h' - 1) + (h - 1) + (h' - 1)`. -/
private theorem mul_mem_OrthQ (h : q' * q' ≤ q') {g g' : GL ι ℚ} (hg : g ∈ OrthQ S L Ω q') (hg' : g' ∈ OrthQ S L Ω q') :
    g * g' ∈ OrthQ S L Ω q' := by
  refine ⟨(OrthE S L Ω).mul_mem hg.1 hg'.1, ?_⟩
  convert add_mem (add_mem (h (Submodule.mul_mem_mul hg.2 hg'.2)) hg.2) hg'.2 using 1
  rw [Units.val_mul]
  noncomm_ring

/-- An isometry of `L` has finite order, so its inverse is one of its powers. -/
private theorem inv_mem_powers {g : GL ι ℚ} (hg : g ∈ Orth S L) : g⁻¹ ∈ Submonoid.powers g := by
  have := hP.latL
  have := finite_Orth (L := L) hP.posDef
  have fin : IsOfFinOrder g := (Orth S L).subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g, hg⟩ : Orth S L))
  exact fin.mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers g))

/-- 35.3 (c): the set `O(L; 𝔮)` is a group. -/
@[expose] def orthQ (Ω : EndStr ι) (h : q' * q' ≤ q') : Subgroup (GL ι ℚ) where
  carrier := OrthQ S L Ω q'
  one_mem' := ⟨(OrthE S L Ω).one_mem, by simp⟩
  mul_mem' := by exact mul_mem_OrthQ h
  inv_mem' hg := by
    exact (Submonoid.powers_le (P := ⟨⟨OrthQ S L Ω q', mul_mem_OrthQ h⟩, (OrthE S L Ω).one_mem, by simp⟩)).2 hg
      (inv_mem_powers hP hg.1.1)

theorem finite_orthQ (h : q' * q' ≤ q') : Finite (orthQ hP Ω h) := by
  have := hP.latL
  have := finite_Orth (L := L) hP.posDef
  exact Finite.Set.subset (Orth S L : Set (GL ι ℚ)) fun _ hg => hg.1.1

/-- Proof of 35.3 (c): `|det h| = 1`, as `h` preserves the form. -/
theorem abs_det_eq_one {g : Matrix ι ι ℚ} (hg : gᵀ * S * g = S) : |g.det| = 1 := by
  have e := congrArg det hg
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ hP.posDef.det_pos.ne'] at e
  rcases mul_self_eq_one_iff.1 e with e | e <;> simp [e]

/-- Proof of 35.3 (c): `h N ⊆ N` and `|det h| = 1` give equality. The matrix of `h` in a basis of `N` is integral, with
the determinant `± 1`. -/
theorem act_eq_of_det {g : Matrix ι ι ℚ} (le : act g N ≤ N) (det : |g.det| = 1) : act g N = N := by
  obtain ⟨P, unit, rfl, integral⟩ := exists_columns hP.latN
  obtain ⟨A, e⟩ := integral (g * P) ((act_mul ..).trans_le le)
  have same : (A.det : ℚ) = g.det :=
    mul_left_cancel₀ unit.ne_zero (by rw [mul_comm _ g.det, ← det_mul, ← e, det_mul, det_map_ringHom, eq_intCast])
  rw [← same] at det
  rw [← act_mul, ← e, act_mul, act_std_iff.2 ((isUnit_iff_isUnit_det A).2 (Int.isUnit_iff_abs_eq.2 (mod_cast det)))]

/-- 35.3 (c): the elements of `O(L; 𝔮)` map `N` onto itself. -/
theorem act_eq_of_mem_OrthQ (le : q' ≤ nn L N) {g : GL ι ℚ} (hg : g ∈ OrthQ S L Ω q') :
    act (g : Matrix ι ι ℚ) N = N :=
  act_eq_of_det hP (act_le_iff.2 fun x hx => by simpa [sub_mulVec] using N.add_mem (le hg.2 x (hP.le hx)) hx)
    (abs_det_eq_one hP hg.1.1.form)

omit hP in
/-- PAPER. Proposition 35.3 (d). -/
theorem IsNil.pow_card_succ_le (hP : IsPair S N L) (h : IsNil (rr L N Ω) q' f) :
    q' ^ (Fintype.card ι + 1) ≤ (2 : ℤ) • rr L N Ω := by
  have lattice := hP.latN
  set Nsucc : ℕ → Submodule ℤ (ι → ℚ) := fun i => q' ^ (i + 1) • L ⊔ (2 : ℤ) • N with hN
  have maps : q' • L ≤ N := Submodule.smul_le.2 fun X hX y hy => (h.le hX).1 y hy
  have two : q' • ((2 : ℤ) • N) ≤ (2 : ℤ) • N := Submodule.smul_le.2 <| by
    rintro X hX _ ⟨y, hy, rfl⟩
    exact ⟨X • y, maps (Submodule.smul_mem_smul hX (hP.le hy)), (smul_comm X (2 : ℤ) y).symm⟩
  have succ (i) : Nsucc (i + 1) = q' • Nsucc i ⊔ (2 : ℤ) • N := by
    simp only [hN, Submodule.smul_sup, sup_assoc, sup_eq_right.2 two]
    rw [pow_succ' _ (i + 1), ← smul_eq_mul, Submodule.smul_assoc]
  have anti (i) : Nsucc (i + 1) ≤ Nsucc i :=
    sup_le_sup_right (Submodule.smul_mono_left (pow_anti h.mul_le (by omega) (by omega))) _
  have at_f : Nsucc f ≤ (2 : ℤ) • N := sup_le (Submodule.smul_le.2 fun X hX y hy => by
    obtain ⟨Y, hY, rfl⟩ := (pow_anti h.mul_le h.one_le f.le_succ).trans h.pow_le hX
    exact ⟨Y • y, hY.1 y hy, (smul_assoc (2 : ℤ) Y y).symm⟩) le_rfl
  have stable (i) (e : Nsucc i ≤ Nsucc (i + 1)) : Nsucc i ≤ (2 : ℤ) • N := by
    have constant (k) : Nsucc (i + k) = Nsucc i := by
      induction k with
      | zero => rfl
      | succ k ih => rw [← add_assoc, succ, ih, ← succ, (anti i).antisymm e]
    exact constant f ▸ (antitone_nat_of_succ_le anti (by omega)).trans at_f
  have le (i) : Nsucc i ≤ N := (antitone_nat_of_succ_le anti i.zero_le).trans
    (sup_le (by simpa using maps) (Submodule.smul_le_self_of_tower ..))
  have lt {P} (i) (two_le : (2 : ℤ) • N ≤ P) (smaller : P < Nsucc i) :
      dimTwo P ((2 : ℤ) • N) < dimTwo (Nsucc i) ((2 : ℤ) • N) :=
    dimTwo_lt (lattice.fg.of_le (le i)) (smul_mono_right _ (le i)) two_le smaller
  have decreasing (i) : Nsucc i ≤ (2 : ℤ) • N ∨ dimTwo (Nsucc i) ((2 : ℤ) • N) + i ≤ Fintype.card ι := by
    induction i with
    | zero => exact .inr ((dimTwo_le_finrank (lattice.fg.of_le (le 0)) (smul_mono_right _ (le 0)) le_sup_right).trans
        ((Submodule.finrank_mono (le 0)).trans_eq (Submodule.IsLattice.finrank_of_pi ℚ N)))
    | succ i ih =>
      by_cases e : Nsucc i ≤ Nsucc (i + 1)
      · exact .inl ((anti i).trans (stable i e))
      have drop := lt (P := Nsucc (i + 1)) i le_sup_right (lt_of_le_not_ge (anti i) e)
      exact ih.imp (anti i).trans (by omega)
  have last_le : Nsucc (Fintype.card ι) ≤ (2 : ℤ) • N := by_contra fun e => by
    have positive := lt _ le_rfl (lt_of_le_not_ge le_sup_right e)
    have bound := (decreasing _).resolve_left e
    omega
  rw [← rr_inf_smul one_le_two, smul_nn two_ne_zero]
  exact le_inf ((pow_succ_le h.mul_le _).trans h.le)
    fun X hX y hy => last_le (Submodule.mem_sup_left (Submodule.smul_mem_smul hX hy))

theorem IsNil.card_succ (h : IsNil (rr L N Ω) q' f) : IsNil (rr L N Ω) q' (Fintype.card ι + 1) :=
  { h with one_le := Nat.le_add_left .., pow_le := h.pow_card_succ_le hP }

omit hP in
/-- Proof of 35.3 (e): by (a), `O(L; 2𝔯)` consists of the elements of `O(L) ∩ (1 + 2𝔫)` that commute with the operators
of `Ω`. -/
private theorem mem_OrthQ_two_rr (hΩ : Ω.Single) {g : GL ι ℚ} : g ∈ OrthQ S L Ω ((2 : ℤ) • rr L N Ω) ↔
    g ∈ OrthQ S L [] ((2 : ℤ) • nn L N) ∧ ∀ ω, Ω.IsOp ω → g.1 * ω = ω * g.1 := by
  rw [← rr_inf_smul one_le_two]
  refine ⟨fun hg => ⟨⟨⟨hg.1.1, .nil⟩, hg.2.2⟩, fun ω hω => by simpa [sub_mul, mul_sub] using hg.2.1.2 ω hω⟩,
    fun ⟨hg, c⟩ => ⟨⟨hg.1.1, List.forall₂_same.2 fun A hA => ?_⟩, ⟨Submodule.smul_le_self_of_tower _ _ hg.2,
      fun ω hω => by simp [sub_mul, mul_sub, c ω hω]⟩, hg.2⟩⟩
  obtain ⟨ω, rfl⟩ := Finset.card_eq_one.1 (hΩ A hA)
  simp [c ω hA]

private theorem bijOn_one_sub_BBE (hΩ : Ω.Single) :
    Set.BijOn (fun p => 1 - 2 • p) (BBE S L N Ω) (Units.val '' OrthQ S L Ω ((2 : ℤ) • rr L N Ω)) := by
  have hb := hP.levelTwo.bijection
  have comm (p ω : Matrix ι ι ℚ) : (1 - 2 • p) * ω = ω * (1 - 2 • p) ↔ p * ω = ω * p := by
    rw [sub_mul, mul_sub, one_mul, mul_one, sub_right_inj, smul_mul_assoc, mul_smul_comm, ← natCast_zsmul,
      ← natCast_zsmul]
    exact smul_right_inj (by norm_num)
  refine ⟨fun p hp => ?_, hb.injOn.mono Set.inter_subset_left, ?_⟩
  · obtain ⟨g, hg, e⟩ := hb.mapsTo hp.1
    exact ⟨g, (mem_OrthQ_two_rr hΩ).2 ⟨hg, fun ω hω => e ▸ (comm p ω).2 (hp.2.2 ω hω)⟩, e⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨hg, c⟩ := (mem_OrthQ_two_rr hΩ).1 hg
    obtain ⟨p, hp, e⟩ := hb.surjOn ⟨g, hg, rfl⟩
    exact ⟨p, ⟨hp, hp.2.2, fun ω hω => (comm p ω).1 (by simpa only [e] using c ω hω)⟩, e⟩

/-- 35.3 (e), second claim, for every `Ω`, with the further properties of Theorem 33.2 (c). -/
theorem idems_BBE : Idems (BBE S L N Ω) :=
  hP.levelTwo.idems.inter fun hp hp' => rr_mul_rr hP.le (Submodule.mul_mem_mul hp hp')

omit hP in
/-- PAPER. Proposition 35.3 (e). -/
theorem boolean_BBE (hP : IsPair S N L) (hΩ : Ω.Single) :
    Set.BijOn (fun p => 1 - 2 • p) (BBE S L N Ω) (Units.val '' OrthQ S L Ω ((2 : ℤ) • rr L N Ω)) ∧
    ∀ p ∈ BBE S L N Ω, ∀ p' ∈ BBE S L N Ω,
      p * p' ∈ BBE S L N Ω ∧ p - p * p' ∈ BBE S L N Ω ∧ p + p' - p * p' ∈ BBE S L N Ω :=
  have h := idems_BBE (Ω := Ω) hP
  ⟨bijOn_one_sub_BBE hP hΩ, fun _ hp _ hp' => ⟨h.mul hp hp', h.sub hp hp', h.join hp hp'⟩⟩

end QL.Pair
