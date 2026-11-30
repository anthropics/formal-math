/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Exchange.Flags.Basic
import QL.P01.Adjoint.Chains.Chain
public import QL.P01.Pair.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
public import QLStatement.P01.Forms.Exchange
public import QL.Algo.Lattice.Near
import QL.P01.Adjoint.Chains.Ring

/-! # Isometries interchanging two orthogonal summands (Lemma 40.2)

The chain `𝔮_j` in `𝔯` that two sequences `(V_i)`, `(V'_i)` and isomorphisms `θ_i` define, and the elements of
`O(L; 𝔭₁)` that interchange or keep the summands of `L = Λ ⊥ Λ'`. -/

public section

namespace QL.Exchange

open Matrix QL.Pair Module Polynomial

/-! ## The rank of a centralizer (Step 3 of the proof of Theorem 40.3) -/

/-- As a module over `K[X]` the space `V` is a product `B` of rings `K[X]/(p)`; let `B` act by multiplication. -/
private theorem exists_commute {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (a : End K V) : ∃ f : V →ₗ[K] End K V, Function.Injective f ∧ ∀ v, f v * a = a * f v := by
  obtain ⟨κ, _, p, -, n, ⟨e⟩⟩ := equiv_directSum_of_isTorsion (AEval.isTorsion_of_finiteDimensional K V a)
  let B := ∀ i, K[X] ⧸ Ideal.span {p i ^ n i}
  let e' : AEval' a ≃ₗ[K[X]] B := e ≪≫ₗ DirectSum.linearEquivFunOnFintype _ _ _
  let ε : V ≃ₗ[K] B := AEval'.of a ≪≫ₗ e'.restrictScalars K
  have h (v) : ε (a v) = (X : K[X]) • ε v := by simp [ε, ← AEval'.X_smul_of]
  refine ⟨ε.symm.conj ∘ₗ LinearMap.mul K B ∘ₗ ε, fun v w hvw => ?_, fun v => LinearMap.ext fun w => ε.injective ?_⟩
  · simpa [LinearEquiv.conj_apply] using congrArg (· (ε.symm 1)) hvw
  · simpa [LinearEquiv.conj_apply, h] using mul_smul_comm (X : K[X]) (ε v) (ε w)

/-- The endomorphisms of a lattice of rank `n` that commute with a given map form a group of rank at least `n`. -/
theorem card_le_finrank {ι : Type} [Fintype ι] [DecidableEq ι] {L : Submodule ℤ (ι → ℚ)} [L.IsLattice ℚ]
    {A : Matrix ι ι ℚ} {r : Submodule ℤ (Matrix ι ι ℚ)} (hr : ∀ X, X ∈ r ↔ X ∈ nn L L ∧ X * A = A * X) :
    Fintype.card ι ≤ finrank ℤ r := by
  obtain ⟨C, hC, rank⟩ := exists_centralizer hr
  obtain ⟨f, inj, commutes⟩ := exists_commute (toLinAlgEquiv' A)
  rw [← rank, ← finrank_fintype_fun_eq_card ℚ]
  exact LinearMap.finrank_le_finrank_of_injective (f := f.codRestrict C fun v => (hC _).2 (commutes v))
    ((LinearMap.injective_codRestrict_iff _).2 inj)

open scoped Pointwise

/-! ## Quotients of order at most two -/

section OrderTwo

variable {M : Type} [AddCommGroup M] {A B : Submodule ℤ M}

private theorem index_dvd_two_iff : [A ∶ B] ∣ 2 ↔ ∃ a ∈ A, ∀ b ∈ A, b + a ∈ B ∨ b ∈ B :=
  AddSubgroup.relIndex_dvd_two_iff

private theorem index_eq_two (dvd : [A ∶ B] ∣ 2) (not_le : ¬A ≤ B) : [A ∶ B] = 2 :=
  ((Nat.dvd_prime Nat.prime_two).1 dvd).resolve_left (mt index_eq_one_iff.1 not_le)

/-- If `A / (A ∩ B)` has order at most two, then `A ∩ B` is the kernel of a homomorphism `A → 𝔽₂`. -/
private theorem exists_hom_zmod_two (dvd : [A ∶ B] ∣ 2) : ∃ f : A →+ ZMod 2, ∀ x, f x = 0 ↔ x.1 ∈ B := by
  classical
  by_cases le : A ≤ B
  · exact ⟨0, fun x => iff_of_true rfl (le x.2)⟩
  refine ⟨.mk' (fun x => if x.1 ∈ B then 0 else 1) fun x y => ?_, by simp⟩
  have add_mem_iff : (x + y).1 ∈ B ↔ (x.1 ∈ B ↔ y.1 ∈ B) :=
    AddSubgroup.add_mem_iff_of_index_two (index_eq_two dvd le) (a := x) (b := y)
  by_cases hx : x.1 ∈ B <;> by_cases hy : y.1 ∈ B <;> simp only [add_mem_iff, hx, hy] <;> decide

/-- The index of `p (a + n)` in `p a`, if the consecutive indices are at most `c`. -/
private theorem index_add_mem_Icc {p : ℕ → Submodule ℤ M} (hp : Antitone p) {c : ℕ}
    (step : ∀ a, [p a ∶ p (a + 1)] ∈ Set.Icc 1 c) (a n : ℕ) : [p a ∶ p (a + n)] ∈ Set.Icc 1 (c ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, ← index_mul_index (hp (a + n).le_succ) (hp (a.le_add_right n)), pow_succ']
    exact ⟨Nat.mul_le_mul (step _).1 ih.1, Nat.mul_le_mul (step _).2 ih.2⟩

end OrderTwo

variable {ι ι' : Type}

section Link

variable {A B : Submodule ℤ (ι → ℚ)} {A' B' : Submodule ℤ (ι' → ℚ)} (θ : Layer A B ≃+ Layer A' B')

private theorem exists_notMem_of_index (two : [A ∶ B] = 2) : ∃ c ∈ A, c ∉ B :=
  SetLike.not_le_iff_exists.1 fun le => absurd (two.symm.trans (index_eq_one_iff.2 le)) (by decide)

private theorem index_osum_link (le : B ≤ A) (le' : B' ≤ A') (two : [A ∶ B] = 2) : [osum A A' ∶ link θ] = 2 := by
  have left_mem {x} (hx : x ∈ B) : Sum.elim x 0 ∈ link θ := osum_le_link le le' ⟨hx, zero_mem _⟩
  refine index_eq_two ?_ fun osum_le => ?_
  · obtain ⟨a, ha, cover⟩ := index_dvd_two_iff.1 two.dvd
    refine index_dvd_two_iff.2 ⟨Sum.elim a 0, ⟨ha, zero_mem _⟩, fun y ⟨hy, hy'⟩ => ?_⟩
    obtain ⟨z, hz⟩ := exists_mem_link_right (θ := θ) hy'
    refine (cover _ (sub_mem hy (link_le_osum hz).1)).imp (fun mem => ?_) fun mem => ?_
    all_goals
      convert add_mem hz (left_mem mem) using 1
      ext (i | i) <;> simp [sub_add_eq_add_sub]
  · obtain ⟨c, hc, not_mem⟩ := exists_notMem_of_index two
    exact not_mem ((link_left_iff (osum_le (x := Sum.elim c 0) ⟨hc, zero_mem _⟩)).2 (zero_mem _))

private theorem index_link_osum (two : [A ∶ B] = 2) : [link θ ∶ osum B B'] = 2 := by
  have mem_of_left {y} (hy : y ∈ link θ) (left : y ∘ .inl ∈ B) : y ∈ osum B B' := ⟨left, (link_left_iff hy).1 left⟩
  refine index_eq_two ?_ fun link_le => ?_
  · obtain ⟨a, ha, cover⟩ := index_dvd_two_iff.1 two.dvd
    obtain ⟨a', linked⟩ := exists_mem_link_left (θ := θ) ha
    refine index_dvd_two_iff.2 ⟨_, linked, fun y hy => ?_⟩
    exact (cover _ (link_le_osum hy).1).imp (mem_of_left (add_mem hy linked)) (mem_of_left hy)
  · obtain ⟨c, hc, not_mem⟩ := exists_notMem_of_index two
    obtain ⟨c', linked⟩ := exists_mem_link_left (θ := θ) hc
    exact not_mem (link_le linked).1

end Link

variable [Fintype ι] [Fintype ι']

/-- A homomorphism of groups of order at most two is determined by whether it vanishes. -/
private theorem index_nn_dvd_two {A A₁ B B₁ : Submodule ℤ (ι → ℚ)} (hA : [A ∶ A₁] ∣ 2) (hB : [B ∶ B₁] ∣ 2)
    {p : Submodule ℤ (Matrix ι ι ℚ)} (hp : p ≤ nn A B) (hp₁ : p ≤ nn A₁ B₁) : [p ∶ nn A B₁] ∣ 2 := by
  obtain ⟨a, ha, coverA⟩ := index_dvd_two_iff.1 hA
  obtain ⟨b, -, coverB⟩ := index_dvd_two_iff.1 hB
  have vanishes {X} (hX : X ∈ p) (image_mem : X *ᵥ a ∈ B₁) : X ∈ nn A B₁ := by
    intro y hy
    obtain sum_mem | mem := coverA y hy
    · simpa [mulVec_add] using sub_mem (hp₁ hX _ sum_mem) image_mem
    · exact hp₁ hX _ mem
  rw [index_dvd_two_iff]
  by_cases all_vanish : ∀ X ∈ p, X *ᵥ a ∈ B₁
  · exact ⟨0, zero_mem _, fun X hX => .inr (vanishes hX (all_vanish X hX))⟩
  push Not at all_vanish
  obtain ⟨Y, hY, not_mem⟩ := all_vanish
  have Y_mem : Y *ᵥ a + b ∈ B₁ := (coverB _ (hp hY a ha)).resolve_right not_mem
  refine ⟨-Y, neg_mem hY, fun X hX => ?_⟩
  obtain X_mem | X_mem := coverB _ (hp hX a ha)
  · refine .inl (vanishes (add_mem hX (neg_mem hY)) ?_)
    simpa [add_mulVec, neg_mulVec, sub_eq_add_neg] using sub_mem X_mem Y_mem
  · exact .inr (vanishes hX X_mem)

/-! ## The groups `𝔭_a` of a filtration -/

section Shift

variable {r : Submodule ℤ (Matrix ι ι ℚ)} {F : ℕ → Submodule ℤ (ι → ℚ)}

private theorem shift_anti (hF : Antitone F) : Antitone (shift r F) :=
  fun _ _ h => inf_le_inf_left _ (iInf_mono fun _ => nn_mono le_rfl (hF (by omega)))

variable [DecidableEq ι]

private theorem shift_mul (hr : r * r ≤ r) (a b : ℕ) : shift r F a * shift r F b ≤ shift r F (a + b) := by
  refine Submodule.mul_le.2 fun X hX Y hY => ?_
  rw [mem_shift] at *
  refine ⟨hr (Submodule.mul_mem_mul hX.1 hY.1), fun i => ?_⟩
  rw [add_comm a, ← add_assoc]
  exact mul_mem_nn (hX.2 _) (hY.2 i)

private theorem shift_sup_mul (hr : r * r ≤ r) (a b : ℕ) :
    (shift r F a ⊔ (2 : ℤ) • r) * (shift r F b ⊔ (2 : ℤ) • r) ≤ shift r F (a + b) ⊔ (2 : ℤ) • r := by
  have sup_le_ring : shift r F b ⊔ (2 : ℤ) • r ≤ r := sup_le inf_le_left (Submodule.smul_le_self_of_tower _ _)
  rw [Submodule.sup_mul, Submodule.mul_sup (shift r F a), sup_assoc]
  exact sup_le_sup (shift_mul hr a b) (sup_le (le_sup_left.trans (Adjoint.mul_smul_le hr inf_le_left 2))
    (le_sup_right.trans (Adjoint.mul_smul_le hr sup_le_ring 2)))

end Shift

variable [DecidableEq ι] [DecidableEq ι']

/-! ## One step `F_(2i) ⊇ F_(2i+1) ⊇ F_(2i+2)` of the filtration -/

section Step

variable {A B : Submodule ℤ (ι → ℚ)} {A' B' : Submodule ℤ (ι' → ℚ)} {θ : Layer A B ≃+ Layer A' B'}

/-- `X F_(2i) ⊆ F_(2i+1)` and `X F_(2i+1) ⊆ F_(2i+2)`, for `θ = θ_(i+1)`. -/
private def Lowers (θ : Layer A B ≃+ Layer A' B') (X : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ) : Prop :=
  X ∈ nn (osum A A') (link θ) ∧ X ∈ nn (link θ) (osum B B')

private theorem diag_sub (α : Matrix ι ι ℚ) (α' : Matrix ι' ι' ℚ) (y) :
    (diag α α' - 1) *ᵥ y = Sum.elim (α *ᵥ y ∘ .inl - y ∘ .inl) (α' *ᵥ y ∘ .inr - y ∘ .inr) := by
  ext (i | i) <;> simp [sub_mulVec, fromBlocks_mulVec]

private theorem cross_sub (φ : Matrix ι' ι ℚ) (ψ : Matrix ι ι' ℚ) (y) :
    (cross φ ψ - 1) *ᵥ y = Sum.elim (ψ *ᵥ y ∘ .inr - y ∘ .inl) (φ *ᵥ y ∘ .inl - y ∘ .inr) := by
  ext (i | i) <;> simp [sub_mulVec, fromBlocks_mulVec]

variable (le : B ≤ A) (le' : B' ≤ A')
include le le'

/-- Proof of 40.2 (c), for one `i`. -/
private theorem lowers_diag_iff {α α'} :
    Lowers θ (diag α α' - 1) ↔ Induces α (.refl (Layer A B)) ∧ Induces α' (.refl (Layer A' B')) := by
  rw [induces_refl_iff le, induces_refl_iff le']
  constructor
  · refine fun ⟨lowers, _⟩ => ⟨fun x hx => ?_, fun x' hx' => ?_⟩
    · have image_mem : Sum.elim (α *ᵥ x - x) 0 ∈ link θ := by
        simpa [diag_sub] using lowers (Sum.elim x 0) ⟨hx, zero_mem _⟩
      exact (link_left_iff image_mem).2 (zero_mem _)
    · have image_mem : Sum.elim (0 : ι → ℚ) (α' *ᵥ x' - x') ∈ link θ := by
        simpa [diag_sub] using lowers (Sum.elim 0 x') ⟨zero_mem _, hx'⟩
      exact (link_left_iff image_mem).1 (zero_mem _)
  · rintro ⟨fixes, fixes'⟩
    have lowers_twice : diag α α' - 1 ∈ nn (osum A A') (osum B B') := by
      intro y hy
      rw [diag_sub]
      exact ⟨fixes _ hy.1, fixes' _ hy.2⟩
    exact ⟨nn_mono le_rfl (osum_le_link le le') lowers_twice, nn_mono link_le_osum le_rfl lowers_twice⟩

variable (two : ∀ x ∈ A, x + x ∈ B) (two' : ∀ x' ∈ A', x' + x' ∈ B') {φ : Matrix ι' ι ℚ} {ψ : Matrix ι ι' ℚ}
include two two'

/-- Proof of 40.2 (b): `(-x, φ x) ∈ F_(2i+1)` for `x ∈ V_i`, and `V_i / V_(i+1)` has exponent two. -/
private theorem induces_of_lowers_cross (h : Lowers θ (cross φ ψ - 1)) : Induces φ θ ∧ Induces ψ θ.symm := by
  refine ⟨induces_iff.2 fun x hx => ?_, induces_symm_iff.2 fun x' hx' => ?_⟩
  · have image_mem : Sum.elim (-x) (φ *ᵥ x) ∈ link θ := by
      simpa [cross_sub] using h.1 (Sum.elim x 0) ⟨hx, zero_mem _⟩
    have double_mem : Sum.elim (x + x) 0 ∈ link θ := osum_le_link le le' ⟨two x hx, zero_mem _⟩
    convert add_mem image_mem double_mem using 1
    ext (j | j) <;> simp
  · have image_mem : Sum.elim (ψ *ᵥ x') (-x') ∈ link θ := by
      simpa [cross_sub] using h.1 (Sum.elim 0 x') ⟨zero_mem _, hx'⟩
    have double_mem : Sum.elim (0 : ι → ℚ) (x' + x') ∈ link θ := osum_le_link le le' ⟨zero_mem _, two' x' hx'⟩
    convert add_mem image_mem double_mem using 1
    ext (j | j) <;> simp

/-- Proof of 40.2 (b), the converse. -/
private theorem lowers_cross (hφ : Induces φ θ) (hψ : Induces ψ θ.symm) : Lowers θ (cross φ ψ - 1) := by
  have graph {y} (hy : y ∈ osum A A') : Sum.elim (y ∘ .inl) (φ *ᵥ y ∘ .inl) ∈ link θ := induces_iff.1 hφ _ hy.1
  have graph' {y} (hy : y ∈ osum A A') : Sum.elim (ψ *ᵥ y ∘ .inr) (y ∘ .inr) ∈ link θ := induces_symm_iff.1 hψ _ hy.2
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩ <;> rw [cross_sub]
  · have double_mem : y + y ∈ link θ := osum_le_link le le' ⟨two _ hy.1, two' _ hy.2⟩
    convert sub_mem (add_mem (graph hy) (graph' hy)) double_mem using 1
    ext (j | j) <;> simp
  · have left_mem : Sum.elim (ψ *ᵥ y ∘ .inr - y ∘ .inl) 0 ∈ link θ := by
      convert sub_mem (graph' (link_le_osum hy)) hy using 1
      ext (j | j) <;> simp
    have right_mem : Sum.elim (0 : ι → ℚ) (φ *ᵥ y ∘ .inl - y ∘ .inr) ∈ link θ := by
      convert sub_mem (graph (link_le_osum hy)) hy using 1
      ext (j | j) <;> simp
    exact ⟨(link_left_iff left_mem).2 (zero_mem _), (link_left_iff right_mem).1 (zero_mem _)⟩

end Step

/-! ## Isometries of `L` that respect `Ω` -/

variable {S π : Matrix ι ι ℚ} {S' π' : Matrix ι' ι' ℚ} {Λ : Submodule ℤ (ι → ℚ)} {Λ' : Submodule ℤ (ι' → ℚ)} {e s : ℕ}
  {V : ℕ → Submodule ℤ (ι → ℚ)} {V' : ℕ → Submodule ℤ (ι' → ℚ)} {G : ℕ → Submodule ℤ (ι ⊕ ι' → ℚ)}

local notation "L" => osum Λ Λ'
local notation "Ω" => omega π π'
local notation "𝔯" => ring Λ π Λ' π'

private theorem respects_iff {g : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ} : Respects g Ω Ω ↔ g * diag π π' = diag π π' * g ∧
    ({g * diag 1 0, g * diag 0 1} : Set _) = {diag 1 0 * g, diag 0 1 * g} := by
  simp only [Respects, omega_eq, List.forall₂_cons, List.Forall₂.nil, and_true, Finset.coe_singleton,
    Set.image_singleton, Finset.coe_insert, Set.image_insert_eq, Set.singleton_eq_singleton_iff]

private theorem isometry_iff {g : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ} :
    IsIsometry (diag S S') L (diag S S') L g ∧ Respects g Ω Ω ↔
    (∃ α ∈ IsomPi S Λ π S Λ π, ∃ α' ∈ IsomPi S' Λ' π' S' Λ' π', g = diag α α') ∨
      ∃ φ ∈ IsomPi S Λ π S' Λ' π', ∃ ψ ∈ IsomPi S' Λ' π' S Λ π, g = cross φ ψ := by
  rw [respects_iff]
  constructor
  · rintro ⟨⟨form, onto⟩, commute, permute⟩
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, g = fromBlocks a b c d := ⟨_, _, _, _, g.fromBlocks_toBlocks.symm⟩
    obtain keep | swap := permute.le (.inl rfl)
    · obtain ⟨rfl, rfl⟩ : 0 = b ∧ c = 0 := by simpa [fromBlocks_multiply, fromBlocks_inj] using keep
      simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj] at form commute
      rw [act_diag, osum_inj] at onto
      exact .inl ⟨a, ⟨⟨form.1, onto.1⟩, commute.1⟩, d, ⟨⟨form.2, onto.2⟩, commute.2⟩, rfl⟩
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ 0 = d := by simpa [fromBlocks_multiply, fromBlocks_inj] using swap
      simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_inj] at form commute
      rw [act_cross, osum_inj] at onto
      exact .inr ⟨c, ⟨⟨form.1, onto.2⟩, commute.2⟩, b, ⟨⟨form.2, onto.1⟩, commute.1⟩, rfl⟩
  · rintro (⟨α, ⟨hα, commute⟩, α', ⟨hα', commute'⟩, rfl⟩ | ⟨φ, ⟨hφ, commute⟩, ψ, ⟨hψ, commute'⟩, rfl⟩)
    · refine ⟨⟨?_, by rw [act_diag, hα.onto, hα'.onto]⟩, ?_, ?_⟩ <;>
        simp [fromBlocks_transpose, fromBlocks_multiply, hα.form, hα'.form, commute, commute']
    · refine ⟨⟨?_, by rw [act_cross, hφ.onto, hψ.onto]⟩, ?_, ?_⟩ <;>
        simp [fromBlocks_transpose, fromBlocks_multiply, hφ.form, hψ.form, commute, commute', Set.pair_comm]

omit [DecidableEq ι'] in
private theorem IsPi.not_keeps_of_swaps [Nonempty ι] (h : IsPi S Λ π e) {g} (swaps : Swaps Λ Λ' g) : ¬Keeps Λ g := by
  intro keeps
  have eq_bot : Λ = ⊥ := (osum_inj.1 (keeps.symm.trans swaps.1)).1
  simpa [eq_bot] using h.lat.span_eq_top

/-- An isometry of `L` that respects `Ω` maps `Λ` and `Λ'` onto themselves, or it interchanges them. -/
theorem keeps_or_swaps [Nonempty ι] (h : IsPi S Λ π e) {g : GL (ι ⊕ ι') ℚ} (hg : g ∈ OrthE (diag S S') L Ω) :
    Xor (Keeps Λ g.1) (Swaps Λ Λ' g.1) := by
  obtain ⟨α, hα, α', -, eq⟩ | ⟨φ, hφ, ψ, hψ, eq⟩ := isometry_iff.1 hg
  · have keeps : Keeps Λ g.1 := eq ▸ keeps_diag hα.1.onto
    exact .inl ⟨keeps, fun swaps => h.not_keeps_of_swaps swaps keeps⟩
  · have swaps : Swaps Λ Λ' g.1 := eq ▸ swaps_cross hφ.1.onto hψ.1.onto
    exact .inr ⟨swaps, h.not_keeps_of_swaps swaps⟩

/-- Which of the two holds is read off the upper left block. -/
theorem sides_iff_block [Nonempty ι] (h : IsPi S Λ π e) {g : GL (ι ⊕ ι') ℚ} (hg : g ∈ OrthE (diag S S') L Ω) :
    (Swaps Λ Λ' g.1 ↔ g.1.toBlocks₁₁ = 0) ∧ (Keeps Λ g.1 ↔ g.1.toBlocks₁₁ ≠ 0) := by
  obtain ⟨α, hα, α', -, eq⟩ | ⟨φ, hφ, ψ, hψ, eq⟩ := isometry_iff.1 hg <;> rw [eq]
  · have keeps : Keeps Λ (diag α α') := keeps_diag hα.1.onto
    have ne : α ≠ 0 := by
      rintro rfl
      exact one_ne_zero (h.injective h hα (a₁ := 1) (a₂ := 0) (by simp))
    exact ⟨iff_of_false (h.not_keeps_of_swaps · keeps) ne, iff_of_true keeps ne⟩
  · have swaps : Swaps Λ Λ' (cross φ ψ) := swaps_cross hφ.1.onto hψ.1.onto
    exact ⟨iff_of_true swaps rfl, iff_of_false (h.not_keeps_of_swaps swaps) (· rfl)⟩

/-- The centralizer of an endomorphism of a space of dimension `n` has dimension `≥ n` (40.3, Step 3). -/
theorem card_le_finrank_ring [Nonempty ι] (h : IsPi S Λ π e) (h' : IsPi S' Λ' π' e) :
    Fintype.card ι + Fintype.card ι' ≤ Module.finrank ℤ 𝔯 := by
  have := (h.isPair h').1.latL
  rw [← Fintype.card_sum]
  exact card_le_finrank fun _ => mem_ring

/-! ## Lemma 40.2 -/

namespace Setting

local notation "F" => filt π π' s V V' G
local notation "𝔭" => shift 𝔯 F
local notation "𝔮" => chain 𝔯 F
local notation "𝔾" => OrthQ (diag S S') L Ω (𝔭 1)

private theorem periodic {P : ℕ → Prop} {n : ℕ} (hn : 1 ≤ n) (start : ∀ i < n, P i) (step : ∀ i, P i → P (i + n))
    (i : ℕ) : P i := by
  induction i using Nat.strong_induction_on with | _ i ih => ?_
  by_cases hi : i < n
  · exact start i hi
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 hi)
    exact step j (ih j (by omega))

variable (h : Setting S Λ π S' Λ' π' e s V V')
include h

theorem nonempty : Nonempty ι :=
  (isEmpty_or_nonempty ι).resolve_left fun _ => (h.seq.lt 0 h.one_le).ne (Subsingleton.elim ..)

private theorem symm : Setting S' Λ' π' S Λ π e s V' V := ⟨h.right, h.left, h.seq', h.seq, h.one_le⟩

private theorem diagonal : Setting S Λ π S Λ π e s V V := ⟨h.left, h.left, h.seq, h.seq, h.one_le⟩

private theorem one_le_two_mul : 1 ≤ 2 * s := h.one_le.trans (Nat.le_mul_of_pos_left s two_pos)

/-- The groups `V_(i-1) / V_i` have exponent two. -/
private theorem add_self_mem {i} (hi : i < s) (x) (hx : x ∈ V i) : x + x ∈ V (i + 1) := by
  rw [← two_smul ℤ]
  exact h.seq.act_le hi (h.left.two_le (Submodule.smul_mem_pointwise_smul _ _ _ (h.seq.le hi.le hx)))

private theorem filt_two_mul {i} (hi : i ≤ s) : F (2 * i) = osum (V i) (V' i) := by
  obtain hi | rfl := hi.lt_or_eq
  · exact filt_even hi
  · rw [← zero_add (2 * i), filt_add h.one_le, ← mul_zero 2, filt_even h.one_le, act_diag, h.seq.zero, h.seq'.zero,
      h.seq.last, h.seq'.last]

private theorem filt_zero : F 0 = L := by
  rw [← h.seq.zero, ← h.seq'.zero, ← h.filt_two_mul (G := G) s.zero_le]

private theorem filt_period_mul (n : ℕ) : F (2 * s * n) = act (diag π π' ^ n) L := by
  induction n with
  | zero => rw [pow_zero, act_one, mul_zero, h.filt_zero]
  | succ n ih => rw [mul_add_one, filt_add h.one_le, ih, ← act_mul, pow_succ']

/-- A relation between consecutive terms that `π_L` respects is to be checked for `i < 2s` only. -/
private theorem filt_step {R : Submodule ℤ (ι ⊕ ι' → ℚ) → Submodule ℤ (ι ⊕ ι' → ℚ) → Prop}
    (respects : ∀ A B, R A B → R (act (diag π π') A) (act (diag π π') B))
    (even : ∀ i < s, R (osum (V i) (V' i)) (G i)) (odd : ∀ i < s, R (G i) (osum (V (i + 1)) (V' (i + 1)))) :
    ∀ i, R (F i) (F (i + 1)) := by
  refine periodic h.one_le_two_mul (fun i hi => ?_) fun i ih => ?_
  · obtain ⟨k, rfl | rfl⟩ := i.even_or_odd' <;> have hk : k < s := by omega
    · rw [filt_even hk, filt_odd hk]
      exact even k hk
    · rw [filt_odd hk, add_assoc, ← Nat.mul_succ, h.filt_two_mul hk]
      exact odd k hk
  · rw [add_right_comm, filt_add h.one_le, filt_add h.one_le]
    exact respects _ _ ih

/-- Membership in `O(L; 𝔮)` for matrices: an isometry of `L` is invertible. -/
private theorem mem_image_orthQ {q} {g : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ} : g ∈ Units.val '' OrthQ (diag S S') L Ω q ↔
    IsIsometry (diag S S') L (diag S S') L g ∧ Respects g Ω Ω ∧ g - 1 ∈ q := by
  refine ⟨fun ⟨_, hg, e⟩ => e ▸ ⟨hg.1.1, hg.1.2, hg.2⟩, fun ⟨isometry, respects, sub_mem⟩ => ?_⟩
  have := h.nonempty
  have pair := (h.left.isPair h.right).1
  have := pair.latL
  obtain ⟨g₁, left_inv, right_inv⟩ := isometry.exists_inv pair.posDef
  exact ⟨⟨g, g₁, right_inv, left_inv⟩, ⟨⟨isometry, respects⟩, sub_mem⟩, rfl⟩

/-- In the definition of `𝔭_a` it suffices to take `i < 2s`. -/
theorem shift_eq (a : ℕ) : 𝔭 a = 𝔯 ⊓ ⨅ i : Fin (2 * s), nn (F i) (F (i + a)) := by
  have := h.nonempty
  ext X
  rw [mem_shift, Submodule.mem_inf, Submodule.mem_iInf]
  refine and_congr_right fun hX => ⟨fun all i => all i, fun start => ?_⟩
  refine periodic h.one_le_two_mul (fun i hi => start ⟨i, hi⟩) fun i ih => ?_
  rw [add_right_comm, filt_add h.one_le, filt_add h.one_le, mem_nn_iff_act, ← act_mul, (mem_ring.1 hX).2, act_mul]
  exact Submodule.map_mono (mem_nn_iff_act.1 ih)

/-- Every `X ∈ 𝔭_(2se)` maps `L` into `π_L^e L ⊆ 2 L`. -/
private theorem shift_le_two : 𝔭 (2 * s * e) ≤ (2 : ℤ) • 𝔯 := by
  intro X hX
  obtain ⟨mem_ring, lowers⟩ := mem_shift.1 hX
  have maps_to_pow : X ∈ nn L (osum (act (π ^ e) Λ) (act (π' ^ e) Λ')) := by
    simpa only [zero_add, h.filt_zero, h.filt_period_mul, fromBlocks_diagonal_pow, act_diag] using lowers 0
  have maps_to_two : X ∈ nn L ((2 : ℤ) • L) := nn_mono le_rfl (osum_le_smul h.left.pow_le h.right.pow_le) maps_to_pow
  exact (rr_inf_smul one_le_two).le ⟨mem_ring, (smul_nn two_ne_zero).ge maps_to_two⟩

variable (θ : ∀ i < s, Layer (V i) (V (i + 1)) ≃+ Layer (V' i) (V' (i + 1)))

include θ in
/-- `[Λ : V_i] = [Λ' : V'_i]` -/
private theorem index_eq {i} (hi : i ≤ s) : [Λ ∶ V i] = [Λ' ∶ V' i] := by
  induction i with
  | zero => simp [h.seq.zero, h.seq'.zero]
  | succ i ih =>
    have step : [V i ∶ V (i + 1)] = [V' i ∶ V' (i + 1)] := Nat.card_congr (θ i hi).toEquiv
    rw [← index_mul_index (h.seq.lt i hi).le (h.seq.le (Nat.le_of_succ_le hi)), step, ih (Nat.le_of_succ_le hi),
      index_mul_index (h.seq'.lt i hi).le (h.seq'.le (Nat.le_of_succ_le hi))]

/-- An isometry that induces the `θ_i` maps `V_i` onto `V'_i`, as `[Λ : V_i] = [Λ' : V'_i]` and `φ π = π' φ`. -/
private theorem act_eq {φ} (hφ : φ ∈ IsomPi S Λ π S' Λ' π') (induces : ∀ i hi, Induces φ (θ i hi)) {i} (hi : i ≤ s) :
    act φ (V i) = V' i := by
  obtain lt | rfl := hi.lt_or_eq
  · have le : act φ (V i) ≤ V' i := act_le_iff.2 fun x hx => (induces i lt ⟨x, hx⟩).1
    have same_index : [Λ' ∶ act φ (V i)] = [Λ' ∶ V' i] := by
      rw [← h.index_eq θ hi, ← hφ.1.onto, index_act (h.left.injective h.right hφ)]
    have finite : [Λ' ∶ V' i] ≠ 0 := by
      rw [relIndex_eq_two_pow h.right.lat.fg (h.right.two_le.trans (h.seq'.act_le hi))]
      positivity
    exact eq_of_index_eq le (h.seq'.le hi) same_index finite
  · rw [h.seq.last, h.seq'.last, IsomPi.act_act hφ]

variable (hG : ∀ i hi, G i = link (θ i hi))
include hG

theorem filt_anti : Antitone F := by
  refine antitone_nat_of_succ_le (h.filt_step (R := (· ≥ ·)) (fun _ _ => Submodule.map_mono) ?_ ?_)
  · exact fun i hi => hG i hi ▸ link_le_osum
  · exact fun i hi => hG i hi ▸ osum_le_link (h.seq.lt i hi).le (h.seq'.lt i hi).le

theorem filt_le (n : ℕ) : F n ≤ L := (h.filt_anti θ hG n.zero_le).trans_eq h.filt_zero

/-- `2^k L ⊆ π_L^k L = F_(2 s k)` -/
private theorem two_pow_le_filt {n k : ℕ} (le : n ≤ 2 * s * k) : (2 : ℤ) ^ k • L ≤ F n := by
  refine le_trans ?_ (h.filt_anti θ hG le)
  rw [h.filt_period_mul]
  clear le
  induction k with
  | zero => simp
  | succ k ih =>
    have two : (2 : ℤ) • L ≤ act (diag π π') L := act_diag π π' ▸ smul_le_osum h.left.two_le h.right.two_le
    rw [pow_succ, mul_smul, pow_succ', act_mul]
    exact (smul_mono_right _ two).trans ((Submodule.map_pointwise_smul ..).ge.trans (Submodule.map_mono ih))

theorem near_filt {n k : ℕ} (le : n ≤ 2 * s * k) : ZNear k (F n) L :=
  .of_two_pow_le (h.two_pow_le_filt θ hG le) (h.filt_le θ hG n)

theorem two_pow_le_inf_nn {j n k : ℕ} (le : n ≤ 2 * s * k) : (2 : ℤ) ^ k • 𝔯 ≤ 𝔯 ⊓ nn (F j) (F n) := by
  refine le_inf (Submodule.smul_le_self_of_tower ..) ?_
  rintro _ ⟨X, hX, rfl⟩ y hy
  exact h.two_pow_le_filt θ hG le ⟨_, hX.1 y (h.filt_le θ hG j hy), (smul_mulVec _ X y).symm⟩

/-- `2 X F_i ⊆ 2 L ⊆ F_(2s) ⊆ F_(i+1)` for `X ∈ 𝔯` and `i < 2s`. -/
private theorem two_le_shift : (2 : ℤ) • 𝔯 ≤ 𝔭 1 := by
  rw [h.shift_eq, ← pow_one (2 : ℤ)]
  refine le_inf (Submodule.smul_le_self_of_tower ..) (le_iInf fun i => ?_)
  exact (h.two_pow_le_inf_nn θ hG (i.2.trans_eq (mul_one _).symm)).trans inf_le_right

private theorem chain_zero : 𝔮 0 = 𝔭 1 := sup_eq_left.2 (h.two_le_shift θ hG)

private theorem chain_anti : Antitone 𝔮 := fun _ _ le =>
  sup_le_sup_right (shift_anti (h.filt_anti θ hG) (Nat.pow_le_pow_right two_pos le)) _

private theorem admissible : IsChain 𝔯 𝔮 (Nat.clog 2 (2 * s * e)) := by
  have ring_mul : 𝔯 * 𝔯 ≤ 𝔯 := rr_mul_rr le_rfl
  have anti : Antitone 𝔭 := shift_anti (h.filt_anti θ hG)
  exact
    { le := (h.chain_zero θ hG).le.trans inf_le_left
      anti j _ := h.chain_anti θ hG j.le_succ
      last := sup_eq_right.2 ((anti (Nat.le_pow_clog one_lt_two _)).trans h.shift_le_two)
      ideal j _ := sup_le
        ((shift_sup_mul ring_mul _ _).trans (sup_le_sup_right (anti (Nat.le_add_left ..)) _))
        ((shift_sup_mul ring_mul _ _).trans (sup_le_sup_right (anti (Nat.le_add_right ..)) _))
      sq j _ := (shift_sup_mul ring_mul _ _).trans_eq (by rw [chain, pow_succ, mul_two]) }

section OrderTwo

variable (two : ∀ i < s, [V i ∶ V (i + 1)] = 2)
include two

/-- If the `V_(i-1) / V_i` have order two, then so do the `F_i / F_(i+1)` (`π_L` is injective). -/
private theorem index_filt : ∀ i, [F i ∶ F (i + 1)] = 2 := by
  have unit : IsUnit (diag π π').det := det_fromBlocks_zero₂₁ π 0 π' ▸ h.left.isUnit_det.mul h.right.isUnit_det
  have inj : Function.Injective (diag π π').mulVec := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 unit)
  refine h.filt_step (R := fun A B => [A ∶ B] = 2) (fun A B => (index_act inj).trans) ?_ ?_
  · exact fun i hi => hG i hi ▸ index_osum_link _ (h.seq.lt i hi).le (h.seq'.lt i hi).le (two i hi)
  · exact fun i hi => hG i hi ▸ index_link_osum _ (two i hi)

/-- The maps `F_i / F_(i+1) → F_(i+a) / F_(i+a+1)` define `𝔭_a → 𝔽₂^(2s)` with kernel `𝔭_(a+1)`. -/
private theorem exists_hom (a : ℕ) : ∃ f : 𝔭 a →+ (Fin (2 * s) → ZMod 2), ∀ X, f X = 0 ↔ X.1 ∈ 𝔭 (a + 1) := by
  have order_two (i) : [F i ∶ F (i + 1)] ∣ 2 := (h.index_filt θ hG two i).dvd
  have lowers (i) : 𝔭 a ≤ nn (F i) (F (i + a)) := fun X hX => (mem_shift.1 hX).2 i
  have component (i : ℕ) : ∃ f : 𝔭 a →+ ZMod 2, ∀ X, f X = 0 ↔ X.1 ∈ nn (F i) (F (i + (a + 1))) :=
    exists_hom_zmod_two
      (index_nn_dvd_two (order_two i) (order_two (i + a)) (lowers i) (add_right_comm i 1 a ▸ lowers (i + 1)))
  choose f hf using component
  refine ⟨AddMonoidHom.pi fun i => f i, fun X => ?_⟩
  rw [h.shift_eq (a + 1), Submodule.mem_inf, and_iff_right (mem_shift.1 X.2).1, Submodule.mem_iInf, funext_iff]
  exact forall_congr' fun i => hf i X

private theorem index_shift (a : ℕ) : [𝔭 a ∶ 𝔭 (a + 1)] ∈ Set.Icc 1 (2 ^ (2 * s)) := by
  obtain ⟨f, hf⟩ := h.exists_hom θ hG two a
  have index_ker : [𝔭 a ∶ 𝔭 (a + 1)] = f.ker.index :=
    congrArg AddSubgroup.index (AddSubgroup.ext fun X => (hf X).symm)
  rw [index_ker, AddSubgroup.index_ker]
  exact ⟨Nat.card_pos, (AddSubgroup.card_le_card_addGroup _).trans_eq (by simp)⟩

/-- `𝔮_j / 𝔮_(j+1)` is a quotient of `𝔭_(2^j) / 𝔭_(2^(j+1))`, which has order at most `2^(2s 2^j)`. -/
private theorem dimTwo_chain_le (j : ℕ) : dimTwo (𝔮 j) (𝔮 (j + 1)) ≤ 2 ^ (j + 1) * s := by
  have anti : Antitone 𝔭 := shift_anti (h.filt_anti θ hG)
  obtain ⟨pos, le⟩ := index_add_mem_Icc anti (h.index_shift θ hG two) (2 ^ j) (2 ^ j)
  rw [← two_mul, ← pow_succ'] at pos le
  have chain_eq : 𝔮 j = 𝔭 (2 ^ j) ⊔ 𝔮 (j + 1) := by
    rw [chain, chain, ← sup_assoc, sup_eq_left.2 (anti (Nat.pow_le_pow_right two_pos j.le_succ))]
  have quotient : [𝔮 j ∶ 𝔮 (j + 1)] ∣ [𝔭 (2 ^ j) ∶ 𝔭 (2 ^ (j + 1))] := by
    rw [chain_eq, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]
    exact AddSubgroup.relIndex_dvd_of_le_left _ (le_sup_left (a := 𝔭 _))
  calc dimTwo (𝔮 j) (𝔮 (j + 1)) ≤ Nat.log 2 ((2 ^ (2 * s)) ^ 2 ^ j) :=
        Nat.log_mono_right ((Nat.le_of_dvd pos quotient).trans le)
    _ = 2 ^ (j + 1) * s := by rw [← pow_mul, Nat.log_pow one_lt_two]; ring

end OrderTwo

omit h hG in
/-- PAPER. Lemma 40.2 (a). The isomorphism `θ i` is the paper's `θ_(i+1)`, and `G i` is `F_(2i+1)`. -/
theorem isChain (h : Setting S Λ π S' Λ' π' e s V V')
    (θ : ∀ i < s, Layer (V i) (V (i + 1)) ≃+ Layer (V' i) (V' (i + 1))) (hG : ∀ i hi, G i = link (θ i hi)) :
    IsChain 𝔯 𝔮 (Nat.clog 2 (2 * s * e)) ∧ 𝔮 0 = 𝔭 1 ∧
    ((∀ i < s, [V i ∶ V (i + 1)] = 2) → ∀ j < Nat.clog 2 (2 * s * e), dimTwo (𝔮 j) (𝔮 (j + 1)) ≤ 2 ^ (j + 1) * s) :=
  ⟨h.admissible θ hG, h.chain_zero θ hG, fun two j _ => h.dimTwo_chain_le θ hG two j⟩

private theorem mem_shift_one {X} : X ∈ 𝔭 1 ↔ X ∈ 𝔯 ∧ ∀ i hi, Lowers (θ i hi) X := by
  have next (i) (hi : i < s) : F (2 * i + 1 + 1) = osum (V (i + 1)) (V' (i + 1)) := h.filt_two_mul (i := i + 1) hi
  rw [h.shift_eq, Submodule.mem_inf, Submodule.mem_iInf]
  refine and_congr_right' ⟨fun lowers i hi => ⟨?_, ?_⟩, fun lowers ⟨n, hn⟩ => ?_⟩
  · simpa only [filt_even hi, filt_odd hi, hG i hi] using lowers ⟨2 * i, by omega⟩
  · simpa only [next i hi, filt_odd hi, hG i hi] using lowers ⟨2 * i + 1, by omega⟩
  · obtain ⟨i, rfl | rfl⟩ := n.even_or_odd' <;> have hi : i < s := by omega
    · simpa only [filt_even hi, filt_odd hi, hG i hi] using (lowers i hi).1
    · simpa only [next i hi, filt_odd hi, hG i hi] using (lowers i hi).2

private theorem mem_orthQ_iff {g : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ} : g ∈ Units.val '' 𝔾 ↔
    (IsIsometry (diag S S') L (diag S S') L g ∧ Respects g Ω Ω) ∧ ∀ i hi, Lowers (θ i hi) (g - 1) := by
  have := h.nonempty
  rw [h.mem_image_orthQ, ← and_assoc, h.mem_shift_one θ hG]
  refine and_congr_right fun ⟨isometry, respects⟩ => and_iff_right (mem_ring.2 ⟨fun y hy => ?_, ?_⟩)
  · rw [sub_mulVec, one_mulVec]
    exact sub_mem (isometry.mulVec_mem hy) hy
  · rw [sub_mul, mul_sub, (respects_iff.1 respects).1, mul_one, one_mul]

omit h hG in
/-- PAPER. Lemma 40.2 (b). The group `𝔾` is `O(L; 𝔭₁)`. -/
theorem swaps_iff (h : Setting S Λ π S' Λ' π' e s V V')
    (θ : ∀ i < s, Layer (V i) (V (i + 1)) ≃+ Layer (V' i) (V' (i + 1))) (hG : ∀ i hi, G i = link (θ i hi))
    {g : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ} : g ∈ Units.val '' 𝔾 ∧ Swaps Λ Λ' g ↔
    ∃ φ ∈ IsomPi S Λ π S' Λ' π', ∃ ψ ∈ IsomPi S' Λ' π' S Λ π, g = cross φ ψ ∧
      (∀ i ≤ s, act φ (V i) = V' i ∧ act ψ (V' i) = V i) ∧ ∀ i hi, Induces φ (θ i hi) ∧ Induces ψ (θ i hi).symm := by
  have := h.nonempty
  rw [h.mem_orthQ_iff θ hG, isometry_iff]
  constructor
  · rintro ⟨⟨⟨α, hα, α', -, rfl⟩ | ⟨φ, hφ, ψ, hψ, rfl⟩, lowers⟩, swaps⟩
    · exact absurd (keeps_diag hα.1.onto) (h.left.not_keeps_of_swaps swaps)
    have induces i hi : Induces φ (θ i hi) ∧ Induces ψ (θ i hi).symm :=
      induces_of_lowers_cross (h.seq.lt i hi).le (h.seq'.lt i hi).le (h.add_self_mem hi) (h.symm.add_self_mem hi)
        (lowers i hi)
    refine ⟨φ, hφ, ψ, hψ, rfl, fun i hi => ⟨?_, ?_⟩, induces⟩
    · exact h.act_eq θ hφ (fun i hi => (induces i hi).1) hi
    · exact h.symm.act_eq _ hψ (fun i hi => (induces i hi).2) hi
  · rintro ⟨φ, hφ, ψ, hψ, rfl, -, induces⟩
    refine ⟨⟨.inr ⟨φ, hφ, ψ, hψ, rfl⟩, fun i hi => ?_⟩, swaps_cross hφ.1.onto hψ.1.onto⟩
    exact lowers_cross (h.seq.lt i hi).le (h.seq'.lt i hi).le (h.add_self_mem hi) (h.symm.add_self_mem hi)
      (induces i hi).1 (induces i hi).2

omit h hG in
/-- PAPER. Lemma 40.2 (c). The group `𝔾` is `O(L; 𝔭₁)`. -/
theorem keeps_iff (h : Setting S Λ π S' Λ' π' e s V V')
    (θ : ∀ i < s, Layer (V i) (V (i + 1)) ≃+ Layer (V' i) (V' (i + 1))) (hG : ∀ i hi, G i = link (θ i hi))
    {g : Matrix (ι ⊕ ι') (ι ⊕ ι') ℚ} : g ∈ Units.val '' 𝔾 ∧ Keeps Λ g ↔
    ∃ α ∈ IsomPi S Λ π S Λ π, ∃ α' ∈ IsomPi S' Λ' π' S' Λ' π', g = diag α α' ∧
      (∀ i ≤ s, act α (V i) = V i ∧ act α' (V' i) = V' i) ∧
      ∀ i < s, Induces α (.refl (Layer (V i) (V (i + 1)))) ∧ Induces α' (.refl (Layer (V' i) (V' (i + 1)))) := by
  have := h.nonempty
  rw [h.mem_orthQ_iff θ hG, isometry_iff]
  constructor
  · rintro ⟨⟨⟨α, hα, α', hα', rfl⟩ | ⟨φ, hφ, ψ, hψ, rfl⟩, lowers⟩, keeps⟩
    · have induces i hi := (lowers_diag_iff (h.seq.lt i hi).le (h.seq'.lt i hi).le).1 (lowers i hi)
      refine ⟨α, hα, α', hα', rfl, fun i hi => ⟨?_, ?_⟩, induces⟩
      · exact h.diagonal.act_eq _ hα (fun i hi => (induces i hi).1) hi
      · exact h.symm.diagonal.act_eq _ hα' (fun i hi => (induces i hi).2) hi
    · exact absurd keeps (h.left.not_keeps_of_swaps (swaps_cross hφ.1.onto hψ.1.onto))
  · rintro ⟨α, hα, α', hα', rfl, -, induces⟩
    refine ⟨⟨.inl ⟨α, hα, α', hα', rfl⟩, fun i hi => ?_⟩, keeps_diag hα.1.onto⟩
    exact (lowers_diag_iff (h.seq.lt i hi).le (h.seq'.lt i hi).le).2 (induces i hi)

end Setting

end QL.Exchange
