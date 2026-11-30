/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.AppendixD.Computed
public import QL.P01.Round.Rounding
import QL.P01.Data.Input.Place
import QL.P01.Data.Input.Entries

/-! # The functionals of a randomized rounding along a filtration are bounded (proof of Lemma D.3) -/

public section

namespace QL

open Matrix

namespace Filtered

variable {E : Type} [Field E] {ι : Type} [Fintype ι] {𝒜 : Type} {κ : 𝒜 → Type} [∀ α, Fintype (κ α)]
  (C : Filtered E ι 𝒜 κ) (B : Finset 𝒜)

/-- The map `L` in the proof of Lemma D.3; `B` is the set of the `α` for which `χ_α` has been computed. -/
@[expose] noncomputable def passL : ((Σ α : B, κ α) → E) →ₗ[E] B × (ι ⊕ ι) × (ι ⊕ ι) → E :=
  .pi fun p => entryLinearMap E E p.2.1 p.2.2 ∘ₗ C.hatLift p.1 ∘ₗ C.comp p.1 ∘ₗ
    ∑ β : B, C.theta β ∘ₗ LinearMap.funLeft E E fun j => ⟨β, j⟩

theorem passL_apply (w : (Σ α : B, κ α) → E) (p : B × (ι ⊕ ι) × (ι ⊕ ι)) :
    C.passL B w p = C.hatLift p.1 (C.comp p.1 (∑ β : B, C.theta β fun j => w ⟨β, j⟩)) p.2.1 p.2.2 := by
  simp only [passL, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.sum_apply]; rfl

/-- The lattices and maps for the `α ∈ ℬ`. -/
@[expose] def restrict : Filtered E ι B fun α => κ α :=
  ⟨C.symm, fun α => C.L α, fun α => C.lift α, fun α => C.theta α, fun α => C.compMat α, fun α => C.ε α, fun α => C.Z α⟩

/-- What Lemma D.3 bounds besides the functionals, at `α`: the center `c_α / 2`, and the partial sums up to `α` of the
sums that define `F` and `F_e`. -/
@[expose] noncomputable def record [LinearOrder 𝒜] (F : Matrix ι ι E) (χ : ∀ α, κ α → E) (α : 𝒜) :
    (κ α → E) × Matrix ι ι E × Matrix ι ι E :=
  ((2⁻¹ : E) • C.center B F χ α, C.rounded {β ∈ B | β ≤ α} χ,
    ∑ β ∈ B with β ≤ α, C.lift β ((2 : E) • χ β - C.center B F χ β))

/-- A family on `B`, extended by zero. -/
@[expose] def extend [LinearOrder 𝒜] (w : ∀ α : B, κ α → E) (α : 𝒜) : κ α → E := if h : α ∈ B then w ⟨α, h⟩ else 0

/-- Proof of D.3: by condition (ii) of Definition 19.4 the component of `ϑ_β(u)` at `β` is `2u`, and its components at
the `α < β` are zero. -/
structure Triangular [LinearOrder 𝒜] : Prop where
  lift_inj : ∀ α, Function.Injective (C.lift α)
  diag : ∀ β u, C.comp β (C.theta β u) = (2 : E) • u
  zero : ∀ α β u, α < β → C.comp α (C.theta β u) = 0

variable [LinearOrder 𝒜] {C B} {M : HermitianLattice E ι} {F : Matrix ι ι E}

theorem Valid.triangular [CharZero E] [Fintype 𝒜] (h : C.Valid M) : C.Triangular :=
  ⟨h.lift_inj, h.comp_theta, fun α β u hlt => (mem_on.1 (h.theta_mem β u)).2 α hlt.not_ge⟩

theorem Triangular.restrict (h : C.Triangular) : (C.restrict B).Triangular :=
  ⟨fun α => h.lift_inj α, fun β => h.diag β, fun α β => h.zero α β⟩

omit [LinearOrder 𝒜] in
theorem sum_filter_subtype {V : Type} [AddCommMonoid V] (f : 𝒜 → V) (p : 𝒜 → Prop) [DecidablePred p] :
    ∑ β ∈ B with p β, f β = ∑ β : B with p β.1, f β := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_coe_sort]

/-- The centers for the data of `ℬ`, where the functionals with indices in `p` are read. -/
theorem center_restrict (p : 𝒜 → Prop) [DecidablePred p] (χ : ∀ α, κ α → E) (α : B) :
    (C.restrict B).center {β | p β.1} F (fun β => χ β) α = C.center (B.filter p) F χ α := by
  rw [center, center, Finset.filter_filter, Finset.filter_filter, sum_filter_subtype (B := B)]
  rfl

/-- The record depends on the data of `ℬ` only. -/
theorem record_restrict (χ : ∀ α, κ α → E) (α : B) :
    (C.restrict B).record .univ F (fun β => χ β) α = C.record B F χ α := by
  have center (β : B) : (C.restrict B).center .univ F (fun β => χ β) β = C.center B F χ β := by
    simpa using center_restrict (C := C) (F := F) (fun _ => True) χ β
  simp only [record, rounded, center, sum_filter_subtype (B := B)]
  rfl

/-- The record at `β` reads the functionals up to `β` only. -/
theorem record_update [CharZero E] [Fintype 𝒜] {α β : 𝒜} (lt : β < α) (χ : ∀ α, κ α → E) (x : κ α → E) :
    C.record B F (Function.update χ α x) β = C.record B F χ β := by
  have center γ (le : γ ≤ β) : C.center B F (Function.update χ α x) γ = C.center B F χ γ :=
    center_congr fun γ' hγ => Function.update_of_ne (hγ.trans (le.trans_lt lt)).ne ..
  have kept γ (mem : γ ∈ B.filter (· ≤ β)) : Function.update χ α x γ = χ γ :=
    Function.update_of_ne ((Finset.mem_filter.1 mem).2.trans_lt lt).ne ..
  refine Prod.ext (congrArg ((2⁻¹ : E) • ·) (center β le_rfl)) (Prod.ext (Finset.sum_congr rfl fun γ mem => ?_)
    (Finset.sum_congr rfl fun γ mem => ?_))
  · rw [kept γ mem]
  · rw [kept γ mem, center γ (Finset.mem_filter.1 mem).2]

/-- The sums of the terms of `F` and of `F_e` over an initial segment of `ℬ` are partial sums of Lemma D.3. -/
theorem sum_prefix {u v : List 𝒜} {α : 𝒜} {χ : ∀ α, κ α → E} (e : B.sort (· ≤ ·) = u ++ α :: v) :
    (C.rounded {β ∈ B | β ∈ u ++ [α]} χ, ∑ β ∈ B with β ∈ u ++ [α], C.lift β ((2 : E) • χ β - C.center B F χ β)) =
      ((C.restrict B).record .univ F (fun β => χ β) ⟨α, (mem_prefix B e).1⟩).2 := by
  have segment : B.filter (· ∈ u ++ [α]) = B.filter (· ≤ α) := by
    have := (mem_prefix B e).2
    grind
  rw [segment, record_restrict]
  rfl

variable (h : C.Triangular)
include h

private theorem comp_sum (χ : ∀ α : B, κ α → E) (α : B) : C.comp α (∑ β : B, C.theta β (χ β)) =
    (2 : E) • χ α + C.comp α (∑ β : B with β < α, C.theta β (χ β)) := by
  rw [← Finset.sum_filter_not_add_sum_filter _ (· < α), map_add, map_sum, ← h.diag]
  congr 1
  exact Finset.sum_eq_single_of_mem α (by simp) fun β hβ hne =>
    h.zero _ _ _ (lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hβ).2) hne.symm :)

/-- Proof of D.3, first consequence: `L` is block triangular, with the injective maps `u ↦ 2 hat(ι_α(u))` on its
diagonal; so it is injective. -/
theorem Triangular.passL_injective [CharZero E] : Function.Injective (C.passL B) := by
  refine (injective_iff_map_eq_zero _).2 fun w e => ?_
  suffices ∀ α : B, (fun j => w ⟨α, j⟩) = 0 from funext fun q => congrFun (this q.1) q.2
  intro α
  induction α using WellFoundedLT.induction with | ind α ih =>
  have diag : C.hatLift α ((2 : E) • fun j => w ⟨α, j⟩) = 0 := Matrix.ext fun i j => by
    have := congrFun e (α, i, j)
    rwa [passL_apply, comp_sum h, Finset.sum_eq_zero fun β hβ => by rw [ih β (Finset.mem_filter.1 hβ).2, map_zero],
      map_zero, add_zero] at this
  have inj : Function.Injective (C.hatLift α) := fun _ _ e => h.lift_inj α (fromBlocks_inj.1 e).2.1
  exact (smul_eq_zero.1 (inj (diag.trans (map_zero _).symm))).resolve_left two_ne_zero

/-- Proof of D.3, second consequence: `2 χ_α - c_α = [F' - F*]_α`. -/
theorem Triangular.two_smul_sub_center (χ : ∀ α, κ α → E) (α : B) :
    (2 : E) • χ α - C.center B F χ α = C.comp α (C.rounded B χ - F) := by
  rw [center, rounded, map_sub, map_sub, ← Finset.sum_coe_sort B, comp_sum h (fun β => χ β), sum_filter_subtype]
  abel

/-- Proof of D.3: the components of `L((χ_α))` are `hat(ι_α([F*]_α)) + B_α` with `B_α = hat(ι_α(2 χ_α - c_α))`. -/
theorem Triangular.passL_chi (χ : ∀ α, κ α → E) (p : B × (ι ⊕ ι) × (ι ⊕ ι)) : C.passL B (fun q => χ q.1 q.2) p =
    (C.hatLift p.1 (C.comp p.1 F) + C.hatLift p.1 ((2 : E) • χ p.1 - C.center B F χ p.1)) p.2.1 p.2.2 := by
  rw [passL_apply, h.two_smul_sub_center, ← map_add, ← map_add, add_sub_cancel, rounded, ← Finset.sum_coe_sort B]

end Filtered

/-! ## Heights -/

section Heights
variable {k m m' n : ℕ} {ι ι' 𝒜 : Type} {κ : 𝒜 → Type} [∀ α, DecidableEq (κ α)] {S : EN k → Prop}

/-- The entries of the matrices `L_α(e_j)` have height `m`. -/
@[expose] def HtMaps (m : ℕ) (L : ∀ α, (κ α → EN k) →ₗ[EN k] Matrix ι ι' (EN k)) : Prop :=
  HtOn m fun x => ∃ α j a b, x = L α (Pi.single j 1) a b

variable [∀ α, Fintype (κ α)] {L : ∀ α, (κ α → EN k) →ₗ[EN k] Matrix ι ι' (EN k)}

theorem HtMaps.apply (h : HtMaps m L) (hS : HtOn m' S) (card : ∀ α, Fintype.card (κ α) ≤ 2 ^ n) :
    HtOn (n + (m' + m)) fun x => ∃ α w a b, (∀ j, S (w j)) ∧ x = L α w a b := by
  refine ((hS.mul h).sum n).mono ?_
  rintro _ ⟨α, w, a, b, hw, rfl⟩
  refine ⟨Finset.univ.toList.map fun j => w j * L α (Pi.single j 1) a b, by simpa using card α,
    List.forall_mem_map.2 fun j _ => ⟨_, _, hw j, ⟨α, j, a, b, rfl⟩, rfl⟩, ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp [Matrix.sum_apply]

theorem HtMaps.sum [Fintype 𝒜] (h : HtMaps m L) (hS : HtOn m' S) (card : ∀ α, Fintype.card (κ α) ≤ 2 ^ n) :
    HtOn (Fintype.card 𝒜 + (n + (m' + m))) fun x =>
      ∃ (B : Finset 𝒜) (w : ∀ α, κ α → EN k) (a : ι) (b : ι'), (∀ α j, S (w α j)) ∧ x = (∑ α ∈ B, L α (w α)) a b := by
  refine ((h.apply hS card).sum _).mono ?_
  rintro _ ⟨B, w, a, b, hw, rfl⟩
  exact ⟨B.toList.map fun α => L α (w α) a b, by simpa using B.card_le_univ.trans Nat.lt_two_pow_self.le,
    List.forall_mem_map.2 fun α _ => ⟨α, _, a, b, hw α, rfl⟩, by simp [Matrix.sum_apply]⟩

variable [Enumeration ι] [Enc ι] [Enumeration ι'] [Enc ι'] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)]

section
omit [∀ α, Fintype (κ α)]

omit [∀ α, DecidableEq (κ α)] in
theorem HtOn.family [Fintype 𝒜] [Enumeration 𝒜] [Enc 𝒜] (χ : ∀ α, κ α → EN k) :
    HtOn (leafCount χ) fun x => ∃ α j, x = χ α j :=
  (HtOn.iUnion fun α => HtOn.values (χ α)).of_le (finsetSum_leafCount_le χ)

theorem HtMaps.single {α : 𝒜} (f : (κ α → EN k) →ₗ[EN k] Matrix ι ι' (EN k)) : HtMaps (leafCount f) fun _ : Unit => f :=
  ((HtOn.entries (Enumeration.list.map fun j => f (Pi.single j 1))).of_le (leafCount_values_le _)).mono
    fun _ ⟨_, j, e⟩ => ⟨_, List.mem_map_of_mem (Enumeration.complete j), e⟩

theorem HtMaps.of_leafCount [Fintype 𝒜] [Enumeration 𝒜] [Enc 𝒜] (L : ∀ α, (κ α → EN k) →ₗ[EN k] Matrix ι ι' (EN k)) :
    HtMaps (leafCount L) L :=
  ((HtOn.iUnion fun α => HtMaps.single (L α)).of_le (finsetSum_leafCount_le L)).mono fun _ ⟨α, e⟩ => ⟨α, (), e⟩

end

end Heights

namespace Filtered
variable {k l t p f n : ℕ} {ι 𝒜 : Type} {κ : 𝒜 → Type} [∀ α, Fintype (κ α)]
  {C : Filtered (EN k) ι 𝒜 κ} {S : EN k → Prop}

/-- The matrices of the maps `F ↦ [F]_α` have height `p`. -/
@[expose] def HtComp (C : Filtered (EN k) ι 𝒜 κ) (p : ℕ) : Prop := HtOn p fun x => ∃ α q j, x = C.compMat α q j

theorem htComp [Enumeration ι] [Enc ι] [Fintype 𝒜] [Enumeration 𝒜] [Enc 𝒜] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] :
    C.HtComp (leafCount C.compMat) :=
  (HtOn.iUnion fun α => Ht.of_leafCount (C.compMat α)).of_le (finsetSum_leafCount_le C.compMat)

theorem HtComp.comp [Fintype ι] (h : C.HtComp p) (hS : HtOn f S) :
    HtOn (p + f + Fintype.card (ι × ι)) fun x => ∃ α F j, (∀ a b, S (F a b)) ∧ x = C.comp α F j :=
  (HtOn.dot h hS Nat.lt_two_pow_self.le).mono fun _ ⟨α, F, j, hF, e⟩ =>
    ⟨fun q => C.compMat α q j, F.uncurry, fun q => ⟨α, q, j, rfl⟩, fun q => hF q.1 q.2, e.trans (dotProduct_comm ..)⟩

variable [∀ α, DecidableEq (κ α)]

theorem htMaps_hatLift (h : HtMaps l C.lift) : HtMaps l C.hatLift := by
  refine h.or_one_or_zero.mono ?_
  rintro _ ⟨α, j, a | a, b | b, rfl⟩
  exacts [⟨_, ⟨α, j, a, b, rfl⟩, .inr (.inr rfl)⟩, ⟨_, ⟨α, j, a, b, rfl⟩, .inl rfl⟩,
    ⟨_, ⟨α, j, b, a, rfl⟩, .inl rfl⟩, ⟨_, ⟨α, j, a, b, rfl⟩, .inr (.inr rfl)⟩]

variable [Fintype ι] (lift : HtMaps l C.lift) (comp : C.HtComp p) (card : ∀ α, Fintype.card (κ α) ≤ 2 ^ n)
include lift comp card

/-- The height of the forms `hat(ι_α([F]_α))`. -/
theorem htOn_hatLift_comp (hS : HtOn f S) : HtOn (n + (p + f + Fintype.card (ι × ι) + l))
    fun x => ∃ α F a b, (∀ a b, S (F a b)) ∧ x = C.hatLift α (C.comp α F) a b :=
  ((htMaps_hatLift lift).apply (comp.comp hS) card).mono fun _ ⟨α, F, a, b, hF, e⟩ =>
    ⟨α, _, a, b, fun j => ⟨α, F, j, hF, rfl⟩, e⟩

omit lift in
/-- The height of the centers `c_α`. -/
theorem htOn_center [Fintype 𝒜] [LinearOrder 𝒜] (theta : HtMaps t C.theta) {F : Matrix ι ι (EN k)} (hF : Ht f F)
    {χ : ∀ α, κ α → EN k} (hχ : HtOn l fun x => ∃ α j, x = χ α j) (B : Finset 𝒜) :
    HtOn (p + (f + (Fintype.card 𝒜 + (n + (l + t))) + 1) + Fintype.card (ι × ι)) fun x =>
      ∃ α j, x = C.center B F χ α j :=
  (comp.comp (HtOn.sub hF (theta.sum hχ card))).mono fun _ ⟨α, j, e⟩ =>
    ⟨α, _, j, fun a b => ⟨_, _, ⟨a, b, rfl⟩, ⟨_, χ, a, b, fun α j => ⟨α, j, rfl⟩, rfl⟩, rfl⟩, e⟩

/-- The height of the matrix of the map `L` in the proof of Lemma D.3. -/
theorem ht_passL [Fintype 𝒜] (theta : HtMaps t C.theta) (B : Finset 𝒜) [DecidableEq (Σ α : B, κ α)] :
    Ht (n + (p + (Fintype.card 𝒜 + (n + t)) + Fintype.card (ι × ι) + l)) (LinearMap.toMatrix' (C.passL B)) := by
  have terms := theta.apply (HtOn.one.or_one_or_zero) card
  rw [zero_add] at terms
  refine (htOn_hatLift_comp lift comp card (terms.sum (Fintype.card 𝒜))).ht fun q j =>
    ⟨q.1, _, q.2.1, q.2.2, fun a b => ?_, by rw [LinearMap.toMatrix'_apply, passL_apply]⟩
  refine ⟨Finset.univ.toList.map fun β : B => C.theta β (fun i => if (⟨β, i⟩ : Σ α : B, κ α) = j then 1 else 0) a b,
    ?_, List.forall_mem_map.2 fun β _ => ⟨β, _, a, b, fun i => ⟨1, rfl, ?_⟩, rfl⟩,
    by simp [Matrix.sum_apply, Pi.single_apply]⟩
  · simpa using (B.card_le_univ).trans Nat.lt_two_pow_self.le
  · split <;> simp

end Filtered

variable {k : ℕ} {ι 𝒜 : Type} [Fintype ι] [LinearOrder 𝒜] {κ : 𝒜 → Type} [∀ α, Fintype (κ α)]
  {C : Filtered (EN k) ι 𝒜 κ} {T F : Matrix ι ι (EN k)} {ρ : 𝒜 → ℚ} {B : Finset 𝒜}
  {u v : List 𝒜} {χ : ∀ α, κ α → EN k} {a b : ℝ}

open scoped MatrixOrder in
/-- Proof of D.3: `|B_α| ≤ 2 ϱ_α |T|`, by the test `±B_α ≤ 2 ϱ_α (T ⊕ T)`. -/
theorem Filtered.Passed.placeLe (h : C.Passed T B ρ F χ) {t : ℝ} (ht : 0 ≤ t)
    (hT : PlaceLe (Function.uncurry T) t) {α : 𝒜} (hα : α ∈ B) :
    PlaceLe (Function.uncurry (C.hatLift α ((2 : EN k) • χ α - C.center B F χ α))) (2 * |(ρ α : ℝ)| * t) := by
  have h₁ : PlaceLe (Function.uncurry ((ρ α : EN k) • fromBlocks T 0 0 T)) (|(ρ α : ℝ)| * t) := by
    rintro v ⟨i | i, j | j⟩ <;> simp only [Function.uncurry, Matrix.smul_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, smul_eq_mul, map_mul, map_ratCast, abs_mul, map_zero,
      abs_zero]
    all_goals gcongr
    exacts [hT v (i, j), hT v (i, j)]
  have h₂ : C.hatLift α ((2 : EN k) • χ α - C.center B F χ α) =
      (2 : EN k) • C.hatLift α (χ α - (2⁻¹ : EN k) • C.center B F χ α) := by
    rw [← map_smul, smul_sub, smul_inv_smul₀ two_ne_zero]
  refine mul_assoc (2 : ℝ) .. ▸ placeLe_of_abs_le h₁ zero_le_two fun v => ?_
  rw [h₂, Matrix.map_smul_ringHom, map_ofNat, ← smul_neg, ← Matrix.map_neg _ (map_neg v)]
  exact ⟨smul_le_smul_of_nonneg_left ((h α hα).le.1 v) zero_le_two,
    smul_le_smul_of_nonneg_left ((h α hα).le.2 v) zero_le_two⟩

/-- Proof of D.3: the number `Y = b + 2 a t` bounds the components of `L((χ_α))`. -/
theorem Filtered.Passed.placeLe_passL (h : C.Passed T B ρ F χ) (tri : C.Triangular) {t : ℝ} (ht : 0 ≤ t)
    (hT : PlaceLe (Function.uncurry T) t) (hρ : ∀ α, |(ρ α : ℝ)| ≤ a)
    (hF : PlaceLe (fun p : 𝒜 × (ι ⊕ ι) × (ι ⊕ ι) => C.hatLift p.1 (C.comp p.1 F) p.2.1 p.2.2) b) :
    PlaceLe (C.passL B fun q => χ q.1 q.2) (b + 2 * a * t) := fun z p => by
  rw [tri.passL_chi (F := F), Matrix.add_apply, map_add]
  exact (abs_add_le ..).trans (add_le_add (hF z (p.1, p.2))
    ((h.placeLe ht hT p.1.2 z p.2).trans (by gcongr; exact hρ _)))

/-- The functionals that have been computed have passed their tests, in the set of their indices. -/
theorem Filtered.Inv.passed (h : C.Inv T ρ B F u χ) (e : B.sort (· ≤ ·) = u ++ v) :
    (C.restrict B).Passed T {α | α.1 ∈ u} (fun α => ρ α) F fun α => χ α := fun α hα => by
  have hα := (Finset.mem_filter.1 hα).2
  have : C.center (B.filter (· ∈ u)) F χ α = C.center B F χ α := by
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hα
    have := (Filtered.mem_prefix B (v := t ++ v) (by simpa using e)).2
    rw [Filtered.center, Filtered.center, Finset.filter_filter, Finset.filter_congr fun β hβ =>
      and_iff_right_of_imp fun hlt => List.mem_append_left _ ((this β).2 ⟨hβ, hlt⟩)]
  rw [Filtered.center_restrict (· ∈ u), this]
  exact h.1 α hα

end QL
