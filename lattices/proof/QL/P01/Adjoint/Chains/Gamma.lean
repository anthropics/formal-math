/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Adjoint.Chains.Chain
public import QL.P01.Stab.Conversion.Components
import QL.P01.Pair.Class
public import QL.P01.Adjoint.Chains.Ring

/-! # The groups `Γ(𝔮)` (Definition 35.2, Proposition 35.3)

The ring `𝔯̄ = 𝔯/2^κ 𝔯` acts faithfully on `L/2^κ N` (`IsPair.faithful`) and is identified with its image in the
ring of endomorphisms of this group. -/

public section

namespace QL.Pair

open Matrix Adjoint
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {S : Matrix ι ι ℚ} {L N M : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι} {q a a' : Submodule ℤ (Matrix ι ι ℚ)}
  {X Y : Matrix ι ι ℚ} {κ f : ℕ}

private theorem one_mem_nn : 1 ∈ nn L L := fun _ hy => by rwa [one_mulVec]

omit [DecidableEq ι] in
/-- PAPER. Definition 35.2, third item: `X̄` acts on classes as `X` does on their members. -/
theorem induce_mk (hL : X ∈ nn L L) (hM : X ∈ nn M M) (y : L) :
    induce L M X (Submodule.Quotient.mk y) = Submodule.Quotient.mk ⟨X *ᵥ y, hL y y.2⟩ := by
  rw [induce, dite_eq_left ⟨hL, hM⟩]; rfl

omit [DecidableEq ι] in
@[simp] theorem induce_zero : induce L M 0 = 0 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y => (induce_mk (zero_mem _) (zero_mem _) y).trans ?_)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (zero_mulVec _))

@[simp] theorem induce_one : induce L M 1 = 1 := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y => (induce_mk one_mem_nn one_mem_nn y).trans ?_)
  exact congrArg Submodule.Quotient.mk (Subtype.ext (one_mulVec _))

section
omit [DecidableEq ι]

theorem induce_add (hL : X ∈ nn L L) (hM : X ∈ nn M M) (hL' : Y ∈ nn L L) (hM' : Y ∈ nn M M) :
    induce L M (X + Y) = induce L M X + induce L M Y := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y => (induce_mk (add_mem hL hL') (add_mem hM hM') y).trans ?_)
  exact (congrArg Submodule.Quotient.mk (Subtype.ext (add_mulVec ..))).trans
    (congrArg₂ (· + ·) (induce_mk hL hM y) (induce_mk hL' hM' y)).symm

theorem induce_mul (hL : X ∈ nn L L) (hM : X ∈ nn M M) (hL' : Y ∈ nn L L) (hM' : Y ∈ nn M M) :
    induce L M (X * Y) = induce L M X * induce L M Y := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun y =>
    (induce_mk (mul_mem_nn hL hL') (mul_mem_nn hM hM') y).trans ?_)
  exact (congrArg Submodule.Quotient.mk (Subtype.ext (mulVec_mulVec ..).symm)).trans
    ((congrArg _ (induce_mk hL' hM' y)).trans (induce_mk hL hM _)).symm

theorem induce_eq_zero (hL : X ∈ nn L L) (hM : X ∈ nn M M) : induce L M X = 0 ↔ X ∈ nn L M :=
  ⟨fun e y hy =>
    (Submodule.Quotient.mk_eq_zero (M.submoduleOf L)).1 ((induce_mk hL hM ⟨y, hy⟩).symm.trans (by rw [e]; rfl)),
    fun e => Submodule.linearMap_qext _ (LinearMap.ext fun y =>
      (induce_mk hL hM y).trans ((Submodule.Quotient.mk_eq_zero _).2 (e y y.2)))⟩

private theorem bar_mono (le : a' ≤ a) : bar L M a' ≤ bar L M a := Submodule.span_mono (Set.image_mono le)

end

/-! ## Proposition 35.3 (a) -/

/-- PAPER. Proposition 35.3 (a). The last part says that `𝔯̄` acts faithfully. -/
theorem IsPair.faithful (hP : IsPair S N L) (_ : 2 ≤ κ) :
    (1 ≤ Module.finrank ℤ (rr L N Ω) ∧ Module.finrank ℤ (rr L N Ω) ≤ Fintype.card ι ^ 2) ∧
    (∀ c : ℤ, 1 ≤ c → rr L N Ω ⊓ c • nn L N = c • rr L N Ω) ∧
    (∀ X ∈ nn L N, X ∈ nn ((2 : ℤ) ^ κ • N) ((2 : ℤ) ^ κ • N) ∧
      (induce L ((2 : ℤ) ^ κ • N) X = 0 ↔ X ∈ (2 : ℤ) ^ κ • nn L N)) ∧
    ∀ X ∈ rr L N Ω, induce L ((2 : ℤ) ^ κ • N) X = 0 ↔ X ∈ (2 : ℤ) ^ κ • rr L N Ω := by
  have maps {X} (hX : X ∈ nn L N) : X ∈ nn ((2 : ℤ) ^ κ • N) ((2 : ℤ) ^ κ • N) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (mulVec_smul X ((2 : ℤ) ^ κ) y).symm ▸ Submodule.smul_mem_pointwise_smul _ _ N (hX y (hP.le hy))
  have zero {X} (hX : X ∈ nn L N) : induce L ((2 : ℤ) ^ κ • N) X = 0 ↔ X ∈ (2 : ℤ) ^ κ • nn L N := by
    rw [induce_eq_zero (nn_mono le_rfl hP.le hX) (maps hX), smul_nn (by positivity)]
  refine ⟨hP.finrank_rr, fun _ => rr_inf_smul, fun _ hX => ⟨maps hX, zero hX⟩, fun X hX => ?_⟩
  rw [zero hX.1, ← rr_inf_smul (one_le_pow₀ one_le_two), Submodule.mem_inf, and_iff_right hX]

/-! ## The group `Γ(𝔮)` for a subgroup `𝔮` that satisfies (31.2) -/

/-- A pair, a subgroup `𝔮` of `𝔯` with (31.2), and `κ ≥ 2`. -/
structure Setup (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (q : Submodule ℤ (Matrix ι ι ℚ))
    (κ : ℕ) : Prop where
  pair : IsPair S N L
  nil : ∃ f, IsNil (rr L N Ω) q f
  two_le : 2 ≤ κ

namespace Setup

variable (h : Setup S L N Ω q κ)
include h

local notation "M" => (2 : ℤ) ^ κ • N

theorem le : q ≤ rr L N Ω := h.nil.elim fun _ h => h.le

theorem mul_le : q * q ≤ q := h.nil.elim fun _ h => h.mul_le

theorem mem_L (hX : X ∈ q) : X ∈ nn L L := nn_mono le_rfl h.pair.le (h.le hX).1

private theorem mem_M (hX : X ∈ q) : X ∈ nn (M) (M) := ((h.pair.faithful (Ω := Ω) h.two_le).2.2.1 X (h.le hX).1).1

private theorem faithful (hX : X ∈ q) : induce L M X = 0 ↔ X ∈ (2 : ℤ) ^ κ • rr L N Ω :=
  (h.pair.faithful h.two_le).2.2.2 X (h.le hX)

private theorem ind_add (hX : X ∈ q) (hY : Y ∈ q) : induce L M (X + Y) = induce L M X + induce L M Y :=
  induce_add (h.mem_L hX) (h.mem_M hX) (h.mem_L hY) (h.mem_M hY)

private theorem ind_mul (hX : X ∈ q) (hY : Y ∈ q) : induce L M (X * Y) = induce L M X * induce L M Y :=
  induce_mul (h.mem_L hX) (h.mem_M hX) (h.mem_L hY) (h.mem_M hY)

private noncomputable def ind (ha : a ≤ q) : a →+ Module.End ℤ (Cls L M) :=
  .mk' (fun X => induce L M X) fun X Y => h.ind_add (ha X.2) (ha Y.2)

private theorem ind_sub (hX : X ∈ q) (hY : Y ∈ q) : induce L M (X - Y) = induce L M X - induce L M Y :=
  (h.ind le_rfl).map_sub ⟨X, hX⟩ ⟨Y, hY⟩

private theorem ind_smul (hX : X ∈ q) (c : ℤ) : induce L M (c • X) = c • induce L M X :=
  (h.ind le_rfl).map_zsmul c ⟨X, hX⟩

private theorem self : IsIdeal q q := ⟨le_rfl, sup_le h.mul_le h.mul_le⟩

private theorem isIdeal_smul : IsIdeal q ((2 : ℤ) ^ κ • rr L N Ω) := by
  obtain ⟨f, hf⟩ := h.nil
  exact ⟨(pow_smul_anti (one_le_two.trans h.two_le)).trans ((pow_one (2 : ℤ)).symm ▸ hf.two_le),
    mul_smul_le (rr_mul_rr (Ω := Ω) h.pair.le :) h.le _⟩

private theorem bar_smul : bar L M ((2 : ℤ) ^ κ • rr L N Ω) = ⊥ :=
  Submodule.span_eq_bot.2 <| Set.forall_mem_image.2 fun _ hX => (h.faithful (h.isIdeal_smul.le hX)).2 hX

theorem latM : (M).IsLattice ℚ :=
  have := h.pair.latN
  isLattice_zsmul (by positivity)

private theorem finite_End : Finite (Module.End ℤ (Cls L M)) := by
  have := h.pair.latL
  have := h.latM
  have : Finite (Cls L M) := isLevel_quot.finite
  exact .of_injective _ DFunLike.coe_injective

theorem mem_bar (ha : a ≤ q) {u} : u ∈ bar L M a ↔ ∃ X ∈ a, induce L M X = u := by
  refine ⟨fun hu => ?_, fun hu => Submodule.subset_span hu⟩
  obtain ⟨X, e⟩ := (Submodule.span_le (p := LinearMap.range (h.ind ha).toIntLinearMap)).2
    (Set.image_subset_iff.2 fun X hX => ⟨⟨X, hX⟩, rfl⟩) hu
  exact ⟨X, X.2, e⟩

private theorem bar_mul_le {a'' : Submodule ℤ (Matrix ι ι ℚ)} (ha : a ≤ q) (ha' : a' ≤ q) (hm : a * a' ≤ a'') :
    bar L M a * bar L M a' ≤ bar L M a'' := by
  refine Submodule.mul_le.2 fun u hu v hv => ?_
  obtain ⟨X, hX, rfl⟩ := (h.mem_bar ha).1 hu
  obtain ⟨Y, hY, rfl⟩ := (h.mem_bar ha').1 hv
  exact Submodule.subset_span ⟨_, hm (Submodule.mul_mem_mul hX hY), h.ind_mul (ha hX) (ha' hY)⟩

/-- Proof of 35.3 (b): Lemma 35.1 applies to `𝔮̄`, … -/
theorem nilRing : NilRing (bar L M q) := by
  obtain ⟨f, hf⟩ := h.nil
  have hκ : 1 ≤ κ := one_le_two.trans h.two_le
  refine ⟨h.bar_mul_le le_rfl le_rfl h.mul_le, f * κ, Nat.mul_pos hf.one_le hκ, le_bot_iff.1 ?_⟩
  have power (n : ℕ) : bar L M q ^ (n + 1) ≤ bar L M (q ^ (n + 1)) := by
    induction n with
    | zero => exact (pow_one (bar L M q)).le.trans (bar_mono (pow_one q).ge)
    | succ n ih =>
      rw [pow_succ, pow_succ q]
      exact (mul_le_mul_left ih _).trans (h.bar_mul_le (pow_succ_le h.mul_le n) le_rfl le_rfl)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.mul_pos hf.one_le hκ).ne'
  have := hf.pow_mul_le (rr_mul_rr h.pair.le) hκ
  rw [hn] at this ⊢
  exact (power n).trans ((bar_mono this).trans h.bar_smul.le)

theorem isIdeal (ha : IsIdeal q a) : IsIdeal (bar L M q) (bar L M a) := by
  exact ⟨bar_mono ha.le, sup_le (h.bar_mul_le le_rfl ha.le (le_sup_left.trans ha.mul_le))
    (h.bar_mul_le ha.le le_rfl (le_sup_right.trans ha.mul_le))⟩

theorem Gam_eq (ha : IsIdeal q a) : Gam L M a = adjoint _ ((h.isIdeal ha).nilRing h.nilRing) := by
  exact Subgroup.closure_eq (adjoint _ ((h.isIdeal ha).nilRing h.nilRing))

/-- `Γ(𝔞)` is the set `1 + 𝔞̄`. -/
theorem mem_Gam (ha : IsIdeal q a) {g} : g ∈ Gam L M a ↔ ∃ X ∈ a, g.1 = 1 + induce L M X := by
  rw [h.Gam_eq ha, mem_adjoint, h.mem_bar ha.le]
  exact exists_congr fun _ => and_congr_right fun _ => by rw [eq_comm, sub_eq_iff_eq_add']

theorem val_of (hX : X ∈ q) : ((Gam.of L M q X).1 : Module.End ℤ (Cls L M)) = 1 + induce L M X := by
  have : ∃ g : Gam L M q, (g.1 : Module.End ℤ (Cls L M)) = 1 + induce L M X :=
    ⟨⟨_, (h.mem_Gam h.self).2 ⟨X, hX, h.nilRing.val_onePlus ⟨_, Submodule.subset_span ⟨X, hX, rfl⟩⟩⟩⟩, rfl⟩
  rw [Gam.of, dite_eq_left this]
  exact this.choose_spec

theorem of_smul_mk (hX : X ∈ q) (y y' : L) (e : y'.1 = y + X *ᵥ y) :
    Gam.of L M q X • (Submodule.Quotient.mk y : Cls L M) = Submodule.Quotient.mk y' := by
  change ((Gam.of L M q X).1 : Module.End ℤ (Cls L M)) _ = _
  rw [h.val_of hX, LinearMap.add_apply, induce_mk (h.mem_L hX) (h.mem_M hX)]
  exact congrArg Submodule.Quotient.mk (Subtype.ext e.symm)

theorem exists_of (g : Gam L M q) : ∃ X ∈ q, Gam.of L M q X = g := by
  obtain ⟨X, hX, e⟩ := (h.mem_Gam h.self).1 g.2
  exact ⟨X, hX, Subtype.ext (Units.ext ((h.val_of hX).trans e.symm))⟩

theorem of_zero : Gam.of L M q 0 = 1 := by
  exact Subtype.ext (Units.ext (by simp [h.val_of q.zero_mem]))

theorem of_mul_of (hX : X ∈ q) (hY : Y ∈ q) : Gam.of L M q X * Gam.of L M q Y = Gam.of L M q (X + Y + X * Y) := by
  have hXY := h.self.mul_mem_left hX hY
  refine Subtype.ext (Units.ext ?_)
  rw [Subgroup.coe_mul, Units.val_mul, h.val_of hX, h.val_of hY, h.val_of (add_mem (add_mem hX hY) hXY),
    h.ind_add (add_mem hX hY) hXY, h.ind_add hX hY, h.ind_mul hX hY]
  noncomm_ring

theorem of_eq_iff (hX : X ∈ q) (hY : Y ∈ q) :
    Gam.of L M q X = Gam.of L M q Y ↔ X - Y ∈ (2 : ℤ) ^ κ • rr L N Ω := by
  rw [← h.faithful (sub_mem hX hY), h.ind_sub hX hY, sub_eq_zero, Subtype.ext_iff,
    Units.ext_iff, h.val_of hX, h.val_of hY, add_right_inj]

/-- The inverse of `1 + X` is `∑ i < c, (-X)^i`, for every `c ≥ (r + 1) κ`. -/
theorem inv_of (hX : X ∈ q) {c : ℕ} (hc : (Fintype.card ι + 1) * κ ≤ c) :
    (∑ i ∈ Finset.range c, (-X) ^ i - 1 ∈ q) ∧
      (Gam.of L M q X)⁻¹ = Gam.of L M q (∑ i ∈ Finset.range c, (-X) ^ i - 1) := by
  have hκ : 1 ≤ κ := one_le_two.trans h.two_le
  obtain ⟨f, hf⟩ := h.nil
  have h0 : (-X) ^ c ∈ (2 : ℤ) ^ κ • rr L N Ω := by
    induction c, hc using Nat.le_induction with
    | base =>
      exact (hf.card_succ h.pair).pow_mul_le (rr_mul_rr h.pair.le) hκ (Submodule.pow_mem_pow q (neg_mem hX) _)
    | succ c _ ih => rw [pow_succ]; exact h.isIdeal_smul.mul_mem_right ih (neg_mem hX)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero ((Nat.mul_pos (Nat.succ_pos _) hκ).trans_le hc).ne'
  have hs : ∑ i ∈ Finset.range (c + 1), (-X) ^ i - 1 ∈ q := geom_sum_sub_one_mem h.mul_le (neg_mem hX) c
  refine ⟨hs, inv_eq_of_mul_eq_one_right ?_⟩
  rw [h.of_mul_of hX hs, ← h.of_zero, h.of_eq_iff (add_mem (add_mem hX hs) (h.self.mul_mem_left hX hs)) q.zero_mem]
  convert neg_mem h0 using 1
  rw [← sub_sub_cancel_left 1 ((-X) ^ (c + 1)), ← mul_neg_geom_sum]
  noncomm_ring

theorem finite : Finite (Gam L M q) := by
  have := h.finite_End
  infer_instance

/-- … whose order is a power of two. -/
theorem isPGroup : IsPGroup 2 (Gam L M q) := by
  have := h.finite_End
  have : IsPGroup 2 (Multiplicative (bar L M q)) := fun u => ⟨κ, by
    obtain ⟨X, hX, e⟩ := (h.mem_bar le_rfl).1 u.toAdd.2
    refine Multiplicative.toAdd.injective (Subtype.ext ?_)
    have := (h.faithful (q.smul_mem _ hX)).2 (Submodule.smul_mem_pointwise_smul _ _ _ (h.le hX))
    rw [h.ind_smul hX, e] at this
    simpa [← natCast_zsmul] using this⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 this
  refine .of_card (n := n) ?_
  rw [h.Gam_eq h.self, card_adjoint]
  exact hn

private noncomputable def adj : Gam L M q →* adjoint _ h.nilRing := Subgroup.inclusion (h.Gam_eq h.self).le

section
variable (ha : IsIdeal q a) (ha' : IsIdeal q a')
include ha

private theorem mem_sub_iff {g} : g ∈ Gam.sub L M q a ↔ h.adj g ∈ (h.isIdeal ha).sub h.nilRing := by
  rw [Gam.sub, Subgroup.mem_subgroupOf, h.Gam_eq ha]; rfl

theorem mem_sub {g} : g ∈ Gam.sub L M q a ↔ ∃ X ∈ a, Gam.of L M q X = g := by
  refine (h.mem_Gam ha).trans (exists_congr fun X => and_congr_right fun hX => ?_)
  rw [← h.val_of (ha.le hX), Subtype.ext_iff, Units.ext_iff, eq_comm]
  rfl

theorem inv_of_mul_of_mem_sub (hX : X ∈ q) (hY : Y ∈ q) :
    (Gam.of L M q X)⁻¹ * Gam.of L M q Y ∈ Gam.sub L M q a ↔ Y - X ∈ a ⊔ (2 : ℤ) ^ κ • rr L N Ω := by
  rw [h.mem_sub_iff ha]
  refine ((h.isIdeal ha).inv_mul_mem_sub h.nilRing (h.adj _) (h.adj _)).trans ?_
  change (Gam.of L M q Y).1.1 - (Gam.of L M q X).1.1 ∈ _ ↔ _
  rw [h.val_of hX, h.val_of hY, add_sub_add_left_eq_sub, ← h.ind_sub hY hX, h.mem_bar ha.le, Submodule.mem_sup]
  refine exists_congr fun Z => and_congr_right fun hZ => ?_
  rw [eq_comm, ← sub_eq_zero, ← h.ind_sub (sub_mem hY hX) (ha.le hZ),
    h.faithful (sub_mem (sub_mem hY hX) (ha.le hZ))]
  exact ⟨fun e => ⟨_, e, add_sub_cancel ..⟩, fun ⟨_, e, e'⟩ => by rwa [← e', add_sub_cancel_left]⟩

theorem of_mem_sub (hX : X ∈ q) : Gam.of L M q X ∈ Gam.sub L M q a ↔ X ∈ a ⊔ (2 : ℤ) ^ κ • rr L N Ω := by
  simpa [h.of_zero] using h.inv_of_mul_of_mem_sub ha q.zero_mem hX

theorem normal_sub : (Gam.sub L M q a).Normal := by
  convert ((h.isIdeal ha).normal_sub h.nilRing).comap h.adj using 1
  exact Subgroup.ext fun _ => h.mem_sub_iff ha

include ha'

/-- By Lemma 35.1 (c). -/
theorem of_add (hm : a * a ≤ a') (hX : X ∈ a) (hY : Y ∈ a) :
    (Gam.of L M q (X + Y))⁻¹ * (Gam.of L M q X * Gam.of L M q Y) ∈ Gam.sub L M q a' := by
  have m {X} (hX : X ∈ a) : induce L M X ∈ bar L M a := Submodule.subset_span ⟨X, hX, rfl⟩
  have e {X} (hX : X ∈ a) {u} (hu : u.1 = induce L M X) : h.adj (Gam.of L M q X) = h.nilRing.onePlus u :=
    Subtype.ext (Units.ext (by rw [NilRing.val_onePlus, hu]; exact h.val_of (ha.le hX)))
  refine (h.mem_sub_iff ha').2 ?_
  rw [map_mul, map_mul, map_inv, e hX (u := ⟨_, bar_mono ha.le (m hX)⟩) rfl,
    e hY (u := ⟨_, bar_mono ha.le (m hY)⟩) rfl,
    e (add_mem hX hY) (u := ⟨_, bar_mono ha.le (m hX)⟩ + ⟨_, bar_mono ha.le (m hY)⟩)
      (h.ind_add (ha.le hX) (ha.le hY)).symm]
  have additive := ((h.isIdeal ha).layer h.nilRing (h.isIdeal ha') (h.bar_mul_le ha.le ha.le hm)).1 ⟨_, m hX⟩ ⟨_, m hY⟩
  exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (additive.trans (QuotientGroup.mk_mul ..).symm))

theorem commutator_mem (hc : q * a ⊔ a * q ≤ a') (g : Gam L M q) {γ} (hγ : γ ∈ Gam.sub L M q a) :
    g * γ * g⁻¹ * γ⁻¹ ∈ Gam.sub L M q a' := by
  rw [h.mem_sub_iff ha] at hγ
  have := (h.isIdeal ha).commutator_mem h.nilRing (h.isIdeal ha') (sup_le
    (h.bar_mul_le le_rfl ha.le (le_sup_left.trans hc)) (h.bar_mul_le ha.le le_rfl (le_sup_right.trans hc))) (h.adj g) hγ
  exact (h.mem_sub_iff ha').2 (by simpa only [map_mul, map_inv] using this)

omit h ha ha' [DecidableEq ι] in
theorem sub_mono (le : a' ≤ a) : Gam.sub L M q a' ≤ Gam.sub L M q a := by
  exact Subgroup.comap_mono (Subgroup.closure_mono fun _ hg => bar_mono le hg)

/-- Coordinates `f` on `𝔞 / 𝔞'` are coordinates `1 + f` on `Γ(𝔞) / Γ(𝔞')`, if `𝔞² ⊆ 𝔞'`. -/
theorem covers (le : a' ≤ a) (sq : a * a ≤ a') {T : Type} [AddCommGroup T] {f : T → Matrix ι ι ℚ} (mem : ∀ u, f u ∈ a)
    (add : ∀ u u', f u + f u' - f (u + u') ∈ a') (onto : ∀ X ∈ a, ∃ u, X - f u ∈ a') :
    Stab.Covers (Gam.sub L M q a) (Gam.sub L M q a') fun u => Gam.of L M q (f u) := by
  have coset {X Y} (hX : X ∈ a) (hY : Y ∈ a) (e : Y - X ∈ a') :
      (Gam.of L M q X)⁻¹ * Gam.of L M q Y ∈ Gam.sub L M q a' :=
    (h.inv_of_mul_of_mem_sub ha' (ha.le hX) (ha.le hY)).2 (Submodule.mem_sup_left e)
  refine ⟨h.normal_sub ha', sub_mono le, fun u => (h.mem_sub ha).2 ⟨_, mem u, rfl⟩, fun u u' => ?_, fun g hg => ?_⟩
  · have sum := coset (mem _) (add_mem (mem u) (mem u')) (add u u')
    simpa [mul_assoc] using mul_mem sum (h.of_add ha ha' sq (mem u) (mem u'))
  · obtain ⟨X, hX, rfl⟩ := (h.mem_sub ha).1 hg
    exact (onto X hX).imp fun u => coset (mem u) hX

private theorem layer (sub : a' ≤ a) (hm : a * a ≤ a') (le : (2 : ℤ) ^ κ • rr L N Ω ≤ a') : have := h.normal_sub ha'
    ∃ e : Multiplicative (a ⧸ a'.submoduleOf a) ≃* Gam.sub L M q a ⧸ (Gam.sub L M q a').subgroupOf (Gam.sub L M q a),
      ∀ X g, g.1 = Gam.of _ _ _ X.1 → e (.ofAdd (Submodule.Quotient.mk X)) = QuotientGroup.mk g := by
  intro _
  have cov := h.covers ha ha' sub hm (f := Subtype.val) Subtype.prop (by simp) fun X hX => ⟨⟨X, hX⟩, by simp⟩
  have ker : (a'.submoduleOf a).toAddSubgroup = (MonoidHom.toAdditiveRight cov.induced).ker :=
    AddSubgroup.ext fun X => .symm <| (QuotientGroup.eq_one_iff (⟨_, cov.mem X⟩ : Gam.sub L M q a)).trans
      ((h.of_mem_sub ha' (ha.le X.2)).trans (by rw [sup_eq_left.2 le]; rfl))
  exact ⟨((QuotientAddGroup.quotientAddEquivOfEq ker).trans (QuotientAddGroup.quotientKerEquivOfSurjective _
    cov.induced_surjective)).toMultiplicativeLeft, fun X g e => congrArg QuotientGroup.mk (Subtype.ext e.symm)⟩

end

omit h [DecidableEq ι] in
theorem sub_self : Gam.sub L M q q = ⊤ := Subgroup.subgroupOf_self _

theorem sub_smul : Gam.sub L M q ((2 : ℤ) ^ κ • rr L N Ω) = ⊥ := by
  refine eq_bot_iff.2 fun g hg => ?_
  obtain ⟨X, hX, rfl⟩ := (h.mem_sub h.isIdeal_smul).1 hg
  rw [Subgroup.mem_bot, ← h.of_zero, h.of_eq_iff (h.isIdeal_smul.le hX) q.zero_mem, sub_zero]
  exact hX

/-! ## Proposition 35.3 (c) -/

/-- The map `h ↦ h̄`. -/
@[expose] noncomputable def barHom : orthQ h.pair Ω h.mul_le →* Gam L M q :=
  MonoidHom.mk' (fun g => Gam.of L M q (g.1.1 - 1)) fun g g' => by
    rw [h.of_mul_of g.2.2 g'.2.2, Subgroup.coe_mul, Units.val_mul]
    congr 1
    noncomm_ring

theorem barHom_apply (g) : h.barHom g = Gam.of L M q (g.1.1 - 1) := rfl

theorem val_barHom (g) : ((h.barHom g).1 : Module.End ℤ (Cls L M)) = induce L M g.1.1 := by
  rw [barHom_apply, h.val_of g.2.2, ← induce_one, ← induce_add one_mem_nn one_mem_nn (h.mem_L g.2.2) (h.mem_M g.2.2),
    add_sub_cancel]

theorem range_barHom : h.barHom.range = Gam.image L M S Ω q := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).2 fun γ ⟨g, hg, e⟩ => ?_)
  · rintro _ ⟨g, rfl⟩
    exact Subgroup.subset_closure ⟨g.1, g.2, h.val_barHom g⟩
  · exact ⟨⟨g, hg⟩, Subtype.ext (Units.ext ((h.val_barHom _).trans e.symm))⟩

/-- Proof of 35.3 (c): the image of `O(L; 𝔮)` consists of the elements that are induced by some `g ∈ O(L, Ω)`, as
`g - 1 = X + 2^κ Z` with `X ∈ 𝔮`, where `Z ∈ 𝔫` commutes with the operators. -/
theorem mem_range_barHom {γ : Gam L M q} : γ ∈ h.barHom.range ↔ ∃ g ∈ OrthE S L Ω, act g.1 M = M ∧
    (γ.1 : Module.End ℤ (Cls L M)) = induce L M g.1 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g.1, g.2.1, ?_, h.val_barHom g⟩
    rw [act, Submodule.map_pointwise_smul, ← act, act_eq_of_mem_OrthQ h.pair (h.le.trans rr_le_nn) g.2]
  · rintro ⟨g, hg, hM, e⟩
    obtain ⟨X, hX, rfl⟩ := h.exists_of γ
    have hL : g.1 ∈ nn L L := fun _ => hg.1.mulVec_mem
    have hM : g.1 ∈ nn (M) (M) := mem_nn_iff_act.2 hM.le
    have hL' : 1 + X ∈ nn L L := add_mem one_mem_nn (h.mem_L hX)
    have hM' : 1 + X ∈ nn (M) (M) := add_mem one_mem_nn (h.mem_M hX)
    have multiple : g.1 - (1 + X) ∈ (2 : ℤ) ^ κ • nn L N := by
      have sum := induce_add (sub_mem hL hL') (sub_mem hM hM') hL' hM'
      rwa [sub_add_cancel, ← e, h.val_of hX, induce_add one_mem_nn one_mem_nn (h.mem_L hX) (h.mem_M hX), induce_one,
        right_eq_add, induce_eq_zero (sub_mem hL hL') (sub_mem hM hM'), ← smul_nn (by positivity)] at sum
    have commutes : g.1 - (1 + X) ∈ rr L N Ω := ⟨Submodule.smul_le_self_of_tower _ _ multiple, fun ω hω => by
      have : g.1 * ω = ω * g.1 := by simpa using List.forall₂_same.1 hg.2 _ hω
      simp [sub_mul, mul_sub, add_mul, mul_add, this, (h.le hX).2 ω hω]⟩
    have mem : g.1 - (1 + X) ∈ q :=
      h.isIdeal_smul.le ((rr_inf_smul (one_le_pow₀ one_le_two)).le ⟨commutes, multiple⟩)
    exact ⟨⟨g, hg, by simpa [← sub_sub] using add_mem mem hX⟩, Subtype.ext (Units.ext ((h.val_barHom _).trans e.symm))⟩

end Setup

/-- PAPER. Definition 35.2, third item: for an ideal `𝔞` of `𝔮` the group `Gam` is the set `1 + 𝔞̄`. -/
theorem IsNil.mem_Gam (hq : IsNil (rr L N Ω) q f) (hP : IsPair S N L) (hκ : 2 ≤ κ) (ha : IsIdeal q a) {g} :
    g ∈ Gam L ((2 : ℤ) ^ κ • N) a ↔ ∃ X ∈ a, g.1 = 1 + induce L ((2 : ℤ) ^ κ • N) X :=
  Setup.mem_Gam ⟨hP, ⟨f, hq⟩, hκ⟩ ha

/-- PAPER. Definition 35.2, third item: for `X ∈ 𝔮` the element `Gam.of` is `1 + X̄`. -/
theorem IsNil.val_of (hq : IsNil (rr L N Ω) q f) (hP : IsPair S N L) (hκ : 2 ≤ κ) (hX : X ∈ q) :
    (Gam.of L ((2 : ℤ) ^ κ • N) q X).1.1 = 1 + induce L ((2 : ℤ) ^ κ • N) X :=
  Setup.val_of ⟨hP, ⟨f, hq⟩, hκ⟩ hX

/-! ## Proposition 35.3 (b) -/

variable {c : ℕ → Submodule ℤ (Matrix ι ι ℚ)} {j₀ : ℕ}

theorem IsChain.setup (hc : IsChain (rr L N Ω) c j₀) (hP : IsPair S N L) (hκ : 2 ≤ κ) : Setup S L N Ω (c 0) κ :=
  ⟨hP, ⟨_, hc.isNil⟩, hκ⟩

theorem IsChain.isIdeal (hc : IsChain (rr L N Ω) c j₀) (le : N ≤ L) (j : ℕ) :
    IsIdeal (c 0) (extChain (rr L N Ω) c j₀ j) :=
  ⟨hc.extChain_le j, hc.extChain_ideal (rr_mul_rr le) j⟩

theorem IsChain.normal_layer (hc : IsChain (rr L N Ω) c j₀) (hP : IsPair S N L) (hκ : 2 ≤ κ) (j : ℕ) :
    (chainLayer L N Ω κ c j₀ j).Normal := (hc.setup hP hκ).normal_sub (hc.isIdeal hP.le j)

/-- PAPER. Proposition 35.3 (b). The elements of `Γ(𝔮)` are automorphisms of `L/2^κ N` by definition; `2 𝔮_j ⊆ 𝔮_(j+1)`
says that `𝔮_j/𝔮_(j+1)` is a vector space over `𝔽₂`. -/
theorem IsChain.series (hc : IsChain (rr L N Ω) c j₀) (hP : IsPair S N L) (hκ : 2 ≤ κ) :
    Finite (Gam L ((2 : ℤ) ^ κ • N) (c 0)) ∧ IsPGroup 2 (Gam L ((2 : ℤ) ^ κ • N) (c 0)) ∧
    (∀ j g, g ∈ Gam L ((2 : ℤ) ^ κ • N) (extChain (rr L N Ω) c j₀ j) ↔
      ∃ X ∈ extChain (rr L N Ω) c j₀ j, g.1 = 1 + induce L _ X) ∧
    (∀ j, (chainLayer L N Ω κ c j₀ j).Normal) ∧ chainLayer L N Ω κ c j₀ 0 = ⊤ ∧
    chainLayer L N Ω κ c j₀ (j₀ + κ - 1) = ⊥ ∧
    (∀ j, (2 : ℤ) • extChain (rr L N Ω) c j₀ j ≤ extChain (rr L N Ω) c j₀ (j + 1)) ∧
    (∀ j < j₀ + κ - 1, have := hc.normal_layer hP hκ (j + 1)
      ∃ e : Multiplicative (extChain (rr L N Ω) c j₀ j ⧸
          (extChain (rr L N Ω) c j₀ (j + 1)).submoduleOf (extChain (rr L N Ω) c j₀ j)) ≃*
        chainLayer L N Ω κ c j₀ j ⧸ (chainLayer L N Ω κ c j₀ (j + 1)).subgroupOf (chainLayer L N Ω κ c j₀ j),
        ∀ X g, g.1 = Gam.of _ _ _ X.1 → e (.ofAdd (Submodule.Quotient.mk X)) = QuotientGroup.mk g) ∧
    (j₀ = 0 → ∀ j g, ∀ γ ∈ chainLayer L N Ω κ c j₀ j, g * γ * g⁻¹ * γ⁻¹ ∈ chainLayer L N Ω κ c j₀ (j + 1)) := by
  have h := hc.setup hP hκ
  have I := hc.isIdeal hP.le
  have hr := rr_mul_rr (Ω := Ω) hP.le
  refine ⟨h.finite, h.isPGroup, fun j _ => h.mem_Gam (I j), hc.normal_layer hP hκ, ?_, ?_,
    hc.two_smul_extChain_le, fun j hj => ?_,
    fun h0 j g _ => h.commutator_mem (I j) (I _) (hc.extChain_central hr h0 j) g⟩
  · rw [chainLayer, hc.extChain_of_le j₀.zero_le, Setup.sub_self]
  · rw [chainLayer, show j₀ + κ - 1 = j₀ + (κ - 1) by omega, extChain_add, show κ - 1 + 1 = κ by omega, h.sub_smul]
  · exact h.layer (I j) (I _) (hc.extChain_anti j.le_succ) (hc.extChain_sq hr j)
      (hc.smul_le_extChain (by omega) (by omega))

end QL.Pair
