/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Four.Stage.Main
import QL.P01.Four.Groups.Core
import QL.P01.Adjoint.Chains.Series
import QL.P01.Pair.Signs
public import QL.P01.Adjoint.Chains.Gamma
public import QL.P01.Four.Stage

/-! # The groups `Γ(𝔞(i, j))` and the statements of Section 37 for `Γ = Γ(2𝔯)` -/

public section

namespace QL.Four

open Crypto Matrix QL.Ket QL.Sieve F2 QL.Stab QL.Pair
open scoped Pointwise

variable {ι : Type} [Fintype ι] [DecidableEq ι] {c b d κ i j : ℕ}

/-- `1 + ∑ a_t x̄_t` for the basis `x_1, …, x'_1, …` -/
@[expose] noncomputable def elt (L N : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (κ : ℕ) (x : Fin c → Matrix ι ι ℚ)
    (x' : Fin b → Matrix ι ι ℚ) (a : Fin (c + b) → ℕ) : GamTwo L N Ω κ := gamOf L N Ω κ (∑ t, a t • Fin.append x x' t)

namespace Rows

variable {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι} {x : Fin c → Matrix ι ι ℚ}
  {x' : Fin b → Matrix ι ι ℚ} (h : Rows S L N Ω κ x x')
include h

theorem setup : Setup S L N Ω ((2 : ℤ) • rr L N Ω) κ :=
  ((isChain_zero_iff (q := fun _ => (2 : ℤ) • rr L N Ω) h.core.mul_le).2 rfl).setup h.pair
    (le_trans (by norm_num) h.seven_le)

@[inherit_doc gamH] noncomputable abbrev H (_ : Rows S L N Ω κ x x') : Subgroup (GamTwo L N Ω κ) := gamH S L N Ω κ

theorem adapted : Adapted (rr L N Ω) ((2 : ℤ) • rr L N Ω) (Fin.append x x') fun _ => 2 := by
  refine ⟨h.core.indep, h.core.span, fun _ => .inr rfl, ?_⟩
  rw [← h.core.span, Submodule.smul_span, ← Set.range_smul]
  simp only [two_smul]

private theorem aa_le (hi : 1 ≤ i) (hj : 1 ≤ j) : aa x x' i j ≤ (2 : ℤ) • rr L N Ω :=
  (aa_mono hi hj).trans (by rw [h.core.aa_self, pow_one])

omit h in
/-- PAPER. Lemma 37.3 (a). -/
theorem core_spec (h : Rows S L N Ω κ x x') : gamH S L N Ω κ ⊓ gamSub L N Ω κ ((4 : ℤ) • rr L N Ω) = ⊥ ∧
    rr L N Ω * Submodule.span ℤ (Set.range x) ⊔ Submodule.span ℤ (Set.range x) * rr L N Ω ≤ (2 : ℤ) • rr L N Ω ∧
    ∀ i j, ((2 : ℤ) • rr L N Ω) * aa x x' i j ⊔ aa x x' i j * ((2 : ℤ) • rr L N Ω) ≤
      (2 ^ min (i + 2) (j + 1) : ℤ) • rr L N Ω := by
  refine ⟨eq_bot_iff.2 ?_, h.core.mul_c_le, h.core.mul_aa_le⟩
  rw [gamH, ← h.setup.range_barHom]
  rintro _ ⟨⟨g, rfl⟩, hg⟩
  have four : aa x x' 2 2 = (4 : ℤ) • rr L N Ω := h.core.aa_self 2
  have ideal : Adjoint.IsIdeal ((2 : ℤ) • rr L N Ω) (aa x x' 2 2) := ⟨h.aa_le one_le_two one_le_two,
    (h.core.mul_aa_le 2 2).trans ((h.core.aa_self _).ge.trans (aa_mono (by omega) (by omega)))⟩
  have level_le : (2 : ℤ) ^ κ • rr L N Ω ≤ aa x x' 2 2 :=
    (h.core.aa_self κ).ge.trans (aa_mono h.setup.two_le h.setup.two_le)
  have mem := (h.setup.of_mem_sub ideal g.2.2).1 (four ▸ hg)
  rw [sup_eq_left.2 level_le, four] at mem
  have mem_nn : g.1.1 - 1 ∈ (4 : ℤ) • nn L N := smul_mono_right _ rr_le_nn mem
  rw [show g = 1 from Subtype.ext (h.pair.levelTwo.four _ g.2.1.1 mem_nn), map_one]
  exact one_mem _

private theorem disjoint : h.H ⊓ gamA L N Ω κ x x' 2 2 = ⊥ := by
  rw [gamA, h.core.aa_self]
  exact h.core_spec.1

/-- By (a), a group that contains `2^e 𝔯`, for `e = min (i + 2) (j + 1)`, contains `2𝔯 𝔞(i, j) + 𝔞(i, j) 2𝔯`. -/
private theorem mul_le {i' j' : ℕ} (hi : i' ≤ min (i + 2) (j + 1)) (hj : j' ≤ min (i + 2) (j + 1)) :
    ((2 : ℤ) • rr L N Ω) * aa x x' i j ⊔ aa x x' i j * ((2 : ℤ) • rr L N Ω) ≤ aa x x' i' j' :=
  (h.core_spec.2.2 i j).trans ((h.core.aa_self _).ge.trans (aa_mono hi hj))

/-- Conditions under which `𝔞(i, j)` is an ideal of `2𝔯` that contains `2^κ 𝔯`. -/
private def Ok (κ i j : ℕ) : Prop := 1 ≤ i ∧ 1 ≤ j ∧ i ≤ j + 1 ∧ j ≤ i + 2 ∧ i ≤ κ ∧ j ≤ κ

private theorem ideal (o : Ok κ i j) : Adjoint.IsIdeal ((2 : ℤ) • rr L N Ω) (aa x x' i j) := by
  unfold Ok at o
  exact ⟨h.aa_le (by omega) (by omega), h.mul_le (by omega) (by omega)⟩

private theorem sup_eq (o : Ok κ i j) : aa x x' i j ⊔ (2 : ℤ) ^ κ • rr L N Ω = aa x x' i j :=
  sup_eq_left.2 ((h.core.aa_self κ).ge.trans (aa_mono o.2.2.2.2.1 o.2.2.2.2.2))

private theorem of_mem (o : Ok κ i j) {X} (hX : X ∈ (2 : ℤ) • rr L N Ω) :
    gamOf L N Ω κ X ∈ gamA L N Ω κ x x' i j ↔ X ∈ aa x x' i j := by
  rw [gamA, h.setup.of_mem_sub (h.ideal o) hX, h.sup_eq o]

private theorem centralOver {i' j' : ℕ} (o : Ok κ i j) (o' : Ok κ i' j') (hi : i ≤ i' ∧ i' ≤ min (i + 2) (j + 1))
    (hj : j ≤ j' ∧ j' ≤ min (i + 2) (j + 1)) : CentralOver (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' i' j') :=
  ⟨h.setup.normal_sub (h.ideal o), h.setup.normal_sub (h.ideal o'), Setup.sub_mono (aa_mono hi.1 hj.1),
    fun g _ => h.setup.commutator_mem (h.ideal o) (h.ideal o') (h.mul_le hi.2 hj.2) g⟩

/-- The coordinates of the elements of `𝔞(i, j)`. -/
private def Dv (i j : ℕ) (u : Fin (c + b) → ℤ) : Prop := (∀ t, 2 ^ i ∣ u (.castAdd b t)) ∧ ∀ t, 2 ^ j ∣ u (.natAdd c t)

private theorem sum_mem (u : Fin (c + b) → ℤ) : ∑ t, u t • Fin.append x x' t ∈ aa x x' i j ↔ Dv i j u := by
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  exact h.core.sum_mem_aa_iff _ _

omit h in
private theorem elt_eq (a : Fin (c + b) → ℕ) :
    elt L N Ω κ x x' a = gamOf L N Ω κ (∑ t, (a t : ℤ) • Fin.append x x' t) := by
  simp only [elt, natCast_zsmul]

private theorem elt_mem {i' j' : ℕ} (o : Ok κ i j) (o' : Ok κ i' j') {a : Fin (c + b) → ℕ} (ha : Dv i j fun t => a t) :
    elt L N Ω κ x x' a ∈ gamA L N Ω κ x x' i' j' ↔ Dv i' j' fun t => a t := by
  rw [elt_eq, h.of_mem o' ((h.ideal o).le ((h.sum_mem _).2 ha)), h.sum_mem]

/-- `Setup.covers` in the coordinates of the basis. -/
private theorem covers_elt {i' j' : ℕ} (o : Ok κ i j) (o' : Ok κ i' j') (hi : i ≤ i') (hj : j ≤ j')
    (sq : aa x x' i j * aa x x' i j ≤ aa x x' i' j') {T : Type} [AddCommGroup T] {a : T → Fin (c + b) → ℕ}
    (mem : ∀ u, Dv i j fun t => a u t) (add : ∀ u u', Dv i' j' fun t => a u t + a u' t - a (u + u') t)
    (onto : ∀ w, Dv i j w → ∃ u, Dv i' j' fun t => w t - a u t) :
    Covers (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' i' j') fun u => elt L N Ω κ x x' (a u) := by
  simp only [elt_eq]
  refine h.setup.covers (h.ideal o) (h.ideal o') (aa_mono hi hj) sq (fun u => (h.sum_mem _).2 (mem u)) (fun u u' => ?_)
    fun X hX => ?_
  · simpa only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib] using (h.sum_mem _).2 (add u u')
  · obtain ⟨w, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (h.core.span.ge (h.setup.le ((h.ideal o).le hX)))
    refine (onto w ((h.sum_mem w).1 hX)).imp fun u hu => ?_
    simpa only [sub_smul, Finset.sum_sub_distrib] using (h.sum_mem _).2 hu

omit h in
private theorem dvd_add (p : ℕ) (z z' : ZMod (2 ^ p)) :
    (2 : ℤ) ^ (i + p) ∣ (2 ^ i * z.val : ℕ) + (2 ^ i * z'.val : ℕ) - (2 ^ i * (z + z').val : ℕ) := by
  push_cast
  rw [pow_add, ← mul_add, ← mul_sub]
  exact mul_dvd_mul_left _ (mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ p)).1 (by simp))

omit h in
private theorem dvd_sub (p : ℕ) {w : ℤ} (hw : 2 ^ i ∣ w) :
    (2 : ℤ) ^ (i + p) ∣ w - (2 ^ i * ((w / 2 ^ i : ℤ) : ZMod (2 ^ p)).val : ℕ) := by
  obtain ⟨w, rfl⟩ := hw
  push_cast
  rw [pow_add, ← mul_sub, Int.mul_ediv_cancel_left _ (by positivity)]
  exact mul_dvd_mul_left _ (mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 ^ p)).1 (by simp))

/-- Proof of 37.3 (b): for `𝔞' ⊆ 𝔞 ⊆ 2𝔯` with `2𝔯 𝔞 + 𝔞 2𝔯 + 2𝔞 ⊆ 𝔞'`, if the `v_t` and `𝔞'` generate `𝔞`, then `Γ(𝔞')`,
`Γ(𝔞)` and `z ↦ 1 + ∑ z_t v_t` form a central elementary abelian subquotient. -/
private theorem layer {a a' : Submodule ℤ (Matrix ι ι ℚ)} (le : a' ≤ a)
    (top : a ≤ (2 : ℤ) • rr L N Ω) (hm : ((2 : ℤ) • rr L N Ω) * a ⊔ a * ((2 : ℤ) • rr L N Ω) ≤ a')
    (two : (2 : ℤ) • a ≤ a') {m : ℕ} {v : Fin m → Matrix ι ι ℚ} (span : Submodule.span ℤ (Set.range v) ⊔ a' = a) :
    IsLayer (gamSub L N Ω κ a) (gamSub L N Ω κ a') (fun z : V m => gamOf L N Ω κ (∑ t, (z t).val • v t)) ∧
      Central (gamSub L N Ω κ a) (gamSub L N Ω κ a') := by
  have I : Adjoint.IsIdeal _ a := ⟨top, hm.trans le⟩
  have I' : Adjoint.IsIdeal _ a' := ⟨le.trans top, (sup_le_sup (mul_le_mul_right le _) (mul_le_mul_left le _)).trans hm⟩
  exact ⟨h.setup.isLayer I I' (h.setup.normal_sub I) ((mul_le_mul_left top _).trans (le_sup_left.trans hm)) two span,
    fun g _ => h.setup.commutator_mem I I' hm g⟩

omit h in
/-- PAPER. Lemma 37.3 (b). -/
theorem layers (h : Rows S L N Ω κ x x') (hi : 1 ≤ i) :
    (i < κ → i ≤ j → j ≤ min (i + 2) κ →
      IsLayer (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' (i + 1) j)
        (fun z : V c => gamOf L N Ω κ ((2 ^ i : ℤ) • ∑ t, (z t).val • x t)) ∧
      Central (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' (i + 1) j)) ∧
    (i ≤ j → j ≤ min (i + 1) (κ - 1) →
      IsLayer (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' i (j + 1))
        (fun z : V b => gamOf L N Ω κ ((2 ^ j : ℤ) • ∑ t, (z t).val • x' t)) ∧
      Central (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' i (j + 1))) := by
  have span {m} (v : Fin m → Matrix ι ι ℚ) (n : ℕ) : Submodule.span ℤ (Set.range fun t => (2 ^ n : ℤ) • v t) =
      (2 ^ n : ℤ) • Submodule.span ℤ (Set.range v) := by rw [Submodule.smul_span, ← Set.range_smul]
  simp only [Finset.smul_sum, smul_comm (2 ^ _ : ℤ)]
  let e := min (i + 2) (j + 1)
  have succ_le_e (le : i ≤ j) : i + 1 ≤ e := by omega
  have le_e (le : j ≤ i + 2) : j ≤ e := by omega
  have lt_e (le : j ≤ i + 1) : j + 1 ≤ e := by omega
  refine ⟨fun h₁ h₂ h₃ => ?_, fun h₁ h₂ => ?_⟩
  · have twice : (2 : ℤ) • aa x x' i j ≤ aa x x' (i + 1) j := two_smul_aa.trans_le (aa_mono le_rfl j.le_succ)
    refine h.layer (aa_mono i.le_succ le_rfl) (h.aa_le hi (by omega)) (h.mul_le (succ_le_e h₂) (le_e (by omega)))
      twice ((sup_le ?_ (aa_mono i.le_succ le_rfl)).antisymm ?_) <;> rw [span]
    exacts [le_sup_left, sup_le_sup_left le_sup_right _]
  · have twice : (2 : ℤ) • aa x x' i j ≤ aa x x' i (j + 1) := two_smul_aa.trans_le (aa_mono i.le_succ le_rfl)
    refine h.layer (aa_mono le_rfl j.le_succ) (h.aa_le hi (by omega))
      (h.mul_le (i.le_succ.trans (succ_le_e h₁)) (lt_e (by omega))) twice
      ((sup_le ?_ (aa_mono le_rfl j.le_succ)).antisymm ?_) <;> rw [span]
    exacts [le_sup_right, sup_le (le_sup_of_le_right le_sup_left) le_sup_left]

omit h in
/-- The maps of the series are those of Definition 35.4 for `j₀ = 0`. -/
theorem window_eq (Y : ℕ → ℕ → Matrix ι ι ℚ) (j : ℕ) (z : V (c + b)) :
    window (elt L N Ω κ x x') 0 (c + b) (j + 1) z = chainPhi L _ _ (Fin.append x x') Y [] j z := by
  refine congrArg (Gam.of _ _ _) (Finset.sum_congr rfl fun t _ => ?_)
  simp [chainGen, -List.ofFn_fin_append, -nsmul_eq_mul, -zsmul_eq_mul, ← natCast_zsmul, smul_smul, mul_comm]

omit h in
theorem quad_φ (i : ℕ) : (quad L N Ω κ x x' i).φ = quadMap (elt L N Ω κ x x') i := by
  ext u : 1
  simp only [quad, quadMap, elt, Fin.sum_univ_add, Fin.append_left, Fin.append_right, mul_smul, ← Finset.smul_sum,
    ← natCast_zsmul _ (2 ^ _), Nat.cast_pow, Nat.cast_ofNat]

private theorem quad_eq (i : ℕ) : quad L N Ω κ x x' i = ⟨gamA L N Ω κ x x' i (i + 2), gamA L N Ω κ x x' (i + 2) (i + 2),
    gamA L N Ω κ x x' (i + 2) (i + 4), gamA L N Ω κ x x' (i + 4) (i + 4), quadMap (elt L N Ω κ x x') i⟩ := by
  simp only [← quad_φ, quad, gamA, h.core.aa_self]

/-- Proof of 37.3 (c): the products of two elements of `𝔞 = 𝔞(i, i + 2)` lie in `2^(i+4) 𝔯`, as `i ≥ 3`. -/
private theorem square_le (hi : 3 ≤ i) : aa x x' i (i + 2) * aa x x' i (i + 2) ≤ aa x x' (i + 4) (i + 4) := by
  have inside : aa x x' i (i + 2) ≤ (2 ^ (i - 1) : ℤ) • (2 : ℤ) • rr L N Ω := by
    rw [smul_smul, ← pow_succ, Nat.sub_add_cancel (by omega), ← h.core.aa_self]
    exact aa_mono le_rfl (by omega)
  calc _ ≤ (2 ^ (i - 1) : ℤ) • (2 ^ (i + 2) : ℤ) • rr L N Ω := by
        refine (mul_le_mul_left inside _).trans ?_
        rw [smul_mul_assoc, ← h.core.aa_self (i + 2)]
        exact smul_mono_right _ (le_sup_left.trans (h.mul_le (by omega) (by omega)))
    _ ≤ (2 ^ (i + 4) : ℤ) • rr L N Ω := by
        rw [smul_smul, ← pow_add, ← h.core.aa_self, ← h.core.aa_self]
        exact aa_mono (by omega) (by omega)
    _ = _ := (h.core.aa_self _).symm

omit h in
private theorem dv_quad (u : Sg (Fin c) (Fin b)) : Dv i (i + 2) fun t =>
    (Fin.append (fun t => 2 ^ i * (u.1 t).val) (fun t => 2 ^ (i + 2) * (u.2 t).val) t : ℕ) := ⟨by simp, by simp⟩

/-- Hence `X ↦ 1 + X` induces an isomorphism of `𝔞 / 2^(i+4) 𝔯 ≅ S` onto `V / V₃`. -/
private theorem covers_quad (hi : 3 ≤ i) (hi' : i + 4 ≤ κ) : Covers (gamA L N Ω κ x x' i (i + 2))
    (gamA L N Ω κ x x' (i + 4) (i + 4)) (quadMap (elt L N Ω κ x x') i) := by
  refine h.covers_elt (by unfold Ok; omega) (by unfold Ok; omega) (by omega) (by omega) (h.square_le hi) dv_quad
    (fun u u' => ?_) fun w hw =>
      ⟨(fun t => (w (.castAdd b t) / 2 ^ i : ℤ), fun t => (w (.natAdd c t) / 2 ^ (i + 2) : ℤ)), ?_⟩
  all_goals simp only [Dv, Fin.append_left, Fin.append_right]
  exacts [⟨fun t => dvd_add 4 _ _, fun t => dvd_add 2 _ _⟩, ⟨fun t => dvd_sub 4 (hw.1 t), fun t => dvd_sub 2 (hw.2 t)⟩]

/-- The `u` that correspond to a subgroup `Γ(𝔞(i + p, i + 2 + p'))` of `V`. -/
private theorem quadMap_mem_iff (o : Ok κ i (i + 2)) {p p' : ℕ} (o' : Ok κ (i + p) (i + 2 + p'))
    (u : Sg (Fin c) (Fin b)) : quadMap (elt L N Ω κ x x') i u ∈ gamA L N Ω κ x x' (i + p) (i + 2 + p') ↔
      (∀ t, 2 ^ p ∣ (u.1 t).val) ∧ ∀ t, 2 ^ p' ∣ (u.2 t).val := by
  have cancel (i p z : ℕ) : (2 : ℤ) ^ (i + p) ∣ 2 ^ i * z ↔ 2 ^ p ∣ z := by
    rw [pow_add, mul_dvd_mul_iff_left (by positivity)]
    norm_cast
  refine (h.elt_mem o o' (dv_quad u)).trans ?_
  simp only [Dv, Fin.append_left, Fin.append_right, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, cancel]

omit h in
/-- PAPER. Lemma 37.3 (c). -/
theorem valid_quad (h : Rows S L N Ω κ x x') (hi : 3 ≤ i) (hi' : i + 4 ≤ κ) :
    (quad L N Ω κ x x' i).Valid (gamH S L N Ω κ) := by
  rw [h.quad_eq]
  have ok : Ok κ i (i + 2) ∧ Ok κ (i + 2) (i + 2) ∧ Ok κ (i + 2) (i + 4) ∧ Ok κ (i + 4) (i + 4) := by
    unfold Ok
    omega
  obtain ⟨ok, ok₁, ok₂, ok₃⟩ := ok
  have upper := h.centralOver ok ok₁ (by omega) (by omega)
  have lower := h.centralOver ok₂ ok₃ (by omega) (by omega)
  have between : gamA L N Ω κ x x' (i + 2) (i + 4) ≤ gamA L N Ω κ x x' (i + 2) (i + 2) :=
    Setup.sub_mono (aa_mono le_rfl (by omega))
  have inside : gamA L N Ω κ x x' i (i + 2) ≤ gamA L N Ω κ x x' 2 2 := Setup.sub_mono (aa_mono (by omega) (by omega))
  have disjoint := eq_bot_iff.2 ((inf_le_inf_left _ inside).trans h.disjoint.le)
  have covers := h.covers_quad hi hi'
  have four_dvd : ∀ z : ZMod 16, 4 ∣ z.val ↔ (z.val : ZMod 4) = 0 := by decide
  have zero₄ : ∀ z : ZMod 4, 4 ∣ z.val ↔ z = 0 := by decide
  have zero₁₆ : ∀ z : ZMod 16, 16 ∣ z.val ↔ z = 0 := by decide
  refine ⟨upper, between, lower, disjoint, covers.mem, covers.hom, covers.onto, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · simpa [four_dvd, funext_iff, low, -ZMod.natCast_val] using h.quadMap_mem_iff ok (p := 2) (p' := 0) ok₁ u
  · simpa [four_dvd, zero₄, funext_iff, low, -ZMod.natCast_val] using h.quadMap_mem_iff ok (p := 2) (p' := 2) ok₂ u
  · simpa [zero₁₆, zero₄, funext_iff, Prod.ext_iff] using h.quadMap_mem_iff ok (p := 4) (p' := 2) ok₃ u

/-- Proof of 37.8: by Lemma 37.3 (c), an element `z` of `V` with `z² ∈ V₁` lies in `φ(u', u'') V₃` with `u' ≡ 0` modulo
`2`, that is, in `Γ(𝔞(i+1, i+2))`; and conversely. -/
theorem half (hi : 3 ≤ i) (hi' : i + 4 ≤ κ) (z) : z ∈ gamA L N Ω κ x x' (i + 1) (i + 2) ↔
    z ∈ gamA L N Ω κ x x' i (i + 2) ∧ z * z ∈ gamA L N Ω κ x x' (i + 2) (i + 2) := by
  have v := h.quad_eq i ▸ h.valid_quad hi hi'
  refine (and_iff_right_of_imp fun hz => Setup.sub_mono (aa_mono i.le_succ le_rfl) hz).symm.trans
    (and_congr_right fun hz => (?_ : _ ∈ gamA _ _ _ _ _ _ _ _ ↔ _))
  obtain ⟨u, hu⟩ := v.onto z hz
  have le : gamA L N Ω κ x x' (i + 4) (i + 4) ≤ gamA L N Ω κ x x' (i + 1) (i + 2) :=
    Setup.sub_mono (aa_mono (by omega) (by omega))
  refine .trans ?_ (v.mul_self_mem_iff hu).symm
  rw [← mul_inv_cancel_left (quadMap (elt L N Ω κ x x') i u) z]
  refine (mul_mem_cancel_right (le hu)).trans <| (h.elt_mem (i := i) (j := i + 2) (by unfold Ok; omega)
    (by unfold Ok; omega) ⟨by simp, by simp⟩).trans ?_
  simp only [Dv, Fin.append_left, Fin.append_right, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, dvd_mul_right,
    implies_true, and_true, pow_succ _ i, mul_dvd_mul_iff_left (pow_ne_zero i (two_ne_zero' ℤ))]
  norm_cast

/-- Lemma 37.3 (b), first case, with the map written on the coordinates in the basis. -/
theorem layer_c (hi : 1 ≤ i) (h₁ : i < κ) (h₂ : i ≤ j) (h₃ : j ≤ min (i + 2) κ) :
    IsLayer (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' (i + 1) j) (window (elt L N Ω κ x x') 0 c i) ∧
      Central (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' (i + 1) j) := by
  convert (h.layers hi).1 h₁ h₂ h₃ with z
  simp [window, elt, Fin.sum_univ_add, Finset.mul_sum, mul_assoc]

/-- Lemma 37.3 (b), second case. -/
theorem layer_b (hi : 1 ≤ i) (h₁ : i ≤ j) (h₂ : j ≤ min (i + 1) (κ - 1)) :
    IsLayer (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' i (j + 1)) (window (elt L N Ω κ x x') c b j) ∧
      Central (gamA L N Ω κ x x' i j) (gamA L N Ω κ x x' i (j + 1)) := by
  convert (h.layers hi).2 h₁ h₂ with z
  simp [window, elt, Fin.sum_univ_add, Finset.mul_sum, mul_assoc, (Fin.is_lt _).not_ge]

/-- The series of Definition 35.4 for `j₀ = 0` and the basis of Definition 37.1 is central (Proposition 35.3 (b)). -/
theorem series : IsSeries (κ - 1) (fun _ => c + b) (fun j => gamA L N Ω κ x x' (j + 1) (j + 1))
    (fun j => window (elt L N Ω κ x x') 0 (c + b) (j + 1)) ∧
      CentralSeries (κ - 1) fun j => gamA L N Ω κ x x' (j + 1) (j + 1) := by
  have ⟨series, central⟩ := IsChain.isSeries (μ := []) (Y := 0) ((isChain_zero_iff (q := fun _ => (2 : ℤ) • rr L N Ω)
    h.core.mul_le).2 rfl) h.pair h.setup.two_le h.adapted ⟨nofun, nofun, nofun⟩
  simp only [gamA, h.core.aa_self, funext (window_eq 0 _)]
  rw [List.length_nil, zero_add] at series central
  exact ⟨series, central rfl⟩

variable (hi : 3 ≤ i) (hi' : i + 4 ≤ κ)

omit h in
/-- PAPER. Lemma 37.8. -/
theorem hides_diag (h : Rows S L N Ω κ x x') (hi : 3 ≤ i) (hi' : i + 4 ≤ κ) {Y : Type} [Fintype Y] [DecidableEq Y]
    {Δ : Representation (GamTwo L N Ω κ × GamTwo L N Ω κ) Y} {Φ : Y → ℂ}
    (hΦ : Hides Δ ((gamH S L N Ω κ).prod (gamH S L N Ω κ) ⊔ nabla (h.valid_quad hi hi').upper) Φ) :
    Hides (Δ.comp (diag _)) (gamH S L N Ω κ ⊔ gamA L N Ω κ x x' (i + 1) (i + 2)) Φ := by
  have half := h.half hi hi'
  rw [show gamA L N Ω κ x x' (i + 2) (i + 2) = _ from (congrArg Quad.V₁ (h.quad_eq i)).symm] at half
  exact comap_diag _ (h.valid_quad hi hi').disjoint half ▸ hΦ.comp (diag _)

/-- The proof of Proposition 37.12 (`conversionOfKinds`), for the operator of the circuit. -/
theorem within_stageOp (hd : 1 ≤ d) {Y : Regs c b d → Type} [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)]
    {Δ : ∀ p, Representation (GamTwo L N Ω κ × GamTwo L N Ω κ) (Y p)} {Φ : ∀ p, Y p → ℂ}
    (hΦ : (∀ p, Hides (Δ p) (h.H.prod h.H ⊔ nabla (h.valid_quad hi hi').lower) (Φ p)) ∨
      ∀ p, Hides (Δ p) ((h.H ⊔ (quad L N Ω κ x x' i).V₂).prod (h.H ⊔ (quad L N Ω κ x x' i).V₂)) (Φ p)) :
    Stab.Within (stageRep (Representation.pi Δ)) (h.H.prod h.H ⊔ nabla (h.valid_quad hi hi').upper)
    (4 * 2 ^ (-(d : ℝ) / 2))
      (stageOp d (quad L N Ω κ x x' i).φ (Representation.pi Δ) *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ
        tensorOfFamily Φ) := by
  have := h.setup.finite
  rcases hΦ with hΦ | hΦ
  · exact (h.valid_quad hi hi').within_stageOp (first := true) (.pi hΦ) hd
  · exact (h.valid_quad hi hi').within_stageOp (first := false) (.pi hΦ) hd

end Rows

end QL.Four
