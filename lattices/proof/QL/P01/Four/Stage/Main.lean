/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Four.Stage.Prob
public import QL.P01.Four.Stage
import QL.Num.ZMod.Basic

/-! # Conversion by the circuit `W_i` (Proposition 37.12) -/

public section

namespace QL.Four

open Crypto Crypto.Quantum Matrix QL.Sieve QL.Stab

variable {Γ Y : Type} [Group Γ] [Fintype Y] [DecidableEq Y] {c b d : ℕ} {q : Quad Γ (Fin c) (Fin b)} {H : Subgroup Γ}

namespace Quad.Valid

variable (h : q.Valid H)

/-- The group `K'` that the given states hide, in the first case and in the second. -/
@[expose] def given (first : Bool) : Subgroup (Γ × Γ) :=
  if first then H.prod H ⊔ nabla h.lower else (H ⊔ q.V₂).prod (H ⊔ q.V₂)

/-- `K = H V' × H V'` -/
@[expose] def pulled (_ : q.Valid H) (first : Bool) : Subgroup (Γ × Γ) :=
  (H ⊔ if first then q.V₃ else q.V₂).prod (H ⊔ if first then q.V₃ else q.V₂)

/-! ## Step 1 -/

private theorem prod_sup_le {A : Subgroup Γ} (hA : A.Normal) : (H ⊔ A).prod (H ⊔ A) ≤ H.prod H ⊔ A.prod A := by
  rintro ⟨g, g'⟩ ⟨hg, hg'⟩
  obtain ⟨k, hk, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  obtain ⟨k', hk', z', hz', rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg'
  exact Subgroup.mul_mem_sup (x := (k, k')) (y := (z, z')) ⟨hk, hk'⟩ ⟨hz, hz'⟩

/-- Conversely, `H V' × H V' ⊆ K'`. -/
private theorem pulled_le_given (first : Bool) : h.pulled first ≤ h.given first := by
  cases first
  exacts [le_rfl, (prod_sup_le h.lower.normal').trans (sup_le_sup_left (prod_le_nabla _) _)]

include h in
/-- `H A ∩ V = A` for a normal subgroup `A ⊆ V`, as `H ∩ V = 1`. -/
private theorem mem_of_mem_sup {A : Subgroup Γ} (hA : A.Normal) (le : A ≤ q.V) {g : Γ} (hg : g ∈ H ⊔ A) (hV : g ∈ q.V) :
    g ∈ A := by
  obtain ⟨k, hk, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  obtain rfl : k = 1 := h.disjoint.le ⟨hk, (mul_mem_cancel_right (le hz)).1 hV⟩
  rwa [one_mul]

/-- If `(g, 1) = (k z₁, k' z₂)`, then `z₂ ∈ H ∩ V = 1`; hence `z₁ ∈ V₃`, and `g ∈ H V₃`. -/
private theorem mem_of_given_one {first : Bool} {g : Γ} (hg : (g, 1) ∈ h.given first ∨ (1, g) ∈ h.given first) :
    g ∈ H ⊔ if first then q.V₃ else q.V₂ := by
  cases first
  · exact hg.elim (·.1) (·.2)
  have one {k z} (hk : k ∈ H) (hz : z ∈ q.V₂) (e : k * z = 1) : z = 1 :=
    h.disjoint.le ⟨eq_inv_of_mul_eq_one_right e ▸ H.inv_mem hk, h.upper.le (h.le hz)⟩
  rcases hg with hg | hg <;> obtain ⟨k, hk, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 hg <;>
    obtain ⟨e, e'⟩ := Prod.ext_iff.1 e
  · exact (show k.1 * z.1 = g from e) ▸ Subgroup.mul_mem_sup hk.1 (by simpa [one hk.2 hz.2.1 e'] using hz.2.2)
  · exact (show k.2 * z.2 = g from e') ▸ Subgroup.mul_mem_sup hk.2 (by simpa [one hk.1 hz.1 e] using hz.2.2)

/-- If `g ∈ H V₃` and `(g, g') = (k z₁, k' z₂)`, then `z₁ ∈ H V₃ ∩ V = V₃`; hence `z₂ ∈ V₃`, and `g' ∈ H V₃`. -/
private theorem mem_of_given {first : Bool} {g g' : Γ} (m : g ∈ H ⊔ if first then q.V₃ else q.V₂)
    (hg : (g, g') ∈ h.given first ∨ (g', g) ∈ h.given first) : g' ∈ H ⊔ if first then q.V₃ else q.V₂ := by
  cases first
  · exact hg.elim (·.2) (·.1)
  have three {k z} (hk : k ∈ H) (hz : z ∈ q.V₂) (e : k * z = g) : z ∈ q.V₃ :=
    h.mem_of_mem_sup h.lower.normal' h.abelianOver.le
      ((mul_mem_cancel_left (Subgroup.mem_sup_left hk)).1 (e ▸ m : k * z ∈ H ⊔ q.V₃)) (h.upper.le (h.le hz))
  rcases hg with hg | hg <;> obtain ⟨k, hk, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 hg <;>
    obtain ⟨e, e'⟩ := Prod.ext_iff.1 e
  · exact (show k.2 * z.2 = g' from e') ▸
      Subgroup.mul_mem_sup hk.2 ((mul_mem_cancel_left (three hk.1 hz.1 e)).1 hz.2.2)
  · exact (show k.1 * z.1 = g' from e) ▸
      Subgroup.mul_mem_sup hk.1 ((mul_mem_cancel_right (three hk.2 hz.2.1 e')).1 hz.2.2)

/-- The two components of `ι_o(g, g')` at `p`. -/
private theorem pairUp_iota {n m : ℕ} (o : Pos n m → ZMod 2) (g g' : Γ) :
    ∀ p, pairUp Γ _ (iota o (g, g')) p ∈ match p with
    | .Y _ => ({(g, 1), (1, g)} : Set (Γ × Γ))
    | .X _ => {(g, g'), (g', g)}
    | _ => {(1, 1), (g, 1), (g, g), (g', 1), (g', g')} := by
  intro p
  rcases (o p).two_cases with e | e <;> rcases p with _ | _ | _ | _ | _ | _ <;>
    simp [pairUp, iota, Pos.inA, Pos.inB, e]

/-- The claim of Step 1: `ι_o⁻¹(K₀) = K = H V' × H V'` for every `o`. -/
theorem comap_iota (hd : 1 ≤ d) (first : Bool) (o : Regs c b d → ZMod 2) :
    ((Subgroup.pi Set.univ fun _ => h.given first).comap (pairUp Γ _)).comap (iota o) = h.pulled first := by
  refine le_antisymm ?_ ?_
  · rintro ⟨g, g'⟩ hg
    let p : Fin (n₀ c b d) := ⟨0, by unfold n₀; positivity⟩
    have at' (p) {x : Γ × Γ} (e : pairUp Γ _ (iota o (g, g')) p = x) : x ∈ h.given first := e ▸ hg p trivial
    have m : g ∈ H ⊔ _ := h.mem_of_given_one ((pairUp_iota o g g' (.Y p)).imp (at' _) (at' _))
    exact ⟨m, h.mem_of_given m ((pairUp_iota o g g' (.X p)).imp (at' _) (at' _))⟩
  · rintro ⟨g, g'⟩ ⟨hg, hg'⟩ p -
    replace hg : g ∈ H ⊔ _ := hg
    replace hg' : g' ∈ H ⊔ _ := hg'
    refine h.pulled_le_given first (Set.mem_of_mem_of_subset (pairUp_iota o g g' p) ?_)
    split <;> simp [Set.insert_subset_iff, pulled, Subgroup.mem_prod, one_mem, hg, hg']

include h in
private theorem between (first : Bool) :
    (if first then q.V₃ else q.V₂).Normal ∧ (if first then q.V₃ else q.V₂) ≤ q.V₁ := by
  cases first
  exacts [⟨h.lower.normal, h.le⟩, ⟨h.lower.normal', h.lower.le.trans h.le⟩]

/-- `K ∇(V, V₁) = (H × H) ∇(V, V₁)` -/
theorem pulled_sup (first : Bool) : h.pulled first ⊔ nabla h.upper = H.prod H ⊔ nabla h.upper := by
  obtain ⟨n, le⟩ := h.between first
  exact le_antisymm
    (sup_le ((prod_sup_le n).trans (sup_le_sup_left ((Subgroup.prod_mono le le).trans (prod_le_nabla _)) _))
    le_sup_right) (sup_le_sup_right (Subgroup.prod_mono le_sup_left le_sup_left) _)

/-- `K ∩ ∇(V, V₁) = V' × V'`, as `H ∩ V = 1`. -/
private theorem pulled_inf (first : Bool) :
    h.pulled first ⊓ nabla h.upper = (if first then q.V₃ else q.V₂).prod (if first then q.V₃ else q.V₂) := by
  obtain ⟨n, le⟩ := h.between first
  have m {g} := h.mem_of_mem_sup (g := g) n (le.trans h.upper.le)
  exact le_antisymm (fun g hg => ⟨m hg.1.1 hg.2.1, m hg.1.2 hg.2.2.1⟩)
    (le_inf (Subgroup.prod_mono le_sup_right le_sup_right) ((Subgroup.prod_mono le le).trans (prod_le_nabla _)))

/-- (37.3): `𝖼 = |V| |V₁| / (|V'|² 2^w_W)`, … -/
private theorem cst_eq_card (first : Bool) :
    cst (h.pulled first) (nabla h.upper) (Finset.univ : Finset (Regs c b d → ZMod 2)) =
      Nat.card q.V * Nat.card q.V₁ / (Nat.card (if first then q.V₃ else q.V₂ :) ^ 2 * 2 ^ wW c b d) := by
  rw [cst, h.pulled_inf, card_nabla, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Finset.card_univ,
    Fintype.card_fun, card_regs, ZMod.card, sq]
  norm_cast

/-- … that is, `2^(6 μ_c + 4 μ_b - w_W)` in the first case and `2^(2 μ_c + 4 μ_b - w_W)` in the second. -/
theorem cst_eq [Finite Γ] (first : Bool) :
    cst (h.pulled first) (nabla h.upper) (Finset.univ : Finset (Regs c b d → ZMod 2)) =
      2 ^ (((if first then 6 * c + 4 * b else 2 * c + 4 * b : ℕ) : ℤ) - wW c b d) := by
  rw [cst_eq_card, h.card_V, h.card_V₁, zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  have e (n : ℕ) : (16 : ℝ) ^ n = 2 ^ (4 * n) ∧ (4 : ℝ) ^ n = 2 ^ (2 * n) := by simp only [pow_mul]; norm_num
  cases first <;> simp [h.card_V₂, e] <;> field_simp <;> ring

/-- Step 2: the character `η ∘ ι_o` of `V × V` is `(η(A), η(B))`; it is trivial on `∇(V, V₁)` if and only if
`η(A) = η(B)` and `η(A)` is trivial on `V₁`. -/
theorem mem_sol_iff (η : Fam c b d) (o : Regs c b d → ZMod 2) :
    o ∈ sol (nabla h.upper) Finset.univ iota ((h.pi _).charEquiv η).1 ↔ η.Balanced o := by
  have char (z₁ z₂ : q.V) (m : iota o ((z₁, z₂) : Γ × Γ) ∈ (q.pi _).V) : ((h.pi _).charEquiv η).1 ⟨_, m⟩ =
      (h.charEquiv (η.sum (Pos.inA o))).1 z₁ * (h.charEquiv (η.sum (Pos.inB o))).1 z₂ := by
    simp only [h.charEquiv_pi, Fam.sum, charEquiv_sum, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    have := Pos.not_inA_and_inB o x
    by_cases a : Pos.inA o x <;> by_cases b : Pos.inB o x <;> simp_all [iota]
    exact map_one _
  have iff : TrivialOn ((h.pi _).charEquiv η).1 ((nabla h.upper).map (iota o)) ↔ _ := .trans
    ⟨fun t z₁ z₂ hz => (char z₁ z₂ fun x _ => ?_).symm.trans (t _ ⟨_, hz, rfl⟩), ?_⟩
    (trivial_nabla_iff h.upper (h.charEquiv (η.sum (Pos.inA o))).1 (h.charEquiv (η.sum (Pos.inB o))).1)
  · simp only [sol, Finset.mem_filter]
    rw [iff, Subtype.val_inj, h.charEquiv.injective.eq_iff, h.trivialOn_V₁_iff (h.names _)]
    exact ⟨fun ⟨_, e, t⟩ => ⟨t.1, e ▸ t.1, congrArg _ e, t.2, e ▸ t.2⟩,
      fun t => ⟨by simp, Prod.ext t.eq (t.zeroA.trans t.zeroB.symm), t.lowA, t.zeroA⟩⟩
  · simp only [iota, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs <;> simp
  · rintro t ⟨_, m⟩ ⟨z, hz, rfl⟩
    exact (char ⟨_, hz.1⟩ ⟨_, hz.2.1⟩ m).trans (t _ _ hz)

/-- `K' ∩ (V × V)` is `∇(V₂, V₃)` in the first case and `V₂ × V₂` in the second. -/
private theorem mem_given_iff {first : Bool} {z : Γ × Γ} (h₁ : z.1 ∈ q.V) (h₂ : z.2 ∈ q.V) :
    z ∈ h.given first ↔ z ∈ if first then nabla h.lower else q.V₂.prod q.V₂ := by
  cases first
  · have e {g} := h.mem_of_mem_sup (g := g) h.lower.normal (h.le.trans h.upper.le)
    exact ⟨fun m => ⟨e m.1 h₁, e m.2 h₂⟩, fun m => ⟨Subgroup.mem_sup_right m.1, Subgroup.mem_sup_right m.2⟩⟩
  · have one {k w : Γ} (hk : k ∈ H) (hw : w ∈ q.V₂) (m : k * w ∈ q.V) : k = 1 :=
      h.disjoint.le ⟨hk, (q.V.mul_mem_cancel_right (h.upper.le (h.le hw))).1 m⟩
    refine ⟨fun m => ?_, Subgroup.mem_sup_right⟩
    obtain ⟨k, hk, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 m
    rwa [show k = 1 from Prod.ext (one hk.1 hw.1 h₁) (one hk.2 hw.2.1 h₂), one_mul]

private theorem trivial_given_iff (first : Bool) (ξ ξ' : Sg (Fin c) (Fin b)) :
    (∀ z z' : q.V, ((z, z') : Γ × Γ) ∈ h.given first → (h.charEquiv ξ).1 z * (h.charEquiv ξ').1 z' = 1) ↔
      if first then low ξ.1 = low ξ'.1 else low ξ.1 = 0 ∧ low ξ'.1 = 0 := by
  have le : q.V₂ ≤ q.V := h.le.trans h.upper.le
  have m (z z' : q.V) := h.mem_given_iff (first := first) (z := (z, z')) z.2 z'.2
  simp only [m]
  cases first
  · simp only [← h.trivialOn_V₂_iff]
    exact ⟨fun t =>
      ⟨fun z hz => by simpa using t z 1 ⟨hz, one_mem _⟩, fun z hz => by simpa using t 1 z ⟨one_mem _, hz⟩⟩,
      fun t z z' hz => by rw [t.1 z hz.1, t.2 z' hz.2, mul_one]⟩
  · have := trivial_nabla_iff h.lower ((h.charEquiv ξ).1.comp (Subgroup.inclusion le))
      ((h.charEquiv ξ').1.comp (Subgroup.inclusion le))
    rw [ite_eq_left rfl, ← h.eq_on_V₂_iff (h.names _) (h.names _)]
    exact ⟨fun t z hz => DFunLike.congr_fun (this.1 fun z z' => t ⟨z, le z.2⟩ ⟨z', le z'.2⟩).1 ⟨z, hz⟩, fun t z z' hz =>
      this.2 ⟨MonoidHom.ext fun v => t _ v.2, fun v => (h.charEquiv ξ).2 ⟨v, le v.2⟩⟩ ⟨z, hz.1⟩ ⟨z', hz.2.1⟩ hz⟩

private theorem trivialOn_given_iff (first : Bool) (η : Fam c b d) : TrivialOn ((h.pi _).charEquiv η).1
    ((Subgroup.pi Set.univ fun _ => h.given first).comap (pairUp Γ _)) ↔ η.InE first := by
  have two {M : Type} [CommMonoid M] (f : ZMod 2 → M) : ∏ j, f j = f 0 * f 1 := Fin.prod_univ_two f
  have e : η.InE first ↔ ∀ p, if first then low (η.at (p, 0)).1 = low (η.at (p, 1)).1 else
      low (η.at (p, 0)).1 = 0 ∧ low (η.at (p, 1)).1 = 0 := by
    cases first
    · exact Prod.forall.trans (forall_congr' fun _ => Fin.forall_fin_two)
    · rfl
  simp only [e, ← trivial_given_iff h, TrivialOn, h.charEquiv_pi, Fintype.prod_prod_type, two]
  refine ⟨fun t p z z' hz => ?_, fun t v hv => Finset.prod_eq_one fun p _ => t p _ _ (hv p trivial)⟩
  let v (x : Regs c b d × ZMod 2) : q.V := if x.1 = p then if x.2 = 0 then z else z' else 1
  have := t ⟨fun x => v x, fun x _ => (v x).2⟩ fun p' _ => by
    by_cases e : p' = p <;> simp [v, pairUp, e, hz, ← Prod.one_eq_mk]
  rw [Fintype.prod_eq_single p fun p' e => by simp only [Subtype.coe_eta, v, ite_eq_right e, map_one, mul_one]] at this
  simpa [v] using this

/-- `V₃^𝓘 ⊆ K'^𝒫` -/
private theorem pi_le_given (first : Bool) :
    (q.pi (Regs c b d × ZMod 2)).V₃ ≤ (Subgroup.pi Set.univ fun _ => h.given first).comap (pairUp Γ _) :=
  have le : q.V₃ ≤ H ⊔ if first then q.V₃ else q.V₂ := le_sup_of_le_right (by cases first; exacts [h.lower.le, le_rfl])
  fun _ hg _ _ => h.pulled_le_given first ⟨le (hg _ trivial), le (hg _ trivial)⟩

variable [Finite Γ] {first : Bool} {Δ : Representation (Regs c b d → Γ × Γ) Y} {Φ : Y → ℂ}
  (hΦ : Hides Δ (.pi Set.univ fun _ => h.given first) Φ)
include hΦ

omit [Finite Γ] in
/-- Step 1: the hypotheses of Lemma 32.6. -/
theorem selection (hd : 1 ≤ d) : Selection (Δ.comp (pairUp Γ _))
    ((Subgroup.pi Set.univ fun _ => h.given first).comap (pairUp Γ _)) Φ (q.pi _).V (q.pi _).V₃ (nabla h.upper)
      Finset.univ iota (h.pulled first) := by
  refine ⟨hΦ.comp _, (h.pi _).abelianOver, h.pi_le_given first, inferInstance, Finset.univ_nonempty,
    fun o _ u hu x _ => ?_, fun o _ => h.comap_iota hd first o⟩
  change ite _ _ _ ∈ q.V
  split_ifs
  exacts [hu.1, hu.2.1, one_mem _]

open Classical in
/-- By Lemma 32.5 (a), `Φ` is the sum of the vectors `Φ_η`, of equal norms, over `ℰ`. -/
theorem nsq_proj_eq (η : Fam c b d) : nsq (proj (Δ.comp (pairUp Γ _)) ((h.pi _).charEquiv η).1 *ᵥ Φ) =
    if η.InE first then (Nat.card {η : Fam c b d // η.InE first} : ℝ)⁻¹ else 0 := by
  have hΦ' := hΦ.comp (pairUp Γ _)
  have total := sum_nsq_proj hΦ' (h.pi _).abelianOver (h.pi_le_given first)
  have norm (η : Fam c b d) :=
    (components hΦ' (h.pi _).abelianOver (h.pi_le_given first)).2.2.2 ((h.pi _).charEquiv η)
  simp only [trivialOn_given_iff] at norm
  have equal (η : Fam c b d) : nsq (proj (Δ.comp (pairUp Γ _)) ((h.pi _).charEquiv η).1 *ᵥ Φ) =
      if η.InE first then _ else 0 :=
    if inside : η.InE first then ((norm η).1 inside).trans (ite_eq_left inside).symm
    else (Ket.nsq_eq_zero_iff.2 ((norm η).2 inside)).trans (ite_eq_right inside).symm
  simp only [← (h.pi _).charEquiv.sum_comp, equal] at total ⊢
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Nat.subtype_card (p := fun η : Fam c b d => η.InE first) _ (by simp)] at total
  rw [eq_inv_of_mul_eq_one_right total]

/-- Proposition 37.12 for any state that hides `K'^𝒫`. -/
theorem within_stageOp (hd : 1 ≤ d) : Stab.Within (stageRep Δ) (H.prod H ⊔ nabla h.upper) (delta d)
    (stageOp d q.φ Δ *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ Φ) := by
  classical
  let e := (h.pi (Regs c b d × ZMod 2)).charEquiv
  have inE {η : Fam c b d} (ne : proj (Δ.comp (pairUp Γ _)) (e η).1 *ᵥ Φ ≠ 0) : η.InE first :=
    (h.trivialOn_given_iff ..).1 <| by_contra fun t => ne <|
      ((components (h.selection hΦ hd).hides (h.pi _).abelianOver (h.selection hΦ hd).le).2.2.2 _).2 t
  have sel : IsSelection (Δ.comp (pairUp Γ _)) Φ (nabla h.upper) Finset.univ iota (h.pulled first) e Fam.select
      fun o χ => Fam.amp (e.symm χ) o := by
    refine .of_flagged Fam.isUnitary_select (e.surjective.forall.2 fun η ne o => ?_)
      fun η _ => by simpa using Fam.flagged_select hd η
    simp only [Equiv.symm_apply_apply]
    exact ⟨Fam.amp_nonneg, Real.le_sqrt_of_sq_le (h.cst_eq first ▸ (inE ne).amp_sq_le hd),
      fun t => by_contra fun t' => t ((h.mem_sol_iff ..).2 (Fam.balanced_of_amp_ne_zero hd t'))⟩
  have flag : flagProb (Δ.comp (pairUp Γ _)) Φ (fun o χ => Fam.amp (e.symm χ) o) ≤ 8 * (2 ^ d : ℝ)⁻¹ := by
    refine le_of_eq_of_le ?_ (Fam.expect_flag (c := c) (b := b) hd first)
    change ∑ χ : Chars _ _, nsq _ * _ = _
    simp only [← e.sum_comp, e, h.nsq_proj_eq hΦ, Equiv.symm_apply_apply, ite_mul, zero_mul,
      ← Finset.sum_filter, ← Finset.mul_sum]
    rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, Nat.subtype_card _ fun _ => Finset.mem_filter_univ _]
  refine (h.pulled_sup first ▸ within_associated (h.selection hΦ hd) ((h.pi _).isSplit _) sel).mono ?_
  calc √(2 * flagProb _ Φ _) ≤ √(2 * (8 * (2 ^ d : ℝ)⁻¹)) := by gcongr
    _ = 4 * 2 ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), mul_mul_mul_comm, ← Real.rpow_add two_pos,
        add_halves, Real.rpow_neg zero_le_two, Real.rpow_natCast]
      ring

end Quad.Valid

end QL.Four
