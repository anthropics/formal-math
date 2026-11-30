/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.ClassState
public import QLStatement.P01.Lemmas.Groups.Examples
public import QL.P01.Sieve.Group.Layer
public import QLStatement.P01.Side.ClassExample
import QL.P01.Stab.Conversion.Staged
import QL.P01.Part1.Written.PrepState

/-! # The examples of Sections 2, 3 and 4

As in `QL.Sieve`, the map `X` with the matrix `x` is `x * G` in the basis `(e_i)`, and `Gamma G k` is `Γ` for
`κ = k + 1`. -/

public section

namespace QL.Part1

open Matrix QL.Sieve F2 QL.Sieve.Gamma
open scoped Pointwise

/-! ## Rank one -/

theorem isForm_one {g : ℤ} (hg : 1 ≤ g) : Matrix.PosDef !![g] := by
  refine posDef_iff_quad.2 ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun y hy => ?_⟩
  have h0 : y 0 ≠ 0 := fun h => hy (funext fun i => by fin_cases i; exact h)
  have e : quad !![g] y = g * y 0 ^ 2 := by simp [quad_apply, dotProduct, mulVec]; ring
  rw [e]
  positivity

/-- PAPER. Example 2.6. Here `e = Pi.single 0 1`, and `e'` is `e^*`, the vector with `b(e, e^*) = 1`. -/
theorem rank_one {g : ℤ} (hg : 1 ≤ g) {e' : Fin 1 → ℚ} (he : (ratM !![g]).bilin (Pi.single 0 1) e' = 1) :
    (∀ y, y ∈ Pair.dualLat !![g] ↔ ∃ n : ℤ, y = n • e') ∧ Pi.single 0 1 = g • e' ∧
    {h : Matrix (Fin 1) (Fin 1) ℤ | hᵀ * !![g] * h = !![g]} = {1, -1} ∧
    (∀ x : ℤ, ratM (!![x] * !![g]) *ᵥ e' = x • Pi.single 0 1 ∧ x • Pi.single 0 1 = (x * g) • e' ∧
      1 + 2 • (!![x] * !![g]) = (1 + 2 * g * x) • 1) ∧
    ((∀ y ∈ Pair.dualLat !![g], (ratM (-1) - 1) *ᵥ y ∈ (2 : ℤ) • ℤ^1) ↔ g = 1) ∧
    (g = 1 ↔ ∃ u, quad !![g] u = 1) := by
  have g0 : (g : ℚ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  have he : (g : ℚ) * e' 0 = 1 := by simpa [bilin_apply, mulVec, dotProduct] using he
  have dual y : y ∈ Pair.dualLat !![g] ↔ ∃ n : ℤ, y = n • e' := by
    rw [Pair.mem_sharp_std]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := h (Pi.single 0 1)
      refine ⟨n, funext fun i => ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim ..
      have : y 0 * g = n := by simpa [bilin_apply, mulVec, dotProduct, ratV] using hn
      simp only [Pi.smul_apply, zsmul_eq_mul]
      linear_combination -y 0 * he + e' 0 * this
    · rintro ⟨n, rfl⟩ u
      refine ⟨n * u 0, ?_⟩
      simp [bilin_apply, mulVec, dotProduct]
      linear_combination n * u 0 * he
  have form (x : ℤ) : 1 + 2 • (!![x] * !![g]) = (1 + 2 * g * x) • 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp
    ring
  refine ⟨dual, ?_, ?_, fun x => ⟨?_, ?_, form x⟩, fixesModTwo_iff.trans ⟨?_, ?_⟩,
    ⟨fun h => ⟨Pi.single 0 1, ?_⟩, fun ⟨u, hu⟩ => ?_⟩⟩
  · ext i
    fin_cases i
    simp [he]
  · ext h
    simp [← Matrix.ext_iff, mul_apply, ← mul_self_eq_one_iff, mul_right_comm _ g, mul_left_eq_self₀]
    omega
  · ext i
    fin_cases i
    simp [mulVec, dotProduct, mul_assoc, he]
  · ext i
    fin_cases i
    simp [mul_assoc, he]
  · rintro ⟨X, hX, e⟩
    obtain ⟨x, rfl⟩ := (mem_nn (isForm_one hg)).1 hX
    rw [sub_eq_iff_eq_add', show x = !![x 0 0] by ext i j; fin_cases i; fin_cases j; rfl, form] at e
    have : -1 = 1 + 2 * g * x 0 0 := by simpa using congrFun₂ e 0 0
    exact Int.eq_one_of_mul_eq_one_right (b := -x 0 0) (by omega) (by linarith)
  · rintro rfl
    exact ⟨_, (mem_nn (isForm_one hg)).2 ⟨!![-1], rfl⟩, by decide⟩
  · simp [quad_apply, h, mulVec, dotProduct]
  · have : g * (u 0 * u 0) = 1 := by simpa [quad_apply, mulVec, dotProduct, mul_left_comm] using hu
    exact Int.eq_one_of_mul_eq_one_right (by omega) this

/-! ## Rank two -/

namespace RankTwo

private theorem quad_eq {R : Type} [CommRing R] (y : Fin 2 → R) :
    quad (G.map Int.cast) y = (2 * y 0 + y 1) ^ 2 + (y 0 + y 1) ^ 2 := by
  simp [quad_apply, dotProduct, mulVec]; ring

theorem isForm : Matrix.PosDef G := by
  refine posDef_iff_quad.2 ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun y hy => ?_⟩
  rw [show quad G y = _ from quad_eq y]
  by_contra! h
  have h1 : 2 * y 0 + y 1 = 0 := by nlinarith [sq_nonneg (2 * y 0 + y 1), sq_nonneg (y 0 + y 1)]
  have h2 : y 0 + y 1 = 0 := by nlinarith [sq_nonneg (2 * y 0 + y 1), sq_nonneg (y 0 + y 1)]
  exact hy (funext fun i => by fin_cases i <;> simp <;> linarith)

private theorem unit_cases {y : Fin 2 → ℤ} (h : quad G y = 1) : y ∈ ({u, -u, v, -v} : Finset _) := by
  have e := quad_eq y
  rw [show G.map (Int.cast : ℤ → ℤ) = G from rfl, h] at e
  obtain ⟨p, q, rfl⟩ : ∃ p q, y = ![p - q, 2 * q - p] :=
    ⟨2 * y 0 + y 1, y 0 + y 1, funext fun i => by fin_cases i <;> simp <;> ring⟩
  replace e : p ^ 2 + q ^ 2 = 1 := by simp at e; linear_combination -e
  have : -1 ≤ p ∧ p ≤ 1 ∧ -1 ≤ q ∧ q ≤ 1 := ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨_, _, _, _⟩ := this
  interval_cases p <;> interval_cases q <;> first | decide | omega

/-- The map with `u ↦ a` and `v ↦ b`. -/
private def mapTo (a b : Fin 2 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ := (of ![2 • a + b, a + b])ᵀ

private def isos : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
  {mapTo u v, mapTo u (-v), mapTo (-u) v, mapTo (-u) (-v), mapTo v u, mapTo v (-u), mapTo (-v) u, mapTo (-v) (-u)}

private theorem mem_Orth_iff {h : Matrix (Fin 2) (Fin 2) ℤ} : h ∈ Orth G ↔ h ∈ isos := by
  refine ⟨fun hh => ?_, fun hh => mem_Orth.2 (by revert h; decide)⟩
  have p (x y) : G.bilin (h *ᵥ x) (h *ᵥ y) = G.bilin x y :=
    (sesq_mulVec (.id ℤ) G h x y).trans (congrArg (bilin · x y) (mem_Orth.1 hh))
  have e : h = mapTo (h *ᵥ u) (h *ᵥ v) := by
    ext i j; fin_cases j <;> simp [mapTo, mulVec, dotProduct] <;> ring
  have h1 := unit_cases (p u u)
  have h2 := unit_cases (p v v)
  have h3 : G.bilin (h *ᵥ u) (h *ᵥ v) = 0 := p u v
  rw [e]
  generalize h *ᵥ u = a, h *ᵥ v = b at h1 h2 h3
  revert b
  revert a
  decide

private theorem mem_four_iff {x : Matrix (Fin 2) (Fin 2) ℤ} : 1 + 2 • (x * G) ∈ Orth G ↔ x ∈ four := by
  refine ⟨fun h => ?_, fun hx => mem_Orth.2 (by revert x; decide)⟩
  obtain ⟨y, hy, e⟩ := (by decide : ∀ h ∈ isos, (h - 1) 1 0 % 2 = 0 → ∃ y ∈ four, h = 1 + 2 • (y * G)) _
    (mem_Orth_iff.1 h) (by simp [-nsmul_eq_mul])
  rwa [one_add_injective isForm e]

/-- PAPER. Example 2.7, first part (the rest: `group`, `eight`): the vectors `u` and `v`, and the isometries of the form
`1 + 2X`. -/
theorem isometries :
    (quad G u = 1 ∧ quad G v = 1 ∧ G.bilin u v = 0) ∧ Pair.dualLat G = integerVectors _ ∧
    (∃ U, IsUnit U.det ∧ Uᵀ * G * U = 1) ∧
    (∀ y, (1 + 2 • (-vecMulVec u u * G)) *ᵥ y = y - (2 * G.bilin y u) • u) ∧
    (∀ y, (1 + 2 • (-vecMulVec v v * G)) *ᵥ y = y - (2 * G.bilin y v) • v) ∧
    Set.BijOn (fun x => 1 + 2 • (x * G)) four {h | hᵀ * G * h = G ∧ ∃ X ∈ nn G, h - 1 = 2 • X} ∧ four.card = 4 ∧
    -vecMulVec u u = !![-1, 1; 1, -1] ∧ -vecMulVec v v = !![-1, 2; 2, -4] ∧
    ratM !![-2, 3; 3, -5] = -(ratM G)⁻¹ ∧ 1 + 2 • (!![-2, 3; 3, -5] * G) = (-1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have inv : (ratM G)⁻¹ = ratM !![2, -3; -3, 5] := inv_eq_left_inv (by
    rw [← Matrix.map_mul, show !![2, -3; -3, 5] * G = 1 by decide]; simp)
  have refl (w y : Fin 2 → ℤ) : (1 + 2 • (-vecMulVec w w * G)) *ᵥ y = y - (2 * G.bilin y w) • w := by
    rw [add_mulVec, one_mulVec, smul_mulVec, Matrix.neg_mul, neg_mulVec, vecMulVec_mul_mulVec isForm]
    module
  refine ⟨by decide, le_antisymm (fun y hy => ?_) Pair.std_le_sharp, ⟨!![1, -1; -1, 2], by simp, by decide⟩, refl u,
    refl v, ⟨fun x hx => ⟨mem_four_iff.2 hx, _, (mem_nn isForm).2 ⟨x, rfl⟩, add_sub_cancel_left ..⟩, ?_, ?_⟩,
    by decide, by decide, by decide, ?_, by decide⟩
  · obtain ⟨n, rfl⟩ := (Pair.mem_dualLat isForm).1 hy
    rw [inv, ← castVec_mulVec]
    exact Pair.ratV_mem_std _
  · simp only [Set.InjOn, Finset.mem_coe]
    decide
  · rintro _ ⟨h, X, hX, e⟩
    obtain rfl := sub_eq_iff_eq_add'.1 e
    obtain ⟨x, rfl⟩ := (mem_nn isForm).1 hX
    exact ⟨x, mem_four_iff.1 h, rfl⟩
  · rw [inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp

/-- PAPER. Example 2.7, second part: `Γ` and `H` for `κ = 3`. -/
theorem group :
    Nat.card (Gamma G 2) = 256 ∧ (¬ ∀ x y : Gamma G 2, x * y = y * x) ∧
    signs G 2 = ofInt G 2 '' four ∧
    four.image (·.map (Int.cast : ℤ → ZMod 2)) = fourMod ∧ fourMod.card = 4 ∧
    (∃ S : Submodule (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)), ∀ z, z ∈ S ↔ z ∈ fourMod) ∧
    (∀ z ∈ fourMod, ∃! h, h ∈ signs G 2 ∧ mod2 h = z) ∧
    ofInt G 2 (-vecMulVec u u) = ofInt G 2 (!![1, 1; 1, 1] + 2 • !![1, 0; 0, 1]) ∧
    ofInt G 2 (-vecMulVec v v) = ofInt G 2 (!![1, 0; 0, 0] + 2 • !![1, 1; 1, 0]) := by
  have H : (hidden 2 isForm : Set (Gamma G 2)) = ofInt G 2 '' four := by
    simp only [← (bijOn_ofInt isForm one_le_two).image_eq, mem_four_iff, Finset.setOfPred_mem]
  refine ⟨card_gamma, fun h => absurd (h (ofInt G 2 !![1, 0; 0, 0]) (ofInt G 2 !![0, 1; 0, 0])) (by decide),
    H, by decide, by decide, ⟨⟨⟨⟨fourMod, ?_⟩, (by decide : 0 ∈ fourMod)⟩, ?_⟩, fun _ => .rfl⟩, ?_,
    Gamma.ext (by decide), Gamma.ext (by decide)⟩
  · simp only [Finset.mem_coe]
    decide
  · simp only [Finset.mem_coe]
    decide
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := (by decide : ∀ z ∈ fourMod, ∃ x ∈ four, mod2 (ofInt G 2 x) = z) z hz
    refine ⟨_, ⟨H.ge ⟨x, hx, rfl⟩, rfl⟩, fun _ ⟨hy, e⟩ => ?_⟩
    obtain ⟨y, hy', rfl⟩ := H.le hy
    rw [(by decide : ∀ y ∈ four, ∀ x ∈ four, mod2 (ofInt G 2 y) = mod2 (ofInt G 2 x) → y = x) y hy' x hx e]

/-- PAPER. Example 2.7, last sentence. -/
theorem eight : let O : Set (Matrix (Fin 2) (Fin 2) ℤ) := {h | hᵀ * G * h = G}
    O.ncard = 8 ∧ {h ∈ O | h.mulVec '' {u, -u} = {v, -v} ∧ h.mulVec '' {v, -v} = {u, -u}}.ncard = 4 ∧
    ∀ h ∈ O, h.mulVec '' {u, -u} = {v, -v} → ¬ ∃ X ∈ nn G, h - 1 = 2 • X := by
  intro O
  rw [show O = isos from Set.ext fun _ => mem_Orth_iff]
  have e (h : Matrix (Fin 2) (Fin 2) ℤ) (a b : Fin 2 → ℤ) :
      h.mulVec '' {a, -a} = {b, -b} ↔ ({h *ᵥ a, h *ᵥ -a} : Finset _) = {b, -b} := by
    simp [← Finset.coe_inj]
  simp only [e, Finset.mem_coe]
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.ncard_coe_finset]
    decide
  · rw [← Finset.coe_filter, Set.ncard_coe_finset]
    decide
  · rintro _ h h' ⟨X, hX, e⟩
    obtain rfl := sub_eq_iff_eq_add'.1 e
    obtain ⟨x, rfl⟩ := (mem_nn isForm).1 hX
    exact (by decide : ∀ x ∈ four, ({(1 + 2 • (x * G)) *ᵥ u, (1 + 2 • (x * G)) *ᵥ -u} : Finset _) ≠ {v, -v}) x
      (mem_four_iff.1 (mem_Orth_iff.2 h)) h'

/-- PAPER. Section 1.3, Scope: in general the hidden subgroup does not correspond to all isometries of `J`: no element
of `Γ` acts on `J^♯ / 2^κ J` as `h` does. -/
theorem exists_not_induced : ∃ h, hᵀ * G * h = G ∧
    ∀ (k : ℕ) x (γ : Classes G (k + 1) ≃ₗ[ℤ] Classes G (k + 1)), InducedBy γ (1 + 2 • (x * G)) → ¬InducedBy γ h := by
  refine ⟨!![-1, 0; 3, 1], by decide, fun k x γ acts induced => ?_⟩
  have image {A} (hA : InducedBy γ A) := hA (G *ᵥ ![1, 0]) (G *ᵥ A *ᵥ ![1, 0]) (by
    rw [ofDual_mulVec isForm, ofDual_mulVec isForm, ← castVec_mulVec])
  obtain ⟨n, hn⟩ := (Submodule.Quotient.eq _).1 ((image induced).symm.trans (image acts))
  rw [mulVecLin_apply, smul_mulVec, ← mulVec_smul, ← mulVec_sub, ← sub_mulVec, ← smul_mul_assoc] at hn
  have entry := congrFun (mulVec_injective_of_isUnit (isUnit_iff_isUnit_det _ |>.2 (by decide)) hn) 1
  simp [mulVec, dotProduct, mul_apply, pow_succ', mul_assoc, -nsmul_eq_mul] at entry
  omega

end RankTwo

/-! ## The class state in rank one -/

namespace RankOne

open Crypto Crypto.Quantum QL.Ket

theorem isForm : Matrix.PosDef G := isForm_one le_rfl

private def el (a : ZMod 4) : Gamma G 2 := ⟨of fun _ _ => a⟩

private theorem forall_el {p : Gamma G 2 → Prop} : (∀ x, p x) ↔ ∀ a, p (el a) :=
  ⟨fun h _ => h _, fun h x => by
    convert h (x.mat 0 0)
    ext i j; fin_cases i; fin_cases j; rfl⟩

/-- `x ↦ 1 + 2x` is a homomorphism. -/
@[expose] def toRes : Gamma G 2 →* ZMod 8 where
  toFun := unit
  map_one' := by decide
  map_mul' := by simp only [forall_el]; decide

/-- `Γ` acts on the residues modulo `8` by multiplication. -/
scoped instance : MulAction (Gamma G 2) (ZMod 8) := .compHom _ toRes

/-- The residue modulo `8` that represents a class in `J^♯ / 8 J`. -/
@[expose] def res : Cls G 3 →+ ZMod 8 :=
  QuotientAddGroup.lift _ ((Int.castAddHom _).comp (Pi.evalAddMonoidHom _ 0)) <| by
    rintro _ ⟨a, rfl⟩
    simp [dotProduct, show (8 : ZMod 8) = 0 from rfl]

theorem res_mk (y : Fin 1 → ℤ) : res (Submodule.Quotient.mk y) = y 0 := rfl

/-- The representation on the register of the residue. -/
abbrev Δ : Representation (Gamma G 2) (ZMod 8) := permRep _ _

private theorem times_eq (g : Gamma G 2) : times g = Δ.act g := rfl

/-- Example 3.6: `x ↦ 1 + 2x` is an isomorphism of `Γ` onto the units modulo `8`, and on `J^♯ / 8 J = ℤ / 8` the group
acts by multiplication. -/
theorem units : (∀ x : ℤ, toRes (ofInt G 2 !![x]) = 1 + 2 * x) ∧
    (∃ e : Gamma G 2 ≃* (ZMod 8)ˣ, ∀ x, e x = toRes x) ∧ Set.range (Units.val : (ZMod 8)ˣ → _) = {1, 3, 5, 7} ∧
    Function.Bijective res ∧ ∀ (x : Gamma G 2) (a : Cls G 3), res (x • a) = toRes x * res a := by
  refine ⟨fun x => ?_, ⟨.ofBijective toRes.toHomUnits ⟨fun x y e => ?_, fun w => ?_⟩, fun _ => rfl⟩, ?_,
    ⟨(injective_iff_map_eq_zero _).2 ?_, fun a => ?_⟩, ?_⟩
  · obtain ⟨c, hc⟩ := ofInt_eq_iff.1 (ofInt_lift (ofInt G 2 !![x]))
    have := congrArg (fun a : ℤ => (1 + 2 * a : ZMod 8)) (congrFun₂ hc 0 0)
    simp [← mul_assoc, mul_add, -zsmul_eq_mul, show (2 * 4 : ZMod 8) = 0 from rfl] at this
    simpa [toRes, unit, lift] using this.symm
  · replace e : toRes x = toRes y := congrArg Units.val e
    revert x y
    simp only [forall_el]
    decide
  · obtain ⟨a, ha⟩ := (by decide : ∀ w : (ZMod 8)ˣ, ∃ a, toRes (el a) = w) w
    exact ⟨_, Units.ext ha⟩
  · ext a
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert a
    decide
  · rintro ⟨y⟩ h
    obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (y 0) 8).1 h
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨fun _ => c, funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim ..
      simp [mulVec, dotProduct, hc]⟩
  · obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨Submodule.Quotient.mk fun _ => n, rfl⟩
  · rintro x ⟨y⟩
    nth_rw 1 [← x.ofInt_lift]
    rw [Submodule.Quotient.quot_mk_eq_mk, ofInt_smul_mk, res_mk, res_mk]
    simp [mulVec, vecMul, dotProduct, toRes, unit, lift]

private theorem act_ket (g : Gamma G 2) (a : ZMod 8) : Δ.act g *ᵥ ket a = ket (toRes g * a) :=
  funMatrix_mulVec_single ..

private theorem half : star (√2 : ℂ)⁻¹ * ((√2 : ℂ)⁻¹ * 2) = 1 := by
  have : (√2 : ℂ) * √2 = 2 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; simp
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← mul_assoc, ← mul_inv, this, inv_mul_cancel₀ two_ne_zero]

private theorem braket_add (a b c d : ZMod 8) : braket (ket a + ket b) (ket c + ket d) =
    ((if a = c then 1 else 0) + (if a = d then 1 else 0) +
      ((if b = c then 1 else 0) + if b = d then 1 else 0) : ℕ) := by
  simp only [braket, star_add, add_dotProduct, dotProduct_add]
  simp only [← braket.eq_1, braket_ket]
  push_cast
  ring

/-- Example 3.6, last sentence. -/
theorem act_Θ (g : Gamma G 2) : (toRes g = 1 ∨ toRes g = 7 → Δ.act g *ᵥ Θ = Θ) ∧
    (toRes g = 3 ∨ toRes g = 5 → Δ.act g *ᵥ Θ = (√2 : ℂ)⁻¹ • (ket 3 + ket 5)) ∧
    braket Θ ((√2 : ℂ)⁻¹ • (ket 3 + ket 5)) = 0 := by
  simp only [Θ, mulVec_smul, mulVec_add, act_ket, braket_smul_left, braket_smul_right, braket_add]
  refine ⟨?_, ?_, by simp +decide⟩ <;> rintro (h | h) <;> rw [h]
  exacts [rfl, congrArg _ (add_comm ..), rfl, congrArg _ (add_comm ..)]

/-- Example 4.5: `Γ_1 = {1, 5}` and `H = {1, 7}`, so that `H Γ_1 = Γ`. -/
theorem subgroups : (∀ g, g ∈ layer G 2 1 ↔ toRes g = 1 ∨ toRes g = 5) ∧
    (∀ g, g ∈ hidden 2 isForm ↔ toRes g = 1 ∨ toRes g = 7) ∧ upTo 2 isForm 1 = ⊤ := by
  have h1 : ∀ g, g ∈ layer G 2 1 ↔ toRes g = 1 ∨ toRes g = 5 := by
    simp only [mem_layer, forall_el]
    decide
  have h2 (g) : g ∈ hidden 2 isForm ↔ toRes g = 1 ∨ toRes g = 7 := by
    have o : (Orth G : Set (Matrix (Fin 1) (Fin 1) ℤ)) = {1, -1} :=
      (rank_one (g := 1) le_rfl (e' := Pi.single 0 1) (by simp [bilin_apply])).2.2.1
    rw [← SetLike.mem_coe, ← (bijOn_ofInt isForm one_le_two).image_eq]
    simp only [← SetLike.mem_coe, o]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x, rfl⟩ : ∃ a, x = !![a] := ⟨x 0 0, by ext i j; fin_cases i; fin_cases j; rfl⟩
      rw [units.1]
      refine hx.imp (fun h => ?_) fun h => ?_ <;> replace h := congrFun₂ h 0 0 <;> simp at h
      · simp [h]
      · rw [show x = -1 by omega]; rfl
    · have : g = ofInt G 2 0 ∨ g = ofInt G 2 (-1) := by
        revert g
        simp only [forall_el, Gamma.ext_iff]
        decide
      obtain rfl | rfl := this
      exacts [⟨0, .inl (by decide), rfl⟩, ⟨-1, .inr (by decide), rfl⟩]
  refine ⟨h1, h2, (Subgroup.eq_top_iff' _).2 ?_⟩
  simp only [mem_upTo, h1, h2, Gamma.ext_iff]
  decide

theorem hides_Θ : Hides Δ (hidden 2 isForm) Θ := by
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · rw [(act_Θ g).1 ((subgroups.2.1 g).1 hg), Θ, braket_smul_left, braket_smul_right, braket_add]
    simpa +decide using half
  · rw [subgroups.2.1] at hg
    rw [(act_Θ g).2.1 (by revert g; simp only [forall_el]; decide), (act_Θ g).2.2]

private theorem part_eq (η : V (1 * 1)) : part η = proj 1 Δ η *ᵥ Θ := by
  have sign : ∀ b : ZMod 2, sgn b = (-1) ^ b.val := by decide
  simp [part, component_mulVec, times_eq, sign]

/-- Example 4.5: the components `Θ_0`, `Θ_1`, and how `5` and `7` act on them. -/
theorem parts : part 0 = (2 * √2 : ℂ)⁻¹ • (ket 1 + ket 3 + ket 5 + ket 7) ∧
    part 1 = (2 * √2 : ℂ)⁻¹ • (ket 1 - ket 3 - ket 5 + ket 7) ∧
    (∀ g, toRes g = 5 → Δ.act g *ᵥ part 0 = part 0 ∧ Δ.act g *ᵥ part 1 = -part 1) ∧
    ∀ g, toRes g = 7 → Δ.act g *ᵥ part 0 = part 0 ∧ Δ.act g *ᵥ part 1 = part 1 := by
  have univ : (Finset.univ : Finset (V (1 * 1))) = {0, 1} := by decide
  have key (η) : part η = (2 * √2 : ℂ)⁻¹ • (ket 1 + ket 7 + (sgn (η ⬝ᵥ 1) : ℂ) • (ket 3 + ket 5)) := by
    rw [part_eq, show proj 1 Δ η = component Δ (digit G 2 1) η from rfl, component_mulVec,
      univ, Finset.sum_pair (by decide), (act_Θ _).1 (by decide), (act_Θ _).2.1 (by decide), Θ,
      mul_inv]
    simp only [dotProduct_zero, AddChar.map_zero_eq_one]
    module
  have h0 : part 0 = (2 * √2 : ℂ)⁻¹ • (ket 1 + ket 3 + ket 5 + ket 7) := by
    rw [key, show sgn _ = 1 by decide]
    module
  have h1 : part 1 = (2 * √2 : ℂ)⁻¹ • (ket 1 - ket 3 - ket 5 + ket 7) := by
    rw [key, show sgn _ = -1 by decide]
    module
  refine ⟨h0, h1, fun g hg => ?_, fun g hg => ?_⟩ <;>
    simp only [h0, h1, mulVec_smul, mulVec_add, mulVec_sub, act_ket, hg]
  · rw [show (5 * 1 : ZMod 8) = 5 from rfl, show (5 * 3 : ZMod 8) = 7 from rfl, show (5 * 5 : ZMod 8) = 1 from rfl,
      show (5 * 7 : ZMod 8) = 3 from rfl]
    constructor <;> module
  · rw [show (7 * 1 : ZMod 8) = 7 from rfl, show (7 * 3 : ZMod 8) = 5 from rfl, show (7 * 5 : ZMod 8) = 3 from rfl,
      show (7 * 7 : ZMod 8) = 1 from rfl]
    constructor <;> module

/-- Construction 4.3 for `i = 1` and `w = 2` copies of `Θ`; the first register holds `y`. -/
private theorem node : nodeOp 1 (fun _ => Δ) *ᵥ nodeIn (fun _ => Θ) =
      ∑ η : Fin 2 → V (1 * 1),
        tensorOfTwo (ket (leastRel η)) (tensorOfFamily fun j => tensorOfTwo (ket (η j)) (part (η j))) ∧
    (∀ η : Fin 2 → V (1 * 1), (η 0 = 0 → leastRel η = ![1, 0]) ∧ (η 0 = 1 → η 1 = 0 → leastRel η = ![0, 1]) ∧
      (η 0 = 1 → η 1 = 1 → leastRel η = ![1, 1]) ∧ leastRel η 0 • η 0 + leastRel η 1 • η 1 = 0) ∧
    ∀ g, (nodeRep fun _ => Δ).act g *ᵥ nodeOp 1 (fun _ => Δ) *ᵥ nodeIn (fun _ => Θ) =
      nodeOp 1 (fun _ => Δ) *ᵥ nodeIn fun _ => Θ := by
  have rel (η : Fin 2 → V (1 * 1)) : leastRel η 0 • η 0 + leastRel η 1 • η 1 = 0 :=
    (Fin.sum_univ_two _).symm.trans (leastRel_eq_iff.1 rfl).1.2
  have sign (g) (c : V (1 * 1) → ℂ) (h : ∀ η, Δ.act g *ᵥ part η = c η • part η)
      (hc : ∀ η : Fin 2 → V (1 * 1), ∏ j, (if leastRel η j = 1 then c (η j) else 1) = 1) :
      (nodeRep fun _ => Δ).act g *ᵥ nodeOp 1 (fun _ => Δ) *ᵥ nodeIn (fun _ => Θ) =
        nodeOp 1 (fun _ => Δ) *ᵥ nodeIn fun _ => Θ := by
    have state := Stab.centralOp_mulVec (y := leastRel) fun _ : Fin 2 => sampleOp_digit (i := 1) Δ Θ
    refine (congrArg _ state).trans (.trans ?_ state.symm)
    simp only [mulVec_sum, Stab.nodeRep_mulVec, ← part_eq]
    refine Finset.sum_congr rfl fun η _ => congrArg _ (funext fun x => .trans ?_ (one_mul _))
    rw [← hc η, tensorOfFamily_apply, tensorOfFamily_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp [tensorOfTwo_apply, h, Representation.act_one, mul_left_comm]
  have two : ∀ η : V (1 * 1), η = 0 ∨ η = 1 := by decide
  have five_fixes (g) (hg : toRes g = 5) := sign g (fun η => sgn (η ⬝ᵥ 1))
    (fun η => by
      obtain rfl | rfl := two η
      · rw [(parts.2.2.1 g hg).1, show sgn _ = 1 by decide]; simp
      · rw [(parts.2.2.1 g hg).2, show sgn _ = -1 by decide]; simp)
    fun η => by
      have relation := rel η
      generalize leastRel η = y at relation
      norm_cast
      revert η y
      decide
  have seven_fixes (g) (hg : toRes g = 7) := sign g 1
    (fun η => by obtain rfl | rfl := two η <;> simp [parts.2.2.2 g hg]) (by simp)
  have one_fixes (g) (hg : toRes g = 1) := sign g 1 (fun η => by
    rw [show g = 1 by revert g; simp only [forall_el, Gamma.ext_iff]; decide, Representation.act_one, one_mulVec,
      Pi.one_apply, one_smul]) (by simp)
  refine ⟨by simpa only [part_eq] using! Stab.centralOp_mulVec fun _ => sampleOp_digit Δ Θ,
    fun η => ⟨?_, ?_, ?_, rel η⟩, fun g => ?_⟩
  iterate 3
    simp only [leastRel_eq_iff, IsRelation]
    revert η
    decide
  have mem_product : g ∈ upTo 2 isForm 1 := subgroups.2.2 ▸ Subgroup.mem_top g
  obtain ⟨h, hh, γ, hγ, rfl⟩ := mem_upTo.1 mem_product
  rw [Representation.act_mul, ← mulVec_mulVec, ((subgroups.1 γ).1 hγ).elim (one_fixes γ) (five_fixes γ),
    ((subgroups.2.1 h).1 hh).elim (one_fixes h) (seven_fixes h)]

private theorem actions_is (j) : (actions j).Is id Δ := times_eq

private theorem converted_eq : converted = nodeOp 1 (fun _ => Δ) *ᵥ nodeIn fun _ => Θ := by
  rw [converted, Staged.mat_seq, Staged.mat_map, ← mulVec_mulVec]
  exact congrArg₂ _ (Stab.Action.Is.mat_central actions_is _)
    (Stab.fresh_mulVec (μ := 1 * 1) fun _ : Fin (1 * 1 + 1) => Θ)

/-- PAPER. Example 4.5: Construction 4.3 applies, as `Θ` hides `H = H Γ_2`. -/
theorem example_hides : ∃ Δ : Representation (Gamma G 2) (ZMod 8), Δ.act = times ∧ Hides Δ (.closure (signs G 2)) Θ :=
  ⟨Δ, rfl, closure_signs isForm ▸ hides_Θ⟩

/-- PAPER. Example 4.5: the groups; the projections `Θ_0`, `Θ_1`; how `5` and `7` act on them. -/
theorem example_parts : (∀ g, g ∈ multiples G 2 1 ↔ unit g = 1 ∨ unit g = 5) ∧
    (∀ g, g ∈ signs G 2 ↔ unit g = 1 ∨ unit g = 7) ∧ Subgroup.closure (signs G 2 ∪ multiples G 2 1) = ⊤ ∧
    part 0 = (2 * √2 : ℂ)⁻¹ • (ket 1 + ket 3 + ket 5 + ket 7) ∧
    part 1 = (2 * √2 : ℂ)⁻¹ • (ket 1 - ket 3 - ket 5 + ket 7) ∧
    (∀ g, unit g = 5 → times g *ᵥ part 0 = part 0 ∧ times g *ᵥ part 1 = -part 1) ∧
    ∀ g, unit g = 7 → times g *ᵥ part 0 = part 0 ∧ times g *ᵥ part 1 = part 1 :=
  ⟨subgroups.1, subgroups.2.1, (closure_signs_union isForm).trans subgroups.2.2, parts⟩

/-- PAPER. Example 4.5: the state, whose first register holds `y`; the values of `y`; `Γ` fixes the state. -/
theorem example_converted :
    (converted = ∑ η : Fin 2 → V (1 * 1), tensorOfTwo (ket (leastRel η)) fun x =>
      ∏ j, tensorOfTwo (ket (η j)) (part (η j)) (x j)) ∧
    (∀ η : Fin 2 → V (1 * 1), (η 0 = 0 → leastRel η = ![1, 0]) ∧ (η 0 = 1 → η 1 = 0 → leastRel η = ![0, 1]) ∧
      (η 0 = 1 → η 1 = 1 → leastRel η = ![1, 1]) ∧ leastRel η 0 • η 0 + leastRel η 1 • η 1 = 0) ∧
    ∀ g, (Stab.Action.onNode 1 (1 * 1) actions g).mat *ᵥ converted = converted := by
  refine ⟨converted_eq.trans node.1, node.2.1, fun g => ?_⟩
  rw [converted_eq]
  exact (congrArg (· *ᵥ _) (Stab.Action.Is.onNode actions_is g)).trans (node.2.2 g)

/-- PAPER. Example 3.6: `x ↦ 1 + 2x` is an isomorphism of `Γ` onto the units `{1, 3, 5, 7}` modulo `8`, which act by
multiplication; `1` and `7` fix the state, `3` and `5` map it to an orthogonal state. -/
theorem example_units : (∃ e : Gamma G 2 ≃* (ZMod 8)ˣ, ∀ x, e x = unit x) ∧
    Set.range (Units.val : (ZMod 8)ˣ → _) = {1, 3, 5, 7} ∧
    (∀ (x : Gamma G 2) (y : Fin 1 → ℤ), (((1 + 2 • (G * x.lift)) *ᵥ y) 0 : ℤ) = unit x * y 0) ∧
    (∀ g, unit g = 1 ∨ unit g = 7 → times g *ᵥ Θ = Θ) ∧
    (∀ g, unit g = 3 ∨ unit g = 5 → times g *ᵥ Θ = (√2 : ℂ)⁻¹ • (ket 3 + ket 5)) ∧
    braket Θ ((√2 : ℂ)⁻¹ • (ket 3 + ket 5)) = 0 :=
  ⟨units.2.1, units.2.2.1, fun x y => by simp [mulVec, vecMul, dotProduct, unit, lift], fun g => (act_Θ g).1,
    fun g => (act_Θ g).2.1, (act_Θ 1).2.2⟩

open Pair in
/-- Example 3.6 in a register that holds the residue modulo `8`, `M` and `T`. -/
private theorem classState_eq_tensorOfTwo (ν : ℕ) (s sStar : ℝ) (le : 1 ≤ ν) (s_pos : 0 < s) (sStar_pos : 0 < sStar)
    (span : Submodule.span ℚ {y | y ∈ dualLat G ∧ len (ratM G) y ≤ sStar} = ⊤) :
    (∀ B : Fin 1 → dualLat G, IsBasis (vecs B) (dualLat G) ℚ ↔ vecs B = 1 ∨ vecs B = -1) ∧
    gramOn (ratM G).bilin (-1 : Fin 1 → Fin 1 → ℚ) = gramOn (ratM G).bilin 1 ∧
    ∃ ψ, Pair.classState (ratM G) [] s sStar .id
      (fun l : Pair.Label (dualLat G) 1 ν => ((((ratM G *ᵥ (l.cls 0).1) 0).num : ZMod 8), l.gram, l.hnf)) =
        tensorOfTwo Θ ψ := by
  have h : ClassData (dualLat G) (ratM G) s sStar 1 ν :=
    ⟨isForm.map_intCast, isLattice_sharp isForm.map_intCast, Fintype.card_fin 1, le, s_pos, sStar_pos, span⟩
  have bases (U : Matrix (Fin 1) (Fin 1) ℤ) : IsUnit U.det ↔ U = 1 ∨ U = -1 := by
    simp [Int.isUnit_iff, ← Matrix.ext_iff]
  have coords (U : Matrix (Fin 1) (Fin 1) ℤ) : vecs (dualTuple isForm U) = fun _ _ => (U 0 0 : ℚ) := by
    ext i j
    simp [vecs, dualTuple, coe_dualVec, ofDual, ratM, ratV, Subsingleton.elim i 0, Subsingleton.elim j 0, mulVec,
      dotProduct]
  have same : gramDual G (n := 1) (-1) = gramDual G (n := 1) 1 := by simp [gramDual, ratM, Matrix.map_neg]
  let f (U) (T : Matrix (Fin 1) (Fin ν) ℤ) := amp (ratM G) s sStar (dualTuple isForm U, T)
  have amplitude (T) : f (-1) T = f 1 T := amp_congr (by rw [gram_dualTuple, gram_dualTuple, same]) T
  have fin : {T | IsHNF T ∧ f 1 T ≠ 0}.Finite := (h.finite_support.1.image Prod.snd).subset fun T hT =>
    ⟨(_, T), ⟨⟨(isBasis_dualTuple isForm).2 (by simp), hT.1⟩, hT.2⟩, rfl⟩
  refine ⟨fun B => ?_, Matrix.ext fun _ _ => by simp [gramOn, bilin_apply, mulVec_neg],
    (√2 * (√(classNorm (dualLat G) (ratM G) s sStar 1 ν) : ℝ)⁻¹ : ℂ) •
      ∑ T ∈ fin.toFinset, (f 1 T : ℂ) • ket (gramDual G 1, T), ?_⟩
  · obtain ⟨U, rfl⟩ : ∃ U, dualTuple isForm U = B :=
      ⟨(of fun j => (dualVec isForm).symm (B j))ᵀ, funext fun _ => LinearEquiv.apply_symm_apply ..⟩
    rw [isBasis_dualTuple, bases, coords]
    simp [funext_iff, ← Matrix.ext_iff]
    norm_cast
  rw [Pair.classState, ← finsum_mem_eq_of_bijOn (f := fun p => (f p.1 p.2 : ℂ) • ket ((p.1 0 0 : ZMod 8),
      gramDual G p.1, p.2)) _ (bijOn_dualTuple isForm) fun p _ => ?_,
    finsum_mem_eq_sum_of_inter_support_eq _ (t := {1, -1} ×ˢ fin.toFinset)]
  · have seven : (((-1 : Matrix (Fin 1) (Fin 1) ℤ) 0 0 : ℤ) : ZMod 8) = 7 := rfl
    rw [Finset.sum_product, Finset.sum_pair (by decide)]
    simp only [seven, same, amplitude, ← tensorOfTwo_single]
    ext x
    simp [tensorOfTwo_apply, Θ, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by field_simp
  · ext ⟨U, T⟩
    refine and_congr_left fun h => ?_
    simp only [Sieve.pairs, bases, Set.mem_ofPred_eq, Finset.coe_product, Set.mem_prod, Finset.coe_insert,
      Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, Set.Finite.coe_toFinset]
    refine and_congr_right fun hU => (and_iff_left fun h0 => h ?_).symm
    obtain rfl | rfl := hU <;> simp [amplitude, h0]
  · have entry : ((ratM G *ᵥ (dualTuple isForm p.1 0).1) 0).num = p.1 0 0 :=
      (congrFun (dualVec_symm isForm _) 0).symm.trans (congrFun ((dualVec isForm).symm_apply_apply _) 0)
    simp only [label, LinearMap.id_apply, entry, gram_dualTuple, f]

/-- A class modulo `8 J` is represented by its residue. -/
private theorem classRep_eq (y : Fin 1 → ℤ) : classRep G 3 y = fun _ => ((y 0 : ZMod 8).val : ℤ) := by
  have form : IsHNF ((2 : ℤ) ^ 3 • G) := ⟨id, strictMono_id, by decide⟩
  have level : levelForm G 3 = (2 : ℤ) ^ 3 • G := form.hnfBasis_rowSpan
  have residue : ((y 0 : ZMod 8).val : ℤ) = y 0 % 8 := ZMod.val_intCast _
  rw [residue]
  refine ((classRep_spec isForm y _).1 ⟨fun i => ?_, fun _ => -(y 0 / 8), funext fun i => ?_⟩).symm
  · simp [level, Subsingleton.elim i 0, Int.emod_nonneg, Int.emod_lt_of_pos]
  · simp [mulVec, dotProduct, Subsingleton.elim i 0]
    omega

open Pair in
/-- PAPER. Example 3.6: the bases `(e)` and `(-e)` have the same Gram matrix, and the class state is `Θ` up to a tensor
factor. -/
theorem example_class (ν : ℕ) (s sStar : ℝ) (le : 1 ≤ ν) (s_pos : 0 < s) (sStar_pos : 0 < sStar)
    (span : Submodule.span ℚ {y | y ∈ dualLat G ∧ len (ratM G) y ≤ sStar} = ⊤) :
    (∀ B : Fin 1 → dualLat G, IsBasis (vecs B) (dualLat G) ℚ ↔ vecs B = 1 ∨ vecs B = -1) ∧
    gramOn (ratM G).bilin (-1 : Fin 1 → Fin 1 → ℚ) = gramOn (ratM G).bilin 1 ∧
    ∃ ψ ≠ 0, classVector G 3 s sStar ν = Function.extend string (tensorOfTwo Θ ψ) 0 := by
  classical
  obtain ⟨bases, grams, ψ, state⟩ := classState_eq_tensorOfTwo ν s sStar le s_pos sStar_pos span
  have data : ClassData (dualLat G) (ratM G) s sStar 1 ν :=
    ⟨isForm.map_intCast, isLattice_sharp isForm.map_intCast, Fintype.card_fin 1, le, s_pos, sStar_pos, span⟩
  have inj : (string (ν := ν)).Injective := fun x y same => by
    simp only [string, Option.some.injEq, Prod.mk.injEq, true_and] at same
    obtain ⟨residues, matrices, forms⟩ := same
    exact Prod.ext (ZMod.val_injective 8 (mod_cast congrFun₂ residues 0 0)) (Prod.ext matrices forms)
  have strings : classVector G 3 s sStar ν = Function.extend string (tensorOfTwo Θ ψ) 0 := by
    rw [← state, ← data.classState_along inj (enc' := fun l =>
      some (fun i => classRep G 3 fun j => ((ratM G *ᵥ (l.cls i).1) j).num, l.gram, [], l.hnf)) fun l _ => ?_]
    · rfl
    · simp only [string, classRep_eq, Subsingleton.elim _ (0 : Fin 1)]
  refine ⟨bases, grams, ψ, fun zero => ?_, strings⟩
  have unit := (class_hides (k := 2) isForm one_le_two le s_pos sStar_pos span).2.2.1
  have vanishes : tensorOfTwo Θ ψ = 0 := by
    ext x
    simp [zero, tensorOfTwo_apply]
  simp [strings, vanishes, Function.extend_def] at unit

end RankOne

end QL.Part1
