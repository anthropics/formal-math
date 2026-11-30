/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Four.Stage
import QL.Prob.Pmf.Uniform
import QL.P01.Four.System.PolySystem
import QL.Num.ZMod.Basic

/-! # Step 3 of the proof of Proposition 37.12: the probability that the flag qubit is `1`

Finitely many random variables are independent and uniform if their joint law is the uniform law on the product of
their ranges. -/

namespace QL.Four.Fam

open Matrix QL.Sieve F2 Pos
open scoped BigOperators

variable {c b d : ℕ} {first : Bool}

/-! ## Independent uniform coordinates -/

/-- Let the `x p` be independent and uniform. Conditionally on the `x p` with `p` outside the range of `f`, the images
`π (x (f k))` under an additive map onto `N` are independent and uniform. -/
private theorem expect_le_of_indep {ι κ M N : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [AddCommGroup M] [AddCommGroup N] [Fintype M] [Fintype N] {f : κ → ι} (hf : f.Injective) (π : M →+ N)
    (hπ : Function.Surjective π) {G : (ι → M) → ℝ} {B : ℝ}
    (h : ∀ x : ι → M, ∃ F : (κ → N) → ℝ, (∀ x', (∀ p ∉ Set.range f, x' p = x p) → G x' = F fun k => π (x' (f k))) ∧
      𝔼 s, F s ≤ B) : 𝔼 x, G x ≤ B := by
  have inv : Function.Involutive fun z : (ι → M) × (κ → M) => (Function.extend f z.2 z.1, z.1 ∘ f) :=
    (Crypto.Lens.along hf).exchange_involutive
  refine (expect_fst_of_involutive inv G).trans_le (Finset.expect_le Finset.univ_nonempty fun x _ => ?_)
  obtain ⟨F, hF, le⟩ := h x
  refine le_of_eq_of_le ?_ ((expect_comp (φ := fun (σ : κ → M) k => π (σ k)) (fun _ _ => funext fun _ => map_add ..)
    (hπ.comp_left) 0 F).trans_le le)
  refine Finset.expect_congr rfl fun σ _ => (hF _ fun p hp => Function.extend_apply' _ _ _ hp).trans ?_
  simp only [hf.extend_apply, zero_add]

private theorem expect_sum_le {S A : Type} [Fintype A] {s : Finset S} {w : A → ℝ} (h₀ : ∀ a, 0 ≤ w a)
    (h₁ : ∑ a, w a ≤ 1) {F : S → A → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ a, w a ≠ 0 → 𝔼 σ ∈ s, F σ a ≤ B) :
    𝔼 σ ∈ s, ∑ a, w a * F σ a ≤ B := by
  rw [Finset.expect_sum_comm]
  calc _ ≤ ∑ a, w a * B := Finset.sum_le_sum fun a _ => by
        rw [← Finset.mul_expect]
        obtain e | e := eq_or_ne (w a) 0
        exacts [by simp [e], mul_le_mul_of_nonneg_left (h a e) (h₀ a)]
    _ ≤ B := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left hB h₁

private theorem lsb_surjective : Function.Surjective (lsbHom (Fin c)) := fun s => ⟨_, lsb_val s⟩

/-! ## The coordinates `τ_p`, `ε_(p,0)`, `δ_p`, `η''_(p,0)`, `v_p` on `ℰ` -/

/-- The range of the pairs `(ε_(p,0), η''_(p,0))`, `(δ_p, v_p)` and `(d₀, f₀)`. -/
private abbrev Pr (c b : ℕ) : Type := (Fin c → ZMod 4) × (Fin b → ZMod 4)

/-- The representative with entries in `[0, 4)`. -/
private def rep (v : Fin c → ZMod 4) : Fin c → ZMod 16 := fun t => ((v t).val : ZMod 16)

private theorem low_rep (v : Fin c → ZMod 4) : low (rep v) = v :=
  funext fun _ => (by decide : ∀ x : ZMod 4, ((x.val : ZMod 16).val : ZMod 4) = x) _

private theorem quarter_fourHom (v : Fin c → ZMod 4) : quarter (fourHom _ v) = v :=
  funext fun _ => (by decide : ∀ x : ZMod 4, (((4 * (x.val : ZMod 16)).val / 4 : ℕ) : ZMod 4) = x) _

/-- `ε_(p,j)` -/
private def ε (η : Fam c b d) (x : Regs c b d × ZMod 2) : Fin c → ZMod 4 := quarter ((η.at x).1 - rep (η.τ x.1))

/-- `(ε_(p,0), η''_(p,0))` -/
private def base (η : Fam c b d) (p : Regs c b d) : Pr c b := (η.ε (p, 0), (η.at (p, 0)).2)

/-- `(δ_p, v_p)` -/
private def col (η : Fam c b d) (p : Regs c b d) : Pr c b := (η.δ p, η.v p)

/-- Proof of 37.12, Step 3: `η'_(p,j) = τ_p + 4 ε_(p,j)`. -/
private theorem Matched.at_eq {η : Fam c b d} (h : η.Matched) (p j) :
    (η.at (p, j)).1 = rep (η.τ p) + fourHom _ (η.ε (p, j)) := by
  rw [ε, fourHom_quarter (by rw [low_eq, map_sub, ← low_eq, ← low_eq, h.low_at, low_rep, sub_self]), add_sub_cancel]

/-- Proof of 37.12, Step 3: `δ_p = ε_(p,1) - ε_(p,0)`. -/
private theorem Matched.δ_eq {η : Fam c b d} (h : η.Matched) (p) : η.δ p = η.ε (p, 1) - η.ε (p, 0) := by
  rw [δ, h.at_eq p 1, h.at_eq p 0, add_sub_add_left_eq_sub, ← map_sub, quarter_fourHom]

/-- The family with the given `τ_p`, `(ε_(p,0), η''_(p,0))` and `(δ_p, v_p)`. -/
private def build (t : Regs c b d → Fin c → ZMod 4) (x y : Regs c b d → Pr c b) : Fam c b d :=
  (fun k => (rep (t k.1.1) + fourHom _ (x k.1.1 + k.1.2.val • y k.1.1).1) k.2,
    fun k => (x k.1.1 + k.1.2.val • y k.1.1).2 k.2)

section
variable (t : Regs c b d → Fin c → ZMod 4) (x y : Regs c b d → Pr c b)

private theorem at_build (p j) :
    (build t x y).at (p, j) = (rep (t p) + fourHom _ (x p + j.val • y p).1, (x p + j.val • y p).2) := rfl

private theorem low_build (p j) : low ((build t x y).at (p, j)).1 = t p := by
  rw [at_build, low_eq, map_add, ← low_eq, ← low_eq, low_rep, low_fourHom, add_zero]

private theorem τ_build (p) : (build t x y).τ p = t p := low_build ..

private theorem matched_build : (build t x y).Matched := fun _ => (low_build ..).trans (low_build ..).symm

private theorem ε_build (p j) : (build t x y).ε (p, j) = (x p + j.val • y p).1 := by
  rw [ε, τ_build, at_build, add_sub_cancel_left, quarter_fourHom]

private theorem base_build (p) : (build t x y).base p = x p := by simp [base, ε_build, at_build]

private theorem col_build (p) : (build t x y).col p = y p := by
  simp [col, (matched_build t x y).δ_eq, ε_build, v, at_build, ZMod.val_one]

end

private theorem Matched.build_eq {η : Fam c b d} (h : η.Matched) : build η.τ η.base η.col = η := by
  have key (p j) : (build η.τ η.base η.col).at (p, j) = η.at (p, j) := by
    obtain rfl | rfl := ZMod.two_cases j <;>
      simp [at_build, base, col, h.δ_eq, v, ZMod.val_one, ← h.at_eq]
  exact Prod.ext (funext fun k => congrFun (congrArg Prod.fst (key k.1.1 k.1.2)) k.2)
    (funext fun k => congrFun (congrArg Prod.snd (key k.1.1 k.1.2)) k.2)

private theorem inE_iff {η : Fam c b d} : η.InE first ↔ η.Matched ∧ (first ∨ η.τ = 0) := by
  cases first
  · exact ⟨fun h => ⟨h.matched, .inr (funext fun _ => h _)⟩, fun h x =>
      (h.1.low_at x.1 x.2).trans (congrFun (h.2.resolve_left Bool.false_ne_true) _)⟩
  · exact ⟨fun h => ⟨h, .inl rfl⟩, fun h => h.1⟩

open Classical in
/-- Proof of 37.12, Step 3: for `η` uniform on `ℰ` the `τ_p`, which are uniform in the first case and zero in the
second, the `ε_(p,0)`, `η''_(p,0)`, `δ_p` and `v_p`, over all `p`, are independent, and the last four are uniform. -/
private theorem expect_coords (G : (Regs c b d → Fin c → ZMod 4) → (Regs c b d → Pr c b) → (Regs c b d → Pr c b) → ℝ) :
    𝔼 η : Fam c b d with η.InE first, G η.τ η.base η.col = 𝔼 t with first ∨ t = 0, 𝔼 x, 𝔼 y, G t x y := by
  simp only [← Finset.expect_product']
  refine Finset.expect_nbij' (fun η => (η.τ, η.base, η.col)) (fun z => build z.1 z.2.1 z.2.2) (fun η hη => ?_)
    (fun z hz => ?_) (fun η hη => (Finset.mem_filter.1 hη).2.matched.build_eq)
    (fun z _ => Prod.ext (funext (τ_build _ _ _)) (Prod.ext (funext (base_build _ _ _)) (funext (col_build _ _ _))))
    fun _ _ => rfl
  · simpa [-exists_const] using (inE_iff.1 (Finset.mem_filter.1 hη).2).2
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, inE_iff.2 ⟨matched_build _ _ _, ?_⟩⟩
    simpa [funext (τ_build z.1 z.2.1 z.2.2), -exists_const] using hz

open Classical in
private theorem expect_build (F : Fam c b d → ℝ) :
    𝔼 η : Fam c b d with η.InE first, F η = 𝔼 t with first ∨ t = 0, 𝔼 x, 𝔼 y, F (build t x y) :=
  (Finset.expect_congr rfl fun η hη => by rw [(Finset.mem_filter.1 hη).2.matched.build_eq]).trans
    (expect_coords fun t x y => F (build t x y))

/-! ## The four linear systems -/

private theorem sum_linAmp_sq {m w : ℕ} (A : Matrix (Fin m) (Fin w) (ZMod 2)) (r : V m) :
    ∑ y, linAmp A r y ^ 2 = if ∃ z, A *ᵥ z = r then 1 else 0 := by
  have : ∑ y, linAmp A r y ^ 2 = (Nat.card {z // A *ᵥ z = r} : ℝ) * (Nat.card {z // A *ᵥ z = r} : ℝ)⁻¹ := by
    simp [linAmp, ← Finset.sum_filter, Fintype.card_subtype]
  rw [this]
  split_ifs with h
  · have : Nonempty {z // A *ᵥ z = r} := h.elim fun z hz => ⟨z, hz⟩
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  · have : IsEmpty {z // A *ᵥ z = r} := ⟨fun z => h ⟨z, z.2⟩⟩
    simp

private theorem sum_linAmp_sq_le {m w : ℕ} (A : Matrix (Fin m) (Fin w) (ZMod 2)) (r : V m) :
    ∑ y, linAmp A r y ^ 2 ≤ 1 := by
  rw [sum_linAmp_sq]; split_ifs <;> norm_num

/-- The probability of the restrictions `a` of `o` to `A₁`, `A₂`, `B₁`, `B₂`. -/
private noncomputable def wt (η : Fam c b d) (a : V (c + d) × V (c + d) × V (c + d) × V (c + d)) : ℝ :=
  linAmp (cols η.τ A₁) (rhsA₁ η.τ) a.1 ^ 2 * (linAmp (cols η.τ A₂) (msb (numA₂ η.τ a.1)) a.2.1 ^ 2 *
    (linAmp (cols η.τ B₁) (rhsB₁ η.τ) a.2.2.1 ^ 2 * linAmp (cols η.τ B₂) (msb (numB₂ η.τ a.2.2.1)) a.2.2.2 ^ 2))

private theorem wt_nonneg (η : Fam c b d) (a) : 0 ≤ η.wt a := by unfold wt; positivity

private theorem sum_wt_le (η : Fam c b d) : ∑ a, η.wt a ≤ 1 := by
  have one {A : Matrix (Fin c) (Fin (c + d)) (ZMod 2)} {r} {f : V (c + d) → ℝ} (hf : ∀ y, f y ≤ 1) :
      ∑ y, linAmp A r y ^ 2 * f y ≤ 1 :=
    (Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (sq_nonneg _) (hf y)).trans (sum_linAmp_sq_le ..)
  simp only [wt, Fintype.sum_prod_type, ← Finset.mul_sum]
  exact one fun _ => one fun _ => one fun _ => sum_linAmp_sq_le ..

private theorem sum_wt {η : Fam c b d} (h₁ : ∃ z, cols η.τ A₁ *ᵥ z = rhsA₁ η.τ)
    (h₂ : ∀ a, ∃ z, cols η.τ A₂ *ᵥ z = msb (numA₂ η.τ a)) (h₃ : ∃ z, cols η.τ B₁ *ᵥ z = rhsB₁ η.τ)
    (h₄ : ∀ a, ∃ z, cols η.τ B₂ *ᵥ z = msb (numB₂ η.τ a)) : ∑ a, η.wt a = 1 := by
  simp only [wt, Fintype.sum_prod_type, ← Finset.mul_sum, sum_linAmp_sq, h₁, h₂, h₃, h₄, ite_true, mul_one]

variable {η η' : Fam c b d}

/-- Proof of 37.12, Step 3: the right-hand side on `A₁` is a function of the `τ_p` with `p ∉ A₁`. -/
private theorem indep_A₁ (h : ∀ p ∉ Set.range A₁, η'.τ p = η.τ p) : rhsA₁ η'.τ = rhsA₁ η.τ := by
  have hY p := h (Y p) (by simp)
  have hX p := h (X p) (by simp)
  simp only [rhsA₁, hY, hX]

/-- Proof of 37.12, Step 3: the right-hand side on `A₂` is a function of the `τ_p` with `p ∉ A₂` and of the `o_p` with
`p ∈ A₁`, whose law is a function of these `τ_p`. -/
private theorem indep_A₂ (h : ∀ p ∉ Set.range A₂, η'.τ p = η.τ p) :
    linAmp (cols η'.τ A₁) (rhsA₁ η'.τ) = linAmp (cols η.τ A₁) (rhsA₁ η.τ) ∧ numA₂ η'.τ = numA₂ η.τ := by
  have hY p := h (Y p) (by simp)
  have hX p := h (X p) (by simp)
  have hA p := h (A₁ p) (by simp)
  exact ⟨by simp only [cols, rhsA₁, hY, hX, hA], funext fun _ => by simp only [numA₂, hY, hX, hA]⟩

/-- Proof of 37.12, Step 3: the same for `B₁`. -/
private theorem indep_B₁ (h : ∀ p ∉ Set.range B₁, η'.τ p = η.τ p) : rhsB₁ η'.τ = rhsB₁ η.τ := by
  have hX p := h (X p) (by simp)
  simp only [rhsB₁, hX]

/-- Proof of 37.12, Step 3: the same for `B₂`. -/
private theorem indep_B₂ (h : ∀ p ∉ Set.range B₂, η'.τ p = η.τ p) :
    linAmp (cols η'.τ B₁) (rhsB₁ η'.τ) = linAmp (cols η.τ B₁) (rhsB₁ η.τ) ∧ numB₂ η'.τ = numB₂ η.τ := by
  have hX p := h (X p) (by simp)
  have hB p := h (B₁ p) (by simp)
  exact ⟨by simp only [cols, rhsB₁, hX, hB], funext fun _ => by simp only [numB₂, hX, hB]⟩

open Classical in
/-- Proof of 37.12, Step 3: in the first case, a system with the columns `τ_p mod 2` for the `p` in one of the four
sets, whose right-hand side `R η a` (where `a` has the weight `W η a`) is independent of them, has a solution except
with probability at most `2^(-d)`. -/
private theorem expect_unsolvable {f : Fin (c + d) → Regs c b d} (hf : f.Injective) {A : Type} [Fintype A]
    {W : Fam c b d → A → ℝ} {R : Fam c b d → A → V c} (h₀ : ∀ η a, 0 ≤ W η a) (h₁ : ∀ η, ∑ a, W η a ≤ 1)
    (indep : ∀ η η' : Fam c b d, (∀ p ∉ Set.range f, η'.τ p = η.τ p) → W η' = W η ∧ R η' = R η) :
    𝔼 η : Fam c b d with η.InE true, ∑ a, W η a * (if ∃ z, cols η.τ f *ᵥ z = R η a then 0 else 1) ≤ (2 ^ d : ℝ)⁻¹ := by
  rw [expect_build, Finset.filter_true_of_mem fun _ _ => .inl rfl, Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun y _ => expect_le_of_indep hf _ lsb_surjective fun t =>
    ⟨fun s => ∑ a, W (build t x y) a * if ∃ z, (of fun k p => s p k) *ᵥ z = R (build t x y) a then 0 else 1,
      fun t' h => ?_, expect_sum_le (h₀ _) (h₁ _) (by positivity) fun a _ =>
        (Finset.expect_le_expect fun s _ => ?_).trans
        ((expect_not_surjective c (c + d)).trans_eq (by simp))⟩
  · obtain ⟨e₁, e₂⟩ := indep (build t x y) (build t' x y) (by simpa only [τ_build] using h)
    simp only [e₁, e₂, cols, τ_build, lsb_eq]
  · split_ifs with h h' h'
    exacts [le_rfl, zero_le_one, (h (h' _)).elim, le_rfl]

/-- Two systems that are solved one after the other. -/
private theorem sum_pair {m w : ℕ} (A A' : Matrix (Fin m) (Fin w) (ZMod 2)) (r : V m) (r' : V w → V m) :
    ∑ y, linAmp A r y ^ 2 * ∑ y', linAmp A' (r' y) y' ^ 2 = 1 - ((if ∃ z, A *ᵥ z = r then 0 else 1) +
      ∑ y, linAmp A r y ^ 2 * if ∃ z, A' *ᵥ z = r' y then 0 else 1) := by
  have e (p : Prop) [Decidable p] : (if p then 0 else 1 : ℝ) = 1 - if p then 1 else 0 := by split_ifs <;> norm_num
  simp only [e, ← sum_linAmp_sq, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

/-- Proof of 37.12, Step 3: if all `τ_p` vanish, each of the four linear systems has the solution `0`. -/
private theorem sum_wt_of_zero (h : ∀ p, η.τ p = 0) : ∑ a, η.wt a = 1 :=
  have l : lsb (0 : Fin c → ZMod 4) = 0 := rfl
  have m : msb (0 : Fin c → ZMod 4) = 0 := funext fun _ => by simp [msb]
  sum_wt ⟨0, by simp [rhsA₁, h, l]⟩ (fun _ => ⟨0, by simp [numA₂, h, m]⟩) ⟨0, by simp [rhsB₁, h, l]⟩
    fun _ => ⟨0, by simp [numB₂, h, m]⟩

open Classical in
/-- Proof of 37.12, Step 3: the four linear systems have solutions except with probability at most `4 · 2^(-d)`. -/
private theorem expect_wt (first : Bool) :
    𝔼 η : Fam c b d with η.InE first, (1 - ∑ a, η.wt a) ≤ 4 * (2 ^ d : ℝ)⁻¹ := by
  cases first
  · refine (Finset.expect_le_expect (g := fun _ => 0) fun η hη => ?_).trans
      ((Finset.expect_const_zero _).trans_le (by positivity))
    rw [sum_wt_of_zero fun p => (Finset.mem_filter.1 hη).2 _, sub_self]
  have onA₁ := expect_unsolvable (f := A₁) (W := fun _ (_ : Unit) => 1) (R := fun (η : Fam c b d) _ => rhsA₁ η.τ)
    (fun _ _ => by simp) (by simp) (by simp) fun η η' (h : ∀ p ∉ _, η'.τ p = η.τ p) => ⟨rfl, by rw [indep_A₁ h]⟩
  have onA₂ := expect_unsolvable (f := A₂) (W := fun η a => linAmp (cols η.τ A₁) (rhsA₁ η.τ) a ^ 2)
    (R := fun (η : Fam c b d) a => msb (numA₂ η.τ a)) (fun _ _ => by simp) (fun _ _ => sq_nonneg _)
    (fun _ => sum_linAmp_sq_le ..) fun η η' h => by simp only [indep_A₂ h, and_self]
  have onB₁ := expect_unsolvable (f := B₁) (W := fun _ (_ : Unit) => 1) (R := fun (η : Fam c b d) _ => rhsB₁ η.τ)
    (fun _ _ => by simp) (by simp) (by simp) fun η η' (h : ∀ p ∉ _, η'.τ p = η.τ p) => ⟨rfl, by rw [indep_B₁ h]⟩
  have onB₂ := expect_unsolvable (f := B₂) (W := fun η a => linAmp (cols η.τ B₁) (rhsB₁ η.τ) a ^ 2)
    (R := fun (η : Fam c b d) a => msb (numB₂ η.τ a)) (fun _ _ => by simp) (fun _ _ => sq_nonneg _)
    (fun _ => sum_linAmp_sq_le ..) fun η η' h => by simp only [indep_B₂ h, and_self]
  have total := add_le_add (add_le_add onA₁ onA₂) (add_le_add onB₁ onB₂)
  simp only [← Finset.expect_add_distrib, Fintype.sum_unique, one_mul] at total
  refine (Finset.expect_le_expect fun η _ => ?_).trans (total.trans_eq (by ring))
  clear total onA₁ onA₂ onB₁ onB₂
  have union {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 1 - (1 - x) * (1 - y) ≤ x + y := by nlinarith [mul_nonneg hx hy]
  refine le_of_eq_of_le ?_ (union (by positivity) (by positivity))
  rw [← sum_pair, ← sum_pair]
  simp only [wt, Fintype.sum_prod_type, ← Finset.mul_sum]
  simp only [← mul_assoc, ← Finset.sum_mul]

/-! ## The right-hand sides `d₀` and `f₀` -/

open Classical in
/-- Proof of 37.12, Step 3: the `τ_p` and the solutions of the four linear systems are fixed. -/
private theorem expect_le_of_fix {F : Fam c b d → V (c + d) × V (c + d) × V (c + d) × V (c + d) → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ t a, (∀ x y, (build t x y).Linear a.1 a.2.1 a.2.2.1 a.2.2.2) → 𝔼 x, 𝔼 y, F (build t x y) a ≤ B) :
    𝔼 η : Fam c b d with η.InE first, ∑ a, η.wt a * F η a ≤ B := by
  rw [expect_build]
  refine Finset.expect_le ⟨0, by simp⟩ fun t _ => ?_
  have e (x y) : (build t x y).wt = (build t 0 0).wt := by
    funext a; simp only [wt, cols, rhsA₁, rhsB₁, numA₂, numB₂, τ_build]
  simp only [e, ← Finset.expect_product'] at h ⊢
  refine expect_sum_le (wt_nonneg _) (sum_wt_le _) hB fun a ha => h t a fun x y => ?_
  rw [← e x y] at ha
  simp only [wt, mul_ne_zero_iff, pow_ne_zero_iff two_ne_zero] at ha
  exact .of_ne_zero ha.1 ha.2.1 ha.2.2.1 ha.2.2.2

section
variable (a : V (c + d) × V (c + d) × V (c + d) × V (c + d)) (p₁ : Fin (n₀ c b d))

/-- `(d₀, f₀)` -/
private def rhs₀ (η : Fam c b d) : Pr c b :=
  let A₀ := η.sumA₀ a.1 a.2.1 a.2.2.1 a.2.2.2
  let B₀ := η.sumB₀ a.1 a.2.1 a.2.2.1 a.2.2.2
  (d₀ A₀ B₀, f₀ A₀ B₀)

variable {a} {t : Regs c b d → Fin c → ZMod 4} (h : ∀ x y, (build t x y).Linear a.1 a.2.1 a.2.2.1 a.2.2.2)
include h

/-- Proof of 37.12, Step 3: `d₀ - ε_(p₁,0)` and `f₀ - η''_(p₁,0)` are functions of the `ε_(p,0)`, `δ_p`, `η''_(p,0)` and
`v_p` other than `ε_(p₁,0)` and `η''_(p₁,0)`. -/
private theorem rhs₀_sub {x x' : Regs c b d → Pr c b} (e : ∀ p ≠ Y p₁, x' p = x p) (y) :
    (build t x' y).rhs₀ a - x' (Y p₁) = (build t x y).rhs₀ a - x (Y p₁) := by
  have hat (p) (hp : p ≠ Y p₁) (j) : (build t x' y).at (p, j) = (build t x y).at (p, j) := by
    rw [at_build, at_build, e p hp]
  have hX p := hat (X p) (by simp)
  have hA₁ p := hat (A₁ p) (by simp)
  have hA₂ p := hat (A₂ p) (by simp)
  have hB₁ p := hat (B₁ p) (by simp)
  have hB₂ p := hat (B₂ p) (by simp)
  have hY : ∑ p, (build t x' y).at (Y p, 0) - (build t x' y).at (Y p₁, 0) =
      ∑ p, (build t x y).at (Y p, 0) - (build t x y).at (Y p₁, 0) := by
    simp only [← Finset.sum_erase_eq_sub (Finset.mem_univ p₁)]
    exact Finset.sum_congr rfl fun p hp => hat _ (by simpa using hp) _
  have hB : (build t x' y).sumB₀ a.1 a.2.1 a.2.2.1 a.2.2.2 = (build t x y).sumB₀ a.1 a.2.1 a.2.2.1 a.2.2.2 := by
    simp only [sumB₀_eq, hX, hB₁, hB₂]
  have hA : (build t x' y).sumA₀ a.1 a.2.1 a.2.2.1 a.2.2.2 - (build t x' y).at (Y p₁, 0) =
      (build t x y).sumA₀ a.1 a.2.1 a.2.2.1 a.2.2.2 - (build t x y).at (Y p₁, 0) := by
    simp only [sumA₀_eq, hX, hA₁, hA₂, add_sub_right_comm, hY]
  have four (x) := fourHom_quarter ((matched_build t x y).low_sub (h x y))
  simp only [at_build, ZMod.val_zero, zero_smul, add_zero, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at hA
  refine Prod.ext ?_ ?_ <;> simp only [rhs₀, Prod.fst_sub, Prod.snd_sub, d₀, f₀]
  · rw [← sub_eq_zero, ← fourHom_eq_zero, map_sub, map_sub, map_sub, four, four, hB]
    linear_combination (exp := 1) hA.1
  · rw [hB]
    linear_combination (exp := 1) hA.2

/-- Proof of 37.12, Step 3: `d₀`, `f₀`, the `(δ_p, v_p)` for all `p`, and the `ε_(p,0)` and `η''_(p,0)` with `p ≠ p₁`
are independent and uniform. -/
private theorem expect_rhs₀ (G : Pr c b → ({p // p ≠ Y p₁} → Pr c b) → (Regs c b d → Pr c b) → ℝ) :
    𝔼 x, 𝔼 y, G ((build t x y).rhs₀ a) (fun p => x p.1) y = 𝔼 D, 𝔼 x', 𝔼 y, G D x' y := by
  rw [← Finset.expect_product' _ _ fun D x' => 𝔼 y, G D x' y, Finset.univ_product_univ]
  refine (Finset.expect_comm ..).trans ((Finset.expect_congr rfl fun y _ => ?_).trans (Finset.expect_comm ..))
  have inj : Function.Injective fun x => ((build t x y).rhs₀ a, fun p : {p // p ≠ Y p₁} => x p.1) := fun x' x e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have e₃ (p) (hp : p ≠ Y p₁) : x' p = x p := congrFun e₂ ⟨p, hp⟩
    have e₄ := rhs₀_sub p₁ h e₃ y
    rw [show (build t x' y).rhs₀ a = _ from e₁, sub_right_inj] at e₄
    exact funext fun p => if hp : p = Y p₁ then hp ▸ e₄ else e₃ p hp
  exact Fintype.expect_bijective _ ⟨inj, (Finite.injective_iff_surjective_of_equiv (Equiv.funSplitAt (Y p₁) _)).1 inj⟩
    _ (fun z => G z.1 z.2 y) fun _ => rfl

end

/-! ## The systems on `Y` and `X` -/

/-- `(δ, v) ↦ (δ mod 2, v)` -/
private def red (c b : ℕ) : Pr c b →+ V c × (Fin b → ZMod 4) := (lsbHom _).prodMap (.id _)

private theorem red_surjective : Function.Surjective (red c b) := lsb_surjective.prodMap Function.surjective_id

section
variable (η : Fam c b d) (a : V (c + d) × V (c + d) × V (c + d) × V (c + d))

/-- Proof of 37.12, Step 3: the system on `Y` has the columns `(δ_p mod 2, v_p)` with `p ∈ Y`, and its right-hand side
is given by `d₀` and `f₀`. -/
private theorem sysY_eq : η.systemY a.1 a.2.1 a.2.2.1 a.2.2.2 =
    .ofCols (fun p => red c b (η.col (Y p))) (lsb (η.rhs₀ a).1) (η.rhs₀ a).2 := rfl

/-- `η''(B₀)` as a function of the `η''_(p,0)` with `p ∉ Y` and the `v_p` with `p ∈ B₂`. -/
private def sndB₀ (e : {p : Regs c b d // p ∉ Set.range Y} → Fin b → ZMod 4) (w : Fin (c + d) → Fin b → ZMod 4) :
    Fin b → ZMod 4 :=
  ∑ p, e ⟨X p, by simp⟩ + ∑ p, (a.2.2.1 p).val • e ⟨B₁ p, by simp⟩ +
    ∑ p, (a.2.2.2 p).val • (e ⟨B₂ p, by simp⟩ + (e ⟨B₂ p, by simp⟩ + w p))

/-- Proof of 37.12, Step 3: the system on `X` has the columns `(δ_p mod 2, v_p)` with `p ∈ X`; its right-hand side is a
function of `d₀`, of the `δ_p` and `o_p` with `p ∈ Y`, and of `η''(B₀)`, which involves only the `η''_(p,0)` with
`p ∉ Y` and the `v_p` with `p ∈ B₂`. -/
private theorem sysX_eq (o : V (n₀ c b d)) : η.systemX a.1 a.2.1 a.2.2.1 a.2.2.2 o =
    .ofCols (fun p => red c b (η.col (X p))) (msb ((η.rhs₀ a).1 + ∑ p, (o p).val • (η.col (Y p)).1))
      (sndB₀ a (fun p => (η.base p).2) fun p => (η.col (B₂ p)).2) := by
  have : (η.sumB₀ a.1 a.2.1 a.2.2.1 a.2.2.2).2 = sndB₀ a (fun p => (η.base p).2) fun p => (η.col (B₂ p)).2 := by
    simp only [sumB₀_eq, sndB₀, base, col, v, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, add_sub_cancel]
  rw [← this]
  rfl

end

/-- Lemma 37.10 (b), conditionally on the right-hand side `(l₀, f₀)`. -/
private theorem expect_flag_given (hd : 1 ≤ d) (l₀ : V c) (f₀ : Fin b → ZMod 4) :
    𝔼 s : Fin (n₀ c b d) → V c × (Fin b → ZMod 4), (1 - ∑ y, (System.ofCols s l₀ f₀).r d y) ≤ 2 * (2 ^ d : ℝ)⁻¹ := by
  have flag := system.flag (n := n₀ c b d) hd le_rfl (.pure (l₀, f₀))
  rwa [System.random, PMF.pure_bind, PMF.ex_map_eq, PMF.ex_uniform] at flag

open Classical in
/-- Proof of 37.12, Step 3: the system on `Y` satisfies the hypothesis of 37.10 (b). -/
private theorem expect_Y (hd : 1 ≤ d) : 𝔼 η : Fam c b d with η.InE first,
    ∑ a, η.wt a * (1 - ∑ y, (η.systemY a.1 a.2.1 a.2.2.1 a.2.2.2).r d y) ≤ 2 * (2 ^ d : ℝ)⁻¹ := by
  refine expect_le_of_fix (by positivity) fun t a h => ?_
  simp only [sysY_eq, col_build]
  refine (expect_rhs₀ ⟨0, by unfold n₀; positivity⟩ h fun D _ y =>
    1 - ∑ o, (System.ofCols (fun p => red c b (y (Y p))) (lsb D.1) D.2).r d o).trans_le ?_
  refine Finset.expect_le Finset.univ_nonempty fun D _ => Finset.expect_le Finset.univ_nonempty fun _ _ => ?_
  exact expect_le_of_indep (f := Y) (fun _ _ => by simp) _ red_surjective fun _ =>
    ⟨_, fun _ _ => rfl, expect_flag_given hd _ _⟩

open Classical in
/-- Proof of 37.12, Step 3: the system on `X` satisfies the hypothesis of 37.10 (b). -/
private theorem expect_X (hd : 1 ≤ d) : 𝔼 η : Fam c b d with η.InE first,
    ∑ a, η.wt a * ∑ y, (η.systemY a.1 a.2.1 a.2.2.1 a.2.2.2).r d y *
      (1 - ∑ x, (η.systemX a.1 a.2.1 a.2.2.1 a.2.2.2 y).r d x) ≤ 2 * (2 ^ d : ℝ)⁻¹ := by
  refine expect_le_of_fix (by positivity) fun t a h => ?_
  simp only [sysY_eq, sysX_eq, col_build, base_build]
  let p₁ : Fin (n₀ c b d) := ⟨0, by unfold n₀; positivity⟩
  refine (expect_rhs₀ p₁ h fun D x' y => ∑ o, (System.ofCols (fun p => red c b (y (Y p))) (lsb D.1) D.2).r d o *
    (1 - ∑ z, (System.ofCols (fun p => red c b (y (X p))) (msb (D.1 + ∑ p, (o p).val • (y (Y p)).1))
      (sndB₀ a (fun p => (x' ⟨p, fun e => p.2 ⟨_, e.symm⟩⟩).2) fun p => (y (B₂ p)).2)).r d z)).trans_le ?_
  refine Finset.expect_le Finset.univ_nonempty fun D _ => Finset.expect_le Finset.univ_nonempty fun x' _ => ?_
  refine expect_le_of_indep (f := X) (fun _ _ => by simp) _ red_surjective fun y =>
    ⟨fun s => ∑ o, (System.ofCols (fun p => red c b (y (Y p))) (lsb D.1) D.2).r d o *
      (1 - ∑ z, (System.ofCols s (msb (D.1 + ∑ p, (o p).val • (y (Y p)).1))
        (sndB₀ a (fun p => (x' ⟨p, fun e => p.2 ⟨_, e.symm⟩⟩).2) fun p => (y (B₂ p)).2)).r d z), fun y' e => ?_,
      expect_sum_le System.r_nonneg System.sum_r_le_one (by positivity) fun _ _ => expect_flag_given hd _ _⟩
  have hY p := e (Y p) (by simp)
  have hB p := e (B₂ p) (by simp)
  simp only [hY, hB]

private theorem sum_amp_sq {η : Fam c b d} (h : η.Matched) : ∑ o, η.amp o ^ 2 =
    ∑ a, η.wt a * ∑ y, (η.systemY a.1 a.2.1 a.2.2.1 a.2.2.2).r d y *
      ∑ x, (η.systemX a.1 a.2.1 a.2.2.1 a.2.2.2 y).r d x := by
  let e : (Regs c b d → ZMod 2) ≃ (V (c + d) × V (c + d) × V (c + d) × V (c + d)) × V (n₀ c b d) × V (n₀ c b d) :=
    ⟨fun o => ((o ∘ A₁, o ∘ A₂, o ∘ B₁, o ∘ B₂), o ∘ Y, o ∘ X),
      fun x => glue x.2.1 x.2.2 x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2,
      fun o => funext fun p => by rcases p with _ | _ | _ | _ | _ | _ <;> rfl, fun _ => rfl⟩
  simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun o => ?_
  simp only [amp, h, ite_true, mul_pow, Real.sq_sqrt (System.r_nonneg _), wt, mul_assoc]
  rfl

open Classical in
/-- Proof of 37.12, Step 3: for `η` uniform on `ℰ` the expectation `φ` of `1 - ∑ a(o, η)²` is at most
`4 · 2^(-d) + 2 · 2^(-d) + 2 · 2^(-d)`. -/
public theorem expect_flag (hd : 1 ≤ d) (first : Bool) :
    𝔼 η : Fam c b d with η.InE first, (1 - ∑ o, η.amp o ^ 2) ≤ 8 * (2 ^ d : ℝ)⁻¹ := by
  have total := add_le_add (add_le_add (expect_wt (c := c) (b := b) (d := d) first)
    (expect_Y (c := c) (b := b) (first := first) hd)) (expect_X (c := c) (b := b) (first := first) hd)
  rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib] at total
  refine le_of_eq_of_le (Finset.expect_congr rfl fun η hη => ?_) (total.trans_eq (by ring))
  simp only [sum_amp_sq (Finset.mem_filter.1 hη).2.matched, mul_sub, mul_one, Finset.sum_sub_distrib]
  ring

end QL.Four.Fam
