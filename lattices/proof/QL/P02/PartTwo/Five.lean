/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.PartTwo.Small
public import QL.P02.PartTwo.Reductions
import QL.P02.Cut.Filtration
import QL.Num.Logs.Basic

/-! # Paper 2, Corollary 17.5: the programs

The problems are numbered as in `latticeProblem`: 0 SVP, 1 SIVP, 2 SMP, 3 SAP, 4 CVP. -/

public section

namespace QL.P02.Five

open Common Matrix Rand End Real Mic08

/-! ## The five problems in one format -/

section
variable {n : ℕ}

private theorem leafCount_parts_lt (x : In n) :
    leafCount x.1 < leafCount x ∧ leafCount (x.1, x.2.1) < leafCount x ∧ leafCount (x.1, x.2.2) < leafCount x := by
  have target_pos : 0 < leafCount x.2.1 := BinaryTree.size_pos _
  have list_pos : 0 < leafCount x.2.2 := BinaryTree.size_pos _
  have parts : leafCount x = leafCount x.1 + (leafCount x.2.1 + leafCount x.2.2) := rfl
  refine ⟨by omega, ?_, ?_⟩
  · change leafCount x.1 + leafCount x.2.1 < _
    omega
  · change leafCount x.1 + leafCount x.2.2 < _
    omega

/-- The bound for the solutions of a problem whose instance `y` is a proper part of `x`. -/
private theorem fits_of_part {I V : Type} [Enc I] [Enc V] {A : Search I fun _ => V} {g : ℕ} (fits : A.Fits (solBd g))
    {x : In n} {y : I} {v : V} (hy : A.IsInstance y) (hv : A.IsSolution y v) (part : leafCount y < leafCount x) :
    2 + leafCount v ≤ solBd g x := by
  have short : leafCount v ≤ solBd g y := fits y v hy hv
  have cubes : (leafCount y + g) ^ 3 < (leafCount x + g) ^ 3 := by gcongr
  unfold solBd at *
  omega

theorem fits_five {γ : ℝ} {g : ℕ} (hγ : γ ≤ 2 ^ g) (j : Fin 5) : (latticeProblem n γ j).Fits (solBd g) := by
  intro x y hx hy
  obtain ⟨basis, target, list⟩ := leafCount_parts_lt x
  have inl_le (v : QVec n) : leafCount (.inl v : Sol n) ≤ 2 + leafCount v := Nat.add_le_add_right one_le_two _
  fin_cases j <;> obtain ⟨v, rfl, sol⟩ := hy
  · exact (inl_le v).trans (fits_of_part (fits_SVP hγ) hx sol basis)
  · exact fits_of_part (fits_SIVP hγ) hx sol basis
  · exact fits_of_part (fits_SMP hγ) hx sol basis
  · exact (inl_le v).trans (fits_of_part (fits_SAP hγ) hx sol list)
  · exact (inl_le v).trans (fits_of_part (y := (x.1, x.2.1)) (fits_CVP hγ) hx sol target)

theorem sub_five {γ γ' : ℝ} (le : γ ≤ γ') : ∀ j, (latticeProblem n γ' j).Sub (latticeProblem n γ j)
  | 0 => fun x hx => ⟨hx, fun _ ⟨v, e, h⟩ => ⟨v, e, (sub_SVP le x.1 hx).2 v h⟩⟩
  | 1 => fun x hx => ⟨hx, fun _ ⟨v, e, h⟩ => ⟨v, e, (sub_SIVP le x.1 hx).2 v h⟩⟩
  | 2 => fun x hx => ⟨hx, fun _ ⟨v, e, h⟩ => ⟨v, e, (sub_SMP le x.1 hx).2 v h⟩⟩
  | 3 => fun x hx => ⟨hx, fun _ ⟨v, e, h⟩ => ⟨v, e, (sub_SAP le (x.1, x.2.2) hx).2 v h⟩⟩
  | 4 => fun x hx => ⟨hx, fun _ ⟨v, e, h⟩ => ⟨v, e, (sub_CVP le (x.1, x.2.1) hx).2 v h⟩⟩

/-- Each of the five problems has solutions, the exact ones. -/
private theorem exactFive_sol_of_one_le {γ : ℝ} (hn : 1 ≤ n) (hγ : 1 ≤ γ) (j x)
    (hx : (latticeProblem n γ j).IsInstance x) :
    (latticeProblem n γ j).IsSolution x (exactFive j x) :=
  have ⟨inst, easier⟩ := sub_five hγ j x hx
  easier _ (exactFive_sol hn j x inst)

end

/-! ## The texts -/

theorem poly_sorted {Γ : Ctx} {n : Γ.ι → ℕ} {v : ∀ i, Fin (n i) → QVec (n i)} (hn : PolyU Γ n) (hv : Poly Γ v) :
    Poly Γ fun i => sorted (v i) :=
  poly_toFn hn (.list_insertionSort (by poly) ((poly_normSq Poly.var.fst).rat_le (poly_normSq Poly.var.snd)))

/-- Vectors that approximate the filtration by minima give a solution of `SMP`. -/
theorem smp_of_minima {n : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {v}
    (h : (MinimaFiltration n γ).IsSolution B v) :
    (SMP n γ).IsSolution B (sorted v) := by
  have approx : ApproxMinima (Common.latticeOf B) γ (fam (greedy (List.ofFn v))) :=
    approxMinima_greedy (isLat_latP B) (List.forall_mem_ofFn_iff.2 h.1.1) fun x hx =>
      spanLe_le_of_mem (fun i => List.mem_ofFn.2 ⟨i, rfl⟩) _ (h.2 x hx)
  have all_kept : sorted v = toFn (greedy (List.ofFn v)) :=
    congrArg toFn ((pickBasis_spec _).2.1.eq_of_length ((approx.toIsFull.length_eq hB).trans (by simp))).symm
  rw [all_kept]
  refine smp_of_monotone hγ hB (approx.sol hB) fun i j le => ?_
  simpa only [vecR_toFn (approx.toIsFull.length_eq hB)] using (greedy_spec _).2.2.1 le

/-! ## The factors -/

section
variable {n : ℕ} {γ : ℚ}

theorem one_le_midG (hn : 1 ≤ n) (hγ : 1 ≤ γ) : 1 ≤ midG n γ :=
  one_le_mul_of_one_le_of_one_le (mod_cast hn) (one_le_pow₀ (one_le_hatG hγ))

theorem le_midG : (hatG (n + 1) γ : ℝ) ^ 2 * √n ≤ midG n γ :=
  calc (hatG (n + 1) γ : ℝ) ^ 2 * √n ≤ (hatG (n + 1) γ : ℝ) ^ 2 * n := by gcongr; exact sqrt_natCast_le n
    _ = (midG n γ : ℝ) := by simp [midG, mul_comm]

private theorem hatG_sq_le_pow (hn : 2 ≤ n) : (hatG n γ : ℝ) ^ 2 ≤ n ^ 70 * γ ^ 4 := by
  have two_le : (2 : ℝ) ≤ n := mod_cast hn
  have lg_le : logb 2 n ≤ n := by logs
  calc (hatG n γ : ℝ) ^ 2 ≤ 2 ^ 66 * n ^ 3 * logb 2 n * γ ^ 4 := hatG_sq_le hn
    _ ≤ n ^ 66 * n ^ 3 * n * γ ^ 4 := by gcongr
    _ = n ^ 70 * γ ^ 4 := by ring

/-- The factors are `poly(n, γ)`. -/
private theorem le_pow_of_sq_le {x : ℝ} {a b : ℕ} (hn : 2 ≤ n) (hγ : 1 ≤ γ) (h : x ^ 2 ≤ n ^ a * γ ^ b)
    (ha : a ≤ 2000 := by decide) (hb : b ≤ 2000 := by decide) : x ≤ (n * γ) ^ 1000 := by
  have one_le_n : (1 : ℝ) ≤ n := mod_cast one_le_two.trans hn
  have one_le_γ : (1 : ℝ) ≤ γ := mod_cast hγ
  refine le_of_sq_le_sq (h.trans ?_) (by positivity)
  calc (n : ℝ) ^ a * γ ^ b ≤ n ^ 2000 * γ ^ 2000 := by gcongr
    _ = ((n * γ) ^ 1000) ^ 2 := by rw [← pow_mul, mul_pow]

theorem hatG_le (hn : 2 ≤ n) (hγ : 1 ≤ γ) : (hatG n γ : ℝ) ≤ (n * γ) ^ 1000 :=
  le_pow_of_sq_le hn hγ (hatG_sq_le_pow hn)

theorem hatG_midG_le (hn : 2 ≤ n) (hγ : 1 ≤ γ) : (hatG n (midG n γ) : ℝ) ≤ (n * γ) ^ 1000 := by
  have succ_le : ((n + 1 : ℕ) : ℝ) ≤ n ^ 2 := mod_cast by nlinarith
  have mid_nonneg : (0 : ℝ) ≤ midG n γ := mod_cast zero_le_one.trans (one_le_midG (one_le_two.trans hn) hγ)
  have mid_le : (midG n γ : ℝ) ≤ n ^ 141 * γ ^ 4 :=
    calc (midG n γ : ℝ) = n * (hatG (n + 1) γ : ℝ) ^ 2 := by simp [midG]
      _ ≤ n * ((n + 1 : ℕ) ^ 70 * γ ^ 4) := by grw [hatG_sq_le_pow (hn.trans n.le_succ)]
      _ ≤ n * ((n ^ 2) ^ 70 * γ ^ 4) := by gcongr
      _ = n ^ 141 * γ ^ 4 := by ring
  refine le_pow_of_sq_le (a := 634) (b := 16) hn hγ ?_
  calc (hatG n (midG n γ) : ℝ) ^ 2 ≤ n ^ 70 * (midG n γ : ℝ) ^ 4 := hatG_sq_le_pow hn
    _ ≤ n ^ 70 * (n ^ 141 * γ ^ 4) ^ 4 := by gcongr
    _ = n ^ 634 * γ ^ 16 := by ring

/-- The factor `√n γ̂²` of the reduction from `CVP` is at most `C γ⁴ n^(7/2) lg n`. -/
theorem hatG_cvp_le (hn : 2 ≤ n) : (hatG (n + 1) γ : ℝ) ^ 2 * √n ≤ (2 ^ 71 : ℕ) * γ ^ 4 * √n ^ 7 * logb 2 n := by
  have lg_nonneg : 0 ≤ logb 2 n := zero_le_one.trans (one_le_logb_natCast hn)
  have succ_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * n := mod_cast by omega
  have lg_le : logb 2 (n + 1 : ℕ) ≤ 2 * logb 2 n := by logs
  calc (hatG (n + 1) γ : ℝ) ^ 2 * √n ≤ 2 ^ 66 * (n + 1 : ℕ) ^ 3 * logb 2 (n + 1 : ℕ) * γ ^ 4 * √n := by
        grw [hatG_sq_le (hn.trans n.le_succ)]
    _ ≤ 2 ^ 66 * (2 * n) ^ 3 * (2 * logb 2 n) * γ ^ 4 * √n := by grw [lg_le, succ_le]
    _ = 2 ^ 70 * γ ^ 4 * (n ^ 3 * √n) * logb 2 n := by ring
    _ = 2 ^ 70 * γ ^ 4 * √n ^ 7 * logb 2 n := by rw [pow_succ √n 6, pow_mul √n 2 3, sq_sqrt n.cast_nonneg]
    _ ≤ _ := by gcongr; norm_num

private theorem one_le_cvpFactor (hn : 2 ≤ n) (hγ : 1 ≤ γ) : (1 : ℝ) ≤ (2 ^ 71 : ℕ) * γ ^ 4 * √n ^ 7 * logb 2 n := by
  logs [one_le_logb_natCast hn]

end

/-! ## Between the plain problems and the common format -/

section
variable {κ : MadeBounds} {Γ : Ctx} {n g : Γ.ι → ℕ} {J W : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enc (W i)]
  {B : ∀ i, Search (J i) fun _ => W i} {c : Γ.ι → ℝ}

private theorem Composed.five_svp {r} (h : Composed κ Γ (fun i => SVP (n i) (c i)) B g r) :
    Composed κ Γ (fun i => latticeProblem (n i) (c i) 0) B g fun i x => .map .inl (r i x.1) :=
  h.map Poly.var.fst (.inl .var) (fun _ _ => id) fun _ _ v _ sol => ⟨v, rfl, sol⟩

private theorem Composed.five_sivp {r} (h : Composed κ Γ (fun i => SIVP (n i) (c i)) B g r) :
    Composed κ Γ (fun i => latticeProblem (n i) (c i) 1) B g fun i x => .map .inr (r i x.1) :=
  h.map Poly.var.fst (.inr .var) (fun _ _ => id) fun _ _ v _ sol => ⟨v, rfl, sol⟩

private theorem Composed.five_smp {r} (h : Composed κ Γ (fun i => SMP (n i) (c i)) B g r) :
    Composed κ Γ (fun i => latticeProblem (n i) (c i) 2) B g fun i x => .map .inr (r i x.1) :=
  h.map Poly.var.fst (.inr .var) (fun _ _ => id) fun _ _ v _ sol => ⟨v, rfl, sol⟩

private theorem Composed.five_sap {r} (h : Composed κ Γ (fun i => SAP (n i) (c i)) B g r) :
    Composed κ Γ (fun i => latticeProblem (n i) (c i) 3) B g fun i x => .map .inl (r i (x.1, x.2.2)) :=
  h.map (by poly) (.inl .var) (fun _ _ => id) fun _ _ v _ sol => ⟨v, rfl, sol⟩

private theorem Composed.five_cvp {r} (h : Composed κ Γ (fun i => CVP (n i) (c i)) B g r) :
    Composed κ Γ (fun i => latticeProblem (n i) (c i) 4) B g fun i x => .map .inl (r i (x.1, x.2.1)) :=
  h.map (by poly) (.inl .var) (fun _ _ => id) fun _ _ v _ sol => ⟨v, rfl, sol⟩

end

/-- The rank `n ≥ nZero` and the factor `γ ≥ 1` are computed. -/
structure Large (Γ : Ctx) (n : Γ.ι → ℕ) (γ : Γ.ι → ℚ) : Prop where
  rank : PolyU Γ n
  factor : Poly Γ γ
  one_le : ∀ i, 1 ≤ γ i
  large : ∀ i, nZero ≤ n i

namespace Large

variable {Γ : Ctx} {n : Γ.ι → ℕ} {γ : Γ.ι → ℚ} (h : Large Γ n γ)
include h

private theorem two_le (i) : 2 ≤ n i := le_trans (by decide) (h.large i)

private theorem pos (i) : 1 ≤ n i := one_le_two.trans (h.two_le i)

private theorem expo : PolyU Γ fun i => ceilLog (γ i) := polyU_ceilLog h.factor

private theorem le_hatG (i) : (γ i : ℝ) ≤ hatG (n i) (γ i) := mod_cast self_le_hatG (h.one_le i)

private theorem nonneg (i) : (0 : ℝ) ≤ γ i := mod_cast zero_le_one.trans (h.one_le i)

private theorem succ : Large Γ (fun i => n i + 1) γ := by poly

private theorem weaken {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} :
    Large (Γ.ext α P) (fun p => n p.1) fun p => γ p.1 :=
  ⟨h.rank.weaken, h.factor.weaken, fun _ => h.one_le _, fun _ => h.large _⟩

private theorem query (j : Fin 5) :
    Rdx Γ (fun i => latticeProblem (n i) (γ i) j) (fun i => latticeProblem (n i) (γ i) j)
      (fun i => ceilLog (γ i)) fun _ x => query x :=
  .refl h.expo fun _ => fits_five ratCast_le_two_pow_ceilLog j

private theorem poly_basis {P} :
    Poly (Γ.ext (fun i => RatMatrix (n i) (n i)) P) fun p => ((p.2.1, 0, []) : In (n p.1)) :=
  Poly.var.mk ((poly_zero h.rank).weaken.mk .nil)

private theorem askVec_svp : Rdx Γ (fun i => SVP (n i) (γ i)) (fun i => latticeProblem (n i) (γ i) 0)
    (fun i => ceilLog (γ i)) fun _ => askVec :=
  (h.query 0).post h.poly_basis (by poly) (fun _ _ => id) fun _ _ _ _ ⟨v, e, sol⟩ => ⟨v, e ▸ rfl, sol⟩

private theorem askVecs_sivp : Rdx Γ (fun i => SIVP (n i) (γ i)) (fun i => latticeProblem (n i) (γ i) 1)
    (fun i => ceilLog (γ i)) fun _ => askVecs :=
  (h.query 1).post h.poly_basis (by poly) (fun _ _ => id) fun _ _ _ _ ⟨v, e, sol⟩ => ⟨v, e ▸ rfl, sol⟩

private theorem askVecs_smp : Rdx Γ (fun i => SMP (n i) (γ i)) (fun i => latticeProblem (n i) (γ i) 2)
    (fun i => ceilLog (γ i)) fun _ => askVecs :=
  (h.query 2).post h.poly_basis (by poly) (fun _ _ => id) fun _ _ _ _ ⟨v, e, sol⟩ => ⟨v, e ▸ rfl, sol⟩

private theorem askVec_sap : Rdx Γ (fun i => SVP (n i) (γ i)) (fun i => latticeProblem (n i) (γ i) 3)
    (fun i => ceilLog (γ i)) fun _ => askVec :=
  (h.query 3).post h.poly_basis (by poly) (fun i _ => inst_SAP_nil (γ := γ i) (h.pos i))
    fun i _ _ hB ⟨v, e, sol⟩ => ⟨v, e ▸ rfl, svp_of_sap (h.pos i) hB sol⟩

private theorem askClose_cvp : Rdx Γ (fun i => CVP (n i) (γ i)) (fun i => latticeProblem (n i) (γ i) 4)
    (fun i => ceilLog (γ i)) fun _ => askClose :=
  (h.query 4).post (by poly) (by poly) (fun _ _ => id) fun _ _ _ _ ⟨v, e, sol⟩ => ⟨v, e ▸ rfl, sol⟩

private theorem sivpCvp {κ : MadeBounds} (hκ : κ.Good) : Composed κ Γ (fun i => SIVP (n i) (γ i))
    (fun i => CVP (n i) (γ i)) (fun i => ceilLog (γ i)) fun i => .smpByCvp (γ i) :=
  (rdx_smpCvp h.rank h.factor h.one_le hκ h.pos).of_sub fun i => sub_SIVP_SMP (h.nonneg i)

private theorem smpSivp {κ : MadeBounds} : Composed κ Γ (fun i => SMP (n i) (hatG (n i) (γ i)))
    (fun i => SIVP (n i) (γ i)) (fun i => ceilLog (γ i)) fun i B => .map sorted (.text (sameText (γ i) B)) := by
  exact (rdx_same h.rank h.factor h.one_le h.large).text.map .var (poly_sorted h.rank.weaken .var) (fun _ _ => id)
    fun i _ _ hB sol => smp_of_minima ((h.nonneg i).trans (h.le_hatG i)) hB sol.1

end Large

/-! ## Families of reductions -/

/-- A reduction for all `n ≥ nZero` and `γ ≥ 1`. -/
@[expose] def Fam (κ : MadeBounds) {I V J W : ℕ → Type} [∀ n, Enc (I n)] [∀ n, Enc (V n)] [∀ n, Enc (J n)]
    [∀ n, Enc (W n)] (A : ∀ n, ℚ → Search (I n) fun _ => V n) (B : ∀ n, ℚ → Search (J n) fun _ => W n)
    (r : ∀ n, ℚ → I n → Red (J n) (W n) (V n)) : Prop :=
  ∀ ⦃Γ : Ctx⦄ ⦃n : Γ.ι → ℕ⦄ ⦃γ : Γ.ι → ℚ⦄, Large Γ n γ →
    Composed κ Γ (fun i => A (n i) (γ i)) (fun i => B (n i) (γ i)) (fun i => ceilLog (γ i)) fun i => r (n i) (γ i)

/-- `SVP` reduces to the problem `j`. -/
abbrev ToSvp (κ : MadeBounds) (j : Fin 5) : Prop :=
  Fam κ (fun n γ => SVP n (hatG n γ)) (fun n γ => latticeProblem n γ j) fun _ γ => toSvp γ j

/-- The problem `j` reduces to `CVP`. -/
abbrev FromCvp (κ : MadeBounds) (j : Fin 5) : Prop :=
  Fam κ (fun n γ => latticeProblem n (hatG n γ) j) (fun n γ => CVP n γ) fun _ γ => fromCvp γ j

/-- The problem `j` reduces to `SIVP`. -/
abbrev FromSivp (κ : MadeBounds) (j : Fin 5) : Prop :=
  Fam κ (fun n γ => latticeProblem n (hatG n γ) j) (fun n γ => SIVP n γ) fun _ γ => fromSivp γ j

/-- The problem `j` reduces to the problem `k` in the same dimension. -/
abbrev Flat (κ : MadeBounds) (j k : Fin 5) : Prop :=
  Fam κ (fun n γ => latticeProblem n ((n * γ) ^ 1000) j) (fun n γ => latticeProblem (n + 0) γ k) fun _ γ =>
    flatText j k γ

variable {κ : MadeBounds} {j k : Fin 5}

private theorem toSvp_svp : ToSvp κ 0 := fun _ _ _ h => h.askVec_svp.text.of_sub fun i => sub_SVP (h.le_hatG i)

private theorem toSvp_sivp : ToSvp κ 1 := fun _ _ _ h =>
  (rdx_svpSivp h.rank h.factor h.one_le h.large).text.comp h.askVecs_sivp.text h.expo

private theorem toSvp_smp : ToSvp κ 2 := fun _ n γ h => by
  have svp := (h.askVecs_smp.text (κ := κ)).map (A' := fun i => SVP (n i) (γ i)) (c := fun _ => first) .var
    (by poly [Rand.first]) (fun _ _ => id) fun i _ _ _ => svp_of_smp (h.pos i)
  exact svp.of_sub fun i => sub_SVP (h.le_hatG i)

private theorem toSvp_sap : ToSvp κ 3 := fun _ _ _ h => h.askVec_sap.text.of_sub fun i => sub_SVP (h.le_hatG i)

private theorem toSvp_cvp (hκ : κ.Good) : ToSvp κ 4 := fun _ _ _ h =>
  ((rdx_svpCvp h.rank h.factor h.one_le hκ h.pos).comp h.askClose_cvp.text h.expo).of_sub fun i => sub_SVP (h.le_hatG i)

private theorem sivp_fromCvp (hκ : κ.Good) : FromCvp κ 1 := fun _ _ _ h =>
  (h.sivpCvp hκ).five_sivp.of_sub fun i => sub_five (h.le_hatG i) 1

private theorem smp_fromCvp (hκ : κ.Good) : FromCvp κ 2 := fun _ _ _ h =>
  (rdx_smpCvp h.rank h.factor h.one_le hκ h.pos).five_smp.of_sub fun i => sub_five (h.le_hatG i) 2

private theorem sap_fromCvp (hκ : κ.Good) : FromCvp κ 3 := fun _ _ _ h =>
  ((rdx_sapSivp h.rank h.factor h.one_le h.large).text.comp (h.sivpCvp hκ) h.expo).five_sap

private theorem cvp_fromCvp : FromCvp κ 4 := fun _ _ _ h =>
  (Rdx.refl h.expo fun _ => fits_CVP ratCast_le_two_pow_ceilLog).text.five_cvp.of_sub fun i => sub_five
    (h.le_hatG i) 4

private theorem sivp_fromSivp : FromSivp κ 1 := fun _ _ _ h =>
  (Rdx.refl h.expo fun _ => fits_SIVP ratCast_le_two_pow_ceilLog).text.five_sivp.of_sub fun i => sub_five
    (h.le_hatG i) 1

private theorem smp_fromSivp : FromSivp κ 2 := fun _ _ _ h => h.smpSivp.five_smp

private theorem sap_fromSivp : FromSivp κ 3 := fun _ _ _ h =>
  (rdx_sapSivp h.rank h.factor h.one_le h.large).text.five_sap

private theorem poly_midG {Γ : Ctx} {n : Γ.ι → ℕ} {γ : Γ.ι → ℚ} (hn : PolyU Γ n)
    (hat : Poly Γ fun i => hatG (n i + 1) (γ i)) : Poly Γ fun i => midG (n i) (γ i) := by
  poly [midG]

/-- Through `CVP` in dimension `n` and `SVP` in dimension `n + 1`. -/
private theorem fam_fiveText (hκ : κ.Good) (hj : FromCvp κ j) (hk : ToSvp κ k) :
    Fam κ (fun n γ => latticeProblem n ((n * γ) ^ 1000) j) (fun n γ => latticeProblem (n + 1) γ k) fun _ γ =>
      fiveText j k γ := by
  intro Γ n γ h
  refine .share (hatG.poly h.factor h.succ.rank) fun hat => ?_
  refine .share (poly_midG h.rank.weaken hat) fun factor => ?_
  have mid := Large.mk h.rank.weaken.weaken factor (fun _ => one_le_midG (h.pos _) (h.one_le _)) fun _ => h.large _
  refine ((hj mid).comp ?_ mid.expo).of_sub fun _ => sub_five (hatG_midG_le (h.two_le _) (h.one_le _)) j
  refine .of_sub (.comp ?_ (hk h.succ.weaken.weaken) (polyU_ceilLog hat.weaken)) fun _ => sub_CVP le_midG
  exact rdx_cvpSvp mid.rank hat.weaken (fun _ => one_le_hatG (h.one_le _)) hκ mid.pos

private theorem Flat.of (r) (h : Fam κ (fun n γ => latticeProblem n (hatG n γ) j) (fun n γ => latticeProblem n γ k) r)
    (text : ∀ n γ (x : In n), flatText j k γ x = r n γ x) : Flat κ j k := by
  obtain rfl : (fun _ γ => flatText j k γ) = r := by funext n γ x; exact text n γ x
  exact fun _ _ _ large => (h large).of_sub fun i => sub_five (hatG_le (large.two_le i) (large.one_le i)) j

private theorem flat_self (j : Fin 5) : Flat κ j j :=
  .of (fun _ _ x => .text (query x)) (fun _ _ _ h => (h.query j).text.of_sub fun i => sub_five (h.le_hatG i) j)
    (by simp [flatText])

private theorem flat_svp (h : ToSvp κ k) (ne : 0 ≠ k := by decide) : Flat κ 0 k :=
  .of (fun _ γ x => Red.map .inl (toSvp γ k x.1)) (fun _ _ _ large => (h large).five_svp) (by simp [flatText, ne])

private theorem flat_cvp (h : FromCvp κ j) (ne : j ≠ 4 ∧ j ≠ 0 := by decide) : Flat κ j 4 :=
  .of (fun _ γ x => (fromCvp γ j x).via γ fun y => .text (askClose y))
    (fun _ _ _ large => (h large).comp large.askClose_cvp.text large.expo) (by simp [flatText, ne])

private theorem flat_sivp (h : FromSivp κ j) (ne : j ≠ 1 ∧ j ≠ 0 := by decide) : Flat κ j 1 :=
  .of (fun _ γ x => (fromSivp γ j x).via γ fun B => .text (askVecs B))
    (fun _ _ _ large => (h large).comp large.askVecs_sivp.text large.expo) (by simp [flatText, ne])

/-- Through `SIVP`, as a solution of `SMP_γ` solves `SIVP_γ`. -/
private theorem flat_smp (h : FromSivp κ j) (ne : j ≠ 2 ∧ j ≠ 0 := by decide) : Flat κ j 2 := by
  refine .of (fun _ γ x => (fromSivp γ j x).via γ fun B => .text (askVecs B)) (fun _ _ _ large => ?_)
    (by simp [flatText, ne])
  exact (h large).comp (large.askVecs_smp.text.of_sub fun i => sub_SIVP_SMP (large.nonneg i)) large.expo

/-! ## The programs -/

/-- Below `nZero` the exact solution `e` is computed; the ranks start at `C`. -/
private theorem Fam.exists_orElse {I V J W : ℕ → Type} [∀ n, Enc (I n)] [∀ n, Enc (V n)] [∀ n, Enc.Injective (V n)]
    [∀ n, Enc (J n)] [∀ n, Enc (W n)]
    [∀ n, Dec (W n)] {A : ∀ n, ℚ → Search (I n) fun _ => V n} {B : ∀ n, ℚ → Search (J n) fun _ => W n} {r}
    {e : ∀ n, I n → V n} (C : ℕ) (h : Fam κ A B r)
    (rank : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {x : ∀ i, I (n i)}, Poly Γ x → PolyU Γ n)
    (dec : ∀ {Γ : Ctx} {n : Γ.ι → ℕ}, PolyU Γ n → PolyDec Γ fun i => W (n i))
    (exact : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {γ : Γ.ι → ℚ} {x : ∀ i, I (n i)}, (PBd Γ fun i => 2 ^ n i) → Poly Γ x →
      (∀ i, (A (n i) (γ i)).IsInstance (x i)) → Poly Γ fun i => e (n i) (x i))
    (sol : ∀ n ≥ C, ∀ γ, 1 ≤ γ → ∀ x, (A n γ).IsInstance x → (A n γ).IsSolution x (e n x)) :
    ∃ᵈ s : Made, ∀ n ≥ C, ∀ γ : ℚ, 1 ≤ γ →
      End.Finds s.oalg 0 γ {𝒪 | RandomFunction.Solves 𝒪 (B n γ) (2 / 3)} (A n γ) (2 / 3) ∧
        (nZero ≤ n → ∀ x, (A n γ).IsInstance x →
          (r n γ x).ExecutedBy κ.bounds s.oalg 0 (γ, x) (solBd (ceilLog γ))) := by
  let Numbers := {k : ℕ × ℚ // C ≤ k.1 ∧ 1 ≤ k.2}
  let Γ := posed (fun _ => 0) (fun k : Numbers => k.1.2) fun k => A k.1.1 k.1.2
  let n (i : Γ.ι) : ℕ := i.1.1.1
  let γ (i : Γ.ι) : ℚ := i.1.1.2
  have hγ : Poly Γ γ := poly_posed.2.1
  have hn : PolyU Γ n := rank poly_posed.2.2
  have small : Rdx (Γ.sub (n · < nZero)) (fun p => A (n p.1) (γ p.1)) (fun p => B (n p.1) (γ p.1))
      (fun p => ceilLog (γ p.1)) fun p x => .pure (some (e (n p.1) x)) := by
    refine .pure (exact ?_ .var fun p => p.2.2) fun p => sol _ p.1.1.2.1 _ p.1.1.2.2
    exact (PBd.const (2 ^ nZero)).of_le fun p => Nat.pow_le_pow_right two_pos p.1.2.le
  have large : Large (Γ.sub (¬n · < nZero)) (fun p => n p.1) fun p => γ p.1 :=
    ⟨hn.weakenSub, hγ.weakenSub, fun p => p.1.1.2.2, fun p => not_lt.1 p.2⟩
  obtain ⟨s, carries, finds⟩ := Rdx.exists_finds (A := fun k : Numbers => A k.1.1 k.1.2) (B := fun k => B k.1.1 k.1.2)
    (g := fun k => ceilLog k.1.2) (r := fun k x => orElse k.1.1 (e _ x) ((r k.1.1 k.1.2 x).alg κ))
    (.ite (by poly) small (h large).toReduction) (polyU_ceilLog hγ) (dec hn)
  refine ⟨s, fun n hn γ hγ => ⟨finds ⟨(n, γ), hn, hγ⟩, fun le x hx => Red.executedBy ?_
    ((h large).plays ⟨⟨⟨(n, γ), hn, hγ⟩, x, hx⟩, le.not_gt⟩ x hx)⟩⟩
  simpa only [orElse, le.not_gt, ite_false] using carries ⟨(n, γ), hn, hγ⟩ x hx

/-- P02 Corollary 17.5, first claim, with `C = 2^71`, for the programs of `exists_bounds` (closed in `Named/P02`). -/
theorem exists_cvpFromSivp (hκ : κ.Good) : ∃ᵈ s : Made, ∀ n₀ ≥ 2, CvpFromSivp n₀ s.oalg (2 ^ 71) κ.bounds := by
  have fam : Fam κ (fun n γ => CVP n ((2 ^ 71 : ℕ) * γ ^ 4 * √n ^ 7 * logb 2 n)) (fun n γ => SIVP (n + 1) γ)
      fun _ γ => cvpSivp γ := fun _ _ _ h =>
    (rdx_cvpSivp h.rank h.factor h.one_le hκ h.large).of_sub fun i => sub_CVP (hatG_cvp_le (h.two_le i))
  obtain ⟨s, hs⟩ := fam.exists_orElse (e := fun _ x => exactCVP x.1 x.2) 2
    (rank := fun hx => hx.fst.enum_of_matrix.un)
    (dec := fun hn => polyDec_vecs (.fin hn.un_succ) (.fin hn.un_succ))
    (exact := fun two hx basis =>
      poly_exactCVP hx.fst.enum_of_matrix.un hx.fst.enum_of_matrix.un two hx.fst basis hx.snd)
    (sol := fun _ hn _ hγ x hx =>
      (sub_CVP (one_le_cvpFactor hn hγ) x hx).2 _ (by simpa using exactCVP_sol hx x.2))
  exact ⟨s, fun _ h => ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    fun n hn γ hγ => (hs n (h.trans hn) γ hγ).imp_left
    (⟨(total_SIVP (mod_cast hγ)).exists_orc, ·⟩)⟩⟩

/-- `P` reduces `i` to `j`, and executes `r` in large dimensions. -/
private def Closes (κ : MadeBounds) (P : PolyOracleProgram) (i j : Fin 5) (d : ℕ)
    (r : ∀ n, ℚ → In n → Red (In (n + d)) (Sol (n + d)) (Sol n)) : Prop :=
  ∀ n ≥ 1, ∀ γ : ℚ, 1 ≤ γ →
    End.Finds P 0 γ {𝒪 | RandomFunction.Solves 𝒪 (latticeProblem (n + d) γ j) (2 / 3)}
      (latticeProblem n ((n * γ) ^ 1000) i) (2 / 3) ∧
      (nZero ≤ n → ∀ x : In n, (latticeProblem n ((n * γ) ^ 1000) i).IsInstance x →
        (r n γ x).ExecutedBy κ.bounds P 0 (γ, x) (solBd (ceilLog γ)))

/-- The program `P` executes the reduction from the problem `i` to the problem `j`. -/
private def Does (κ : MadeBounds) (P : PolyOracleProgram) (i j : Fin 5) : Prop :=
  Closes κ P i j (raises i j).toNat fun _ γ x => reduction i j γ x (raises i j)

private theorem Fam.exists_closes {d : ℕ} {r}
    (h : Fam κ (fun n γ => latticeProblem n ((n * γ) ^ 1000) j) (fun n γ => latticeProblem (n + d) γ k) r) :
    ∃ᵈ s : Made, Closes κ s.oalg j k d r := by
  exact h.exists_orElse 1 (rank := fun hx => hx.fst.enum_of_matrix.un)
    (dec := fun hn => by poly [PolyDec.sum, polyDec_vecs, polyDec_vec])
    (exact := fun two hx inst => by poly [poly_exactFive, isBasis_of_five])
    fun _ hn _ hγ =>
      exactFive_sol_of_one_le hn (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (mod_cast hn) (mod_cast hγ))) j

private theorem Flat.does (h : Flat κ j k) (flat : raises j k = false := by rfl) :
    ∃ᵈ s : Made, Does κ s.oalg j k := by
  obtain ⟨s, closes⟩ := h.exists_closes
  exact ⟨s, by rwa [Does, flat]⟩

private theorem FromCvp.does (hj : FromCvp κ j) (hκ : κ.Good) (hk : ToSvp κ k) (up : raises j k = true := by rfl) :
    ∃ᵈ s : Made, Does κ s.oalg j k := by
  obtain ⟨s, closes⟩ := (fam_fiveText hκ hj hk).exists_closes
  exact ⟨s, by rwa [Does, up]⟩

private theorem table {α : Type} {P : Fin 5 → α → Prop} (h₀ : ∃ᵈ a, P 0 a) (h₁ : ∃ᵈ a, P 1 a) (h₂ : ∃ᵈ a, P 2 a)
    (h₃ : ∃ᵈ a, P 3 a) (h₄ : ∃ᵈ a, P 4 a) : ∃ᵈ f : Fin 5 → α, ∀ i, P i (f i) := by
  obtain ⟨a₀, h₀⟩ := h₀
  obtain ⟨a₁, h₁⟩ := h₁
  obtain ⟨a₂, h₂⟩ := h₂
  obtain ⟨a₃, h₃⟩ := h₃
  obtain ⟨a₄, h₄⟩ := h₄
  refine ⟨![a₀, a₁, a₂, a₃, a₄], fun i => ?_⟩
  fin_cases i
  exacts [h₀, h₁, h₂, h₃, h₄]

/-- P02 Corollary 17.5, second claim, with `C = 1000`; the dimension grows by one only if `raises i j`. For the programs
of `exists_bounds` (closed in `Named/P02`). -/
theorem exists_fiveProblems (hκ : κ.Good) : ∃ᵈ R : Fin 5 → Fin 5 → Made,
    ∀ n₀ ≥ 1, FiveProblems n₀ 1000 (fun i j => (R i j).oalg) κ.bounds := by
  let P (i j : Fin 5) (s : Made) := Does κ s.oalg i j
  have svp := table (P := P 0) (flat_self 0).does (flat_svp toSvp_sivp).does (flat_svp toSvp_smp).does
    (flat_svp toSvp_sap).does (flat_svp (toSvp_cvp hκ)).does
  have sivp := table (P := P 1) ((sivp_fromCvp hκ).does hκ toSvp_svp) (flat_self 1).does (flat_smp sivp_fromSivp).does
    ((sivp_fromCvp hκ).does hκ toSvp_sap) (flat_cvp (sivp_fromCvp hκ)).does
  have smp := table (P := P 2) ((smp_fromCvp hκ).does hκ toSvp_svp) (flat_sivp smp_fromSivp).does (flat_self 2).does
    ((smp_fromCvp hκ).does hκ toSvp_sap) (flat_cvp (smp_fromCvp hκ)).does
  have sap := table (P := P 3) ((sap_fromCvp hκ).does hκ toSvp_svp) (flat_sivp sap_fromSivp).does
    (flat_smp sap_fromSivp).does (flat_self 3).does (flat_cvp (sap_fromCvp hκ)).does
  have cvp := table (P := P 4) (cvp_fromCvp.does hκ toSvp_svp) (cvp_fromCvp.does hκ toSvp_sivp)
    (cvp_fromCvp.does hκ toSvp_smp) (cvp_fromCvp.does hκ toSvp_sap) (flat_self 4).does
  obtain ⟨R, hR⟩ := table (P := fun i (row : Fin 5 → Made) => ∀ j, P i j (row j)) svp sivp smp sap cvp
  exact ⟨R, fun _ h => ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    fun i j n hn γ hγ => (hR i j n (h.trans hn) γ hγ).imp_left
    (⟨Search.Total.exists_orc fun x hx =>
      ⟨_, exactFive_sol_of_one_le ((h.trans hn).trans (Nat.le_add_right ..)) (mod_cast hγ) j x hx⟩, ·⟩)⟩⟩

end QL.P02.Five
