/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.FourSystems.Basic
import QL.Prob.Uniform.Matrix
import QL.Comb.Average
import QL.LinAlg.Field.Rank

/-! # Random systems (Section 37.4, Step 4 of the proof of Lemma 37.10) -/

public section

namespace QL.Four

open Matrix QL.Sieve F2
open scoped BigOperators

variable {n n' n'' d : ℕ}

/-- The image of a uniform element under an additive map onto `H`, shifted by a constant, is uniform. -/
theorem expect_comp {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] {φ : G → H}
    (hφ : ∀ x y, φ (x + y) = φ x + φ y) (hs : Function.Surjective φ) (a : H) (F : H → ℝ) :
    𝔼 g, F (a + φ g) = 𝔼 h, F h :=
  (Fintype.expect_comp_of_surjective (.mk' φ hφ) hs fun h => F (a + h)).trans
    (Fintype.expect_equiv (Equiv.addLeft a) _ _ fun _ => rfl)

/-- If `f` is an involution of `A × B`, the first component of the image of a uniform pair is uniform. -/
theorem expect_fst_of_involutive {A B : Type} [Fintype A] [Fintype B] [Nonempty B] {f : A × B → A × B}
    (hf : f.Involutive) (F : A → ℝ) : 𝔼 a, F a = 𝔼 a, 𝔼 b, F (f (a, b)).1 := by
  rw [← Finset.expect_product', Finset.univ_product_univ,
    Fintype.expect_bijective _ hf.bijective _ (fun z => F z.1) fun _ => rfl, ← Finset.univ_product_univ,
    Finset.expect_product]
  simp only [Fintype.expect_const]

/-- A uniform matrix over `𝔽₂` with `a` rows and `b` columns is surjective except with probability `≤ 2^(a-b)`: each of
the `2^a - 1` nonzero vectors is orthogonal to all columns with probability `2^(-b)` (`pr_exists_vecMul_le`). -/
theorem expect_not_surjective (a b : ℕ) :
    𝔼 c : Fin b → V a, (if Function.Surjective (Matrix.of fun k t => c t k).mulVec then 0 else 1 : ℝ) ≤
      2 ^ ((a : ℤ) - b) := by
  have union := pr_exists_vecMul_le (ι := Fin a) (0 : Fin b → ZMod 2)
  rw [← uniformLaw_map_transpose, PMF.pr_map, Set.preimage_ofPred_eq, ← PMF.ex_boole,
    PMF.ex_uniform] at union
  refine le_trans (Finset.expect_le_expect fun c _ => ?_) (union.trans_eq (by simp [zpow_sub₀]))
  split_ifs with onto dependent independent
  · exact zero_le_one
  · rfl
  · rfl
  · exact (independent (not_linearIndependent_row_iff.1 (mt mulVec_surjective_iff.2 onto))).elim

namespace System

/-- Lemma 37.10, Step 4: `γ⁰(z)`, which is determined by `E`. On `D` the sum of the vectors `z_t (v_t mod 2)` is even,
and `γ⁰(z)` is its half modulo `2`. -/
private def γ₀ (E : Matrix (Fin n'') (Fin n) (ZMod 2)) (z : V n) : V n'' :=
  msb (∑ t, (z t).val • fun k => ((E k t).val : ZMod 4))

/-- `γ(z) = γ⁰(z) + ∑ z_t s_t` with the vectors `s_t` of most significant bits of the `v_t`. -/
private theorem msb_g (s : System n n' n'') (z : V n) (k : Fin n'') :
    msb (s.g z) k = γ₀ s.E z k + ∑ t, z t * msb (s.v t) k := by
  have split : ∀ (x : ZMod 4) (a : ZMod 2),
      a.val • x = a.val • ((x.val : ZMod 2).val : ZMod 4) + dbl (a * (x.val / 2 : ℕ)) := by decide
  have key : ∀ (x : ZMod 4) (b : ZMod 2), (((x + dbl b).val / 2 : ℕ) : ZMod 2) = ((x.val / 2 : ℕ) : ZMod 2) + b := by
    decide
  simp only [g, γ₀, msb, E, lsb, of_apply, Finset.sum_apply, Pi.smul_apply]
  rw [← key, map_sum, ← Finset.sum_add_distrib]
  simp only [← split]

/-- The system with the same `L`, `E`, `l₀`, `f₀` whose vectors of most significant bits are the `σ_t`. -/
private def shift (s : System n n' n'') (σ : Fin n → V n'') : System n n' n'' :=
  { s with v := fun t k => (s.E k t).val + 2 * ((σ t k).val : ZMod 4) }

variable (s : System n n' n'') (σ : Fin n → V n'')

private theorem shift_E : (s.shift σ).E = s.E := by
  have key : ∀ a b : ZMod 2, (((a.val : ZMod 4) + 2 * (b.val : ZMod 4)).val : ZMod 2) = a := by decide
  ext k t
  exact key _ _

private theorem msb_shift (t : Fin n) : msb ((s.shift σ).v t) = σ t := by
  have key : ∀ a b : ZMod 2, ((((a.val : ZMod 4) + 2 * (b.val : ZMod 4)).val / 2 : ℕ) : ZMod 2) = b := by decide
  ext k
  exact key _ _

private theorem shift_LE : (s.shift σ).LE = s.LE := by rw [LE, shift_E]; rfl

/-- `U` depends only on `(L, E)`. -/
private theorem shift_u (m : ℕ) : (s.shift σ).u m = s.u m := by unfold u; rw [shift_E, shift_LE]

private theorem shift_M (m : ℕ) (y : V n) :
    (s.shift σ).M ((s.shift σ).u m) y = .of fun k i => ((fun i k => γ₀ s.E (s.u m i) k + s.B y (s.u m i) k) +
      fun i k => ∑ t, s.u m i t * σ t k : Fin m → V n'') i k := by
  ext k i
  simp only [M, B, msb_g, msb_shift, shift_E, shift_u, of_apply, Pi.add_apply]
  ring

/-- For fixed `L`, `E` and `y`, and independent uniform `s_t`, the map `M_y` is uniform; … -/
private theorem expect_M_eq (hn : n' + n'' + (n'' + 1) * (n'' + d) ≤ n) (y : V n)
    (F : Matrix (Fin n'') (Fin (n'' + d)) (ZMod 2) → ℝ) :
    𝔼 σ, F ((s.shift σ).M ((s.shift σ).u (n'' + d)) y) = 𝔼 c : Fin (n'' + d) → V n'', F (.of fun k i => c i k) := by
  have hs := (mulVec_surjective_iff (A := .of (s.u (n'' + d)))).2 (linearIndependent_u hn)
  simp only [shift_M]
  exact expect_comp (φ := fun (σ : Fin n → V n'') i k => ∑ t, s.u (n'' + d) i t * σ t k)
    (fun x y => by ext; simp [mul_add, Finset.sum_add_distrib]) (fun z => by
      choose x hx using fun k => hs fun i => z i k
      exact ⟨fun t k => x k t, funext₂ fun i k => congrFun (hx k) i⟩) _ fun c => F (.of fun k i => c i k)

/-- … hence it is surjective except with probability at most `2^(-d)`. -/
private theorem expect_M (hn : n' + n'' + (n'' + 1) * (n'' + d) ≤ n) (y : V n) :
    𝔼 σ, (if Function.Surjective ((s.shift σ).M ((s.shift σ).u (n'' + d)) y).mulVec then 0 else 1 : ℝ) ≤
      (2 ^ d : ℝ)⁻¹ := by
  refine ((s.expect_M_eq hn y fun A => if Function.Surjective A.mulVec then 0 else 1).trans_le
    (expect_not_surjective _ _)).trans_eq ?_
  simp

/-- `∑ r(y)` is at least the proportion of the `y₁ ∈ W` for which `M_y₁` is surjective. -/
private theorem one_sub_sum_r_le {s : System n n' n''} (h : s.FullRank) : 1 - ∑ y, s.r d y ≤
    𝔼 y with s.LE *ᵥ y = s.rhs, (if Function.Surjective (s.M (s.u (n'' + d)) y).mulVec then 0 else 1 : ℝ) := by
  have hW : (s.cardW : ℝ) = (Finset.univ.filter fun y => s.LE *ᵥ y = s.rhs).card := by
    rw [cardW, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h0 : (0 : ℝ) < s.cardW := by rw [h.cardW]; positivity
  rw [sum_r h, Finset.expect_eq_sum_div_card, ← hW, one_sub_div h0.ne', hW, Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← Finset.filter_filter, Finset.card_filter (fun y => s.count (n'' + d) y ≠ 0),
    Finset.card_eq_sum_ones]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y hy => ?_) (Finset.sum_nonneg fun _ _ => zero_le_one)
  by_cases hM : Function.Surjective (s.M (s.u (n'' + d)) y).mulVec
  · obtain ⟨c, hc⟩ := hM (msb (s.f y))
    have : Nonempty {c // s.f (y + s.emb c) = 0} := ⟨c, (f_add_emb_eq_zero_iff (Finset.mem_filter.1 hy).2 c).2 hc⟩
    simp [hM, count]
  · rw [ite_eq_right hM]; split_ifs <;> norm_num

private theorem expect_shift (hn : n' + n'' + (n'' + 1) * (n'' + d) ≤ n) :
    𝔼 σ, (1 - ∑ y, (s.shift σ).r d y) ≤ (if Function.Surjective s.LE.mulVec then 0 else 1) + (2 ^ d : ℝ)⁻¹ := by
  split_ifs with h
  · have hr (σ) : (s.shift σ).FullRank := by rw [FullRank, shift_LE]; exact mulVec_surjective_iff.1 h
    refine (Finset.expect_le_expect fun σ _ => one_sub_sum_r_le (hr σ)).trans ?_
    simp only [shift_LE, show ∀ σ, (s.shift σ).rhs = s.rhs from fun _ => rfl]
    rw [Finset.expect_comm, zero_add]
    obtain ⟨y, hy⟩ := h s.rhs
    exact Finset.expect_le ⟨y, by simpa using hy⟩ fun y _ => s.expect_M hn y
  · refine Finset.expect_le Finset.univ_nonempty fun σ _ => ?_
    have := Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => (s.shift σ).r_nonneg (d := d) y
    have : (0 : ℝ) ≤ (2 ^ d)⁻¹ := by positivity
    linarith

private theorem LE_left (k : Fin n') (t : Fin n) : s.LE (Fin.castAdd n'' k) t = s.L k t :=
  congrFun (Fin.append_left s.L s.E k) t

private theorem LE_right (k : Fin n'') (t : Fin n) : s.LE (Fin.natAdd n' k) t = ((s.v t k).val : ZMod 2) :=
  congrFun (Fin.append_right s.L s.E k) t

/-- The system has full rank modulo `2` except with probability at most `2^(n' + n'' - n)`. -/
private theorem expect_LE (l₀ : V n') (f₀ : Fin n'' → ZMod 4) :
    𝔼 c : Fin n → V n' × (Fin n'' → ZMod 4),
      (if Function.Surjective (ofCols c l₀ f₀).LE.mulVec then 0 else 1 : ℝ) ≤ 2 ^ (((n' + n'' : ℕ) : ℤ) - n) := by
  let columns (c : Fin n → V n' × (Fin n'' → ZMod 4)) (t : Fin n) : V (n' + n'') := fun k => (ofCols c l₀ f₀).LE k t
  have additive x y : columns (x + y) = columns x + columns y := funext₂ fun t k => by
    induction k using Fin.addCases <;> simp only [columns, Pi.add_apply, LE_left, LE_right]
    exacts [rfl, congrFun ((lsbHom _).map_add (x t).2 (y t).2) _]
  have onto : columns.Surjective := fun z => by
    refine ⟨fun t => (fun k => z t (Fin.castAdd _ k), fun k => (z t (Fin.natAdd _ k)).val), funext₂ fun t k => ?_⟩
    induction k using Fin.addCases <;> simp only [columns, LE_left, LE_right]
    exacts [rfl, congrFun (lsb_val fun k => z t (Fin.natAdd _ k)) _]
  have uniform := expect_comp additive onto 0
    fun c => if Function.Surjective (Matrix.of fun k t => c t k).mulVec then 0 else 1
  simp only [zero_add] at uniform
  exact uniform.trans_le (expect_not_surjective _ _)

/-- Conditionally on `L`, `E`, `l₀` and `f₀` the `s_t` are independent and uniform: a system whose columns are uniform
is obtained by choosing `L` and `E` first and then, independently, the `s_t`. -/
private theorem expect_cond (l₀ : V n') (f₀ : Fin n'' → ZMod 4) (F : System n n' n'' → ℝ) :
    𝔼 c : Fin n → V n' × (Fin n'' → ZMod 4), F (ofCols c l₀ f₀) = 𝔼 c : Fin n → V n' × (Fin n'' → ZMod 4), 𝔼 σ,
      F ((ofCols c l₀ f₀).shift σ) := by
  let swapMsb (x : (Fin n → V n' × (Fin n'' → ZMod 4)) × (Fin n → V n'')) :
      (Fin n → V n' × (Fin n'' → ZMod 4)) × (Fin n → V n'') :=
    (fun t => ((x.1 t).1, ((ofCols x.1 l₀ f₀).shift x.2).v t), fun t => msb (x.1 t).2)
  have inv : Function.Involutive swapMsb := fun x => by
    have key : ∀ (x : ZMod 4) (b : ZMod 2), ((((((x.val : ZMod 2).val : ZMod 4) + 2 * (b.val : ZMod 4)).val :
      ZMod 2).val : ZMod 4) + 2 * (((x.val / 2 : ℕ) : ZMod 2).val : ZMod 4)) = x := by decide
    exact Prod.ext (funext fun t => Prod.ext rfl (funext fun k => key _ _)) (funext (msb_shift _ _))
  exact expect_fst_of_involutive inv fun c => F (ofCols c l₀ f₀)

/-- 37.10 (b), for fixed `(l₀, f₀)`. -/
private theorem expect_flag (_hd : 1 ≤ d) (hn : n' + n'' + (n'' + 1) * (n'' + d) ≤ n) (l₀ : V n')
    (f₀ : Fin n'' → ZMod 4) :
    𝔼 c : Fin n → V n' × (Fin n'' → ZMod 4), (1 - ∑ y, (ofCols c l₀ f₀).r d y) ≤ 2 * (2 ^ d : ℝ)⁻¹ := by
  have rank_fails : (2 : ℝ) ^ (((n' + n'' : ℕ) : ℤ) - n) ≤ (2 ^ d : ℝ)⁻¹ := by
    rw [← zpow_natCast, ← _root_.zpow_neg]
    have : n' + n'' + d ≤ n := by nlinarith
    exact zpow_le_zpow_right₀ one_le_two (by omega)
  rw [expect_cond l₀ f₀ fun s => 1 - ∑ y, s.r d y]
  refine (Finset.expect_le_expect fun c _ => expect_shift _ hn).trans ?_
  rw [Finset.expect_add_distrib, Fintype.expect_const]
  linarith [expect_LE (n := n) l₀ f₀]

/-- The random system whose columns `(l_t, v_t)` are independent and uniform, and independent of `(l₀, f₀)`, which has
the law `μ`. -/
@[expose] noncomputable def random (n : ℕ) (μ : PMF (V n' × (Fin n'' → ZMod 4))) : PMF (System n n' n'') :=
  μ.bind fun p => (PMF.uniformOfFintype (Fin n → V n' × (Fin n'' → ZMod 4))).map fun c => ofCols c p.1 p.2

theorem ex_random (μ : PMF (V n' × (Fin n'' → ZMod 4))) (F : System n n' n'' → ℝ) : (random n μ).expectation F =
    μ.expectation fun p => 𝔼 c : Fin n → V n' × (Fin n'' → ZMod 4), F (ofCols c p.1 p.2) := by
  have : Finite (System n n' n'') :=
    .of_injective (fun s => (s.L, s.l₀, s.v, s.f₀)) fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simpa using h
  rw [random, PMF.HasEx.ex_bind]
  simp only [PMF.ex_map_eq, PMF.ex_uniform]

/-- 37.10 (b) -/
theorem ex_flag (hd : 1 ≤ d) (hn : n' + n'' + (n'' + 1) * (n'' + d) ≤ n) (μ : PMF (V n' × (Fin n'' → ZMod 4))) :
    (random n μ).expectation (fun s => 1 - ∑ y, s.r d y) ≤ 2 * (2 ^ d : ℝ)⁻¹ :=
  (ex_random μ _).trans_le (PMF.ex_le fun p _ => expect_flag hd hn p.1 p.2)

end System

end QL.Four
