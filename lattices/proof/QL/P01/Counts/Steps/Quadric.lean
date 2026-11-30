/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Steps.Round
import QL.Poly.Tactic.Reuse.Keep
import QL.P01.Data.Checked
import QL.P01.Data.Input.Place
import QL.Comb.List.Split
public import QL.P01.DescentSetup.Quadric

/-! # Steps and bit lengths in Lemma 22.18, Proposition 22.19 and Proposition 22.6: Proposition D.4 -/

public section

set_option linter.unusedSectionVars false

namespace QL

open Matrix Descent

/-! ## The functions of Section 22 on forms and functionals are composed of elementary computations -/

section
variable {Γ : Ctx} {𝒜 : Γ.ι → Type} [∀ i, LinearOrder (𝒜 i)] [∀ i, OrderBot (𝒜 i)] [∀ i, Enumeration (𝒜 i)]
  [∀ i, Enc (𝒜 i)] [∀ i, Enc.Injective (𝒜 i)]

@[poly high] theorem Poly.enum_eq_bot {α : ∀ i, 𝒜 i} (hle : PolyLe Γ 𝒜) (hα : Poly Γ α) : Poly Γ fun i => α i = ⊥ :=
  (forall_enum hle.enum_of_fun (enum_le hle.weaken hα.weaken var)).congr fun _ => propext isBot_iff_eq_bot

@[poly high] theorem Poly.enum_ne_bot {α : ∀ i, 𝒜 i} (hle : PolyLe Γ 𝒜) (hα : Poly Γ α) : Poly Γ fun i => α i ≠ ⊥ :=
  (enum_eq_bot hle hα).not

end

/-! #### The objects of Definition 22.7 -/

derive_poly expOmega
derive_poly nearestInt given unary (2 ^ k)
derive_poly Descent.slope as LowElt given unary (2 ^ k)

@[poly] theorem Poly.slope {Γ : Ctx} {k : Γ.ι → ℕ} {S : ∀ i, Submodule (EN (k i)) (Fin 2 → EN (k i))}
    (hk : PolyU Γ fun i => 2 ^ k i) (hS : Poly Γ S) : Poly Γ fun i => Descent.slope (S i) :=
  LowElt.resize (by poly) (.en_one hk) (by poly [Descent.slope])

derive_poly chiSq pairOf given unary (2 ^ k), enum ι

/-- The vector `u` of Definition 22.7; `P⁻¹ χ` is computed once. -/
@[poly] theorem Poly.axis {Γ : Ctx} {k : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {P : ∀ i, Matrix (ι i) (ι i) (EN (k i))}
    {χ : ∀ i, ι i → EN (k i)} (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ ι) (hP : Poly Γ P) (hχ : Poly Γ χ) :
    Poly Γ fun i => axis (P i) (χ i) :=
  (mulVec (.en_one hk) (matrix_inv hP) hχ).share fun dual => smul_vec
    (field_inv (dotProduct (en_one hk.weaken) hχ.weaken dual)) dual

derive_poly Pair.u given unary (2 ^ k), enum ι
derive_poly Pair.u [axis] as LowVec given unary (2 ^ k), enum ι
derive_poly nearestInt as LowElt given unary (2 ^ k), (ht : LowElt Γ t)
derive_poly Pair.f as Low given (hξ : LowVec Γ ξ)
derive_poly Pair.f Pair.pull Pair.pullback Par.pullback given unary (2 ^ k), enum ι

/-! #### The numbers and sets of an improvement step -/

derive_poly Calculus.highSet given enum 𝒜
derive_poly Calculus.lowSet given (hle : PolyLe Γ 𝒜)
derive_poly Calculus.lam₀

@[poly] theorem LowVec.psi {Γ : Ctx} {k : Γ.ι → ℕ} {ι : Γ.ι → Type} {Θ μ : Γ.ι → ℚ} {χ : ∀ i, ι i → EN (k i)}
    (hΘ : Poly Γ Θ) (hμ : Poly Γ μ) (hχ : LowVec Γ χ) : LowVec Γ fun i => Calculus.psi (Θ i) (μ i) (χ i) := by
  poly [Calculus.psi]

derive_poly Calculus.K₁ as Low given enum ι, C.L.T, (hK₀ : Low Γ K₀)
derive_poly Calculus.majorant Calculus.K₁ given unary (2 ^ k), enum ι, C.L.T

section
variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι ι' υ 𝒜 : Γ.ι → Type} {κ : ∀ i, 𝒜 i → Type} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, Fintype (ι' i)]
  [∀ i, DecidableEq (ι' i)] [∀ i, Enumeration (ι' i)] [∀ i, Enc (ι' i)] [∀ i, Enc.Injective (ι' i)] [∀ i, Fintype (υ i)]
  [∀ i, Fintype (𝒜 i)] [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)] [∀ i, Enc.Injective (𝒜 i)] [∀ i α, Fintype (κ i α)]
  [∀ i α, DecidableEq (κ i α)] [∀ i α, Enumeration (κ i α)] [∀ i α, Enc (κ i α)] [∀ i α, Enc.Injective (κ i α)]
  {C : ∀ i, Calculus (EN (k i)) (ι i) (ι' i) (υ i) (𝒜 i) (κ i)} {X : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {Θ μ : Γ.ι → ℚ}
  {χ ξ : ∀ i, ι i → EN (k i)} {d : ∀ i, Pair (k i) (ι i)} {P : Γ.ι → Par}

/-! #### Heights -/

@[poly] theorem Low.calculus_Tpsi (hz : PolyIdx₂ Γ ι ι' κ) (hC : Poly Γ C) (hχ : LowVec Γ χ) :
    Low Γ fun i => (C i).Tpsi (χ i) := by poly [Calculus.Tpsi]

@[poly] theorem Low.calculus_values (hz : PolyIdx₂ Γ ι ι' κ) (hC : Poly Γ C) (hχ : LowVec Γ χ) :
    Low Γ fun i => (C i).values ((C i).Tpsi (χ i)) :=
  have gram : Low Γ fun i => (C i).halfᵀ * (C i).Tpsi (χ i) * (C i).half := by poly
  (LowOn.mul gram gram).mono fun _ _ ⟨a, b, e⟩ => ⟨_, _, ⟨a, b, rfl⟩, ⟨a, b, rfl⟩, e.trans (sq _)⟩

theorem Low.calculus_Q (hz : PolyIdx₂ Γ ι ι' κ) (hC : Poly Γ C) (hχ : LowVec Γ χ)
    (e : ∀ i, (C i).invᵀ * (C i).values ((C i).Tpsi (χ i)) * (C i).inv = (C i).Q (χ i)) :
    Low Γ fun i => (C i).Q (χ i) :=
  funext e ▸ (by poly : Low Γ fun i => (C i).invᵀ * (C i).values ((C i).Tpsi (χ i)) * (C i).inv)

namespace Poly

variable (hk : PolyU Γ fun i => 2 ^ k i)
include hk

@[poly] theorem par_query {t : ∀ i, EN (k i)} (hP : Poly Γ P) (ht : Poly Γ t) : Poly Γ fun i => (P i).query (t i) :=
  query_mk hk (by poly) (by poly) (by poly)

/-- `Φ`, from the vector `u`. -/
theorem pair_Φ (hι : PolyEnum Γ ι) (hd : Poly Γ d) (hu : Poly Γ fun i => (d i).u) : Poly Γ fun i => (d i).Φ :=
  (by poly : Poly Γ fun i => (d i).Φ' + (2 ^ 8 * 2 ^ k i - (d i).u ⬝ᵥ (d i).Φ' *ᵥ (d i).u) • sqf (d i).χ)

/-- `ξ°`, from the number `t(ξ)`. -/
theorem pair_circ (hι : PolyEnum Γ ι) (hd : Poly Γ d) (hξ : Poly Γ ξ) (ht : Poly Γ fun i => ξ i ⬝ᵥ (d i).u) :
    Poly Γ fun i => (d i).circ (ξ i) :=
  (by poly : Poly Γ fun i => ξ i - (ξ i ⬝ᵥ (d i).u) • (d i).χ)

@[poly] theorem pair_cut {J : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))} {z : ∀ i, EN (k i)} (hι : PolyEnum Γ ι)
    (hd : Poly Γ d) (hJ : Poly Γ J) (hξ : Poly Γ ξ) (hz : Poly Γ z) : Poly Γ fun i => (d i).cut (J i) (ξ i) (z i) := by
  have kernel (i) : LinearMap.ker (Matrix.fromRows (1 - QL.projOf (J i))
      (Matrix.replicateRow Unit (ξ i - z i • (d i).χ))).mulVecLin = (d i).cut (J i) (ξ i) (z i) := by
    rw [Matrix.ker_fromRows, ker_one_sub_projOf, Pair.cut]
    ext
    simp [funext_iff, replicateRow_mulVec_eq_const]
  exact .congr (of_projOf (Low.resize (by poly) (en_one hk) hι hι
    (Poly.ker_mulVecLin (en_one hk) hι (by poly)).projOf) fun _ => rfl) kernel

/-! #### Forms on `Σ` -/

variable (hz : PolyIdx₂ Γ ι ι' κ) (hC : Poly Γ C)
include hz hC

/-- The values of `T'_ψ ⊗ T'_ψ` at the `(w_k, w_k')`. -/
theorem calculus_values (hχ : Poly Γ χ) : Poly Γ fun i => (C i).values ((C i).Tpsi (χ i)) := by
  have gram : Poly Γ fun i => (C i).halfᵀ * (C i).Tpsi (χ i) * (C i).half := by poly [Calculus.Tpsi]
  exact (Low.calculus_values hz hC (.of_poly hχ)).resize (en_one hk) hz.snd.idx_ι hz.snd.idx_ι
    (gram.matrix_map (var.ring_pow (un_const 2)))

/-- The form with these values. -/
theorem calculus_form (hχ : Poly Γ χ) (values : Poly Γ fun i => (C i).values ((C i).Tpsi (χ i))) :
    Poly Γ fun i => (C i).invᵀ * (C i).values ((C i).Tpsi (χ i)) * (C i).inv := by poly

section
variable (hΘ : Poly Γ Θ) (hμ : Poly Γ μ) (hχ : Poly Γ χ) (hQ : Poly Γ fun i => (C i).Q (Calculus.psi (Θ i) (μ i) (χ i)))
  (low : Low Γ fun i => (C i).Q (Calculus.psi (Θ i) (μ i) (χ i)))
include hΘ hμ hχ hQ low

theorem vanishing (hψ : Poly Γ fun i => Calculus.psi (Θ i) (μ i) (χ i)) :
    Poly Γ fun i => (C i).vanishing (Θ i) (μ i) (χ i) := by poly [Calculus.vanishing]

theorem calculus_K₀ (hX : Poly Γ X) : Poly Γ fun i => (C i).K₀ (Θ i) (μ i) (χ i) (X i) := by poly [Calculus.K₀]

end

/-! #### Tests -/

variable [∀ i, LinearOrder (𝒜 i)] [∀ i, OrderBot (𝒜 i)]

@[poly] theorem calculus_pure (hle : PolyLe Γ 𝒜) (hξ : Poly Γ ξ) : Poly Γ fun i => (C i).Pure (ξ i) := by
  have index := hz.snd.idx_𝒜
  have products : Poly Γ fun i => QL.tensorOfTwo (ξ i) (ξ i) :=
    (by poly : Poly Γ fun i (p : ι i × ι i) => ξ i p.1 * ξ i p.2)
  have zero : Poly (Γ.all 𝒜) fun p => (0 : κ p.1 p.2.1 → EN (k p.1)) := pi_zero hz.snd.idx_fibres (by poly)
  poly [Calculus.Pure]

end Poly

end

/-! ## Steps and bit lengths -/

open Alg

private theorem htOn_halves (m : ℕ) : HtOn m fun q : ℚ => ∃ j < m, q = 1 / 2 ^ (j + 1) := by
  refine ⟨2 ^ m, by positivity, le_rfl, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  refine ⟨(Den.grid ⟨1, by simp⟩).two_pow hj, (tame_rat.2 ⟨⟨1, by simp⟩, ?_⟩ : Tame (2 ^ (j + 1)) _ _).nrm⟩
  rw [abs_of_pos (by positivity)]
  exact (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)).trans (mod_cast Nat.one_le_two_pow)

derive_poly lamRoot

variable {Γ : Ctx} {cs : ℕ} {k : Γ.ι → ℕ} {ι ι' υ 𝒜 : Γ.ι → Type} {κ : ∀ i, 𝒜 i → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)] [∀ i, Enumeration (ι' i)] [∀ i, Enc (ι' i)]
  [∀ i, Enc.Injective (ι' i)] [∀ i, Fintype (υ i)] [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] [∀ i, OrderBot (𝒜 i)]
  [∀ i, Enumeration (𝒜 i)] [∀ i, Enc (𝒜 i)] [∀ i, Enc.Injective (𝒜 i)] [∀ i α, Fintype (κ i α)]
  [∀ i α, DecidableEq (κ i α)] [∀ i α, Enumeration (κ i α)] [∀ i α, Enc (κ i α)] [∀ i α, Enc.Injective (κ i α)]
  {C : ∀ i, Calculus (EN (k i)) (ι i) (ι' i) (υ i) (𝒜 i) (κ i)} {B : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {b Θ : Γ.ι → ℚ}
  {n : Γ.ι → ℕ}

private theorem enum_signs (hn : PolyU Γ n) (digits : PBd Γ fun i => (n i).size) : PolyEnum Γ fun i => Fin (n i) :=
  (PolyEnum.fin hn).resize (((hn.bd.mul (((PBd.const 2).mul digits).add (.const 1))).add (.const 1)).of_le fun i =>
    (leafCount_le_mul (u := List.finRange (n i)) fun j _ =>
      leafCount_nat_le_of_lt (j.2.trans (n i).lt_size_self)).trans_eq (by simp))

section Sketch

omit [∀ i, OrderBot (𝒜 i)]

variable (hk : PolyU Γ fun i => 2 ^ k i)
include hk

section
variable (hι : PolyEnum Γ ι) (hT : Poly Γ fun i => (C i).L.T) (hc : Poly Γ fun i => (C i).cStar) (hb : Poly Γ b)
include hι hT hc hb

omit hT in
private theorem PolyU.prec {τ : Γ.ι → ℚ} (hτ : Poly Γ τ) : PolyU Γ fun i => (C i).prec (b i) (τ i) := by
  poly [Calculus.prec]

private theorem PBd.precOf : PBd Γ fun i => (C i).precOf (b i) := (PolyU.prec hk hι hc hb (.tau0 hk hι hT)).bd

/-- The height of the functionals depends on `T`, `c_*` and `b` only. -/
private theorem exists_htOn_short : ∃ y, PBd Γ y ∧ ∀ i, HtOn (y i) fun x => ∃ f a, (C i).Short (b i) f ∧ x = f a := by
  refine ⟨_, (PBd.precOf hk hι hT hc hb).add
    ((((hι.card_bd.add hb.leafCount).add hT.leafCount).add hk.bd).add (.const 2)),
    fun i => ⟨2 ^ (C i).precOf (b i), by positivity, Nat.pow_le_pow_right two_pos (Nat.le_add_right ..), ?_⟩⟩
  rintro _ ⟨f, a, hf, rfl⟩
  refine ⟨(by simpa using (hf a).1 : IsIntegral ℤ (((2 ^ (C i).precOf (b i) : ℕ) : EN (k i)) * f a)),
    house_le_iff_place.2 fun v => ?_⟩
  push_cast
  refine le_trans ?_ (pow_le_pow_right₀ one_le_two (Nat.le_add_left ..))
  have h₁ : (Fintype.card (ι i) : ℝ) ≤ 2 ^ Fintype.card (ι i) := mod_cast Nat.lt_two_pow_self.le
  have h₂ : |(b i : ℝ)| ≤ 2 ^ leafCount (b i) := mod_cast (rat_abs_lt_two_pow_leafCount (b i)).le
  have h₃ : |v ((C i).L.T a a)| ≤ 2 ^ leafCount (C i).L.T :=
    HtOn.abs_le (Ht.of_leafCount _) ⟨_, _, rfl⟩ v
  have h₄ : (2 : ℝ) ^ k i ≤ 2 ^ 2 ^ k i := mod_cast Nat.lt_two_pow_self.le
  have h₅ : Fintype.card (ι i) * b i * v ((C i).L.T a a) ≤
      2 ^ (Fintype.card (ι i) + leafCount (b i) + leafCount (C i).L.T) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, Nat.abs_cast, pow_add, pow_add]
    gcongr
  refine ((hf a).2 v).trans ?_
  rw [pow_add, pow_add _ _ (2 ^ k i)]
  generalize Fintype.card (ι i) + leafCount (b i) + leafCount (C i).L.T = e at *
  have h₆ : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ one_le_two
  have h₇ : (1 : ℝ) ≤ 2 ^ 2 ^ k i := one_le_pow₀ one_le_two
  nlinarith [Real.sqrt_le_iff.2 ⟨zero_le_one.trans h₆, h₅.trans (le_self_pow₀ h₆ two_ne_zero)⟩]

/-- Lemma 22.18, last sentence: the bit length of the functionals depends on `T`, `c_*` and `b` only. -/
theorem Small.short_of : Small Γ (fun i => ι i → EN (k i)) fun i => (C i).Short (b i) :=
  have ⟨_, hy, short⟩ := exists_htOn_short hk hι hT hc hb
  (Small.pi hι (.en_den hk hy)).mono fun i f hf a =>
    have ⟨d, pos, le, tame⟩ := short i
    ⟨⟨d, pos, le, (tame _ ⟨f, a, hf, rfl⟩).den⟩, (short i).abs_le ⟨f, a, hf, rfl⟩⟩

end

variable (hz : PolyIdx₂ Γ ι ι' κ) (hC : Poly Γ C) (hb : Poly Γ b)
include hz hC hb

theorem Small.short : Small Γ (fun i => ι i → EN (k i)) fun i => (C i).Short (b i) :=
  .short_of hk (by poly) (by poly) (by poly) hb

/-- Proposition D.4 for Lemma 22.18. The bound `digits` follows from `hn`; it is named apart from `n`. -/
@[poly] theorem Feas.sketch (hB : Poly Γ B) (symm : ∀ i, (B i).IsSymm) (hn : PolyU Γ n)
    (digits : PBd Γ fun i => (n i).size) : Feas Γ (fun _ => baseAns cs) fun i => (C i).sketch (n i) (b i) (B i) := by
  have signs := enum_signs hn digits
  have small : PBd Γ fun i => (C i).precOf (b i) := .precOf hk (by poly) (by poly) (by poly) hb
  keep pairs := Poly.diagPairs hk hz.snd.idx_ι hB symm
  refine plain_bind (Feas.tauText hk hz.snd.idx_ι (by poly)) (fun _ => plain_tauText _) ?_
  keep bound
  keep numbers : Poly Γ fun i => ((C i).precOf (b i), sketchBound (n i) (b i)) :=
    (PolyU.prec hk hz.snd.idx_ι (by poly) hb bound).toPoly.mk (by poly)
  have precision := PolyU.of_bd numbers.fst small
  have needed := PolyU.digits hk hz.snd.idx_ι precision pairs
  have few := needed.bd
  keep places := needed.toPoly
  have binary := PolyU.of_bd places few
  keep basis := Poly.basisTable hk binary
  keep roots := Poly.rootRows hk binary pairs
  have scale : Poly Γ fun i => (2 : ℚ) ^ (C i).precOf (b i) := by poly
  keep table := Poly.terms hk hz.snd.idx_ι scale pairs basis roots
  have errorBound : Poly Γ fun i => ((b i / 2 ^ 5 : ℚ) : EN (k i)) • (C i).L.T := by poly
  have radius : Poly Γ fun i => sketchBound (n i) (b i) := numbers.snd
  have normBound : Poly Γ fun i => (sketchBound (n i) (b i) : EN (k i)) • (C i).L'.T := by poly
  refine .retry <| .bind (by poly) ?_
  enter s hs drawn
  refine step_let (by poly [finProdFinEquiv]) ?_
  enter x sums added
  refine step_let (by poly) ?_
  enter f functionals computed
  keep mean : Poly Γ fun i => meanSq (f i) := by poly
  keep error : Poly Γ fun i => (C i).proj (B i - meanSq (f i)) := by poly
  refine .bind (Feas.test_absLe₁ hk hz.snd.idx_ι error errorBound) ?_
  enter close hclose tested
  refine .bind (Feas.test_absLe hk (.fin hn) hz.fst.weaken ?_ normBound.weaken) (by poly)
  poly

end Sketch

variable {F Ψ K₀ : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {a₀ lam : Γ.ι → ℚ} {m : Γ.ι → ℕ}
  {c : ∀ i, MForm (EN (k i)) (ι i)} {a : ∀ i α, MForm (EN (k i)) (κ i α)} {ρ : ∀ i, 𝒜 i → ℚ}

@[poly] theorem Poly.rho (index : PolyEnum Γ 𝒜) (hC : Poly Γ C) (hΘ : Poly Γ Θ) (ha : Poly Γ a) :
    Poly Γ fun i => (C i).rho (Θ i) (a i) :=
  (by poly [Calculus.rho] : Poly Γ fun i α => (C i).rho (Θ i) (a i) α)

/-- The state after the rounds with the functionals `fs`: (22.4) expresses `W_i` by `K_1` and the `A_i'`. -/
@[expose] def Descent.Calculus.Summed {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ]
    [∀ α, Fintype (κ α)] [Fintype 𝒜] [DecidableEq ι] (C : Calculus (EN k) ι ι' υ 𝒜 κ) (n : ℕ) (lam : ℚ)
    (K₀ : Matrix ι ι (EN k)) (i : ℕ) (s : Matrix ι ι (EN k) × Matrix ι ι (EN k)) : Prop :=
  C.SumInv n lam K₀ i s ∧ ∃ fs : List (Fin n → ι → EN k), fs.length = i ∧ (∀ f ∈ fs, ∀ j, C.Short (3 * lam) (f j)) ∧
    s.2 = (fs.zipIdx.map fun p => ((1 / 2 ^ (p.2 + 1) : ℚ) : EN k) • meanSq p.1).sum

variable (hk : PolyU Γ fun i => 2 ^ k i) (hz : PolyIdx₂ Γ ι ι' κ) (hC : Poly Γ C)
include hk hz hC

/-- The sums `∑ 2^(-i'-1) A_i'` after at most `m` rounds are small. -/
private theorem Small.summand (hl : Poly Γ lam) (hn : PBd Γ fun i => (n i).size) (hm : PolyU Γ m) :
    Small Γ (fun i => Matrix (ι i) (ι i) (EN (k i))) fun i K => ∃ fs : List (Fin (n i) → ι i → EN (k i)),
      (fs.length ≤ m i ∧ ∀ f ∈ fs, ∀ j, (C i).Short (3 * lam i) (f j)) ∧
      K = (fs.zipIdx.map fun p => ((1 / 2 ^ (p.2 + 1) : ℚ) : EN (k i)) • meanSq p.1).sum := by
  have hι := hz.snd.idx_ι
  obtain ⟨y, hy, short⟩ := exists_htOn_short (C := C) (b := fun i => 3 * lam i) hk hι (by poly) (by poly) (by poly)
  refine (Small.ht (.en_one hk) hι hι (hm.bd.add (hm.bd.add (hn.add (hn.add (hy.add hy)))))).mono ?_
  rintro i _ ⟨fs, ⟨few, hf⟩, rfl⟩
  refine ((((htOn_halves (m i)).ratCast'.mul (htOn_meanSq (n i) (short i))).sum (m i))).ht fun a b =>
    ⟨fs.zipIdx.map fun p => ((1 / 2 ^ (p.2 + 1) : ℚ) : EN (k i)) * meanSq p.1 a b,
      by simpa using few.trans Nat.lt_two_pow_self.le, List.forall_mem_map.2 fun p hp => ⟨_, _,
        ⟨_, ⟨p.2, (List.snd_lt_of_mem_zipIdx hp).trans_le (by simpa), rfl⟩, rfl⟩,
        ⟨p.1, a, b, fun j c => ⟨_, c, hf _ (List.fst_mem_of_mem_zipIdx hp) j, rfl⟩, rfl⟩, rfl⟩, ?_⟩
  exact (map_list_sum (entryAddMonoidHom (EN (k i)) a b) _).trans (congrArg _ List.map_map)

/-- Proposition D.4, Step 2: the loop in the proof of Proposition 22.19. -/
theorem Small.summed (hl : Poly Γ lam) (hK : Poly Γ K₀) (hn : PBd Γ fun i => (n i).size) (hm : PolyU Γ m) :
    Small Γ (fun i => Matrix (ι i) (ι i) (EN (k i)) × Matrix (ι i) (ι i) (EN (k i))) fun i s =>
      ∃ j ≤ m i, (C i).Summed (n i) (lam i) (K₀ i) j s := by
  refine (((Small.un hm.bd).prod (summand hk hz hC hl hn hm)).image (f := fun i x =>
    ((2 ^ x.1.n - 1 : EN (k i)) • (C i).proj ((C i).K₁ (lam i) (K₀ i)) - (2 ^ x.1.n : EN (k i)) • (C i).proj x.2, x.2))
    ?_).mono ?_
  · poly
  · rintro i s ⟨j, hj, hs, fs, rfl, hf, e⟩
    exact ⟨(⟨fs.length⟩, s.2), ⟨hj, fs, ⟨hj, hf⟩, e⟩, Prod.ext hs.eq rfl⟩

/-- One round of the loop in the proof of Proposition 22.19: `B_i` is kept; `A_i` and `W_{i+1}` are those of Lemma
22.18. -/
private theorem Feas.sumRound {s : ∀ i, Matrix (ι i) (ι i) (EN (k i)) × Matrix (ι i) (ι i) (EN (k i))}
    (hl : Poly Γ lam) (hK : Poly Γ fun i => (C i).K₁ (lam i) (K₀ i)) (hn : PolyU Γ n)
    (digits : PBd Γ fun i => (n i).size) (hm : PolyU Γ m) (hs : Poly Γ s) (valid : ∀ i, (C i).Valid)
    (pos : ∀ i, 0 < n i) (low : ∀ i, (C i).LowIn (Θ i) (lam i) (F i) (Ψ i) (K₀ i) (a i) (ρ i))
    (inv : ∀ i, (C i).SumInv (n i) (lam i) (K₀ i) (m i) (s i)) :
    Feas Γ (fun _ => baseAns cs) fun i => (C i).sumRound (n i) (lam i) ((C i).K₁ (lam i) (K₀ i)) (m i) (s i) := by
  have symm i : ((C i).toSketch (lam i) (K₀ i) (s i).1).IsSymm :=
    ((low i).K₀_symm.sub ((C i).L.totPos.isSymm.smul _)).add ((inv i).W_symm.smul _)
  have between i := (inv i).between (valid i) (low i)
  have sure i := (valid i).sketch_sure (pos i) (by linarith [(low i).lam_pos]) (between i).1 (between i).2
  have bound : Poly Γ fun i => 3 * lam i := by poly
  keep form : Poly Γ fun i => (C i).toSketch (lam i) (K₀ i) (s i).1 := by poly [Calculus.toSketch]
  have small := (Small.pi (enum_signs hn digits) (.short hk hz hC bound)).image
    (f := fun i f => (f, meanSq f, (C i).proj ((C i).toSketch (lam i) (K₀ i) (s i).1 - meanSq f))) (by poly)
  refine .bind (.resize_sure (.sketch hk hz hC bound form symm hn digits) small
    fun i => (sure i).of_top.mono fun o h => ⟨o.1, h.2, Prod.ext rfl h.1.2⟩) ?_
  enter o ho drawn
  exact .step _ (by poly)

variable (hle : PolyLe Γ 𝒜) (hΘ : Poly Γ Θ) (bd : PBd Γ fun i => numSk (Θ i)) (ha : Poly Γ a)
  (valid : ∀ i, (C i).Valid)
include hle hΘ bd ha valid

omit hΘ bd in
/-- The roundings along the filtration of the forms on `Σ`. -/
@[poly high] theorem Feas.calculus_orders {B : ∀ i, Finset (𝒜 i)} (hρ : Poly Γ ρ) (hB : Poly Γ B) (hF : Poly Γ F)
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (C i).fil.orders (C i).L.T (a i) (ρ i) (B i) (F i) :=
  orders hk hz.snd hle (by poly) (by poly) hρ (fun i => (valid i).filtered) ha (fun i => (C i).L.totPos.isSymm)
    sharp hB hF

/-- Proposition D.4 for Proposition 22.19. -/
theorem Feas.lowRank (hl : Poly Γ lam) (hF : Poly Γ F) (hΨ : Poly Γ Ψ) (hK : Poly Γ K₀) (hρ : Poly Γ ρ)
    (low : ∀ i, (C i).LowIn (Θ i) (lam i) (F i) (Ψ i) (K₀ i) (a i) (ρ i))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (C i).lowRank (Θ i) (lam i) (F i) (Ψ i) (K₀ i) (a i) (ρ i) := by
  have index := hz.snd.idx_𝒜
  have digits : PBd Γ fun i => (numSk (Θ i)).size :=
    ((PBd.natAbs_simExp (.log_ratRoot 4 hΘ)).add (.const 1)).of_le fun _ => by rw [numSk, simNat, Nat.size_pow]; omega
  have rank : Poly Γ fun i => Fintype.card (ι i) := hz.snd.idx_ι.card.toPoly
  have few : PBd Γ fun i => numRounds (Θ i) (Fintype.card (ι i)) := (PolyU.numRounds hΘ rank).bd
  have inv i u x v s (e : List.range (numRounds (Θ i) (Fintype.card (ι i))) = u ++ x :: v)
      (h : (C i).Summed (numSk (Θ i)) (lam i) (K₀ i) u.length s) :
        ((C i).sumRound (numSk (Θ i)) (lam i) ((C i).K₁ (lam i) (K₀ i)) x s).Sure
        (baseAns cs) ((C i).Summed (numSk (Θ i)) (lam i) (K₀ i) (u ++ [x]).length) := by
    obtain ⟨hs, fs, hu, hf, e'⟩ := h
    rw [(List.range_eq_append_cons e).1]
    refine ((low i).sumRound_sure (valid i) numSk_pos hs).of_top.mono ?_
    rintro _ ⟨h, f, h', rfl⟩
    refine ⟨by simpa using h, fs ++ [f], by simpa, by simpa [or_imp, forall_and, h'] using hf, ?_⟩
    simp [Calculus.sumStep, List.zipIdx_append, e', hu]
  keep numbers := (PolyU.numRounds hΘ rank).toPoly.mk (PolyU.numSk hΘ bd).toPoly
  have hm := PolyU.of_bd numbers.fst few
  have count : Poly Γ fun i => numSk (Θ i) :=
    numbers.snd.resize ((((PBd.const 2).mul digits).add (.const 1)).of_le fun _ => leafCount_nat_le _)
  have hn := PolyU.of_bd count bd
  have shift : Poly Γ fun i => ((3 * (C i).lam₀ (lam i) : ℚ) : EN (k i)) • (C i).L.T := by poly
  keep first : Poly Γ fun i => (C i).K₁ (lam i) (K₀ i) := by poly [Calculus.K₁]
  have hs := (Poly.var (P := fun i => (Alg.forEach (List.range (numRounds (Θ i) (Fintype.card (ι i)))) (0, 0)
    ((C i).sumRound (numSk (Θ i)) (lam i) ((C i).K₁ (lam i) (K₀ i)))).Out (baseAns cs))).snd.resize_small
    (Small.summand hk hz hC hl digits hm).weaken fun p =>
      have ⟨_, fs, hu, hf, e⟩ :=
        Sure.forEach (fun u : List ℕ => (C p.1).Summed (numSk (Θ p.1)) (lam p.1) (K₀ p.1) u.length)
        ⟨(low _).sumInv_zero, [], rfl, by simp, by simp⟩ (inv p.1) _ p.2.2
      ⟨fs, ⟨by simpa using hu.le, hf⟩, e⟩
  refine .bind (.forEach (fun i u => (C i).Summed (numSk (Θ i)) (lam i) (K₀ i) u.length)
    (fun i => ⟨(low i).sumInv_zero, [], rfl, by simp, rfl⟩) inv
    ((Small.summed hk hz hC hl hK digits hm).mono fun i s ⟨u, v, e, h⟩ => ⟨_, by grind [congrArg List.length e], h⟩)
    (by poly) (by poly)
      (.sumRound hk.weaken hz.weaken hC.weaken hl.weaken first.weaken hn.weaken digits.weaken
        (.of_le (.fst .var) hm.weaken fun p => ?_) (.snd .var) (fun _ => valid _) (fun _ => numSk_pos) (fun _ => low _)
        fun p => ?_))
    (by poly)
  all_goals obtain ⟨_, _, e, h⟩ := p.2.2
  · exact (List.mem_range.1 (e ▸ by simp)).le
  · exact (List.range_eq_append_cons e).1 ▸ h.1

/-- Proposition D.4 for Proposition 22.6. -/
theorem Feas.quadric (hc : Poly Γ c) (root : Poly Γ fun i => lamRoot (Θ i) (c i))
    (large : ∀ i, (C i).Large (a₀ i) (Θ i)) (step : ∀ i, (C i).StepIn (Θ i) (c i) (a i))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun _ => baseAns cs) fun i => (C i).quadric (Θ i) (lamRoot (Θ i) (c i)) (c i) (a i) := by
  have index := hz.snd.idx_𝒜
  have low i χ o (rounded : (C i).L.Rounded (C i).lift₀ (C i).L'.T (Θ i ^ 12 * lamRoot (Θ i) (c i) / 4)
        (((Θ i ^ 12 * lamRoot (Θ i) (c i) : ℚ) : EN (k i)) • (C i).psi₀) χ)
      (out : ((C i).fil.orders (C i).L.T (a i) ((C i).rho (Θ i) (a i)) (C i).lowSet
        ((C i).vanishing (Θ i) (lamRoot (Θ i) (c i)) χ)).Out (baseAns cs) o) :
      (C i).LowIn (Θ i) (lamRoot (Θ i) (c i) ^ 2) o.1 (chiSq (Θ i) χ) ((C i).K₀ (Θ i) (lamRoot (Θ i) (c i)) χ o.2)
        (a i) ((C i).rho (Θ i) (a i)) := by
    obtain ⟨ζ, passed, rfl⟩ := (Filtered.orders_abides _ _ _ _ _ _ (C i).L.totPos.isSymm).sure.of_top o out
    exact (step i).lowIn (valid i) (large i) ((step i).numbers (valid i) (large i)) rounded passed
  keep errors : Poly Γ fun i => (C i).rho (Θ i) (a i) := by poly
  have scale : Poly Γ fun i => Θ i ^ 12 * lamRoot (Θ i) (c i) := by poly
  refine .bind (rounding' hk (by poly) (by poly) (by poly) hc (by poly) (by poly) (by poly) (by poly)
    (fun i => (valid i).net.inj) (fun i => (valid i).net.symm) (fun i => (valid i).net.pos.isSymm) sharp) ?_
  enter χ hχ rounded
  have scaled : Poly Γ fun i => Calculus.psi (Θ i) (lamRoot (Θ i) (c i)) (χ i) := by poly [Calculus.psi]
  keep values := Poly.calculus_values hk hz hC scaled
  have product i ψ := (valid i).Q_eq ψ
  have form := (Poly.calculus_form hk hz hC scaled values).congr fun i => product i _
  have height := Low.calculus_Q hz hC (LowVec.psi hΘ root (.of_poly hχ)) fun i => product i _
  simp only [product]
  keep form
  keep target := Poly.vanishing hk hz hC hΘ root hχ form height scaled
  refine .bind (calculus_orders hk hz hC hle ha valid errors (by poly) target sharp) ?_
  enter o ho out
  keep forms := Poly.mk (by poly : Poly Γ fun i => chiSq (Θ i) (χ i))
    (.calculus_K₀ hk hz hC hΘ root hχ form height ho.snd)
  exact .bind (.lowRank hk hz hC hle hΘ bd ha valid (by poly) ho.fst forms.fst forms.snd errors
    (fun i => low i _ _ (((valid _).rounding_sure _ _ _).of_top _ (rounded i)) (out i)) sharp) (by poly)

end QL
