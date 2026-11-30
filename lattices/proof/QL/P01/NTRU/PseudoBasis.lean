/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.NTRU.PseudoBasis
import QL.Close.Short.FP
import QL.P01.Decode.Trusted
public import QLStatement.Base.Number.Modules
import QL.NumberField.Cyclo.Field
import QL.Data.Algebra.Negacyclic
import QL.Poly.Tactic.Reuse.Keep
import QL.NumberField.Cyclo.Canonical
public import QL.Host.Stacks.Plain
import QL.Lattice.Hermitian.Module.PseudoBasis
import QL.Algebra.Negacyclic.Conjugate
import QL.Algebra.Negacyclic.PowerOfTwo

/-! # The data of a module in `K^k`, from a `ℤ`-basis and from a pseudo-basis (text after 13.4 and after 13.6) -/

public section

namespace QL.ModuleLattices

open Negacyclic Matrix Submodule

section
variable {n k r : ℕ} [NeZero n]

/-- The matrix `B` whose rows are the coefficients of the vectors `v p`. -/
private noncomputable def coefRows (v : Fin r → Fin k → Negacyclic ℚ n) : Matrix (Fin r) (Fin k × Fin n) ℚ :=
  of fun p => rowsEquiv (v p)

/-- The Gram matrix `n B Bᵀ`, and the matrix `(B Bᵀ)⁻¹ B Tᵀ` of `ζ`, where `T` holds the coefficients of the `ζ v p`. -/
private noncomputable def givenOf (v : Fin r → Fin k → Negacyclic ℚ n) : Given r where
  G := (n : ℚ) • (coefRows v * (coefRows v)ᵀ)
  Z := (coefRows v * (coefRows v)ᵀ)⁻¹ * (coefRows v * (coefRows fun p => zeta ℚ n • v p)ᵀ)

variable {v : Fin r → Fin k → Negacyclic ℚ n}

private theorem vecMul_coefRows (x : Fin r → ℚ) : x ᵥ* coefRows v = rowsEquiv (∑ p, x p • v p) := by
  rw [vecMul_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun p _ => (map_smul rowsEquiv ..).symm

private theorem posDef_coefRows (indep : LinearIndependent ℚ v) : (coefRows v * (coefRows v)ᵀ).PosDef :=
  .mul_conjTranspose_self _ fun x y same => by
    refine funext (Fintype.linearIndependent_iffₛ.1 indep x y (rowsEquiv.injective ?_))
    rwa [← vecMul_coefRows, ← vecMul_coefRows]

/-- The multiplication by `ζ` keeps the inner products of coefficient vectors. -/
private theorem gram_zeta_smul : (coefRows fun p => zeta ℚ n • v p) * (coefRows fun p => zeta ℚ n • v p)ᵀ =
    coefRows v * (coefRows v)ᵀ := by
  ext p q
  simp only [mul_apply, transpose_apply, coefRows, of_apply, rowsEquiv_apply, Fintype.sum_prod_type,
    ← coefficients_mul_conjugate_zero, Pi.smul_apply, smul_eq_mul, map_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm, mul_comm (zeta ℚ n), conjugate_zeta_mul, one_mul]

end

namespace ModuleBasis

variable (M : ModuleBasis)

/-- The columns of `Z` are the integer coordinates of the `ζ v p`. -/
private theorem exists_Z_eq : ∃ Y : Matrix (Fin (M.k * 2 ^ M.a)) (Fin (M.k * 2 ^ M.a)) ℤ,
    (givenOf M.v).Z = (Y.map (↑))ᵀ ∧ Y.map (↑) * coefRows M.v = coefRows fun p => zeta ℚ (2 ^ M.a) • M.v p := by
  choose Y hY using fun p => (mem_span_range_iff_exists_fun ℤ).1 (M.closed p)
  have rows : (of Y).map (↑) * coefRows M.v = coefRows fun p => zeta ℚ (2 ^ M.a) • M.v p := by
    funext p
    refine (vecMul_coefRows fun q => (Y p q : ℚ)).trans (congrArg rowsEquiv (.trans ?_ (hY p)))
    simp only [Int.cast_smul_eq_zsmul]
  refine ⟨of Y, ?_, rows⟩
  rw [givenOf, ← rows, transpose_mul, ← Matrix.mul_assoc (coefRows M.v),
    nonsing_inv_mul_cancel_left _ _ (posDef_coefRows M.indep).isUnit_det]

private theorem sum_Z_mulVec (x) : ∑ p, ((givenOf M.v).Z *ᵥ x) p • M.v p = zeta ℚ (2 ^ M.a) • ∑ p, x p • M.v p := by
  obtain ⟨Y, Z_eq, rows⟩ := M.exists_Z_eq
  refine rowsEquiv.injective ?_
  rw [← vecMul_coefRows, Z_eq, mulVec_transpose, vecMul_vecMul, rows, vecMul_coefRows, Finset.smul_sum]
  simp only [smul_comm (zeta ℚ (2 ^ M.a))]

private theorem valid : (givenOf M.v).Valid (2 ^ M.a) M.k := by
  obtain ⟨Y, Z_eq, rows⟩ := M.exists_Z_eq
  refine ⟨⟨_, rfl⟩, rfl, (posDef_coefRows M.indep).smul (by positivity), fun p q => ⟨Y q p, by rw [Z_eq]; rfl⟩, ?_, ?_⟩
  · rw [Z_eq, transpose_transpose, givenOf, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, rows,
      Matrix.mul_assoc, ← transpose_mul, rows, gram_zeta_smul]
  · have power (m : ℕ) (x) : ∑ p, ((givenOf M.v).Z ^ m *ᵥ x) p • M.v p = zeta ℚ (2 ^ M.a) ^ m • ∑ p, x p • M.v p := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, sum_Z_mulVec, ih, pow_succ', mul_smul]
    refine ext_of_mulVec_single fun q => funext (Fintype.linearIndependent_iffₛ.1 M.indep _ _ ?_)
    rw [power, zeta_pow_card]
    simp only [neg_mulVec, one_mulVec, Pi.neg_apply, neg_smul, one_smul, Finset.sum_neg_distrib]

/-- The module lattice that `givenOf` describes. -/
private noncomputable def lattice : ModuleLattice := .ofValid M.valid M.one_le

private theorem isModule_lattice : M.lattice.IsModule M.v := by
  refine ⟨rfl, rfl, M.indep, M.sum_Z_mulVec, fun x : Fin (M.k * 2 ^ M.a) → ℚ => ?_⟩
  refine (M.valid.realizes.norm_pt_sq x).trans ?_
  have form : quad (givenOf M.v).G x = (2 ^ M.a : ℕ) * (x ᵥ* coefRows M.v ⬝ᵥ x ᵥ* coefRows M.v) := by
    rw [quad_apply, givenOf, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose,
      smul_eq_mul]
  simp only [form, vecMul_coefRows, dotProduct, Fintype.sum_prod_type, rowsEquiv_apply, norm_canon, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.real_norm_sq_eq, ← Finset.mul_sum, ← sq]
  push_cast
  rfl

end ModuleBasis

/-- The vectors `u_(i,j) b_i` generate `∑ I_i b_i`. -/
theorem PseudoBasis.mem_span_v (M : PseudoBasis) (y) : y ∈ span ℤ (.range M.v) ↔
    ∃ c : Fin M.k → Negacyclic ℚ (2 ^ M.a), (∀ i, c i ∈ span ℤ (.range (M.u i))) ∧ ∑ i, c i • M.b i = y := by
  have pairs (x : Fin M.k → Fin (2 ^ M.a) → ℤ) :
      ∑ p, x p.divNat p.modNat • M.v p = ∑ i, (∑ j, x i j • M.u i j) • M.b i := by
    simp only [Finset.sum_smul, smul_assoc, ← Fintype.sum_prod_type']
    exact finProdFinEquiv.symm.sum_comp fun q => x q.1 q.2 • M.u q.1 q.2 • M.b q.1
  simp only [mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨x, hx⟩ => ⟨_, fun i => ⟨fun j => x (finProdFinEquiv (i, j)), rfl⟩, ?_⟩, fun ⟨c, hc, sum_eq⟩ => ?_⟩
  · rw [← pairs fun i j => x (finProdFinEquiv (i, j)), ← hx]
    exact Finset.sum_congr rfl fun p _ => congrArg (x · • _) (finProdFinEquiv.apply_symm_apply p)
  · choose x hx using hc
    exact ⟨_, (pairs x).trans (by simp only [hx, sum_eq])⟩

open NumberField Polynomial in
/-- A subgroup of `K` that is closed under `ζ` is closed under the ring of integers. -/
private theorem smul_mem_of_closed {a : ℕ} [Fact (Irreducible (X ^ 2 ^ a + 1 : ℚ[X]))]
    {L : Submodule ℤ (Negacyclic ℚ (2 ^ a))} (closed : ∀ x ∈ L, zeta ℚ (2 ^ a) * x ∈ L)
    (c : 𝓞 (Negacyclic ℚ (2 ^ a))) {x} (hx : x ∈ L) : c • x ∈ L := by
  obtain ⟨o, -, -, coords⟩ := NumberFields.exists_powers_negacyclic (a := a) rfl
  have lift : toRat (ofCoefficients (o.equivFun c)) = c := by
    rw [map_ofCoefficients, ← coords]
    simpa [NumberFields.element, Algebra.smul_def] using
      congrArg (algebraMap _ (Negacyclic ℚ (2 ^ a))) (o.sum_equivFun c)
  exact (congrArg (· * x ∈ L) lift).mp
    (smul_mem_of_zeta (N := 2 ^ a) (fun y hy => map_zeta (Int.castRingHom ℚ) ▸ closed y hy :) _ hx)

open Polynomial in
/-- PAPER. Text after Corollary 13.6, the instances of [FPS22]: the `u i` generate fractional ideals, which form a
pseudo-basis with `b`; the vectors `v` generate its module. -/
theorem PseudoBasis.isPseudoBasis (M : PseudoBasis) : ∃ _ : Fact (Irreducible (X ^ 2 ^ M.a + 1 : ℚ[X])),
    ∃ N 𝔞, IsPseudoBasis N 𝔞 M.b ∧ (∀ i x, x ∈ 𝔞 i ↔ x ∈ span ℤ (.range (M.u i))) ∧
      ∀ y, y ∈ N ↔ y ∈ span ℤ (.range M.v) := by
  have field : Fact (Irreducible (X ^ 2 ^ M.a + 1 : ℚ[X])) := ⟨irreducible_rat⟩
  let 𝔞 i : FractionalIdealOf (Negacyclic ℚ (2 ^ M.a)) :=
    ⟨span _ (.range (M.u i)), FractionalIdeal.isFractional_of_fg (fg_span (Set.finite_range _))⟩
  have closed i : ∀ x ∈ span ℤ (.range (M.u i)), zeta ℚ (2 ^ M.a) * x ∈ span ℤ (.range (M.u i)) := fun x hx =>
    (span_le (p := (span ℤ (.range (M.u i))).comap (LinearMap.mulLeft ℤ _))).2 (Set.range_subset_iff.2 (M.ideal i)) hx
  have mem i x : x ∈ 𝔞 i ↔ x ∈ span ℤ (.range (M.u i)) := by
    refine ⟨fun hx => ?_, fun hx => span_le_restrictScalars ℤ _ _ hx⟩
    obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun _).1 hx
    exact sum_mem fun j _ => smul_mem_of_closed (closed i) _ (subset_span ⟨j, rfl⟩)
  have ne i (zero : 𝔞 i = 0) : False :=
    (M.basis i).ne_zero 0 ((FractionalIdeal.mem_zero_iff _).1 (zero ▸ (mem i _).2 (subset_span ⟨0, rfl⟩)))
  have basis : IsPseudoBasis _ 𝔞 M.b := ⟨ne, M.indep, rfl⟩
  exact ⟨field, _, 𝔞, basis, mem, fun y => by simp only [basis.mem_iff, M.mem_span_v, mem, eq_comm]⟩

private theorem PseudoBasis.indep_pairs (M : PseudoBasis) :
    LinearIndependent ℚ fun p : Fin M.k × Fin (2 ^ M.a) => M.u p.1 p.2 • M.b p.1 := by
  refine Fintype.linearIndependent_iff.2 fun x zero ⟨i, j⟩ => ?_
  have factors_zero : ∀ i, ∑ j, x (i, j) • M.u i j = 0 := Fintype.linearIndependent_iff.1 M.indep _ (by
    simpa only [Fintype.sum_prod_type, Finset.sum_smul, smul_assoc] using zero)
  exact Fintype.linearIndependent_iff.1 (M.basis i) (fun j => x (i, j)) (factors_zero i) j

/-- The vectors `u_(i,j) b_i` are a `ℤ`-basis of the module. -/
noncomputable def PseudoBasis.toModuleBasis (M : PseudoBasis) : ModuleBasis where
  a := M.a
  k := M.k
  v := M.v
  one_le := M.one_le
  indep := (M.indep_pairs.comp _ finProdFinEquiv.symm.injective :)
  closed p := by
    refine (M.mem_span_v _).2 ⟨Pi.single p.divNat (zeta ℚ _ * M.u p.divNat p.modNat), fun i => ?_, ?_⟩
    · obtain rfl | ne := eq_or_ne i p.divNat
      · simpa using M.ideal _ p.modNat
      · simp [ne]
    · simp [Pi.single_apply, PseudoBasis.v, mul_smul]

section
variable {Γ : Ctx} {n k r : Γ.ι → ℕ} [∀ i, NeZero (n i)] {v : ∀ i, Fin (r i) → Fin (k i) → Negacyclic ℚ (n i)}

private theorem poly_coefRows (hn : PolyU Γ n) (hv : Poly Γ v) : Poly Γ fun i => coefRows (v i) :=
  Poly.fun_map (φ := fun _ w => rowsEquiv w) hv (.cyc_coefVec hn.weaken .var)

private theorem poly_givenOf (hn : PolyU Γ n) (hk : PolyU Γ k) (hv : Poly Γ v) : Poly Γ fun i => givenOf (v i) := by
  have columns : PolyEnum Γ fun i => Fin (k i) × Fin (n i) := .prod (.fin hk) (.fin hn)
  have turned : Poly Γ fun i p => zeta ℚ (n i) • v i p :=
    hv.fun_map (φ := fun i w => zeta ℚ (n i) • w) (Poly.var.pi_smul Poly.var.cyc_zeta_mul)
  have B := poly_coefRows hn hv
  have gram := Poly.matrix_mul (.const 1) hv.enum_of_fun B (.transpose columns B)
  have mixed := Poly.matrix_mul (.const 1) hv.enum_of_fun B (.transpose columns (poly_coefRows hn turned))
  exact (gram.matrix_smul (by poly)).mk (Poly.matrix_mul (.const 1) hv.enum_of_fun gram.matrix_inv mixed)

end

private theorem poly_data {Γ : Ctx} {M : Γ.ι → ModuleBasis} (hv : Poly Γ fun i => (M i).v) :
    Poly Γ fun i => (M i).lattice.data := by
  have first := hv.app (j := fun i => ⟨0, Nat.mul_pos (M i).one_le (Nat.two_pow_pos _)⟩) (.const (0 : ℕ))
  have hk := first.enum_of_fun.un
  have hn := (first.app (j := fun i => ⟨0, (M i).one_le⟩) (.const (0 : ℕ))).cyc_degree
  exact poly_givenOf hn hk hv

private theorem poly_v {Γ : Ctx} {M : Γ.ι → PseudoBasis} (hb : Poly Γ fun i => (M i).b)
    (hu : Poly Γ fun i => (M i).u) : Poly Γ fun i => (M i).v :=
  have hk := hb.enum_of_fun.un
  have hn := (hu.app (j := fun i => ⟨0, (M i).one_le⟩) (.const (0 : ℕ))).enum_of_fun.un
  have place := hn.toPoly.weaken.fin_divNat (.var (α := fun i => Fin ((M i).k * 2 ^ (M i).a)))
  have factor := (hu.weaken.app place).app (hn.toPoly.weaken.fin_modNat .var)
  .lam (.fin (hk.un_mul hn)) ((hb.weaken.app place).pi_smul (factor.weaken.cyc_mul .var))

/-- Text after Definition 13.4 and after Corollary 13.6: the instances are read in the format of Section 9.2. -/
theorem exists_dataOfModules :
    ∃ᵈ (s : Machine.Source) (s' : Machine.Source) (C : ℕ), DataOfModules s.plain s'.plain C := by
  obtain ⟨s, C, computes⟩ := (poly_data (M := id) (.given (x := ModuleBasis.v))).exists_fp
  have given := Poly.given (x := fun M : PseudoBasis => (M.b, M.u))
  obtain ⟨s', C', computes'⟩ := (poly_data (M := PseudoBasis.toModuleBasis) (poly_v given.fst given.snd)).exists_fp
  have ⟨time, maps⟩ := computes _ (le_max_left C C')
  have ⟨time', maps'⟩ := computes' _ (le_max_right C C')
  exact ⟨s, s', max C C', ⟨time, fun M => ⟨M.lattice, rfl, M.isModule_lattice, maps M⟩⟩,
    time', fun M => ⟨M.toModuleBasis.lattice, rfl, M.toModuleBasis.isModule_lattice, maps' M⟩⟩

/-- The readers and the solver give Proposition 13.5 (a) «over `K`» (`overK_named`). -/
theorem DataOfModules.modGIVP {V W P : Crypto.Prog Empty Empty} {C C' : ℕ} (h : DataOfModules V W C)
    (solves : LS15.Covered P C') : ModGIVPOverK V P C C' :=
  ⟨h.1.1, fun M => (h.1.2 M).imp fun Λ written => ⟨written, fun f α ε κ hN hα hf hε hε' hκ =>
    (solves Λ f α ε κ hN hα hf hε hε' hκ).2.2⟩⟩

/-- The same for the text after Corollary 13.6. -/
theorem DataOfModules.uniqueSVP {V W P V' : Crypto.Prog Empty Empty} {C C' : ℕ} (h : DataOfModules V W C)
    (solves : UniqueSVP P V' C') : UniqueSVPOverK W P V' C C' :=
  ⟨h.2.1, fun M two => (h.2.2 M).imp fun Λ written => ⟨written, fun κ =>
    solves Λ κ (written.elim fun _ module => module.1.rank.trans two)⟩⟩

end QL.ModuleLattices
