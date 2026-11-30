/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Solver.Solver
public import QL.Cited.LS19.Lattice.Short
import QL.Cited.LS19.Main.PowerPoly
import QL.P01.Eight.Solver.Realize
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
public import QLStatement.P01.Text.Apply.RankOne

/-! # Generators of given relative norm (LS19, Theorem 1.3, from Theorems 1.5 and 9.3) -/

public section

namespace QL.LS

open Module Matrix QL.Eight QL.Pair

section
variable {K : Type} [CommRing K] [StarRing K] [Algebra ℚ K] [CMOrder K]
  {L : IdealLattice K} {c : Basis (Fin (rank K)) ℚ K} {G : Mat (rank K) (rank K)} {M : Tab (rank K) (rank K)}

variable (L c G M) in
/-- `G` and `M` describe `L_(I,w)` in the `ℤ`-basis `c` of `I`. -/
structure WrittenIn : Prop where
  mem : ∀ x, x ∈ L.ideal ↔ c.equivFun x ∈ integerVectors _
  gram : ratM G = gramOn L.form c
  mul : ∀ k, ratM (M k) = Algebra.leftMulMatrix c (basisQ K k)

namespace WrittenIn

private theorem smul_one (a : K) : Algebra.leftMulMatrix c a *ᵥ c.equivFun 1 = c.equivFun a := by
  rw [← QL.equivFun_mul, mul_one]

variable (h : WrittenIn L c G M)
include h

private theorem form (x y : K) : (ratM G).bilin (c.equivFun x) (c.equivFun y) = L.inner x y := by
  rw [h.gram, sesq_gramOn, c.sum_equivFun, c.sum_equivFun, IdealLattice.form_apply]

private theorem maps (a : order K) : Algebra.leftMulMatrix c (a : K) ∈ nn (integerVectors _) (integerVectors _) :=
    fun v hv => by
  obtain ⟨x, rfl⟩ := c.equivFun.surjective v
  exact QL.equivFun_mul c a x ▸ (h.mem _).1 (L.ideal.smul_mem a ((h.mem x).2 hv))

private theorem gives (hL : L.Invertible) :
    (dataOver K G M).Gives (bar K) (basisZ K) ((Algebra.leftMulMatrix c).toRingHom.comp (order K).subtype) where
  order := ⟨inferInstance, ⟨(basisZ K).equivFun.toAddEquiv⟩, fun ψ a => by
    obtain ⟨φ, extends_ψ⟩ := exists_hom_extend ψ
    exact (extends_ψ _).symm.trans ((CMOrder.map_star φ a).trans (congrArg _ (extends_ψ a)))⟩
  table := congrFun table_eq
  map_bar k := by simp [starMat_eq, conjM, -zsmul_eq_mul]
  mul k := by simpa using (h.mul k).symm
  lattice :=
    { posDef := h.gram ▸ hL.isInner.posDef c.linearIndependent
      lat := inferInstance
      integral := c.equivFun.surjective.forall.2 fun x hx => Pair.mem_sharp.2 <|
        c.equivFun.surjective.forall.2 fun y hy => h.form x y ▸ hL.inner_mem_int ((h.mem x).2 hx) ((h.mem y).2 hy)
      maps := h.maps
      adjoint a := c.equivFun.surjective.forall₂.2 fun x y => by
        simp [← QL.equivFun_mul, h.form, IdealLattice.inner_mul_left, -Basis.equivFun_apply] }

/-- The order of `K` and the lattice, as an input of the algorithms. -/
@[reducible] private noncomputable def input : Input (dataOver K G M) :=
  letI : Module K (Fin (rank K) → ℚ) :=
    Module.compHom _ ((toLinAlgEquiv' (R := ℚ)).toAlgHom.comp (Algebra.leftMulMatrix c)).toRingHom
  { carrier := K
    basis := basisQ K
    lattice := { (ℤ^(rank K)).toAddSubmonoid with smul_mem' := h.maps } }

private theorem is_input : h.input.Is where
  indep := (basisQ K).linearIndependent
  mem := CMOrder.mem_order
  mul k l := (basisQ K).ext_elem fun j => by
    simpa [Finsupp.single_apply, -zsmul_eq_mul, -basisQ_apply] using coordQ_basis_mul k l j
  star_basis k := (basisQ K).ext_elem fun j => by
    simpa [Finsupp.single_apply, Finsupp.single_eq_pi_single, ratM, -zsmul_eq_mul, -basisQ_apply] using
      congrFun (coordQ_star (basisQ K k)) j
  smul k v := h.mul k ▸ rfl
  lattice _ := .rfl

private theorem realizes : h.input.Realizes (c.equivFun 1) L where
  bijective := (congrArg Function.Bijective (funext smul_one)).mpr c.equivFun.bijective
  mem a := (h.mem a).trans (smul_one a ▸ .rfl)
  form a b := h.form a b ▸ congrArg₂ ((ratM G).bilin · ·) (smul_one a) (smul_one b)

/-- LS19, Theorem 9.3: the isomorphisms from `A` onto `L_(I,w)` are the multiplications by the short vectors. -/
private theorem short (hL : L.Invertible) {o} (ok : lsTask.Ok (dataOver K G M) o) :
    (∀ φ ∈ o, L.Short (c.equivFun.symm (φ⁻¹ *ᵥ coordQ (1 : K)))) ∧ ((∃ v, L.Short v) → o.isSome) := by
  have gives := h.gives hL
  obtain ⟨found, none⟩ := ok _ _ _ _ gives
  refine ⟨fun φ hφ => ?_, fun ⟨v, hv⟩ => Option.isSome_iff_ne_none.2 fun absent => ?_⟩
  · obtain ⟨ψ, left, inverse⟩ := (found φ hφ).exists_inv gives.lattice.posDef
    obtain ⟨u, -, image, same⟩ :=
      h.realizes.exists_unit (Input.realizes_one h.is_input gives inverse) hL.pos IdealLattice.Invertible.one.pos
    have basis : h.is_input.basisK = basisQ K := DFunLike.coe_injective h.is_input.coe_basisK
    rw [basis] at image
    rw [inv_eq_left_inv left, image.trans (smul_one u), LinearEquiv.symm_apply_apply, same]
    simpa using IdealLattice.short_one.scale u
  · have scaled : h.input.Realizes (c.equivFun 1) (.scale 1 v) := by
      simpa only [← hv.eq_scale hL] using h.realizes
    have iso := (scaled.of_scale (hv.isUnit hL)).isAIso h.is_input gives
    obtain ⟨ψ, -, inverse⟩ := iso.exists_inv (gives.order.standard _).posDef
    exact none absent ψ inverse

end WrittenIn

/-- The matrices that `principal` computes describe the lattice. -/
private theorem exists_writtenIn (hL : L.Invertible) :
    let b : Fin (rank K) → K := rankBasis _ (L.ideal.restrictScalars ℤ)
    let G := of fun i j => (L.inner (b i) (b j)).num
    let P := of fun i j => coordQ (b j) i
    ∃ c : Basis (Fin (rank K)) ℚ K, (∀ u, (basisQ K).equivFun.symm (P *ᵥ u) = c.equivFun.symm u) ∧
      WrittenIn L c G fun k => (P⁻¹ * ratM (table K k) * P).map Rat.num := by
  intro b G P
  have := hL.full
  let c : Basis (Fin (rank K)) ℚ K := .mk (v := b) linearIndependent_rankBasis_dim span_rat_rankBasis.ge
  have basis : ⇑c = b := Basis.coe_mk ..
  have mem (x) : x ∈ L.ideal ↔ c.equivFun x ∈ integerVectors _ := by
    refine .trans ?_ ((Basis.mem_span_iff_repr_mem ℤ c x).trans (forall_congr' fun i => exists_congr fun z => ?_))
    · exact basis ▸ (SetLike.ext_iff.1 (span_rankBasis_dim (fg_grp hL.fg)) x).symm
    · simp [eq_comm]
  have basis_mem (j) : c j ∈ L.ideal := basis ▸ rankBasis_mem (fg_grp hL.fg) j
  have change : P = (basisQ K).toMatrix c := basis ▸ rfl
  refine ⟨c, fun u => ?_, mem, ext fun i j => ?_, fun k => ?_⟩
  · obtain ⟨x, rfl⟩ := c.equivFun.surjective u
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq, change]
    exact Basis.toMatrix_mulVec_repr ..
  · obtain ⟨z, integer⟩ := hL.inner_mem_int (basis_mem i) (basis_mem j)
    simp [ratM, gramOn, G, ← basis, integer]
  · have conj : P⁻¹ * ratM (table K k) * P = Algebra.leftMulMatrix c (basisQ K k) := by
      rw [change, inv_eq_left_inv (c.toMatrix_mul_toMatrix_flip _), ← leftMulMatrix_basisQ,
        Algebra.leftMulMatrix_apply, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
      rfl
    ext i j
    obtain ⟨z, integer⟩ := (mem _).1 (L.ideal.smul_mem (basisZ K k) (basis_mem j)) i
    have entry : Algebra.leftMulMatrix c (basisQ K k) i j = z := by
      simpa [Algebra.leftMulMatrix_eq_repr_mul, Subring.smul_def] using integer
    simp only [conj, ratM, map_apply, entry, Rat.num_intCast, eq_intCast]

/-- LS19, Theorem 1.3: the algorithm decides whether there is a `v` with `I = A v` and `v v̄ = w`, and if so, computes
one. -/
theorem sure_principal [Routines] {S : Interface} {ans : AllowedAnswers S} (hL : L.Invertible) :
    (principal L : Alg S _).Sure ans fun o => (∀ v ∈ o, L.ideal = .span _ {v} ∧ v * star v = L.weight) ∧
      ((∃ v, L.ideal = .span _ {v} ∧ v * star v = L.weight) → o.isSome) := by
  obtain ⟨c, change, written⟩ := exists_writtenIn hL
  have valid : lsTask.Valid _ := ⟨_, _, _, _, _, written.gives hL⟩
  refine .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <|
    (sure_isomorphism valid).bind fun o ok => .step ?_
  obtain ⟨found, complete⟩ := written.short hL ok
  refine ⟨Option.forall_mem_map.2 fun φ hφ => ?_, fun ⟨v, span, norm⟩ => ?_⟩
  · rw [change]
    exact ⟨(found φ hφ).ideal_eq_span hL, (found φ hφ).mul_star⟩
  · simpa using complete ⟨v, span ▸ Submodule.mem_span_singleton_self v, norm⟩

end

variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, CommRing (K i)] [∀ i, StarRing (K i)] [∀ i, Algebra ℚ (K i)]
  [∀ i, CMOrder (K i)]

/-- The element with given coordinates. -/
@[poly] theorem poly_ofCoord (h1 : Poly Γ fun i => (1 : K i)) {u : ∀ i, Fin (rank (K i)) → ℚ} (hu : Poly Γ u) :
    Poly Γ fun i => (basisQ (K i)).equivFun.symm (u i) :=
  TableAlg.poly_of_coord h1 (hu.congr fun _ => (LinearEquiv.apply_symm_apply ..).symm)

/-- LS19, Theorem 1.3: the time is polynomial. -/
theorem feas_principal [Routines] [Routines.Fast] {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {L : ∀ i, IdealLattice (K i)} (hL : Poly Γ L)
    (invertible : ∀ i, (L i).Invertible) :
    Feas Γ (pace := pace) ans fun i => principal (L i) := by
  have h1 := poly_one_of_idealLattice hL
  simp only [principal, Alg.bind_eq]
  keep b := by poly [poly_rankBasis]
  keep G := by poly
  keep P := by poly
  keep inverse := Poly.matrix_inv P
  keep M := by poly [ratM]
  refine .bind (feas_isomorphism (by poly) fun i => ?_) (by poly)
  obtain ⟨c, -, written⟩ := exists_writtenIn (invertible i)
  exact ⟨_, _, _, _, _, written.gives (invertible i)⟩

end QL.LS
