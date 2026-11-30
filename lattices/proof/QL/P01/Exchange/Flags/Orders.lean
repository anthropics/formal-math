/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Enc.Derive
public import QL.P01.Exchange.Flags.Alg
import QL.P01.Pair.Integral
import QL.P01.Adjoint.Chains.Chain
import QL.Num.Logs.Basic
public import QL.Algebra.RootsOfUnity

/-! # The proof of Theorem 31.5 (end of Section 40) -/

public section

namespace QL.Exchange

open Matrix QL.Pair

/-! ## Lattices over `ℤ[ζ]` are `π`-lattices -/

section

open Polynomial
open scoped Pointwise

variable {m u a : ℕ} {G Z : Matrix (Fin m) (Fin m) ℤ}

/-- The characteristic polynomial of `ζ` is `(x^e + 1)^u`, as it divides a power of this irreducible polynomial. -/
private theorem charpoly_eq (hm : m = u * 2 ^ a) (hZ : Z ^ 2 ^ a = -1) : Z.charpoly = (X ^ 2 ^ a + 1) ^ u := by
  have cyclo := cyclotomic_two_pow ℤ a
  have monic : (X ^ 2 ^ a + 1 : ℤ[X]).Monic := cyclo ▸ cyclotomic.monic ..
  have factor := congrArg det ((scalar_commute (X : ℤ[X]) (Commute.all _) (C.mapMatrix Z)).mul_geom_sum₂ (2 ^ a))
  rw [← map_pow, ← map_pow, hZ, map_neg, map_one, sub_neg_eq_add, ← map_one (scalar (Fin m)), ← map_add, det_mul,
    scalar_apply (_ + _), det_diagonal, Finset.prod_const] at factor
  obtain ⟨k, -, associated⟩ :=
    (dvd_prime_pow (cyclo ▸ cyclotomic.irreducible (by positivity)).prime _).1 ⟨_, factor.symm⟩
  have power : Z.charpoly = _ := eq_of_monic_of_associated Z.charpoly_monic (monic.pow k) associated
  have degree := congrArg natDegree power
  rw [charpoly_natDegree_eq_dim, monic.natDegree_pow, ← C_1, natDegree_X_pow_add_C, Fintype.card_fin, hm] at degree
  rw [power, Nat.mul_right_cancel (by positivity) degree]

private theorem relIndex_act {P : Matrix (Fin m) (Fin m) ℤ} (h : P.det ≠ 0) :
    (act (ratM P) (integerVectors _)).toAddSubgroup.relIndex (integerVectors _).toAddSubgroup = P.det.natAbs := by
  have e : act (ratM P) (integerVectors _) = ratL (LinearMap.range (toLin' P)) := by
    refine le_antisymm (act_le_iff.2 fun y hy => ?_) ?_
    · obtain ⟨x, rfl⟩ := mem_integerVectors_iff_ratV.1 hy
      exact ⟨_, ⟨x, rfl⟩, castVec_mulVec (Int.castRingHom ℚ) P x⟩
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, ratV_mem_std x, (castVec_mulVec (Int.castRingHom ℚ) P x).symm⟩
  rw [e, ← ratL_top, ratL, ratL, Submodule.map_toAddSubgroup, Submodule.map_toAddSubgroup,
    AddSubgroup.relIndex_map_map_of_injective _ _ ratV_injective, Submodule.top_toAddSubgroup,
    AddSubgroup.relIndex_top_right, ← LinearMap.det_toLin']
  exact (Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective (toLin' P) (mulVec_injective_of_det_ne_zero h))).symm

private theorem act_mul_le (P W : Matrix (Fin m) (Fin m) ℤ) : act (ratM (P * W)) (integerVectors _) ≤ act (ratM P)
    (integerVectors _) := by
  rw [ratM, Matrix.map_mul, act_mul]
  exact Submodule.map_mono (act_le_iff.2 fun _ => map_mulVec_mem_std W)

private theorem act_ratM_two : act (ratM (2 : Matrix (Fin m) (Fin m) ℤ)) (integerVectors _) =
    (2 : ℤ) • integerVectors _ :=
  (congrArg (act · _) (map_ofNat (Int.castRingHom ℚ).mapMatrix 2)).trans act_two

/-- `(1 - x)^e ≡ 1 + x^e` modulo `2 ℤ[x]`, for `e = 2^a`; so `π^e ≡ 1 + ζ^e` modulo `2 ℤ[ζ]`. -/
private theorem exists_one_sub_pow (a : ℕ) : ∃ r : ℤ[X], (1 - X) ^ 2 ^ a = 1 + X ^ 2 ^ a + 2 * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq Nat.prime_two (1 - X : ℤ[X]) X a
  exact ⟨-X ^ 2 ^ a - (1 - X) * X * r, by
    rw [sub_add_cancel, one_pow, Nat.cast_ofNat] at hr; linear_combination -hr⟩

private theorem one_sub_ratM : 1 - ratM Z = ratM (1 - Z) := by simp [ratM, Matrix.map_sub]

/-- PAPER. Section 40: an integral lattice that is a module over `ℤ[ζ]` is a `π`-lattice for `π = 1 - ζ`. -/
theorem isPi_one_sub (hG : Matrix.PosDef G) (hZ : Z ^ 2 ^ a = -1) :
    IsPi (ratM G) (integerVectors _) (1 - ratM Z) (2 ^ a) := by
  rw [one_sub_ratM]
  refine ⟨hG.map_intCast, inferInstance, std_le_sharp, fun _ => map_mulVec_mem_std _, Nat.one_le_two_pow, ?_, ?_⟩
  · rw [← act_ratM_two, ← one_add_one_eq_two, ← sub_neg_eq_add, ← hZ, ← mul_neg_geom_sum]
    exact act_mul_le ..
  · obtain ⟨r, hr⟩ := exists_one_sub_pow a
    have : (1 - Z) ^ 2 ^ a = 2 * aeval Z r := by simpa [hZ, map_ofNat] using congrArg (aeval Z) hr
    rw [← act_ratM_two, ← show ratM _ = ratM _ ^ _ from Matrix.map_pow _ (Int.castRingHom ℚ) _, this]
    exact act_mul_le ..

/-- PAPER. Proof of Theorem 31.5: `dim Λ / π Λ = u`, as the determinant of `π` is `2^u`. -/
theorem corank_one_sub (hm : m = u * 2 ^ a) (hZ : Z ^ 2 ^ a = -1) : corank (integerVectors _) (1 - ratM Z) = u := by
  have d : (1 - Z).det = 2 ^ u := by simpa [charpoly_eq hm hZ, one_add_one_eq_two] using (eval_charpoly Z 1).symm
  rw [one_sub_ratM, corank, dimTwo, relIndex_act (by simp [d]), d]
  simp

/-! ## The rank `D` -/

open Module

/-- If `p a = 0` for an irreducible `p`, the maps that commute with `a` are those that are linear over `K[X]/(p)`. -/
private theorem finrank_centralizer {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {a : End K V} {p : K[X]} (hp : Irreducible p) (ha : aeval a p = 0) {C : Submodule K (End K V)}
    (hC : ∀ f, f ∈ C ↔ f * a = a * f) : finrank K C * p.natDegree = finrank K V ^ 2 := by
  have := Fact.mk hp
  let φ : AdjoinRoot p →ₐ[K] End K V := Ideal.Quotient.liftₐ _ (aeval a) fun q hq => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hq
    rw [map_mul, ha, mul_zero]
  have hφ (q) : φ (AdjoinRoot.mk p q) = aeval a q := rfl
  let := Module.compHom V φ.toRingHom
  have : IsScalarTower K (AdjoinRoot p) V := ⟨fun c x v => congrArg (· v) (map_smul φ c x)⟩
  have : Module.Finite (AdjoinRoot p) V := .of_restrictScalars_finite K _ _
  have e : C = LinearMap.range (LinearMap.restrictScalarsₗ K (AdjoinRoot p) V V K) := by
    ext f
    refine (hC f).trans ⟨fun h => ⟨⟨f.toAddHom, fun c v => ?_⟩, rfl⟩, ?_⟩
    · obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective c
      exact congrArg (· v) (Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton K a) h)
    · rintro ⟨g, rfl⟩
      ext v
      have : ∀ w, a w = AdjoinRoot.mk p X • w := fun w => congrArg (· w) ((hφ X).trans (aeval_X a)).symm
      exact (congrArg g (this v)).trans ((g.map_smul ..).trans (this _).symm)
  rw [e, LinearMap.finrank_range_of_inj (LinearMap.restrictScalars_injective K),
    ← finrank_mul_finrank K (AdjoinRoot p), finrank_linearMap, ← finrank_mul_finrank K (AdjoinRoot p) V,
    (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  ring

private theorem finrank_mul_natDegree {ι : Type} [Fintype ι] [DecidableEq ι] {L : Submodule ℤ (ι → ℚ)} [L.IsLattice ℚ]
    {A : Matrix ι ι ℚ} {p : ℚ[X]} (hp : Irreducible p) (hA : aeval A p = 0) {r : Submodule ℤ (Matrix ι ι ℚ)}
    (hr : ∀ X, X ∈ r ↔ X ∈ nn L L ∧ X * A = A * X) : finrank ℤ r * p.natDegree = Fintype.card ι ^ 2 := by
  obtain ⟨C, hC, rank⟩ := exists_centralizer hr
  rw [← rank, finrank_centralizer hp (by rw [aeval_algHom_apply, hA, map_zero]) hC, finrank_fintype_fun_eq_card]

/-- PAPER. Proof of Theorem 31.5: `D = (2u)² e = 4 u m`. -/
theorem finrank_ring_one_sub {m u a : ℕ} {Z Z' : Matrix (Fin m) (Fin m) ℤ} (hu : 1 ≤ u) (hm : m = u * 2 ^ a)
    (hZ : Z ^ 2 ^ a = -1) (hZ' : Z' ^ 2 ^ a = -1) :
    finrank ℤ (ring (integerVectors _) (1 - ratM Z) (integerVectors _) (1 - ratM Z')) = 4 * u * m := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.1 (hm ▸ by positivity)
  have : (osum ℤ^m ℤ^m).IsLattice ℚ := isLattice_osum
  have root {Z : Matrix (Fin m) (Fin m) ℤ} (h : Z ^ 2 ^ a = -1) : ratM Z ^ 2 ^ a = -1 := map_pow_eq_neg_one _ h
  have := finrank_mul_natDegree (A := diag (ratM Z) (ratM Z'))
    (r := ring (integerVectors _) (1 - ratM Z) (integerVectors _) (1 - ratM Z'))
    (cyclotomic_two_pow ℚ a ▸ cyclotomic.irreducible_rat (by positivity)) (by
      simp [fromBlocks_diagonal_pow, root hZ, root hZ', ← fromBlocks_one, fromBlocks_add]) fun X => by
      rw [mem_ring, show diag (1 - ratM Z) (1 - ratM Z') = 1 - diag (ratM Z) (ratM Z') by
        simp [← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add], mul_sub, sub_mul, mul_one, one_mul,
          sub_right_inj]
  rw [← C_1, natDegree_X_pow_add_C, Fintype.card_sum, Fintype.card_fin] at this
  refine Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ a by positivity) (this.trans ?_)
  rw [mul_assoc _ m, mul_comm m, ← mul_assoc, mul_assoc 4, ← hm]; ring

end

/-! ## The algorithm -/

open Real

attribute [fields] encOrdersQuery

/-- The hypotheses, for `e = 2^a`. -/
structure OrdersQuery.Shape (q : OrdersQuery) (u a : ℕ) : Prop where
  pos : 1 ≤ u
  rank : q.m = u * 2 ^ a
  form : Matrix.PosDef q.G
  form' : Matrix.PosDef q.G'
  root : q.Z ^ 2 ^ a = -1
  root' : q.Z' ^ 2 ^ a = -1
  eps : SmallEps q.ε

/-- The call that is made. -/
@[expose] noncomputable def OrdersQuery.toPi (q : OrdersQuery) : PiQuery := q.call q.e q.flag

/-- The `ℤ[ζ]`-linear isometries. -/
abbrev LinearIsoms {m : ℕ} (G Z G' Z' : Matrix (Fin m) (Fin m) ℤ) : Set (Matrix (Fin m) (Fin m) ℚ) :=
  IsomPi (ratM G) (integerVectors _) (ratM Z) (ratM G') (integerVectors _) (ratM Z')

/-- The answer: the `φ_i` and the `α_j`. -/
@[expose, reducible] def ordersSig : Interface := ⟨OrdersQuery, fun q => All q.m⟩

/-- The query comes with that for Theorem 40.3 (b). -/
@[instance_reducible] noncomputable instance : InterfaceCode ordersSig :=
  .holding ordersSig fun q => InterfaceCode.q (S := isomsSig) q.toPi

/-- The algorithm of Theorem 31.5. Steps: `T₁ + 2^(u(u+1)/2) ordersW T₀`; space: `T₁`. -/
@[expose] def ordersTask : Task ordersSig where
  Valid q := ∃ u a, q.Shape u a
  Ok q o := (∀ φ ∈ o.1, φ ∈ LinearIsoms q.G q.Z q.G' q.Z') ∧ ∀ α ∈ o.2, α ∈ LinearIsoms q.G q.Z q.G q.Z
  Good q o := ∃ P : Subgroup (GL (Fin q.m) ℚ), Generates o.2 P ∧ Finite P ∧ IsPGroup 2 P ∧
    Iso.Cosets (LinearIsoms q.G q.Z q.G' q.Z') P o.1
  eps q := q.ε

/-- `u^(3 lg m) m^((5/2) lg m)` -/
@[expose] noncomputable def ordersW (u m : ℕ) : ℝ := (u : ℝ) ^ (3 * logb 2 m) * (m : ℝ) ^ (5 / 2 * logb 2 m)

/-- PAPER. Proof of Theorem 31.5: `Isom_π(Λ, Λ')` consists of the `ℤ[ζ]`-linear isometries. -/
theorem isomPi_one_sub {m : ℕ} (G Z G' Z' : Matrix (Fin m) (Fin m) ℤ) :
    IsomPi (ratM G) (integerVectors _) (1 - ratM Z) (ratM G') (integerVectors _) (1 - ratM Z') =
      IsomPi (ratM G) (integerVectors _) (ratM Z) (ratM G') (integerVectors _) (ratM Z') := by
  ext φ
  simp [IsomPi, Matrix.mul_sub, Matrix.sub_mul]

namespace OrdersQuery.Shape

private theorem prod_range_eq (u n : ℕ) :
    ∏ j ∈ Finset.range n, ((2 ^ (j + 2) * u : ℕ) : ℝ) = 2 ^ (n * (n + 3) / 2 : ℝ) * u ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : ((n + 1 : ℕ) * ((n + 1 : ℕ) + 3) / 2 : ℝ) = n * (n + 3) / 2 + (n + 2 : ℕ) := by push_cast; ring
    rw [Finset.prod_range_succ, ih, this, rpow_add_natCast two_ne_zero]
    push_cast
    ring

variable {q : OrdersQuery} {u a : ℕ} (h : q.Shape u a)
include h

theorem e_eq : q.e = 2 ^ a := by
  have le : 2 ^ a ≤ q.m := h.rank ▸ Nat.le_mul_of_pos_left _ h.pos
  rw [OrdersQuery.e,
    List.find?_range_eq_some.2 ⟨by simpa using h.root, List.mem_range.2 (Nat.lt_size.2 le), fun b hb => ?_⟩]
  · rfl
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hb
    have := h.root
    rw [add_assoc, pow_add, pow_mul, pow_succ', pow_mul] at this
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    intro e
    rw [e, neg_one_sq, one_pow] at this
    exact (Nat.two_pow_pos _).not_ge (le.trans_eq (by simpa using congrArg trace this))

theorem u_toPi : q.toPi.u = u :=
  corank_one_sub h.rank h.root

theorem valid_toPi : q.toPi.Valid := by
  have le : 2 ^ a ≤ q.m := h.rank ▸ Nat.le_mul_of_pos_left _ h.pos
  have l := isPi_one_sub h.form h.root
  have r := isPi_one_sub h.form' h.root'
  rw [← h.e_eq] at l r le
  exact ⟨l.one_le.trans le, l, r, h.u_toPi.trans (corank_one_sub h.rank h.root').symm, le, isFlag_flagOf l 0, h.eps⟩

/-- `D = (2u)² e = 4 u m` -/
theorem D_toPi : q.toPi.D = 4 * u * q.m :=
  finrank_ring_one_sub h.pos h.rank h.root h.root'

/-- The bound for `W`, from `D^(2 lg m) = (um)^(2 lg m) m⁴` and
`∏_(j < j₀) 2^(j+2) u = 2^(j₀(j₀+3)/2) u^j₀ ≤ m^((1/2) lg m) u^(lg m) (2m)^C`. -/
theorem W_toPi_le : q.toPi.W ≤ ordersW u q.m * (2 * q.m) ^ 12 := by
  have hu : (1 : ℝ) ≤ u := Nat.one_le_cast.2 h.pos
  have le : (u : ℝ) ≤ q.m := Nat.cast_le.2 (h.rank ▸ Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a))
  have he : 2 * u * q.toPi.e = 2 * q.m := by rw [mul_assoc, h.rank, ← h.e_eq]; rfl
  have hm := hu.trans le
  have hl := logb_nonneg one_lt_two hm
  have hj : (Nat.clog 2 (2 * q.m) : ℝ) ≤ logb 2 q.m + 2 := by logs
  rw [PiQuery.W, h.D_toPi, h.u_toPi, he, ordersW, show q.toPi.m = q.m from rfl]
  generalize Nat.clog 2 (2 * q.m) = n at hj
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Finset.prod_le_prod fun _ _ => min_le_right ..))
    (by positivity)).trans ?_
  rw [Nat.cast_prod, prod_range_eq]
  generalize q.m = m at *
  have powers_two : (2 : ℝ) ^ (n * (n + 3) / 2 : ℝ) ≤ m ^ (logb 2 m / 2) * m ^ 4 * 2 ^ 5 := by
    logs [(n * (n + 3) : ℝ) ≤ (logb 2 m + 2) * (logb 2 m + 5)]
  have powers_u : (u : ℝ) ^ n ≤ u ^ logb 2 m * m ^ 2 := by logs
  have product : (2 : ℝ) ^ (n * (n + 3) / 2 : ℝ) * u ^ n ≤ m ^ (logb 2 m / 2) * u ^ logb 2 m * (2 * m) ^ 6 := by logs
  have front : ((4 * u * m : ℕ) : ℝ) ^ (2 * logb 2 m) = (u * m) ^ (2 * logb 2 m) * m ^ 4 := by logs
  rw [front]
  exact (mul_le_mul_of_nonneg_left product (by positivity)).trans (by logs)

/-- `Isom_π(Λ, Λ')` consists of the `ℤ[ζ]`-linear isometries: the promise of Theorem 40.3 (b) gives that of Theorem
31.5. -/
theorem promise {o : All q.m} (ok : isomsTask.Ok q.toPi o) :
    ordersTask.Ok q o ∧ (isomsTask.Good q.toPi o → ordersTask.Good q o) := by
  refine ⟨⟨fun φ hφ => (isomPi_one_sub ..).subset (ok.isom φ hφ), fun α hα => ?_⟩, fun good => ?_⟩
  · obtain ⟨_, ha, rfl⟩ := ok.mem α hα
    exact (isomPi_one_sub ..).subset ha.1
  · have := h.valid_toPi.nonempty
    have group := isPGroup_flagGroup h.valid_toPi.left h.valid_toPi.flag
    exact ⟨_, good.1, group.1, group.2, fun φ hφ => good.2 φ ((isomPi_one_sub ..).superset hφ)⟩

end OrdersQuery.Shape

namespace OrdersQuery

variable {Γ : Ctx} {q : Γ.ι → OrdersQuery} (hq : Poly Γ q)
include hq

theorem poly_e : Poly Γ fun i => (q i).e := by
  have hm := polyU_m hq
  have hs := hm.toPoly.un_size
  have power : PolyU (Γ.ext (fun _ => ℕ) fun i a => a ∈ List.range (q i).m.size) fun p => 2 ^ p.2.1 :=
    .of_le ((Poly.const 2).nat_pow (.of_le .var hs.weaken fun p => (List.mem_range.1 p.2.2).le)) hm.weaken fun p =>
      Nat.lt_size.1 (List.mem_range.1 p.2.2)
  refine (Poly.const 2).nat_pow <| .of_le ((hs.list_range.list_find? (by poly)).option_getD (.const 0)) hs fun i => ?_
  cases e : (List.range (q i).m.size).find? _
  exacts [Nat.zero_le _, (List.mem_range.1 (List.mem_of_find?_eq_some e)).le]

omit hq in
private theorem poly_one_sub {Z : ∀ i, Matrix (Fin (q i).m) (Fin (q i).m) ℤ} (hZ : Poly Γ Z) :
    Poly Γ fun i => 1 - ratM (Z i) :=
  have bits : Small Γ (fun _ => ℚ) fun _ x => x = 0 ∨ x = 1 := .of_le (.const 8) (by rintro _ _ (rfl | rfl) <;> decide)
  (((Poly.const 1).matrix_one hZ.enum_of_matrix).resize_shape hZ bits fun _ j k => by
    simp [one_apply, em']).matrix_sub hZ.matrix_intCast

private theorem poly_lattice : Poly Γ fun i => integerVectors (Fin (q i).m) :=
  (poly_std (.fin (polyU_m hq))).resize_small (small_near_std (poly_G hq) (.const 0)) fun _ => .refl

/-- The number `e`, the flag and the query for Theorem 40.3 (b). -/
theorem poly_toPi (valid : ∀ i, ordersTask.Valid (q i)) : Poly Γ fun i => (q i).toPi := by
  have lattice := poly_lattice hq
  have flag : Poly _ fun i => (q i).flag := poly_flagOf lattice (poly_one_sub (poly_Z hq)) (.const 0)
    (fun i => (valid i).elim fun _ h => h.elim fun _ h => h.valid_toPi.left)
    (small_near_std (poly_G hq) (.const 1))
  exact PiQuery.poly_of (polyU_m hq) (poly_G hq).matrix_intCast lattice (poly_one_sub (poly_Z hq))
    (poly_G' hq).matrix_intCast lattice (poly_one_sub (poly_Z' hq)) (poly_e hq) flag (poly_ε hq)

end OrdersQuery

end QL.Exchange
