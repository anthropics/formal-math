/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.Back
public import QL.P01.Eight.Isometry.Hull
import QL.P01.Adjoint.Decomposition.Groups
import QL.P01.Pair.PolyReduced
import QL.P01.Adjoint.Decomposition.PairPolyRing
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Poly.Tactic.Enc.Derive
import QL.P01.Adjoint.Chains.Params
public import QL.P01.Adjoint.Chains.Query
import QL.Num.Logs.Basic

/-! # Generators of `O(Λ; 𝔮₀)` from an arbitrary basis (Theorem 39.6) -/

public section

namespace QL.Eight

open Matrix QL.Pair Alg Module
open scoped ENNReal Pointwise

/-- The bound in Theorem 39.6, for the list `μ` of the `μ_j`. -/
@[expose] noncomputable def anySteps (C m D : ℕ) (μ : List ℕ) (β : ℕ) : ℝ :=
  let d : ℕ := if μ = [] then 0 else ⌈C * Real.logb 2 (4 * m) ^ 2⌉₊
  ((D + d : ℕ) : ℝ) ^ (2 * Real.logb 2 m) * (μ.map fun x => min D (2 * x) + d).prod * β ^ C

/-- Proof of 39.6, for `j₀ = 0`: `(D + 1)^(2 lg m) ≤ D^(2 lg m) m²`. -/
private theorem succ_rpow_le {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) :
    ((D + 1 : ℕ) : ℝ) ^ (2 * Real.logb 2 m) ≤ (D : ℝ) ^ (2 * Real.logb 2 m) * m ^ 2 := by
  logs [D + 1 ≤ 2 * D, 0 ≤ Real.logb 2 m]

/-- Proof of 39.6: from the bound of Lemma 37.15 (b), for `D' ≤ D` and `μ'_j ≤ min(D, 2 μ_j) + 1`, to the bound of the
theorem, where `d_m ≥ d + 1`. -/
private theorem rpow_mul_prod_le {C m D D' w d : ℕ} {μ μ' : ℕ → ℕ} {l : List ℕ} (hm : 1 ≤ m) (one : 1 ≤ D')
    (hD : D' ≤ D) (hw : w = if l = [] then D' + 1 else D' + d) (hd : d ≤ C * Real.logb 2 (4 * m) ^ 2)
    (hμ : ∀ j ∈ l, μ' j ≤ min D (2 * μ j)) :
    (w : ℝ) ^ (2 * Real.logb 2 m) * ((l.map fun j => max 1 (μ' j)).map (· + d)).prod ≤
      (m ^ 2 : ℕ) * anySteps (C + 1) m D (l.map μ) 1 := by
  have lg_nonneg : 0 ≤ 2 * Real.logb 2 (m : ℝ) := by positivity
  rcases eq_or_ne l [] with rfl | hl
  · simp only [hw, anySteps, List.map_nil, ite_true, List.prod_nil, Nat.cast_one, mul_one, add_zero, one_pow]
    grw [hD, succ_rpow_le (one.trans hD) hm]
    exact le_of_eq (by push_cast; ring)
  have one_le_lg : (1 : ℝ) ≤ Real.logb 2 (4 * m) := by logs
  rw [anySteps, ite_eq_right (by simpa), hw, ite_eq_right hl, Nat.cast_one, one_pow, mul_one]
  generalize hd' : ⌈((C + 1 : ℕ) : ℝ) * Real.logb 2 (4 * m) ^ 2⌉₊ = dm
  have le_dm : d + 1 ≤ dm := hd' ▸ by clear hw hμ hd'; logs
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (mod_cast Nat.one_le_pow _ _ hm))
  gcongr
  · omega
  · rw [List.map_map, List.map_map]
    refine List.prod_le_prod fun j hj => ?_
    have : max 1 (μ' j) ≤ min D (2 * μ j) + 1 := max_le (Nat.le_add_left ..) (Nat.le_succ_of_le (hμ j hj))
    simp only [Function.comp]; omega

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable [Enumeration ι] (S : Matrix ι ι ℚ) (Λ : Submodule ℤ (ι → ℚ)) (Ω : List (List (Matrix ι ι ℚ)))
  (q : List (Submodule ℤ (Matrix ι ι ℚ))) (Q : Matrix (Fin 4) (Fin 4) ℤ) (v : Frame ι) (ε : ℚ)

/-- The parameters and the input of the circuit that the algorithm of Theorem 39.6 executes. -/
noncomputable abbrev anyQuery : GenQuery (Enumeration.card (Oct × ι)) (Oct × ι) :=
  natQuery S (hull S Λ Λ Q) (natLists S Ω) (rr (hull S Λ Λ Q) (hull S Λ Λ Q) (endStr (natLists S Ω)))
    (q.map (natural S)) v

/-- The input of the algorithm of Theorem 39.6; `j₀ + 1` is the length of `q`. -/
structure AnyIn : Prop where
  isHull : IsHull S Λ Λ Q
  valid : (endStr Ω).Valid
  ne : q ≠ []
  chain : IsChain (rr Λ Λ (endStr Ω)) (q.getD · ⊥) (q.length - 1)
  len : 2 ^ (q.length - 1) ≤ 4 * Fintype.card ι ^ 2
  frame : IsFrame (eight S) (hull S Λ Λ Q) v ((96 * Fintype.card ι) ^ 2 : ℚ)
  eps : SmallEps ε

variable {S Λ Ω q Q v ε}

omit [Enumeration ι] in
private theorem getD_natural (j : ℕ) : (q.map (natural S)).getD j ⊥ = natural S (q.getD j ⊥) := by
  have : natural S ⊥ = ⊥ := by rw [natural, (eq_bot_iff (a := both S ⊥)).2 fun _ h => h.1, Submodule.map_bot]
  simpa [this] using Option.getD_map (natural S) ⊥ q[j]?

private theorem term_anyQuery : (anyQuery S Λ Ω q Q v).term = fun j => natural S (q.getD j ⊥) := funext getD_natural

private theorem μ_anyQuery : (anyQuery S Λ Ω q Q v).μ = (List.range (q.length - 1)).map fun j =>
    max 1 (dimTwo (natural S (q.getD j ⊥)) (natural S (q.getD (j + 1) ⊥))) := by
  simp only [natQuery, dims, getD_natural, List.map_map, List.length_map, Function.comp_def]

/-- Proof of 39.6: `R = 96² m²`, and `1 ≤ μ'_j ≤ D'`, as `D' ≥ 1`. -/
theorem AnyIn.valid_anyQuery (h : AnyIn S Λ Ω q Q v ε) : (anyQuery S Λ Ω q Q v).Valid := by
  have pair := h.isHull.isPair
  rw [h.isHull.self] at pair
  obtain ⟨-, hc, -⟩ := h.isHull.transfer h.chain
  have fg := pair.fg_rr (Ω := endStr (natLists S Ω))
  obtain ⟨one_le_D, D_le⟩ := pair.finrank_rr (Ω := endStr (natLists S Ω))
  have rank : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 h.isHull.pair.pos
  have rank' : (1 : ℚ) ≤ Fintype.card ι := by exact_mod_cast rank
  have basis := have := pair.latL; isBasis_rankBasis (L := hull S Λ Λ Q) (Enumeration.card_eq (Oct × ι)).symm
  have length : (anyQuery S Λ Ω q Q v).μ.length = q.length - 1 := by simp [μ_anyQuery]
  have radius : (96 * Fintype.card ι : ℚ) ^ 4 / (96 * Fintype.card ι) ^ 2 = (96 * Fintype.card ι) ^ 2 := by field_simp
  exact
    { params :=
        { one_le_r := by rw [card_oct]; omega
          one_le_D
          D_le := D_le.trans_eq (by rw [Enumeration.card_eq])
          len_le := by rw [length, card_oct]; exact h.len.trans (by gcongr; omega)
          mem := by
            rw [μ_anyQuery, List.forall_mem_map]
            exact fun j hj => ⟨le_max_left .., max_le one_le_D (hc.dimTwo_le_finrank fg (List.mem_range.1 hj))⟩
          R₁_pos := pow_pos (by linarith) _
          one_le_R := one_le_pow₀ (by linarith) }
      pair
      endStr := valid_natStr h.valid
      rank := rfl
      length := by rw [length, Nat.sub_add_cancel (List.length_pos_iff.2 h.ne)]; exact List.length_map _
      chain := by rw [length, term_anyQuery]; exact hc
      dim j hj := by simp [term_anyQuery, μ_anyQuery, length ▸ hj]
      index := relIndex_eq_two_pow fg (hc.isNil.two_le.trans_eq (getD_natural 0).symm)
      frame := h.frame
      frame' := by rw [← Rat.cast_div]; simpa only [natQuery, h.isHull.self, radius] using h.frame
      basis
      basis' := basis }

/-- From the output of the circuit to elements of `O(Λ; 𝔮₀)`. -/
private theorem AnyIn.corner (h : AnyIn S Λ Ω q Q v ε) {a} (ha : AllIn a (anyQuery S Λ Ω q Q v).group) :
    AllIn (a.map corner) (OrthQ S Λ (endStr Ω) (q.getD 0 ⊥)) ∧
      (Generates a (anyQuery S Λ Ω q Q v).group → Generates (a.map corner) (OrthQ S Λ (endStr Ω) (q.getD 0 ⊥))) := by
  refine allIn_map_corner ?_ ha
  rw [GenQuery.group_eq, term_anyQuery]
  obtain ⟨-, -, -, isomorphism⟩ := h.isHull.transfer h.chain
  exact isomorphism

/-- The bound of Lemma 37.15 (b) for the circuit that is executed is at most that of Theorem 39.6. -/
theorem AnyIn.bound_le (h : AnyIn S Λ Ω q Q v ε) {C : ℕ} {x} (hx : x = anyQuery S Λ Ω q Q v) {w d : ℕ}
    (hw : w = Adjoint.ww (Enumeration.card (Oct × ι)) x.D x.μ x.Rsq)
    (hd : d = Adjoint.dd (Enumeration.card (Oct × ι)) x.Rsq) (le : d ≤ C * Real.logb 2 (4 * Fintype.card ι) ^ 2) :
    (w : ℝ) ^ (2 * Real.logb 2 (Fintype.card ι)) * (x.μ.map (· + d)).prod ≤ (Fintype.card ι ^ 2 : ℕ) *
      anySteps (C + 1) (Fintype.card ι) (finrank ℤ (rr Λ Λ (endStr Ω))) (dims q) 1 := by
  subst hx
  obtain ⟨rank, -, layers, -⟩ := h.isHull.transfer h.chain
  rw [μ_anyQuery] at hw ⊢
  refine rpow_mul_prod_le (Fintype.card_pos_iff.2 h.isHull.pair.pos) h.valid_anyQuery.params.one_le_D rank ?_ le
    fun j hj => layers j (List.mem_range.1 hj)
  simp [hw, hd, Adjoint.ww]

section
variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {S : ∀ i, Matrix (ι i) (ι i) ℚ} {Λ : ∀ i, Submodule ℤ (ι i → ℚ)}
  {Ω : ∀ i, List (List (Matrix (ι i) (ι i) ℚ))} {q : ∀ i, List (Submodule ℤ (Matrix (ι i) (ι i) ℚ))}
  {Q : Γ.ι → Matrix (Fin 4) (Fin 4) ℤ} {v : ∀ i, Frame (ι i)} {ε : Γ.ι → ℚ}

@[poly] theorem poly_unitLists (hS : Poly Γ S) : Poly Γ fun i => unitLists (ι i) := by
  have hι := hS.enum_of_matrix
  have bits : Small Γ (fun _ => ℚ) fun _ x => x = 0 ∨ x = 1 := .of_le (.const 8) (by rintro _ _ (rfl | rfl) <;> decide)
  refine .resize_small (by poly [unitLists, unit]) ((((Small.like (poly_eight hS) bits).list (.const 1)).list
    (.const 64))) fun i =>
      ⟨by simp [unitLists, octs, List.length_product], List.forall_mem_map.2 fun p _ => ⟨le_rfl, ?_⟩⟩
  exact List.forall_mem_singleton.2 fun j k => (entry_unit _ _ j k).symm

/-- The adjoint, from the inverse of the Gram matrix. -/
private theorem poly_adj_of {X : ∀ i, Matrix (ι i) (ι i) ℚ} (hS : Poly Γ S) (inverse : Poly Γ fun i => (S i)⁻¹)
    (hX : Poly Γ X) : Poly Γ fun i => adj (S i) (X i) :=
  have hι := hS.enum_of_matrix
  have inv : Low Γ fun i => (S i)⁻¹ := ⟨_, (PBd.const 4).mul hS.leafCount, fun _ => .inv_of_leafCount _⟩
  ((inv.mul (Low.of_poly hX).transpose hι.card_bd).mul (.of_poly hS) hι.card_bd).resize (.const 1) hι hι
    ((Poly.const 1).matrix_mul hι ((Poly.const 1).matrix_mul hι inverse hX.transpose_sq) hS)

private theorem poly_natLists (hS : Poly Γ S) (inverse : Poly Γ fun i => (S i)⁻¹) (hΩ : Poly Γ Ω) :
    Poly Γ fun i => natLists (S i) (Ω i) := by
  poly [natLists, poly_unitLists hS, poly_adj_of]

omit [∀ i, Enc.Injective (ι i)] in
/-- The operators of `Ω^♮` have the entries `0`, `1` and those of the `ω` and `ω^†`. -/
private theorem htOn_natStr {i} : HtOn (5 * leafCount (S i) + 2 * leafCount (Ω i) + 2 * Fintype.card (ι i)) fun x =>
    ∃ ω, (endStr (natLists (S i) (Ω i))).IsOp ω ∧ ∃ j k, x = ω j k := by
  have ops := htOn_isOp (Ω i)
  have card := (Fintype.card (ι i)).lt_two_pow_self.le
  have adjoints := (HtOn.dot (Ht.inv_of_leafCount (S i)) ops card).dot (Ht.of_leafCount (S i)) card
  refine (((HtOn.one.union ops).union adjoints).or_one_or_zero.mono ?_).of_le (by omega)
  rintro _ ⟨ω, hω, j, k, rfl⟩
  revert ω
  exact forall_isOp_natStr.2 ⟨fun ω op => ⟨_, .inl (.inr ⟨ω, op, _, _, rfl⟩), entry_eight ω j k⟩, fun ω op =>
    ⟨_, .inr ⟨((S i)⁻¹ * ωᵀ) j.2, (S i · k.2),
      fun l => ⟨(S i)⁻¹ j.2, ω l, (⟨_, ·, rfl⟩), (⟨ω, op, _, ·, rfl⟩), rfl⟩, (⟨·, _, rfl⟩), rfl⟩, entry_eight _ j k⟩,
      fun a b => ⟨1, .inl (.inl rfl), .inr (entry_unit a b j k)⟩⟩

private theorem poly_both {a : ∀ i, Submodule ℤ (Matrix (ι i) (ι i) ℚ)} (hS : Poly Γ S)
    (inverse : Poly Γ fun i => (S i)⁻¹) (ha : Poly Γ a) (h : ∀ i, (a i).FG) : Poly Γ fun i => both (S i) (a i) :=
  (Poly.zinf_comap (f := fun i => LinearMap.mulRight ℤ (S i) ∘ₗ LinearMap.mulLeft ℤ (S i)⁻¹ ∘ₗ
    (transposeLinearEquiv _ _ ℤ ℚ).toLinearMap) ha ha
      (poly_adj_of hS.weaken inverse.weaken .var) h h).congr fun _ => rfl

private theorem poly_natural {a : ∀ i, Submodule ℤ (Matrix (ι i) (ι i) ℚ)} (hS : Poly Γ S)
    (inverse : Poly Γ fun i => (S i)⁻¹) (ha : Poly Γ a) (h : ∀ i, (a i).FG) : Poly Γ fun i => natural (S i) (a i) :=
  .zmap (poly_zero_like (poly_eight hS)) (poly_both hS inverse ha h) (poly_eight .var)
    fun i => (h i).of_le fun _ hX => hX.1

theorem fg_getD {M : Type} [AddCommGroup M] {q : List (Submodule ℤ M)} (h : ∀ a ∈ q, a.FG) (j) :
    (q.getD j ⊥).FG := by
  rw [List.getD_eq_getElem?_getD]
  cases e : q[j]?
  exacts [Submodule.fg_bot, h _ (List.mem_of_getElem? e)]

omit [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] in
@[poly] theorem poly_dims (zero : Poly Γ fun i => (0 : Matrix (ι i) (ι i) ℚ)) (hq : Poly Γ q)
    (h : ∀ i, ∀ a ∈ q i, a.FG) : Poly Γ fun i => dims (q i) := by
  have h0 := zero.zbot
  exact (Poly.list_range (hq.un_length.un_sub (.un_const 1))).list_map
    (f := fun i j => dimTwo ((q i).getD j ⊥) ((q i).getD (j + 1) ⊥))
    (poly_dimTwo zero.weaken (hq.weaken.list_getD .var h0.weaken)
      (hq.weaken.list_getD (Poly.var.nat_add (.const 1)) h0.weaken)
      (fun _ => fg_getD (h _) _) fun _ => fg_getD (h _) _)

variable (h : ∀ i, AnyIn (S i) (Λ i) (Ω i) (q i) (Q i) (v i) (ε i))
include h

private theorem small_ring (hS : Poly Γ S) (hΛ : Poly Γ Λ) (hΩ : Poly Γ Ω) :
    Small Γ (fun i => Submodule ℤ (Matrix (Oct × ι i) (Oct × ι i) ℚ)) fun i X =>
      (2 : ℤ) • (anyQuery (S i) (Λ i) (Ω i) (q i) (Q i) (v i)).ring ≤ X ∧
        X ≤ (anyQuery (S i) (Λ i) (Ω i) (q i) (Q i) (v i)).ring := by
  have card := hS.enum_of_matrix.card_bd
  have near i := near_hull (Q := Q i) (h i).isHull.pair
  exact (small_near_rr (poly_zero_like (poly_eight hS)) (by poly) (by poly) fun i => htOn_natStr).mono
    fun i X hX => (ZNear.of_two_le hX.1 hX.2).trans ((near i).rr (near i) _)

private theorem poly_natChain (hS : Poly Γ S) (inverse : Poly Γ fun i => (S i)⁻¹) (hΛ : Poly Γ Λ) (hΩ : Poly Γ Ω)
    (hq : Poly Γ q) : Poly Γ fun i => (q i).map (natural (S i)) := by
  have fg i : ∀ a ∈ q i, a.FG := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have hc := (h i).chain
    have le := (hc.extChain_le j).trans hc.le
    rw [hc.extChain_of_le (by omega)] at le
    simpa [hj] using (h i).isHull.pair.fg_rr.of_le le
  have terms : Poly Γ fun i => (q i).map (natural (S i)) :=
    hq.list_map (poly_natural hS.weaken inverse.weaken .var fun p => fg _ _ p.2.2)
  exact terms.resize_small ((small_ring h hS hΛ hΩ).list (.length hq)) fun i => ⟨by simp, (h i).valid_anyQuery.between⟩

variable (hS : Poly Γ S) (hΛ : Poly Γ Λ) (hΩ : Poly Γ Ω) (hJ : Poly Γ fun i => hull (S i) (Λ i) (Λ i) (Q i))
  (hΩ' : Poly Γ fun i => natLists (S i) (Ω i))
include hS hΛ hΩ hJ hΩ'

/-- The ring of `Λ^♮` and `Ω^♮`. -/
private theorem poly_natRing : Poly Γ fun i => (anyQuery (S i) (Λ i) (Ω i) (q i) (Q i) (v i)).ring :=
  have lat i := (h i).isHull.isLattice
  (poly_rr (poly_zero_like (poly_eight hS)) hJ hJ hΩ' lat lat).resize_small (small_ring h hS hΛ hΩ)
    fun _ => ⟨Submodule.smul_le_self_of_tower .., le_rfl⟩

private theorem poly_anyQuery (hr : Poly Γ fun i => (anyQuery (S i) (Λ i) (Ω i) (q i) (Q i) (v i)).ring)
    (hq' : Poly Γ fun i => (q i).map (natural (S i))) (hv : Poly Γ v) :
    Poly Γ fun i => anyQuery (S i) (Λ i) (Ω i) (q i) (Q i) (v i) := by
  have valid i := (h i).valid_anyQuery
  have basis := hJ.rankBasis hv.enum_of_fun
  have h8 := poly_eight hS
  have hι := hS.enum_of_matrix
  have hι' := h8.enum_of_matrix
  have h0 := poly_zero_like h8
  have small := small_ring h hS hΛ hΩ
  have hR := (Poly.const (96 : ℚ)).rat_mul hι.card.toPoly.rat_natCast
  exact GenQuery.poly_of_valid valid hι'.enumCard hr.un_zrank
    (un_dimTwo h0 hr (hq'.list_getD (.const 0) h0.zbot) (fun i => (valid i).pair.fg_rr)
      fun i => fg_getD (valid i).fg_chain 0)
    ((poly_dims h0 hq' fun i => (valid i).fg_chain).list_map ((Poly.const 1).nat_max .var))
    (hR.rat_pow (.un_const 2)) (hR.rat_pow (.un_const 4)) h8 hJ hJ hΩ' hq' hv hv basis basis small

end

@[fields] noncomputable instance : Enc AnyQuery := ⟨fun q => enc (q.S, q.Λ, q.Ω, q.chain, q.Q, q.v, q.ε)⟩

/-- The bound of Theorem 39.6 for this input. -/
@[expose] noncomputable def AnyQuery.steps (q : AnyQuery) (C β : ℕ) : ℝ :=
  anySteps C (Fintype.card q.ix.T) (finrank ℤ (rr q.Λ q.Λ (endStr q.Ω))) (dims q.chain) β

/-- The algorithm of Theorem 39.6. Steps: `AnyQuery.steps`; space: `β^C`. -/
@[expose] def anyTask : Task anySig where
  Valid q := AnyIn q.S q.Λ q.Ω q.chain q.Q q.v q.ε
  Ok q l := AllIn l (OrthQ q.S q.Λ (endStr q.Ω) (q.chain.getD 0 ⊥))
  Good q l := Generates l (OrthQ q.S q.Λ (endStr q.Ω) (q.chain.getD 0 ⊥))
  eps q := q.ε

section
variable (I : Ix) {S : Matrix I.T I.T ℚ} {Λ : Submodule ℤ (I.T → ℚ)} {Ω : List (List (Matrix I.T I.T ℚ))}
  {q : List (Submodule ℤ (Matrix I.T I.T ℚ))} {Q : Matrix (Fin 4) (Fin 4) ℤ} {v : Frame I.T} {ε : ℚ}

theorem events_anyGens (𝓛 : Laws genSig) : (anyGens I S Λ Ω q Q v ε).events 𝓛 ≤ 2 * repeats ε + 1 :=
  events_repeated (events_ask ..)

variable (h : AnyIn S Λ Ω q Q v ε)
include h

private theorem sure_outputs :
    (repeated [39, 6, 6] ε (· ++ ·) (ask (S := genSig) ((anyQuery S Λ Ω q Q v).call (octIx I)))).Sure
    genTask.ans (AllIn · (anyQuery S Λ Ω q Q v).group) :=
  sure_union (genTask.sure_ask (q := GenQuery.call (octIx I) _) h.valid_anyQuery)

/-- Theorem 39.6: the output. -/
theorem sure_anyGens : (anyGens I S Λ Ω q Q v ε).Sure genTask.ans (AllIn · (OrthQ S Λ (endStr Ω) (q.getD 0 ⊥))) :=
  .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <|
    (sure_outputs I h).bind fun _ ha => .step (h.corner ha).1

/-- Theorem 39.6: the probability. -/
theorem prob_anyGens :
    (anyGens I S Λ Ω q Q v ε).prob genTask.laws (¬Generates · (OrthQ S Λ (endStr Ω) (q.getD 0 ⊥))) ≤ .ofReal ε := by
  have valid : genTask.Valid ((anyQuery S Λ Ω q Q v).call (octIx I)) := h.valid_anyQuery
  have generated := prob_union (line := [39, 6, 6]) (H := orthQ valid.pair _ valid.chain.isNil.mul_le)
    (fun _ _ => Task.ans_of_laws) (genTask.sure_ask valid) (genTask.prob_ask valid) h.eps.1
  exact (prob_mono fun l o => mt (h.corner (sure_outputs I h l (o.mono fun _ _ => Task.ans_of_laws))).2).trans generated

end

/-- Theorem 39.6: the circuit that is executed. -/
theorem asks_anyGens (I : Ix) {S : Matrix I.T I.T ℚ} {Λ Ω q Q v ε} :
    (anyGens I S Λ Ω q Q v ε).Asks ⊤ (· = (anyQuery S Λ Ω q Q v).call (octIx I)) :=
  .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <|
    .bind (asks_repeated (.ask rfl)) fun _ _ => .step

/-- A call of the circuit of Theorem 36.3 on a valid query. -/
private theorem feas_call {c : ℕ} {Γ : Ctx} {I : Γ.ι → Ix} {r : Γ.ι → ℕ} {x : ∀ i, GenQuery (r i) (I i).T}
    (hx : Poly Γ x) (valid : ∀ i, (x i).Valid) :
    Feas Γ (fun _ => genTask.small c) fun i => ask (S := genSig) ((x i).call (I i)) := Task.feas_ask hx valid

/-- Theorem 39.6: the steps between the circuits. -/
@[poly]
theorem feas_anyGens (c : ℕ) {Γ : Ctx} (I : Γ.ι → Ix) {S : ∀ i, Matrix (I i).T (I i).T ℚ} {Λ Ω q Q v ε} (hS : Poly Γ S)
    (hΛ : Poly Γ Λ) (hΩ : Poly Γ Ω) (hq : Poly Γ q) (hQ : Poly Γ Q) (hv : Poly Γ v) (hε : Poly Γ ε)
    (h : ∀ i, AnyIn (S i) (Λ i) (Ω i) (q i) (Q i) (v i) (ε i)) :
    Feas Γ (fun _ => genTask.small c) fun i => anyGens (I i) (S i) (Λ i) (Ω i) (q i) (Q i) (v i) (ε i) := by
  have inverse := hS.matrix_inv
  refine .step_share (poly_natChain h hS inverse hΛ hΩ hq) fun chain => ?_
  refine .step_share (poly_hull hS hΛ hΛ hQ fun i => (h i).isHull.pair).weaken fun lattice => ?_
  refine .step_share (poly_natLists hS inverse hΩ).weaken⁺ fun operators => ?_
  refine .step_share (poly_natRing (fun _ => h _) hS.weaken⁺ hΛ.weaken⁺ hΩ.weaken⁺ lattice.weaken operators)
    fun ring => ?_
  refine .step_share (poly_anyQuery (fun _ => h _) hS.weaken⁺ hΛ.weaken⁺ hΩ.weaken⁺ lattice.weaken⁺ operators.weaken
    ring chain.weaken⁺ hv.weaken⁺) fun call => ?_
  exact .bind (feas_union hε.weaken⁺ (feas_call call fun _ => (h _).valid_anyQuery))
    (.step _ (Poly.var.list_map (poly_corner hS.enum_of_matrix.weaken⁺ .var)))

end QL.Eight
