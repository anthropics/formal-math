/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Adjoint.Decomposition.Readout
public import QL.P01.Pair.Prepare.State
public import QL.P01.Adjoint.Chains.Query
import QL.P01.Pair.Prepare.Estimates
public import QL.P01.Adjoint.Chains.Series
import QL.P01.Adjoint.Chains.Params
import QL.Num.Logs.Basic

/-! # The circuit for the generators of `O(L; 𝔮)` (Theorem 36.3) -/

public section

/-! ## Numbers of bits of multiples of vectors and lattices -/

namespace QL

open Module
open scoped Pointwise

variable {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V]

private theorem map_rowSpan {n d : ℕ} (T : Matrix (Fin n) (Fin (QCoord.dim V)) ℤ) :
    (rowSpan T).map (zDiv V d) = .span ℤ (Set.range fun i => zDiv V d (T i)) := by
  rw [rowSpan, Submodule.map_span, ← Set.range_comp]; rfl

/-- The canonical basis, from a Hermite form of the numerators over any common denominator. -/
private theorem ofFn_zBasis_of_map_eq {n d : ℕ} (hd : 0 < d) {T : Matrix (Fin n) (Fin (QCoord.dim V)) ℤ} (hT : IsHNF T)
    {X : Submodule ℤ V} (e : (rowSpan T).map (zDiv V d) = X) :
    List.ofFn (zBasis X) = List.ofFn fun i => zDiv V d (T i) := by
  have hX : X.FG := e ▸ (Submodule.FG.of_finite).map _
  obtain rfl : n = finrank ℤ X := by
    rw [← e]
    exact hT.finrank_rowSpan.symm.trans (Submodule.equivMapOfInjective _ (zDiv_injective hd) _).finrank_eq
  obtain ⟨k, hk⟩ : zDen X ∣ d := zDen_dvd hX (e ▸ by
    rintro _ ⟨z, -, rfl⟩ j
    exact ⟨z j, by simp [zDiv_apply, hd.ne']⟩)
  have k0 : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hd)
  have ez (z) : zDiv V d ((k : ℤ) • z) = zDiv V (zDen X) z := by
    rw [zDiv_apply, zDiv_apply, castVec_smul, smul_smul, hk]
    congr 2
    simp [mul_right_comm, k0.ne']
  have := ((hnfBasis_spec (finrank_zInt hX)).1.smul (Int.natCast_pos.2 k0)).eq_of_rowSpan_eq hT
    (Submodule.map_injective_of_injective (zDiv_injective hd) (by
      rw [map_rowSpan, e]
      exact (congrArg (fun f => Submodule.span ℤ (Set.range f)) (funext fun i => ez _)).trans
        (isBasis_zBasis hX).spannedLattice_eq))
  exact congrArg List.ofFn (funext fun i => (ez _).symm.trans (congrArg _ (congrFun this i)))

theorem ofFn_zBasis_smul {X : Submodule ℤ V} (hX : X.FG) {c : ℤ} (hc : 0 < c) :
    List.ofFn (zBasis (c • X)) = (List.ofFn (zBasis X)).map (c • ·) := by
  have e (i) : zDiv V (zDen X) ((c • hnfBasis _ (zInt (zDen X) X)) i) = c • zBasis X i := map_zsmul ..
  rw [List.map_ofFn, ofFn_zBasis_of_map_eq (zDen_pos hX) ((hnfBasis_spec (finrank_zInt hX)).1.smul hc) (X := c • X)]
  · exact congrArg _ (funext e)
  · rw [map_rowSpan, funext e, ← Set.smul_set_range, ← Submodule.smul_span, ← spannedLattice,
      (isBasis_zBasis hX).spannedLattice_eq]

variable {ι : Type} [Enumeration ι] [Enc ι]

theorem leafCount_smul_vec_le (c : ℚ) (x : ι → ℚ) : leafCount (c • x) ≤ leafCount x * (4 * leafCount c + 3 + 1) :=
  leafCount_fun_le_mul fun j => by
    have := leafCount_rat_mul_lt c (x j)
    have : 0 < leafCount (x j) := BinaryTree.size_pos _
    have : 0 < leafCount c := BinaryTree.size_pos _
    change leafCount (c * x j) ≤ _
    rcases max_cases (leafCount c) (leafCount (x j)) with h | h <;> nlinarith

/-- The basis of `X` is half that of `2 X`. -/
theorem leafCount_le_two_smul {X : Submodule ℤ (Matrix ι ι ℚ)} (hX : X.FG) :
    leafCount X ≤ leafCount ((2 : ℤ) • X) * (4 * leafCount (2⁻¹ : ℚ) + 3 + 1) := by
  change leafCount (0 : Matrix ι ι ℚ) + leafCount (List.ofFn (zBasis X)) ≤
    (leafCount (0 : Matrix ι ι ℚ) + leafCount (List.ofFn (zBasis ((2 : ℤ) • X)))) * _
  rw [ofFn_zBasis_smul hX two_pos, leafCount_list, leafCount_list, List.map_map, add_mul, add_mul,
    ← List.sum_map_mul_right]
  refine add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (add_le_add (List.sum_le_sum fun x _ => ?_) (by omega))
  refine leafCount_fun_le_mul (f := (2 : ℤ) • x) (g := x) fun j => ?_
  have half : (2⁻¹ : ℚ) • ((2 : ℤ) • x) j = x j := funext fun k => by simp
  exact half ▸ leafCount_smul_vec_le 2⁻¹ (((2 : ℤ) • x) j)

theorem Pair.leafCount_endStr_le [Fintype ι] [DecidableEq ι] (Ω : List (List (Matrix ι ι ℚ))) :
    leafCount (Pair.endStr Ω) ≤ leafCount Ω := by
  rw [Pair.endStr, leafCount_list, leafCount_list, List.map_map]
  refine Nat.add_le_add_right (List.sum_le_sum fun l _ => ?_) _
  exact ((leafCount_elems _).symm.trans (leafCount_perm (Multiset.coe_eq_coe.1 (coe_elems l.toFinset)))).trans_le
    (leafCount_le_of_sublist l.dedup_sublist)

end QL

/-! ## The circuit for the generators of `O(L; 𝔮)` (Theorem 36.3) -/

namespace QL.Pair

open Adjoint
open Sieve (permRep)
open F2 (V)
open scoped Pointwise

/-- PAPER. Table 36.1, the row of `s²`: the square of the width `s = a R₁` in Theorem 34.3. -/
theorem aSq_mul (r : ℕ) (R₁sq Rsq : ℚ) : aSq r Rsq * R₁sq = sSq r R₁sq Rsq := rfl

/-- PAPER. Table 36.1, the row of `s_*²`: the square of the radius in Theorem 34.3. -/
theorem radius_sSq_sq (r : ℕ) {R₁sq : ℚ} (h : 0 ≤ R₁sq) (Rsq : ℚ) :
    radius r (dd r Rsq) (sSq r R₁sq Rsq) ^ 2 = sStarSq r R₁sq Rsq := by
  rw [radius, Real.sq_sqrt (by unfold sSq; positivity), sStarSq]
  push_cast
  ring

namespace GenQuery

variable {r β : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] (q : GenQuery r ι)

/-- `Γ(𝔮₀)` -/
abbrev Γ : Type := Gam q.L q.M (q.term 0)

/-- The basis `(x_t)` of `𝔯`. -/
@[expose] noncomputable def x : Fin q.D → Matrix ι ι ℚ := adaptedBasis q.D q.ring (q.term 0)

/-- The numbers `ε_t`. -/
@[expose] noncomputable def ε : Fin q.D → ℕ := adaptedEps q.D q.ring (q.term 0)

/-- The maps of the series associated with the chain. -/
@[expose]
noncomputable def φ (j : ℕ) : V (gens q.D q.μ j) → q.Γ := chainPhi q.L q.M (q.term 0) q.x (chainGens q.D q.term) q.μ j

/-- Part 2 of the circuit, for the list of the matrices `X` with `γ = 1 + X̄`. -/
@[expose] noncomputable def partTwo (l : List (Matrix ι ι ℚ)) : List (Matrix ι ι ℚ) :=
  isometries q.S q.toInput.e q.toInput.e' q.L (Pair.endStr q.Ω) (q.term 0) l

/-- The properties of Theorem 36.3, and the output has at most `μ_Σ` entries. -/
structure ReturnsFew (K : PMF (List (Matrix ι ι ℚ))) : Prop extends q.Returns K where
  length : ∀ l ∈ K.support, l.length ≤ muSum q.D q.μ q.Rsq

/-- The input of `Prep`, and what the circuit holds of the bases. -/
noncomputable abbrev bases : Input ι r × Bases ι r := (q.toInput, q.toInput.held)

/-- The vectors `c_i`, `ỹ_i`, `y_i` for strings that refer to the basis `(x_t)`. -/
@[expose] noncomputable def vectors {D n : ℕ} (x : Fin D → Matrix ι ι ℚ) (ε : Fin D → ℕ) (l : List (V n)) :
    List (Fin r → Image ι) :=
  l.map fun a => vectorsOf q.S q.toInput.e q.toInput.e' (ofBits (kap q.Rsq) x ε a)

/-- The maps `h` with `h e_i = y_i`. -/
@[expose] noncomputable def maps (l : List (Fin r → Image ι)) : List (Matrix ι ι ℚ) :=
  l.map fun s => mapOf (coordMap q.S q.toInput.e) fun i => (s i).2

variable {q}

namespace Valid

variable (h : q.Valid)
include h

omit [Enumeration ι] in
theorem setup : Setup q.S q.L q.N (Pair.endStr q.Ω) (q.term 0) (kap q.Rsq) :=
  h.chain.setup h.pair (le_trans (by norm_num) seven_le_kap)

omit [Enumeration ι] in
theorem adaptable : Adaptable q.D q.ring (q.term 0) :=
  ⟨h.pair.fg_rr, h.rank, h.chain.le, h.chain.two_smul_le (Nat.zero_le _)⟩

theorem adapted : Adapted q.ring (q.term 0) q.x q.ε := h.adaptable.adapted

omit [Enumeration ι] in
theorem n_eq : q.n = kap q.Rsq * q.D - dimTwo q.ring (q.term 0) := by rw [h.dimTwo_eq, n]

theorem isGens : IsGens q.term q.μ (chainGens q.D q.term) :=
  h.chain.isGens h.pair h.rank (fun m hm => (h.params.mem m hm).1) h.dim

theorem series : Stab.IsSeries (Adjoint.len q.μ q.Rsq) (gens q.D q.μ)
    (chainLayer q.L q.N (Pair.endStr q.Ω) (kap q.Rsq) q.term q.μ.length) q.φ ∧ (q.μ.length = 0 → Stab.CentralSeries
      (Adjoint.len q.μ q.Rsq) (chainLayer q.L q.N (Pair.endStr q.Ω) (kap q.Rsq) q.term q.μ.length)) :=
  h.chain.isSeries h.pair h.setup.two_le h.adapted h.isGens

/-- The strings that represent the elements of `Γ(𝔮₀)`. -/
@[expose] noncomputable def code : q.Γ ≃ V q.n := h.setup.code h.adapted h.n_eq

theorem code_φ (j : ℕ) (z : V (gens q.D q.μ j)) : h.code (q.φ j z) =
    toBits (kap q.Rsq) q.x q.ε q.n (chainSum q.x (chainGens q.D q.term) q.μ.length j z) :=
  h.setup.code_of _ _ (h.chain.extChain_le _ (h.chain.chainSum_mem h.adapted h.isGens j z))

/-- `H`, the image of `O(L; 𝔮₀)`. -/
noncomputable abbrev H : Subgroup q.Γ := h.setup.barHom.range

section
omit [Enumeration ι]

omit h in
/-- PAPER. After Table 36.1, first sentence: the case (General) if `j₀ ≥ 1`, the case (Central) if `j₀ = 0`. -/
theorem case (h : q.Valid) : Stab.Case (q.μ.length = 0) (if q.μ.length = 0 then 1 else dd r q.Rsq)
    (Adjoint.len q.μ q.Rsq) (chainLayer q.L q.N (Pair.endStr q.Ω) (kap q.Rsq) q.term q.μ.length) := by
  let : Enumeration ι := .ofEquiv _ (Fintype.equivFin ι).symm
  have := nine_le_dd h.params.one_le_r h.params.one_le_R
  exact ⟨by split <;> omega, fun e => h.series.2 (of_decide_eq_true e), fun e => ite_eq_left (of_decide_eq_true e)⟩

theorem allIn_partTwo (l : List (Matrix ι ι ℚ)) : AllIn (q.partTwo l) q.group :=
  have := h.pair.latL; allIn_isometries h.pair.posDef l

omit h [DecidableEq ι] in
/-- Proof of 36.3, first sentence: `M^♯ = 2^(-κ) N^♯`. -/
private theorem mem_sharp_M {y} : y ∈ sharp q.S q.M ↔ ∃ z ∈ sharp q.S q.N, (2 ^ kap q.Rsq : ℚ)⁻¹ • z = y := by
  have e (y x) : Matrix.bilin q.S y ((2 : ℤ) ^ kap q.Rsq • x) = Matrix.bilin q.S ((2 ^ kap q.Rsq : ℚ) • y) x := by
    simp [← Int.cast_smul_eq_zsmul ℚ, map_smul]
  refine ⟨fun hy => ⟨(2 ^ kap q.Rsq : ℚ) • y, mem_sharp.2 fun x hx => e y x ▸ mem_sharp.1 hy _ ⟨x, hx, rfl⟩,
    inv_smul_smul₀ (by positivity) y⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  refine mem_sharp.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_sharp.1 hz x hx).imp fun n hn => (e _ x).trans (by rwa [smul_inv_smul₀ (by positivity)])

theorem ok : q.toInput.Ok q.R₁sq ((√(q.Rsq / q.R₁sq) / 2 ^ kap q.Rsq) ^ 2) := by
  have hR : (0 : ℝ) ≤ q.Rsq / q.R₁sq := by
    have := h.params.R₁_pos
    have := zero_le_one.trans h.params.one_le_R
    positivity
  refine
    { posDef := h.pair.posDef
      latL := h.pair.latL
      latM := h.setup.latM
      le := h.setup.level_le
      valid := h.endStr
      frame := h.frame
      frame' :=
        { card := h.frame.card
          mem i := mem_sharp_M.2 ⟨_, h.frame'.mem i, rfl⟩
          indep := h.frame'.indep.units_smul fun _ => .mk0 (2 ^ kap q.Rsq : ℚ)⁻¹ (by positivity)
          short i := ?_ }
      basis := h.basis
      basis' := ⟨h.basis'.indep.units_smul fun _ => .mk0 (2 ^ kap q.Rsq : ℚ) (by positivity), ?_⟩ }
  · have := h.frame'.short i
    simp only [toInput, LinearMap.BilinForm.gramSchmidt_smul, div_pow, Real.sq_sqrt hR, quad_smul_vec]
    push_cast
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  · simp only [toInput, M, ← h.basis'.spannedLattice_eq, Submodule.smul_span, ← Set.range_smul,
      ← Int.cast_smul_eq_zsmul ℚ]
    simp

/-- `R₁ R₂ = R` -/
private theorem radius_eq : √(q.R₁sq : ℝ) * √(q.Rsq / q.R₁sq) = √q.Rsq := by
  have : (0 : ℝ) < q.R₁sq := mod_cast h.params.R₁_pos
  rw [← Real.sqrt_mul this.le, mul_div_cancel₀ _ this.ne']

/-- Step 2 of the proof: part 2 turns generators of `H` into generators of `O(L; 𝔮₀)`, as
`‖ẽ_i‖ ‖ẽ'_l‖ ≤ 2^(-κ) R < 1/2`. -/
private theorem generates_partTwo {l : List (Matrix ι ι ℚ)} (hl : ∀ X ∈ l, X ∈ q.term 0)
    (gen : Subgroup.closure {g | g ∈ l.map (Gam.of q.L q.M (q.term 0))} = h.H) : Generates (q.partTwo l) q.group := by
  refine h.setup.generates_isometries h.ok.isBasis_e h.ok.isBasis_e' (fun i j => ?_) hl gen
  have := h.ok.latM
  have short := h.ok.isShortBasis_e.frame.short i
  have short' := h.ok.isShortBasis_e'.frame.short j
  have nonneg : (0 : ℝ) ≤ q.R₁sq := mod_cast h.params.R₁_pos.le
  have product_le := mul_le_mul short short' (mod_cast Matrix.PosSemidef.quad_nonneg h.ok.posDef.posSemidef _) nonneg
  have lt_half : √(q.R₁sq : ℝ) * (√(q.Rsq / q.R₁sq) / 2 ^ kap q.Rsq) < 1 / 2 :=
    calc _ = √(q.Rsq : ℝ) / 2 ^ kap q.Rsq := by rw [← mul_div_assoc, h.radius_eq]
      _ < 2 ^ (kap q.Rsq - 1) / 2 ^ kap q.Rsq := by gcongr; exact h.params.valid.lt_two_pow
      _ = 1 / 2 := by logs [seven_le_kap (Rsq := q.Rsq)]
  have sq_lt := pow_lt_pow_left₀ lt_half (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt nonneg] at sq_lt
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  exact product_le.trans_lt (by linarith)

/-- Part 2 turns generators of `H`, given as strings for a basis `(x_t)` of `𝔯`, into generators of `O(L; 𝔮₀)`. -/
theorem returns {𝔮} (e : 𝔮 = q.term 0) (setup : Setup q.S q.L q.N (Pair.endStr q.Ω) 𝔮 (kap q.Rsq)) {D n len : ℕ}
    {x : Fin D → Matrix ι ι ℚ} {ε : Fin D → ℕ} (adapted : Adapted q.ring 𝔮 x ε)
    (hn : n = kap q.Rsq * D - dimTwo q.ring 𝔮)
    {K : PMF (List (V n))} {err : ℝ} (found : Stab.FindsGenerators (setup.code adapted hn) K setup.barHom.range len err)
    (small : err < 1 / 4) (few : len ≤ muSum q.D q.μ q.Rsq) :
    q.ReturnsFew (K.map fun l => q.partTwo (l.map (ofBits (kap q.Rsq) x ε))) := by
  subst e
  refine ⟨⟨fun _ hl => ?_, ?_⟩, fun _ hl => ?_⟩
  · obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
    exact h.allIn_partTwo _
  swap
  · obtain ⟨l, mem, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
    exact (List.length_filter_le ..).trans (by simpa [candidates] using (found.length l mem).trans few)
  rw [PMF.pr_map]
  refine le_trans (by linarith) (found.pr.trans (PMF.pr_mono _ fun l hl => h.generates_partTwo (fun X hX => ?_) ?_))
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hX
    exact adapted.ofBits_mem b
  · refine (congrArg Subgroup.closure (Set.ext fun g => ?_)).trans hl.2
    simp [← setup.code_symm adapted hn, Equiv.symm_apply_eq]

end

variable [Enc ι] (hβ : q.Bits β)
include hβ

/-- Step 1 of the proof: `a²` has `poly(β)` bits. -/
private theorem leafCount_aSq : leafCount (aSq r q.Rsq : ℚ) ≤ prepBits β q.Rsq := by
  have bits := leafCount_rat_le_of_le (q := aSq r q.Rsq) (j := 0) (k := aSq r q.Rsq) (by simp)
    (by rw [Nat.abs_cast]; exact_mod_cast Nat.lt_two_pow_self.le)
  have width := aSq_le h.params.one_le_r h.params.one_le_R
  have digits := lam_le_add_kap (r := r) h.params.one_le_R
  have rank := hβ.r_le
  have level : 7 ≤ kap q.Rsq := seven_le_kap
  unfold prepBits
  nlinarith

omit h in
/-- Step 1 of the proof: the input of `Prep` has `poly(β)` bits; the factors `2^κ` and `2^(-κ)` have `O(κ)` bits. -/
private theorem leafCount_toInput : leafCount q.toInput ≤ prepBits β q.Rsq := by
  have level : 7 ≤ kap q.Rsq := seven_le_kap
  have power := leafCount_rat_le_of_le (q := 2 ^ kap q.Rsq) (j := 0) (k := kap q.Rsq) (by simp [Rat.den_pow]) (by simp)
  have inverse := leafCount_rat_le_of_le (q := (2 ^ kap q.Rsq)⁻¹) (j := kap q.Rsq) (k := 0) (by simp)
    (by rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two))
  have data : leafCount q.S + (leafCount q.b + (leafCount q.b' + (leafCount q.Ω + (leafCount q.v + leafCount q.v')))) ≤
      β := hβ.data
  have basis : leafCount q.toInput.b' ≤ β * (22 * kap q.Rsq) :=
    (leafCount_fun_le_mul fun i => leafCount_smul_vec_le _ (q.b' i)).trans (Nat.mul_le_mul (by omega) (by omega))
  have frame : leafCount q.toInput.v' ≤ β * (22 * kap q.Rsq) :=
    (leafCount_fun_le_mul fun i => leafCount_smul_vec_le _ (q.v' i)).trans (Nat.mul_le_mul (by omega) (by omega))
  have operators := leafCount_endStr_le q.Ω
  change leafCount q.S + (leafCount q.b + (leafCount q.toInput.b' + (leafCount (Pair.endStr q.Ω) +
    (leafCount q.v + leafCount q.toInput.v')))) ≤ _
  unfold prepBits
  nlinarith

/-- By Lemma 36.2 (a), Theorem 34.3 applies, with `ε₁/2` in place of `ε`; this number is a parameter of the circuit. -/
theorem copyInput : CopyInput q.toInput (√(q.Rsq / q.R₁sq) / 2 ^ kap q.Rsq) (prepBits β q.Rsq) (dd r q.Rsq) (nu r q.Rsq)
    (aSq r q.Rsq) q.R₁sq (eps₁ r q.Rsq / 2) := by
  have hr := h.params.one_le_r
  have hR := h.params.one_le_R
  have level : 7 ≤ kap q.Rsq := seven_le_kap
  have R₂_pos : 0 < √(q.Rsq / q.R₁sq : ℝ) := by have := h.params.R₁_pos; positivity
  have a_pos : (0 : ℚ) < aSq r q.Rsq :=
    Nat.cast_pos.2 (Nat.clog_pos (by norm_num) (by nlinarith [Nat.one_le_pow 2 r hr]))
  exact ⟨⟨h.ok, hr, by positivity, nine_le_dd hr hR, a_pos, h.params.valid.modulus _ R₂_pos h.radius_eq.le,
      mod_cast h.params.valid.width, mod_cast h.params.valid.number⟩,
    half_pos (eps₁_pos hr hR), by linarith [eps₁_le hr hR], leafCount_toInput hβ,
    hβ.R₁sq.trans (by unfold prepBits; nlinarith), h.leafCount_aSq hβ⟩

/-- The representation `U`, restricted to `Γ(𝔮)`, on the register of `Prep`. -/
@[expose] noncomputable def rep (𝔮 : Submodule ℤ (Matrix ι ι ℚ)) :
    Sieve.Representation (Gam q.L q.M 𝔮) (h.copyInput hβ).Reg :=
  ((permRep (q.toInput.V ≃ₗ[ℤ] q.toInput.V) (h.copyInput hβ).good.Store).beside _).comp (Gam.toAut q.L q.M 𝔮)

/-- `Prep |0⟩` is within `ε₁` of a state that hides `H`, by 35.3 (c); `near` is the conclusion of Theorem 34.3. -/
theorem within {𝔮} (setup : Setup q.S q.L q.N (Pair.endStr q.Ω) 𝔮 (kap q.Rsq))
    (near : ∃ c : ℂ, ‖c‖ = 1 ∧ Crypto.Quantum.knorm ((h.copyInput hβ).state - c • (h.copyInput hβ).ideal) ≤
      √(8 * r * nu r q.Rsq * Real.exp (-dd r q.Rsq)) + (eps₁ r q.Rsq / 2 : ℚ)) :
    Stab.Within (h.rep hβ 𝔮) setup.barHom.range (eps₁ r q.Rsq) (h.copyInput hβ).state := by
  obtain ⟨c, hc, le⟩ := near
  let : MulAction (Cls q.L q.M ≃ₗ[ℤ] Cls q.L q.M) (h.copyInput hβ).good.Store :=
    inferInstanceAs (MulAction (q.toInput.V ≃ₗ[ℤ] q.toInput.V) _)
  obtain ⟨-, -, class_state_hides⟩ := setup.embedding
  refine ⟨(h.copyInput hβ).nsq_state, _, ((class_state_hides (h.copyInput hβ).toData.classData
    (h.copyInput hβ).good.stores_store).beside (Ket.nsq_ket _)).smul hc, le.trans ?_⟩
  push_cast
  linarith [h.params.valid.error_le]

omit [Enumeration ι] [Enc ι] hβ in
/-- Step 1 of the proof: `2^(-4) + 𝖲 ε₁ + 𝖲 2^((1-d)/2) ≤ 2^(-4) + 2^(-4) + 2^(-6) < 1/4`. -/
theorem error_lt : 1 / 16 + q.sz * (eps₁ r q.Rsq +
    Stab.stepError (q.μ.length = 0) (if q.μ.length = 0 then 1 else dd r q.Rsq)) < (1 / 4 : ℝ) := by
  have sz_le : q.sz ≤ szMax r q.Rsq := h.params.valid.sz_le
  have pos := szMax_pos h.params.one_le_r h.params.one_le_R
  have prep : (q.sz : ℝ) * eps₁ r q.Rsq ≤ 1 / 2 ^ 4 :=
    calc _ = q.sz / (16 * szMax r q.Rsq : ℝ) := by simp [eps₁, div_eq_mul_inv]
      _ ≤ szMax r q.Rsq / (16 * szMax r q.Rsq : ℝ) := by grw [sz_le]
      _ = _ := by logs
  have step : (q.sz : ℝ) * Stab.stepError (q.μ.length = 0) (if q.μ.length = 0 then 1 else dd r q.Rsq) ≤
      1 / 2 ^ 6 := by
    by_cases e : q.μ.length = 0 <;>
      simp only [Stab.stepError, e, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    · norm_num
    · calc _ ≤ (szMax r q.Rsq : ℝ) * 2 ^ ((1 - dd r q.Rsq : ℝ) / 2) := by grw [sz_le]
        _ ≤ 2 ^ (dd r q.Rsq / 2 : ℝ) / 2 ^ 7 * 2 ^ ((1 - dd r q.Rsq : ℝ) / 2) := by logs [h.params.valid.szMax_le]
        _ ≤ _ := by logs
  have : (1 / 2 ^ 4 + 1 / 2 ^ 4 + 1 / 2 ^ 6 : ℝ) < 1 / 4 := by norm_num
  linarith

end Valid

end GenQuery

end QL.Pair
