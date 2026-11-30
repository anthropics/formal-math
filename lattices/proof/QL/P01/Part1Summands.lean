/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.LongCircuits.Summands
public import QLStatement.P01.Circuits.PartOne
import QL.P01.LongCircuits.Bridge
import QL.P01.Oracle.GivenSolver
import QL.Data.Sizes.Rules
import QL.P01.Sieve.Group.Params
import QL.Quantum.Staged.Long.CTrial
import QL.P01.DecoderCircuit.Poly
import QL.P01.Decoder.Output
import QL.Quantum.Staged.Long.Held
import QL.Num.Logs.Basic

/-! # Unimodular summands (Section 5) and rotations of `ℤ^m` (proof of Theorem 1.1)

The parameters of Table 5.1, the circuit of Corollary 5.3, and the orthonormal basis that is read off a list of `m`
summands of rank one. -/

public section

namespace QL

open Matrix Real Sieve F2

/-! ## The parameters -/

/-- PAPER. Table 5.1: `λ`, `d`, `κ`, `w`, `μ` and `N`. The numbers `s²`, `s_*²` and `ν` are formed from `d` in
`Sieve.prepCircuit`. -/
theorem Part1.parameters {r : ℕ} {R : ℚ} (hr : 1 ≤ r) (hR : 2 ≤ R) :
    let lam := parLam r R; let d := parD r R; let κ := parKappa r R
    let w : ℕ := r ^ 2 + 1; let μ := outcomes r κ
    lam = ⌈logb 2 (4 * r * R)⌉ ∧ d = 16 * lam ^ 2 ∧ IsLeast {k : ℤ | 2 * d * R ≤ 2 ^ k} κ ∧
      μ = r ^ 2 + ⌈logb 2 (16 * κ * (r + 1))⌉ ∧ parN r R = 2 * μ * (w : ℚ) ^ ((κ : ℤ) - 2) := by
  have two_le := two_le_parKappa hr hR
  have ceil {x : ℝ} (hx : 1 ≤ x) : (⌈logb 2 x⌉₊ : ℤ) = ⌈logb 2 x⌉ :=
    Int.natCast_ceil_eq_ceil (logb_nonneg one_lt_two hx)
  refine ⟨?_, rfl, ⟨by simpa using parKappa_le_iff.1 le_rfl, fun κ hκ => ?_⟩, ?_, ?_⟩
  · rw [parLam_eq hr hR, ceil (by logs)]
  · have three_le : (3 : ℚ) ≤ parLam r R := mod_cast three_le_parLam hr hR
    have one_le : (1 : ℚ) ≤ 2 * parD r R * R := by
      push_cast [parD]
      nlinarith
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ((one_le_zpow_iff_right₀ one_lt_two).1 (one_le.trans hκ))
    exact Int.ofNat_le.2 (parKappa_le_iff.2 (by simpa using hκ))
  · rw [outcomes_eq, ← ceil (by logs)]
    rfl
  · rw [parN, copies, sq, show (parKappa r R : ℤ) - 2 = (parKappa r R - 2 : ℕ) by omega, zpow_natCast]
    push_cast
    rfl

namespace Sieve

open F2

/-! ## Reduction of the error probability -/

theorem isFullList_iff {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {l} : IntLat.IsFullList G l ↔ UnitsAll G l :=
  .rfl

theorem unitsOk_iff {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {l} : UnitsOk G l ↔
    (l.Pairwise fun P Q => ∀ u ∈ P, ∀ v ∈ Q, (ratM G).bilin (ratV u) (ratV v) = 0) ∧
      ∀ P ∈ l, P ≠ ⊥ ∧ IntLat.IsUnimodularSummand G P := by
  simp only [bilin_map, eq_intCast, Int.cast_eq_zero]
  exact ⟨fun ok => ⟨ok.pairwise.imp fun le u hu v hv => le hv u hu, ok.mem⟩,
    fun ⟨orth, mem⟩ => ⟨mem, orth.imp fun zero v hv u hu => zero u hu v hv⟩⟩

/-- PAPER. Corollary 5.3, for every rule `pick` that selects a list with the largest number of members. `μ` is the
distribution of the output of the circuit of Theorem 5.2, with the properties that the theorem states
(`IntLat.UnitsCircuit`). -/
theorem cor_amplify {r : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} (hG : Matrix.PosDef G)
    {μ : PMF (List (Submodule ℤ (Fin r → ℤ)))}
    (every : ∀ l ∈ μ.support, (l.Pairwise fun P Q => ∀ u ∈ P, ∀ v ∈ Q, (ratM G).bilin (ratV u) (ratV v) = 0) ∧
      ∀ P ∈ l, P ≠ ⊥ ∧ IntLat.IsUnimodularSummand G P)
    (complete : 3 / 4 ≤ μ.prob {l | IntLat.IsFullList G l}) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {pick : (Fin ⌈1 / 2 * logb 2 (1 / ε)⌉₊ → List (Submodule ℤ (Fin r → ℤ))) → List (Submodule ℤ (Fin r → ℤ))}
    (mem : ∀ x, pick x ∈ Set.range x) (longest : ∀ x i, (x i).length ≤ (pick x).length) :
    1 - ε ≤ ((PMF.pi fun _ => μ).map pick).prob {l | IntLat.IsFullList G l} := by
  have enough := Decoder.quarter_pow_ceil_le hε.1
  simp only [isFullList_iff, ← unitsOk_iff] at every complete ⊢
  generalize ⌈1 / 2 * logb 2 (1 / ε)⌉₊ = n at *
  have summands : μ.prob {l | UnitsOk G l} = 1 := PMF.pr_eq_one every
  have cover : Set.univ.pi (fun _ : Fin n => {l | UnitsOk G l}) ⊆
      pick ⁻¹' {l | UnitsAll G l} ∪ {x | ∀ i, x i ∉ {l | UnitsAll G l}} := fun x hx => by
    refine or_iff_not_imp_right.2 fun some => ?_
    obtain ⟨i, hi⟩ : ∃ i, UnitsAll G (x i) := by simpa using some
    obtain ⟨j, hj⟩ := mem x
    exact UnitsOk.all_of_length_le hG (hj ▸ hx j trivial) (hx i trivial) hi (longest x i)
  have union := ((PMF.pi fun _ => μ).pr_mono cover).trans (PMF.pr_union_le ..)
  simp only [PMF.pr_pi_univ_pi, summands, Finset.prod_const, Finset.card_fin, one_pow] at union
  have missed := Decoder.pr_missed_le complete n
  rw [PMF.pr_map]
  linarith

section
variable {α : Type} {n : ℕ}

private theorem longest_mem_argmax (hn : 0 < n) (x : Fin n → List α) :
    longest x ∈ (List.ofFn x).argmax List.length := by
  obtain ⟨l, -, e, -⟩ := List.exists_argmax List.length (l := .ofFn x) (by simp [hn.ne'])
  simp [longest, e]

theorem longest_mem (hn : 0 < n) (x : Fin n → List α) : longest x ∈ Set.range x :=
  List.mem_ofFn.1 (List.argmax_mem (longest_mem_argmax hn x))

theorem length_le_longest (x : Fin n → List α) (i : Fin n) : (x i).length ≤ (longest x).length :=
  List.le_of_mem_argmax (List.mem_ofFn.2 ⟨i, rfl⟩) (longest_mem_argmax i.pos x)

end

section
variable {r : ℕ}

/-- The circuit of Corollary 5.3: the distribution of its output. `runs ε = ⌈½ lg (1/ε)⌉`. -/
@[expose] noncomputable def amplify (β : ℕ) (R ε : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) :
    PMF (List (Submodule ℤ (Fin r → ℤ))) :=
  (PMF.pi fun _ : Fin (Decoder.runs ε) => units β R G W).map longest

variable {β : ℕ} {R ε : ℚ} {G W : Matrix (Fin r) (Fin r) ℤ}

private theorem forall_mem_support_amplify {p : List (Submodule ℤ (Fin r → ℤ)) → Prop} (nil : p [])
    (all : ∀ l ∈ (units β R G W).support, p l) : ∀ l ∈ (amplify β R ε G W).support, p l := by
  rw [amplify, PMF.support_map]
  generalize Decoder.runs ε = n
  rintro _ ⟨x, hx, rfl⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · exact nil
  · obtain ⟨i, e⟩ := longest_mem hn x
    exact e ▸ all _ (PMF.mem_support_pi.1 hx i)

end

derive_poly longest

/-- The assertions of Corollary 5.3 on the circuit `amplifyTrial`. -/
structure AmplifySpec [Extra] : Prop where
  /-- The circuit is uniform, of size at most `N(r, R) poly(β)`. -/
  size : ∀ {Q : QCtx}, Q.Fine → ∀ {r β : Q.par.ι → ℕ} {R ε : Q.par.ι → ℚ}, PolyU Q.par r → PolyU Q.par β →
    Poly Q.par R → Poly Q.par ε → ∀ {G W : ∀ j, Matrix (Fin (r (Q.π j))) (Fin (r (Q.π j))) ℤ}, Poly Q.all G →
    Poly Q.all W → (∀ j, UnitsInput (β (Q.π j)) (R (Q.π j)) (G j) (W j)) →
    CTrial Q (fun i => parN (r i) (R i)) (fun i => parN (r i) (R i))
      fun j => amplifyTrial (β (Q.π j)) (R (Q.π j)) (ε (Q.π j)) (G j) (W j)
  law : ∀ {r β R ε} {G W : Matrix (Fin r) (Fin r) ℤ}, UnitsInput β R G W →
    (amplifyTrial β R ε G W).HasLaw (amplify β R ε G W)
  sorted : ∀ {r β R ε} {G W : Matrix (Fin r) (Fin r) ℤ}, UnitsInput β R G W →
    ∀ l ∈ (amplify β R ε G W).support, IntLat.IsSorted l
  summands : ∀ {r β R ε} {G W : Matrix (Fin r) (Fin r) ℤ}, UnitsInput β R G W →
    ∀ l ∈ (amplify β R ε G W).support, UnitsOk G l
  complete : ∀ {r β R} {ε : ℚ} {G W : Matrix (Fin r) (Fin r) ℤ}, UnitsInput β R G W → 0 < ε → ε < 1 →
    1 - (ε : ℝ) ≤ (amplify β R ε G W).prob {l | UnitsAll G l}

/-- Corollary 5.3 for the circuit that selects the first of the longest lists. -/
theorem amplify_spec [Extra] [Extra.Had] : AmplifySpec where
  size {Q} hQ {r β R ε} hr hβ hR hε {G W} hG hW h := by
    have runs := Poly.un_runs hε
    have executions := CTrial.each (N := fun i => parN (r i) (R i))
      (R := fun j _ => unitsTrial (β (Q.π j)) (R (Q.π j)) (G j) (W j)) hQ (.parN hr hR) runs
      (units_spec.size hQ hr hβ hR hG hW h).weakenPar
    exact (executions.absorb runs.bd fun _ => le_rfl).compute (longest.poly Poly.var)
  law h := ((Trial.HasLaw.each fun _ => units_spec.law h).map _).shown _
  sorted h := forall_mem_support_amplify (fun _ _ => .nil) (units_spec.sorted h)
  summands h := forall_mem_support_amplify ⟨nofun, .nil⟩ (units_spec.summands h)
  complete {r β R ε G W} h h0 h1 := by
    have pos : (0 : ℝ) < ε := mod_cast h0
    have lt_one : (ε : ℝ) < 1 := mod_cast h1
    have runs_pos : 0 < ⌈1 / 2 * logb 2 (1 / ε)⌉₊ :=
      Nat.ceil_pos.2 (mul_pos one_half_pos (logb_pos one_lt_two (one_lt_one_div pos lt_one)))
    rw [amplify, Decoder.runs_eq_ceil h0]
    simpa only [isFullList_iff] using cor_amplify h.form (fun l hl => unitsOk_iff.1 (units_spec.summands h l hl))
      (by simpa only [isFullList_iff] using units_spec.complete h) ⟨pos, lt_one⟩ (longest_mem runs_pos)
      length_le_longest

@[instance_reducible] noncomputable instance instSigEncUnitsSig : InterfaceCode unitsSig :=
  ⟨enc, fun _ => inferInstance⟩

namespace UnitsQuery

attribute [fields] instEncUnitsQuery

/-- The hypotheses. -/
structure Valid (q : UnitsQuery) : Prop where
  pos : 1 ≤ q.r
  form : Matrix.PosDef q.G
  two_le : 2 ≤ q.R
  short : IsShortDual q.G q.W q.R
  eps_pos : 0 < q.ε
  eps_lt : q.ε < 1

/-- The distribution of the output; `β` is the bit length of the input. -/
@[expose] noncomputable def law (q : UnitsQuery) : PMF (List (Submodule ℤ (Fin q.r → ℤ))) :=
  amplify (leafCount q) q.R q.ε q.G q.W

theorem Valid.unitsInput {q : UnitsQuery} (h : q.Valid) : UnitsInput (leafCount q) q.R q.G q.W where
  one_le := h.pos
  le := by size
  two_le := h.two_le
  leafCount_R := by size
  leafCount_input := by size
  form := h.form
  short := h.short

theorem Valid.unitsOk {q : UnitsQuery} (h : q.Valid) : ∀ l ∈ q.law.support, UnitsOk q.G l :=
  amplify_spec.summands h.unitsInput

theorem Valid.le_pr {q : UnitsQuery} (h : q.Valid) : 1 - (q.ε : ℝ) ≤ q.law.prob {l | UnitsAll q.G l} :=
  amplify_spec.complete h.unitsInput h.eps_pos h.eps_lt

end UnitsQuery

/-- What Theorem 1.4 (d) says of the circuit of Corollary 5.3 with `R = 144 m²`. -/
structure SummandsSpec {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ) : Prop where
  valid : (summandsQuery G X ε).Valid
  sure : ∀ l ∈ (summandsQuery G X ε).law.support, UnitsOk G l
  complete : 1 - (ε : ℝ) ≤ (summandsQuery G X ε).law.prob {l | UnitsAll G l}

/-- Theorem 1.4 (d), for the circuit. -/
theorem summands_spec {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} {ε : ℚ} (hm : 1 ≤ m) (hG : Matrix.PosDef G)
    (hX : IsShortDual G X ((12 * m) ^ 2)) (pos : 0 < ε) (lt : ε < 1) : SummandsSpec G X ε :=
  have one_le : (1 : ℚ) ≤ m ^ 2 := one_le_pow₀ (mod_cast hm)
  have valid : (summandsQuery G X ε).Valid := ⟨hm, hG, (by linarith : (2 : ℚ) ≤ 144 * m ^ 2),
    ((by ring : ((12 * m) ^ 2 : ℚ) = 144 * m ^ 2) ▸ hX : IsShortDual G X (144 * m ^ 2)), pos, lt⟩
  ⟨valid, valid.unitsOk, valid.le_pr⟩

/-! ## Complete lists -/

section
variable {ι : Type} [Fintype ι] {G : Matrix ι ι ℤ} {l : List (Submodule ℤ (ι → ℤ))} (hG : Matrix.PosDef G)
include hG

theorem UnitsOk.nodup (h : UnitsOk G l) : l.Nodup := by
  refine h.pairwise.imp_of_mem fun {P Q} hP _ orth same => (h.mem P hP).1 (eq_bot_iff.2 fun y hy => ?_)
  by_contra ne
  exact (hG.quad_pos ne).ne' (orth (same ▸ hy) y hy)

/-- There is a list of all indecomposable unimodular summands. -/
theorem exists_unitsAll : ∃ l, UnitsOk G l ∧ UnitsAll G l := by
  classical
  have hB := signs_boolean hG
  obtain ⟨ps, nodup, mem⟩ : ∃ ps : List (Matrix ι ι ℤ), ps.Nodup ∧ ∀ p, p ∈ ps ↔ p ∈ atoms G :=
    ⟨hB.finite_atoms.toFinset.toList, Finset.nodup_toList _, by simp⟩
  have nonzero (p) (hp : p ∈ ps) : p ∈ BB G ∧ p ≠ 0 := ((mem p).1 hp).imp_right And.left
  have orth : ps.Pairwise fun p q => p * q = 0 :=
    nodup.imp_of_mem fun hp hq => hB.mul_eq_zero_of_atoms ((mem _).1 hp) ((mem _).1 hq)
  exact ⟨_, unitsOk_map_image hG nonzero orth, (unitsAll_iff hG fun p hp => (nonzero p hp).1).2 (Set.ext mem)⟩

/-- A list with as many members as the rank is complete. -/
theorem UnitsOk.all_of_card_le (h : UnitsOk G l) (le : Fintype.card ι ≤ l.length) : UnitsAll G l :=
  have ⟨_, ok, all⟩ := exists_unitsAll hG
  h.all_of_length_le hG ok all ((ok.length_le_card hG).trans le)

end

/-! ## Rotations of `ℤ^m` -/

variable {m : ℕ} {G U : Matrix (Fin m) (Fin m) ℤ} {l : List (Submodule ℤ (Fin m → ℤ))}

/-- `G` is the Gram matrix of a basis of a lattice isometric to `ℤ^m`. -/
@[expose] def IsRotation (G : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ B : Matrix (Fin m) (Fin m) ℤ, IsUnit B ∧ G = Bᵀ * B

theorem IsRotation.isForm (h : IsRotation G) : Matrix.PosDef G := by
  obtain ⟨B, hB, rfl⟩ := h
  have unit : IsUnit (ratM B).det := isUnit_det_map _ ((isUnit_iff_isUnit_det _).1 hB)
  have inj : Function.Injective (ratM B).mulVec := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 unit)
  refine .of_map (f := Int.castRingHom ℚ) Int.cast_strictMono ?_
  rw [Matrix.map_mul]
  simpa [transpose_map] using! PosDef.one.conjTranspose_mul_mul_same inj

/-- The columns of `B⁻¹` are an orthonormal basis. -/
theorem IsRotation.exists_orthonormal (h : IsRotation G) : ∃ U : Matrix (Fin m) (Fin m) ℤ, Uᵀ * G * U = 1 := by
  obtain ⟨B, hB, rfl⟩ := h
  refine ⟨B⁻¹, ?_⟩
  calc B⁻¹ᵀ * (Bᵀ * B) * B⁻¹ = (B * B⁻¹)ᵀ * (B * B⁻¹) := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hB), transpose_one, Matrix.one_mul]

theorem isUnit_of_orthonormal (h : Uᵀ * G * U = 1) : IsUnit U :=
  (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse h)

section
variable {ι : Type} [Fintype ι] {G U : Matrix ι ι ℤ}

private theorem gram_apply (B C : Matrix ι ι ℤ) (i j) : (B * G * Cᵀ) i j = G.bilin (B i) (C j) := by
  rw [Matrix.mul_assoc]
  rfl

variable [DecidableEq ι] (hG : Matrix.PosDef G) (h : Uᵀ * G * U = 1)
include hG h

private theorem unitsOk_lines : UnitsOk G (Finset.univ.toList.map fun i => .span ℤ {U.col i}) := by
  have pair_col (i j) : G.bilin (U.col i) (U.col j) = (1 : Matrix _ _ ℤ) i j :=
    (gram_apply Uᵀ Uᵀ i j).symm.trans (congrFun₂ h i j)
  refine ⟨List.forall_mem_map.2 fun i _ => ?_, List.pairwise_map.2 ((Finset.nodup_toList _).imp fun {i j} ne => ?_)⟩
  · obtain ⟨summand, ne_bot, -⟩ := span_unit hG ((pair_col i i).trans (one_apply_eq i))
    exact ⟨ne_bot, summand⟩
  · refine (Submodule.span_singleton_le_iff_mem ..).2 fun u hu => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    change G.bilin _ _ = 0
    rw [LinearMap.map_smul₂, pair_col, one_apply_ne ne, smul_zero]

private theorem unitsAll_lines : UnitsAll G (Finset.univ.toList.map fun i => .span ℤ {U.col i}) :=
  (unitsOk_lines hG h).all_of_card_le hG (by simp)

/-- Proof of Theorem 1.1: the lattice is unimodular. -/
theorem isUnimodular_of_orthonormal : IntLat.IsSelfDual G ⊤ :=
  (one_mem_BB_iff hG).1 ⟨by simp, by simp, (mem_nn hG).2 ⟨U * Uᵀ, by rw [Matrix.mul_assoc, mul_eq_one_comm.1 h]⟩⟩

/-- Proofs of Theorems 1.1 and 31.1: the indecomposable summands are the lattices `ℤ u`, `u` in an orthonormal basis. -/
theorem isSummand_and_isIndecomposable_iff {P : Submodule ℤ (ι → ℤ)} :
    G.bilin.IsSummand P ⊤ ∧ G.bilin.IsIndecomposable P ↔ ∃ i, .span ℤ {U.col i} = P := by
  have unimodular (hP : G.bilin.IsSummand P ⊤) : IntLat.IsUnimodularSummand G P :=
    ((isSummand_image_iff_le hG ((one_mem_BB_iff hG).2 (isUnimodular_of_orthonormal hG h))).1
      (by simpa [image] using hP)).1
  simpa using ((unitsAll_lines hG h P).trans (and_congr_left' ⟨And.left, unimodular⟩)).symm

end

/-- A generator `u` of a unimodular lattice of rank one has norm one, as `u / b(u, u)` lies in the dual lattice. -/
private theorem quad_eq_one (hG : Matrix.PosDef G) {u : Fin m → ℤ} (ne : u ≠ 0)
    (h : IntLat.IsSelfDual G (.span ℤ {u})) :
    quad G u = 1 := by
  have pos : 0 < quad G u := hG.quad_pos ne
  obtain ⟨_, mem, e⟩ := Pair.isUnimodular_ratL.1 h (((quad G u : ℤ) : ℚ)⁻¹ • ratV u)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, Submodule.mem_span_singleton_self u, rfl⟩)) fun v hv => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
      refine ⟨c, ?_⟩
      rw [LinearMap.map_smul₂, bilin_map, map_smul, bilin_self, smul_eq_mul, smul_eq_mul, map_mul, mul_comm]
      exact mul_inv_cancel_right₀ (Int.cast_ne_zero.2 pos.ne') _
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 mem
  have paired := congrArg ((ratM G).bilin (ratV u)) (show _ = ratV _ from e.symm)
  rw [map_smul, bilin_map, bilin_map, map_smul, bilin_self, eq_intCast, eq_intCast, smul_eq_mul, smul_eq_mul,
    inv_mul_cancel₀ (mod_cast pos.ne')] at paired
  exact Int.eq_one_of_mul_eq_one_left pos.le (mod_cast paired.symm)

private theorem pair_hnfBasis_self (hG : Matrix.PosDef G) {P : Submodule ℤ (Fin m → ℤ)}
    (hP : IntLat.IsUnimodularSummand G P)
    (rank : Module.finrank ℤ P = 1) : G.bilin (hnfBasis 1 P 0) (hnfBasis 1 P 0) = 1 := by
  obtain ⟨hnf, span_eq⟩ := hnfBasis_spec rank
  have line : .span ℤ {hnfBasis 1 P 0} = P :=
    (congrArg (Submodule.span ℤ) (Set.range_unique (f := (hnfBasis 1 P).row))).symm.trans span_eq
  exact quad_eq_one hG (hnf.linearIndependent.ne_zero 0) (line.symm ▸ hP.2)

theorem orthonormal_of_generators (hG : Matrix.PosDef G) (h : UnitsOk G l) (e : generators l = some U) :
    Uᵀ * G * U = 1 := by
  obtain ⟨⟨len, rank⟩, rfl⟩ : _ ∧ _ = U := by
    simpa only [generators, Option.ite_none_right_eq_some, Option.some_inj] using e
  have get (j : Fin m) : l.getD j ⊥ = l[j.1] := (List.getElem_eq_getD ⊥).symm
  have mem (j : Fin m) : hnfBasis 1 l[j.1] 0 ∈ l[j.1] :=
    (hnfBasis_spec (rank _ (List.getElem_mem _))).2.le (mem_spannedLattice_self _ 0)
  have orth (i j : Fin m) (lt : i < j) : G.bilin (hnfBasis 1 l[i.1] 0) (hnfBasis 1 l[j.1] 0) = 0 :=
    List.pairwise_iff_getElem.1 h.pairwise i j (by omega) (by omega) lt (mem j) _ (mem i)
  ext i j
  refine (gram_apply _ _ i j).trans ?_
  change G.bilin (hnfBasis 1 (l.getD i ⊥) 0) (hnfBasis 1 (l.getD j ⊥) 0) = _
  rw [get, get]
  rcases lt_trichotomy i j with lt | rfl | lt
  · rw [orth i j lt, one_apply_ne lt.ne]
  · rw [pair_hnfBasis_self hG (h.mem _ (List.getElem_mem _)).2 (rank _ (List.getElem_mem _)), one_apply_eq]
  · rw [hG.isSymm.bilin_comm, orth j i lt, one_apply_ne lt.ne']

theorem IsRotation.generators_ne_none (hG : IsRotation G) (h : UnitsOk G l) (all : UnitsAll G l) :
    generators l ≠ none := by
  obtain ⟨U, hU⟩ := hG.exists_orthonormal
  have lines_sub : (Finset.univ.toList.map fun i => Submodule.span ℤ {U.col i}) ⊆ l := fun P hP =>
    (all P).2 ((unitsAll_lines hG.isForm hU P).1 hP)
  have le : m ≤ l.length := by
    simpa using (((unitsOk_lines hG.isForm hU).nodup hG.isForm).subperm lines_sub).length_le
  have ge : l.length ≤ m := by simpa using h.length_le_card hG.isForm
  have rank (P) (hP : P ∈ l) : Module.finrank ℤ P = 1 := by
    obtain ⟨⟨summand, -⟩, indec⟩ := (all P).1 hP
    obtain ⟨i, rfl⟩ := (isSummand_and_isIndecomposable_iff hG.isForm hU).1 ⟨summand, indec⟩
    have ne : U.col i ≠ 0 := mt Submodule.span_singleton_eq_bot.2 indec.1
    rw [← (LinearEquiv.toSpanNonzeroSingleton ℤ _ _ ne).finrank_eq, Module.finrank_self]
  rw [generators, ite_eq_left ⟨ge.antisymm le, rank⟩]
  exact Option.some_ne_none _

end Sieve

/-! ## Polynomial time -/

@[poly] theorem Poly.generators {Γ : Ctx} {m : Γ.ι → ℕ} {l : ∀ i, List (Submodule ℤ (Fin (m i) → ℤ))} (hm : PolyU Γ m)
    (hl : Poly Γ l) : Poly Γ fun i => generators (l i) := by
  poly [Sieve.generators]

end QL
