/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartOne
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
import QL.P01.Part1.Lemmas
public import QL.P01.Sieve.Group.ClassState
import QL.P01.Pair.Unimodular
import QL.Papers.P01.Hermite

/-! # Paper 1: Propositions 2.1, 2.3 and Theorem 3.5 in their minimal forms -/

public section

namespace QL.P01

open Matrix Real Sieve

theorem proposition_2_1 : Proposition_2_1 := fun _ _ _ posDef isometry ⟨v, four⟩ =>
  Sieve.minkowski posDef isometry fun y => ⟨v *ᵥ y, by rw [four, smul_mulVec]⟩

variable {r ν k : ℕ} {G : Square r}

private theorem projections_eq (hG : Matrix.PosDef G) : projections G = BB G := by
  ext p
  simp only [projections, BB, Set.mem_ofPred_eq, mem_nn hG]

private theorem atoms_eq (hG : Matrix.PosDef G) : atoms G = Pair.atoms (BB G) := by
  rw [atoms, projections_eq hG]
  rfl

theorem hiddenSubgroup_iff (hG : G.PosDef) {g : Gamma G k} :
    g ∈ hiddenSubgroup G k ↔ g ∈ Gamma.signs G k := by
  simp only [hiddenSubgroup, projections_eq hG, Gamma.signs, Gamma.ofInt, Set.mem_ofPred_eq]

theorem proposition_2_3 : Proposition_2_3 := fun r G gram => by
  have hG := gram.posDef
  have signs := signsOf hG
  have multiple (h : Square r) (c : ℕ) : (∃ x : Square r, h - 1 = c • (x * G)) ↔ ∃ X ∈ nn G, h - 1 = c • X := by
    exact ⟨fun ⟨x, e⟩ => ⟨_, (mem_nn hG).2 ⟨x, rfl⟩, e⟩,
      fun ⟨_, mem, e⟩ => have ⟨x, same⟩ := (mem_nn hG).1 mem; ⟨x, same ▸ e⟩⟩
  simp only [multiple]
  rw [projections_eq hG, atoms_eq hG, toBilin'_eq_bilin]
  refine ⟨signs.four, signs.bijection, ⟨fun p hp p' hp' => ?_, signs.boolean.1, signs.boolean.2, signs.sum⟩,
    fun p hp v => ?_, ?_, fun p hp => ?_, fun u unit => signs.unit u ?_⟩
  · have ⟨comm, mul, sub, join⟩ := signs.closed p hp p' hp'
    exact ⟨comm, mul, sub, join, signs.product p hp p' hp'⟩
  · have same := Set.ext_iff.1 (signs.image p hp) (ratV v)
    rw [ratV_injective.mem_set_image] at same
    refine same.symm.trans ⟨fun ⟨y, hy, e⟩ => ?_, fun ⟨n, e⟩ => ⟨_, (range_ofDual hG).le ⟨n, rfl⟩, e⟩⟩
    obtain ⟨n, rfl⟩ := (range_ofDual hG).ge hy
    exact ⟨n, e⟩
  · exact (Set.ext fun _ => IntLat.isUnimodularSummand_iff hG : {P | IntLat.IsUnimodularSummand G P} = _) ▸
      signs.summands.1
  · exact signs.summands.2 p hp
  · exact (bilin_map (Int.castRingHom ℚ) G u u).trans (congrArg Int.cast unit)

/-! ## The class state -/

variable (hG : Matrix.PosDef G) {κ : ℕ} {s sStar : ℝ}
include hG

private theorem dualGram_eq (Y : Matrix (Fin r) (Fin ν) ℤ) :
    dualGram G Y = gramOn (ratM G).bilin (Pair.vecs (dualTuple hG Y)) :=
  rfl

private theorem amplitude_eq (p : Square r × Matrix (Fin r) (Fin ν) ℤ) :
    amplitude G s sStar p = Pair.amp (ratM G) s sStar (dualTuple hG p.1, p.2) := by
  rw [amplitude, Pair.amp, ← Pair.gram_comb, comb_dualTuple, ← dualGram_eq hG]
  rfl

private theorem bijOn_basisPairs :
    Set.BijOn (fun p => (dualTuple hG p.1, p.2)) (basisPairs r ν) (Pair.pairs (Pair.dualLat G) r ν) := by
  rw [show basisPairs r ν = Sieve.pairs r ν from
    Set.ext fun p => and_congr (isUnit_iff_isUnit_det p.1) .rfl]
  exact bijOn_dualTuple hG

omit hG in
/-- The entry that only Part 5 uses is left out. -/
@[expose] def stored (l : Label G κ ν) : BasisState G κ ν := (l.cls, l.gram, l.hnf)

private theorem basisState_eq (p : Square r × Matrix (Fin r) (Fin ν) ℤ) :
    basisState G κ p = stored (Pair.label (ratM G) [] (level hG κ) (dualTuple hG p.1, p.2)) :=
  Prod.ext (funext fun _ => (level_dualVec hG _).symm) (Prod.ext (dualGram_eq hG _) rfl)

open Classical in
/-- The class state is that of the proofs. -/
theorem classState_eq : classState G κ ν s sStar = Sieve.classState hG s sStar stored := by
  refine congrArg₂ (fun Z v => ((√Z : ℝ) : ℂ)⁻¹ • v)
    (finsum_mem_eq_of_bijOn _ (bijOn_basisPairs hG) fun p _ => by rw [amplitude_eq hG p])
    (finsum_mem_eq_of_bijOn _ (bijOn_basisPairs hG) fun p _ => by rw [amplitude_eq hG p, basisState_eq hG p])

omit hG in
private theorem stored_inj {l l' : Label G κ ν} (grams : l.grams = l'.grams) (same : stored l = stored l') : l = l' :=
  Pair.Label.ext (congrArg (·.1) same) (congrArg (·.2.1) same) grams (congrArg (·.2.2) same)

omit hG

section
variable {Γ : Type} [Group Γ] (ρ : Γ →* DualClasses G κ ≃ₗ[ℤ] DualClasses G κ)

/-- The representation `Δ` permutes the basis states. -/
@[reducible] private def action : MulAction Γ (BasisState G κ ν) where
  smul x l := (fun i => ρ x (l.1 i), l.2)
  one_smul l := Prod.ext (funext fun i => DFunLike.congr_fun ρ.map_one (l.1 i)) rfl
  mul_smul x y l := Prod.ext (funext fun i => DFunLike.congr_fun (ρ.map_mul x y) (l.1 i)) rfl

private theorem stores : letI := action (ν := ν) ρ; Pair.Stores ρ (occurring G sStar ν κ) stored :=
  letI := action (ν := ν) ρ
  have empty (l) (mem : l ∈ occurring G sStar ν κ) : l.grams = [] := mem.elim fun _ h => h.2.2.1.trans List.map_nil
  ⟨fun l mem l' mem' => stored_inj ((empty l mem).trans (empty l' mem').symm), fun _ _ _ => rfl⟩

private theorem smul_eq (x : Γ) (l : BasisState G κ ν) : letI := action (ν := ν) ρ; x • l = (ρ x ∘ l.1, l.2) := rfl

end

private theorem moveClass_eq (x : Square r) :
    ⇑(actionOnClasses G (k + 1) x) = toAut G k (Gamma.ofInt G k x) := funext fun a => by
  obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact (Submodule.mapQ_apply ..).trans (Gamma.ofInt_smul_mk x n).symm

theorem theorem_3_5 : Theorem_3_5 := fun r G k ν s sStar gram hk le s_pos sStar_pos span => by
  classical
  have hG := gram.posDef
  have data : Pair.ClassData (Pair.dualLat G) (ratM G) s sStar r ν := by
    refine ⟨gram, Pair.isLattice_sharp gram, Fintype.card_fin r, le, s_pos, sStar_pos, top_unique (span.ge.trans ?_)⟩
    refine Submodule.span_mono ?_
    rintro _ ⟨n, short, rfl⟩
    exact ⟨(range_ofDual hG).le ⟨n, rfl⟩, short⟩
  let _ := action (ν := ν) (toAut G k)
  have hides := inner_shift_classState hG data hk (stores _)
  have distinct := data.injOn_label_nil (kernel_level_le hG (show 2 ≤ k + 1 by omega))
  have pairs := bijOn_basisPairs (ν := ν) hG
  have empty (p) : (Pair.label (r := r) (ν := ν) (ratM G) [] (level hG (k + 1)) p).grams = [] := rfl
  rw [classState_eq hG]
  refine ⟨fun p hp q hq same => pairs.injOn hp hq (distinct (pairs.mapsTo hp) (pairs.mapsTo hq)
    (stored_inj ((empty _).trans (empty _).symm)
      ((basisState_eq hG p).symm.trans (same.trans (basisState_eq hG q))))), ?_, ?_, fun x => ?_⟩
  · exact (data.finite.image fun Y => stored (Pair.label (ratM G) [] (level hG (k + 1)) (Pair.split r Y))).subset
      fun l ne => by_contra fun out => ne (data.classState_eq_zero fun Y hY e => out ⟨Y, hY, e⟩)
  · simpa only [innerProduct, Pair.inner, Pair.shift, inv_one, one_smul, one_mem, ite_true] using hides 1
  · have acts (z : Square r) : actionOnClasses G (k + 1) z = Gamma.act (Gamma.ofInt G k z) :=
      DFunLike.coe_injective (moveClass_eq z)
    refine ⟨by rw [moveClass_eq]; exact (toAut G k _).bijective, ?_, fun y => ?_, fun y => ?_, ?_⟩
    · have value := hides (Gamma.ofInt G k x)
      rw [Pair.inner, ← finsum_comp_equiv (MulAction.toPerm (Gamma.ofInt G k x))] at value
      simp only [Pair.shift, MulAction.toPerm_apply, inv_smul_smul] at value
      simp only [moveClass_eq, ← smul_eq]
      exact value.trans (if_congr (hiddenSubgroup_iff hG).symm rfl rfl)
    · rw [acts, acts]
      exact (Gamma.act_injective hG).eq_iff
    · rw [acts, acts, acts, ← Gamma.ofInt_mul]
      exact Gamma.act_mul ..
    · rw [acts]
      exact (hiddenSubgroup_iff hG).trans (mem_hidden_iff_ofDual hG)

/-- The hypotheses of Theorem 3.5 are met by `ℤ` with `s_* = 1`. -/
example : IsGramMatrix (1 : Square 1) ∧ Submodule.span ℚ (dualVector (1 : Square 1) ''
    {n | √(form 1 (dualVector 1 n) (dualVector 1 n) : ℚ) ≤ 1}) = ⊤ := by
  have one : ((1 : Square 1).map (↑) : Square 1 ℚ) = 1 := Matrix.map_one _ (by simp) (by simp)
  refine ⟨by rw [IsGramMatrix, one]; exact .one, top_unique fun y _ => ?_⟩
  have mem : (1 : Fin 1 → ℚ) ∈ dualVector (1 : Square 1) '' {n | √(form 1 (dualVector 1 n) (dualVector 1 n) : ℚ) ≤ 1} :=
    ⟨1, by simp [form, dualVector, one, dotProduct], by ext; simp [dualVector, one]⟩
  exact (show y 0 • (1 : Fin 1 → ℚ) = y by ext i; simp [Subsingleton.elim i 0]) ▸
    Submodule.smul_mem _ _ (Submodule.subset_span mem)

end QL.P01
