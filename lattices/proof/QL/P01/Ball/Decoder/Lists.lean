/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Lists
public import QL.P01.Decoder.Output
public import QL.Data.Basic.Enc
import QL.Data.Real.Rounding
import Mathlib.Data.Set.Card.Arithmetic
import QL.Prob.Pmf.Basic

/-! # The list decoder up to distance `1 - τ`: the distribution of its output (Proposition 27.1)

The lattices `J_j` are those of `QL/P01/Decoder`; `ℰ_τ(t)` is `errors G (1 - τ) t`, and `Rsq` is `R₁²`. -/

public section

namespace QL.Ball

open Matrix QL.Decoder QL.Sieve

/-- PAPER. Proposition 27.1: `q` is the least positive integer with `q² τ² ≥ 4 m R₁²`. -/
theorem isLeast_listDen (m : ℕ) {τ : ℚ} (h : 0 < τ) (Rsq : ℚ) :
    IsLeast {q : ℕ | 0 < q ∧ 4 * m * Rsq ≤ q ^ 2 * τ ^ 2} (listDen m τ Rsq) := by
  simpa only [← div_le_iff₀ (pow_pos h 2)] using! isLeast_sqrtUp (4 * m * Rsq / τ ^ 2)

/-- PAPER. Section 26.2: the number of lattices is `⌈2 √m R₁/τ⌉`. -/
theorem listDen_eq {m : ℕ} (hm : 1 ≤ m) {τ Rsq : ℚ} (hτ : 0 < τ) (hR : 0 < Rsq) :
    listDen m τ Rsq = ⌈2 * √m * √Rsq / τ⌉₊ := by
  have hτ' : (0 : ℝ) < τ := Rat.cast_pos.2 hτ
  have hR' : (0 : ℝ) < Rsq := Rat.cast_pos.2 hR
  have key (q : ℕ) : ⌈2 * √m * √Rsq / τ⌉₊ ≤ q ↔ 4 * m * Rsq ≤ q ^ 2 * τ ^ 2 := by
    rw [Nat.ceil_le, div_le_iff₀ hτ', ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
      mul_pow, mul_pow, Real.sq_sqrt m.cast_nonneg, Real.sq_sqrt hR'.le]
    norm_cast
  have h := isLeast_listDen m hτ Rsq
  exact le_antisymm (h.2 ⟨Nat.ceil_pos.2 (by positivity), (key _).1 le_rfl⟩) ((key _).2 h.1.2)

variable {α : Type} [Enc α]

/-- Sorted in the lexicographic order of the bit strings that represent the entries (Convention A.9), without
repetitions. -/
@[expose] def Sorted (l : List α) : Prop := l.Nodup ∧ l.Pairwise fun a b => (enc a).prefixCode ≤ (enc b).prefixCode

/-- The sorted list without repetitions. -/
@[expose] def tidy [DecidableEq α] (l : List α) : List α :=
  l.dedup.insertionSort fun a b => (enc a).prefixCode ≤ (enc b).prefixCode

theorem sorted_tidy [DecidableEq α] (l : List α) : Sorted (tidy l) := by
  have : Std.Total fun a b : α => (enc a).prefixCode ≤ (enc b).prefixCode := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans α fun a b => (enc a).prefixCode ≤ (enc b).prefixCode := ⟨fun _ _ _ => le_trans⟩
  exact ⟨(List.perm_insertionSort _ _).nodup_iff.2 l.nodup_dedup, List.pairwise_insertionSort _ _⟩

@[simp] theorem mem_tidy [DecidableEq α] {l : List α} {a : α} : a ∈ tidy l ↔ a ∈ l := by
  rw [tidy, List.mem_insertionSort, List.mem_dedup]

/-- A sorted list is determined by its members. -/
theorem Sorted.eq_of_mem_iff [Enc.Injective α] {l l' : List α} (h : Sorted l) (h' : Sorted l')
    (mem : ∀ a, a ∈ l ↔ a ∈ l') :
    l = l' :=
  ((List.perm_ext_iff_of_nodup h.1 h'.1).2 mem).eq_of_pairwise
    (fun _ _ _ _ le ge => Enc.Injective.inj (BinaryTree.injective_prefixCode (le_antisymm le ge))) h.2 h'.2

theorem tidy_congr [DecidableEq α] [Enc.Injective α] {l l' : List α} (mem : ∀ a, a ∈ l ↔ a ∈ l') : tidy l = tidy l' :=
  (sorted_tidy l).eq_of_mem_iff (sorted_tidy l') fun a => mem_tidy.trans ((mem a).trans mem_tidy.symm)

/-- Every output is a subset of `S`, represented as a sorted list; with probability at least `1 - ε` it is `S`. -/
structure Lists (μ : PMF (List α)) (S : Set α) (ε : ℝ) : Prop where
  sorted : ∀ l ∈ μ.support, Sorted l
  subset : ∀ l ∈ μ.support, ∀ z ∈ l, z ∈ S
  all : 1 - ε ≤ μ.prob {l | ∀ z, z ∈ l ↔ z ∈ S}

variable {m : ℕ} (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ)

/-- The sorted list, without repetitions, of the `z` in `l` with `b(z, z) ≤ ϱ²`. -/
@[expose] def keep (ϱ : ℚ) (l : List (Fin m → ℚ)) : List (Fin m → ℚ) := tidy (retain G ϱ l)

/-- Step 2 of Proposition 27.1, when `units J χ` is the law of the output of the circuit of Theorem 5.2: it is executed
`⌈lg(q/ε)/2⌉` times for every `j < q`. -/
@[expose] noncomputable def listLaw
    (units : (J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) → PMF (List (Submodule ℤ (Fin (m + 1) → ℤ)))) (ε τ Rsq : ℚ) :
    PMF (List (Fin m → ℚ)) :=
  (found (listDen m τ Rsq) τ G W t units (Decoder.runs (ε / listDen m τ Rsq))).map (keep G (1 - τ))

variable {G W} {ε τ Rsq : ℚ}

/-- Step 1 of Proposition 27.1; a bound for the Gram-Schmidt norm suffices. -/
theorem good_listDen (hG : Matrix.PosDef G) (hW : IsGsDual G W Rsq) (h₀ : 0 < τ) (h₁ : τ ≤ 1 / 2) :
    (choice (listDen m τ Rsq) τ G W t).Good G W t :=
  have h := (isLeast_listDen m h₀ Rsq).1
  good_choice t h.1 hG hW h₀ h₁ h.2

variable {t}

/-- Steps 3 and 4 of Proposition 27.1, for any circuit in the place of that of Theorem 5.2. -/
theorem lists_listLaw
    {units : (J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) → PMF (List (Submodule ℤ (Fin (m + 1) → ℤ)))}
    (hG : Matrix.PosDef G) (hW : IsGsDual G W Rsq) (h₀ : 0 < τ) (h₁ : τ ≤ 1 / 2) (hε : 0 < ε)
    (all : ∀ j : Fin (listDen m τ Rsq), 3 / 4 ≤ (units ((choice (listDen m τ Rsq) τ G W t).gram G W j)
      ((choice (listDen m τ Rsq) τ G W t).dual G W j)).prob
        {l | UnitsAll ((choice (listDen m τ Rsq) τ G W t).gram G W j) l}) :
    Lists (listLaw G W t units ε τ Rsq) (errors G (1 - τ) t) ε := by
  let q := listDen m τ Rsq
  have q_pos : (0 : ℚ) < q := Nat.cast_pos.2 (isLeast_listDen m h₀ Rsq).1.1
  have subset (l) (hl : l ∈ (found q τ G W t units (Decoder.runs (ε / q))).support) (z)
      (hz : z ∈ keep G (1 - τ) l) : z ∈ errors G (1 - τ) t :=
    have ⟨member, short⟩ := List.mem_filter.1 (mem_tidy.1 hz)
    ⟨coset_of_found hl member, of_decide_eq_true short⟩
  have each_lattice : (1 / 4 : ℝ) ^ Decoder.runs (ε / q) ≤ ε / q := by
    simpa using quarter_pow_runs_le (div_pos hε q_pos)
  have missed : (found q τ G W t units (Decoder.runs (ε / q))).prob {l | ∃ z ∈ errors G (1 - τ) t, z ∉ l} ≤ ε :=
    (pr_missed_found (good_listDen t hG hW h₀ h₁) hG all).trans ((le_div_iff₀' (mod_cast q_pos)).1 each_lattice)
  refine ⟨fun l hl => ?_, fun l hl => ?_, ?_⟩
  · obtain ⟨l, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
    exact sorted_tidy _
  · obtain ⟨l, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
    exact subset l h
  rw [listLaw, PMF.pr_map, ← compl_compl (_ ⁻¹' _), PMF.pr_compl, sub_le_sub_iff_left]
  refine le_trans (PMF.pr_le_of_support fun l hl wrong => by_contra fun complete => wrong fun z => ?_) missed
  refine ⟨subset l hl z, fun hz => mem_tidy.2 (List.mem_filter.2 ⟨?_, decide_eq_true hz.2⟩)⟩
  exact by_contra fun absent => complete ⟨z, hz, absent⟩

/-- Step 4 of Proposition 27.1: vectors of norm one with the first coordinate one are not opposite, so they generate
distinct indecomposable unimodular summands, which correspond to the at most `m + 1` atoms (2.3 (c), (d)). -/
private theorem encard_units_le {J : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ} (hJ : Matrix.PosDef J) :
    {u | u 0 = 1 ∧ quad J u = 1}.encard ≤ (m + 1 : ℕ) := by
  have distinct : Set.InjOn (fun u => vecMulVec u u * J) {u | u 0 = 1 ∧ quad J u = 1} := fun u hu u' hu' same => by
    have lines := congrArg image same
    rw [image_vecMulVec_mul hJ hu.2, image_vecMulVec_mul hJ hu'.2] at lines
    exact Option.some_inj.1 ((generator_eq_some_iff.2 ⟨rfl, hu.1⟩).symm.trans (generator_eq_some_iff.2 ⟨lines, hu'.1⟩))
  have few : (atoms J).encard ≤ (m + 1 : ℕ) := by
    rw [← (signs_boolean hJ).finite_atoms.cast_ncard_eq]
    exact Nat.cast_le.2 ((signs_boolean hJ).ncard_atoms_le.trans_eq (Fintype.card_fin _))
  exact (Set.encard_le_encard_of_injOn (fun u hu => vecMulVec_mul_mem_atoms hJ hu.2) distinct).trans few

/-- Step 4 of Proposition 27.1: the number of elements. -/
theorem encard_errors_le (hG : Matrix.PosDef G) (hW : IsGsDual G W Rsq) (h₀ : 0 < τ) (h₁ : τ ≤ 1 / 2) (t : Fin m → ℚ) :
    (errors G (1 - τ) t).encard ≤ ((m + 1) * listDen m τ Rsq : ℕ) := by
  have good := good_listDen t hG hW h₀ h₁
  have τ_eq : (choice (listDen m τ Rsq) τ G W t).τ = τ := rfl
  have q_eq : (choice (listDen m τ Rsq) τ G W t).q = listDen m τ Rsq := rfl
  generalize choice (listDen m τ Rsq) τ G W t = C at *
  rw [← q_eq, ← τ_eq]
  calc _ ≤ (⋃ j ∈ Finset.range C.q, C.cand G W j '' {u | u 0 = 1 ∧ quad (C.gram G W j) u = 1}).encard :=
        Set.encard_le_encard fun z hz =>
          have ⟨_, hj, u, h0, hu, e⟩ := good.exists_unit hG hz
          Set.mem_biUnion (Finset.mem_range.2 hj) ⟨u, ⟨h0, hu⟩, e⟩
    _ ≤ _ := Finset.set_encard_biUnion_le ..
    _ ≤ (Finset.range C.q).card • ((m + 1 : ℕ) : ℕ∞) := Finset.sum_le_card_nsmul _ _ _ fun j _ =>
        (Set.encard_image_le ..).trans (encard_units_le (good.isForm j hG))
    _ = _ := by rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_comm]

end QL.Ball
