/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Decoder.Lattices
public import QL.P01.Sieve.Group.Read
import QL.Prob.Pmf.Pi
import QL.LinAlg.Hermite.Basic
public import PaperDetails.Common.Laws

/-! # The output of the decoders (Proposition 6.3, Steps 2 and 3; Proposition 27.1, Steps 2 to 4) -/

public section

namespace QL.Decoder

open Matrix QL.Sieve

variable {m : ℕ}

theorem generator_eq_some_iff {P : Submodule ℤ (Fin (m + 1) → ℤ)} {u : Fin (m + 1) → ℤ} :
    generator P = some u ↔ P = .span ℤ {u} ∧ u 0 = 1 := by
  have row (T : Matrix (Fin 1) (Fin (m + 1)) ℤ) : rowSpan T = .span ℤ {T 0} :=
    congrArg (Submodule.span ℤ) (Set.range_unique (f := T.row))
  rw [generator, Option.ite_none_right_eq_some, Option.some_inj]
  refine ⟨fun ⟨⟨h, h0⟩, e⟩ => e ▸ ⟨(hnfBasis_spec h).2.symm.trans (row _), h0⟩, fun ⟨e, h0⟩ => ?_⟩
  have h : IsHNF (of fun _ : Fin 1 => u) :=
    ⟨fun _ => 0, Subsingleton.strictMono _, fun i =>
      ⟨by simp, by simp [h0], fun l h => absurd (Subsingleton.elim l i) h.ne⟩⟩
  obtain rfl : P = rowSpan (of fun _ : Fin 1 => u) := e.trans (row (of fun _ => u)).symm
  rw [h.hnfBasis_rowSpan]
  exact ⟨⟨h.finrank_rowSpan, h0⟩, rfl⟩

/-- An event of probability at least `3/4` is missed in `K` independent executions with probability at most `4^(-K)`. -/
theorem pr_missed_le {α : Type} {μ : PMF α} {A : Set α} (h : 3 / 4 ≤ μ.prob A) (K : ℕ) :
    (PMF.pi fun _ : Fin K => μ).prob {x | ∀ k, x k ∉ A} ≤ (1 / 4) ^ K := by
  rw [show {x | ∀ k, x k ∉ A} = Set.univ.pi fun _ => Aᶜ by ext; simp, PMF.pr_pi_univ_pi, Fin.prod_const]
  exact pow_le_pow_left₀ (PMF.pr_nonneg ..) (by rw [PMF.pr_compl]; linarith) K

/-- The same for the executions with the number `j` among further independent ones. -/
private theorem pr_none_le {α : Type} {q K : ℕ} {μ : Fin q → PMF α} {A : Set α} (j : Fin q) (h : 3 / 4 ≤ (μ j).prob A) :
    (PMF.pi fun j => PMF.pi fun _ : Fin K => μ j).prob {L | ∀ k, L j k ∉ A} ≤ (1 / 4) ^ K := by
  have missed := pr_missed_le h K
  rwa [← PMF.pr_pi_eval (fun j => PMF.pi fun _ : Fin K => μ j) j] at missed

variable (q : ℕ) (τ : ℚ) (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) {K : ℕ}

/-- Step 2: the points `z` for the values `choice`, if the execution `k` for `J_j` returns the list `L j k`. -/
@[expose] noncomputable def cands (L : Fin q → Fin K → List (Submodule ℤ (Fin (m + 1) → ℤ))) : List (Fin m → ℚ) :=
  (List.ofFn fun j => ((List.ofFn (L j)).flatten.filterMap generator).map ((choice q τ G W t).cand G W j.1)).flatten

/-- Step 2: the law of the list of these points, when `units J χ` is the law of the output of the circuit of Theorem 5.2
on the lattice `J` with the full-rank set `χ`, which is executed `K` times for every `j`. -/
@[expose] noncomputable def found
    (units : (J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) → PMF (List (Submodule ℤ (Fin (m + 1) → ℤ))))
    (K : ℕ) : PMF (List (Fin m → ℚ)) :=
  (PMF.pi fun j : Fin q => PMF.pi fun _ : Fin K =>
    units ((choice q τ G W t).gram G W j) ((choice q τ G W t).dual G W j)).map (cands q τ G W t)

variable {q τ G W t} {z : Fin m → ℚ}
  {units : (J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) → PMF (List (Submodule ℤ (Fin (m + 1) → ℤ)))}

/-- Step 3: every point that is computed lies in `t + Λ`. -/
theorem coset_of_points {j : ℕ} {l : List (Fin (m + 1) → ℤ)} (hz : z ∈ l.map ((choice q τ G W t).cand G W j)) :
    ∃ y : Fin m → ℤ, z = t + ratV y := by
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hz
  exact mem_coset_reduced.1 ⟨_, Choice.cand_eq ..⟩

theorem coset_of_found {l : List (Fin m → ℚ)} (h : l ∈ (found q τ G W t units K).support) (hz : z ∈ l) :
    ∃ y : Fin m → ℤ, z = t + ratV y := by
  obtain ⟨L, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨_, points, hz⟩ := List.mem_flatten.1 hz
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 points
  exact coset_of_points hz

variable (good : (choice q τ G W t).Good G W t) (hG : Matrix.PosDef G)
include good hG

/-- Step 3: for one `j`, a single complete list gives the point. -/
private theorem exists_mem_cands (hz : ∃ j < q, ∃ u, u 0 = 1 ∧ quad ((choice q τ G W t).gram G W j) u = 1 ∧
      (choice q τ G W t).cand G W j u = z) :
    ∃ j : Fin q, ∀ (L : Fin q → Fin K → List (Submodule ℤ (Fin (m + 1) → ℤ))) (k : Fin K),
      UnitsAll ((choice q τ G W t).gram G W j) (L j k) → z ∈ cands q τ G W t L := by
  obtain ⟨j, hj, u, h0, hu, rfl⟩ := hz
  refine ⟨⟨j, hj⟩, fun L k all => List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨⟨j, hj⟩, rfl⟩, List.mem_map_of_mem ?_⟩⟩
  have returned : .span ℤ {u} ∈ (List.ofFn (L ⟨j, hj⟩)).flatten :=
    List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨k, rfl⟩, (all _).2 (span_unit (good.isForm j hG) hu)⟩
  exact List.mem_filterMap.2 ⟨_, returned, generator_eq_some_iff.2 ⟨rfl, h0⟩⟩

variable (all : ∀ j : Fin q, 3 / 4 ≤ (units ((choice q τ G W t).gram G W j) ((choice q τ G W t).dual G W j)).prob
  {l | UnitsAll ((choice q τ G W t).gram G W j) l})
include all

/-- Step 3: a point that comes from a vector of norm one is missed with probability at most `4^(-K)`. -/
private theorem pr_notMem_found (hz : ∃ j < q, ∃ u, u 0 = 1 ∧ quad ((choice q τ G W t).gram G W j) u = 1 ∧
      (choice q τ G W t).cand G W j u = z) : (found q τ G W t units K).prob {l | z ∉ l} ≤ (1 / 4) ^ K := by
  obtain ⟨j, hj⟩ := exists_mem_cands (K := K) good hG hz
  rw [found, PMF.pr_map]
  refine le_trans (PMF.pr_mono _ ?_) (pr_none_le j (all j))
  exact fun L hL k h => hL (hj L k h)

/-- Step 4 of Proposition 27.1: some point is missed with probability at most `q 4^(-K)`. -/
theorem pr_missed_found : (found q τ G W t units K).prob {l | ∃ z ∈ errors G (1 - τ) t, z ∉ l} ≤ q * (1 / 4) ^ K := by
  rw [found, PMF.pr_map]
  refine le_trans (PMF.pr_le_sum_of_subset _ fun L ⟨z, hz, hL⟩ => ?_)
    ((Finset.sum_le_card_nsmul _ _ _ fun j _ => pr_none_le j (all j)).trans_eq (by simp))
  exact (exists_mem_cands (K := K) good hG (good.exists_unit hG hz)).imp fun j hj k h => hL (hj L k h)

omit good hG all

section
variable {l : List (Fin m → ℚ)} (coset : ∀ z ∈ l, ∃ y : Fin m → ℤ, z = t + ratV y)
include coset

theorem isError_of_firstError (h : firstError G l = some z) : IsError G t z :=
  ⟨coset z (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

theorem firstError_eq_some (hG : Matrix.PosDef G) (hz : IsError G t z) (mem : z ∈ l) : firstError G l = some z := by
  cases e : firstError G l with
  | some z' => exact congrArg _ ((isError_of_firstError coset e).unique hG hz)
  | none => exact absurd (decide_eq_true hz.2) (List.find?_eq_none.1 e _ mem)

end

variable (G W t units) in
/-- Step 2: the law of the output of the decoder of Proposition 6.3. -/
@[expose] noncomputable def law (ε : ℚ) : PMF (Option (Fin m → ℚ)) :=
  (found (den m) (1 / 2) G W t units (runs ε)).map (firstError G)

variable {ε : ℚ}

/-- Proposition 6.3 (b), every output. -/
theorem isError_of_mem_support (h : some z ∈ (law G W t units ε).support) : IsError G t z :=
  have ⟨_, hl, e⟩ := (PMF.mem_support_map_iff ..).1 h
  isError_of_firstError (fun _ => coset_of_found hl) e

/-- Proposition 6.3 (b), the probability. -/
theorem le_real_law (hG : Matrix.PosDef G) (hW : IsShortDual G W ((12 * m) ^ 2)) (hz : IsError G t z) (h0 : 0 < ε)
    (all : ∀ j : Fin (den m), 3 / 4 ≤ (units ((choice (den m) (1 / 2) G W t).gram G W j)
      ((choice (den m) (1 / 2) G W t).dual G W j)).prob {l | UnitsAll ((choice (den m) (1 / 2) G W t).gram G W j) l}) :
    1 - (ε : ℝ) ≤ (law G W t units ε).real (some z) := by
  have good := good_choice_den t hG hW
  have missed := (pr_notMem_found good hG all (good.exists_unit_of_isError hG rfl hz)).trans (quarter_pow_runs_le h0)
  rw [← PMF.pr_singleton, law, PMF.pr_map, ← compl_compl (_ ⁻¹' _), PMF.pr_compl, sub_le_sub_iff_left]
  exact le_trans (PMF.pr_le_of_support fun l hl h mem =>
    h (firstError_eq_some (fun _ => coset_of_found hl) hG hz mem)) missed

end QL.Decoder
