/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartTwo
public import QL.Data.ZModule.Vectors
public import QLStatement.P01.Data.Formats
public import QL.Algo.Lattice.Given.Filtration
import QL.Algo.Lattice.Given.Enc
import QL.Tree.Bits

/-! # The trusted definitions of lattices are those of the proofs -/

public section

namespace QL.ModuleLattices

open Submodule

variable {F : Type} [NormedAddCommGroup F] {r : ℕ}

theorem lat_eq_latOf (b : Fin r → F) : spannedLattice b = latOf b ⊤ := latOf_top.symm

theorem listSpan_basisRows (W : Submodule ℤ (Fin r → ℤ)) : listSpan ℤ (basisRows W) = W :=
  (congrArg _ (Set.ext fun _ => List.mem_ofFn' ..)).trans (rowSpan_basisOf W)

theorem map_listSpan_basisRows (Y : List (Submodule ℤ (Fin r → ℤ))) : (Y.map basisRows).map (listSpan ℤ) = Y := by
  simp [Function.comp_def, listSpan_basisRows]

theorem isHNF_basisRows (W : Submodule ℤ (Fin r → ℤ)) : IsHNF (.of (basisRows W).get) := by
  have cast {m} (T : Matrix (Fin m) (Fin r) ℤ) (h : IsHNF T) : IsHNF (.of (List.ofFn T).get) := by
    convert h
    exacts [List.length_ofFn, (Fin.heq_fun_iff List.length_ofFn).2 fun i => List.get_ofFn ..]
  exact cast _ (hnfBasis_spec rfl).1

theorem sublattice_eq (b : Fin r → F) (B : List (Fin r → ℤ)) : sublattice b B = latOf b (listSpan ℤ B) :=
  (map_span (latticePoint b) _).symm

namespace ModuleLattice

variable (Λ : ModuleLattice)

theorem one_le_n : 1 ≤ Λ.n := have ⟨_, e⟩ := Λ.pow_two; e ▸ Nat.one_le_two_pow

theorem query_k : Λ.query.k = Λ.k := Nat.div_eq_of_eq_mul_left Λ.one_le_n Λ.rank

theorem exists_realizes :
    ∃ ζ, Λ.query.q.Realizes Λ.b (spannedLattice Λ.b) ζ ∧ Euclid.IsModLat Λ.n Λ.k (spannedLattice Λ.b) ζ :=
  have valid : Λ.query.q.Valid Λ.n Λ.k := ⟨Λ.pow_two, Λ.rank, Λ.isGram.posDef, Λ.integral, Λ.isometry, Λ.root⟩
  have ⟨ζ, realizes⟩ := valid.exists_realizes Λ.isGram
  lat_eq_latOf Λ.b ▸ ⟨ζ, realizes, realizes.isModLat valid⟩

theorem valid : Λ.query.Valid := have ⟨_, h, h'⟩ := Λ.exists_realizes; (Λ.query_k ▸ h.valid h' :)

theorem one_le_k : 1 ≤ Λ.query.k := Λ.query_k ▸ Λ.one_le

/-- The query is written as the module lattice is. -/
theorem enc_query : enc Λ.query = enc Λ.data := Λ.valid.enc_eq Λ.one_le_k

theorem bitsOf_query : bitsOf Λ.query = bitsOf Λ.data := congrArg BinaryTree.prefixCode Λ.enc_query

theorem wordsOf_query : wordsOf Λ.query = wordsOf Λ.data := congrArg (wordsOf (α := BinaryTree)) Λ.enc_query

theorem leafCount_query : leafCount Λ.query = leafCount Λ.data := congrArg BinaryTree.size Λ.enc_query

theorem leafCount_query_le : leafCount Λ.query ≤ bitSize Λ.data :=
  Λ.leafCount_query.trans_le (leafCount_le_length_bitsOf Λ.data)

theorem hasFiltration_iff {Y : List (List (Fin Λ.r → ℤ))} :
    Λ.HasFiltration Y ↔ Y.map (listSpan ℤ) = filtrationOf Λ.G := by
  rw [HasFiltration, lat_eq_latOf, Euclid.isCanonicalList_iff (Λ.isGram.isLat ⊤), ← Λ.isGram.map_filtrationOf,
    ← (List.map_injective_iff.2 Λ.isGram.latOf_injective).eq_iff, List.map_map, funext (sublattice_eq Λ.b)]
  rfl

theorem isLat : Euclid.IsDiscreteLattice (spannedLattice Λ.b) := lat_eq_latOf Λ.b ▸ Λ.isGram.isLat ⊤

theorem rk_lattice : latticeRank (spannedLattice Λ.b) = Λ.r :=
  (isBasis_spannedLattice Λ.isGram.linearIndependent).latticeRank_eq

theorem lattice_ne_bot : spannedLattice Λ.b ≠ ⊥ := Λ.isLat.rk_eq_zero_iff.not.1
  (by rw [rk_lattice, Λ.rank]; exact (Nat.mul_pos Λ.one_le Λ.one_le_n).ne')

/-- The module lattice that valid data give. -/
@[expose] noncomputable def ofValid {n k r : ℕ} {q : Given r} (h : q.Valid n k) (hk : 1 ≤ k) : ModuleLattice :=
  ⟨n, k, r, vecsOf q.G, q.G, q.Z, h.pow_two, hk, h.rank_eq, isGram_vecsOf h.posDef, h.int, h.iso, h.pow⟩

end ModuleLattice

end QL.ModuleLattices

namespace QL

variable {Γ : Ctx} {r : Γ.ι → ℕ}

theorem Poly.basisRows {W : ∀ i, Submodule ℤ (Fin (r i) → ℤ)} (h : Poly Γ W) :
    Poly Γ fun i => ModuleLattices.basisRows (W i) :=
  h.hnfOf.values.congr fun _ => List.ofFn_eq_map.symm

theorem Poly.filtQuery {Λ : Γ.ι → ModuleLattices.ModuleLattice} (h : Poly Γ fun i => (Λ i).data) :
    Poly Γ fun i => (Λ i).query := h.of_enc fun i => (Λ i).enc_query.symm

theorem Poly.ringDegree {Λ : Γ.ι → ModuleLattices.ModuleLattice} (h : Poly Γ fun i => (Λ i).data) :
    Poly Γ fun i => (Λ i).n := FiltQuery.poly_n h.filtQuery

end QL
