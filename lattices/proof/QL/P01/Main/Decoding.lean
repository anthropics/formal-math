/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Trusted.Verify
public import QL.P01.Zero.Trusted.Lists
import QL.P01.Decode.Trusted
import QL.P01.Decode.Lattice.VJ

/-! # Theorem B (a) in the trusted words -/

public section

namespace QL

open Alg Machine

section ListProblem

variable {ι : Type} {In Out : ι → Type} (n k queries : ι → ℕ) (γ : ι → ℚ) (data : ∀ i, In i)
  (text : ∀ i, Alg filtSig (Out i))

/-- List decoding with the factor `γ` in rank `k`: the queries have rank at most `k_*`, and time is polynomial in
`2^((J+1)²)`. -/
@[expose, reducible] noncomputable def listProblem : FiltProblem In Out where
  n := n
  k i := decodingRank (k i) (γ i)
  queries := queries
  ρ i := listRoom (γ i)
  data := data
  text := text
  key i := enc (n i, boundK (k i) (γ i))

variable {n k queries γ data text}

/-- The size of the machine depends on `γ` through `⌈1/(γ - 1)⌉`. -/
theorem indifferent_key_listProblem : Indifferent (Function.onFun Eq fun i => enc (n i, k i, ⌈1 / (γ i - 1)⌉₊))
    (listProblem n k queries γ data text).key :=
  .of_enc (p := fun i => (n i, k i, ⌈1 / (γ i - 1)⌉₊))
    fun (n, k, M) => enc (n, max (k + 1) (2 * (2 * M * (M.log2 + 2))))

theorem feasible_listProblem [∀ i, Enc (In i)] [∀ i, Enc (Out i)]
    (oracular : Oracular (roomy (fun i => listRoom (γ i)) data) n (fun i => decodingRank (k i) (γ i)) queries text)
    (n_pos : ∀ i, 1 ≤ n i) (k_pos : ∀ i, 1 ≤ k i) (one_lt : ∀ i, 1 < γ i) (hn : Poly (.given data) n)
    (hk : Poly (.given data) k) (hγ : Poly (.given data) γ) : (listProblem n k queries γ data text).Feasible where
  oracular := oracular
  n_pos := n_pos
  two_le i := (Nat.succ_le_succ (k_pos i)).trans (le_max_left ..)
  room_pos _ := Nat.one_le_two_pow
  room_le _ := listRoom_le ..
  room_le_rpow i := ModuleLattices.listRoom_le_rpow (n_pos i) (k_pos i) le_rfl _
  degree := hn
  rank := ⟨_, hk.boundK hγ, fun i => ⟨kStar_le_boundK (one_lt i) _, boundK_le (one_lt i) _⟩, .of_enc id⟩

end ListProblem

namespace ModuleLattices

/-- The inputs of Theorem B (a). -/
abbrev Target : Type := {p : Σ Λ : ModuleLattice, (Fin Λ.r → ℚ) × ℚ // 1 < p.2.2}

/-- The algorithm of Corollary 11.17; it asks at most `2 + lg n` queries. -/
@[expose, reducible] noncomputable def decodingProblem :=
  listProblem (fun p : Target => p.1.1.n) (·.1.1.k) (fun p => 2 + p.1.1.n.log2) (·.1.2.2) (fun p => (p.1.1.data, p.1.2))
    fun p => decodeBelow p.1.1.n p.1.1.query.q p.1.2.1 p.1.2.2

theorem feasible_decodingProblem : decodingProblem.Feasible := by
  let Γ := roomy decodingProblem.ρ decodingProblem.data
  have hx : Poly Γ decodingProblem.data := poly_roomy
  have hq : Poly Γ fun p => p.1.1.query := Poly.filtQuery hx.fst
  have hn : PolyU Γ decodingProblem.n :=
    hq.un_filtQuery_n (fun p : Target => p.1.1.valid) fun p : Target => p.1.1.one_le_k
  have given : Poly (.given decodingProblem.data) decodingProblem.data := .given
  exact feasible_listProblem (oracular_decodeBelow hn (FiltQuery.poly_q hq) hx.snd.fst hx.snd.snd
      (fun p => p.1.1.query_k ▸ p.1.1.valid) (fun p => p.1.1.one_le) (fun p => p.2) pbd_roomy)
    (fun p => p.1.1.one_le_n) (fun p => p.1.1.one_le) (fun p => p.2) given.fst.ringDegree
    ((Poly.filtQuery given.fst).un_filtQuery_k.toPoly.congr fun p : Target => p.1.1.query_k) given.snd.snd

/-- The output of the algorithm of Corollary 11.17. -/
theorem ModuleLattice.sure_decodeBelow (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) {γ : ℚ} (hγ : 1 < γ) :
    (decodeBelow Λ.n Λ.query.q t γ).Sure filtAns fun y => minNormalizedDet (spannedLattice Λ.b) / γ ≤ √y.1 ∧ y.2.Nodup ∧
      (∀ x, x ∈ y.2 ↔ ‖rationalPoint Λ.b t - latticePoint Λ.b x‖ ≤ √y.1) ∧
      y.2.length ≤ (1 + 2 / decodingRatio (leastListIndex γ)) ^ (leastListIndex γ - 1) ∧ (2 < γ → y.2.length ≤ 1) := by
  obtain ⟨ζ, hq, hΛ⟩ := Λ.exists_realizes
  refine (decodeBelow_sure hq hΛ hγ Λ.one_le).mono ?_
  rintro y ⟨ϱ, pos, e, far, lists, few⟩
  have hγ' : (0 : ℝ) < γ := by exact_mod_cast one_pos.trans hγ
  rw [← Euclid.ofReal_minNormalizedDet Λ.lattice_ne_bot, ← ENNReal.ofReal_div_of_pos hγ',
    ENNReal.ofReal_le_ofReal_iff pos.le]
    at far
  rw [← e, Real.sqrt_sq pos.le]
  exact ⟨far, lists.1, lists.2, few⟩

/-- Theorem B: (a), with the last sentence of Section 11; (b) to (d) are in QL/P01/Main/ThmB. -/
theorem decoding_of {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))} {x : ReportingProg}
    (h : decodingProblem.SolvedBy stop x) (hs : Certifies stop) : Decoding x.prog x.verifier x.C :=
  ⟨fun Λ t γ _ hγ hκ => h.solvesVerifiably (i := ⟨⟨Λ, t, γ⟩, hγ⟩) hs hκ (Λ.sure_decodeBelow t hγ),
    fun _ hγ => ⟨one_le_leastJ hγ, vJ_leastJ_lt hγ, leastJ_lt hγ⟩⟩

end ModuleLattices

end QL
