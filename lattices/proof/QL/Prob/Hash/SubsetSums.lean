/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Hash.Leftover
import QL.Prob.Uniform.Group

/-! # Universal families of homomorphisms; random subset sums in a finite abelian group (Regev 2009, Claim 5.3) -/

public section

namespace PMF

variable {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι] [DecidableEq ι]

/-- A family of homomorphisms in the key is universal if the differences are onto. -/
theorem universal_of_surjective {X α : Type} [AddCommGroup X] [Fintype X] (H : α → X →+ G)
    (h : ∀ a a', a ≠ a' → Function.Surjective (H a - H a')) : Universal fun x a => H a x := fun a a' ne => by
  have := congrArg (·.prob {0}) (map_uniform_of_surjective _ (h a a' ne))
  simp only [pr_map] at this
  exact le_of_eq (.trans (congrArg _ (by ext; simp [sub_eq_zero])) (this.trans (by simp [real])))

theorem universal_subsetSum : Universal fun (g : ι → G) (s : ι → Bool) => ∑ i, (s i).toNat • g i :=
  universal_of_surjective (fun s : ι → Bool => .mk' (fun g : ι → G => ∑ i, (s i).toNat • g i) fun _ _ => by
    simp [Finset.sum_add_distrib]) fun s s' h x => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    refine ⟨Pi.single j (bif s j then x else -x), ?_⟩
    revert hj
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.mk'_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq']
    cases s j <;> cases s' j <;> simp

/-- [Reg09, Claim 5.3], with the statistical distance (half the distance of the source). -/
theorem ex_tv_subsetSum_le : ((uniformOfFintype (ι → G)).expectation fun g =>
    ((uniformOfFintype (ι → Bool)).map fun s => ∑ i, (s i).toNat • g i).totalVariation (uniformOfFintype G)) ≤
      1 / 2 * √(Fintype.card G / 2 ^ Fintype.card ι) :=
  (ex_tv_hash_le universal_subsetSum _ (p := 1 / 2 ^ Fintype.card ι) (by simp [real])).trans_eq (by congr 2; ring)

/-- The same for keys that are read as families `g k`, and with a message `v` that is added. -/
theorem ex_tv_subsetSum_add_le {K : Type} [Fintype K] [Nonempty K] {g : K → ι → G} (hg : g.Bijective) (v : G) :
    ((uniformOfFintype K).expectation fun k =>
      ((uniformOfFintype (ι → Bool)).map fun s => ∑ i, (s i).toNat • g k i + v).totalVariation
      (uniformOfFintype G)) ≤ 1 / 2 * √(Fintype.card G / 2 ^ Fintype.card ι) := by
  let sums (g : ι → G) := (uniformOfFintype (ι → Bool)).map fun s => ∑ i, (s i).toNat • g i
  refine le_trans (ex_le_ex fun k _ => ?_)
    ((ex_uniform_comp hg fun g => (sums g).totalVariation (uniformOfFintype G)).trans_le ex_tv_subsetSum_le)
  simpa only [sums, map_comp, Function.comp_def, map_add_right_uniform] using
    tv_map_le (sums (g k)) (uniformOfFintype G) (· + v)

end PMF
