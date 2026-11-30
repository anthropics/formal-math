/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Decode.Radius
public import QL.P01.Decode.Paced
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Given.Sizes
import QL.P01.Decode.Lattice.VJ
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Cases

/-! # Corollary 11.17: bit lengths and steps -/

public section

namespace QL

open Matrix Module Euclid Alg

variable {Γ : Ctx} {r n k : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {τ : ∀ i, Fin (r i) → ℚ} {γ : Γ.ι → ℚ}

private theorem Poly.firstPair {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} {Y : ∀ i, List (Submodule ℤ (Fin (r i) → ℤ))}
    (hG : Poly Γ G) (hY : Poly Γ Y) :
    Poly Γ fun i => (((QL.termPairs (Y i)).getD 0 (⊥, ⊥)).det (G i), ((QL.termPairs (Y i)).getD 0 (⊥, ⊥)).rank) :=
  have pair : Poly Γ fun i => (QL.termPairs (Y i)).getD 0 (⊥, ⊥) := by poly
  .mk (by poly [TermPair.det]) (pair.pair_rank hG.enum_of_matrix.un).toPoly

/-- Proof of Corollary 11.17: `ϱ²` has at most `(J β)^C` bits. -/
theorem Poly.gapTask {D : Γ.ι → ℚ} {g J : Γ.ι → ℕ} (hD : Poly Γ D) (hg : PolyU Γ g) (hγ : Poly Γ γ)
    (hJ : PolyU Γ J) : Poly Γ fun i => gapTask.run (D i, g i, γ i, J i) := by
  change Poly Γ fun i => gapRadiusSq _ _ (γ i) _
  poly [gapRadiusSq]

variable (hn : PolyU Γ n) (hq : Poly Γ q) (hτ : Poly Γ τ) (hγ : Poly Γ γ) (hv : ∀ i, (q i).Valid (n i) (k i))
  (h1 : ∀ i, 1 < γ i)
include hn hq hτ hγ hv h1

omit hτ in
/-- The instructions before Construction 11.13. -/
private theorem Feas.radiusBelow (hJ : PolyU Γ fun i => leastListIndex (γ i)) :
    Feas Γ (fun _ => filtAns) fun i => radiusBelow (n i) (q i) (γ i) := by
  refine bind (.askGiven hn.toPoly hq fun i => (hv i).posDef) ?_
  enter Y hY answer
  keep pair := .firstPair (Given.poly_G hq) hY
  keep index := searchJ hγ h1 hJ, fun i => sure_searchJ (h1 i)
  have rank := PolyU.of_le pair.snd hq.given_rank fun _ => (Nat.sub_le ..).trans (finrank_le_dim _)
  keep radius := .gapTask pair.fst rank hγ (.of_bd index hJ.bd)
  exact .pure (radius.mk index)

/-- Corollary 11.17: the queries have at most `(J β)^C` bits; they are those of the text that ends before the
instructions 6 and 7. -/
theorem decodeBelow_asks_small (hJ : PBd Γ fun i => leastListIndex (γ i)) :
    Small (Γ := Γ) (fun _ => FiltQuery) fun i x =>
    (decodeBelow (n i) (q i) (τ i) (γ i)).Asked filtAns x := by
  have found (p : (Γ.ext _ fun i => Out filtAns (radiusBelow (n i) (q i) (γ i))).ι) := sure_radiusBelow (h1 _) _ p.2.2
  have loop := Feas.decodeLoop hn.weaken hq.weaken hτ.weaken Poly.var.fst Poly.var.snd (fun p => hv p.1)
    (fun p => (found p).1) fun p => (vJLt_leastJ (h1 p.1)).1.trans_eq (found p).2.symm
  have both : Feas Γ (fun _ => filtAns) fun i =>
      (radiusBelow (n i) (q i) (γ i)).bind fun x => decodeLoop (n i) (q i) (τ i) x.1 x.2 :=
    (Feas.radiusBelow hn hq hγ hv h1 (hγ.un_leastJ h1 hJ)).bind loop
  refine both.asks.imp fun i _ small x asked => small x ?_
  obtain first | ⟨y, hy, decoding | ⟨_, -, ⟨⟩⟩⟩ := asked
  exacts [.inl first, .inr ⟨y, hy, decode_asked_iff.1 decoding⟩]

/-- Corollary 11.17, the steps: those of Construction 11.13, up to a factor `(J β)^C`. -/
theorem Paced.decodeBelow (hJ : PBd Γ fun i => leastListIndex (γ i)) :
    Paced Γ (fun _ => []) (fun i => decodeSteps (r i) (leastListIndex (γ i)))
    (fun i => decodeSteps (r i) (leastListIndex (γ i)))
      (fun _ => filtAns) fun i => decodeBelow (n i) (q i) (τ i) (γ i) := by
  refine .bindFeas ((Feas.radiusBelow hn hq hγ hv h1 (hγ.un_leastJ h1 hJ)).brisk ⟨_, hJ.add (.const 1), fun i => ?_⟩)
    (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) ?_
  · exact (Laws.fn_le_const (S := filtSig) fun _ _ => wp_searchJ (h1 i)).trans_eq (by push_cast; simp [add_comm])
  let Δ := Γ.ext _ fun i => (radiusBelow (n i) (q i) (γ i)).Out filtAns
  have found (p : Δ.ι) := sure_radiusBelow (h1 _) _ p.2.2
  have decoded := Paced.decode hn.weaken hq.weaken hτ.weaken Poly.var.fst
    (Poly.var.snd.congr fun p => (found p).2) (fun p : Δ.ι => hv p.1) (fun p => (found p).1)
    fun p => (vJLt_leastJ (h1 p.1)).1
  refine (decoded.map (f := fun (p : Δ.ι) y => (p.2.1.1, y.elim id fun _ => [])) ((Lng.small Poly.var.fst.weaken).mk
    (decoded.var.sumElim id fun _ => .small .nil))).congr fun p => ?_
  rw [(found p).2]
  rfl

/-- The same where `2^((J+1)²)` is polynomially bounded. -/
theorem Feas.decodeBelow {pace : Pace} (h2 : PBd Γ fun i => 2 ^ (leastListIndex (γ i) + 1) ^ 2) :
    Feas Γ (fun _ => filtAns) fun i => decodeBelow (n i) (q i) (τ i) (γ i) :=
  have hJ := (hγ.un_leastJ_of_two_pow h1 h2).bd
  have valid i : (QL.decodeBelow (n i) (q i) (τ i) (γ i)).Asks filtAns fun x => x.q.G.PosDef :=
    (decodeBelow_asks (hv i).realizes ((hv i).realizes.isModLat (hv i)) (h1 i)).mono fun _ h =>
      h.elim (· ▸ (hv i).posDef) (·.1.posDef)
  have flat : Feas Γ (fun _ => filtAns) fun i => QL.decodeBelow (n i) (q i) (τ i) (γ i) :=
    (Paced.decodeBelow hn hq hτ hγ hv h1 hJ).toFeas (h2.of_le fun _ => decodeSteps_le)
      (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) (.filtrationOf (by poly) fun p => valid _ _ p.2.2)
  { flat with queries := decodeBelow_asks_small hn hq hτ hγ hv h1 hJ }

end QL
