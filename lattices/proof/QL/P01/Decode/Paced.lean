/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Decode.Time
import QL.Run.Long.Library.Beads.Sort
public import QL.Run.Long.Paced.Calls
import QL.Run.Long.Paced.Loops
import QL.Algo.Lattice.Given.Sizes
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Cases
public import QL.Algo.Lattice.Rat.GsList
import QL.Algo.Lattice.Routines
import QL.Poly.Tactic.Reuse.Keep
public import QL.Algo.Lattice.Given.Enc
public import QLStatement.P01.Text.Decoding.Lists

/-! # Theorem 11.14(b): at most `2^((J+1)²) β^C` steps -/

public section

namespace QL

open Matrix Module Euclid Alg

/-! ## The enumeration takes time linear in the number of candidates -/

section
variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {n b N T : Γ.ι → ℕ} {M : Γ.ι → ℕ∞} {c R : Γ.ι → ℚ}
  {G : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, Fin (n i) → ℚ}

/-- The center is computed once, not for each candidate. -/
private theorem Beads.intsNear (hc : Poly Γ c) (hR : Poly Γ R) (le : ∀ i, 2 * ⌈R i⌉₊ + 3 ≤ T i) (hM : Fit Γ M T) :
    Beads Γ V T M fun i => intsNear (c i) (R i) :=
  have scan i : 2 * ⌈R i⌉₊.sqrt + 3 ≤ T i := le_trans (by gcongr; exact Nat.sqrt_le_self _) (le i)
  (Bead.of_poly hc).givenBeads fun hc =>
    (((range (by poly) (Fit.refl.of_le scan) (hM.of_le scan)).weaken.map (by poly)).filter (by poly))

variable (hG : Poly Γ G) (hx : Poly Γ x) (hR : Poly Γ R) (hμ : Poly Γ fun i => of (gsMu (G i)))
  (hρ : Poly Γ fun i k => R i / gsSq (G i) k)
include hG hx hμ hρ

private theorem Beads.gsStep {k : ∀ i, Fin (n i)} {L : ∀ i, List (Fin (n i) → ℤ)} (h0 : ∀ i k, gsSq (G i) k ≠ 0)
    (hk : Poly Γ k)
    (hL : Beads Γ V T (fun i => T i) L) (hb : ∀ i, R i / gsSq (G i) (k i) ≤ b i) (wide : ∀ i, 2 * b i + 3 ≤ T i)
    (le : ∀ i, (L i).length * (2 * b i + 3) ≤ T i) :
    Beads Γ V T (fun i => T i) fun i => gsStep (G i) (x i) (R i) (k i) (L i) := by
  have candidates i : 2 * ⌈R i / gsSq (G i) (k i)⌉₊ + 3 ≤ 2 * b i + 3 := by have := Nat.ceil_le.2 (hb i); omega
  have center : Poly (Γ.ext _ fun i z => z ∈ L i) fun p =>
      x p.1 (k p.1) + gsCenter (G p.1) (fun j => p.2.1 j - x p.1 j) (k p.1) :=
    (hx.weaken.app hk.weaken).rat_add (.gsCenter_of_column hG.weaken (fun _ => h0 _) (by poly)
      ((hμ.weaken.weaken.matrix_app .var).app hk.weaken⁺))
  have radius : Poly (Γ.ext _ fun i z => z ∈ L i) fun p => R p.1 / gsSq (G p.1) (k p.1) := hρ.weaken.app hk.weaken
  refine hL.flatMapEach (c := fun i _ => 2 * b i + 3)
    ((intsNear center radius (fun p => candidates p.1) (Fit.refl.of_le fun p => wide p.1)).map (by poly))
    (Fit.refl.of_le fun i => by simpa using le i) (Fit.refl.of_le fun i => le_trans ?_ (le i))
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * b i + 3) (List.forall_mem_map.2 fun z _ => ?_)).trans_eq (by simp)
  exact (List.length_map _).trans_le ((length_intsNear_le ..).trans (candidates i))

variable {ans : Γ.ι → AllowedAnswers filtSig} (h0 : ∀ i k, gsSq (G i) k ≠ 0) (hb : ∀ i k, R i / gsSq (G i) k ≤ b i)
  (hl : ∀ i, ∀ k ≤ n i, (gsPart (G i) (x i) (R i) k).length ≤ N i) (le : ∀ i, (N i + 1) * (2 * b i + 3) ≤ T i)
  (lg : PBd Γ fun i => (T i).log2)
include hR h0 hb hl le lg

/-- At most `N` families of coordinates occur at each index, and at most `2 b + 3` candidates are tested for each. -/
private theorem Paced.rounds : Paced Γ V T (fun i => T i) ans fun i => enumerateNear (G i) (x i) (R i) := by
  have hn : PolyU Γ n := hG.enum_of_matrix.un
  have indices : Poly Γ fun i => (List.finRange (n i)).reverse := by poly
  have start : Poly Γ fun i => [(0 : Fin (n i) → ℤ)] := by poly
  let Before i (u : List (Fin (n i))) families := families = gsPart (G i) (x i) (R i) (n i - u.length)
  refine .forEach Before (fun i _ => T i) (fun _ => (gsPart_top ..).symm)
    (fun _ _ _ _ _ e before => .step (before ▸ (gsPart_round e).2)) (.small indices) (.small start) ?_
    ((Fit.refl.mul hn.bd).of_le fun i => by simp)
  let Δ := Γ.hid (fun i => Fin (n i) × List (Fin (n i) → ℤ)) fun i p =>
    ∃ u v, (List.finRange (n i)).reverse = u ++ p.1 :: v ∧ Before i u p.2
  have part (p : Δ.ι) : ∃ k ≤ n p.1, p.2.1.val.2 = gsPart (G p.1) (x p.1) (R p.1) k :=
    have ⟨_, _, _, before⟩ := p.2.2
    ⟨_, Nat.sub_le .., before⟩
  have few (p : Δ.ι) : p.2.1.val.2.length ≤ N p.1 := have ⟨k, hk, e⟩ := part p; e ▸ hl _ k hk
  have earlier : Beads Δ (fun p => enc p.2.1.val.2 :: V p.1) (fun p => T p.1) (fun p => T p.1) fun p => p.2.1.val.2 :=
    .var (Small.mem_gsPart hG h0 hx hR).weaken .refl .refl lg.weaken fun p =>
      ⟨(few p).trans (by nlinarith [le p.1]), fun z hz => have ⟨k, hk, e⟩ := part p; ⟨k, hk, e ▸ hz⟩⟩
  have index : Bead Δ (fun p => enc p.2.1.val.1 :: enc p.2.1.val.2 :: V p.1) (fun p => T p.1) (fun p => T p.1)
      fun p => p.2.1.val.1 := .var ((PolyEnum.fin hn).small.weaken.leafCount_le fun _ => trivial)
  have below := earlier.tail (v := fun p => enc p.2.1.val.1)
  refine stepLong _ (index.givenBeads fun hk => ?_).lng
  exact below.weaken.gsStep hG.weaken⁺ hx.weaken⁺ hμ.weaken⁺ hρ.weaken⁺ (fun _ => h0 _) hk
    (fun _ => hb ..) (fun p => by nlinarith [le p.1.1])
    fun p => (Nat.mul_le_mul_right _ ((few p.1).trans (Nat.le_succ _))).trans (le p.1.1)

omit hμ hρ in
/-- The Gram matrix, the projection and the Gram-Schmidt numbers are computed once. -/
private theorem Paced.families : Paced Γ V T (fun i => T i) ans fun i => enumerateNear (G i) (x i) (R i) := by
  refine .let_ (f := fun i _ => enumerateNear (G i) (x i) (R i)) (hG.mk hx) ?_
  have given := (Poly.var (Γ := Γ) (P := fun i y => y = (G i, x i))).congr fun p => p.2.2
  have data : Poly (Γ.ext _ fun i y => y = (G i, x i)) fun p => (of (gsMu (G p.1)), fun k => R p.1 / gsSq (G p.1) k) :=
    (given.fst.gsTables fun _ => h0 _).share fun tables => tables.fst.mk (.lam given.fst.weaken.enum_of_matrix
      (hR.weaken.weaken.weaken.rat_div (tables.snd.weaken.app .var)))
  refine .let_ (Γ := Γ.ext _ fun i y => y = (G i, x i)) (f := fun p _ => enumerateNear (G p.1) (x p.1) (R p.1)) data ?_
  have numbers := (Poly.var (Γ := Γ.ext _ fun i y => y = (G i, x i))
    (P := fun p y => y = (of (gsMu (G p.1)), fun k => R p.1 / gsSq (G p.1) k))).congr fun p => p.2.2
  exact rounds given.fst.weaken given.snd.weaken hR.weaken⁺ numbers.fst numbers.snd (fun _ => h0 _)
    (fun _ => hb _) (fun _ => hl _) (fun _ => le _) lg.weaken⁺

end

/-- The output is a long list of short objects, whose members are rewritten, or else a short object. -/
theorem Paced.listOr {Γ : Ctx} {V T M} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {α α' β β' : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (α' i)] [∀ i, Enc (β i)]
    [∀ i, Enc (β' i)] {t : ∀ i, Alg (S i) (List (α i) ⊕ β i)} (h : Paced Γ V T M ans t) (f : ∀ i, α i → α' i)
    (g : ∀ i, β i → β' i) (lg : PBd Γ fun i => (T i).log2)
    (members : Small Γ α fun i a => ∃ l, (t i).Out (ans i) (.inl l) ∧ a ∈ l)
    (other : Small Γ β fun i b => (t i).Out (ans i) (.inr b)) (hf : Poly (Γ.all α) fun p => f p.1 p.2.1)
    (hg : Poly (Γ.all β) fun p => g p.1 p.2.1) :
    Lng (Γ.hid _ fun i => (t i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      fun p => p.2.1.val.map (·.map (f p.1)) (g p.1) := by
  refine h.var.sumElim (fun list => .inl ?_) fun short => .inr ?_
  · refine ((list.beads (members.weaken.weaken.mono ?_) lg.weaken⁺).map
      (hf.feed Ctx.Le.refl.ext.ext.ext .var fun _ => trivial)).lng
    exact fun p a mem => ⟨_, (congrArg _ p.2.2).mp p.1.2.2, mem⟩
  · exact ((Bead.of_small short other.weaken⁺ fun p => (congrArg _ p.2.2).mp p.1.2.2).app
      (hg.feed Ctx.Le.refl.ext.ext.ext .var fun _ => trivial)).lng

/-! ## The construction -/

variable {Γ : Ctx} {r g n k J : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ}
  {τ : ∀ i, Fin (r i) → ℚ} {R : Γ.ι → ℚ} {F : ∀ i, Submodule ℤ (Fin (r i + n i) → ℤ)} {x : ∀ i, Fin (r i) → ℤ}

/-- Instruction 7, if at most `2^(g (g + 3))` families of coordinates occur at each index. -/
private theorem Paced.enumerate {B : ∀ i, Matrix (Fin (g i)) (Fin (r i)) ℤ} {c : ∀ i, Fin (g i) → ℚ} {T : Γ.ι → ℕ}
    (hG : Poly Γ G) (hτ : Poly Γ τ) (hR : Poly Γ R) (hB : Poly Γ B) (gram : Poly Γ fun i => rowsGram (G i) (B i))
    (hx : Poly Γ x) (hc : Poly Γ c) (h0 : ∀ i, (rowsGram (G i) (B i)).PosDef)
    (h : ∀ i (k : Fin (g i)), R i ≤ 2 ^ (k : ℕ) * gsSq (rowsGram (G i) (B i)) k)
    (hl : ∀ i, ∀ k ≤ g i, (gsPart (rowsGram (G i) (B i)) (c i) (R i) k).length ≤ 2 ^ (g i * (g i + 3)))
    (le : ∀ i, 2 ^ (g i + 2) ^ 2 ≤ T i) (lg : PBd Γ fun i => (T i).log2) :
    Paced Γ (fun _ => []) T (fun i => T i) (fun _ => filtAns) fun i =>
      (enumerateNear (rowsGram (G i) (B i)) (c i) (R i)).bind fun families =>
        (Alg.step [11, 13, 7, 3] (nearAmong (G i) (τ i) (R i) (B i) (x i) families)).bind fun points =>
          .pure (.inl points : Decoding (r i)) := by
  have hb i (k : Fin (g i)) : R i / gsSq (rowsGram (G i) (B i)) k ≤ (2 ^ g i : ℕ) :=
    ((div_le_iff₀ (gsSq_pos (h0 i) k)).2 (h i k)).trans (by exact_mod_cast Nat.pow_le_pow_right two_pos k.2.le)
  have tests i : (2 ^ (g i * (g i + 3)) + 1) * (2 * 2 ^ g i + 3) ≤ 2 ^ (g i + 2) ^ 2 := by
    have families := Nat.one_le_two_pow (n := g i * (g i + 3))
    have candidates := Nat.one_le_two_pow (n := g i)
    calc _ ≤ (2 ^ (g i * (g i + 3)) * 2) * (2 ^ g i * 8) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have ne i := gsSq_ne_zero (h0 i)
  have stages := families (V := fun _ => []) (ans := fun _ => filtAns) gram hc hR ne hb hl
    (fun i => (tests i).trans (le i)) lg
  have last := stages.var.beads ((Small.mem_gsPart gram ne hc hR).weaken.mono fun p z hz =>
    ⟨0, Nat.zero_le _, by rwa [sure_enumerateNear _ p.2.2] at hz⟩) lg.weaken
  refine stages.bind (map ?points (Lng.inl (var ?points)))
  exact stepLong _ ((last.map (by poly)).filter (by poly)).lng

/-- The bound `2^((J+1)²)` of Step 4; the rank `g ≤ J - 1` of the enumeration is also at most `r`. -/
@[expose] def decodeSteps (r J : ℕ) : ℕ := 2 ^ (min J (r + 1) + 1) ^ 2

theorem decodeSteps_le {r J : ℕ} : decodeSteps r J ≤ 2 ^ (J + 1) ^ 2 :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.succ_le_succ (min_le_left ..)) 2)

theorem PBd.log2_decodeSteps (hr : PBd Γ r) : PBd Γ fun i => (decodeSteps (r i) (J i)).log2 :=
  ((hr.add (.const 2)).pow 2).of_le fun i => by
    rw [decodeSteps, Nat.log2_two_pow]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ (min_le_right ..)) 2

/-- Instruction 7 for a reduced basis `B` of `D` whose first vector is longer than `ϱ`. -/
private theorem Paced.seventh {D : ∀ i, Submodule ℤ (Fin (r i) → ℤ)}
    {B : ∀ i, Matrix (Fin (finrank ℤ (D i))) (Fin (r i)) ℤ} (hG : Poly Γ G) (hr : PolyU Γ r)
    (low : Low Γ G) (gram : Poly Γ fun i => rowsGram (G i) (B i))
    (hB : Poly Γ B) (hτ : Poly Γ τ) (hR : Poly Γ R) (hx : Poly Γ x) (hp : ∀ i, (G i).PosDef)
    (rank : ∀ i, finrank ℤ (D i) < J i) (reduced : ∀ i, B i = reducedBasis (G i) (D i))
    (far : ∀ i, R i < quad (G i) fun j => (firstRow (B i) j : ℚ)) :
    Paced Γ (fun _ => []) (fun i => decodeSteps (r i) (J i)) (fun i => decodeSteps (r i) (J i)) (fun _ => filtAns)
      fun i => (Alg.step [11, 13, 7, 1] ((rowsGram (G i) (B i))⁻¹ *ᵥ (B i).map (Int.cast : ℤ → ℚ) *ᵥ G i *ᵥ
        (τ i - fun j => (x i j : ℚ)))).bind fun c => (enumerateNear (rowsGram (G i) (B i)) c (R i)).bind fun families =>
          (Alg.step [11, 13, 7, 3] (nearAmong (G i) (τ i) (R i) (B i) (x i) families)).bind fun points =>
            .pure (.inl points : Decoding (r i)) := by
  keep center : Poly Γ fun i => (rowsGram (G i) (B i))⁻¹ *ᵥ ratM (B i) *ᵥ G i *ᵥ (τ i - ratV (x i)) := by poly
  obtain rfl := funext reduced
  exact enumerate hG hτ hR hB gram hx center
    (fun i => ((isGram_vecsOf (hp i)).rows (reducedBasis_spec (hp i) _).1).posDef)
    (fun i k => (lt_two_pow_mul_gsSq (hp i) _ (far i) k).le)
    (fun i _ hk => length_gsPart_le_families (hp i) (rank i) (far i) _ hk)
    (fun i => Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left
      (Nat.succ_le_succ (le_min (rank i) (Nat.succ_le_succ (finrank_le_dim _)))) 2)) (.log2_decodeSteps hr.bd)

/-- The test of instruction 6 and instruction 7, for the reduced basis `B` of `D`. -/
private theorem Paced.afterBasis {D : ∀ i, Submodule ℤ (Fin (r i) → ℤ)}
    {B : ∀ i, Matrix (Fin (finrank ℤ (D i))) (Fin (r i)) ℤ} (hn : PolyU Γ n) (hG : Poly Γ G)
    (hr : PolyU Γ r) (low : Low Γ G) (hB : Poly Γ B) (hτ : Poly Γ τ) (hR : Poly Γ R) (hF : Poly Γ F)
    (hp : ∀ i, (G i).PosDef) (rank : ∀ i, finrank ℤ (D i) < J i) (reduced : ∀ i, B i = reducedBasis (G i) (D i)) :
    Paced Γ (fun _ => []) (fun i => decodeSteps (r i) (J i)) (fun i => decodeSteps (r i) (J i)) (fun _ => filtAns)
      fun i => (Alg.step [11, 13, 6, 2] (rowsGram (G i) (B i))).bind fun Q =>
        (Alg.step [11, 13, 6, 3] (decide ((List.ofFn Q.diag).headD 0 ≤ R i))).bind fun short =>
          if short then .pure (.inr (ℤ ∙ firstRow (B i)) : Decoding (r i))
          else (Alg.step [11, 13, 7, 0] (basePoint (F i))).bind fun x₀ => (Alg.step [11, 13, 7, 1]
            (Q⁻¹ *ᵥ (B i).map (Int.cast : ℤ → ℚ) *ᵥ G i *ᵥ (τ i - fun j => (x₀ j : ℚ)))).bind fun c =>
              (enumerateNear Q c (R i)).bind fun families =>
                (Alg.step [11, 13, 7, 3] (nearAmong (G i) (τ i) (R i) (B i) x₀ families)).bind fun points =>
                  .pure (.inl points) := by
  classical
  keep gram := hG.rowsGram hB
  have hb : Poly _ fun i => firstRow (B i) := .list_headD hB.rows.ofFn_fun (by poly)
  refine step_let _ (by poly) (ite Poly.var.eq_true (pure hb.zspan_singleton.weaken.weakenSub.inr)
    (step_let _ (by poly) ?_))
  exact seventh hG.weaken.weakenSub.weaken hr.weaken.weakenSub.weaken low.weaken.weakenSub.weaken
    gram.weaken.weakenSub.weaken
    hB.weaken.weakenSub.weaken hτ.weaken.weakenSub.weaken hR.weaken.weakenSub.weaken .var (fun _ => hp _)
    (fun _ => rank _) (fun _ => reduced _) fun p => not_le.1 fun near =>
      p.1.2 (p.1.1.2.2.trans (decide_eq_true ((headD_diag_rowsGram ..).trans_le near)))

variable (hn : PolyU Γ n) (hq : Poly Γ q) (hτ : Poly Γ τ) (hR : Poly Γ R) (hJ : Poly Γ J)
  (hv : ∀ i, (q i).Valid (n i) (k i)) (h0 : ∀ i, 0 < R i) (h1 : ∀ i, 1 ≤ J i)
include hn hq hτ hR hJ hv h0 h1

/-- Step 4 of the proof of Theorem 11.14: instructions 6 and 7. -/
private theorem Paced.decodeLast {D} (hr : PolyU Γ r) (form : Low Γ fun i => (q i).G) (hF : Poly Γ F) (hM : Poly Γ D)
    (o : ∀ i, (decodeLoop (n i) (q i) (τ i) (R i) (J i)).Out filtAns (.inl (F i, D i))) :
    Paced Γ (fun _ => []) (fun i => decodeSteps (r i) (J i)) (fun i => decodeSteps (r i) (J i)) (fun _ => filtAns)
      fun i => decodeLast (n i) (q i) (τ i) (R i) (F i) (D i) := by
  have H i := (hv i).decodeData (h0 i) (h1 i)
  have := fun i => (H i).neZero
  have hD i : finrank ℤ (D i) < J i :=
    have ⟨passed, meet⟩ := passed_of_decodeLoop (H i) (o i)
    meet ▸ (passed.last (Nat.lt_succ_self _)).2
  have hp i := (hv i).posDef
  have hG := Given.poly_G hq
  keep gram := hG.gramOf hM
  have pos i : (gramOf (q i).G (D i)).PosDef := ((isGram_vecsOf (hp i)).basisOf _).posDef
  have lll : Brisk _ (fun _ => filtAns) fun i => lllText (gramOf (q i).G (D i)) := feas_lllText gram pos
  refine bindFeas lll (fun _ => .none)
    (step_let _ (.matrix_mul (.const _) (.fin hr.weaken) .var hM.hnfOf.weaken) ?_)
  exact afterBasis hn.weaken⁺ hG.weaken⁺ hr.weaken⁺ form.weaken⁺ .var hτ.weaken⁺
    hR.weaken⁺ hF.weaken⁺ (fun _ => hp _) (fun _ => hD _) fun p =>
      p.2.2.trans (congrArg (· * hnfOf (D p.1.1)) (sure_lllText (pos p.1.1) _ p.1.2.2))

/-- Theorem 11.14(b), the steps: there are at most `2^((J+1)²) β^C` of them, for all answers of the oracle, a query
counting as one step. -/
theorem Paced.decode
    (hr : Known hq.given_rank := by poly) (form : Known (Low.of_poly (Given.poly_G hq)) := by poly)
    (action : Known (Low.of_poly (Given.poly_Z hq)) := by poly) :
    Paced Γ (fun _ => []) (fun i => decodeSteps (r i) (J i)) (fun i => decodeSteps (r i) (J i))
    (fun _ => filtAns) fun i => decode (n i) (q i) (τ i) (R i) (J i) :=
  have rounds i : (decodeLoop (n i) (q i) (τ i) (R i) (J i)).events (.on filtAns) ≤ (2 * (n i).log2 + 3 : ℕ) :=
    (decodeLoop_cost _ _ _ _ _ 1 1).trans_eq (by push_cast; ring)
  bindFeas ((Feas.decodeLoop hn hq hτ hR hJ hv h0 h1 hr form action).brisk
      ⟨_, by poly, rounds⟩) (fun _ _ _ => ⟨rfl, fun _ => rfl⟩)
    (sumCases .var (decodeLast hn.weaken.weaken hq.weaken.weaken hτ.weaken.weaken hR.weaken.weaken hJ.weaken.weaken
      (fun _ => hv _) (fun _ => h0 _) (fun _ => h1 _) (Poly.weaken (Poly.weaken hr))
      (Low.le form Ctx.Le.refl.ext.ext) Poly.var.fst Poly.var.snd
      fun ⟨⟨_, y, o⟩, _, c⟩ => (show y = _ from c) ▸ o)
    (pure .var))

end QL
