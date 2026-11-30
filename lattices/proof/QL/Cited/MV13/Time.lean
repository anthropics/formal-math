/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Paced.Loops
public import QL.Run.Long.Library.Lines
import QL.Algo.Lattice.Rat.Sizes
import QL.Data.Sizes.Rules
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Rat.Reduce
public import QL.Data.Matrix.Format
public import QL.Text.Alg.Course.Meets
public import QL.Run.Short.Lists
import QL.Algo.Lattice.Routines
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Cases
public import QL.Cited.MV13.Correct
import QL.Text.Alg.Value.Compute
import QL.Data.Matrix.Det

/-! # Time and memory of the algorithms of Micciancio and Voulgaris, up to polynomial factors

Lists of lattice vectors are long and lie on tapes; single vectors and forms are short. -/

public section

/-! ## Norms, ratios and sizes of integer vectors in polynomial time -/

namespace QL.Voronoi

open Matrix

variable {Γ : Ctx} {n : Γ.ι → ℕ} {Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, Fin (n i) → ℤ}

@[poly] theorem poly_quadZ (hQ : Poly Γ Q) (hx : Poly Γ x) : Poly Γ fun i => quadZ (Q i) (x i) := hQ.quad hx.fun_intCast

derive_poly ratio

derive_poly unitVec digits given unary n

/-- Integer vectors of bounded norm are small. -/
theorem small_quadZ (hQ : Poly Γ Q) (hp : ∀ i, (Q i).PosDef) {r : Γ.ι → ℚ} (hr : Poly Γ r)
    (hn : PBd Γ n := hQ.un_dim.bd) : Small Γ (fun i => Fin (n i) → ℤ) fun i x => quadZ (Q i) x ≤ r i :=
  .shortInt hn (.inv_of_poly hQ) hp (.of_poly hr)

end QL.Voronoi

/-! ## The texts call no oracle -/

namespace QL.MV13

open Voronoi Alg

variable {S S' : Interface} {h : ∀ q : S.Query, Alg S' (S.Answer q)} {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℚ}
  {V : List (Fin n → ℤ)} {t : Fin n → ℤ} {k : Fin n} {cell : Alg S (List (Fin n → ℤ))}

private theorem subst_cvpp2 : (cvpp2 Q V t).subst h = cvpp2 Q V t := rfl

private theorem subst_cvpp : (cvpp Q V t).subst h = cvpp Q V t := by
  refine congrArg (Alg.loop · t) (funext fun t => ?_)
  simp [cvppBody, subst, apply_ite (subst h), subst_cvpp2]

private theorem subst_rankReduce {g} : (rankReduce Q g k t (cvpp Q V)).subst h = rankReduce Q g k t (cvpp Q V) := by
  have body {b τ₂ α β s} : (rankBody Q t b τ₂ α β (cvpp Q V) s).subst h = rankBody Q t b τ₂ α β (cvpp Q V) s := by
    simp [rankBody, subst, apply_ite (subst h), subst_cvpp]
  simp [rankReduce, rankLoop, subst, body]

theorem subst_vRelevant {g} : (vRelevant Q g k V).subst h = vRelevant Q g k V := by
  simp [vRelevant, subst, subst_collect, subst_rankReduce]

theorem subst_vRelevantFast {g} : (vRelevantFast Q g k V).subst h = vRelevantFast Q g k V := by
  have relax {u y s} : (relaxBody Q k u y s).subst h = relaxBody Q k u y s := rfl
  have improve {t T} : (improveBody Q (k + 1) t T).subst h = improveBody Q (k + 1) t T := rfl
  have round s : (enumBody Q k V s).subst h = enumBody Q k V s := by
    refine congrArg (Alg.bind _) (funext ?_)
    rintro (_ | u) <;> simp [subst, subst_forEach, relax]
  have inner {t} : (vEnum Q k V t).subst h = vEnum Q k V t := by simp [vEnum, subst, subst_cvpp, round]
  refine congrArg (Alg.loop · _) (funext fun s => ?_)
  simp [layerBody, subst, subst_forEach, apply_ite (subst h), inner, improve]

private theorem subst_vFilter : (vFilter Q V).subst h = vFilter Q V := subst_forEach ..

theorem subst_voronoiCell {pre : Alg S (Matrix (Fin n) (Fin n) ℤ)} {rel rel'}
    (e : ∀ G g k V, (rel G g k V).subst h = rel' G g k V) :
    (voronoiCell Q pre rel).subst h = voronoiCell Q (pre.subst h) rel' := by
  have body {G g} {k : Fin n} {V} : (cellBody G (rel G g) k V).subst h = cellBody G (rel' G g) k V := by
    simp [cellBody, subst, e, subst_vFilter]
  simp [voronoiCell, subst, subst_forEach, body]

private theorem subst_lllText : (lllText Q).subst h = lllText Q := by
  have pass (x : LLL.Data n ℚ × ℕ) : (LLL.pass x).subst h = LLL.pass x := by
    simp [LLL.pass, LLL.cases, subst, apply_ite (subst h), apply_dite (subst h), subst_forEach]
  simp [lllText, lllTextInt, LLL.text, LLL.run, LLL.initial, LLL.orthogonalize, subst, subst_forEach, pass]
  rfl

theorem subst_basicCell : (basicCell Q).subst h = basicCell Q :=
  (subst_voronoiCell fun _ _ _ _ => subst_vRelevant).trans (congrArg (voronoiCell Q · _) subst_lllText)

theorem subst_svp : (svp Q cell).subst h = svp Q (cell.subst h) := rfl

theorem subst_cvp {x : Fin n → ℚ} : (cvp Q cell x).subst h = cvp Q (cell.subst h) x := by
  have last {V} : (cvpFrom Q x V).subst h = cvpFrom Q x V := by simp [cvpFrom, subst, subst_cvpp]
  simp [cvp, subst, last]

end QL.MV13

namespace QL.MV13

open Voronoi Matrix Poly Pointwise
open Alg (Sure step)

variable {Γ : Ctx} {B : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T C D n k h : Γ.ι → ℕ} {S : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {L : ∀ i, Submodule ℤ (Fin (n i) → ℤ)} {V U : ∀ i, List (Fin (n i) → ℤ)}
  {t b : ∀ i, Fin (n i) → ℤ}

/-- A positive definite form that is computed in polynomial time; its format has a bound of its own. -/
structure GivenForm (Γ : Ctx) {n : Γ.ι → ℕ} (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ) : Prop where
  format : Square Γ n
  poly : Poly Γ Q
  pos : ∀ i, (Q i).PosDef

section Rules

variable {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop}

local_rules [weaken, weakenSub] GivenForm

theorem GivenForm.places (hQ : GivenForm Γ Q) : PolyEnum Γ fun i => Fin (n i) := hQ.format.places hQ.poly

theorem GivenForm.rank (hQ : GivenForm Γ Q) : PolyU Γ n := hQ.places.un

theorem GivenForm.index (hQ : GivenForm Γ Q) {k : ∀ i, Fin (n i)} (hk : Poly Γ k) : PolyU Γ fun i => (k i).1 :=
  .of_le hk.fin_val hQ.rank fun i => (k i).2.le

theorem GivenForm.small (hQ : GivenForm Γ Q) {r : Γ.ι → ℚ} (hr : Poly Γ r) :
    Small Γ (fun i => Fin (n i) → ℤ) fun i x => quadZ (Q i) x ≤ r i :=
  small_quadZ hQ.poly hQ.pos hr hQ.rank.bd

/-- The form in another basis. -/
theorem GivenForm.rowsGram (hQ : GivenForm Γ Q) {U : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (hU : Poly Γ U)
    (unit : ∀ i, IsUnit (U i).det) : GivenForm Γ fun i => rowsGram (Q i) (U i) :=
  have low := (Low.of_poly hQ.poly).gramQ (Low.of_poly hU).intCast hQ.places.card_bd
  ⟨hQ.format, low.sized (.const 1) hQ.format (hQ.poly.rowsGram hU hQ.places hQ.places),
    fun i => posDef_rowsGram (hQ.pos i) (unit i).ne_zero⟩

/-- The Gram-Schmidt data. -/
theorem GivenForm.ortho (hQ : GivenForm Γ Q) : Poly Γ fun i => ortho (Q i) :=
  hQ.poly.gsTables (fun i => gsSq_ne_zero (hQ.pos i)) hQ.places hQ.format.cells

/-- A measure that falls pays for a round of cost `c`. -/
theorem pays {m m' : ℕ} (lt : m' < m) (c : ℕ) : (m' + 1) * (c + 1) + c < (m + 1) * (c + 1) := by
  nlinarith

theorem fitAll_list (small : Small Γ α P) (hM : Fit Γ M D) :
    FitAll Γ M (fun i => List (α i)) fun i o => o.length ≤ D i ∧ ∀ y ∈ o, P i y :=
  have ⟨_, hm, le⟩ := small
  .of_fit (hM.mul_right hm).succ fun i _ ⟨length, mem⟩ =>
    (leafCount_le_mul fun x hx => le i x (mem x hx)).trans (by gcongr)

theorem pays_last (m c : ℕ) : c < (m + 1) * (c + 1) := by nlinarith

theorem two_pow_le_four_pow (n : ℕ) : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n

private theorem le_basic (n : ℕ) : 4 ^ n ≤ 8 ^ n * 2 ^ ((n + 1) / 2) :=
  (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem two_pow_mul_succ_le (n : ℕ) : 2 ^ n * (2 ^ n + 1) ≤ 2 * 4 ^ n :=
  calc 2 ^ n * (2 ^ n + 1) ≤ 2 ^ n * (2 ^ n + 2 ^ n) := by gcongr; exact Nat.one_le_two_pow
    _ = 2 * 4 ^ n := by rw [show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n]; ring

end Rules

derive_poly zigzag layer

/-! ## CVP with preprocessing -/

section CVPP

variable (hQ : GivenForm Γ Q) (hV : Beads Γ B C M V) (covers : ∀ i, Covers (Q i) (L i) (V i)) (ht : Poly Γ t)
include hQ hV ht

private theorem bead_best : Bead Γ B C M fun i => best (Q i) (V i) (ratV (t i)) :=
  (hV.argmax (by poly)).app (f := fun _ o => o.getD 0) (by poly)

include covers

/-- [MV13, Lemma 4.1], the time `2ⁿ C`, where `C` (printed: `|V|`) is the time in which `V` is read. -/
private theorem paced_cvpp2 (valid : ∀ i, InCell (Q i) (L i) 2 (ratV (t i))) :
    Paced Γ B (fun i => 2 ^ n i * (C i + 1)) M ans fun i => cvpp2 (Q i) (V i) (t i) := by
  refine .resize ?_ ((hQ.small (poly_quadZ hQ.poly ht)).mono fun i y o =>
    (cvpp2_sure (hQ.pos i) (covers i) (valid i) y o).2) fun _ => .of_compute subst_cvpp2
  refine .loopSmall (fun i y => InCoset (Q i) (L i) (t i) 2 y ∧ quadZ (Q i) y ≤ quadZ (Q i) (t i)) (fun i _ => C i)
    (fun i y => ((shells (Q i) (L i) (t i) y).ncard + 1) * (C i + 1)) ht
    ((hQ.small (poly_quadZ hQ.poly ht)).mono fun _ _ h => h.2) (fun i => ⟨⟨.rfl, valid i⟩, le_rfl⟩)
    (fun i y y' ⟨inside, short⟩ o => ?_) (fun _ _ _ => pays_last ..) ?_ ((Fit.refl.mul (.const 2)).of_le fun i => ?_)
  · obtain ⟨next, shorter, fewer⟩ := cvpp2Body_sure (hQ.pos i) (covers i) inside _ o
    exact ⟨⟨next, shorter.le.trans short⟩, pays fewer _⟩
  · exact .step_bind var (.stepBead (bead_best hQ.weaken hV.weaken var) fun _ =>
      .step_share (by poly) fun inside => .pure (by poly))
  · rw [← mul_assoc, two_mul]
    gcongr
    exacts [ncard_shells_le (hQ.pos i), Nat.one_le_two_pow]

private theorem paced_cvppBody :
    Paced Γ B (fun i => 2 ^ n i * (C i + 1)) M ans fun i => cvppBody (Q i) (V i) (t i) := by
  have read : Fit Γ (fun i => (2 ^ n i * (C i + 1) : ℕ)) C :=
    Fit.refl.of_le fun _ => (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have ratio := (bead_best hQ hV ht).app (f := fun i v => ratio (Q i) (ratV (t i)) v) (by poly)
  refine .step_bind ht (.stepBead (ratio.mono read .refl) fun hα => .ite ((const 1).rat_lt hα) ?_ (.pure (by poly)))
  let Δ := (Γ.ext _ fun i x => x = maxRatio (Q i) (V i) (ratV (t i))).sub fun p =>
    1 < maxRatio (Q _) (V _) (ratV (t p.1))
  have largest : Poly Δ fun p => maxRatio (Q _) (V _) (ratV (t p.1.1)) := hα.weakenSub
  have factor : Poly Δ fun p => ⌈maxRatio (Q _) (V _) (ratV (t p.1.1)) / 2⌉ := (largest.rat_div (const 2)).rat_ceil
  have valid (p : Δ.ι) := inCell_half (hQ.pos _) (covers _) p.2
  refine .given (.small factor) factor.leafCount fun factor => ?_
  refine .stepBeads (hV.weaken.weakenSub.weaken.map
    (f := fun p v => ⌈maxRatio (Q _) (V _) (ratV (t p.1.1.1)) / 2⌉ • v) (by poly)) read.weaken⁺ fun scaled => ?_
  refine (paced_cvpp2 hQ.weaken⁺ scaled (fun p => (covers _).smul (valid p.1.1).1) ht.weaken⁺
    fun p => (valid p.1.1).2).bindSmall
      ((hQ.small (poly_quadZ hQ.poly ht)).weaken.weakenSub.weaken.weaken.mono fun p y o => ?_) (.pure var.inl)
  exact (cvpp2_sure (hQ.pos _) ((covers _).smul (valid p.1.1).1) (valid p.1.1).2 y o).2

/-- [MV13, Theorem 4.2], the time `2ⁿ C`, with `C` as in Lemma 4.1. -/
theorem paced_cvpp : Paced Γ B (fun i => 2 ^ n i * (C i + 1)) M ans fun i => cvpp (Q i) (V i) (t i) := by
  refine .given (.small ht) ht.leafCount ?_
  keep ht
  have calls : PBd Γ fun i => depth (Q i) (V i) (ratV (t i)) :=
    ((bead_best hQ hV ht).app (f := fun i v => UnaryNumber.mk ⌈ratio (Q i) (ratV (t i)) v⌉₊.size) (by poly)).short.of_le
      fun _ => by simp [leafCount, depth]
  refine .resize ?_ ((hQ.small (poly_quadZ hQ.poly ht)).mono fun i y o =>
    (cvpp_sure (hQ.pos i) (covers i) _ y o).le _ .rfl) fun _ => .of_compute subst_cvpp
  refine .loopSmall (fun i y => quadZ (Q i) y ≤ quadZ (Q i) (t i)) (fun i _ => 2 ^ n i * (C i + 1))
    (fun i y => (level (Q i) (L i) y + 1) * (2 ^ n i * (C i + 1) + 1)) ht (hQ.small (poly_quadZ hQ.poly ht))
    (fun _ => le_rfl) (fun i y y' short o => ?_) (fun _ _ _ => pays_last ..)
    (paced_cvppBody hQ.weaken hV.weaken (fun _ => covers _) var) ((Fit.scale (calls.add (.const 1))).of_le fun i => ?_)
  · obtain ⟨-, shorter, lower⟩ := cvppBody_sure (hQ.pos i) (covers i) _ o
    exact ⟨shorter.trans short, pays lower _⟩
  · gcongr
    exact level_le_depth (hQ.pos i) (covers i)

end CVPP

omit [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] in
theorem small_of_sure (hQ : GivenForm Γ Q) (ht : Poly Γ t) {text : ∀ i, Alg (S i) (Fin (n i) → ℤ)}
    (sure : ∀ i, Sure (ans i) (text i) (ShortestIn (quadZ (Q i)) (L i) (t i))) :
    Small Γ (fun i => Fin (n i) → ℤ) fun i => (text i).Out (ans i) :=
  (hQ.small (poly_quadZ hQ.poly ht)).mono fun i y o => (sure i y o).le _ .rfl

private theorem paced_cvpFrom {x : ∀ i, Fin (n i) → ℚ} (hQ : GivenForm Γ Q) (hV : Beads Γ B (fun i => 2 ^ n i) M V)
    (covers : ∀ i, Covers (Q i) ⊤ (V i)) (hT : Fit Γ (fun i => T i) fun i => 4 ^ n i) (hx : Poly Γ x) :
    Paced Γ B T M ans fun i => cvpFrom (Q i) (x i) (V i) := by
  have scaled i := (covers i).smul (Int.natCast_pos.2 (Finset.prod_pos (s := .univ) fun j _ => (x i j).den_pos))
  have time i := two_pow_mul_succ_le (n i)
  unfold cvpFrom
  keep denominator : Poly Γ fun i => ((∏ j, (x i j).den : ℕ) : ℤ) := by poly
  keep target : Poly Γ fun i j => (((∏ j, (x i j).den : ℕ) : ℤ) * x i j).num := by poly
  refine .stepBeads (hV.map (by poly)) (hT.of_le fun _ => two_pow_le_four_pow _) fun list => ?_
  exact ((paced_cvpp hQ.weaken list (fun _ => scaled _) target.weaken).monoT
    ((hT.mul (.const 2)).of_le time).weaken).bindSmall
      (small_of_sure hQ.weaken target.weaken fun _ => cvpp_sure (hQ.pos _) (scaled _) _) (.stepEnd (.of_poly (by poly)))

/-! ## Rank reduction -/

section Rank

variable {τ₂ α β : Γ.ι → ℚ} {cvp : ∀ i, (Fin (n i) → ℤ) → Alg (S i) (Fin (n i) → ℤ)} (hQ : GivenForm Γ Q)
  (ht : Poly Γ t) (sure : ∀ i x, Sure (ans i) (cvp i x) (ShortestIn (quadZ (Q i)) (L i) x))
  (call : Paced (Γ.all fun i => Fin (n i) → ℤ) (fun p => B p.1) (fun p => D p.1) (fun p => M p.1) (fun p => ans p.1)
    fun p => cvp p.1 p.2.1)
include hQ ht sure call

private theorem paced_rankBody {s : ∀ i, ℕ × (Fin (n i) → ℤ)} (hb : Poly Γ b) (hτ : Poly Γ τ₂) (hα : Poly Γ α)
    (hβ : Poly Γ β) (hs : Poly Γ s) :
    Paced Γ B D M ans fun i => rankBody (Q i) (t i) (b i) (τ₂ i) (α i) (β i) (cvp i) (s i) := by
  have best : Poly Γ fun i => quadZ (Q i) (s i).2 := poly_quadZ hQ.poly hs.snd
  unfold rankBody
  keep index : Poly Γ fun i => layer (α i) (s i).1 := by poly
  keep length : Poly Γ fun i => (layer (α i) (s i).1 + α i) ^ 2 * β i + τ₂ i := by poly
  refine .given (.small best) best.leafCount ?_
  keep best
  have target : Poly Γ fun i => t i + layer (α i) (s i).1 • b i := by poly
  have found : Paced Γ B D M ans fun i => cvp i (t i + layer (α i) (s i).1 • b i) :=
    call.feed .refl target fun _ => trivial
  refine .ite (by poly) ?_ (.pure (by poly))
  refine found.weakenSub.bindSmall (small_of_sure hQ target fun _ => sure _ _).weakenSub ?_
  exact .step_share (by poly) fun better => .pure (by poly)

/-- [MV13, Lemma 4.7], the time `(h + 1) (D + 1)` for any `h > 2μ / ‖b*‖`; a call of `cvp` takes the
time `D`. -/
private theorem paced_rankLoop (hb : Poly Γ b) (hτ : Poly Γ τ₂) (hα : Poly Γ α) (hβ : Poly Γ β) (hh : Poly Γ h)
    (H : ∀ i, Layered (Q i) (L i) (t i) (b i) (τ₂ i) (α i) (β i) (h i)) :
    Paced Γ B (fun i => (h i + 1) * (D i + 1)) M ans fun i =>
      rankLoop (Q i) (t i) (b i) (τ₂ i) (α i) (β i) (cvp i) := by
  refine .given (.small hb) hb.leafCount ?_
  keep hb
  refine .given (.small hβ) hβ.leafCount ?_
  keep hβ
  refine .given (.small ht) ht.leafCount ?_
  keep ht
  refine .loopSmall (fun i s => Seen (Q i) (L i) (t i) (b i) (α i) s ∧ s.1 ≤ h i) (fun i _ => D i)
    (fun i s => (h i - s.1 + 1) * (D i + 1)) ((const 0).mk ht)
    (((Small.nat_le hh).prod (hQ.small (poly_quadZ hQ.poly ht))).mono fun _ _ h => ⟨h.2, h.1.short⟩)
    (fun _ => ⟨seen_start, Nat.zero_le _⟩) (fun i s s' hs o => ?_) (fun _ _ _ => pays_last ..) ?_ .refl
  · obtain ⟨seen, next, lt⟩ := rankBody_sure (H i) hs.1 (sure i) _ o
    exact ⟨⟨seen, by omega⟩, pays (by omega) _⟩
  · exact paced_rankBody hQ.weaken ht.weaken (fun _ => sure _) (call.le Ctx.Le.refl.ext.all) hb.weaken hτ.weaken
      hα.weaken hβ.weaken var

end Rank

@[poly]
private theorem paced_rankReduce {k : ∀ i, Fin (n i)} (hQ : GivenForm Γ Q) (reduced : ∀ i, IsLLL (Q i)) (hk : Poly Γ k)
    (hg : Poly Γ fun i => ortho (Q i)) (hV : Beads Γ B C M V)
    (covers : ∀ i, Covers (Q i) ((2 : ℤ) • unitFlag _ (k i)) (V i)) (ht : Poly Γ t) (mem : ∀ i,
    t i ∈ unitFlag _ (k i + 1)) :
    Paced Γ B (fun i => (2 ^ (((k i).1 + 2) / 2) + 1) * (2 ^ n i * (C i + 1) + 1)) M ans fun i =>
      rankReduce (Q i) (ortho (Q i)) (k i) (t i) (cvpp (Q i) (V i)) := by
  have rank := hQ.rank
  have index := hQ.index hk
  have coord : Poly (Γ.all fun i => Fin (n i)) fun p => gsCoord (ortho (Q p.1)) (t p.1) p.2.1 := by poly [gsCoord]
  have offset : Poly Γ fun i => perpSq (ortho (Q i)) (k i) (t i) := by poly [perpSq]
  have position : Poly Γ fun i => gsCoord (ortho (Q i)) (t i) (k i) / 2 := by poly
  have call := paced_cvpp (Γ := Γ.all fun i => Fin (n i) → ℤ) (ans := fun p => ans p.1) hQ.weaken hV.weaken
    (fun _ => covers _) var
  refine .resize ?_ (small_of_sure hQ ht fun i => rankReduce_sure (hQ.pos i) (k i)
    (cvpp_sure (hQ.pos i) (covers i))) fun _ => .of_compute subst_rankReduce
  unfold rankReduce
  keep offset
  keep position
  exact paced_rankLoop hQ ht (fun i => cvpp_sure (hQ.pos i) (covers i)) call (by poly) offset position (by poly)
    (by poly) fun i => layered (hQ.pos i) (reduced i) (k i) (mem i)

/-- The loop of VRelevant over the cosets. -/
private theorem paced_cosets {k : ∀ i, Fin (n i)} (hQ : GivenForm Γ Q) (reduced : ∀ i, IsLLL (Q i)) (hk : Poly Γ k)
    (data : Poly Γ fun i => ortho (Q i)) (hV : Beads Γ B (fun i => 2 ^ n i) M V)
    (doubled : ∀ i, Covers (Q i) ((2 : ℤ) • unitFlag _ (k i)) (V i)) (hM : Fit Γ M fun i => 2 ^ n i) :
    Paced Γ B (fun i => 8 ^ n i * 2 ^ ((n i + 1) / 2)) M ans fun i => Alg.collect (2 ^ ((k i).1 + 1)) fun c =>
      rankReduce (Q i) (ortho (Q i)) (k i) (digits (n i) c) (cvpp (Q i) (V i)) := by
  have rank := hQ.rank
  have index := hQ.index hk
  have classes (i) : 2 ^ ((k i).1 + 1) ≤ 2 ^ n i := Nat.pow_le_pow_right two_pos (k i).2
  have coset : Poly (Γ.ext _ fun i c => c < 2 ^ ((k i).1 + 1)) fun p => digits (n p.1) p.2.1 :=
    digits.poly var rank.weaken
  refine .collect (D := fun i => (2 ^ (((k i).1 + 2) / 2) + 1) * (2 ^ n i * (2 ^ n i + 1) + 1)) (by poly)
    (.given (.small coset) coset.leafCount fun target => paced_rankReduce hQ.weaken⁺ (fun _ => reduced _) hk.weaken⁺
      data.weaken⁺ hV.weaken⁺ (fun _ => doubled _) target fun p => digits_mem_unitFlag p.1.2.2)
    ((Fit.refl.mul (.const 7)).of_le fun i => ?_)
    (fitAll_list ((hQ.small (r := fun i => (Q i).trace) (by poly)).mono ?_) (hM.of_le classes))
  · have layers : 2 ^ (((k i).1 + 2) / 2) ≤ 2 ^ ((n i + 1) / 2) :=
      Nat.pow_le_pow_right two_pos (by have := (k i).2; omega)
    have cube : 8 ^ n i = 2 ^ n i * (2 ^ n i * 2 ^ n i) := by rw [← mul_pow, ← mul_pow]; rfl
    have calls : 2 ^ (((k i).1 + 2) / 2) + 1 ≤ 2 * 2 ^ ((n i + 1) / 2) := by
      linarith [Nat.one_le_two_pow (n := (n i + 1) / 2)]
    have square : 1 ≤ 2 ^ n i * 2 ^ n i := Nat.mul_pos (by positivity) (by positivity)
    have call : 2 ^ n i * (2 ^ n i + 1) + 1 ≤ 3 * (2 ^ n i * 2 ^ n i) := by
      linarith [two_pow_mul_succ_le (n i), show 4 ^ n i = 2 ^ n i * 2 ^ n i from mul_pow 2 2 _]
    have product : 1 ≤ 2 ^ ((n i + 1) / 2) * (2 ^ n i * 2 ^ n i) := Nat.mul_pos (by positivity) square
    calc _ ≤ 2 ^ n i * (2 * 2 ^ ((n i + 1) / 2) * (3 * (2 ^ n i * 2 ^ n i)) + 1) :=
          Nat.mul_le_mul (classes i) (by gcongr)
      _ ≤ 2 ^ n i * (7 * (2 ^ ((n i + 1) / 2) * (2 ^ n i * 2 ^ n i))) := by gcongr; linarith
      _ = 7 * (8 ^ n i * 2 ^ ((n i + 1) / 2)) := by rw [cube]; ring
  · rintro i y ⟨c, hc, o⟩
    exact ((rankReduce_sure (hQ.pos i) (k i) (cvpp_sure (hQ.pos i) (doubled i)) y
      o).quadZ_le_sum_gsSq (hQ.pos i) (digits_mem_unitFlag hc)).trans (sum_gsSq_le_trace (hQ.pos i))

/-- [MV13, Lemma 4.8], the time `h 8ⁿ` with `h = 2^⌈n/2⌉`. -/
private theorem paced_vRelevant {k : ∀ i, Fin (n i)} (hQ : GivenForm Γ Q) (reduced : ∀ i, IsLLL (Q i)) (hk : Poly Γ k)
    (data : Poly Γ fun i => ortho (Q i)) (hV : Beads Γ B (fun i => 2 ^ n i) M V)
    (covers : ∀ i, Covers (Q i) (unitFlag _ (k i)) (V i)) (hM : Fit Γ M fun i => 2 ^ n i) :
    Paced Γ B (fun i => 8 ^ n i * 2 ^ ((n i + 1) / 2)) M ans fun i => vRelevant (Q i) (ortho (Q i)) (k i) (V i) :=
  .stepBeads (hV.map (f := fun _ v => (2 : ℤ) • v) (by poly))
    (Fit.refl.of_le fun _ => (two_pow_le_four_pow _).trans (le_basic _))
    fun doubled => paced_cosets hQ.weaken (fun _ => reduced _) hk.weaken data.weaken doubled
      (fun _ => (covers _).smul two_pos) hM.weaken

/-! ## The main algorithm -/

/-- The form and its Gram-Schmidt data are given; the list `V` of the relevant vectors in rank `k` can be read in time
`2ⁿ`. -/
structure GivenCell (Γ : Ctx) (B : Γ.ι → List BinaryTree) (M : Γ.ι → ℕ∞) {n : Γ.ι → ℕ}
    (Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ) (V : ∀ i, List (Fin (n i) → ℤ)) (k : ∀ i, Fin (n i)) : Prop where
  form : GivenForm Γ Q
  data : Poly Γ fun i => ortho (Q i)
  index : Poly Γ k
  list : Beads Γ B (fun i => 2 ^ n i) M V
  cell : ∀ i, Cell (Q i) (unitFlag _ (k i)) (V i)
  room : Fit Γ M fun i => 2 ^ n i

private theorem fitAll_relevant (hQ : GivenForm Γ Q) (hM : Fit Γ M fun i => 2 ^ n i) :
    FitAll Γ M _ fun i (V : List (Fin (n i) → ℤ)) => V.Nodup ∧ ∀ v ∈ V, IsRel (quadZ (Q i)) (unitFlag _ (k i)) v :=
  (fitAll_list (hQ.small (r := fun i => (Q i).trace) (by poly)) (hM.mul (.const 2))).mono fun i _ ⟨nodup, rel⟩ =>
    ⟨length_le_of_isRel (hQ.pos i) nodup rel, fun v hv => (rel v hv).quadZ_le_trace (hQ.pos i)⟩

/-- The newest long object is a list of relevant vectors. -/
private theorem beads_relevant (hQ : GivenForm Γ Q) (hM : Fit Γ M fun i => 2 ^ n i) (nodup : ∀ i, (V i).Nodup)
    (rel : ∀ i, ∀ v ∈ V i, IsRel (quadZ (Q i)) (unitFlag _ (k i)) v) :
    Beads Γ (fun i => enc (V i) :: B i) (fun i => 2 ^ n i) M V :=
  .var (hQ.small (r := fun i => (Q i).trace) (by poly)) (Fit.refl.mul (.const 2)) (hM.mul (.const 2))
    (PBd.log2_of_poly ((const 2).nat_mul ((const 2).nat_pow hQ.rank))) fun i =>
      ⟨length_le_of_isRel (hQ.pos i) (nodup i) (rel i), fun v hv => (rel i v hv).quadZ_le_trace (hQ.pos i)⟩

omit [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] in
/-- The output of VoronoiCell, as the newest long object. -/
private theorem beads_cell {cell : ∀ i, Alg (S i) (List (Fin (n i) → ℤ))} (hQ : GivenForm Γ Q)
    (hM : Fit Γ M fun i => 2 ^ n i) (sure : ∀ i, Sure (ans i) (cell i) (Cell (Q i) ⊤)) :
    Beads (Γ.hid _ fun i => (cell i).Out (ans i)) (fun p => enc p.2.1.val :: B p.1) (fun p => 2 ^ n p.1)
      (fun p => M p.1) fun p => p.2.1.val := by
  refine beads_relevant (Γ := Γ.hid _ fun i => (cell i).Out (ans i)) (k := fun p => n p.1) hQ.weaken hM.weaken
    (fun p => ?_) fun p v hv => ?_
  · exact (sure _ _ p.2.2).nodup
  · rw [unitFlag_top]
    exact ((sure _ _ p.2.2).mem_iff v).1 hv

private theorem paced_filterRound {u : ∀ i, Fin (n i) → ℤ} {done : ∀ i, List (Fin (n i) → ℤ)} (hQ : GivenForm Γ Q)
    (hM : Fit Γ M fun i => 2 ^ n i) (short : PBd Γ fun i => leafCount (u i))
    (filtered : ∀ i, Filtered (Q i) (unitFlag _ (k i)) (done i) (V i)) :
    Paced Γ (fun i => enc (u i) :: enc (V i) :: B i) (fun i => 2 ^ n i) M ans fun i =>
      filterBody (Q i) (u i) (V i) := by
  have kept : Beads Γ (fun i => enc (u i) :: enc (V i) :: B i) (fun i => 2 ^ n i) M V :=
    (beads_relevant hQ hM (fun i => (filtered i).nodup) fun i v hv => (((filtered i).mem_iff v).1 hv).2).tail
  refine .stepBead (.var short) fun hu => ?_
  have norm := poly_quadZ hQ.weaken.poly hu
  refine .given (.small norm) norm.leafCount fun norm => ?_
  refine .stepBead (kept.weaken.weaken.all (by poly)) fun passes => .long ?_
  exact (Lng.small passes.eq_true).ite
    (kept.weaken.weaken.weaken.append (.of_poly (hu.weaken.weaken.cons nil))).lng.weakenSub kept.lng.weaken⁺

/-- [MV13, Lemma 4.9], the time `2ⁿ |U|`. -/
private theorem paced_vFilter (hQ : GivenForm Γ Q) (hU : Beads Γ B T M U) (hM : Fit Γ M fun i => 2 ^ n i)
    (covers : ∀ i, Covers (Q i) (unitFlag _ (k i)) (U i)) (hT : Fit Γ (fun i => T i) fun i => (U i).length * 2 ^ n i) :
    Paced Γ B T M ans fun i => vFilter (Q i) (U i) := by
  have sorted : Beads Γ B T M fun i => ((U i).filter (· ≠ 0)).mergeSort fun u w => quadZ (Q i) u ≤ quadZ (Q i) w :=
    (hU.filter (by poly)).mergeSort (by poly)
  refine .forEach (fun i => Filtered (Q i) (unitFlag _ (k i))) (fun i _ => 2 ^ n i) (fun _ => ⟨.nil, by simp⟩)
    (fun i _ _ _ _ e h => filterBody_sure (hQ.pos i) (covers i) h e) sorted.lng .nil ?_ (hT.of_le fun i => ?_)
  · refine (paced_filterRound hQ.weaken hM.weaken
      (sorted.small.weaken.leafCount_le fun p => have ⟨_, _, e, _⟩ := p.2.2; e ▸ by simp)
      fun p => p.2.2.choose_spec.choose_spec.2).refit ((fitAll_relevant (k := k) hQ .refl).weaken.mono ?_)
        ((fitAll_relevant (k := k) hQ hM).weaken.mono ?_) fun _ => .step_bind (.step_bind .pure)
    all_goals
      rintro ⟨i, _, _, _, e, h⟩ V o
      have kept := filterBody_sure (hQ.pos i) (covers i) h e V o
      exact ⟨kept.nodup, fun v hv => ((kept.mem_iff v).1 hv).2⟩
  · simpa using List.length_filter_le ..

section Main

variable {rel : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ → Ortho (n i) → Fin (n i) → List (Fin (n i) → ℤ) →
  Alg (S i) (List (Fin (n i) → ℤ))}

private theorem paced_cellBody {k : ∀ i, Fin (n i)} (H : GivenCell Γ B M Q V k)
    {rel : ∀ i, Fin (n i) → List (Fin (n i) → ℤ) → Alg (S i) (List (Fin (n i) → ℤ))}
    (hT : Fit Γ (fun i => T i) fun i => 4 ^ n i) (run : Paced Γ B T M ans fun i => rel i (k i) (V i))
    (sure : ∀ i, Sure (ans i) (rel i (k i) (V i)) (Classes (Q i) (unitFlag _ (k i + 1)))) :
    Paced Γ B T M ans fun i => cellBody (Q i) (rel i) (k i) (V i) := by
  refine .step_bind H.index (run.bind ?_)
  have found := Beads.var (Γ := Γ.hid _ fun i => (rel i (k i) (V i)).Out (ans i)) (V := fun p => B p.1)
    (l := fun p => p.2.1.val) (H.form.small (r := fun i => (Q i).trace) (by poly)).weaken
    (hT.of_le fun _ => two_pow_le_four_pow _).weaken H.room.weaken
    H.form.rank.bd.log2_two_pow.weaken fun p => ⟨(sure _ _ p.2.2).length, fun u hu =>
      have ⟨mem, shortest⟩ := (sure _ _ p.2.2).shortest u hu
      (shortest.quadZ_le_sum_gsSq (H.form.pos _) mem).trans (sum_gsSq_le_trace (H.form.pos _))⟩
  have cell (p : (Γ.hid _ fun i => (rel i (k i) (V i)).Out (ans i)).ι) W o :=
    vFilter_sure (ans := ans p.1) (H.form.pos _) (sure _ _ p.2.2).covers W o
  have relevant p W o : List.Nodup W ∧ ∀ v ∈ W, IsRel _ _ v :=
    ⟨(cell p W o).nodup, fun v => ((cell p W o).mem_iff v).1⟩
  refine (paced_vFilter H.form.weaken (found.append (found.map (by poly))) H.room.weaken
    (fun p => (sure _ _ p.2.2).covers) ((hT.weaken.mul (.const 2)).of_le fun p => ?_)).refit
      ((fitAll_relevant H.form.weaken (hT.of_le fun _ => two_pow_le_four_pow _).weaken).mono relevant)
      ((fitAll_relevant H.form.weaken H.room.weaken).mono relevant) fun _ => .of_compute subst_vFilter
  rw [List.length_append, List.length_map, ← two_mul, mul_assoc,
    show 4 ^ n p.1 = 2 ^ n p.1 * 2 ^ n p.1 from mul_pow 2 2 _]
  gcongr
  exact (sure _ _ p.2.2).length

variable {Good : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ → Prop} (hT : Fit Γ (fun i => T i) fun i => 4 ^ n i)
  (hM : Fit Γ M fun i => 2 ^ n i)
  (sure : ∀ i G (k : Fin (n i)) V, G.PosDef → Good i G → Cell G (unitFlag _ k) V →
    Sure (ans i) (rel i G (ortho G) k V) (Classes G (unitFlag _ (k + 1))))
  (run : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {W G V k}, Δ.Le Γ φ → GivenCell Δ W (fun j => M (φ j)) G V k →
    (∀ j, Good (φ j) (G j)) → Paced Δ W (fun j => T (φ j)) (fun j => M (φ j)) (fun j => ans (φ j)) fun j =>
      rel (φ j) (G j) (ortho (G j)) (k j) (V j))
include hT hM sure run

private theorem paced_cellRound {Δ : Ctx} {φ : Δ.ι → Γ.ι} {W : Δ.ι → List BinaryTree}
    {G : ∀ j, Matrix (Fin (n (φ j))) (Fin (n (φ j))) ℚ} {V : ∀ j, List (Fin (n (φ j)) → ℤ)} {k : ∀ j, Fin (n (φ j))}
    (hφ : Δ.Le Γ φ) (hG : GivenForm Δ G) (data : Poly Δ fun j => ortho (G j)) (good : ∀ j, Good (φ j) (G j))
    (short : PBd Δ fun j => leafCount (k j)) (cell : ∀ j, Cell (G j) (unitFlag _ (k j)) (V j)) :
    Paced Δ (fun j => enc (k j) :: enc (V j) :: W j) (fun j => T (φ j)) (fun j => M (φ j)) (fun j => ans (φ j))
      fun j => cellBody (G j) (rel (φ j) (G j) (ortho (G j))) (k j) (V j) := by
  refine .load (f := fun j k => cellBody (G j) (rel (φ j) (G j) (ortho (G j))) k (V j)) (Bead.var short).lng short ?_
  have listed := beads_relevant (B := W) hG (hM.le hφ) (fun j => (cell j).nodup) fun j v => ((cell j).mem_iff v).1
  have H : GivenCell (Δ.ext _ fun j x => x = k j) (fun p => enc (k p.1) :: enc (V p.1) :: W p.1) _ _ _ fun p => p.2.1 :=
    ⟨hG.weaken, data.weaken, var, listed.weaken.tail, fun p => p.2.2 ▸ cell p.1, (hM.le hφ).weaken⟩
  exact paced_cellBody H (hT.le hφ).weaken (run hφ.ext H fun _ => good _) fun p =>
    sure _ _ _ _ (hG.pos _) (good _) (H.cell p)

private theorem paced_cellLoop {Δ : Ctx} {φ : Δ.ι → Γ.ι} {W : Δ.ι → List BinaryTree}
    {G : ∀ j, Matrix (Fin (n (φ j))) (Fin (n (φ j))) ℚ} (hφ : Δ.Le Γ φ) (hG : GivenForm Δ G)
    (data : Poly Δ fun j => ortho (G j)) (good : ∀ j, Good (φ j) (G j)) :
    Paced Δ W (fun j => T (φ j)) (fun j => M (φ j)) (fun j => ans (φ j)) fun j =>
      .forEach (List.finRange (n (φ j))).tail (if n (φ j) = 0 then [] else [unitVec _ 0, -unitVec _ 0])
        (cellBody (G j) (rel (φ j) (G j) (ortho (G j)))) := by
  have rank := hG.rank
  have ranks : Poly Δ fun j => (List.finRange (n (φ j))).tail := by poly
  refine .forEach (fun j => CellAfter (G j)) (fun j _ => T (φ j)) (fun j => cell_start (hG.pos j))
    (fun j _ k _ V e h => (cellBody_sure (hG.pos j) (sure _ _ k V (hG.pos j) (good j) (h.cell e))).mono fun _ h =>
      h.after e) (.small ranks) (.small (by poly))
        ?_ ((Fit.refl.mul rank.bd).of_le fun _ => by simpa using Nat.mul_le_mul_right _ (Nat.sub_le ..))
  exact paced_cellRound hT hM sure run hφ.ext hG.weaken data.weaken (fun _ => good _)
    ((Small.mem ranks).weaken.leafCount_le fun p => have ⟨_, _, e, _⟩ := p.2.2; e ▸ by simp) fun p =>
      have ⟨_, _, e, h⟩ := p.2.2
      h.cell e

/-- The proof of [MV13, Theorems 4.10 and 5.4], time and space: Preprocess and each call of VRelevant
take the time `T ≥ 4ⁿ`. -/
theorem paced_voronoiCell {pre : ∀ i, Alg (S i) (Matrix (Fin (n i)) (Fin (n i)) ℤ)} (hQ : GivenForm Γ Q)
    (first : Paced Γ B T M ans pre) (small : Small Γ _ fun i => (pre i).Out (ans i))
    (basis : ∀ i, Sure (ans i) (pre i) fun U => IsUnit U.det ∧ Good i (rowsGram (Q i) U)) :
    Paced Γ B T M ans fun i => voronoiCell (Q i) (pre i) (rel i) := by
  have computed : GivenForm (Γ.ext _ fun i => (pre i).Out (ans i)) fun p => rowsGram (Q p.1) p.2.1 :=
    hQ.weaken.rowsGram var fun p => (basis _ _ p.2.2).1
  refine first.bindSmall small (.step_share computed.poly fun {P} kept => ?_)
  have gram := GivenForm.mk computed.format.weaken kept fun _ => computed.pos _
  refine .step_share gram.ortho fun {P'} data => ?_
  have good (p : (Γ.ext _ fun i => (pre i).Out (ans i)).ι) : Good p.1 (rowsGram (Q p.1) p.2.1) := (basis _ _ p.2.2).2
  refine (paced_cellLoop hT hM sure run Ctx.Le.refl.ext⁺ gram.weaken data fun p => good p.1.1).map ?_
  have read : Fit Γ (fun i => T i) fun i => 2 ^ n i := hT.of_le fun _ => two_pow_le_four_pow _
  have listed := beads_cell (Γ := .ext _ _ P') (B := fun p => B p.1.1.1) gram.weaken hM.weaken⁺ fun p =>
    cellLoop_sure (ans := ans p.1.1.1) (gram.pos p.1) fun k V => sure _ _ k V (gram.pos p.1) (good p.1.1)
  exact (listed.map (f := fun p x => x ᵥ* p.1.1.1.2.1) (by poly)).lng.monoT read.weaken⁺

end Main

variable (hQ : Poly Γ Q) (hp : ∀ i, (Q i).PosDef) (hM : Fit Γ M fun i => 2 ^ n i)
include hQ hp hM

private theorem paced_basicCell_of_kept (hT : Fit Γ (fun i => T i) fun i => 8 ^ n i * 2 ^ ((n i + 1) / 2))
    (format : Square Γ n) : Paced Γ B T M ans fun i => basicCell (Q i) :=
  have reduced := format.small (.int_abs_le_two_pow ((PBd.const 3).mul (hQ.matrix_num format.cells).leafCount))
  paced_voronoiCell (Good := fun _ => IsLLL)
    (hT.of_le fun _ => le_basic _) hM
    (fun _ _ k _ pos _ hV => vRelevant_sure pos k hV.covers)
    (fun hφ H reduced =>
      (paced_vRelevant H.form reduced H.index H.data H.list (fun j => (H.cell j).covers) H.room).monoT (hT.le hφ))
    ⟨format, hQ, hp⟩ (.feas (feas_lllText hQ hp format.cells) fun _ => .none)
    (reduced.mono fun i _ o => sure_lllText (hp i) _ o ▸ LLL.abs_lllBasis_le (posDef_map_num (hp i)))
    fun i => (sure_lllText (hp i)).mono fun _ e => e ▸ lllRat_spec (hp i)

variable {cell : ∀ i, Alg (S i) (List (Fin (n i) → ℤ))} (run : Paced Γ B T M ans cell)
  (sure : ∀ i, Sure (ans i) (cell i) (Cell (Q i) ⊤))
include sure

/-- The shortest of the relevant vectors. -/
theorem paced_least (hT : Fit Γ (fun i => T i) fun i => 2 ^ n i) :
    Paced (Γ.hid _ fun i => (cell i).Out (ans i)) (fun p => enc p.2.1.val :: B p.1) (fun p => T p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => step [1313, 3, 2, 2] (least (Q p.1) p.2.1.val) :=
  .stepEnd ((((beads_cell ⟨hQ.format, hQ, hp⟩ hM sure).argmin (by poly)).app (f := fun _ o => o.getD 0)
    (by poly)).mono hT.weaken .refl)

/-- The closest vector, from the relevant vectors. -/
theorem paced_closest {x : ∀ i, Fin (n i) → ℚ} (hT : Fit Γ (fun i => T i) fun i => 4 ^ n i) (hx : Poly Γ x) :
    Paced (Γ.hid _ fun i => (cell i).Out (ans i)) (fun p => enc p.2.1.val :: B p.1) (fun p => T p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => cvpFrom (Q p.1) (x p.1) p.2.1.val :=
  have form : GivenForm Γ Q := ⟨hQ.format, hQ, hp⟩
  paced_cvpFrom form.weaken (beads_cell form hM sure) (fun p => (sure _ _ p.2.2).covers) hT.weaken hx.weaken

include run

/-- SVP from a text for the cell. -/
theorem paced_svp (hT : Fit Γ (fun i => T i) fun i => 2 ^ n i) : Paced Γ B T M ans fun i => svp (Q i) (cell i) :=
  run.bind (paced_least hQ hp hM sure hT)

private theorem paced_cvp {x : ∀ i, Fin (n i) → ℚ} (hT : Fit Γ (fun i => T i) fun i => 4 ^ n i) (hx : Poly Γ x) :
    Paced Γ B T M ans fun i => cvp (Q i) (cell i) (x i) :=
  run.bind (paced_closest hQ hp hM sure hT hx)

end QL.MV13

/-! ## Polynomial time in `2ⁿ`, and the values of the texts -/

namespace QL.MV13

variable {Γ : Ctx} {n T : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}

private theorem bd_basic (hn : PBd Γ fun i => 2 ^ n i) : PBd Γ fun i => 8 ^ n i * 2 ^ ((n i + 1) / 2) :=
  (hn.pow 4).of_le fun i => by
    rw [show 8 = 2 ^ 3 from rfl, ← pow_mul, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by omega)

variable (hQ : Poly Γ Q) (hp : ∀ i, (Q i).PosDef)
include hQ hp

section
variable [∀ i, SigBig (S i)] {B : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} (hM : Fit Γ M fun i => 2 ^ n i)
  (hT : Fit Γ (fun i => T i) fun i => 8 ^ n i * 2 ^ ((n i + 1) / 2))
include hM hT

/-- [MV13, Corollary 4.11], the time `2^(3.5 n)` and the space `2ⁿ`. -/
theorem paced_basicSvp (format : Known hQ.format := by poly) :
    Paced Γ B T M ans fun i => svp (Q i) (basicCell (Q i)) :=
  .given (.small hQ) hQ.leafCount fun kept => paced_svp kept (fun _ => hp _) hM.weaken
    (paced_basicCell_of_kept kept (fun _ => hp _) hM.weaken hT.weaken (Format.weaken format))
    (fun _ => basicCell_sure (hp _)) (hT.of_le fun _ => (two_pow_le_four_pow _).trans (le_basic _)).weaken

/-- The function CVP of Algorithm 3 over the basic cell; this is the part on CVP of [MV10, Corollary 3.3], which papers
2 and 3 cite for small ranks. -/
theorem paced_basicCvp {x : ∀ i, Fin (n i) → ℚ} (hx : Poly Γ x) :
    Paced Γ B T M ans fun i => cvp (Q i) (basicCell (Q i)) (x i) :=
  .given (.small hx) hx.leafCount fun target => .given (.small hQ.weaken) hQ.weaken.leafCount fun form =>
    paced_cvp form (fun _ => hp _) hM.weaken⁺
      (paced_basicCell_of_kept form (fun _ => hp _) hM.weaken⁺ hT.weaken⁺ form.format)
      (fun _ => basicCell_sure (hp _)) (hT.of_le fun _ => le_basic _).weaken⁺ target.weaken

end

end QL.MV13

namespace QL.Voronoi

open MV13

section

variable {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ)

/-- The shortest nonzero vector of `(ℤⁿ, Q)` that the basic algorithm returns. -/
@[expose] noncomputable def shortest : Fin n → ℤ :=
  (svp Q (basicCell Q)).val

/-- The vector of `ℤⁿ` closest to `t` that the basic algorithm returns. -/
@[expose] noncomputable def closest (t : Fin n → ℚ) : Fin n → ℤ :=
  (cvp Q (basicCell Q) t).val

variable {Q} {S : Interface} {ans : AllowedAnswers S}

theorem sure_shortest : (svp Q (basicCell Q)).Sure ans (· = shortest Q) :=
  .of_compute (subst_svp.trans (congrArg _ subst_basicCell))

theorem sure_closest {t} : (cvp Q (basicCell Q) t).Sure ans (· = closest Q t) :=
  .of_compute (subst_cvp.trans (congrArg (cvp _ · _) subst_basicCell))

/-- A text that runs in bounded time terminates, so its value is an output. -/
theorem value_of_paced {α : Type} [Enc α] [Nonempty α] {text : Alg noInterface α} {T : ℕ} {P : α → Prop}
    (h : LngText (.of Unit) (fun _ => []) (fun _ => T) (fun _ => ⊤) fun _ => text) (sure : text.Sure ⊤ P) :
    P text.val :=
  have ⟨_, _, events⟩ := h.events
  sure _ (Alg.Halts.of_events (events ())).out_val

variable (hQ : Q.PosDef)
include hQ

theorem shortest_spec (hn : n ≠ 0) : IsShortest Q (shortest Q) :=
  value_of_paced (paced_basicSvp (.const Q) (fun _ => hQ) .top .refl) (svp_sure hQ (basicCell_sure hQ) hn)

theorem closest_spec (t : Fin n → ℚ) : ∀ y, far Q t (closest Q t) ≤ far Q t y :=
  value_of_paced (paced_basicCvp (.const Q) (fun _ => hQ) .top .refl (.const t)) (cvp_sure hQ (basicCell_sure hQ) t)

end

variable {Γ : Ctx} {n : Γ.ι → ℕ} {Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {t : ∀ i, Fin (n i) → ℚ}
  (hQ : Poly Γ Q) (hp : ∀ i, (Q i).PosDef) (hn : PBd Γ fun i => 2 ^ n i)
include hQ hp hn

@[poly] theorem poly_shortest : Poly Γ fun i => shortest (Q i) := by
  refine .resize_small (LngText.toPoly (paced_basicSvp hQ hp .top .refl) (bd_basic hn) fun _ => sure_shortest)
    (.shortInt hQ.un_dim.bd (.inv_of_poly hQ) hp (.two_pow hQ.leafCount)) fun i => ?_
  rcases (n i).eq_zero_or_pos with e | e
  · have : IsEmpty (Fin (n i)) := e ▸ inferInstance
    simp [quad_apply, dotProduct]
  · refine ((shortest_spec (hp i) e.ne').2 (Pi.single ⟨0, e⟩ 1) (by simp)).trans
      (le_of_eq_of_le ?_ (RatLat.diag_le_two_pow _ ⟨0, e⟩))
    simp [quadZ, quad_apply, castVec_single]

@[poly] theorem poly_closest (ht : Poly Γ t) : Poly Γ fun i => closest (Q i) (t i) := by
  refine .resize_small (LngText.toPoly (paced_basicCvp hQ hp .top .refl ht) (bd_basic hn) fun _ => sure_closest)
    (small_quadZ hQ hp (r := fun i => 4 * quad (Q i) (t i)) (by poly)) fun i => ?_
  have near : quad (Q i) (t i - ratV (closest (Q i) (t i))) ≤ quad (Q i) (t i) := by
    simpa [far, map_zero] using closest_spec (hp i) (t i) 0
  have sides := quad_add_add_quad_sub (Q i) (t i) (t i - ratV (closest (Q i) (t i)))
  rw [sub_sub_cancel] at sides
  rw [quadZ]
  linarith [(hp i).quad_nonneg (t i + (t i - ratV (closest (Q i) (t i))))]

end QL.Voronoi
