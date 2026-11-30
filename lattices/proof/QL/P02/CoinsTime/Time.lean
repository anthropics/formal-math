/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.CoinsTime.Solve
import QL.Num.Logs.Basic
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
import QL.Poly.Tactic.Enc.Derive
import QL.P02.Sis.Comb
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Rat.Plane
import QL.Data.Real.Fun
public import QL.P02.Probe.Coins

/-! # Paper 2, Proposition A.4, Theorems 6.6 and 8.3: running times -/

public section

namespace QL.P02

open Real Matrix Common Alg Draw

variable {Γ : Ctx} {n m : Γ.ι → ℕ} {ε : Γ.ι → ℝ} {δ b P κ K η rs s ρ σ T : Γ.ι → ℚ} {p : Γ.ι → ℕ}

/-! ## The rational numbers -/

@[poly] theorem poly_etaApx {ε : Γ.ι → ℚ} (h : Poly Γ ε) (mem : ∀ i, 0 < ε i ∧ ε i ≤ 1) :
    Poly Γ fun i => etaApx (ε i) := by
  have ne (i) : (2.001 / ε i : ℝ) ≠ 0 := by have := (mem i).1; positivity
  have size : PLog Γ fun i => (2.001 / ε i : ℝ) :=
    (PLog.ratCast ((Poly.const (2.001 : ℚ)).rat_div h)).congr fun i => by push_cast; norm_num
  have log_apx : PolyA Γ fun i => QL.app (log (2.001 / ε i : ℝ)) :=
    ((PolyA.ofScientific _ _ _).div (.invRat h)).log ne size
  have root_apx := (log_apx.div (PolyA.pi.inv (fun _ => pi_ne_zero) PLog.pi)).sqrt
  exact (Poly.approx root_apx (.const (UnaryNumber.mk 3))).rat_add (.const _)

derive_poly epsOf

@[poly] theorem poly_epsPow (hn : Poly Γ n) (hm : Poly Γ m) (hδ : Poly Γ δ) (e : ℕ) :
    Poly Γ fun i => epsPow (n i) (m i) (δ i) e := by
  poly [epsPow]

@[poly] theorem poly_rootApx {x : Γ.ι → ℚ} (h : Poly Γ x) : Poly Γ fun i => rootApx (x i) := by poly [rootApx]

theorem poly_widthApx {x : Γ.ι → ℚ} (hρ : Poly Γ ρ) (hs : Poly Γ s) (hx : Poly Γ x) (hp : PolyU Γ p)
    (le : ∀ i, |x i| ≤ 1) : Poly Γ fun i => widthApx (ρ i) (s i) (x i) (p i) := by
  have exponent := (PolyA.ratCast hx).mul ((PolyA.logRat hρ).div (.invOfNat 2))
  have size := (PBdR.of_abs_le (f := fun i => (x i : ℝ)) 1 fun i => mod_cast le i).mul
    ((PLog.ratCast hρ).div_ofNat 2)
  have exp_apx : Poly Γ fun i => QL.app _ (h := Reals.width (ρ i) (x i)) (p i + 2) :=
    Poly.approx (exponent.exp size.ceil) (by poly)
  poly [widthApx]

private theorem poly_widthRat {x : Γ.ι → ℕ × ℕ} (hρ : Poly Γ ρ) (hs : Poly Γ s) (hp : PolyU Γ p) (hx : Poly Γ x)
    (lt : ∀ i, (x i).2 < 2 ^ p i) : Poly Γ fun i => widthRat (ρ i) (s i) (p i) (x i) := by
  have le_one (i) : |((x i).2 / 2 ^ p i : ℚ)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact_mod_cast (lt i).le
  poly [widthRat, poly_widthApx hρ hs (x := fun i => (x i).2 / 2 ^ p i) (by poly) hp le_one]

theorem poly_cutoffApx {h : Γ.ι → ℝ} (params : ∀ i, Params (n i) (m i) (h i) (ε i) (δ i) (b i) (P i) (η i))
    (hn : Poly Γ n) (hm : Poly Γ m) (hδ : Poly Γ δ) (hρ : Poly Γ ρ) (hp : PolyU Γ p) (one_le : ∀ i, 1 ≤ ρ i) :
    Poly Γ fun i => cutoffApx (n i) (m i) (δ i) (ρ i) (p i) := by
  have arg : PolyA Γ fun i => QL.app (n i * m i * (log (ρ i) / 2 + 1) / δ i : ℝ) := by poly
  have one_le_arg (i) : (1 : ℝ) ≤ |n i * m i * (log (ρ i) / 2 + 1) / δ i| := by
    refine le_trans ?_ (le_abs_self _)
    logs [one_le i, (params i).two_le, (params i).one_le, (params i).delta_pos, (params i).delta_le]
  have log_apx : Poly Γ fun i => QL.app _ (h := Reals.cutoff (n i) (m i) (δ i) (ρ i)) (p i) :=
    Poly.approx (arg.log (fun i => abs_pos.1 (one_pos.trans_le (one_le_arg i))) (PLog.of_one_le arg one_le_arg)) hp
  poly [cutoffApx]

private theorem poly_smulApx {x : Γ.ι → ℝ} [∀ i, HasApp (x i)] {A : ∀ i, QMat (n i)} (hn : PolyU Γ n)
    (hx : PolyA Γ fun i => QL.app (x i)) (hA : Poly Γ A) (hp : PolyU Γ p) :
    Poly Γ fun i => smulApx (x i) (A i) (p i) := by
  refine hA.share ?_
  keep hA
  poly [smulApx]

derive_poly unary trialK coinP

/-! ## Draws and queries -/

theorem idealAns_of_coinAns {n p : ℕ} {I : Type} {O : I → Type} [∀ x, Enc (O x)] {bd : I → ℕ} :
    ∀ q a, coinAns (O := O) n p bd q a → idealAns n bd q a
  | .inl q, a, h => sure_sampler p q a h
  | .inr _, _, h => h

theorem event_withCoins {n : ℕ} {S : Interface} (p : ℕ) : ∀ q, (withCoins (m := n) (S := S) p q).Event
  | .inl q => (event_sampler _ q).inl
  | .inr _ => trivial

theorem Scheme.event_text {n m : ℕ} {Z I : Type} {O : I → Type} {S : Scheme n m Z} {B run} {δ b η rs s : ℚ}
    {p : ℕ} : (S.text (O := O) B run δ b η rs s p).Event := by trivial

variable {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i x, Enc (O i x)] {bd : ∀ i, I i → ℕ} [∀ i, Enc (I i)]

section
variable {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg (Ideal (n i) (I i) (O i)) (γ i)}

theorem brisk_coinAns (h : Brisk Γ (fun i => idealAns (n i) (bd i)) t) :
    Brisk Γ (fun i => coinAns (n i) (p i) (bd i)) t := h.mono fun _ => idealAns_of_coinAns

/-- Draws are replaced by algorithms with random bits. -/
theorem timed_withCoins (hn : PolyU Γ n) (hp : PolyU Γ p) (ht : Brisk Γ (fun i => coinAns (n i) (p i) (bd i)) t)
    (asks : ∀ i, (t i).Asks (idealAns (n i) (bd i)) (Sum.elim DrawOk ⊤))
    (hbd : PBd (Γ.ext I fun _ _ => True) fun x => bd x.1 x.2.1) :
    Brisk Γ (fun i => askAns (bd i)) fun i => (t i).subst (withCoins (p i)) := by
  refine ht.subst (.query_add (S := fun i => drawSig (n i)) (S' := fun i => askSig (I i) (O i))
    (T := fun i => Ask (I i) (O i)) (ans := fun i => askAns (bd i)) (h := fun i => withCoins (p i)) ?_ ?_)
    (fun i q _ => ?_) fun i => event_withCoins _
  · exact Feas.inl (swift_sampler hn hp fun i q o => asks i (.inl q) (o.mono idealAns_of_coinAns))
  · exact feas_query .var (by poly)
  · cases q with
    | inl q => exact fun a o => (out_inl.1 o).mono fun _ _ _ => trivial
    | inr q => exact fun _ o => o

end

@[poly] theorem timed_pick {a : Γ.ι → ℕ} (ha : Poly Γ a) (pos : ∀ i, 1 ≤ a i) :
    Brisk Γ (fun i => idealAns (O := O i) (n i) (bd i)) fun i => pick (a i) :=
  .ask ((PolyT.const _).cons ((PolyT.const _).cons ha)) ((Small.nat_le ha).mono fun i _ h => (h (pos i)).le)

@[poly] theorem timed_consult {x : ∀ i, I i} (hx : Poly Γ x) (hbd : PBd Γ fun i => bd i (x i)) :
    Brisk Γ (fun i => idealAns (O := O i) (n i) (bd i)) fun i => consult (x i) :=
  .ask ((PolyT.const _).cons hx) (small_askAns hbd)

@[poly]
private theorem timed_gaussDraw {B : ∀ i, List (QVec (n i))} (hn : PolyU Γ n) (hB : Poly Γ B) (hs : Poly Γ s)
    (hp : PolyU Γ p) (ok : ∀ i, KleinOk (B i) (s i) 0) :
    Brisk Γ (fun i => coinAns (O := O i) (n i) (p i) (bd i)) fun i => gaussDraw (B i) (s i) :=
  .ask (by poly) (swift_klein' hn hB hs (poly_zero hn) hp ok).feas.small

/-- Step 1. -/
private theorem timed_coinText (hp : PolyU Γ p) : Brisk Γ (fun _ => ⊤) fun i => coinText (p i) := by poly [coinText]

/-! ## The modified trial -/

variable {Z : Γ.ι → Type} [∀ i, Enc (Z i)] {S : ∀ i, Scheme (n i) (m i) (Z i)} {B : ∀ i, List (QVec (n i))}

/-- The data of a scheme are computed in polynomial time. -/
structure PolyScheme (Γ : Ctx) {n m : Γ.ι → ℕ} {Z : Γ.ι → Type} [∀ i, Enc (Z i)] (S : ∀ i, Scheme (n i) (m i) (Z i)) :
    Prop where
  dim : PolyU Γ n
  count : PolyU Γ m
  q : Poly Γ fun i => (S i).q
  r : Poly Γ fun i => (S i).r
  comb : Poly (Γ.all fun i => Z i × (Fin (m i) → QVec (n i))) fun x => (S x.1).comb x.2.1.1 x.2.1.2
  nsq : Poly (Γ.all Z) fun x => (S x.1).nsq x.2.1
  sig : Poly (Γ.all Z) fun x => (S x.1).sig x.2.1

/-- What a trial forms once from the basis `B`: the Gram matrix, the matrix that gives coefficients in `B`, and the
bases `q_l⁻¹ B`. -/
structure Prepared (Γ : Ctx) {n m : Γ.ι → ℕ} {Z : Γ.ι → Type} (S : ∀ i, Scheme (n i) (m i) (Z i))
    (B : ∀ i, List (QVec (n i))) : Prop where
  basis : Poly Γ B
  gram : Poly Γ fun i => gramL (B i)
  dual : Poly Γ fun i => (gramL (B i))⁻¹ * rowsOf (B i)
  fine : Poly Γ fun i => (S i).fine (B i)

namespace Prepared

omit [∀ i, Enc (Z i)]

theorem le {Δ : Ctx} {φ : Δ.ι → Γ.ι} (h : Prepared Γ S B) (hφ : Δ.Le Γ φ) : Prepared Δ (S <| φ ·) (B <| φ ·) :=
  ⟨h.basis.le hφ, h.gram.le hφ, h.dual.le hφ, h.fine.le hφ⟩

private theorem poly_fine (hq : Poly Γ fun i => (S i).q) (hB : Poly Γ B) : Poly Γ fun i => (S i).fine (B i) := by
  poly [Scheme.fine]

/-- These objects are formed at the start, and `t` reads them. -/
theorem brisk {S' : Γ.ι → Interface} [∀ i, InterfaceCode (S' i)] {ans : ∀ i, AllowedAnswers (S' i)} {γ : Γ.ι → Type}
    [∀ i, Enc (γ i)] {t : ∀ i, Alg (S' i) (γ i)} (hn : PolyU Γ n) (hq : Poly Γ fun i => (S i).q) (hB : Poly Γ B)
    (ht : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ → Prepared Δ (S <| φ ·) (B <| φ ·) → Brisk Δ (ans <| φ ·) (t <| φ ·)) :
    Brisk Γ ans t := by
  have fine : Poly Γ fun i => (S i).fine (B i) := hq.share fun hq => poly_fine hq hB.weaken
  exact .share (poly_gramL hB) fun gram =>
    .share (.matrix_mul (.const 1) (.fin hn.weaken) gram.matrix_inv (poly_rowsOf hB.weaken)) fun dual =>
      .share fine.weaken⁺ fun fine => ht Ctx.Le.refl.ext⁺ ⟨hB.weaken⁺, gram.weaken⁺, dual.weaken, fine⟩

variable (h : Prepared Γ S B) (indep : ∀ i, Indep (B i))
include h indep

private theorem ratioSq (hη : Poly Γ η) (hrs : Poly Γ rs) (hs : Poly Γ s) :
    Poly Γ fun i => ratioSq (η i) (rs i) (B i) (s i) := by
  have squares : Poly Γ fun i => List.ofFn (gsSq (gramL (B i))) :=
    .list_ofFn h.basis.un_length (.gsSq h.gram.weaken (fun _ => gsSq_ne_zero (indep _).posDef) .var)
  have longest : Poly Γ fun i => gsMaxSq (B i) := squares.rat_foldr_max.resize_small
    ((Poly.const 0).small.or (small_gsSq h.basis.leafCount indep)) fun _ =>
      (List.foldr_max_eq_or_mem ..).imp_right fun e => ((List.mem_ofFn' ..).1 e).imp fun _ => Eq.symm
  poly [P02.ratioSq]

private theorem proj (hn : PolyU Γ n) : Poly Γ fun i => projL (B i) :=
  (Poly.matrix_mul (.const 1) (.fin hn) (.transpose (.fin hn) (poly_rowsOf h.basis)) h.dual).congr fun i => by
    have rows : LinearIndependent ℚ (rowsOf (B i)).row := indep_iff_rat.1 (indep i)
    rw [projL, listSpan, ← range_rowsOf, projOf_span_of_linearIndependent rows, rowProj, Matrix.mul_assoc]
    rfl

end Prepared

@[fields] instance {n m : ℕ} {T : Type} [Enc T] : Enc (Raw n m T) := ⟨fun w => enc (w.y, w.y', w.o)⟩

namespace PolyScheme

variable (hS : PolyScheme Γ S)
include hS

local_rules [le] PolyScheme

private theorem gram {y : ∀ i, Fin (m i) → QVec (n i)} (hσ : Poly Γ σ) (hy : Poly Γ y) :
    Poly Γ fun i => (S i).gram (σ i) (y i) := by
  poly [Scheme.gram]

private theorem comb_at {z : ∀ i, Z i} {y : ∀ i, Fin (m i) → QVec (n i)} (hz : Poly Γ z) (hy : Poly Γ y) :
    Poly Γ fun i => (S i).comb (z i) (y i) := by poly

variable {c : Γ.ι → Bool} {w : ∀ i, Raw (n i) (m i) (Option (Z i))} (hw : Poly Γ w) (hc : Poly Γ c)
include hw hc

/-- The vector of step 4. -/
private theorem formed : Poly Γ fun i => (S i).formed (c i) (w i) := by poly [comb_at, Scheme.formed]

omit hw in
/-- The matrix of step 4. -/
private theorem matrixFrom {o : ∀ i, Option (Z i)} {G G' πV : ∀ i, QMat (n i)} {u : ∀ i, Option (QVec (n i))}
    (hρ : Poly Γ ρ) (hσ : Poly Γ σ) (hp : PolyU Γ p) (ho : Poly Γ o) (hG : Poly Γ G) (hG' : Poly Γ G')
    (hπ : Poly Γ πV) (hu : Poly Γ u) :
    Poly Γ fun i => (S i).matrixFrom (ρ i) (σ i) (p i) (c i) (o i) (G i) (G' i) (πV i) (u i) := by
  have outer : Poly (Γ.all Z) fun x => (S x.1).outer (σ x.1) x.2.1 ((u x.1).getD 0) := by poly [Scheme.outer]
  have narrow : Poly (Γ.all Z) fun x => smulApx _ (h := Reals.narrow) _ _ :=
    poly_smulApx hS.dim.weaken (PolyA.ofNat 2).mul_pi outer hp.weaken
  have wide : Poly Γ fun i => smulApx _ (h := Reals.wide (ρ i)) _ _ :=
    poly_smulApx hS.dim (PolyA.pi.mul (.logRat hρ)) (hG.matrix_sub hG') hp
  poly [Scheme.matrixFrom]

omit hw hc in
/-- Step 5. -/
private theorem truncate {G G' πV R : ∀ i, QMat (n i)} {u : ∀ i, Option (QVec (n i))} (hT : Poly Γ T) (hb : Poly Γ b)
    (hs : Poly Γ s) (hG : Poly Γ G) (hG' : Poly Γ G') (hπ : Poly Γ πV) (hR : Poly Γ R) (hu : Poly Γ u) :
    Poly Γ fun i => Scheme.truncate (T i) (b i) (s i) (G i) (G' i) (πV i) (R i) (u i) := by
  have short : Poly Γ fun i => (u i).filter (normSq · ≤ (b i * s i) ^ 2) := hu.option_filter (by poly)
  poly [Scheme.truncate]

/-- Steps 4 and 5: each value is computed once. -/
private theorem lastSteps {S' : Γ.ι → Interface} [∀ i, InterfaceCode (S' i)] {ans : ∀ i, AllowedAnswers (S' i)}
    (hπ : Poly Γ fun i => projL (B i)) (hs : Poly Γ s) (hb : Poly Γ b) (hρ : Poly Γ ρ) (hσ : Poly Γ σ) (hT : Poly Γ T)
    (hp : PolyU Γ p) :
    Brisk Γ ans fun i => (S i).lastSteps (B i) (T i) (b i) (s i) (ρ i) (σ i) (p i) (c i) (w i) := by
  unfold Scheme.lastSteps
  keep hG := hS.gram (y := fun i => (w i).y) hσ (by poly)
  keep hG' := hS.gram (y := fun i => (w i).y') hσ (by poly)
  keep hπ
  keep hu := hS.formed hw hc
  keep hR := hS.matrixFrom hc hρ hσ hp (o := fun i => (w i).o) (by poly) hG hG' hπ hu
  exact .step _ (hS.truncate hT hb hs hG hG' hπ hR hu)

end PolyScheme

section
variable {h : Γ.ι → ℝ} {run : ∀ i, (Fin (m i) → QVec (n i)) → Alg (Ideal (n i) (I i) (O i)) (Option (Z i))}
  (num : ∀ i, (S i).Numbers (B i) (h i) (ε i) (δ i) (b i) (P i) (η i) (rs i) (s i))
  (klein : ∀ i j, 2 * b i * √(log (2 * n i + 4) / π) ≤ (S i).q j * (S i).r j) (hS : PolyScheme Γ S) (hp : PolyU Γ p)
  (hB : Prepared Γ S B)
include num klein hS hp hB

/-- Step 2. -/
private theorem timed_drawText (hσ : Poly Γ σ) (le : ∀ i, s i ≤ σ i) :
    Brisk Γ (fun i => coinAns (O := O i) (n i) (p i) (bd i)) fun i => (S i).drawText (B i) (σ i) := by
  have fine := hB.fine
  poly [Scheme.drawText, Scheme.Numbers.kleinOk]

variable (hrun : Brisk (Γ.ext (fun i => Fin (m i) → QVec (n i)) fun i => (S i).Sample (B i))
    (fun x => idealAns (n x.1) (bd x.1)) fun x => run x.1 x.2.1)
include hrun

/-- Steps 2 and 3. -/
private theorem timed_rawText (hσ : Poly Γ σ) (le : ∀ i, s i ≤ σ i) :
    Brisk Γ (fun i => coinAns (n i) (p i) (bd i)) fun i => (S i).rawText (B i) (run i) (σ i) := by
  have draw := timed_drawText (O := O) (bd := bd) num klein hS hp hB hσ le
  refine draw.bind (draw.weaken.bind (.bind (Feas.feed (ans := fun i => coinAns (n i) (p i) (bd i)) (f := run)
    (brisk_coinAns hrun) Ctx.Le.refl.ext⁺ Poly.var.weaken fun x => ?_) (.pure (by poly))))
  exact (num _).sure_drawText _ (Out.mono idealAns_of_coinAns x.1.2.2)

/-- Steps 2 to 5. -/
private theorem timed_atWidth {c : Γ.ι → Bool} (hs : Poly Γ s) (hb : Poly Γ b) (hρ : Poly Γ ρ) (hσ : Poly Γ σ)
    (hc : Poly Γ c) (hT : Poly Γ T) (le : ∀ i, s i ≤ σ i) :
    Brisk Γ (fun i => coinAns (n i) (p i) (bd i)) fun i =>
      (S i).atWidth (B i) (run i) (T i) (b i) (s i) (ρ i) (σ i) (p i) (c i) :=
  have hπ := hB.proj (fun i => (num i).pair.indep) hS.dim
  (timed_rawText num klein hS hp hB hrun hσ le).bind (by poly [PolyScheme.lastSteps])

variable (hs : Poly Γ s) (hb : Poly Γ b) (draws : ∀ i, ∃ l e, ∀ y, DrawBound (bd i) l e (run i y))
  (hbd : PBd (Γ.ext I fun _ _ => True) fun x => bd x.1 x.2.1)
include hs hb draws hbd

/-- Steps 1 to 5. -/
private theorem timed_steps (hρ : Poly Γ fun i => ratioSq (η i) (rs i) (B i) (s i)) (hT : Poly Γ T) :
    Brisk Γ (fun i => askAns (bd i)) fun i => (coinText (p i)).inl.bind fun x =>
      (Alg.step [7, 1, 1, 2] (widthRat (ratioSq (η i) (rs i) (B i) (s i)) (s i) (p i) x)).bind fun σ =>
        ((S i).atWidth (B i) (run i) (T i) (b i) (s i) (ratioSq (η i) (rs i) (B i) (s i)) σ (p i) (x.1 = 1)).subst
          (withCoins (p i)) := by
  let Δ := Γ.ext (fun _ => ℕ × ℕ) fun i => (coinText (p i)).inl.Out (askAns (O := O i) (bd i))
  have φ : Δ.Le Γ (·.1) := Ctx.Le.refl.ext
  have hσ : Poly Δ fun x => widthRat (ratioSq (η x.1) (rs x.1) (B x.1) (s x.1)) (s x.1) (p x.1) x.2.1 :=
    poly_widthRat (hρ.le φ) (hs.le φ) (hp.le φ) .var fun x => sure_coinText _ _ (out_inl.1 x.2.2)
  refine (timed_coinText hp).inl.bind (.step_share hσ fun {Q} hσ => ?_)
  let Δ' := Δ.ext (fun _ => ℚ) Q
  have ψ : Δ'.Le Γ fun x => x.1.1 := φ.ext
  have step : Brisk (Δ'.ext (fun x => Fin (m x.1.1) → QVec (n x.1.1)) fun x => (S x.1.1).Sample (B x.1.1))
      (fun x => idealAns (n x.1.1.1) (bd x.1.1.1)) fun x => run x.1.1.1 x.2.1 :=
    Feas.feed (ans := fun i => idealAns (n i) (bd i)) (f := run) hrun ψ.ext .var fun x => x.2.2
  have coin : Poly Δ fun x => decide (x.2.1.1 = 1) := by unfold Δ; poly
  have bit : Poly Δ' fun x => decide (x.1.2.1.1 = 1) := coin.weaken
  have rest := timed_atWidth (Γ := Δ') (bd := fun x => bd x.1.1) (run := fun x => run x.1.1) (fun x => num x.1.1)
    (fun x => klein x.1.1) (hS.le ψ) (hp.le ψ) (hB.le ψ) step (hs.le ψ) (hb.le ψ) (hρ.le ψ) hσ bit (hT.le ψ)
    fun x => (num _).le_widthRat ..
  refine timed_withCoins (hS.dim.le ψ) (hp.le ψ) rest (fun x => ?_)
    (hbd.le (ψ.ext.cut (P := fun _ _ => True) .var fun _ => trivial))
  obtain ⟨_, _, draws⟩ := draws x.1.1
  exact ((num _).draws_rawText (klein _) ((num _).le_widthRat ..) fun y _ => draws y).asks.bind fun _ _ =>
    .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind .step

/-- Proposition A.4: the running time of the modified trial. -/
theorem Scheme.timed_text (hδ : Poly Γ δ) (hη : Poly Γ η) (hrs : Poly Γ rs) :
    Brisk Γ (fun i => askAns (bd i)) fun i => (S i).text (B i) (run i) (δ i) (b i) (η i) (rs i) (s i) (p i) := by
  have hρ := hB.ratioSq (fun i => (num i).pair.indep) hη hrs hs
  refine .step_share hp fun {U} precision => .step_share hρ.weaken fun {R} ratio => ?_
  let Δ := (Γ.ext (fun _ => UnaryNumber) U).ext (fun _ => ℚ) R
  have φ : Δ.Le Γ (·.1.1) := Ctx.Le.refl.ext⁺
  refine .step_share (poly_cutoffApx (Γ := Δ) (fun x => (num x.1.1).toParams) (hS.dim.toPoly.le φ)
    (hS.count.toPoly.le φ) (hδ.le φ) ratio precision.weaken fun _ => one_le_ratioSq ..) fun {Q} cutoff => ?_
  exact timed_steps (Γ := Δ.ext _ Q) (bd := fun x => bd x.1.1.1) (run := fun x => run x.1.1.1) (fun x => num x.1.1.1)
    (fun x => klein x.1.1.1) (hS.le φ.ext) precision.weaken⁺ (hB.le φ.ext)
    (Feas.feed (ans := fun i => idealAns (n i) (bd i)) (f := run) hrun φ.ext⁺ .var fun x => x.2.2)
    (hs.le φ.ext) (hb.le φ.ext) (fun x => draws x.1.1.1)
    (hbd.le (φ.ext.ext.cut (P := fun _ _ => True) .var fun _ => trivial)) ratio.weaken cutoff

end

/-! ## Combining procedures -/

section
variable {q : ∀ i, Fin (m i) → ℕ} {r : ∀ i, Fin (m i) → ℚ} {y : ∀ i, Fin (m i) → QVec (n i)}

/-- The coefficients of several vectors. -/
theorem poly_coords_family {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] {y : ∀ i, J i → QVec (n i)}
    (dual : Poly Γ fun i => (gramL (B i))⁻¹ * rowsOf (B i)) (hy : Poly Γ y) : Poly Γ fun i l => coords (B i) (y i l) :=
  (hy.fun_map (φ := fun i v => ((gramL (B i))⁻¹ * rowsOf (B i)) *ᵥ v) (.mulVec (.const 1) dual.weaken .var)).congr
    fun _ => funext fun _ => (mulVec_mulVec ..).symm

/-- The entries of the input are read off the coefficients `c`. -/
private theorem poly_entries {c : ∀ i, Fin (m i) → Fin (B i).length → ℚ} {w : ∀ i, Input (n i - (B i).length) (q i)}
    (hn : PolyU Γ n) (hq : Poly Γ q) (hB : Poly Γ B) (hc : Poly Γ c) (hw : Poly Γ w) :
    Poly Γ fun i l (j : Fin (n i)) => if h : j.1 < (B i).length then ((q i l * c i l ⟨j, h⟩).num : ZMod (q i l))
      else w i l ⟨j - (B i).length, by omega⟩ := by
  have modulus : Poly (Γ.all fun i => Fin (m i)) fun x => q x.1 x.2.1 := by poly
  poly

omit [∀ i, Enc (Z i)] in
private theorem poly_formInput [∀ i l, NeZero (q i l)] {w : ∀ i, Input (n i - (B i).length) (q i)} (hn : PolyU Γ n)
    (hq : Poly Γ q) (hB : Prepared Γ S B) (hy : Poly Γ y) (hw : Poly Γ w) :
    Poly Γ fun i => formInput (B i) (y i) (w i) := by
  have modulus : Poly (Γ.all fun i => Fin (m i)) fun x => q x.1 x.2.1 := by poly
  have inputs : Small Γ (fun i => Input (n i) (q i)) fun i _ => Fin (m i) → Fin (n i) → True :=
    .lam (P := fun i _ _ => Fin (n i) → True) hq.enum_of_fun (.pi (.fin hn.weaken) (.zmod modulus))
  refine .resize_small ?_ inputs fun _ _ _ => trivial
  exact (poly_coords_family hB.dual hy).share fun kept =>
    poly_entries hn.weaken hq.weaken hB.basis.weaken kept hw.weaken

theorem polyScheme_comb (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hr : Poly Γ r) :
    PolyScheme Γ fun i => combScheme (n i) (q i) (r i) where
  dim := hn
  count := hm
  q := hq
  r := hr
  comb := (Poly.vecMul (.const 1) (.fin hn.weaken) Poly.var.fst.ratV Poly.var.snd.matrix_of).congr fun _ =>
    vecMul_eq_sum ..
  nsq := by poly [combScheme]
  sig := by poly [combScheme]

variable [∀ i l, NeZero (q i l)]

theorem timed_pickInput {k : Γ.ι → ℕ} (hk : PolyU Γ k) (hq : Poly Γ q) :
    Brisk Γ (fun i => idealAns (O := O i) (n i) (bd i)) fun i => pickInput (k i) (q i) :=
  .bind (.tab (by poly) (.tab (by poly) (timed_pick (by poly) fun _ => NeZero.one_le))) (.pure (by poly))

theorem timed_combRunText {t : ∀ i, Input (n i) (q i) → Alg (Ideal (n i) (I i) (O i)) (Option (Z i))}
    (hn : PolyU Γ n) (hq : Poly Γ q) (hB : Prepared Γ S B) (hy : Poly Γ y)
    (timed : Brisk (Γ.all fun i => Input (n i) (q i)) (fun x => idealAns (n x.1) (bd x.1)) fun x => t x.1 x.2.1) :
    Brisk Γ (fun i => idealAns (n i) (bd i)) fun i => combRunText (t i) (B i) (y i) :=
  have basis := hB.basis
  (timed_pickInput (by poly) hq).bind (.step_share
    (poly_formInput hn.weaken hq.weaken (hB.le Ctx.Le.refl.ext) hy.weaken .var) fun input =>
      Feas.feed (ans := fun i => idealAns (n i) (bd i)) (f := t) timed Ctx.Le.refl.ext⁺ input fun _ => trivial)

/-- P02 Proposition A.4: the running time of the trials of Algorithms 7.1, 8.4 and 11.4, for every oracle, if the bound
for the running time of `t` is polynomial. -/
theorem timed_combTrial {h : Γ.ι → ℝ} {l : Γ.ι → ℕ}
    {t : ∀ i, Input (n i) (q i) → Alg (Ideal (n i) (I i) (O i)) (Option (Fin (m i) → ℤ))}
    (num : ∀ i, CombNumbers (n i) (q i) (r i) (h i) (ε i) (δ i) (b i) (P i) (η i) (rs i))
    (runs : ∀ i, CombRuns (bd i) (l i) (t i)) (hn : PolyU Γ n) (hm : PolyU Γ m) (hl : Poly Γ l) (hδ : Poly Γ δ)
    (hb : Poly Γ b) (hη : Poly Γ η) (hrs : Poly Γ rs) (hq : Poly Γ q) (hr : Poly Γ r)
    (hbd : PBd (Γ.ext I fun _ _ => True) fun x => bd x.1 x.2.1)
    (timed : Brisk (Γ.all fun i => Input (n i) (q i)) (fun x => idealAns (n x.1) (bd x.1)) fun x => t x.1 x.2.1) :
    Brisk (Γ.query (fun i => trialSig (n i)) fun i x => TrialPair (b i) x.1 x.2) (fun x => askAns (bd x.1)) fun x =>
      combTrial (r x.1) (t x.1) (δ x.1) (b x.1) (η x.1) (rs x.1) (l x.1) x.2.1 := by
  let Δ := Γ.ext (fun i => List (QVec (n i)) × ℚ) fun i x => TrialPair (b i) x.1 x.2
  have hp : PolyU Γ fun i => coinP (n i) (m i) (trialK 1 (n i) (m i) (δ i) (b i) (η i) (rs i))
    (l i + m i * n i + 2 * m i + 2) (δ i) := by poly
  refine Prepared.brisk (Γ := Δ) (S := fun x => combScheme (n x.1) (q x.1) (r x.1)) hn.weaken hq.weaken Poly.var.fst
    fun {Θ ψ} hψ hB => ?_
  have φ : Θ.Le Γ fun x => (ψ x).1 := hψ.trans Ctx.Le.refl.ext
  refine Scheme.timed_text (Γ := Θ) (fun x => (num (ψ x).1).numbers (ψ x).2.2) (fun x => (num (ψ x).1).klein)
    ((polyScheme_comb hn hm hq hr).le φ) (hp.le φ) hB ?_ (Poly.var.snd.le hψ) (hb.le φ) (fun x => ?_)
    (hbd.le (φ.ext.cut (P := fun _ _ => True) .var fun _ => trivial)) (hδ.le φ) (hη.le φ) (hrs.le φ)
  · exact timed_combRunText (hn.le φ.ext) (hq.le φ.ext) (hB.le Ctx.Le.refl.ext) .var (by poly)
  · obtain ⟨e, draws⟩ := runs (ψ x).1
    exact ⟨_, _, draws_combRunText draws⟩

end

/-! ## Theorems 6.6 and 8.3 with the trials -/

/-- On the pairs with `ok`, and for the answers `A`, the trials `tr` run in polynomial time and return vectors of the
right form. -/
structure TimedTrial (Γ : Ctx) {n : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    (A : ∀ i, AllowedAnswers (S i)) (b : Γ.ι → ℚ)
    (ok : ∀ i, (trialSig (n i)).Query → Prop) (tr : ∀ i, ∀ _ : (trialSig (n i)).Query, Alg (S i) (QOut (n i))) :
      Prop where
  form : ∀ i q, ok i q → (tr i q).Sure (A i) (trialAns (b i) q)
  event : ∀ i q, (tr i q).Event
  brisk : Brisk (Γ.query (fun i => trialSig (n i)) ok) (fun x => A x.1) fun x => tr x.1 x.2.1

/-- An algorithm that asks for trials on small pairs with `ok` only is run with the trials `tr`. -/
private theorem TimedTrial.subst {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {A : ∀ i, AllowedAnswers (S i)}
    {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg (trialSig (n i)) (γ i)} {ok tr}
    (h : TimedTrial Γ (n := n) A b ok tr) (asks : ∀ i, (t i).Asks (trialAns (b i)) (ok i))
    (pairs : Small Γ (fun i => List (QVec (n i)) × ℚ) fun i q => (t i).Asked (trialAns (b i)) q)
    (brisk : ∀ {ans : ∀ i, AllowedAnswers (trialSig (n i))}, (∀ i q o, ok i q → ans i q o → trialAns (b i) q o) →
      SmallAns Γ ans → Brisk Γ ans t) :
    Brisk Γ A fun i => (t i).subst (S := trialSig (n i)) (tr i) := by
  have asked i q (o : (t i).Asked (fun q a => (t i).Asked (trialAns (b i)) q ∧ (tr i q).Out (A i) a) q) :
      (t i).Asked (trialAns (b i)) q := o.mono fun q a e => h.form i q (asks i q e.1) a e.2
  have timed := h.brisk.extMono asks
  have small := smallAns_of_pairs pairs (out := fun i q => (tr i q).Out (A i)) timed.small
  exact (brisk (fun i q o e e' => h.form i q e o e'.2) small).subst
    (timed.extMono asked) (fun i q o a e => ⟨asked i q o, e⟩) h.event

/-- The numbers of Theorems 6.6 and 8.3 are given, and `K` and `1 / κ` are polynomially bounded. -/
structure TrialsGiven (Γ : Ctx) (n : Γ.ι → ℕ) (ε : Γ.ι → ℝ) (b P κ K η : Γ.ι → ℚ) : Prop
    extends PassGiven Γ n ε b P κ K η where
  hκ : Poly Γ κ
  hK : Poly Γ K
  bd_K : PBd Γ fun i => ⌈K i⌉₊
  bd_inv_κ : PBd Γ fun i => ⌈(κ i)⁻¹⌉₊

theorem bd_inv_kappa (pos : ∀ i, 0 < δ i) (hδ : PBd Γ fun i => ⌈1 / δ i⌉₊) : PBd Γ fun i => ⌈(0.4 * δ i)⁻¹⌉₊ :=
  ((PBd.const 3).mul hδ).of_le fun i => Nat.ceil_le.2 (by logs [pos i])

/-- The numbers `ε`, `b`, `η̂`, `0.4 δ` and `2 K` are computed once; what follows reads them from their records. -/
theorem brisk_withNumbers {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, ℚ → ℚ → ℚ → ℚ → Alg (S i) (γ i)} {N : Γ.ι → ℕ} {h : Γ.ι → ℝ}
    {ε : Γ.ι → ℚ} (params : ∀ i, Params (n i) (m i) (h i) (ε i) (δ i) (b i) (3 / 2) (etaApx (ε i)))
    (one_le : ∀ i, 1 ≤ N i) (hN : PolyU Γ N) (hn : PolyU Γ n) (hm : PolyU Γ m) (hε : Poly Γ ε) (hδ : Poly Γ δ)
    (hδ' : PBd Γ fun i => ⌈1 / δ i⌉₊) (hb : Poly Γ b) (hrs : Poly Γ rs)
    (ht : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ →
      let K i : ℚ := 2 * trialK (N i) (n i) (m i) (δ i) (b i) (etaApx (ε i)) (rs i)
      TrialsGiven Δ (n <| φ ·) (fun j => ε (φ j)) (b <| φ ·) (fun _ => 3 / 2) (fun j => 0.4 * δ (φ j)) (K <| φ ·)
        (fun j => etaApx (ε (φ j))) →
      Brisk Δ (ans <| φ ·) fun j => t (φ j) (b (φ j)) (0.4 * δ (φ j)) (K (φ j)) (etaApx (ε (φ j)))) :
    Brisk Γ ans fun i => withNumbers (N i) (n i) (m i) (ε i) (δ i) (b i) (rs i) (t i) := by
  have mem i : 0 < ε i ∧ ε i ≤ 1 :=
    ⟨mod_cast (params i).eps_pos, mod_cast (params i).eps_small.trans (by norm_num : _ ≤ (1 : ℝ))⟩
  have bd_K : PBd Γ fun i => ⌈(2 * trialK (N i) (n i) (m i) (δ i) (b i) (etaApx (ε i)) (rs i) : ℚ)⌉₊ :=
    ((PBd.const 2).mul (trialK.polyU hN hn hm hδ hb (poly_etaApx hε mem) hrs).bd).of_le fun i =>
      Nat.ceil_le.2 (by norm_cast)
  have bd_inv_κ := bd_inv_kappa (fun i => mod_cast (params i).delta_pos) hδ'
  refine .step_share (hε.mk hb) fun chosen => .step_share (poly_etaApx chosen.fst fun _ => mem _) fun hη => ?_
  have hK := trialK.polyU hN.weaken⁺ hn.weaken⁺ hm.weaken⁺ hδ.weaken⁺ chosen.snd.weaken hη hrs.weaken⁺
  refine .step_share (((Poly.const 0.4).rat_mul hδ.weaken⁺).mk ((Poly.const 2).rat_mul hK.toPoly.rat_natCast))
    fun bounds => ht Ctx.Le.refl.ext⁺ ?_
  exact ⟨⟨hn.weaken⁺, chosen.snd.weaken⁺, .const _, hη.weaken, fun _ => (params _).le_eta,
    fun _ => (params _).trialParams_trialK (one_le _)⟩, bounds.fst, bounds.snd, bd_K.weaken⁺,
    bd_inv_κ.weaken⁺⟩

namespace TrialsGiven

/-- Theorem 6.6 with the trials `tr`: the running time. -/
theorem brisk_fromTrials (g : TrialsGiven Γ n ε b P κ K η) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {A : ∀ i, AllowedAnswers (S i)} {tr} (hB : Poly Γ B) (indep : ∀ i, Indep (B i))
    (trial : TimedTrial Γ A b (fun i x => TrialPair (b i) x.1 x.2) tr) :
    Brisk Γ A fun i => (fromTrials (b i) (P i) (κ i) (K i) (η i) (B i)).subst (S := trialSig (n i)) (tr i) :=
  have variants := variants_dil g.hn fun i => (g.params i).two_le
  trial.subst (fun i => (fromTrials_spec (diff := False) (g.params i) (g.le_η i) (indep i)).asks)
    (variants.small_fromTrials_asked g.hb g.hP g.hη g.le_η g.params hB indep fun _ => trivial) fun form =>
      variants.brisk_fromTrials g.hb g.hP g.hη g.le_η g.params hB indep (fun _ => trivial) g.hκ g.hK g.bd_K g.bd_inv_κ
        fun i q o pair _ => form i q o pair

variable {A : ∀ i, AllowedAnswers (Ask (I i) (O i))}

section
variable (g : TrialsGiven Γ n ε b P κ K η) {B X : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B)
  (basis : ∀ i, Common.HasIndependentColumns (B i))
  {tr : ∀ i, ∀ _ : (trialSig (n i)).Query, Alg (Ask (I i) (O i)) (QOut (n i))}
include g hB basis

@[inherit_doc brisk_fromTrials]
theorem brisk_minimaText (trial : TimedTrial Γ A b (fun i x => TrialPair (b i) x.1 x.2) tr) :
    Brisk Γ A fun i => minimaText (b i) (P i) (κ i) (K i) (η i) (tr i) (B i) :=
  .bind (g.brisk_fromTrials (poly_cols_sq hB) (fun i => indep_cols.2 (basis i)) trial) (by poly)

/-- The same for module lattices; the matrix of `x` is computed once. -/
theorem brisk_minimaTextO {N : Γ.ι → ℕ} (hN : PolyU Γ N) (hX : Poly Γ X) (root : ∀ i, IsRoot (N i) (X i))
    (mod : ∀ i, IsMod (X i) (latL (cols (B i))))
    (trial : TimedTrial Γ A b (fun i x => TrialPair (b i) x.1 x.2 ∧ IsMod (X i) (latL x.1)) tr) :
    Brisk Γ A fun i => minimaTextO (N i) (X i) (b i) (P i) (κ i) (K i) (η i) (tr i) (B i) := by
  have indep i : Indep (cols (B i)) := indep_cols.2 (basis i)
  have variants := variants_dilO g.hn (fun i => (g.params i).two_le) hN hX root
  have pairs := variants.small_fromTrials_asked g.hb g.hP g.hη g.le_η g.params (poly_cols_sq hB) indep mod
  refine .bind (trial.subst (fun i => (fromTrialsO_spec (diff := False) (g.params i) (g.le_η i) (indep i) (root i)
    (mod i)).asks) pairs fun form small => ?_) (by poly)
  refine .share hX fun kept => ?_
  exact (variants_dilO g.hn.weaken (fun p => (g.params p.1).two_le) hN.weaken kept (root ·.1)).brisk_fromTrials
    g.hb.weaken g.hP.weaken g.hη.weaken (g.le_η ·.1) (g.params ·.1) (poly_cols_sq hB).weaken (indep ·.1) (mod ·.1)
    g.hκ.weaken g.hK.weaken g.bd_K.weaken g.bd_inv_κ.weaken (fun p q o pair mod => form p.1 q o ⟨pair, mod⟩)
    (small.le Ctx.Le.refl.ext)

end

/-- Theorem 8.3 with the trials `tr`: the running time. -/
theorem brisk_closestText (g : TrialsGiven Γ (n · + 1) ε b P κ K η) {x : ∀ i, RatMatrix (n i) (n i) × QVec (n i)}
    (hx : Poly Γ x) (basis : ∀ i, Common.HasIndependentColumns (x i).1) (bound : PBd Γ fun i => ⌈b i * P i * η i⌉₊)
    {tr : ∀ i, ∀ _ : (trialSig (n i + 1)).Query, Alg (Ask (I i) (O i)) (QOut (n i + 1))}
    (trial : TimedTrial Γ (n := (n · + 1)) A b (fun i x => TrialPair (b i) x.1 x.2) tr) :
    Brisk Γ A fun i => closestText (b i) (P i) (κ i) (K i) (η i) (tr i) (x i) := by
  have indep i : Indep (cols (x i).1) := indep_cols.2 (basis i)
  have columns := poly_cols hx.snd.enum_of_fun.un hx.fst
  have pairs := small_closest_asked g.hb g.hP g.hη g.le_η columns hx.snd g.params indep
  refine .bind (trial.subst (fun i => (closest_spec (g.params i) (g.le_η i) (indep i) List.length_ofFn).asks) pairs
    fun form small => ?_) (.pure (.some .var))
  exact brisk_closest g.hb g.hP g.hη g.le_η columns hx.snd g.params indep g.hκ g.hK g.bd_K g.bd_inv_κ bound form small

end TrialsGiven

end QL.P02
