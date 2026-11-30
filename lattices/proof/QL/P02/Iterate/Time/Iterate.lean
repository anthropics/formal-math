/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Time.Basic
import QL.Num.Logs.Basic

/-! # Paper 2, Propositions 22.2 and B.2: the numbers and the running time of Iterate -/

public section

namespace QL.P02

open Alg Matrix Real

section
variable {S : Interface} {n k k' m q p : ℕ} {ans : AllowedAnswers S} {D : Draws S ℚ k m q p}
  {samp samp' : ℚ → Alg S (QVec n)}

/-- The samplers differ only in queries on which the possible answers do not depend. -/
private theorem out_drawOmega {h : ∀ x, Alg S (S.Answer x)} (blind : ∀ x, (h x).Out ans = ans x)
    (same : ∀ σ, (samp σ).subst h = (samp' σ).subst h) {P : Setup ℚ n k' q} {ϱ p₀ ω}
    (out : (P.drawOmega D samp ϱ p₀).Out ans ω) : (P.drawOmega D samp' ϱ p₀).Out ans ω := by
  rw [← funext blind, ← out_subst] at out ⊢
  simpa only [Setup.drawOmega, drawMom, rep, drawBatch, drawExp, drawPoints, subst, subst_mapA, subst_tab, same]
    using out

theorem out_round {P : Setup ℚ n k' q} {err l ϱ ε₀ N ω} (h : (P.round D samp err l ϱ ε₀ N).Out ans (.inl ω)) :
    (P.drawOmega D samp ϱ (ε₀ / (5 * (P.stages ϱ + 1) * N))).Out ans ω := by
  obtain ⟨ω', drawn, r, -, last⟩ := h
  rcases r with _ | _ <;> cases out_step.1 last
  exact drawn

theorem out_roundAt {I : Iter ℚ n} {G : Gauss S ℚ n k m q I.B.length} {fin c U U'}
    (h : (I.roundAt D G fin c U).Out ans (.inl U')) :
    ∃ ω, U' = some (I.rho q c, ω, G.write (I.lgR q) (I.rho q c) ω) ∧ ((I.setup q).drawOmega D (I.sampler G U)
      (I.rho q c) (I.ε₀ q / (5 * ((I.setup q).stages (I.rho q c) + 1) * I.tests))).Out ans ω := by
  obtain ⟨ω | x, tested, next⟩ := out_step_bind.1 h
  · refine ⟨ω, ?_, out_round tested⟩
    dsimp only at next
    split at next
    · obtain ⟨_, -, ⟨⟩⟩ := next
    · cases out_step_bind.1 next; rfl
  · obtain ⟨_, -, ⟨⟩⟩ := next

/-- The possible outputs of the quantum step do not depend on the decoder. -/
private theorem out_drawOmega_fixed [Rounding] {J : Job n} {write} {U : Option (ℚ × Omega ℚ n J.k J.m J.q × BinaryTree)}
    {ϱ p₀ ω} (out : (J.setup.drawOmega J.draws (J.iter.sampler (J.gauss write) U) ϱ p₀).Out finAns ω) :
    (J.setup.drawOmega J.draws (J.iter.sampler (J.gauss write) (U.map fun _ => (1, [], .nil))) ϱ p₀).Out finAns ω :=
  out_drawOmega (S := J.Sig) (by rintro (_ | _) <;> rfl) (fun _ => by cases U <;> rfl) out (h := Sum.rec
    (fun x => ask (S := J.Sig) (.inl x)) fun x => ask (S := J.Sig) (.inr (x.1, 1, [], .nil, 0, 0)))

end

variable {Γ : Ctx} {n p c l : Γ.ι → ℕ} {ε ϱ r s σ : Γ.ι → ℚ}

/-- After `3 lg (r₀ / qϱ)` rounds the width has its last value. -/
private theorem width_eq_last {n q : ℕ} (I : Iter ℚ n) (h : 0 < q * I.ϱ) :
    I.r q (3 * ⌈I.r₀ q / (q * I.ϱ)⌉₊.size) = q * I.ϱ := by
  refine max_eq_left ?_
  have ratio_le : I.r₀ q ≤ 2 ^ ⌈I.r₀ q / (q * I.ϱ)⌉₊.size * (q * I.ϱ) :=
    (div_le_iff₀ h).1 (Nat.le_two_pow_size_ceil _)
  generalize Nat.size _ = s at *
  calc (3 / 4) ^ (3 * s) * I.r₀ q ≤ (3 / 4) ^ (3 * s) * (2 ^ s * (q * I.ϱ)) := by gcongr
    _ = ((3 / 4) ^ 3 * 2) ^ s * (q * I.ϱ) := by rw [← mul_assoc, pow_mul, ← mul_pow]
    _ ≤ q * I.ϱ := mul_le_of_le_one_left h.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem polyU_rounds {q : Γ.ι → ℕ} {I : ∀ i, Iter ℚ (n i)} (hq : Poly Γ q) (hϱ : Poly Γ fun i => (I i).ϱ)
    (floor : Poly Γ fun i => (I i).floor) (pos : ∀ i, 0 < q i * (I i).ϱ) : PolyU Γ fun i => (I i).rounds (q i) := by
  have r₀ : Poly Γ fun i => (I i).r₀ (q i) := by poly [Iter.r₀]
  have last : PolyU Γ fun i => 3 * ⌈(I i).r₀ (q i) / (q i * (I i).ϱ)⌉₊.size := by poly
  have reached i := width_eq_last (I i) (pos i)
  exact (Poly.un_sInf (T := fun i j => (I i).r (q i) j = q i * (I i).ϱ) (fun i => ⟨_, reached i⟩)
    (last.bd.of_le fun i => Nat.sInf_le (reached i)) (by poly [Iter.r])).un_succ

/-- P02 Proposition B.2: `p₁` is polynomially bounded. -/
@[poly] theorem polyU_precFor {H : Γ.ι → ℕ} (hp : PolyU Γ p) (hn : PolyU Γ n) (hε : Poly Γ ε) (hH : Poly Γ H) :
    PolyU Γ fun i => precFor (p i) (n i) (ε i) (H i) := by
  unfold precFor
  poly

/-- P02 Proposition B.2: the same for Iterate. -/
theorem polyU_precOf {B : ∀ i, List (QVec (n i))} (hp : PolyU Γ p) (hn : PolyU Γ n) (hε : Poly Γ ε) (hϱ : Poly Γ ϱ)
    (hB : Poly Γ fun i => gsMaxSq (B i)) : PolyU Γ fun i => precOf (p i) (ε i) (ϱ i) (B i) := by poly [precOf]

theorem Job.Given.bits [Rounding] [Rounding.Fast] {J : ∀ i, Job (n i)} (hJ : Job.Given Γ J) :
    PBdR Γ fun i => (J i).iter.bits := by
  refine ⟨_, PolyU.bd (by poly), fun i => (abs_of_nonneg ?_).trans_le (hJ.ok i).iter.bits_le⟩
  exact zero_le_two.trans (hJ.ok i).good.two_le_bits

namespace Job.Known

variable [Rounding] {J : ∀ i, Job (n i)} (hJ : Job.Known Γ J)
include hJ

/-! ### The numbers -/

@[poly] theorem floor : Poly Γ fun i => (J i).iter.floor := (hJ.reals.list_getD (.const 4) (.const 0) :)

theorem r₀ : Poly Γ fun i => (J i).iter.r₀ (J i).q := by
  poly [Iter.r₀]

@[poly] theorem rhoUp : Poly Γ fun i => (J i).iter.rhoUp := (hJ.reals.list_getD (.const 6) (.const 0) :)

@[poly] theorem sigmaUp : Poly Γ fun i => (J i).iter.sigmaUp := (hJ.reals.list_getD (.const 5) (.const 0) :)

theorem lgR : PolyU Γ fun i => (J i).iter.lgR (J i).q := by
  have longest : Poly Γ fun i => ((dualL (J i).B).map normSq).foldr max 0 :=
    (hJ.dual.list_map (poly_normSq .var)).rat_foldr_max
  simp only [Iter.lgR, Rat.cast_id]
  exact Poly.un_max (.const (UnaryNumber.mk 1)) ((Poly.const 4).un_clog (by poly))

variable [Rounding.Fast]

theorem rounds : PolyU Γ fun i => (J i).iter.rounds (J i).q :=
  polyU_rounds hJ.hq hJ.hϱ hJ.floor fun i => mul_pos (hJ.ok i).good.q_pos (hJ.ok i).ϱ_pos

theorem ε₀ : Poly Γ fun i => (J i).iter.ε₀ (J i).q := by
  poly [Iter.ε₀, hJ.rounds]

@[poly] theorem count : PolyU Γ fun i => (J i).iter.count :=
  .of_bd (hJ.counts.list_getD (.const 0) (.const 0)) (((hJ.inv_ε.mul hJ.bits).pow 9).ceil.of_le fun i =>
    Nat.cast_le (α := ℝ).1 ((hJ.ok i).good.count_le.1.trans (Nat.le_ceil _)))

derive_poly Iter.f₀ given (K := ℚ), (I := J.iter)

private theorem log_bd (c : ℚ) : PLog Γ fun i => (c / ((J i).iter.ε₀ (J i).q : ℚ)) :=
  (PLog.ratCast (q := fun i => c / (J i).iter.ε₀ (J i).q) (by poly [hJ.ε₀])).congr fun _ => by push_cast; rfl

@[poly] theorem tests : PolyU Γ fun i => (J i).iter.tests := by
  have inv : PBdR Γ fun i => (((J i).iter.f₀ : ℚ) : ℝ)⁻¹ := by
    refine ((hJ.inv_ε.mul hJ.bits).pow 10).of_le fun i => ?_
    have good := (hJ.ok i).good
    exact (abs_of_pos (inv_pos.2 good.f₀_pos)).trans_le (good.count_le.2.trans (le_abs_self _))
  have slope : PBdR Γ fun _ => 2.1 := .of_abs_le 3 fun _ => by norm_num [abs_of_pos]
  have bound : PBdR Γ fun i => 2 * (log ((5 : ℚ) / ((J i).iter.ε₀ (J i).q : ℚ)) + 2.1 * n i) *
      (((J i).iter.f₀ : ℚ) : ℝ)⁻¹ := by poly [hJ.log_bd 5]
  exact .of_bd (hJ.counts.list_getD (.const 1) (.const 0))
    (((PBd.const 2).mul bound.ceil).of_le fun i => (hJ.ok i).good.tests.2)

@[poly] theorem runs : PolyU Γ fun i => (J i).iter.runs := by
  have bound : PBdR Γ fun i => 54 * ((J i).B.length + log ((1 : ℚ) / ((J i).iter.ε₀ (J i).q : ℚ))) := by
    poly [hJ.log_bd 1]
  refine .of_bd (hJ.counts.list_getD (.const 2) (.const 0)) (((PBd.const 2).mul bound.ceil).of_le fun i => ?_)
  simpa using (hJ.ok i).good.runs.2

theorem large : Poly Γ fun i => (J i).iter.Large := by
  poly [Iter.Large]

end Job.Known

namespace Job.Given

variable [Rounding] [Rounding.Fast] {J : ∀ i, Job (n i)} (hJ : Job.Given Γ J)
include hJ

/-- If (22.1) fails, `2^n` is polynomially bounded. -/
theorem two_pow (no : ∀ i, ¬(J i).iter.Large) : PBd Γ fun i => 2 ^ n i := by
  refine ((hJ.bits.mul hJ.inv_ε).pow largeC).ceil.of_le fun i => Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _))
  have good := (hJ.ok i).good
  have ratio_pos : 0 < (J i).iter.bits / (J i).ε := div_pos (two_pos.trans_le good.two_le_bits) good.ε_pos
  have rank_lt : n i < largeC * log ((J i).iter.bits / (J i).ε) := not_le.1 (mt good.large (no i))
  rw [← div_eq_mul_inv]
  generalize (J i).iter.bits / (J i).ε = x at *
  calc ((2 ^ n i : ℕ) : ℝ) ≤ exp (n i) := by logs
    _ ≤ x ^ largeC := by logs

/-- The case of small `n`. -/
theorem small (no : ∀ i, ¬(J i).iter.Large) :
    Brisk Γ (fun _ => finAns) fun i => ((J i).iter.small : Alg (J i).Sig _) := by
  have rank : PBd Γ fun i => 2 ^ (J i).B.length :=
    (hJ.two_pow no).of_le fun i => Nat.pow_le_pow_right two_pos (hJ.ok i).indep.length_le
  have posDef i : (gramL (J i).B).PosDef := (hJ.ok i).indep.posDef
  have shortest : Poly Γ fun i => Voronoi.shortest (gramL (J i).B)⁻¹ :=
    Voronoi.poly_shortest hJ.frame.snd.fst (fun i => (posDef i).inv) rank
  have minima : Poly Γ fun i => exactMinima (J i).B :=
    (Common.Mic08.poly_exactSMP hJ.hn hJ.hB.un_length rank (by poly) fun i => indep_iff_rat.1 (hJ.ok i).indep).ofFn_fun
  have dual : Poly Γ fun i => Minimal.dual (J i).B := show Poly Γ fun i => exactDual (J i).B from
    hJ.point (.un_const 0) shortest
  simp only [Iter.small, Rat.cast_id]
  refine .bind (.step _ minima) (.bind (.step _ dual.weaken) ?_)
  poly [poly_zero hJ.hn]

/-! ### The samples -/

variable {write : ∀ i, (J i).Drafts}

@[poly] theorem onX (hr : Poly Γ r) : Brisk Γ (fun _ => finAns) fun i => ((J i).gauss (write i)).onX (r i) :=
  coins (hJ.computed.onX hr)

@[poly] theorem onG (hl : PolyU Γ l) (hs : Poly Γ s) :
    Brisk Γ (fun _ => finAns) fun i => ((J i).gauss (write i)).onG (l i) (s i) :=
  coins (hJ.computed.onG hl hs)

omit [Rounding.Fast] in
@[poly] theorem qs {ω : ∀ i, Omega ℚ (n i) (J i).k (J i).m (J i).q} (hl : PolyU Γ l) (hϱ : Poly Γ ϱ) (hω : Poly Γ ω)
    {U : Γ.ι → BinaryTree} (hU : Poly Γ U) (hs : Poly Γ s) (hr : Poly Γ r) :
    Brisk Γ (fun _ => finAns) fun i => ((J i).gauss (write i)).qs (l i) (ϱ i) (ω i) (U i) (s i) (r i) := by
  refine Feas.inr (.ask (S := fun i => (J i).Step) (Poly.mk hl (by poly)) ?_)
  refine (Small.pi (.fin hJ.hB.un_length) (.int_abs_le_two_pow hl.bd)).mono fun _ y h c => le_trans ?_ (h c)
  linarith [abs_nonneg (y c)]

end Job.Given

/-- The circuits of the decoders are written in polynomial time; the writer is handed the dual basis and the numbers. -/
@[expose] def Job.Drafted (Γ : Ctx) [Rounding] {n : Γ.ι → ℕ} (J : ∀ i, Job (n i)) (write : ∀ i, (J i).Drafts) : Prop :=
  Poly (Γ.ext (fun i => (J i).Fixed × UnaryNumber × ℚ × Omega ℚ (n i) (J i).k (J i).m (J i).q)
    fun i x => x.1 = (J i).fixed) fun x => write x.1 x.2.1.2.1.n x.2.1.2.2.1 x.2.1.2.2.2

namespace Job.Drafted

local_rules [le] Drafted

variable [Rounding] {J : ∀ i, Job (n i)}

/-- Nothing is written. -/
theorem blank : Job.Drafted Γ J fun _ _ _ _ => .nil := Poly.const _

theorem app {write : ∀ i, (J i).Drafts} (h : Job.Drafted Γ J write) (hJ : Job.Known Γ J) {ω} (hl : PolyU Γ l)
    (hϱ : Poly Γ ϱ) (hω : Poly Γ ω) : Poly Γ fun i => write i (l i) (ϱ i) (ω i) :=
  (Poly.le h (Ctx.Le.refl.cut (P := fun i x => x.1 = (J i).fixed) (hJ.fixed.mk (Poly.mk hl (hϱ.mk hω))) fun _ => rfl) :)

end Job.Drafted

/-- Moreover the numbers of Algorithm 22.1 that the rounds use are known. -/
structure Job.Noted [Rounding] (Γ : Ctx) {n : Γ.ι → ℕ} (J : ∀ i, Job (n i)) : Prop
    extends known : Job.Known Γ J where
  r₀ : Poly Γ fun i => (J i).iter.r₀ (J i).q
  rounds : PolyU Γ fun i => (J i).iter.rounds (J i).q
  ε₀ : Poly Γ fun i => (J i).iter.ε₀ (J i).q
  lgR : PolyU Γ fun i => (J i).iter.lgR (J i).q

local_rules Job.Noted

namespace Job.Known

variable [Rounding] [Rounding.Fast] {J : ∀ i, Job (n i)} (hJ : Job.Known Γ J)
include hJ

private theorem derived :
    Poly Γ fun i => let I := (J i).iter; let q := (J i).q; (I.r₀ q, I.rounds q, I.ε₀ q, I.lgR q, I.f₀) :=
  hJ.r₀.mk (hJ.rounds.toPoly.mk (hJ.ε₀.mk (hJ.lgR.toPoly.mk (by poly))))

private theorem of_record
    (record : Poly Γ fun i => let I := (J i).iter; let q := (J i).q; (I.r₀ q, I.rounds q, I.ε₀ q, I.lgR q, I.f₀)) :
    Job.Noted Γ J :=
  ⟨hJ, record.fst.resize hJ.r₀.leafCount, .of_bd record.snd.fst hJ.rounds.bd, record.snd.snd.fst.resize hJ.ε₀.leafCount,
    .of_bd record.snd.snd.snd.fst hJ.lgR.bd⟩

end Job.Known

namespace Job.Noted

variable [Rounding] [Rounding.Fast] {J : ∀ i, Job (n i)} (hJ : Job.Noted Γ J) {write : ∀ i, (J i).Drafts}
  {U : ∀ i, Option (ℚ × Omega ℚ (n i) (J i).k (J i).m (J i).q × BinaryTree)}
include hJ

omit [Rounding.Fast] in
@[poly] theorem rho (hc : PolyU Γ c) : Poly Γ fun i => (J i).iter.rho (J i).q (c i) := by
  poly [Iter.rho, Iter.r]

/-- The number `s(ϱ_(i-1))` of the decoder that the sampler runs. -/
private theorem lastWidth (hU : Poly Γ U) : Poly Γ fun i => (U i).elim 0 fun u => (J i).setup.s u.1 := by poly

private theorem sampler_at (hU : Poly Γ U) (last : Poly Γ fun i => (U i).elim 0 fun u => (J i).setup.s u.1)
    (hσ : Poly Γ σ) :
    Brisk Γ (fun _ => finAns) fun i => (J i).iter.sampler ((J i).gauss (write i)) (U i) (σ i) := by
  generalize width_eq : (fun i => (U i).elim 0 fun u => (J i).setup.s u.1) = s at last
  have read : Brisk Γ (fun _ => finAns) fun i => ((U i).elim (((J i).gauss (write i)).onX ((J i).q * σ i)) fun u =>
      ((J i).gauss (write i)).qs ((J i).iter.lgR (J i).q) u.1 u.2.1 u.2.2 (s i) (((J i).q * σ i) ^ 2)).bind fun y =>
        .step [22, 1, 0, 2] (((J i).q : ℚ)⁻¹ • xptQ (J i).B y) := by poly
  refine read.congr fun i => ?_
  rw [← congrFun width_eq i, Iter.sampler]
  cases U i <;> rfl

private theorem sampler (hU : Poly Γ U) (last : Poly Γ fun i => (U i).elim 0 fun u => (J i).setup.s u.1) :
    Brisk (Γ.all fun _ => ℚ) (fun _ => finAns) fun x =>
      (J x.1).iter.sampler ((J x.1).gauss (write x.1)) (U x.1) x.2.1 :=
  hJ.weaken.sampler_at hU.weaken last.weaken .var

/-! ### The rounds -/

theorem finish (hw : Job.Drafted Γ J write) {ω : ∀ i, Omega ℚ (n i) (J i).k (J i).m (J i).q} (hω : Poly Γ ω) :
    Brisk Γ (fun _ => finAns) fun i => (J i).iter.finish ((J i).gauss (write i)) (ω i) := by
  have width : Poly Γ fun i => (J i).setup.s (J i).ϱ := hJ.s hJ.hϱ
  have radius : Poly Γ fun i => 2 / (J i).setup.s (J i).ϱ ^ 2 := by poly
  have bound : Poly Γ fun i => 2 * n i / (J i).setup.s (J i).ϱ ^ 2 := by poly
  refine .step_let (hw.app hJ.known hJ.lgR hJ.hϱ hω) ?_
  poly [brisk_keepShort]

end Job.Noted

/-- `x` is a decoder that a round can pass on, if the samples come from `U`. -/
private def Job.Passed [Rounding] {n : ℕ} (J : Job n) (write : J.Drafts)
    (U : Option (ℚ × Omega ℚ n J.k J.m J.q × BinaryTree)) (x : ℚ × Omega ℚ n J.k J.m J.q) : Prop :=
  ∃ c ∈ List.range (J.iter.rounds J.q), x.1 = J.iter.rho J.q c ∧
    (J.setup.drawOmega J.draws (J.iter.sampler (J.gauss write) U) (J.iter.rho J.q c)
      (J.iter.ε₀ J.q / (5 * (J.setup.stages (J.iter.rho J.q c) + 1) * J.iter.tests))).Out finAns x.2

namespace Job.Noted

variable [Rounding] [Rounding.Fast] {J : ∀ i, Job (n i)} (hJ : Job.Noted Γ J) {write : ∀ i, (J i).Drafts}
  {U : ∀ i, Option (ℚ × Omega ℚ (n i) (J i).k (J i).m (J i).q × BinaryTree)}
include hJ

private theorem drawOmega_round (hU : Poly Γ U) (hc : PolyU Γ c) : Brisk Γ (fun _ => finAns) fun i =>
    (J i).setup.drawOmega (J i).draws ((J i).iter.sampler ((J i).gauss (write i)) (U i)) ((J i).iter.rho (J i).q (c i))
      ((J i).iter.ε₀ (J i).q /
        (5 * ((J i).setup.stages ((J i).iter.rho (J i).q (c i)) + 1) * (J i).iter.tests)) := by
  poly [hJ.sampler hU (hJ.lastWidth hU)]

private theorem small_passed (hU : Poly Γ U) : Small Γ _ fun i => (J i).Passed (write i) (U i) := by
  have index : PolyU (Γ.ext _ fun i c => c ∈ List.range ((J i).iter.rounds (J i).q)) fun x => x.2.1 := by poly
  have decoders := (hJ.weaken.rho index).small.prod
    (hJ.weaken.drawOmega_round (write := fun x => write x.1) hU.weaken index).feas.small
  exact ((Small.mem (Poly.list_range hJ.rounds)).bind decoders).mono fun i x ⟨c, hc, width, out⟩ => ⟨c, hc, width, out⟩

variable {fin : ∀ i, Omega ℚ (n i) (J i).k (J i).m (J i).q → Alg (J i).Sig (Answer (n i))}
  (hf : Brisk (Γ.all fun i => Omega ℚ (n i) (J i).k (J i).m (J i).q) (fun _ => finAns) fun x => fin x.1 x.2.1)
  (hw : Job.Drafted Γ J write)
include hf hw

theorem roundAt (hc : PolyU Γ c) (hU : Poly Γ U) : Brisk Γ (fun _ => finAns) fun i =>
    (J i).iter.roundAt (J i).draws ((J i).gauss (write i)) (fin i) (c i) (U i) := by
  have last := hJ.lastWidth hU
  unfold Iter.roundAt
  keep rho := hJ.rho hc
  have width : Poly Γ fun i => (J i).setup.s ((J i).iter.rho (J i).q (c i)) := hJ.s rho
  poly [hJ.sampler hU last, Job.Drafted.app, Job.gauss]

private theorem all_rounds : Brisk Γ (fun _ => finAns) fun i => forEachUntil (List.range ((J i).iter.rounds (J i).q))
    none ((J i).iter.roundAt (J i).draws ((J i).gauss (write i)) (fin i)) := by
  let Drawn i x := (J i).Passed (write i) none x ∨ (J i).Passed (write i) (some (1, [], .nil)) x
  have drawn : Small Γ _ Drawn := (hJ.small_passed .none).or (hJ.small_passed (by poly))
  let Passed i y := ∃ x, Drawn i x ∧ y = (x.1, x.2, write i ((J i).iter.lgR (J i).q) x.1 x.2)
  have passed : Small Γ _ Passed := drawn.image (by poly [Drafted.app])
  refine .forEachUntil (fun i _ U => ∀ x ∈ U, Passed i x) (fun _ => nofun) ?_ ?_ (by poly) .none ?_
  · intro i done c rest U U' split _ out
    obtain ⟨ω, rfl, drawn⟩ := out_roundAt out
    rintro _ ⟨⟩
    replace drawn := out_drawOmega_fixed drawn
    cases U
    exacts [⟨(_, ω), .inl ⟨c, by simp [split], rfl, drawn⟩, rfl⟩, ⟨(_, ω), .inr ⟨c, by simp [split], rfl, drawn⟩, rfl⟩]
  · refine ((passed.image (f := fun _ => some) (.some .var)).or (Poly.small .none)).mono fun _ U ⟨_, _, _, all⟩ => ?_
    cases U
    exacts [.inr rfl, .inl ⟨_, all _ rfl, rfl⟩]
  · refine hJ.weaken.roundAt (by poly) (hw.le Ctx.Le.refl.ext)
      (.of_bd (by poly) (hJ.rounds.bd.weaken.of_le fun x => ?_)) (by poly)
    obtain ⟨_, _, split, _⟩ := x.2.2
    exact (List.mem_range.1 (by simp [split])).le

end Job.Noted

namespace Job.Known

variable [Rounding] [Rounding.Fast] {J : ∀ i, Job (n i)} (hJ : Job.Known Γ J)
include hJ

omit [Rounding.Fast] in
private theorem of_input (record : Poly Γ fun i => let I := (J i).iter; (dualL I.B, (I.α, I.ε, I.ϱ),
    [I.A.χ₀, I.A.h, I.A.τ, I.A.top, I.floor, I.sigmaUp, I.rhoUp], [I.count, I.tests, I.runs])) : Job.Known Γ J :=
  have input := record.snd.fst
  { hJ with
    dual := record.fst.resize hJ.dual.leafCount
    hα := input.fst.resize hJ.hα.leafCount
    hε := input.snd.fst.resize hJ.hε.leafCount
    hϱ := input.snd.snd.resize hJ.hϱ.leafCount
    reals := record.snd.snd.fst.resize hJ.reals.leafCount
    counts := record.snd.snd.snd.resize hJ.counts.leafCount }

/-- The rounds and their end `fin` read the dual basis and the numbers from the records. -/
theorem iterateWith {write : ∀ i, (J i).Drafts} (hw : Job.Drafted Γ J write)
    {fin : ∀ i, Omega ℚ (n i) (J i).k (J i).m (J i).q → Alg (J i).Sig (Answer (n i))}
    (hf : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {ω}, Δ.Le Γ φ → (Job.Noted Δ fun x => J (φ x)) → Poly Δ ω →
      Brisk Δ (fun _ => finAns) fun x => fin (φ x) (ω x)) :
    Brisk Γ (fun _ => finAns) fun i => (J i).iter.iterateWith (J i).draws ((J i).gauss (write i)) (fin i) := by
  refine .step_share (hJ.dual.mk ((hJ.hα.mk (hJ.hε.mk hJ.hϱ)).mk (hJ.reals.mk hJ.counts))) fun record => ?_
  have known := hJ.weaken.of_input record
  refine .step_share known.derived fun record => ?_
  have noted := known.weaken.of_record record
  exact .bind (noted.all_rounds (hf Ctx.Le.refl.ext⁺ noted.weaken .var) (hw.le Ctx.Le.refl.ext⁺)) (by poly)

end Job.Known

namespace Job.Given

variable [Rounding] [Rounding.Fast] {J : ∀ i, Job (n i)} (hJ : Job.Given Γ J)
include hJ

omit [Rounding] [Rounding.Fast] in
private theorem of_kept (kept : Poly Γ fun i => ((J i).basisData, (UnaryNumber.mk (J i).p, UnaryNumber.mk (J i).m),
    (J i).α, (J i).ε, (J i).ϱ)) : Job.Given Γ J :=
  { hJ.of_data kept.fst with
    hp := kept.snd.fst.fst.resize (Poly.leafCount hJ.hp)
    hm := kept.snd.fst.snd.resize (Poly.leafCount hJ.hm)
    hα := kept.snd.snd.fst.resize hJ.hα.leafCount
    hε := kept.snd.snd.snd.fst.resize hJ.hε.leafCount
    hϱ := kept.snd.snd.snd.snd.resize hJ.hϱ.leafCount }

/-- The test (22.1) and the algorithm `t` for large `n`: the data of the basis, the precisions and the numbers without
argument are computed once, before the test; a given program for the counts may compute real numbers for itself. -/
theorem whether_large {t : ∀ i, Alg (J i).Sig (Answer (n i))}
    (large : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι}, Δ.Le Γ φ → (Job.Known Δ fun x => J (φ x)) →
      Brisk Δ (fun _ => finAns) fun x => t (φ x)) :
    Brisk Γ (fun _ => finAns) fun i => whether [22, 2, 1] (J i).iter.Large (t i) (J i).iter.small := by
  refine .share (hJ.data.mk ((Poly.mk hJ.hp hJ.hm).mk (hJ.hα.mk (hJ.hε.mk hJ.hϱ)))) fun kept => ?_
  have given := hJ.weaken.of_kept kept
  refine .share given.computed.reals fun reals => .share (given.weaken.computed.counts reals) fun counts => ?_
  have known : Job.Known _ _ := ⟨given.weaken.weaken, reals.weaken, counts⟩
  exact Feas.whether known.large (large Ctx.Le.refl.ext.ext.ext.sub known.weakenSub)
    (known.given.weakenSub.small fun x => x.2)

/-- P02 Proposition B.2 for Proposition 22.2 (a): the classical part of the running time. -/
theorem short {write : ∀ i, (J i).Drafts} (hw : Job.Drafted Γ J write) :
    Brisk Γ (fun _ => finAns) fun i => (J i).short (write i) :=
  hJ.whether_large fun le known => known.iterateWith (hw.le le) fun le' noted => noted.finish ((hw.le le).le le')

/-- P02 Proposition B.2 for the subroutine of Proposition 23.1: the running time. -/
theorem classical : Brisk Γ (fun _ => finAns) fun i => (J i).classical :=
  hJ.whether_large fun _ known => known.iterateWith .blank fun _ _ _ => .step _ (by poly)

end Job.Given

end QL.P02
