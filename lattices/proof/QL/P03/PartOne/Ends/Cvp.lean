/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.PartOne.Ends.Basic
public import QL.P02.Tower.Small
import QL.P02.AverageCvp
import QL.P03.Quick
import QL.P02.PartOne.Time
import QL.P02.CoinsTime.Sis
public import QL.P03.PartOne.Written

/-! # Paper 3, Corollary 12.1, search SVP (Section 5.1) and Remarks 12.2, 12.3 -/

public section

namespace QL.P03

open Alg QL.Common P02 P02.End Real Filter

attribute [local instance] P02.Turns.machine

/-- The constant of Corollary 12.1 and Remark 12.2. -/
@[expose] def cvpC : ℕ := cvpConst fixedC (max cSmall P02.cA)

variable {G : Type} [Gates G]

variable (G) in
/-- The parameters and the circuit; `n = k + 1`. -/
structure CvpIn : Type where
  (k m q g : ℕ)
  [nq : NeZero q]
  [ng : NeZero g]
  (α2 δ : ℚ)
  D : Common.QuantumCircuit G
  wf : D.WellFormed
  params : CvpParams cvpC (k + 1) m q α2 δ

attribute [instance] CvpIn.nq CvpIn.ng

namespace CvpIn

/-! ## The numbers -/

variable (x : CvpIn G)

instance : NeZero x.m := ⟨(two_pos.trans_le x.params.m2).ne'⟩

/-- What is given in part (a). -/
abbrev keys : (ℕ × ℕ × ℕ × ℕ × ℚ × ℚ) × Common.QuantumCircuit G := ((x.k + 1, x.m, x.q, x.g, x.α2, x.δ), x.D)

/-- What is given in part (b). -/
abbrev views : (ℕ × ℕ × ℕ × ℚ × ℚ) × Common.QuantumCircuit G := ((x.k + 1, x.m, x.q, x.α2, x.δ), x.D)

/-- The integer `β²`. -/
abbrev bsq : ℕ := betaSq fixedC x.m x.α2 x.δ

/-- The approximation factor. -/
noncomputable abbrev factor : ℝ := cvpFactor cvpC (x.k + 1) x.m √x.α2 x.δ

/-- The approximation factor of Remark 12.2. -/
noncomputable abbrev factorWide : ℝ := wideFactor cvpC (x.k + 1) x.m √x.α2 x.δ

/-- The number in the bound for the time. -/
abbrev time : ℕ := cvpTime x.m x.α2 x.δ

/-- The additional hypothesis of Remark 12.2. -/
@[expose] def Wide : Prop := cvpC * √((x.k + 1 : ℕ) * x.m * logb 2 (x.k + 1 : ℕ)) * logb 2 (x.m / x.δ) ≤ √x.α2 * x.q

private theorem one_le_fixedC : 1 ≤ fixedC := by norm_num [fixedC, cA]

theorem fixedParams {g : ℕ} (hg : 1 ≤ g) : FixedParams x.m (x.k + 1) x.q g x.α2 x.δ :=
  ⟨NeZero.one_le, x.k.succ_pos, x.params.q2, hg, x.params.α0, x.params.δ0, x.params.δ1⟩

theorem one_le_bsq : 1 ≤ x.bsq := x.params.one_le_betaSq one_le_fixedC

private theorem fixedC_le : fixedC ≤ cvpC := by
  unfold cvpC cvpConst
  nlinarith [Nat.zero_le (max cSmall P02.cA), Nat.zero_le fixedC]

private theorem bsq_lt : x.bsq < x.q ^ 2 := by
  have large : 2 * (4 * fixedC + 1) ≤ cvpC := by
    unfold cvpC cvpConst
    nlinarith [Nat.zero_le (max cSmall P02.cA), Nat.zero_le fixedC]
  have ratio : (x.bsq : ℝ) / x.q ^ 2 < 1 := by linarith [(x.params.beta_le_half one_le_fixedC large).2]
  exact_mod_cast (div_lt_one (pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 2)).1 ratio

/-- The hypotheses of Theorem 4.6, with `δ/4` in place of `δ` and `β_∞ = ⌊β⌋`. -/
theorem smallNumbers : SmallNumbers (x.k + 1) x.m x.q x.bsq x.bsq.sqrt (x.δ / 4) :=
  have h := x.params
  ⟨⟨h.n2, h.m2, h.q2, x.one_le_bsq, x.bsq_lt, by linarith [h.δ0], by linarith [h.δ0, h.δ1]⟩,
    Nat.le_sqrt.2 x.one_le_bsq, Nat.sqrt_le' _⟩

theorem smallFactor_le :
    smallFactor (x.k + 1) x.m x.q x.bsq x.bsq.sqrt (x.δ / 4) ≤ cvpFactor cvpC (x.k + 1) x.m √x.α2 x.δ := by
  refine le_trans ?_ (x.params.factor_le one_le_fixedC)
  unfold smallFactor
  gcongr
  exact le_max_left ..

/-- The hypotheses of Theorem 4.5, under that of Remark 12.2. -/
theorem Wide.sisNumbers {x : CvpIn G} (h : x.Wide) : SisNumbers (x.k + 1) x.m x.q x.bsq (x.δ / 4) := by
  have p := x.params
  refine ⟨p.n2, NeZero.one_le, x.one_le_bsq, by linarith [p.δ0], by linarith [p.δ0, p.δ1],
    le_trans ?_ (p.wide_le one_le_fixedC h).1⟩
  gcongr
  exact le_max_right ..

theorem Wide.factor_le {x : CvpIn G} (h : x.Wide) :
    P02.cA * √x.bsq * √((x.k + 1 : ℕ) * logb 2 ((x.k + 1 : ℕ) * x.m / (x.δ / 4 : ℚ))) ≤
      wideFactor cvpC (x.k + 1) x.m √x.α2 x.δ := by
  refine le_trans ?_ (x.params.wide_le one_le_fixedC h).2
  gcongr
  exact le_max_right ..

/-! ## An oracle for SIS from a test -/

/-- `𝒪` solves SIS with `‖z‖ ≤ β`, `‖z‖_∞ ≤ ⌊β⌋` and success probability `δ/4`. -/
@[expose] def GoodSis (𝒪 : RandomFunction (SisInst (x.k + 1) x.m x.q) fun _ => Fin x.m → ℤ) : Prop :=
  ((x.δ / 4 : ℚ) : ℝ) ≤ 𝒪.success (SISIn (x.k + 1) x.m x.q (smallSet x.m x.bsq x.bsq.sqrt)) (uniformLaw _)

/-- With every good oracle for SIS, `t` fails with probability at most `2^(-n)`. -/
@[expose] def Wins {γ : Type} (t : Alg (SisAsk (x.k + 1) x.m x.q) γ) (P : γ → Prop) : Prop :=
  ∀ 𝒪, x.GoodSis 𝒪 → (t.prob (askLaws (fun _ => sisBd x.m x.bsq) 𝒪.spec) fun o => ¬P o) ≤ .ofReal (2⁻¹ ^ (x.k + 1))

/-- With the boxes of `H`, the algorithm `t'` does what `t` does with a good oracle for SIS. -/
@[expose]
def ActsAs [HMode] [Phase] [Among] {a o : ℕ} (H : HBox a o → Prop) {γ : Type} (t' : Alg holeSig γ)
    (t : Alg (SisAsk (x.k + 1) x.m x.q) γ) : Prop :=
  ∀ β, β.Plain → Among.ok β.env → H β → ∀ P ε,
    (∀ 𝒪, x.GoodSis 𝒪 → t.prob (askLaws (fun _ => sisBd x.m x.bsq) 𝒪.spec) P ≤ ε) → t'.risk β tolerance P ≤ ε

variable {x}

theorem GoodSis.sis {𝒪} (h : x.GoodSis 𝒪) :
    ((x.δ / 4 : ℚ) : ℝ) ≤ 𝒪.success (SIS (x.k + 1) x.m x.q √x.bsq) (uniformLaw _) :=
  h.trans (PMF.pr_mono _ fun _ ⟨y, hy, small, kernel⟩ => ⟨y, hy, small.1, kernel⟩)

private theorem mem_smallSet {m b : ℕ} {z : Fin m → ℤ} (h : √(∑ j, z j ^ 2 : ℤ) ≤ √b) : z ∈ smallSet m b b.sqrt := by
  refine ⟨h, fun j => ?_⟩
  have sum_le : ∑ j, z j ^ 2 ≤ b := mod_cast (sqrt_le_sqrt_iff b.cast_nonneg).1 h
  have sq_le : z j ^ 2 ≤ b := (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans sum_le
  rw [← Int.natCast_natAbs, Nat.cast_le, Nat.le_sqrt']
  zify
  rwa [sq_abs]

/-- For `𝐀` in a set of probability `δ/2`, the oracle succeeds with probability one half. -/
theorem goodSis_of {g : ℕ} [NeZero g] {acc : Keys (x.k + 1) x.m x.q g → PMF Bool}
    (hδ : (x.δ : ℝ) ≤ Cryptography.testAdvantage acc (keyLaw (x.k + 1) x.m x.q g √x.α2) (uniformLaw _))
    {𝒪 : RandomFunction _ _}
    (half : ∀ A, (x.δ : ℝ) / 2 ≤ Cryptography.testAdvantage (fun b => acc (A, b)) (rounded x.q g √x.α2 (liftT A))
      (uniformLaw _) → 1 / 2 ≤ (𝒪 A).prob {y | ∃ z ∈ y,
        ShortKernel x.q (liftT A) (fixedC * √x.m * log (2 * x.m / (x.δ / 2 : ℚ)) / √x.α2) z}) : x.GoodSis 𝒪 := by
  have beta := le_beta (c := fixedC) NeZero.one_le x.params.α0 x.params.δ0 x.params.δ1 (m := x.m)
  calc ((x.δ / 4 : ℚ) : ℝ) = 1 / 2 * (x.δ / 2) := by push_cast; ring
    _ ≤ 1 / 2 * _ := by gcongr; exact half_le_pr_key hδ
    _ ≤ _ := PMF.mul_pr_le_pr_bind fun A _ hA => (half A hA).trans <| by
      rw [PMF.pr_map]
      refine PMF.pr_mono _ fun y ⟨z, hz, short⟩ => ⟨z, hz, ?_⟩
      exact (short.sis beta).imp_left mem_smallSet

private theorem ActsAs.le_pr [Gates.Matrices G] [Gates.Lawful G] [HMode] [Phase] [Among] {γ : Type} {H} {t'}
    {t : Alg (SisAsk (x.k + 1) x.m x.q) γ} {P μ E} (h : x.ActsAs H t' t) (env : Among.ok E)
    (hH : H (x.D.box x.wf x.D.blank E)) (hP : x.Wins t P)
    (hμ : t'.DistWithin (x.D.box x.wf x.D.blank E) tolerance μ) : 1 - 2⁻¹ ^ (x.k + 1) ≤ μ.prob {o | P o} := by
  refine hμ.le_pr (sub_le_self _ (by positivity)) ?_
  rw [sub_sub_cancel]
  exact h _ (Common.QuantumCircuit.plain_box _ E) env hH _ _ hP

/-! ## The three texts -/

/-- Theorem 4.6, for the filtration by minima. -/
noncomputable abbrev minima (x : CvpIn G) (Q : PolyOracleProgram) (B : RatMatrix (x.k + 1) (x.k + 1)) :=
  small₁ Q (x.k + 1) x.m x.q x.bsq x.bsq.sqrt (x.δ / 4) B

/-- Theorem 4.6, for CVP. -/
noncomputable abbrev closest (x : CvpIn G) (Q : PolyOracleProgram) (z : RatMatrix x.k x.k × QVec x.k) :=
  small₂ Q x.k x.m x.q x.bsq x.bsq.sqrt (x.δ / 4) z

/-- Theorem 4.5. -/
noncomputable abbrev wide (x : CvpIn G) (B : RatMatrix (x.k + 1) (x.k + 1)) := thmA₁ (x.k + 1) x.m x.q x.bsq (x.δ / 4) B

theorem wins_minima {Q} (hP : Towers₁ Q) {B} (hB : Common.HasIndependentColumns B) :
    x.Wins (x.minima Q B) (∃ v ∈ ·, (MinimaFiltration _ (cvpFactor cvpC (x.k + 1) x.m √x.α2 x.δ)).IsSolution B v) :=
  fun _ h => (prob_mono fun _ _ fails ⟨v, hv, sol⟩ => fails ⟨v, hv, minima_mono sol x.smallFactor_le⟩).trans
    (thm_small.minima hP x.smallNumbers h hB)

theorem wins_shortest {Q} (hP : Towers₁ Q) {B} (hB : Common.HasIndependentColumns B) :
    x.Wins (thenShortest (x.minima Q B))
    (∃ v ∈ ·, (SVP _ (cvpFactor cvpC (x.k + 1) x.m √x.α2 x.δ)).IsSolution B v) := fun 𝒪 h => by
  refine (prob_bind_step _).le.trans ((prob_mono fun o _ => mt ?_).trans (x.wins_minima hP hB 𝒪 h))
  rintro ⟨v, rfl, sol⟩
  exact sol_shortest x.k.succ_pos hB sol

theorem wins_closest {Q} (hP : Towers₂ Q) {z : RatMatrix x.k x.k × QVec x.k} (hz : Common.HasIndependentColumns z.1) :
    x.Wins (x.closest Q z) (∃ v ∈ ·, (CVP _ (cvpFactor cvpC (x.k + 1) x.m √x.α2 x.δ)).IsSolution z v) := fun _ h =>
  (prob_mono fun _ _ fails ⟨v, hv, sol⟩ => fails ⟨v, hv, CVP.sol_mono x.smallFactor_le sol⟩).trans
    (thm_small.closest hP x.smallNumbers h hz)

theorem wins_wide (w : x.Wide) {B} (hB : Common.HasIndependentColumns B) :
    x.Wins (x.wide B) (∃ v ∈ ·, (MinimaFiltration _ (wideFactor cvpC (x.k + 1) x.m √x.α2 x.δ)).IsSolution B v) := by
  intro _ h
  refine (prob_mono fun _ _ fails ⟨v, hv, sol⟩ => fails ⟨v, hv, minima_mono sol.1 w.factor_le⟩).trans
    ((prob_thmA₁ w.sisNumbers h.sis hB).trans ?_)
  exact ENNReal.ofReal_le_ofReal (half_pow_le (by omega))

end CvpIn

/-! ## Time -/

/-- The number in the bound for the time in Remark 12.2 is computed from the parameters. -/
private theorem poly_wideTime {Γ : Ctx} {n m q : Γ.ι → ℕ} {α2 δ : Γ.ι → ℚ}
    (h : Poly Γ fun i => (n i, m i, q i, α2 i, δ i)) : Poly Γ fun i => m i + ⌈1 / δ i⌉₊ := by poly

/-- The numbers, and those of the input and output qubits of the circuit, are read off the input. -/
structure Reads (Γ : Ctx) (x : Γ.ι → CvpIn G) : Prop where
  k : PolyU Γ fun i => (x i).k
  m : PolyU Γ fun i => (x i).m
  q : Poly Γ fun i => (x i).q
  α2 : Poly Γ fun i => (x i).α2
  δ : Poly Γ fun i => (x i).δ
  inv : PBd Γ fun i => ⌈1 / (x i).δ⌉₊
  ins : PolyU Γ fun i => (x i).D.inputQubits
  outs : PolyU Γ fun i => (x i).D.outputQubits

/-- The numbers `β²` and `⌊β⌋` are at hand too. -/
structure Knows (Γ : Ctx) (x : Γ.ι → CvpIn G) : Prop extends Reads Γ x where
  bsq : Poly Γ fun i => (x i).bsq
  floor : Poly Γ fun i => (x i).bsq.sqrt

/-- The situations after the step that computes them. -/
abbrev noted (Γ : Ctx) (x : Γ.ι → CvpIn G) : Ctx := Γ.ext (fun _ => ℕ × ℕ) fun i y => y = ((x i).bsq, (x i).bsq.sqrt)

/-- The text `t` runs in polynomial time once they are computed. -/
structure FastAfterBeta (Γ : Ctx) (x : Γ.ι → CvpIn G) {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    (t : ∀ i, Alg (SisAsk ((x i).k + 1) (x i).m (x i).q) (γ i)) : Prop where
  fast : Fast (noted Γ x) (fun p _ => sisBd (x p.1).m (x p.1).bsq) fun p => t p.1

namespace Reads

section
variable {Γ : Ctx} {x : Γ.ι → CvpIn G} {u : Γ.ι → ℕ}

private theorem of_numbers (hk : PBd Γ fun i => (x i).k) (hu : PolyU Γ u) (le : ∀ i, (x i).m + ⌈1 / (x i).δ⌉₊ ≤ u i)
    (h : Poly Γ fun i => ((x i).k + 1, (x i).m, (x i).q, (x i).α2, (x i).δ))
    (ins : PolyU Γ fun i => (x i).D.inputQubits) (outs : PolyU Γ fun i => (x i).D.outputQubits) : Reads Γ x where
  k := .of_bd ((by poly : Poly Γ fun i => (x i).k + 1 - 1)) hk
  m := .of_bd (by poly) (hu.bd.of_le fun i => le_of_add_le_left (le i))
  q := by poly
  α2 := by poly
  δ := by poly
  inv := hu.bd.of_le fun i => le_of_add_le_right (le i)
  ins := ins
  outs := outs

private theorem without_g (h : Poly Γ fun i => ((x i).k + 1, (x i).m, (x i).q, (x i).g, (x i).α2, (x i).δ)) :
    Poly Γ fun i => ((x i).k + 1, (x i).m, (x i).q, (x i).α2, (x i).δ) := by poly

variable (h : Reads Γ x)
include h

private theorem bsq : Poly Γ fun i => (x i).bsq := by poly

private theorem div (c : ℚ) : Poly Γ fun i => (x i).δ / c := by poly

private theorem inv_div (c : ℕ) : PBd Γ fun i => ⌈1 / ((x i).δ / c)⌉₊ :=
  ((PBd.const c).mul h.inv).of_le fun _ => ceil_one_div_div_le _ c

theorem knows : Knows (noted Γ x) fun p => x p.1 where
  toReads := ⟨h.k.weaken, h.m.weaken, h.q.weaken, h.α2.weaken, h.δ.weaken, h.inv.weaken, h.ins.weaken, h.outs.weaken⟩
  bsq := Poly.var.fst.congr fun p => congrArg Prod.fst p.2.2
  floor := Poly.var.snd.congr fun p => congrArg Prod.snd p.2.2

end

end Reads

namespace Knows

variable {Γ : Ctx} {x : Γ.ι → CvpIn G} (h : Knows Γ x)
include h

private theorem smallGiven (hu : PolyU Γ fun i => cvpTime (x i).m (x i).α2 (x i).δ) :
    SmallGiven Γ (fun i => (x i).k + 1) (fun i => (x i).m) (fun i => (x i).q) (fun i => (x i).bsq)
      (fun i => (x i).bsq.sqrt) fun i => (x i).δ / 4 := by
  have hα : PBd Γ fun i => ⌈1 / (x i).α2⌉₊ := hu.bd.of_le fun _ => Nat.le_add_left ..
  have bsq_le (i) : (x i).bsq ≤ fixedC ^ 2 * (x i).m * ceilLog (4 * (x i).m / (x i).δ) ^ 2 * ⌈1 / (x i).α2⌉₊ := by
    rw [CvpIn.bsq, betaSq, Nat.ceil_le, div_eq_mul_one_div, Nat.cast_mul _ ⌈_⌉₊]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)
  have reads := h.toReads
  have lg : PolyU Γ fun i => ceilLog (4 * (x i).m / (x i).δ) := by poly
  have floor := ((((PBd.const _).mul h.m.bd).mul (lg.bd.pow 2)).mul hα).of_le fun i =>
    (Nat.sqrt_le_self _).trans (bsq_le i)
  exact ⟨fun i => (x i).smallNumbers, h.inv_div 4, h.k.un_succ, h.m, h.q, h.bsq, .of_bd h.floor floor, h.div 4⟩

end Knows

namespace Reads

section
variable {Γ : Ctx} {x : Γ.ι → CvpIn G} (h : Reads Γ x)
include h

theorem fast_minima {s : MadeGuest} (hu : PolyU Γ fun i => cvpTime (x i).m (x i).α2 (x i).δ)
    {B} (hB : Poly Γ B) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    FastAfterBeta Γ x fun i => (x i).minima s.oalg (B i) :=
  ⟨thm_small.minima_time s.isMadeGuest (h.knows.smallGiven hu.weaken) hB.weaken (basis ·.1)⟩

theorem fast_shortest {s : MadeGuest} (hu : PolyU Γ fun i => cvpTime (x i).m (x i).α2 (x i).δ)
    {B} (hB : Poly Γ B) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    FastAfterBeta Γ x fun i => thenShortest ((x i).minima s.oalg (B i)) :=
  ⟨.of_brisk (.bind (h.fast_minima hu hB basis).fast.brisk
    (.step _ (.option_bind .var (poly_shortest (Poly.var.values.congr fun _ => List.ofFn_eq_map.symm)))))
    (readable_sis h.knows.m h.knows.bsq)⟩

theorem fast_closest {s : MadeGuest} (hu : PolyU Γ fun i => cvpTime (x i).m (x i).α2 (x i).δ)
    {z : ∀ i, RatMatrix (x i).k (x i).k × QVec (x i).k} (hz : Poly Γ z)
    (basis : ∀ i, Common.HasIndependentColumns (z i).1) :
    FastAfterBeta Γ x fun i => (x i).closest s.oalg (z i) :=
  ⟨thm_small.closest_time s.isMadeGuest (h.knows.smallGiven hu.weaken) hz.weaken (basis ·.1)⟩

theorem fast_wide (w : ∀ i, (x i).Wide) {B} (hB : Poly Γ B) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    FastAfterBeta Γ x fun i => (x i).wide (B i) :=
  have k := h.knows
  ⟨fast_thmA₁ k.m k.q k.bsq (k.div 4) (k.inv_div 4) k.k.un_succ hB.weaken (fun p => (w p.1).sisNumbers) (basis ·.1)⟩

variable {H : Type} [Gates H] [Gates.Matrices H] [Gates.Lawful H] [Enc H] [Enc.Injective H] [Gates.Readable H]
  [Spelling H] [Spelling.Polys H] [HMode] [Phase] [Among] [Turns] [Hosts H] {E : HEnv} [Spelling.Sound H E]
  [hosting : Hosting H E] [@Alphabet.Built _ _ _ (.of H)] {g a o : Γ.ι → ℕ} {κ : Guest} {e : ℕ}
  (guest : ControlsOver H κ e) (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o)
include hosting guest hΓ ha ho

/-- P03 Section 12 and the proof of Corollary 12.1 (a): the oracle is the algorithm of Corollary 5.2 for the circuit
with `𝐀` fixed, stopped when its time bound is reached. The slack in `FindsKernel` covers the error of the machine. -/
theorem exists_sisOracle [∀ i, NeZero (g i)] (hg : Poly Γ g) :
    ∃ r : ∀ i, SisInst ((x i).k + 1) (x i).m (x i).q → Alg holeSig (Option (Fin (x i).m → ℤ)),
      HFast (Γ.all fun i => SisInst ((x i).k + 1) (x i).m (x i).q) (fun p => a p.1) (fun p => o p.1)
        (fun _ => 1) (fun p => fixedCalls (x p.1).m ((x p.1).δ / 2)) (fun p => r p.1 p.2.1) ∧
      (∀ i (β : HBox (a i) (o i)), β.Plain → Among.ok β.env →
        TellsKeys ((x i).k + 1) (x i).m (x i).q (g i) (x i).α2 (x i).δ β →
        ∀ 𝒪, (∀ A, (r i A).DistWithin β tolerance (𝒪 A)) → (x i).GoodSis 𝒪) ∧
      ∀ i A, let y := (liftT A, (x i).q, g i, (x i).α2, (x i).δ / 2)
        let _ := Alphabet.of H
        Follows (a i) (o i) ((Printed.clocked _ κ.s.oalg 0 y (fixedSize e ((x i).δ / 2) y) H).afterWriting [12, 1, 2]
          (fixing A (g i))) (r i A) := by
  let _ := Alphabet.of H
  have lifted : Poly (Γ.all fun i => SisInst ((x i).k + 1) (x i).m (x i).q) fun p => liftT p.2.1 := by poly
  let Δ := Γ.all fun i => SisInst ((x i).k + 1) (x i).m (x i).q
  have ok : (QCtx.of Δ).Ok := hΓ.extPar ..
  have len : PolyU Γ fun i => (x i).m * Nat.clog 2 (g i * (x i).q) := by poly
  let y (p : Δ.ι) : FixedData := ⟨(x p.1).m, (x p.1).k + 1, (x p.1).q, g p.1, liftT p.2.1, (x p.1).α2, (x p.1).δ / 2,
    ((x p.1).fixedParams NeZero.one_le).half⟩
  have input : Poly Δ fun p => (y p).data := lifted.mk (h.q.mk (hg.mk (h.α2.mk (h.div 2)))).weaken
  have inverse : PolyU Γ fun i => ⌈1 / ((x i).δ / 2)⌉₊ := .of_bd (by poly) (h.inv_div 2)
  have bound : PolyU Δ fun p => fixedSize e (y p).δ (y p).data :=
    inverse.weaken.un_mul ((input.bitsOf.un_length.un_add (.un_const 2)).un_pow e)
  choose t controls finds _ using fun p => guest (y p)
  have fast := hfast_controlled κ controls (.un_const 0) input (.pi (.fin h.m.weaken) .int) len.bd.weaken
    (.const 1) bound
  obtain ⟨T, unit⟩ := exists_fixing ok ha.weaken ho.weaken h.k.un_succ.weaken h.q.weaken len.weaken .var
  obtain ⟨r, fast', acts, follows⟩ := unit.write [12, 1, 2] fast
  refine ⟨fun i A => r ⟨i, A, trivial⟩, fast',
    fun i β hβ env adv 𝒪 dist => CvpIn.goodSis_of adv fun A hA => ?_,
    fun i A => by exact follows ⟨i, A, trivial⟩ _ (controls ⟨i, A, trivial⟩).follows⟩
  let p : Δ.ι := ⟨i, A, trivial⟩
  obtain ⟨β', ⟨plain, env', single⟩, law, risk_le⟩ := acts p β hβ env
  have fixed : (fun b => hbit β' (modBits b)) = fun b => hbit β (keyBits (g := g i) (A, b)) := funext fun b =>
    (law _ _ fun _ => dist_fixText _ A b).trans (PMF.bind_const ..)
  have exact := prob_le_risk.trans (finds p β' plain env' (by rw [fixed]; simpa [y, p] using hA) 0)
  have stopped := ((controls p).prob_le single env' _).trans (exact.trans_eq (add_zero _))
  have noisy := (risk_le_add (fast.wf p)).trans (add_tolerance_le stopped (by norm_num))
  exact (dist A).le_pr (by norm_num) ((risk_le ..).trans noisy)

variable {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg (SisAsk ((x i).k + 1) (x i).m (x i).q) (γ i)}
  (ht : FastAfterBeta Γ x t)
include ht

/-- P03 Corollary 12.1 (a), for boxes and for any algorithm `t` with an oracle for SIS: each query is answered by a run
on fresh qubits. -/
theorem exists_viaKeys [∀ i, NeZero (g i)] (hg : Poly Γ g) : ∃ t' c, HFast Γ a o (fun _ => 2) c t' ∧
    ∀ i, (x i).ActsAs (a := a i) (o := o i) (TellsKeys ((x i).k + 1) (x i).m (x i).q (g i) (x i).α2 (x i).δ)
        (t' i) (t i) ∧
      Follows (a i) (o i) (viaKeys H κ.s.oalg e (x i).α2 (x i).δ (x i).bsq (t i) (g i)) (t' i) := by
  obtain ⟨r, hr, good, follows⟩ := h.exists_sisOracle guest hΓ ha ho hg
  obtain ⟨_, -, steps⟩ := hr.events
  let text i := (Alg.step [12, 1, 1] ((x i).bsq, (x i).bsq.sqrt)).bind fun _ => t i
  have numbers : Poly Γ fun i => ((x i).bsq, (x i).bsq.sqrt) := h.bsq.share fun b => b.mk b.nat_sqrt
  have whole : Fast Γ (fun i _ => sisBd (x i).m (x i).bsq) text := .of_brisk (.bind (.step _ numbers)
    (ht.fast.brisk.le (Ctx.Le.refl.ext.cut .var fun p => out_step.1 p.2.2))) (readable_sis h.m h.bsq)
  obtain ⟨E, -, events⟩ := whole.events
  have queries i : (text i).total (askAns _) (Sum.elim 0 1) ≤ E i :=
    (Alg.count_le_events fun q => by cases q <;> simp).trans (events i)
  have fast := HFast.via (N := fun _ => 1) (c' := fun i => fixedCalls (x i).m ((x i).δ / 2)) (s := r) whole
    (hr.le (Δ := Γ.ext _ fun i A => (text i).Asked (askAns _) (.inr A)) Ctx.Le.refl.all) queries
  refine ⟨_, _, fast, fun i => ⟨fun β hβ env adv P ε fails => ?_, .via fun A _ => follows i A⟩⟩
  exact risk_via_all (fun A => ⟨_, steps ⟨i, A, trivial⟩⟩) fun 𝒪 dist => fails 𝒪 (good i β hβ env adv 𝒪 dist)

/-- The same for item (b): part (a) is applied to the circuit that guesses. -/
theorem exists_viaViews : ∃ t' c, HFast Γ a o (fun _ => 2) c t' ∧
    ∀ i, (x i).ActsAs (a := a i) (o := o i) (TellsViews ((x i).k + 1) (x i).m (x i).q (x i).α2 (x i).δ) (t' i) (t i) ∧
      Follows (a i) (o i) (viaViews H κ.s.oalg e (x i).α2 (x i).δ (x i).bsq (t i)) (t' i) := by
  have len : PolyU Γ fun i => keyLen ((x i).k + 1) (x i).m (x i).q 1 := by poly
  obtain ⟨t', c, fast, acts⟩ :=
    h.exists_viaKeys (g := fun _ => 1) (o := fun _ => 1) guest hΓ len (.const _) ht (.const 1)
  obtain ⟨_, fast', acts', follows⟩ := exists_guessing hΓ ha ho h.k.un_succ h.m h.q H fast
  refine ⟨_, _, fast', fun i => ⟨fun β hβ env adv P ε fails => ?_, follows i _ (acts i).2⟩⟩
  obtain ⟨β', ⟨plain, env'⟩, guess, le'⟩ := acts' i β hβ env
  exact (le' ..).trans ((acts i).1 β' plain env' (guess _ _ adv) P ε fails)

end

end Reads

/-! ## The four tasks -/

section
variable {α β : Type} [Enc α] [Enc β] (a : CvpIn G → α) (b : CvpIn G → β)

/-- The numbers are read off `a`, the sizes of the circuit off `b`. -/
private structure Inputs : Prop where
  numbers {Γ : Ctx} {x : Γ.ι → CvpIn G} : (Poly Γ fun i => a (x i)) →
    Poly Γ fun i => ((x i).k + 1, (x i).m, (x i).q, (x i).α2, (x i).δ)
  ins {Γ : Ctx} {x : Γ.ι → CvpIn G} : (Poly Γ fun i => b (x i)) → PolyU Γ fun i => (x i).D.inputQubits
  outs {Γ : Ctx} {x : Γ.ι → CvpIn G} : (Poly Γ fun i => b (x i)) → PolyU Γ fun i => (x i).D.outputQubits

/-- With a good oracle for SIS, the text `t` solves `S` in time polynomial in `u`, which is computed from the input. -/
private structure Task {ι : Type} {I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i z, Enc (O i z)]
    (x : ι → CvpIn G) (u : ι → ℕ) (S : ∀ i, Search (I i) (O i))
    (t : ∀ i z, Alg (SisAsk ((x i).k + 1) (x i).m (x i).q) (Option (O i z))) : Prop where
  wins : ∀ i z, (S i).IsInstance z → (x i).Wins (t i z) (∃ v ∈ ·, (S i).IsSolution z v)
  time : Poly (untoldCtx (ι := Σ i, {z // (S i).IsInstance z}) (fun p => u p.1) fun p =>
    ((a (x p.1), b (x p.1)), p.2.1))
    fun p => u p.1
  le : ∀ i, (x i).m + ⌈1 / (x i).δ⌉₊ ≤ u i
  reads : Reads (posed u (fun i => (a (x i), b (x i))) S) fun p => x p.1
  fast : FastAfterBeta (posed u (fun i => (a (x i), b (x i))) S) (fun p => x p.1) fun p => t p.1 p.2

namespace Inputs

variable {a b} {Q : MadeGuest}

private theorem reads (f : Inputs a b) {Γ : Ctx} {x : Γ.ι → CvpIn G} {u} (rank : PBd Γ fun i => (x i).k)
    (hu : PolyU Γ u) (le : ∀ i, (x i).m + ⌈1 / (x i).δ⌉₊ ≤ u i) (h : Poly Γ fun i => (a (x i), b (x i))) :
    Reads Γ x :=
  .of_numbers rank hu le (f.numbers h.fst) (f.ins h.snd) (f.outs h.snd)

private theorem minima (f : Inputs a b) (towers : Towers₁ Q.oalg) :
    Task a b (fun x => x) (·.time) (fun x => MinimaFiltration (x.k + 1) x.factor) (·.minima Q.oalg) := by
  obtain ⟨hu, given, basis⟩ :=
    poly_posed (u := CvpIn.time) (a := fun x => (a x, b x)) (A := fun x => MinimaFiltration (x.k + 1) x.factor)
  have reads := f.reads ((Poly.un_dim basis).bd.of_le fun _ => Nat.le_succ _) hu (fun _ => le_self_add) given
  exact ⟨fun x _ => x.wins_minima towers, poly_cvpTime (f.numbers poly_numbers), fun _ => le_self_add, reads,
    reads.fast_minima hu basis (·.2.2)⟩

private theorem closest (f : Inputs a b) (towers : Towers₂ Q.oalg) :
    Task a b (fun x => x) (·.time) (fun x => CVP x.k x.factor) (·.closest Q.oalg) := by
  obtain ⟨hu, given, target⟩ := poly_posed (u := CvpIn.time) (a := fun x => (a x, b x)) (A := fun x => CVP x.k x.factor)
  have reads := f.reads (Poly.un_dim target.fst).bd hu (fun _ => le_self_add) given
  exact ⟨fun x _ => x.wins_closest towers, poly_cvpTime (f.numbers poly_numbers), fun _ => le_self_add, reads,
    reads.fast_closest hu target (·.2.2)⟩

private theorem shortest (f : Inputs a b) (towers : Towers₁ Q.oalg) : Task a b (fun x => x) (·.time)
    (fun x => SVP (x.k + 1) x.factor) fun x B => thenShortest (x.minima Q.oalg B) := by
  obtain ⟨hu, given, basis⟩ :=
    poly_posed (u := CvpIn.time) (a := fun x => (a x, b x)) (A := fun x => SVP (x.k + 1) x.factor)
  have reads := f.reads ((Poly.un_dim basis).bd.of_le fun _ => Nat.le_succ _) hu (fun _ => le_self_add) given
  exact ⟨fun x _ => x.wins_shortest towers, poly_cvpTime (f.numbers poly_numbers), fun _ => le_self_add, reads,
    reads.fast_shortest hu basis (·.2.2)⟩

private theorem wide (f : Inputs a b) : Task a b (fun x : {x : CvpIn G // x.Wide} => x.1)
    (fun x => x.1.m + ⌈1 / x.1.δ⌉₊) (fun x => MinimaFiltration (x.1.k + 1) x.1.factorWide) (·.1.wide) := by
  obtain ⟨hu, given, basis⟩ := poly_posed (u := fun x : {x : CvpIn G // x.Wide} => x.1.m + ⌈1 / x.1.δ⌉₊)
    (a := fun x => (a x.1, b x.1)) (A := fun x => MinimaFiltration (x.1.k + 1) x.1.factorWide)
  have reads := f.reads ((Poly.un_dim basis).bd.of_le fun _ => Nat.le_succ _) hu (fun _ => le_rfl) given
  exact ⟨fun x _ => x.1.wins_wide x.2, poly_wideTime (f.numbers poly_numbers), fun _ => le_rfl, reads,
    reads.fast_wide (·.1.2) basis (·.2.2)⟩

end Inputs

/-- Every fast text with an oracle for SIS is carried out by jobs, which act as the text with the boxes in `T` and
follow `via`. -/
private structure Builds [HMode] [Phase] [Among] (T : ∀ x : CvpIn G, HBox x.D.inputQubits x.D.outputQubits → Prop)
    (via : ∀ (x : CvpIn G) {n' γ}, Alg (SisAsk n' x.m x.q) γ → Printed γ) : Prop where
  jobs {Γ : Ctx} {x : Γ.ι → CvpIn G} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t} : Reads Γ x → (QCtx.of Γ).Ok →
    (Poly Γ fun i => a (x i)) → FastAfterBeta Γ x (γ := γ) t →
      ∃ t' c, HFast Γ (fun i => (x i).D.inputQubits) (fun i => (x i).D.outputQubits) (fun _ => 2) c t' ∧
        ∀ i, (x i).ActsAs (T (x i)) (t' i) (t i) ∧
          Follows (x i).D.inputQubits (x i).D.outputQubits (via (x i) (t i)) (t' i)

end

section
variable {H : Type} [Gates H] [Gates.Matrices H] [Gates.Lawful H] [Enc H] [Enc.Injective H] [Gates.Readable H]
  [Spelling H] [Spelling.Polys H] [HMode] [Phase] [Among] [Turns] [Hosts H] {E : HEnv} [Spelling.Sound H E]
  [hosting : Hosting H E] [@Alphabet.Built _ _ _ (.of H)] {κ : Guest} {e : ℕ} (guest : ControlsOver H κ e)
include hosting guest

private theorem builds_keys : Builds (G := G) (·.keys.1) (fun x => TellsKeys (x.k + 1) x.m x.q x.g x.α2 x.δ)
    fun x => (viaKeys H κ.s.oalg e x.α2 x.δ x.bsq · x.g) :=
  ⟨fun {_ x _ _ _} h ok numbers fast =>
    h.exists_viaKeys (g := fun i => (x i).g) guest ok h.ins h.outs fast numbers.snd.snd.snd.fst⟩

private theorem builds_views : Builds (G := G) (·.views.1) (fun x => TellsViews (x.k + 1) x.m x.q x.α2 x.δ)
    fun x => viaViews H κ.s.oalg e x.α2 x.δ x.bsq :=
  ⟨fun h ok _ fast => h.exists_viaViews guest ok h.ins h.outs fast⟩

end

/-- The programs for the successive minima, for CVP, for SVP, and for the successive minima in Remark 12.2. -/
structure Solvers (M : Type 1) : Type 1 where
  (minima closest shortest wide : M)

/-- The data of the four programs. -/
abbrev Four (δ : Type) : Type := δ × δ × δ × δ

/-- The programs with the data `s`. -/
@[expose] def Solvers.of {M : Type 1} {δ : Type} (f : δ → M) (s : Four δ) : Solvers M :=
  ⟨f s.1, f s.2.1, f s.2.2.1, f s.2.2.2⟩

/-- `does P u S A`: the program `P` solves `S` in time polynomial in `u` and follows `A`. -/
private structure Solvers.Do {M : Type 1} (P : Solvers M) (x : CvpIn G) (Q₁ Q₂ : PolyOracleProgram)
    (via : ∀ {n' γ}, Alg (SisAsk n' x.m x.q) γ → Printed γ) (does : ∀ {I : Type} {O : I → Type} [Enc I]
      [∀ z, Enc (O z)], M → ℕ → Search I O → (∀ z, Printed (Option (O z))) → Prop) : Prop where
  minima : does P.minima x.time (MinimaFiltration (x.k + 1) x.factor) fun B => via (x.minima Q₁ B)
  closest : does P.closest x.time (CVP x.k x.factor) fun z => via (x.closest Q₂ z)
  shortest : does P.shortest x.time (SVP (x.k + 1) x.factor) fun B => via (thenShortest (x.minima Q₁ B))
  wide : x.Wide → does P.wide (x.m + ⌈1 / x.δ⌉₊) (MinimaFiltration (x.k + 1) x.factorWide) fun B => via (x.wide B)

variable [Gates.Matrices G] [Gates.Lawful G]

private theorem tellsKeys [HMode] [Phase] {n m q g : ℕ} [NeZero q] [NeZero g] {α2 δ : ℚ} {D : Common.QuantumCircuit G}
    (h : BreaksLWE n m q g √α2 δ D) (E : HEnv) : TellsKeys n m q g α2 δ (D.box h.1.wf D.blank E) := by
  obtain ⟨test, _, tests, adv⟩ := h
  rwa [tests.eq test E] at adv

private theorem tellsViews [HMode] [Phase] {n m q : ℕ} [NeZero q] {α2 δ : ℚ} {D : Common.QuantumCircuit G}
    (h : BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D) (E : HEnv) :
    TellsViews n m q α2 δ (D.box h.1.wf D.blank E) := by
  obtain ⟨test, _, tests, adv⟩ := h
  rwa [tests.eq test E] at adv

variable [Enc G] {α : Type} [Enc α] {a : CvpIn G → α} {T : ∀ x : CvpIn G, HBox x.D.inputQubits x.D.outputQubits → Prop}
  {via : ∀ (x : CvpIn G) {n' γ}, Alg (SisAsk n' x.m x.q) γ → Printed γ} {Q₁ Q₂ : MadeGuest}
  {ι : Type} {I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i z, Enc (O i z)] [∀ i z, Enc.Injective (O i z)]
  {x : ι → CvpIn G} {u : ι → ℕ} {S : ∀ i, Search (I i) (O i)}
  {t : ∀ i z, Alg (SisAsk ((x i).k + 1) (x i).m (x i).q) (Option (O i z))}

/-! ## On the quantum machine -/

section
variable [Gates.Kitted G] [Enc.Injective α]

/-- Success and tie on the machine. -/
private abbrev OnMachine (x : CvpIn G) (a : α) {I : Type} {O : I → Type} [Enc I] [∀ z, Enc (O z)] (P : QRunner) (u : ℕ)
    (S : Search I O) (A : ∀ z, Printed (Option (O z))) : Prop :=
  P.Solves u (a, x.D) S (1 - 2⁻¹ ^ (x.k + 1)) ∧
    ∀ z, S.IsInstance z → P.FollowsOver (2⁻¹ ^ x.m) x.D u ((a, x.D), z) (A z)

omit [Enc.Injective α] in
private theorem Task.onMachine [∀ i, Enc.Injective (I i)] (h : Task a (·.D) x u S t) (built : Builds a T via) :
    ∃ᵈ s : MadeU, ∀ i, T (x i) ((x i).D.box (x i).wf (x i).D.blank) →
      OnMachine (x i) (a (x i)) s.runner (u i) (S i) fun z => via (x i) (t i z) := by
  obtain ⟨-, given, -⟩ := poly_posed (u := u) (a := fun i => (a (x i), (x i).D)) (A := S)
  obtain ⟨t', c, fast, acts⟩ := built.jobs h.reads (.of Poly.given.un_leafCount .sz) given.fst h.fast
  obtain ⟨s, closed⟩ := exists_finding fast.weaken (.const 2) (h.reads.m.un_add (.un_const 7)) given.snd
    (fun p => (x p.1).wf) h.time
  refine ⟨s, fun i tells => ⟨fun z hz => (closed ⟨i, z, hz⟩).1 _ _ fun _ within => ?_,
    fun z hz => (closed ⟨i, z, hz⟩).2 _ _ (half_pow_le le_self_add) (acts ⟨i, z, hz⟩).2⟩⟩
  exact (acts ⟨i, z, hz⟩).1.le_pr trivial tells (h.wins i z hz) (within.mono (half_pow_le_tolerance _))

omit [Enc.Injective α] in
private theorem exists_machines (T₁ : Towers₁ Q₁.oalg) (T₂ : Towers₂ Q₂.oalg) (f : Inputs a (·.D))
    (built : Builds a T via) : ∃ᵈ s, ∀ x : CvpIn G, T x (x.D.box x.wf x.D.blank) →
      (Solvers.of MadeU.runner s).Do x Q₁.oalg Q₂.oalg (via x) (OnMachine x (a x)) := by
  obtain ⟨s₁, minima⟩ := (f.minima T₁).onMachine built
  obtain ⟨s₂, closest⟩ := (f.closest T₂).onMachine built
  obtain ⟨s₃, shortest⟩ := (f.shortest T₁).onMachine built
  obtain ⟨s₄, wide⟩ := f.wide.onMachine built
  exact ⟨(s₁, s₂, s₃, s₄), fun x tells =>
    ⟨minima x tells, closest x tells, shortest x tells, fun w => wide ⟨x, w⟩ tells⟩⟩

end

variable (G) in
/-- P03 Corollary 12.1, Remark 12.2, on the quantum machine, for the programs of `exists_controlsFixed` and
`exists_towers` (closed in `Named/P03Front`). -/
theorem exists_cvpOnMachine [Gates.Kitted G] {κ : Guest} {e : ℕ} (guest : ControlsFixed κ e) {Q₁ Q₂ : MadeGuest}
    (T₁ : Towers₁ Q₁.oalg) (T₂ : Towers₂ Q₂.oalg) :
    ∃ᵈ (s : MadeU × MadeU × MadeU × MadeU) (s' : MadeU × MadeU × MadeU × MadeU),
      let P := Solvers.of MadeU.runner s
      let P' := Solvers.of MadeU.runner s'
      CvpFromLWE G P.minima P.closest cvpC κ.s.oalg e Q₁.oalg Q₂.oalg ∧
        CvpFromRegev G P'.minima P'.closest cvpC κ.s.oalg e Q₁.oalg Q₂.oalg ∧
        MinimaWide G P.wide P'.wide cvpC κ.s.oalg e ∧
        SvpFromTests G P.shortest P'.shortest cvpC κ.s.oalg e Q₁.oalg Q₂.oalg := by
  obtain ⟨s, keys⟩ :=
    exists_machines (G := G) T₁ T₂ ⟨Reads.without_g, Poly.circuit_a, Poly.circuit_o⟩ (builds_keys guest)
  obtain ⟨s', views⟩ := exists_machines (G := G) T₁ T₂ ⟨id, Poly.circuit_a, Poly.circuit_o⟩ (builds_views guest)
  have lwe {k m q g : ℕ} {α2 δ : ℚ} {D : Common.QuantumCircuit G} [NeZero q] [NeZero g] p
      (hD : BreaksLWE (k + 1) m q g √α2 δ D) :=
    keys ⟨k, m, q, g, α2, δ, D, hD.1.wf, p⟩ (tellsKeys hD .trivial)
  have regev {k m q : ℕ} {α2 δ : ℚ} {D : Common.QuantumCircuit G} [NeZero q] p
      (hD : BreaksRegev (k + 1) m q √α2 (2 * δ + 2 * hashErr (k + 1) m q) D) :=
    views ⟨k, m, q, 1, α2, δ, D, hD.1.wf, p⟩ (tellsViews hD .trivial)
  have quick := quickCvp quick_machine
  refine ⟨s, s', ?_, ?_, ?_, ?_⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fixedC, quick, CvpIn.fixedC_le,
      guest.fixedBy, towerBy T₁ T₂, fun n m q g _ _ _ α2 δ D p hD => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le p.n2)
    exact ⟨⟨(lwe p hD).minima.1, (lwe p hD).closest.1⟩, (lwe p hD).minima.2, (lwe p hD).closest.2⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fixedC, quick, CvpIn.fixedC_le,
      guest.fixedBy, towerBy T₁ T₂, fun n m q _ _ α2 δ D p hD => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le p.n2)
    exact ⟨⟨(regev p hD).minima.1, (regev p hD).closest.1⟩, (regev p hD).minima.2, (regev p hD).closest.2⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fixedC, quick, CvpIn.fixedC_le,
      guest.fixedBy, fun n m q _ α2 δ D p w => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le p.n2)
    exact ⟨fun g _ hD => (lwe p hD).wide w, fun hD => (regev p hD).wide w⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fixedC, quick, CvpIn.fixedC_le,
      guest.fixedBy, towerBy T₁ T₂, fun n m q _ _ α2 δ D p => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le p.n2)
    exact ⟨fun g _ hD => (lwe p hD).shortest, fun hD => (regev p hD).shortest⟩

/-! ## Over the gates of the given circuit -/

section
variable [Letters G] [Gates.Equipped G]

/-- Success and tie over `G`. -/
private abbrev OverGates (x : CvpIn G) (a : α) {I : Type} {O : I → Type} [Enc I] [∀ z, Enc (O z)] (P : Runners)
    (u : ℕ) (S : Search I O) (A : ∀ z, Printed (Option (O z))) : Prop :=
  P.SolvesOver u a x.D S (1 - 2⁻¹ ^ (x.k + 1)) ∧ ∀ z, S.IsInstance z → P.FollowsOver u a x.D (Expand.glue G) z (A z)

private theorem Task.overGates (h : Task a (fun x => (unary x.D.inputQubits, unary x.D.outputQubits)) x u S t)
    (built : @Builds _ _ _ _ a (HMode.all.gates G) .none (.only (Letters.env G)) T via) :
    ∃ᵈ s : MadeRunners, ∀ i, T (x i) ((x i).D.box (x i).wf (x i).D.blank (Letters.env G)) →
      OverGates (x i) (a (x i)) (.ofSource s) (u i) (S i) fun z => via (x i) (t i z) := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  obtain ⟨-, given, -⟩ :=
    poly_posed (u := u) (a := fun i => (a (x i), unary (x i).D.inputQubits, unary (x i).D.outputQubits)) (A := S)
  obtain ⟨t', c, fast, acts⟩ := built.jobs h.reads (.of Poly.given.un_leafCount .sz) given.fst h.fast
  obtain ⟨s, closed⟩ := exists_runners fast (.const 2) (fun p => (x p.1).wf) h.time
    fun p => NeZero.one_le.trans (le_of_add_le_left (h.le p.1))
  refine ⟨s, fun i tells => ⟨fun z hz => (closed ⟨i, z, hz⟩).1 _ fun _ law => ?_,
    fun z hz => (closed ⟨i, z, hz⟩).2 _ (acts ⟨i, z, hz⟩).2⟩⟩
  exact (acts ⟨i, z, hz⟩).1.le_pr rfl tells (h.wins i z hz) law.within

private theorem exists_solvers (T₁ : Towers₁ Q₁.oalg) (T₂ : Towers₂ Q₂.oalg)
    (f : Inputs a fun x => (unary x.D.inputQubits, unary x.D.outputQubits))
    (built : @Builds _ _ _ _ a (HMode.all.gates G) .none (.only (Letters.env G)) T via) :
    ∃ᵈ s, ∀ x : CvpIn G, T x (x.D.box x.wf x.D.blank (Letters.env G)) →
      (Solvers.of Runners.ofSource s).Do x Q₁.oalg Q₂.oalg (via x) (OverGates x (a x)) := by
  obtain ⟨s₁, minima⟩ := (f.minima T₁).overGates built
  obtain ⟨s₂, closest⟩ := (f.closest T₂).overGates built
  obtain ⟨s₃, shortest⟩ := (f.shortest T₁).overGates built
  obtain ⟨s₄, wide⟩ := f.wide.overGates built
  exact ⟨(s₁, s₂, s₃, s₄), fun x tells =>
    ⟨minima x tells, closest x tells, shortest x tells, fun w => wide ⟨x, w⟩ tells⟩⟩

end

variable (G) in
/-- P03 Corollary 12.1, Remark 12.2, over the gates of the given circuit, for the programs of `exists_towers` (closed in
`Named/P03Front`). They run `κ`, the program of Corollary 5.2, which is claimed of `κ` too. -/
theorem exists_cvpOverGates [Gates.Turned G] {Q₁ Q₂ : MadeGuest} (T₁ : Towers₁ Q₁.oalg) (T₂ : Towers₂ Q₂.oalg) :
    ∃ᵈ (s : Four MadeRunners) (s' : Four MadeRunners) (κ : Guest) (e : ℕ) (l : ℕ)
      (w : BinaryTree × ℕ × ℕ) (r : Play.Herald × ℕ) (applier : Expand.Linear),
      let P := Solvers.of Runners.ofSource s
      let P' := Solvers.of Runners.ofSource s'
      Fixed G κ.s.oalg (Expand.unroller l w κ.s.oalg r) (Expand.machine l w κ.s.oalg applier) fixedC e ∧
        LweOverGates G P.minima P.closest cvpC κ.s.oalg e Q₁.oalg Q₂.oalg ∧
        RegevOverGates G P'.minima P'.closest cvpC κ.s.oalg e Q₁.oalg Q₂.oalg ∧
        MinimaWideOver G P.wide P'.wide cvpC κ.s.oalg e ∧
        SvpOverGates G P.shortest P'.shortest cvpC κ.s.oalg e Q₁.oalg Q₂.oalg := by
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have turns := built_of_worded worded
  have gates := Alphabet.built_over G .all id
  have hosting := hosting_over G
  have allow : Fact HMode.allow := ⟨trivial⟩
  obtain ⟨κ, l, w, r, applier, e, guest, fixed⟩ := exists_fixedGuest worded
  obtain ⟨s, keys⟩ := exists_solvers (G := G) T₁ T₂
    ⟨Reads.without_g, fun h => .of_unary h.fst, fun h => .of_unary h.snd⟩ (builds_keys guest)
  obtain ⟨s', views⟩ := exists_solvers (G := G) T₁ T₂ ⟨id, fun h => .of_unary h.fst, fun h => .of_unary h.snd⟩
    (builds_views guest)
  have lwe {k m q g : ℕ} {α2 δ : ℚ} {D : Common.QuantumCircuit G} [NeZero q] [NeZero g] p
      (hD : BreaksLWE (k + 1) m q g √α2 δ D) :=
    keys ⟨k, m, q, g, α2, δ, D, hD.1.wf, p⟩ (tellsKeys hD (Letters.env G))
  have regev {k m q : ℕ} {α2 δ : ℚ} {D : Common.QuantumCircuit G} [NeZero q] p
      (hD : BreaksRegev (k + 1) m q √α2 (2 * δ + 2 * hashErr (k + 1) m q) D) :=
    views ⟨k, m, q, 1, α2, δ, D, hD.1.wf, p⟩ (tellsViews hD (Letters.env G))
  have quick := quickCvp (quick_of_worded worded)
  refine ⟨s, s', κ, e, l, w, r, applier, fixed, ?_, ?_, ?_, ?_⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fixedC, Expand.glue G,
      quick, CvpIn.fixedC_le, guest.fixedBy, towerBy T₁ T₂, fun n m q g _ _ _ α2 δ D p hD => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le p.n2)
    exact ⟨⟨(lwe p hD).minima.1, (lwe p hD).closest.1⟩, (lwe p hD).minima.2, (lwe p hD).closest.2⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fixedC, Expand.glue G,
      quick, CvpIn.fixedC_le, guest.fixedBy, towerBy T₁ T₂, fun n m q _ _ α2 δ D p hD => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le p.n2)
    exact ⟨⟨(regev p hD).minima.1, (regev p hD).closest.1⟩, (regev p hD).minima.2, (regev p hD).closest.2⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fixedC, Expand.glue G,
      quick, CvpIn.fixedC_le, guest.fixedBy, fun n m q _ α2 δ D p w => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le p.n2)
    exact ⟨fun g _ hD => (lwe p hD).wide w, fun hD => (regev p hD).wide w⟩
  · refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fixedC, Expand.glue G,
      quick, CvpIn.fixedC_le, guest.fixedBy, towerBy T₁ T₂, fun n m q _ _ α2 δ D p => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le p.n2)
    exact ⟨fun g _ hD => (lwe p hD).shortest, fun hD => (regev p hD).shortest⟩

omit [Gates.Lawful G] in
/-- P03 Remark 12.3, third sentence, on the quantum machine. -/
theorem CvpFromRegev.params {P₁ P₂ : QRunner} {C Q e Q₁ Q₂} (h : CvpFromRegev G P₁ P₂ C Q e Q₁ Q₂) :
    CvpFromRegevParams G P₂ := by
  intro c t ht
  obtain ⟨_, _, _, _, _, _, -, -, -, -, h⟩ := h
  refine (eventually_regev G C c ht).imp fun _ large => large.mono fun n large q _ D _ hq hq' hD => ?_
  obtain ⟨time, params, breaks, factor_le⟩ := large q D hq hq' hD
  have : NeZero (regevM t n q) := ⟨(two_pos.trans_le params.m2).ne'⟩
  obtain ⟨⟨-, closest⟩, -⟩ := h n _ q _ _ D params breaks
  exact ⟨time, solves_of_sub closest (sub_CVP factor_le)⟩

omit [Gates.Lawful G] in
/-- P03 Remark 12.3, third sentence, over the gates of the given circuit. -/
theorem RegevOverGates.params {P₁ P₂ : Runners} {C Q e Q₁ Q₂} (h : RegevOverGates G P₁ P₂ C Q e Q₁ Q₂) :
    RegevParamsOver G P₂ := by
  intro c t ht
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, h⟩ := h
  refine (eventually_regev G C c ht).imp fun _ large => large.mono fun n large q _ D _ hq hq' hD => ?_
  obtain ⟨time, params, breaks, factor_le⟩ := large q D hq hq' hD
  have : NeZero (regevM t n q) := ⟨(two_pos.trans_le params.m2).ne'⟩
  exact ⟨time, (h n _ q _ _ D params breaks).1.2.of_sub (sub_CVP factor_le)⟩

end QL.P03
