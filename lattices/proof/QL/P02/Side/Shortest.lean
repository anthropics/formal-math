/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.AverageCase.AverageEnd
import QL.P02.AverageCvp
public import QL.P02.PartTwo.Five
public import QL.P02.PartTwo.Small
public import QLStatement.P02.Side.Shortest
import QL.P02.CoinsTime.Sis
import QL.P02.PartOne.Time
import QL.Prob.Test.Solvers
import QL.P02.PartOne.End
public import QL.P02.PartThree.Gap
import QL.Text.Alg.Runs.History
import QL.P02.QKit
public import QLStatement.P02.Side.Factors
import QL.Num.Logs.Basic

/-! # Paper 2: the reductions from search problems and the consequences of the theorems that the running text names

The hypothesis `kit.Fits 𝒢` says that the kit describes the set of gates `𝒢`.
`Rounding.Fast` says that the choices of Appendix B.2 are allowed and are computed in polynomial time. -/

public section

namespace QL.P02

open Real Common Alg End Five

/-! ## A solution among the vectors of Theorem A (a) -/

section
variable {α I J : Type} {O : I → Type} {O' : J → Type} [Enc α] [Enc I] [Enc J] [∀ x, Enc (O x)] [∀ x, Enc (O' x)]
  {P : PolyOracleProgram} {u : ℕ} {a : α} {𝒪 : RandomFunction J O'} {A A' : Search I O} {e : ℝ}

theorem End.SolvesBy.mono (h : SolvesBy P u a 𝒪 A e) (sub : A'.Sub A) : SolvesBy P u a 𝒪 A' e :=
  ⟨h.1, fun x hx => (h.2 x (sub x hx).1).imp fun _ wins => le_trans wins (sub.wins_le hx _)⟩

private theorem runs_of_carries {bd : J → ℕ} {t : ∀ x, Alg (Ask J O') (Option (O x))} {n : ℕ}
    (carries : ∀ x, A.IsInstance x → Carries P u (a, x) bd (t x)) (rarely : ∀ x, A.IsInstance x →
      (t x).prob (askLaws bd 𝒪.spec) (fun o => ¬∃ y ∈ o, A.IsSolution x y) ≤ .ofReal (2⁻¹ ^ (n + 2))) x
        (hx : A.IsInstance x) :
    P.Runs u (a, x) 𝒪.spec ⊤ ⊤ fun μ => 1 - 2⁻¹ ^ n ≤ A.wins x μ :=
  (carries x hx).law fun _ hμ => hμ.le_pr (by simp) <| by
  rw [sub_sub_cancel]
  exact (rarely x hx).trans (ofReal_half_pow_le le_self_add)

end

/-- One program that runs the first algorithm of Theorem A on `basis x` and outputs `pick x` of its result. -/
private theorem exists_picks {X Y : ℕ → Type} [∀ n, Enc (X n)] [∀ n, Enc (Y n)] [∀ n, Enc.Injective (Y n)]
    (A : ∀ n, Search (X n) fun _ => Y n) (basis : ∀ n, X n → RatMatrix n n)
    (pick : ∀ n, X n → Option (Fin n → QVec n) → Option (Y n)) (line : List ℕ)
    (isBasis : ∀ n x, (A n).IsInstance x → Common.HasIndependentColumns (basis n x))
    (poly_basis : ∀ (Γ : Ctx) (n : Γ.ι → ℕ) (x : ∀ i, X (n i)), Poly Γ x → Poly Γ fun i => basis _ (x i))
    (poly_pick : ∀ (Γ : Ctx) (n : Γ.ι → ℕ) (x : ∀ i, X (n i)) o, PolyU Γ n → Poly Γ x → Poly Γ o →
      Poly Γ fun i => pick _ (x i) (o i)) :
    ∃ᵈ s : MadeAfter, ∀ (n m q bsq : ℕ) [NeZero q] (δ : ℚ), SisNumbers n m q bsq δ → ∀ x, (A n).IsInstance x →
      Carries s.oalg (m + ⌈1 / δ⌉₊) ((n, m, q, bsq, δ), x) (fun _ => sisBd m bsq)
        ((thmA₁ n m q bsq δ (basis n x)).bind fun o => .step line (pick n x o)) := by
  let κ := Idx fun n m q bsq _ δ => SisNumbers n m q bsq δ
  let Γ := posed (fun k : κ => k.m + ⌈1 / k.δ⌉₊) (fun k => (k.n, k.m, k.q, k.bsq, k.δ)) fun k => A k.n
  obtain ⟨hu, ha, hx⟩ : PolyU Γ _ ∧ Poly Γ _ ∧ Poly Γ _ := poly_posed
  have hB := poly_basis Γ _ _ hx
  have hm : PolyU Γ fun i => i.1.m := .of_le ha.snd.fst hu fun _ => Nat.le_add_right ..
  have hq : Poly Γ fun i => i.1.q := ha.snd.snd.fst
  have hb : Poly Γ fun i => i.1.bsq := ha.snd.snd.snd.fst
  have hδ : Poly Γ fun i => i.1.δ := ha.snd.snd.snd.snd
  have vectors := fast_thmA₁ hm hq hb hδ (hu.bd.of_le fun _ => Nat.le_add_left ..) hB.un_dim hB
    (fun i => i.1.holds) fun i => isBasis _ _ i.2.2
  have picked : Fast Γ (fun i _ => sisBd i.1.m i.1.bsq) fun i =>
      (thmA₁ i.1.n i.1.m i.1.q i.1.bsq i.1.δ (basis _ i.2.1)).bind fun o => .step line (pick _ i.2.1 o) :=
    .of_brisk (vectors.brisk.bind (.step line (poly_pick _ _ _ _ hB.un_dim.weaken hx.weaken .var))) (readable_sis hm hb)
  obtain ⟨s, carries⟩ := picked.exists_untold (of_input fun _ => by poly)
  refine ⟨s, fun n m q bsq _ δ h x hx => ?_⟩
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.1 h.one_le⟩
  exact carries ⟨⟨n, m, q, bsq, 0, δ, h⟩, x, hx⟩

/-- P02 abstract, second sentence (`SVP`), and the text after Definition 1.2, with the programs as data. -/
theorem exists_searchFromSis :
    ∃ᵈ (s₁ : MadeAfter) (s₂ : MadeAfter) (s₃ : MadeAfter), SearchFromSis cA s₁.oalg s₂.oalg s₃.oalg := by
  obtain ⟨s₁, svp⟩ := exists_picks (SVP · 1) (fun _ B => B) (fun _ _ o => o.bind fun v => shortest (List.ofFn v))
    [1, 2, 3] (fun _ _ => id) (fun _ _ _ => id) fun _ _ _ _ hn _ ho => by poly
  obtain ⟨s₂, smp⟩ := exists_picks (SMP · 1) (fun _ B => B) (fun _ _ o => o.map sorted) [1, 2, 1] (fun _ _ => id)
    (fun _ _ _ => id) fun _ _ _ _ hn _ ho => by
      poly [poly_sorted]
  obtain ⟨s₃, sap⟩ := exists_picks (SAP · 1) (fun _ x => x.1) (fun _ x o => o.bind (avoiding x.2)) [1, 2, 2]
    (fun _ _ => And.left) (fun _ _ _ => Poly.fst) fun _ _ _ _ hn hx ho => by
      poly [poly_avoiding]
  refine ⟨s₁, s₂, s₃, inferInstance, inferInstance, fun n m q bsq _ δ hn hm hb pos le_one le => ?_⟩
  have h : SisNumbers n m q bsq δ := ⟨hn, hm, hb, pos, le_one, le⟩
  refine ⟨fun 𝒪 h𝒪 => ?_, fun B hB => ⟨(svp n m q bsq δ h B hB).executes, (smp n m q bsq δ h B hB).executes⟩,
    fun x hx => (sap n m q bsq δ h x hx).executes⟩
  let γ := cA * √bsq * √(n * logb 2 (n * m / δ))
  have shortest := runs_of_carries (A := SVP n γ) (t := svpText n m q bsq δ) (svp n m q bsq δ h)
    fun _ => prob_svpText h h𝒪
  have minima := runs_of_carries (A := SMP n γ) (t := smpText n m q bsq δ) (smp n m q bsq δ h)
    fun _ hB => prob_picked h h𝒪 hB fun _ sol => ⟨_, rfl, smp_of_minima (by positivity) hB sol⟩
  have avoids := runs_of_carries (A := SAP n γ) (t := sapText n m q bsq δ) (sap n m q bsq δ h)
    fun _ hx => prob_picked h h𝒪 hx.1 fun _ => sap_of_minima hx
  exact ⟨⟨rfl, shortest⟩, ⟨rfl, minima⟩, SolvesBy.mono ⟨rfl, minima⟩ (sub_SIVP_SMP (by positivity)), rfl, avoids⟩

/-! ## Section 9 -/

/-- PAPER. P02, after Corollary 9.1: the problems of part (b) are `SVP_γ` and Hermite-SVP with the factor `γ √m`, for
the lattice `Λ^⊥(𝐀)`. -/
theorem sol_shortInKernel_iff {n m q : ℕ} {γ : ℝ} {A : SisInst n m q} {B : RatMatrix m m}
    (hB : latticeOf B = kernelLattice A) {z : Fin m → ℤ} : (ShortInKernel n m q γ).IsSolution A z ↔
      (SVP m γ).IsSolution B (fun j => z j) ∨ (HSVP m (γ * √m)).IsSolution B fun j => z j := by
  have ne : (fun j => (z j : ℚ)) ≠ 0 ↔ z ≠ 0 := by simp [funext_iff]
  simp only [ShortInKernel, SVP, HSVP, hB, ne, toSpace_intCast, and_or_left]

/-- The four problems for the numbers of Corollary 9.1. -/
private theorem solvesBy_class {P₁ P₂ P₃ : PolyOracleProgram} (search : SearchFromSis cA P₁ P₂ P₃) {n m q : ℕ}
    [NeZero q] {γ δ : ℚ} (h : ClassLarge n m q γ δ) {f : ℝ} (le : cClass * γ * √(m * n * logb 2 (n * m * γ / δ)) ≤ f)
    {𝒪 : SisOrc n m q} (h𝒪 : δ ≤ 𝒪.success (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _)) :
    let u := m + ⌈1 / δ⌉₊
    let a := (n, m, q, ⌊9 * γ ^ 2 * m⌋₊, δ)
    SolvesBy P₁ u a 𝒪 (SVP n f) (2⁻¹ ^ n) ∧ SolvesBy P₂ u a 𝒪 (SIVP n f) (2⁻¹ ^ n) ∧
      SolvesBy P₂ u a 𝒪 (SMP n f) (2⁻¹ ^ n) ∧ SolvesBy P₃ u a 𝒪 (SAP n f) (2⁻¹ ^ n) := by
  obtain ⟨_, _, search⟩ := search
  have sis := h.sisNumbers
  obtain ⟨svp, smp, sivp, sap⟩ :=
    (search n m q _ δ sis.two_le sis.one_le sis.one_le_bsq sis.pos sis.le_one sis.le_q).1 𝒪 h𝒪
  have factor := (factors_le h.toClassNumbers).1.trans le
  exact ⟨svp.mono (sub_SVP factor), sivp.mono (sub_SIVP factor), smp.mono (sub_SMP factor), sap.mono (sub_SAP factor)⟩

/-- P02 Section 9, the sentence before Corollary 9.1; `search` is proved in `exists_searchFromSis`. -/
theorem svpFromPerp {P₁ P₂ P₃ : PolyOracleProgram} (search : SearchFromSis cA P₁ P₂ P₃) :
    SvpFromPerp cClass P₁ := fun _ _ _ _ _ _ 𝒪 h le h𝒪 =>
  (solvesBy_class search ⟨h, le⟩ le_rfl (h𝒪.trans (𝒪.success_mono _ _ fun _ _ => sol_of_shortInKernel h))).1

/-- `β ≤ 3 γ √m ≤ poly(n)` -/
private theorem sqrt_bsq_le_pow {n m q c K : ℕ} {γ δ : ℚ} (h : ClassNumbers n m q γ δ) (hγ : γ ≤ n ^ c)
    (hm : m ≤ K * n * logb 2 n) : √⌊9 * γ ^ 2 * m⌋₊ ≤ n ^ (K + c + 4) :=
  by logs [sqrt_bsq_le h]

/-- It suffices to consider numbers as in the last claim of Corollary 9.1, and bounds for its factors for `δ` and for
`1/2`. -/
private theorem suitable {Φ} (h : ∀ (n m q : ℕ) [NeZero q] (γ δ : ℚ) (f : ℝ), ClassLarge n m q γ δ →
    cClass * γ * √(m * n * logb 2 (n * m * γ / δ)) ≤ f → cClass * γ * √(m * n * logb 2 (n * m * γ * 2)) ≤ f →
    Φ n m q γ δ ⌊9 * γ ^ 2 * m⌋₊ f) : Suitable Φ := by
  intro c
  obtain ⟨K, parameters⟩ := classParameters cClass (c + 1)
  refine ⟨K + c + 4, fun n γ δ hn one_le hγ pos le_one hδ => ?_⟩
  have hδ' : 1 / (δ / 2) ≤ n ^ (c + 1) := by logs
  obtain ⟨m, q, half, large, hm, hq, factor⟩ := parameters n γ (δ / 2) hn one_le
    (by logs) (half_pos pos) (by linarith) hδ'
  have numbers : ClassNumbers n m q γ δ := { half with pos, le_one }
  have : NeZero q := ⟨by have := numbers.two_le_q; omega⟩
  have K_le : (K : ℝ) ≤ (K + c + 4 : ℕ) := mod_cast by omega
  have bound {x : ℝ} (x_pos : 0 < x) (le : x ≤ n * m * γ / (δ / 2 : ℚ)) :
      cClass * γ * √(m * n * logb 2 x) ≤ (K + c + 4 : ℕ) * γ * n * logb 2 n :=
    calc _ ≤ cClass * γ * √(m * n * logb 2 (n * m * γ / (δ / 2 : ℚ))) := by gcongr; exact one_lt_two
      _ ≤ K * γ * n * logb 2 n := factor
      _ ≤ _ := by gcongr
  refine ⟨m, q, this, numbers, hm.trans (by gcongr), hq.trans (Nat.pow_le_pow_right (by omega) (by omega)),
    sqrt_bsq_le_pow numbers hγ hm, h n m q γ δ _ ⟨numbers, large⟩ (bound (by positivity) ?_) (bound (by positivity) ?_)⟩
  all_goals clear large hm hq factor; logs

private theorem ClassLarge.half {n m q : ℕ} {γ δ : ℚ} (h : ClassLarge n m q γ δ) : ClassNumbers n m q γ (1 / 2) :=
  { h.toClassNumbers with pos := one_half_pos, le_one := by norm_num }

private theorem End.WorstCase.givesSis {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)]
    {A : ∀ m, ℝ → Search (I m) fun _ => V m} {r C} {P P₁ P₂ : PolyOracleProgram} (worst : WorstCase A r C P P₁ P₂)
    {n m q : ℕ} [NeZero q] {γ δ : ℚ} (h : ClassLarge n m q γ δ) : GivesSis P (A m γ) n m q γ ⌊9 * γ ^ 2 * m⌋₊ :=
  (worst.1 n m q γ h.half).imp_right fun solvers 𝒪 h𝒪 => (solvers 𝒪 h𝒪).1

/-- P02 Section 9, the sentence «Thus, for such parameters, ..» after Corollary 9.1. The hypotheses say that the
programs are those of Theorem A and of Corollary 9.1 (c). -/
theorem equivalent {P : Fin 4 → PolyOracleProgram} {W : Fin 5 → PolyOracleProgram}
    {P₁ A₀ B₀ A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : PolyOracleProgram} (search : SearchFromSis cA (P 0) (P 1) (P 2))
    (reduces : ReducesToSis cA P₁ (P 3)) (svp : WorstSVP cClass (W 0) A₀ B₀) (sivp : WorstSIVP cClass (W 1) A₁ B₁)
    (smp : WorstSMP cClass (W 2) A₂ B₂) (sap : WorstSAP cClass (W 3) A₃ B₃) (cvp : WorstCVP cClass (W 4) A₄ B₄) :
    Equivalent P W := by
  refine suitable fun n m q _ γ δ f h le _ => ⟨fun 𝒪 h𝒪 => ?_, svp.givesSis h, sivp.givesSis h, smp.givesSis h,
    sap.givesSis h, cvp.givesSis h⟩
  obtain ⟨svp, sivp, smp, sap⟩ := solvesBy_class search h le h𝒪
  have sis := h.sisNumbers
  obtain ⟨-, closest⟩ :=
    (reduces n m q _ δ 𝒪 sis.two_le sis.one_le h.two_le_q sis.one_le_bsq sis.pos sis.le_one sis.le_q).1 h𝒪
  exact ⟨svp, sivp, smp, sap, closest.mono ((factors_le h.toClassNumbers).2.trans le)⟩

/-- P02 Section 12.3, «Reductions that increase the dimension», for the programs of Corollary 9.1. -/
theorem raisedDimension {P P₁ P₂ P₁' P₂' : PolyOracleProgram} (worst : WorstSIVP cClass P P₁ P₂)
    (average : AverageCase cClass P₁' P₂') : RaisedDimension P₁ P₂ P₁' P₂' := by
  refine suitable fun n m q _ γ δ f h le le' => ⟨(worst.1 n m q γ h.half).imp_right fun solvers 𝒪 h𝒪 => ?_,
    fun 𝒪 h𝒪 => ?_⟩
  · obtain ⟨minima, closest⟩ := (solvers 𝒪 h𝒪).2 h.le_q
    exact ⟨minima.mono le', closest.mono le'⟩
  · obtain ⟨minima, closest⟩ := ((average.1 n m q γ δ h.toClassNumbers).2.2 𝒪 h𝒪).2 h.le_q
    exact ⟨minima.mono le, closest.mono le⟩

/-- P02 Overview, last paragraph of «Further results», with the program as data. -/
theorem exists_svpFromLarger : ∃ᵈ s : MadeAfter, SvpFromLarger s.oalg := by
  let κ := ClassIdx fun n m q γ _ => ClassLarge n m q γ (1 / 2)
  let Γ := posed (fun k : κ => k.m) (fun k => (k.n, k.m, k.q, k.γ)) fun k => SVP k.n 1
  obtain ⟨hm, ha, hB⟩ : PolyU Γ _ ∧ Poly Γ _ ∧ Poly Γ _ := poly_posed
  have hq : Poly Γ fun i => i.1.q := ha.snd.snd.fst
  have hγ : Poly Γ fun i => i.1.γ := ha.snd.snd.snd
  have overSivp : Fast Γ (fun i => solverBd i.1.γ) fun i => withBound i.1.γ i.1.m fun bsq =>
      (svpText i.1.n i.1.m i.1.q bsq (1 / 2) i.2.1).via (fun _ => sisBd i.1.m bsq) (perpText fun _ => askFirst) := by
    refine .of_brisk (.step_share (poly_bsq hm.toPoly hγ) fun hb => ?_) (shortens_sivp.readable hm hγ)
    have overSis := Fast.of_brisk (brisk_svpText hm.weaken hq.weaken hb (.const (1 / 2)) (.const _) hB.weaken
      (fun i => i.1.1.holds.sisNumbers) fun i => i.1.2.2) (readable_sis hm.weaken hb)
    exact overSis.brisk_via quick_ask (shortens_sivp.brisk_perpText hm.weaken⁺ hq.weaken⁺ hγ.weaken⁺ .var)
  obtain ⟨s, carries⟩ := overSivp.exists_untold (of_input (·.fst.snd.fst))
  refine ⟨s, rfl, inferInstance, inferInstance, inferInstance, suitable fun n m q _ γ δ f large _ le => ?_⟩
  have h : ClassLarge n m q γ (1 / 2) := ⟨large.half, large.le_q⟩
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.1 h.one_le_m⟩
  let t B := withBound γ m fun bsq =>
    (svpText n m q bsq (1 / 2) B).via (fun _ => sisBd m bsq) (perpText fun _ => askFirst)
  have run B hB : Carries s.oalg m ((n, m, q, γ), B) (solverBd γ) (t B) := carries ⟨⟨n, m, q, γ, 0, h⟩, B, hB⟩
  refine ⟨⟨(total_SIVP (mod_cast h.one_le)).exists_orc, fun 𝒪 h𝒪 => ?_⟩, fun B hB => (run B hB).executes⟩
  obtain ⟨E, -, events⟩ := shortens_sivp.fast_perpText.events
  choose 𝒪' dist using fun x => exists_dist_ask (events ⟨⟨n, m, q, γ, 1 / 2, h.toClassNumbers⟩, x⟩) 𝒪
  have success : ((1 / 2 : ℚ) : ℝ) ≤ RandomFunction.success 𝒪' (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _) := by
    simpa using shortens_sivp.success h.toClassNumbers h𝒪 dist
  have factor := (factors_le h.toClassNumbers).1.trans (le_of_eq_of_le (by simp) le)
  refine runs_of_carries (A := SVP n f) (t := t) run fun B hB => ?_
  have plugs : Plugs (fun _ => sisBd m ⌊9 * γ ^ 2 * m⌋₊) (svpText n m q ⌊9 * γ ^ 2 * m⌋₊ (1 / 2) B)
      (perpText fun _ => askFirst) (askLaws (solverBd γ) 𝒪.spec) (RandomFunction.spec 𝒪') :=
    ⟨fair_ask, fun x _ => .of_dist (dist x) rfl⟩
  refine (plugs.prob_le _).trans ((prob_mono fun _ _ => mt ?_).trans (prob_svpText h.sisNumbers success hB))
  exact fun ⟨v, hv, sol⟩ => ⟨v, hv, (sub_SVP factor B hB).2 v sol⟩

/-! ## Section 10 -/

/-- For `q ≥ C β √(n lg n)`, the bound `β ≥ 11 N m q^(d/m)` forces `d < m`. -/
private theorem lt_of_large {C N d m q bsq : ℕ} (hC : 1 ≤ C) (hn : 2 ≤ N * d) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (le_q : C * √bsq * √((N * d : ℕ) * logb 2 (N * d : ℕ)) ≤ q) (hβ : 11 * N * m * (q : ℝ) ^ (d / m : ℝ) ≤ √bsq) :
    d < m := by
  logs [one_le_logb_natCast hn]

/-- The factor `11 n` is at most the factor of Theorem 10.2. -/
private theorem le_modules_factor {C N d m q bsq : ℕ} {δ : ℝ} (hC : 1 ≤ C) (hn : 2 ≤ N * d) (lt : d < m) (hq : 1 ≤ q)
    (pos : 0 < δ) (le_one : δ ≤ 1) (hβ : 11 * N * m * (q : ℝ) ^ (d / m : ℝ) ≤ √bsq) :
    11 * (d * N : ℕ) ≤ C * √bsq * √((N * d : ℕ) * logb 2 ((N * d : ℕ) * m / δ)) := by
  have one_le_root : 1 ≤ √((N * d : ℕ) * logb 2 ((N * d : ℕ) * m / δ)) := by
    logs [1 ≤ logb 2 ((N * d : ℕ) * m / δ)]
  calc (11 * (d * N : ℕ) : ℝ) ≤ √bsq := le_trans (by logs [1 ≤ (q : ℝ) ^ (d / m : ℝ)]) hβ
    _ ≤ _ := by logs

/-- P02 Remark 10.3, last clause: Theorem 10.2 relates two problems that can both be solved in quasi-polynomial quantum
time. -/
theorem End.SmallRanks.bothSolved {P P' T₀ C C'} (h : SmallRanks P P' T₀ C C') : BothSolved P P' T₀ C C' := by
  intro c
  obtain ⟨e, minima, solutions⟩ := h.1 c
  refine ⟨e, solutions, fun C₀ a d m q bsq δ hC hn hm small hq pos le_one le_q hβ => ?_⟩
  have lt := lt_of_large hC hn hm hq le_q hβ
  have factor := le_modules_factor hC hn lt hq (Rat.cast_pos.2 pos) (mod_cast le_one) hβ
  have d_pos : 0 < d := Nat.pos_of_mul_pos_left (two_pos.trans_le hn)
  refine ⟨lt, fun κ B hκ hB hx => (minima a d κ B d_pos (lt.le.trans small) hκ hB hx).mono le_rfl ?_⟩
  rintro _ ⟨z, rfl, -, -, svp⟩
  let first : Fin (d * 2 ^ a) := ⟨0, by positivity⟩
  exact ⟨z first, by simp [List.head?_eq_getElem?, first, d_pos], (sub_SVP factor B hB).2 _ (svp first rfl)⟩

/-! ## Section 11 -/

/-- P02 Overview, «Further results» (after Corollary 11.2): the corollary at these parameters. -/
theorem End.Collisions.ajtaiFactor {C P₁ P₂ Q₁ Q₂} (h : Collisions C P₁ P₂ Q₁ Q₂) : AjtaiFactor C P₁ P₂ := by
  intro n m q c _ δ 𝒪 γ hn hq hm pos le_one hδ h𝒪
  obtain ⟨lower, upper, two_le, lt, -, bound⟩ := ajtaiParameters.2 n q m hn hq hm
  obtain ⟨minima, closest⟩ := h.1 n m q δ 𝒪 hn two_le hq.1.1 lt pos le_one h𝒪
  have factor : C * √(n * m * logb 2 (n * m / δ) / (1 - m / q ^ 2)) ≤ 6 * C * √(c + 8) * (n * logb 2 n) :=
    calc _ ≤ C * (6 * √(c + 8) * (n * logb 2 n)) := by gcongr; exact bound c δ (mod_cast pos) (mod_cast hδ)
      _ = _ := by ring
  exact ⟨⟨lower, upper⟩, minima.mono factor, closest.mono factor⟩

/-! ## Part 2 -/

/-- A shortest one among the vectors of the exact solution of `SMP`. -/
@[expose] noncomputable def exactShortest {n : ℕ} (B : RatMatrix n n) : QVec n :=
  (shortest (.ofFn (Mic08.exactSMP B))).getD 0

theorem shortest_exactSMP {n : ℕ} (hn : 1 ≤ n) (B : RatMatrix n n) :
    shortest (.ofFn (Mic08.exactSMP B)) = some (exactShortest B) := by
  obtain ⟨w, hw, -⟩ := exists_shortest_list (List.mem_ofFn.2 ⟨⟨0, hn⟩, rfl⟩ : _ ∈ List.ofFn (Mic08.exactSMP B))
  rw [exactShortest, hw, Option.getD_some]

open Rand in
private theorem poly_exactShortest_small {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B)
    (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    Poly (Γ.sub fun i => n i < nZero) fun p => exactShortest (B p.1) :=
  have vectors := poly_exactSMP_small hB basis
  have list := vectors.values.congr fun _ => List.ofFn_eq_map.symm
  (poly_shortest list).option_getD (.pi_zero (.fin hB.un_dim.weakenSub) (.const 0))

open Rand in
/-- The program carries out `svpSivp`; in small dimensions it returns `exactShortest`. -/
@[expose] def CarriesSvp (P : PolyOracleProgram) : Prop := ∀ (n : ℕ) (γ : ℚ) (B : RatMatrix n n), 1 ≤ γ →
  Common.HasIndependentColumns B → Carries P 0 (γ, B) (ansBd (leafCount γ)) (orElse n (exactShortest B) (svpSivp γ B))

open Rand in
theorem exists_carriesSvp : ∃ᵈ s : MadeAfter, CarriesSvp s.oalg := by
  obtain ⟨s, does⟩ := exists_carries (fun _ => exactShortest) poly_exactShortest_small
    (ι := {i : Inst 0 // 1 ≤ i.g}) (u := fun _ => 0) (a := (·.1.g))
    (t := fun i => svpSivp i.1.g i.1.B) (·.1.basis) (·.a.un_leafCount) (fun hn => polyDec_vecs hn hn)
    fun G _ h => (same_claims.time G.n G.B (fun p => not_lt.1 p.2) (·.1.1.basis) G.a (·.1.2) (h _)).bind
      (.step _ (by poly [G.n]))
  exact ⟨s, fun n γ B hγ hB => does ⟨⟨n, γ, 1, B, one_pos.trans_le hγ, by simp, le_rfl, hB⟩, hγ⟩⟩

open Rand in
theorem CarriesSvp.svpFromSivp {P : PolyOracleProgram} (carries : CarriesSvp P) (untold : P.Untold) :
    ∀ n₀ ≥ 2, SvpFromSivp n₀ P cB := by
  refine fun _ h₀ => ⟨inferInstance, inferInstance, inferInstance, fun n hn γ hγ => ?_⟩
  have two_le : 2 ≤ n := h₀.trans hn
  have pos : 1 ≤ n := one_le_two.trans two_le
  refine And.imp_left (⟨(total_SIVP (mod_cast hγ)).exists_orc, ·⟩) (finds_orElse exactShortest
    (A := SVP n (2 ^ 26 * √n ^ 3 * √(Real.logb 2 n) * γ ^ 2)) (carries n γ · hγ) ?small ?clip ?wins ?sub
    (untold := untold))
  case small =>
    intro _ _ _ B hB
    have one_le := one_le_sameFactor (C := cB) two_le (by decide) hγ
    obtain ⟨_, picked, sol⟩ := sol_shortest pos hB (minima_exact hB one_le)
    exact Option.mem_unique picked (shortest_exactSMP pos B) ▸ sol
  case clip => exact fun _ _ => fits_SIVP_ansBd.solves_clip.2
  case wins => exact fun large B hB => wins_select (same_claims.wins large hB hγ) fun _ => shortest_of_minimaSvp pos
  case sub => exact fun B hB => (sub_SVP (by unfold cB; gcongr; norm_num) B hB).2

/-- P02 Theorem B (b), last sentence; P03 Theorem 4.7, last sentence: the algorithm, then the choice of a shortest
vector. The print takes `n ≥ C`; here the boundedly many ranks below `nZero` are solved exactly, so that every `n₀ ≥ 2`
serves. -/
theorem exists_svpFromSivp : ∃ᵈ s : MadeAfter, ∀ n₀ ≥ 2, SvpFromSivp n₀ s.oalg Rand.cB :=
  have ⟨s, carries⟩ := exists_carriesSvp
  ⟨s, carries.svpFromSivp rfl⟩

open Rand in
/-- P02 abstract, second paragraph: `SVP` from Hermite-SVP on random lattices, with the program as data; for
`n ≥ 2^32`, and with a larger constant for `n ≥ 2` (first paragraph of Part 2). -/
theorem exists_svpFromHsvp : ∃ᵈ s : MadeAfter, SvpFromHsvp cB s.oalg cB ∧ SvpFromHsvp 2 s.oalg cAll := by
  obtain ⟨s, does⟩ := exists_carries (fun _ => Mic08.exactSVP) poly_exactSVP_small
    (ι := Inst 4) (u := fun i => ⌈i.δ⁻¹⌉₊) (a := fun i => (i.g, i.δ))
    (t := fun i => svpHsvp i.g i.δ i.B) (·.basis) (·.a.fst.un_leafCount) polyDec_vec fun G _ h =>
      (brisk_hsvpText G.n G.B (fun p => not_lt.1 p.2) (·.1.basis) G.a.fst G.a.snd G.u.bd (·.1.pos)
        (·.1.le) (·.1.le_one) (h _)).bind (.step _ (by poly))
  suffices reduces : ∀ n₀ C, Rand.Fit n₀ C → SvpFromHsvp n₀ s.oalg C from
    ⟨s, reduces _ _ fit_cB, reduces _ _ fit_cAll⟩
  refine fun _ C hC => ⟨inferInstance, inferInstance, inferInstance, fun n hn g δ hg le le' => ?_⟩
  have pos : 1 ≤ n := one_le_two.trans (hC.two.trans hn)
  have factor : (2 : ℝ) ^ 32 ≤ C := mod_cast hC.le
  exact finds_orElse Mic08.exactSVP (fun B hB => does ⟨n, g, δ, B, hg, le, le', hB⟩)
    (small := fun lt _ m B hB => (sub_SVP (hC.one_le_hsvp hn lt hg (pos_of_le four_pos le) le' m) B hB).2 _
      (Mic08.exactSVP_sol hB pos))
    (clip := clip_Wn ((fits_HSVP (le_two_pow_leafCount g)).mono fun _ _ => le_ansBd ..))
    (wins := fun large B hB => wins_select (wins_hsvpText large hB hg le le') fun _ => sol_shortest pos hB)
    (sub := fun B hB => (sub_SVP (by gcongr) B hB).2)

/-! ## The quantum reductions from `SVP` -/

/-- A shortest one among vectors that approximate the filtration by minima solves `SVP` (after
Definition 1.2). -/
private theorem Realized.shortestOf [HMode] [Phase] [Among] {Γ : Ctx} {n a o : Γ.ι → ℕ} {γ : Γ.ι → ℝ}
    {B : ∀ i, RatMatrix (n i) (n i)} {A : ∀ i, Printed (Option (Fin (n i) → QVec (n i)))}
    {H : ∀ i, HBox (a i) (o i) → Prop} {e : Γ.ι → ℝ}
    (h : Realized Γ a o A fun i β μ => H i β →
      μ.prob {y | ¬∃ v ∈ y, (MinimaFiltration (n i) (γ i)).IsSolution (B i) v} ≤ e i)
    (pos : ∀ i, 1 ≤ n i) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    Realized Γ a o (fun i => shortestOf (A i)) fun i β μ =>
      H i β → μ.prob {y | ¬∃ w ∈ y, (SVP (n i) (γ i)).IsSolution (B i) w} ≤ e i := by
  refine h.imp fun _ does => (does.step (f := fun _ y => y.bind fun v => shortest (.ofFn v)) [1, 2, 3]
    (.option_bind .var (poly_shortest (Poly.var.values.congr fun _ => List.ofFn_eq_map.symm)))).imp ?_
    fun _ _ _ => trivial
  rintro i β _ ⟨μ, rarely, rfl⟩ given
  refine (PMF.pr_map ..).trans_le ((PMF.pr_mono _ fun _ => mt ?_).trans (rarely given))
  rintro ⟨v, rfl, sol⟩
  exact sol_shortest (pos i) (basis i) sol

/-- P02 abstract, third sentence, with the program as data. -/
theorem exists_svpFromLwe [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ s : MadeBoxAfter, SvpFromLwe 𝒢.Gate s.prog constC := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let G := 𝒢.Gate
  let Γ := boxCtx (fun z : InstC G => z.I.ratio) (fun z => (z.I, z.B)) (·.C)
  have hx : Poly Γ fun z : InstC G => (z.I, z.B) := boxCtx_given.input
  have hB : Poly Γ InstC.B := hx.snd
  have hI : LweCtx Γ InstC.n InstC.I := lweCtx_box (·.num) (·.reads) hB.un_dim hx.fst
  obtain ⟨ok, -, -, ha, ho⟩ : BoxGiven Γ _ _ _ := boxCtx_given
  have real [HMode] [Phase] [Among] [Turns] [Turns.Built] := Realized.shortestOf
    ((hI.realized_spans (poly_failure hI.hn 9 4) (fun z => failure_mem z.num.two_le (by norm_num)) ok ha ho
      (Lwe.poly_solver hx.fst) hB (·.basis)).imp fun _ does => does.imp fun _ _ _ spans given =>
        spans given _ fun _ all => all.2.2.2)
    (fun z => one_le_two.trans z.num.two_le) (·.basis)
  obtain ⟨s, H⟩ := Realized.exists_prog worded
    (A := fun _ (z : InstC G) => shortestOf (z.I.subP (failure 9 4 z.n) (scalesOn z.B))) real (·.reads.wf)
    (hI.hn.un_add (.const (UnaryNumber.mk 2))) fun h => Lwe.poly_ratio h.fst
  refine ⟨s, _, inferInstance, inferInstance, ⟨τ, .machine⟩, inferInstance, inferInstance, Picks.allowed_bits,
    fun n I B C f h g hB => ?_⟩
  obtain ⟨obeys, closed⟩ := H ⟨n, I, B, C, h, hB, g.reads h⟩
  refine ⟨obeys, closed f _ fun _ μ near => near.likely (half_pow_add_two n) fun _ rarely => ?_⟩
  rw [f.orc_box, f.test_box] at rarely
  exact (rarely g.2).trans_eq (total_failure h.two_le)

/-- SVP from GapSVP, for all numbers as in Corollary 18.2, every polynomial `φ` that bounds the sizes of the instances
and every factor from that of the corollary on. -/
theorem exists_svpFromGap_of_ok [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ s : MadeBoxAfter, ∀ f, GapSize f → Picked constC
      (∀ (n m : ℕ) (γ : ℚ) (factor : ℝ) (B : RatMatrix n n) (C : Common.QuantumCircuit 𝒢.Gate) (F : Form C),
        GapOk n m γ → (10 ^ 6 : ℕ) * n * √(m * log m) * γ ≤ factor → C.WellFormed →
        (∀ x, (bitsOf x).length ≤ (m + (bitsOf γ).length + 2) ^ f → (GapSVP (m + 1) γ).IsInstance x →
          2 / 3 ≤ (GapSVP (m + 1) γ).wins x (F.test x)) → Common.HasIndependentColumns B →
        s.prog.Obeys (2⁻¹ ^ (n + 2)) C m ((m, γ), B) (fun _ => shortestOf (gapP m γ B)) ∧
          F.access s.prog m ((m, γ), B) (Likely (1 - 2⁻¹ ^ n) ((SVP n factor).IsSolution B))) := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let G := 𝒢.Gate
  let Γ := boxCtx (InstGap.m (G := G)) (fun z => ((z.m, z.γ), z.B)) (·.C)
  obtain ⟨hΓ, hm, hx, ha, ho⟩ : BoxGiven Γ _ _ _ := boxCtx_given
  have hγ : Poly Γ InstGap.γ := hx.fst.snd
  have hB : Poly Γ InstGap.B := hx.snd
  have real [HMode] [Phase] [Among] [Turns] [Turns.Built] :=
    (realized_gap hΓ hm hγ hB ha ho (·.ok) (·.basis)).shortestOf
    (fun z => one_le_two.trans z.ok.two_le) (·.basis)
  obtain ⟨s, closed⟩ := Realized.exists_prog worded (A := fun _ (z : InstGap G) => shortestOf (gapP z.m z.γ z.B)) real
    (·.wf) (hB.un_dim.un_add (.const (UnaryNumber.mk 2)))
  refine ⟨s, fun f size => ⟨_, inferInstance, inferInstance, ⟨τ, .machine⟩, inferInstance, inferInstance,
    Picks.allowed_bits, fun n m γ factor B C F ok le wf solves hB => ?_⟩⟩
  obtain ⟨obeys, runs⟩ := closed ⟨n, m, γ, B, C, ok, hB, wf⟩
  refine ⟨obeys, runs F _ fun _ _ near => (near.likely (half_pow_add_two n) fun _ rarely => ?_).trans
    (PMF.pr_mono _ fun _ ⟨w, hw, sol⟩ => ⟨w, hw, (sub_SVP le B hB).2 w sol⟩)⟩
  rw [F.test_box] at rarely
  exact rarely fun q hq y => solves _ (size n m q γ ok hq y)

/-- SVP from GapSVP, for every polynomial `φ` that bounds the sizes of the instances. -/
theorem exists_svpFromGap_of_size [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ s : MadeBoxAfter, ∀ f, GapSize f → SvpFromGap 𝒢.Gate s.prog f constC := by
  obtain ⟨s, h⟩ := exists_svpFromGap_of_ok kit 𝒢 fits
  refine ⟨s, fun f size => ?_⟩
  obtain ⟨_, _, _, _, _, _, allowed, h⟩ := h f size
  refine ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, allowed, fun a => ?_⟩
  obtain ⟨n₀, M, linear⟩ := gap_linear a
  refine ⟨n₀, M, 10 ^ 6 * (2 * M), fun n hn => ?_⟩
  intro m
  obtain ⟨le_m, m_le, conditions⟩ : max n 50 ≤ m ∧ m ≤ M * n ∧ _ := linear n hn
  have m_pos : 1 ≤ m := by omega
  refine ⟨by nlinarith, fun γ B C F one_le le => ?_⟩
  obtain ⟨γ_le, small⟩ := conditions γ one_le le
  exact h n m γ _ B C F ⟨hn, le_m, ⟨one_le, γ_le⟩, small⟩
    (mul_le_mul_of_nonneg_right (gap_factor_le _ hn m_pos m_le) (mod_cast zero_le_one.trans one_le))

/-- P02 abstract, second paragraph, and Overview, last remark on Table 2, with the program as data. -/
theorem exists_svpFromGap [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s : MadeBoxAfter) (f : ℕ), SvpFromGap 𝒢.Gate s.prog f constC :=
  have ⟨s, h⟩ := exists_svpFromGap_of_size kit 𝒢 fits
  have ⟨f, size⟩ := exists_gap_size
  ⟨s, f, h f size⟩

end QL.P02
