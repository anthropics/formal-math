/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.AverageCase.Average
import QL.Algo.Lattice.Basis.Solve
import QL.P02.CoinsTime.Sis
import QL.P02.PartOne.End
import QL.P02.PartOne.Time
import QL.Prob.Test.Solvers

/-! # Paper 2: Corollaries 9.1 and 11.2 on the trusted machine -/

public section

namespace QL.P02

open Real Common Alg End

/-- Numbers `n` (or `n - 1`), `m`, `q`, `γ`, `δ` with a property. -/
structure ClassIdx (P : ℕ → ℕ → ℕ → ℚ → ℚ → Prop) : Type where
  (n m q : ℕ)
  (γ δ : ℚ)
  [m_ne : NeZero m]
  [q_ne : NeZero q]
  holds : P n m q γ δ

attribute [instance] ClassIdx.m_ne ClassIdx.q_ne

/-- The hypotheses of the last claim of Corollary 9.1. -/
structure ClassLarge (n m q : ℕ) (γ δ : ℚ) : Prop extends ClassNumbers n m q γ δ where
  le_q : cClass * γ * √(m * n * logb 2 n) ≤ q

theorem ClassLarge.sisNumbers {n m q : ℕ} {γ δ : ℚ} (h : ClassLarge n m q γ δ) : SisNumbers n m q ⌊9 * γ ^ 2 * m⌋₊ δ :=
  sisNumbers_of_class h.toClassNumbers h.le_q

theorem poly_bsq {Γ : Ctx} {m : Γ.ι → ℕ} {γ : Γ.ι → ℚ} (hm : Poly Γ m) (hγ : Poly Γ γ) :
    Poly Γ fun i => ⌊9 * γ i ^ 2 * m i⌋₊ := by poly

/-- The numbers that the programs for the oracles of (b) are given. -/
private theorem poly_classNumbers {Γ : Ctx} {n m q : Γ.ι → ℕ} {γ δ : Γ.ι → ℚ}
    (h : Poly Γ fun i => (n i, m i, q i, γ i, δ i)) : Poly Γ m ∧ Poly Γ q ∧ Poly Γ γ ∧ Poly Γ δ :=
  ⟨by poly, by poly, by poly, by poly⟩

/-- The numbers that the programs for the solvers of (c) are given. -/
private theorem poly_worstNumbers {Γ : Ctx} {n m q : Γ.ι → ℕ} {γ : Γ.ι → ℚ} (h : Poly Γ fun i => (n i, m i, q i, γ i)) :
    Poly Γ m ∧ Poly Γ q ∧ Poly Γ γ :=
  ⟨by poly, by poly, by poly⟩

private theorem pbd_sqrt {Γ : Ctx} {n m q u : Γ.ι → ℕ} {γ δ : Γ.ι → ℚ} (hu : PolyU Γ u)
    (h : ∀ i, ClassLarge (n i) (m i) (q i) (γ i) (δ i)) (le : ∀ i, m i + ⌈γ i⌉₊ ≤ u i) :
    PBd Γ fun i => ⌊9 * γ i ^ 2 * m i⌋₊.sqrt :=
  (by poly : PBd Γ fun i => 3 * (u i * u i)).of_le fun i => by grw [sqrt_bsq_le_sq (h i).toClassNumbers, le i]

private theorem prob_minima {n m q : ℕ} [NeZero q] {γ δ : ℚ} {𝒪 : SisOrc n m q} (h : ClassLarge n m q γ δ)
    (h𝒪 : δ ≤ 𝒪.success (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _)) {B : RatMatrix n n}
    (hB : Common.HasIndependentColumns B) :
    (thmA₁ n m q ⌊9 * γ ^ 2 * m⌋₊ δ B).prob (askLaws (fun _ => sisBd m ⌊9 * γ ^ 2 * m⌋₊) 𝒪.spec) (fun o => ¬∃ v ∈ o,
      (MinimaFiltration n (cClass * γ * √(m * n * logb 2 (n * m * γ / δ)))).IsSolution B v ∧ True) ≤
        .ofReal (2⁻¹ ^ n) :=
  calc _ ≤ _ := prob_mono fun _ _ fails ⟨v, hv, minima, _⟩ =>
        fails ⟨v, hv, minima_mono minima (factors_le h.toClassNumbers).1, trivial⟩
    _ ≤ .ofReal (2⁻¹ ^ (n + 2)) := prob_thmA₁ h.sisNumbers h𝒪 hB
    _ ≤ _ := ofReal_half_pow_le (by omega)

private theorem prob_closest {n m q : ℕ} [NeZero q] {γ δ : ℚ} [NeZero m] {𝒪 : SisOrc (n + 1) m q}
    (h : ClassLarge (n + 1) m q γ δ)
    (h𝒪 : δ ≤ 𝒪.success (SIS (n + 1) m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _)) {x : RatMatrix n n × QVec n}
    (hx : Common.HasIndependentColumns x.1) :
    (thmA₂ n m q ⌊9 * γ ^ 2 * m⌋₊ δ x).prob (askLaws (fun _ => sisBd m ⌊9 * γ ^ 2 * m⌋₊) 𝒪.spec) (fun o => ¬∃ v ∈ o,
      (CVP n (cClass * γ * √(m * (n + 1 : ℕ) * logb 2 ((n + 1 : ℕ) * m * γ / δ)))).IsSolution x v) ≤
        .ofReal (2⁻¹ ^ (n + 1)) :=
  calc _ ≤ _ := prob_mono fun _ _ fails ⟨v, hv, close⟩ =>
        fails ⟨v, hv, CVP.sol_mono (factors_le h.toClassNumbers).2 close⟩
    _ ≤ .ofReal (2⁻¹ ^ (n + 3)) := prob_thmA₂ h.sisNumbers h𝒪 hx
    _ ≤ _ := ofReal_half_pow_le (by omega)

/-- P02 Corollary 9.1 (a), (b) and the last claim, with the programs as data. -/
theorem exists_averageCase : ∃ᵈ (s₁ : MadeAfter) (s₂ : MadeAfter), AverageCase cClass s₁.oalg s₂.oalg := by
  obtain ⟨s₁, carries₁, minima⟩ := exists_findsMinima (κ := ClassIdx ClassLarge) (n := (·.n))
    (u := fun k => k.m + ⌈1 / k.δ⌉₊) (a := fun k => (k.n, k.m, k.q, k.γ, k.δ)) (inst := fun _ _ => True)
    (t := fun k B => withBound k.γ k.m (thmA₁ k.n k.m k.q · k.δ B))
    (bd := fun k _ => sisBd k.m ⌊9 * k.γ ^ 2 * k.m⌋₊) fun ⟨hu, ha, hB⟩ =>
      have ⟨hm, hq, hγ, hδ⟩ := poly_classNumbers ha
      have hm := PolyU.of_le hm hu fun _ => Nat.le_add_right ..
      have hb := poly_bsq hm.toPoly hγ
      .of_brisk (.step_share hb fun hb => (fast_thmA₁ hm.weaken hq.weaken hb hδ.weaken
        (hu.bd.of_le fun _ => Nat.le_add_left ..).weaken hB.un_dim.weaken hB.weaken
        (fun i => i.1.1.holds.sisNumbers) fun i => i.1.2.2.1).brisk) (readable_sis hm hb)
  obtain ⟨s₂, carries₂, closest⟩ := exists_findsClosest (κ := ClassIdx fun n => ClassLarge (n + 1)) (n := (·.n))
    (u := fun k => k.m + ⌈1 / k.δ⌉₊ + ⌈k.γ⌉₊) (a := fun k => (k.n + 1, k.m, k.q, k.γ, k.δ))
    (t := fun k x => withBound k.γ k.m (thmA₂ k.n k.m k.q · k.δ x))
    (bd := fun k _ => sisBd k.m ⌊9 * k.γ ^ 2 * k.m⌋₊) fun ⟨hu, ha, hx⟩ =>
      have ⟨hm, hq, hγ, hδ⟩ := poly_classNumbers ha
      have hm := PolyU.of_le hm hu fun _ => by dsimp only; omega
      have hb := poly_bsq hm.toPoly hγ
      .of_brisk (.step_share hb fun hb => (fast_thmA₂ hm.weaken hq.weaken hb hδ.weaken
        (hu.bd.weaken.of_le fun _ => by dsimp only; omega) hx.fst.un_dim.weaken hx.weaken
        (pbd_sqrt hu (fun i => i.1.holds) fun _ => by dsimp only; omega).weaken (fun i => i.1.1.holds.sisNumbers)
        fun i => i.1.2.2).brisk) (readable_sis hm hb)
  refine ⟨s₁, s₂, fun n m q _ γ δ h => ⟨lam_one_qperp_lt h, le_pr_lam_qperp h, fun 𝒪 h𝒪 => ?_⟩,
    inferInstance, inferInstance, fun n m q _ _ γ δ =>
      ⟨fun h le B hB => (carries₁ ⟨n, m, q, γ, δ, h, le⟩ B hB trivial).executes,
        fun h le x hx => (carries₂ ⟨n, m, q, γ, δ, h, le⟩ x hx).executes⟩⟩
  have success : δ ≤ 𝒪.success (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _) :=
    h𝒪.trans (𝒪.success_mono _ _ fun _ _ => sol_of_shortInKernel h)
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.1 h.one_le_m⟩
  refine ⟨success, fun le => ⟨?_, ?_⟩⟩
  · exact minima ⟨n, m, q, γ, δ, h, le⟩ 𝒪 _ _ _ (by positivity) fun B hB _ => prob_minima ⟨h, le⟩ success hB
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le h.two_le_n)
    exact closest ⟨k, m, q, γ, δ, h, le⟩ 𝒪 _ _ (by positivity) fun x hx => prob_closest ⟨h, le⟩ success hx

section
variable {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)]
  [∀ m, Dec (V m)] {A : ∀ m, ℝ → Search (I m) fun _ => V m} {j : ℕ → ℕ} {c : ℝ}
  {r : ∀ m, RatMatrix m m → Alg (askSig (I m) fun _ => V m) (Option (QVec m))}

/-- The oracle of Corollary 9.1 (c) runs in polynomial time. -/
theorem Shortens.fast_perpText (hr : Shortens A j c r) :
    Fast (told (ι := Σ k : ClassIdx ClassNumbers, SisInst k.n k.m k.q) (fun _ => 0) fun i => (i.1.γ, i.2))
      (fun i => solverBd i.1.γ) fun i => perpText r i.2 := by
  let Γ := told (ι := Σ k : ClassIdx ClassNumbers, SisInst k.n k.m k.q) (fun _ => 0) fun i => (i.1.γ, i.2)
  have given : Poly Γ fun i => (i.1.γ, i.2) := Poly.given.snd (Γ := Γ)
  have (i : Γ.ι) : NeZero i.1.n := ⟨(two_pos.trans_le i.1.holds.two_le_n).ne'⟩
  have row : Poly Γ fun i => i.2.row 0 := Poly.app (Γ := Γ) (f := fun i => i.2.row) given.snd .fin_zero
  exact .of_brisk (hr.brisk_perpText row.un_dim (row.app .fin_zero).zmod_modulus given.fst given.snd)
    (hr.readable row.un_dim given.fst)

/-- Corollary 9.1 (c) and the last claim, from an algorithm that finds a short vector with a solver. -/
theorem Shortens.exists_worstCase (hr : Shortens A j c r) (total : ∀ m γ, 1 ≤ m → 1 ≤ γ → (A m γ).Total) :
    ∃ᵈ (s : Made) (s₁ : MadeAfter) (s₂ : MadeAfter), WorstCase A r cClass s.oalg s₁.oalg s₂.oalg := by
  obtain ⟨s, carries⟩ := hr.fast_perpText.exists_oalg
  obtain ⟨s₁, carries₁, minima⟩ := exists_findsMinima (κ := ClassIdx fun n m q γ _ => ClassLarge n m q γ (1 / 2))
    (n := (·.n)) (u := (·.m)) (a := fun k => (k.n, k.m, k.q, k.γ)) (inst := fun _ _ => True)
    (t := fun k B => withBound k.γ k.m fun bsq =>
      (thmA₁ k.n k.m k.q bsq (1 / 2) B).via (fun _ => sisBd k.m bsq) (perpText r))
    (bd := fun k => solverBd k.γ) fun ⟨hm, ha, hB⟩ =>
      have ⟨_, hq, hγ⟩ := poly_worstNumbers ha
      .of_brisk (.step_share (poly_bsq hm.toPoly hγ) fun hb =>
        (fast_thmA₁ hm.weaken hq.weaken hb (.const _) (.const _) hB.un_dim.weaken hB.weaken
          (fun i => i.1.1.holds.sisNumbers) fun i => i.1.2.2.1).brisk_via quick_ask
          (hr.brisk_perpText hm.weaken⁺ hq.weaken⁺ hγ.weaken⁺ .var)) (hr.readable hm hγ)
  obtain ⟨s₂, carries₂, closest⟩ := exists_findsClosest
    (κ := ClassIdx fun n m q γ _ => ClassLarge (n + 1) m q γ (1 / 2)) (n := (·.n)) (u := fun k => k.m + ⌈k.γ⌉₊)
    (a := fun k => (k.n + 1, k.m, k.q, k.γ))
    (t := fun k x => withBound k.γ k.m fun bsq =>
      (thmA₂ k.n k.m k.q bsq (1 / 2) x).via (fun _ => sisBd k.m bsq) (perpText r))
    (bd := fun k => solverBd k.γ) fun ⟨hu, ha, hx⟩ =>
      have ⟨hm, hq, hγ⟩ := poly_worstNumbers ha
      have hm := PolyU.of_le hm hu fun _ => Nat.le_add_right ..
      .of_brisk (.step_share (poly_bsq hm.toPoly hγ) fun hb =>
        (fast_thmA₂ hm.weaken hq.weaken hb (.const _) (.const _) hx.fst.un_dim.weaken hx.weaken
          (pbd_sqrt hu (fun i => i.1.holds) fun _ => le_rfl).weaken (fun i => i.1.1.holds.sisNumbers)
          fun i => i.1.2.2).brisk_via quick_ask
          (hr.brisk_perpText hm.weaken⁺ hq.weaken⁺ hγ.weaken⁺ .var)) (hr.readable hm hγ)
  refine ⟨s, s₁, s₂, fun n m q _ γ h => ⟨(total m γ h.one_le_m (mod_cast h.one_le)).exists_orc, fun 𝒪 h𝒪 => ?_⟩,
    inferInstance, inferInstance, inferInstance, fun n m q _ _ γ => ⟨fun h =>
      ⟨fun x => (carries ⟨⟨n, m, q, γ, 1 / 2, h⟩, x⟩).executes,
        fun le B hB => (carries₁ ⟨n, m, q, γ, 0, h, le⟩ B hB trivial).executes⟩,
      fun h le x hx => (carries₂ ⟨n, m, q, γ, 0, h, le⟩ x hx).executes⟩⟩
  have : NeZero m := ⟨Nat.one_le_iff_ne_zero.1 h.one_le_m⟩
  obtain ⟨E, -, events⟩ := hr.fast_perpText.events
  choose 𝒪' dist using fun x => exists_dist_ask (events ⟨⟨n, m, q, γ, 1 / 2, h⟩, x⟩) 𝒪
  have success : ((1 / 2 : ℚ) : ℝ) ≤ RandomFunction.success 𝒪' (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _) := by
    simpa using hr.success h h𝒪 dist
  have plug {β : Type} (t : Alg (SisAsk n m q) β) (bd) :
      Plugs bd t (perpText r) (askLaws (solverBd γ) 𝒪.spec) (RandomFunction.spec 𝒪') :=
        ⟨fair_ask, fun x _ => .of_dist (dist x) rfl⟩
  have div_half (x : ℝ) : x * 2 = x / (1 / 2 : ℚ) := by simp
  rw [div_half]
  refine ⟨⟨𝒪', fun x => ?_, hr.success h h𝒪 dist⟩, fun le => ⟨?_, ?_⟩⟩
  · exact (carries ⟨⟨n, m, q, γ, 1 / 2, h⟩, x⟩).runs _ _ _ _ (by rintro (_ | _) _ <;> trivial)
      (hr.queries h.one_le_m x _) fun _ hμ => hμ.eq_of_dist (dist x)
  · exact minima ⟨n, m, q, γ, 0, h, le⟩ 𝒪 _ _ _ (by positivity) fun B hB _ =>
      ((plug ..).prob_le _).trans (prob_minima ⟨h, le⟩ success hB)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le h.two_le_n)
    exact closest ⟨k, m, q, γ, 0, h, le⟩ 𝒪 _ _ (by positivity) fun x hx =>
      ((plug ..).prob_le _).trans (prob_closest ⟨h, le⟩ success hx)

end

/-- P02 Corollary 9.1 (c) and the last claim, for `SVP`. -/
theorem exists_worstSVP :
    ∃ᵈ (s : Made) (s₁ : MadeAfter) (s₂ : MadeAfter), WorstSVP cClass s.oalg s₁.oalg s₂.oalg :=
  shortens_svp.exists_worstCase fun _ _ => total_SVP

/-- P02 Corollary 9.1 (c) and the last claim, for `SIVP`. -/
theorem exists_worstSIVP :
    ∃ᵈ (s : Made) (s₁ : MadeAfter) (s₂ : MadeAfter), WorstSIVP cClass s.oalg s₁.oalg s₂.oalg :=
  shortens_sivp.exists_worstCase fun _ _ _ => total_SIVP

/-- P02 Corollary 9.1 (c) and the last claim, for `SMP`. -/
theorem exists_worstSMP :
    ∃ᵈ (s : Made) (s₁ : MadeAfter) (s₂ : MadeAfter), WorstSMP cClass s.oalg s₁.oalg s₂.oalg :=
  shortens_smp.exists_worstCase fun _ _ _ => total_SMP

/-- P02 Corollary 9.1 (c) and the last claim, for `SAP`. -/
theorem exists_worstSAP :
    ∃ᵈ (s : Made) (s₁ : MadeAfter) (s₂ : MadeAfter), WorstSAP cClass s.oalg s₁.oalg s₂.oalg :=
  shortens_sap.exists_worstCase fun _ _ _ => total_SAP

/-- P02 Corollary 9.1 (c) and the last claim, for `CVP`. -/
theorem exists_worstCVP :
    ∃ᵈ (s : Made) (s₁ : MadeAfter) (s₂ : MadeAfter), WorstCVP cClass s.oalg s₁.oalg s₂.oalg :=
  shortens_cvp.exists_worstCase fun _ _ _ => total_CVP

private theorem smallFactor_eq (n m q : ℕ) (δ : ℚ) :
    smallFactor n m q m 1 δ = cSmall * √(n * m * logb 2 (n * m / δ) / (1 - m / q ^ 2)) := by
  rw [smallFactor, mul_assoc, ← sqrt_mul m.cast_nonneg, Nat.cast_one, mul_one]
  congr 2
  ring

/-- P02 Corollary 11.2, for the programs of `exists_towers` (closed in `Named/P02`). -/
theorem exists_collisions {Q₁ Q₂ : MadeGuest} (towers₁ : Towers₁ Q₁.oalg) (towers₂ : Towers₂ Q₂.oalg) :
    ∃ᵈ (s₁ : MadeAfter) (s₂ : MadeAfter), Collisions cSmall s₁.oalg s₂.oalg Q₁.oalg Q₂.oalg := by
  obtain ⟨s₁, carries₁, minima⟩ := exists_findsMinima (κ := ClassIdx fun n m q _ δ => SmallNumbers n m q m 1 δ)
    (n := (·.n)) (u := fun k => k.m + ⌈1 / k.δ⌉₊) (a := fun k => (k.n, k.m, k.q, k.δ)) (inst := fun _ _ => True)
    (t := fun k B => (small₁ Q₁.oalg k.n k.m k.q k.m 1 k.δ B).via (fun _ => sisBd k.m k.m) collText)
    (bd := fun k _ => collBd k.m) fun ⟨hu, ha, hB⟩ =>
      have hm := PolyU.of_le ha.snd.fst hu fun _ => Nat.le_add_right ..
      (thm_small.minima_time Q₁.isMadeGuest ⟨fun i => by exact i.1.holds,
        hu.bd.of_le fun _ => Nat.le_add_left .., hB.un_dim, hm, by poly, by poly, .un_const 1, by poly⟩ hB
        fun i => i.2.2.1).via (brisk_collText hm.weaken .var) (readable_coll hm)
  obtain ⟨s₂, carries₂, closest⟩ := exists_findsClosest
    (κ := ClassIdx fun n m q _ δ => SmallNumbers (n + 1) m q m 1 δ) (n := (·.n)) (u := fun k => k.m + ⌈1 / k.δ⌉₊)
    (a := fun k => (k.n + 1, k.m, k.q, k.δ))
    (t := fun k x => (small₂ Q₂.oalg k.n k.m k.q k.m 1 k.δ x).via (fun _ => sisBd k.m k.m) collText)
    (bd := fun k _ => collBd k.m) fun ⟨hu, ha, hx⟩ =>
      have hm := PolyU.of_le ha.snd.fst hu fun _ => Nat.le_add_right ..
      (thm_small.closest_time Q₂.isMadeGuest ⟨fun i => by exact i.1.holds,
        hu.bd.of_le fun _ => Nat.le_add_left .., hx.fst.un_dim.un_succ, hm, by poly, by poly, .un_const 1, by poly⟩ hx
        fun i => i.2.2).via (brisk_collText hm.weaken .var) (readable_coll hm)
  refine ⟨s₁, s₂, fun n m q _ δ 𝒪 hn hm hq lt pos le_one h𝒪 => ?_, _, _, towerBy towers₁ towers₂,
    fun n m q _ _ δ => ⟨fun h B hB => (carries₁ ⟨n, m, q, 0, δ, h⟩ B hB trivial).executes,
      fun h x hx => (carries₂ ⟨n, m, q, 0, δ, h⟩ x hx).executes⟩⟩
  have : NeZero m := ⟨by omega⟩
  have h : SmallNumbers n m q m 1 δ := ⟨⟨hn, hm, hq, by omega, lt, pos, le_one⟩, le_rfl, by omega⟩
  let differences : SisOrc n m q := fun A => (𝒪.clip (fun _ => collBd m) A).map (Option.map collDiff)
  have success : δ ≤ differences.success (SISIn n m q (smallSet m m 1)) (uniformLaw _) := h𝒪.trans (success_collText 𝒪)
  have plug {β : Type} (t : Alg (SisAsk n m q) β) (bd) :
      Plugs bd t collText (askLaws (fun _ => collBd m) 𝒪.spec) differences.spec :=
    ⟨fair_ask, fun x _ => .of_dist (dist_collText 𝒪 x) rfl⟩
  rw [← smallFactor_eq]
  refine ⟨minima ⟨n, m, q, 0, δ, h⟩ 𝒪 _ _ _ (by positivity) fun B hB _ => ((plug ..).prob_le _).trans ?_, ?_⟩
  · exact (prob_mono fun _ _ fails ⟨v, hv, sol⟩ => fails ⟨v, hv, sol, trivial⟩).trans
      (thm_small.minima towers₁ h success hB)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (two_pos.trans_le hn)
    exact closest ⟨k, m, q, 0, δ, h⟩ 𝒪 _ _ (by positivity) fun x hx =>
      ((plug ..).prob_le _).trans (thm_small.closest towers₂ h success hx)

end QL.P02
