/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03
public import QLStatement.P03.Solvers
import QL.Close.Short.FP
import QL.P03.Invert.End
import QL.Papers.P03Basic
import QL.P03.Limits.Equivalence
import QL.P03.OneConstant
import QL.Num.Logs.Basic

/-! # Paper 3: the minimal statements of Sections 19 and 20 follow from the end theorems -/

public section

namespace QL.P03

open QL.Common Real Matrix

/-! ## Section 19 -/

theorem theorem_C_detailed : Theorem_C_detailed := by
  have atRank := (InRange.atRank (Φ := fun N k q p α γ => InvertRange (2 ^ 8) N k q p α γ (1 / 4))
    fun _ _ _ _ _ _ => id).oneConstant (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨2 ^ 8, 2 ^ 9, ⟨usedAlgebra, Poly.fp ?_⟩,
    fun N k q p _ α γ ε rank dim dim_le two_le root lg α_pos one_le ε_pos ε_lt noise digits =>
      InvertRange.le_pr_inversion
        ⟨rank, ⟨dim, dim_le⟩, ⟨two_le, root, lg⟩, ⟨α_pos, one_le, ε_pos, ε_lt⟩, noise, digits⟩,
    by norm_num, fun k q p _ α => ?_⟩
  swap
  · intro ℓα N hk hq α_pos α_lt rank noise le lg sq digits M s Z hZ
    have range := atRank k q p α hk hq α_pos α_lt rank noise le lg sq digits
    refine le_trans ?_ (range.le_pr_inversion M s Z hZ)
    linarith [show (2 : ℝ) ^ (-N / 8 : ℝ) ≤ 1 / 4 by logs [rank]]
  let ι := {x : Σ N k q p : ℕ, Samples (ZMod q) (ZMod (2 ^ p)) N k × (Fin N → RatVector N) // 1 ≤ x.1 ∧ 1 ≤ x.2.1 ∧
    1 ≤ x.2.2.1}
  have (i : ι) : NeZero i.1.2.2.1 := ⟨Nat.ne_zero_of_lt i.2.2.2⟩
  have input : Poly (.given fun i : ι => i.1.2.2.2.2) _ := .given
  have hA := input.fst.fst
  have hb := poly_fracVec input.fst.snd
  have hz := input.snd
  have rows := hb.enum_of_fun
  have row := hA.matrix_app (show Poly _ fun i : ι => (⟨0, i.2.1⟩ : Fin i.1.1) by poly)
  have hk := row.enum_of_fun
  have hq := (row.app (show Poly _ fun i : ι => (⟨0, i.2.2.1⟩ : Fin i.1.2.1) by poly)).zmod_modulus
  refine .congr ?_ fun _ => (inverted_eq ..).symm.trans (congrFun (inversion_used _) _).symm
  poly [residues, rightSide]

theorem theorem_C : Theorem_C := by
  obtain ⟨C, -, ⟨M, time⟩, finds, -⟩ := theorem_C_detailed
  exact ⟨C, fun x => M.inversion x.1 x.2, time,
    fun N k q p _ α γ ε rank dim dim_le two_le root lg α_pos one_le ε_pos ε_lt noise digits =>
      finds N k q p α γ ε rank dim dim_le two_le root lg α_pos one_le ε_pos ε_lt noise digits M⟩

theorem corollary_19_4_detailed : Corollary_19_4_detailed := by
  obtain ⟨P, runs⟩ := exists_threeRuns_law
  have atRank := (InRange.atRank (Φ := fun N k q p α γ => InvertRange (2 ^ 8) N k q p α γ (1 / 4))
    fun _ _ _ _ _ _ => id).oneConstant (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨2 ^ 9, by norm_num, usedAlgebra, P, fun k q p _ α hk hq α_pos α_lt rank noise le lg sq digits 𝒪 solves => ?_⟩
  have range := atRank k q p α hk hq α_pos α_lt rank noise le lg sq digits
  exact ⟨range.finds_threeRuns solves, (fits_SIVP range.le_two_pow).solves_clip.2 solves,
    runs _ k q p range.pos.1 hk 𝒪⟩

theorem corollary_19_4 : Corollary_19_4 := by
  obtain ⟨C, pos, M, P, detailed⟩ := corollary_19_4_detailed
  refine ⟨C, pos, P, fun k q p _ α hk hq α_pos α_lt rank noise le lg sq digits 𝒪 solves => ?_⟩
  have inRange := detailed k q p α hk hq α_pos α_lt rank noise le lg sq digits
  obtain ⟨-, read, runs⟩ := inRange 𝒪 solves
  refine ⟨_, fun x => ?_, (inRange _ read).1 M⟩
  have : 𝒪.spec.Total := (runs x).total
  exact (runs x).mono (L' := 𝒪.spec) (fun _ => subset_rfl) (fun _ same => same ▸ ((M.perp ..).spec _ (NeZero.ne q)).1)
    le_rfl fun _ => id

/-! ## Section 20 -/

private theorem criticalRank_eq : criticalRank = rankStar := rfl

private theorem hermiteExponent_eq : hermiteExponent = slope := rfl

section
variable {𝒢 : GateSet} {X : Type} [Enc X] {A : Both} {u C k m q : ℕ} {a : X} {V : QuantumCircuit 𝒢.Gate} {Q α : ℝ}

private theorem halfSolves_forms {p : ℕ} [NeZero q] (h : @Both.HalfSolves _ _ _ _ .templates _ _ A u a V Q k m q p _ α)
    (h' : @Both.HalfSolves _ _ _ _ .compiled _ _ A u a V Q k m q p _ α) :
    ∃ W W' : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) m k) fun _ => Fin k → ZMod q,
      (∀ x, A.forms.Returns u (a, x) V Q (W x) ∧
        ∀ s, FindsInTime A.forms.P A.forms.e u ((a, x), V) (· = some s) ((W' x).prob {some s})) ∧
      1 / 2 ≤ W.finds (uniformLaw _) (lweTorusAt m q p α) ∧ 1 / 2 ≤ W'.finds (uniformLaw _) (lweTorusAt m q p α) :=
  have ⟨W, returns, finds⟩ := h
  have ⟨W', returns', finds'⟩ := h'
  ⟨W, W', fun x => ((returns x).forms (returns' x)).imp_right fun time _ => time _, finds, finds'⟩

private theorem solvesLWE_forms {T T' : ∀ p, LweText k m q p}
    (h : @Both.SolvesLWE _ _ _ _ .templates _ _ A C u a V Q k m q α T)
    (h' : @Both.SolvesLWE _ _ _ _ .compiled _ _ A C u a V Q k m q α T') : A.forms.SolvesLWE u a V Q C k m q α :=
  fun p _ hp => halfSolves_forms (@h p _ hp).2 (@h' p _ hp).2

variable (A u a V Q C k m q α) in
/-- The algorithm is a `1/2`-solver in all forms. -/
private abbrev AllSolveLWE : Prop := ∀ (p : ℕ) [NeZero q], logb 2 (C * m / α) ≤ p →
  ∀ φ : Form, @Both.HalfSolves _ _ _ _ φ _ _ A u a V Q k m q p _ α

private theorem AllSolveLWE.forms (h : AllSolveLWE A u C k m q a V Q α) : A.forms.SolvesLWE u a V Q C k m q α :=
  fun p _ hp => halfSolves_forms (h p hp .templates) (h p hp .compiled)

private theorem AllSolveLWE.byCalls {X' : Type} [Enc X'] {a' : X'} {e : ℕ} (h : AllSolveLWE A u C k m q a V Q α)
    (he : A.e₀ ≤ e) (same : enc a = enc a' := by rfl) : SolvesLWEByCalls A.R₀ e u a' V Q C k m q α := fun p _ hp =>
  have ⟨W, returns, finds⟩ := h p hp .templates
  ⟨W, fun x => (Calls.mono (x := (a, x)) (returns x).2 he le_rfl fun _ => id).of_enc
    (congrArg (fun t : BinaryTree => enc (t, x)) same), finds⟩

end

/-- The algorithm of Proposition 20.4 in all forms. -/
private theorem exists_moveAll {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) : ∃ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
    ∃ A : Both, ∀ (N n f₀ : ℕ) (f : ℝ) (V : QuantumCircuit 𝒢.Gate),
      C ≤ N → C * logb 2 N ≤ f → N / K ≤ n → n ≤ K * N → f ≤ f₀ → f₀ ≤ f + 2 →
      IsSolverUpToLength V (SIVP N (2 ^ f)) (N ^ C) → ∀ r, 1 ≤ r → r ≤ n →
        A.AllSolve N (N, n, f₀) V (N ^ C) (SIVP r (2 ^ ((1 + ε) * (n / N) * f))) r := by
  obtain ⟨κ, hκ, K_le, le_ε⟩ := exists_level K hε
  refine ⟨cMove κ, fun 𝒢 standard => ?_⟩
  have := standard.turned
  obtain ⟨τ, words⟩ := exists_words 𝒢.Gate
  obtain ⟨s, s', e, move⟩ := exists_move 𝒢.Gate words hκ
  exact ⟨_, fun N n f₀ f V rank factor lower upper le_f f_le hV r one_le le φ =>
    (move K ε (one_pos.trans_le hK) K_le le_ε φ _ le_rfl N n f₀ f V rank factor lower upper le_f f_le hV).1 r one_le le⟩

theorem proposition_20_4_detailed : Proposition_20_4_detailed := fun _ hK _ hε =>
  (exists_moveAll hK hε.1).imp fun _ all 𝒢 standard => (all 𝒢 standard).elim fun A solves =>
    ⟨A.forms, fun N n f₀ f V rank factor lower upper le_f f_le hV r one_le le =>
      (solves N n f₀ f V rank factor lower upper le_f f_le hV r one_le le).forms⟩

theorem proposition_20_4 : Proposition_20_4 := fun _ hK _ hε =>
  (exists_moveAll hK hε.1).imp fun _ all 𝒢 standard => (all 𝒢 standard).elim fun A solves =>
    ⟨A.R₀, A.e₀, fun N n f₀ f V rank factor lower upper le_f f_le hV r one_le le =>
      (solves N n f₀ f V rank factor lower upper le_f f_le hV r one_le le).byCalls (.refl _) le_rfl⟩

/-- The number of further coordinates in part (c), from `(k, q, α)` and `(k', q', α')`. -/
private noncomputable def dimGap (κ : ℕ) (z : (ℕ × ℕ × ℚ) × ℕ × ℕ × ℚ) : ℕ :=
  if (1 ≤ z.1.1 ∧ 2 ≤ z.1.2.1 ∧ 0 < z.1.2.2 ∧ z.1.2.2 ≤ 1 / 2) ∧ 2 ≤ z.2.2.1 then
    lweDim κ ⟨z.1.1, 1, z.1.2.1, 0, z.1.2.2, 1, true⟩ z.2.1 z.2.2.1 z.2.2.2 - z.2.1 else 0

private theorem one_le_lgInv {α : ℚ} (pos : 0 < α) : 1 ≤ lgInv α ↔ α ≤ 1 / 2 := by
  have pos' : (0 : ℝ) < α := mod_cast pos
  rw [lgInv, le_logb_iff_rpow_le one_lt_two (by positivity), rpow_one, le_one_div two_pos pos', ← Rat.cast_le (K := ℝ)]
  norm_num

private theorem fp_dimGap (κ : ℕ) : FP id (dimGap κ) := by
  let Γ := Ctx.given (id : (ℕ × ℕ × ℚ) × ℕ × ℕ × ℚ → _)
  have input : Poly Γ fun z => z := .given
  refine Poly.fp (.dite (by poly) (Poly.nat_sub (poly_lweDim κ ?_ (by poly) (by poly) (by poly)
    (fun z => ⟨z.2.1.1, z.2.1.2.1, (one_le_lgInv z.2.1.2.2.1).2 z.2.1.2.2.2⟩) (·.2.2)) (by poly)) (.const 0))
  have given := input.fst
  exact (given.fst.mk ((Poly.const 1).mk (given.snd.fst.mk ((Poly.const 0).mk (given.snd.snd.mk
    (.const ((1 : ℚ), true))))))).weakenSub.of_enc fun _ => rfl

/-- The algorithms of Theorem 20.1 in all forms. -/
private theorem exists_ranksAll {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) : ∃ κ C : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
    ∃ A₁ A₂ A₃ : Both, ∀ (k m l n : ℕ) (α δ : ℚ),
    let q := 2 ^ l; let N := rankStar k q α; let ϑ := slope k q α; let ℓα := logb 2 (1 / α)
    2 ≤ k → 1 ≤ m → m ≤ (k : ℝ) ^ K → 0 < α → α < 1 → (k : ℝ) ^ (-K) ≤ δ → δ ≤ 1 → C * logb 2 k ≤ ℓα →
    ℓα + C * logb 2 k ≤ logb 2 q → logb 2 q ≤ (k : ℝ) ^ K → N / K ≤ n → n ≤ K * N →
    (∀ p solver (V : QuantumCircuit 𝒢.Gate), AttacksLWE V solver k m q p α δ → A₁.AllSolve k
      (LweArgs.mk k m q p α δ solver, n) V (k ^ C) (SIVP n (2 ^ ((1 + ε) * ϑ * n))) n) ∧
    (∀ V : QuantumCircuit 𝒢.Gate, IsSolverUpToLength V (SIVP n (2 ^ ((1 - ε) * ϑ * n))) (k ^ C) →
      AllSolveLWE A₂ k 256 k ⌈N⌉₊ q (k, m, q, α, δ, n) V (k ^ C) α) ∧
    ∀ (k' q' : ℕ) (α' : ℚ), let ℓα' := logb 2 (1 / α')
      1 ≤ k' → 2 ≤ q' → 0 < α' → α' < 1 → ℓα' ≤ logb 2 q' → logb 2 q' ≤ (k : ℝ) ^ K → ℓα / K ≤ ℓα' → ℓα' ≤ K * ℓα →
      (1 + ε) * ϑ ≤ slope k' q' α' → let m' := ⌈rankStar (k' + dimGap κ ((k, q, α), k', q', α')) q' α'⌉₊
      m' ≤ 5 * K * N ∧ ∀ p solver (V : QuantumCircuit 𝒢.Gate), AttacksLWE V solver k m q p α δ →
        AllSolveLWE A₃ k 256 k' m' q' (LweArgs.mk k m q p α δ solver, n, k', q', α') V (k ^ C) α' := by
  obtain ⟨κ, hκ, K_le, le_ε⟩ := exists_level K hε
  refine ⟨κ, cRanks κ, fun 𝒢 standard => ?_⟩
  have := standard.turned
  obtain ⟨τ, words⟩ := exists_words 𝒢.Gate
  obtain ⟨s₁, s₁', e₁, s₂, s₂', e₂, _, _, _, ranks⟩ := exists_ranks 𝒢.Gate words hκ
  obtain ⟨s₃, s₃', e₃, lwe⟩ := exists_lwe 𝒢.Gate words hκ
  refine ⟨.made s₁ s₁' e₁, .made s₂ s₂' e₂, .made s₃ s₃' e₃,
    fun k m l n α δ dim m_pos samples α_pos α_lt success δ_le noise le_modulus modulus_le le_rank rank_le => ?_⟩
  replace ranks := ranks K ε hK K_le le_ε _ le_rfl
  have δ_pos : 0 < δ := Rat.cast_pos.1 (lt_of_lt_of_le (by positivity) success)
  have modulus : 2 ≤ 2 ^ l := by
    have rate : 0 < lgInv α := lgInv_pos (mod_cast α_pos) (mod_cast α_lt)
    have lg_pos : 0 < logb 2 (2 ^ l : ℕ) :=
      (add_pos_of_pos_of_nonneg rate (RoundRange.lg_nonneg ..)).trans_le le_modulus
    rcases l with _ | l
    · simp at lg_pos
    · exact Nat.le_self_pow l.succ_ne_zero 2
  have range p solver : LweArgs.InRanks ⟨k, m, 2 ^ l, p, α, δ, solver⟩ K (cRanks κ) n :=
    ⟨⟨one_le_two.trans dim, m_pos, modulus, α_pos, α_lt, δ_pos, δ_le⟩, dim, samples, ⟨l, rfl⟩, success, noise,
      le_modulus, modulus_le, le_rank, rank_le⟩
  refine ⟨fun p solver V hV φ => ?_, fun V hV p _ hp φ => ?_,
    fun k' q' α' dim' modulus' pos' lt' le' le'' lower upper slope => ?_⟩
  · obtain ⟨red, -⟩ := ranks φ
    exact (red _ n V (range p solver) (attacksLWE_iff.1 hV).2).1
  · obtain ⟨-, att, -⟩ := ranks φ
    exact (@att _ n V (range 0 true) hV p _ hp).2
  have target p solver : LweArgs.Target ⟨k, m, 2 ^ l, p, α, δ, solver⟩ K ε k' q' α' :=
    ⟨dim', modulus', ⟨pos', lt'⟩, ⟨le', le''⟩, ⟨lower, upper⟩, slope⟩
  have lower := (((range 0 true).mono hK K_le (cRed_le_cRanks κ)).big hκ).lower
  rw [dimGap, ite_eq_left ⟨⟨lower.1, lower.2.1, α_pos, (one_le_lgInv α_pos).1 lower.2.2⟩, modulus'⟩,
    Nat.add_sub_cancel' le_lweDim]
  refine ⟨(range 0 true).lwe_rank_le hκ hK K_le le_ε (target 0 true), fun p solver V hV p' _ hp' φ => ?_⟩
  exact (lwe φ (.of hK K_le le_ε (range p solver) (target p solver) (attacksLWE_iff.1 hV).2 hp')).1 _
    (Nat.cast_pow ..).le

theorem theorem_20_1_detailed : Theorem_20_1_detailed := by
  rw [Theorem_20_1_detailed, criticalRank_eq, hermiteExponent_eq]
  refine ⟨256, fun K hK ε hε => ?_⟩
  obtain ⟨κ, C, all⟩ := exists_ranksAll hK hε.1
  refine ⟨C, fun 𝒢 standard => ?_⟩
  obtain ⟨A₁, A₂, A₃, ranks⟩ := all 𝒢 standard
  refine ⟨A₁.forms, A₂.forms, A₃.forms, dimGap κ, fp_dimGap κ,
    fun k m l n α δ dim m_pos samples α_pos α_lt success δ_le noise le_modulus modulus_le le_rank rank_le => ?_⟩
  obtain ⟨red, att, lwe⟩ :=
    ranks k m l n α δ dim m_pos samples α_pos α_lt success δ_le noise le_modulus modulus_le le_rank rank_le
  exact ⟨fun p solver V hV => (red p solver V hV).forms, fun V hV => (att V hV).forms,
    fun k' q' α' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => (lwe k' q' α' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉).imp_right
      fun solves p solver V hV => (solves p solver V hV).forms⟩

theorem theorem_20_1 : Theorem_20_1 := by
  rw [Theorem_20_1, criticalRank_eq, hermiteExponent_eq]
  refine ⟨256, fun K hK ε hε => ?_⟩
  obtain ⟨κ, C, all⟩ := exists_ranksAll hK hε.1
  refine ⟨C, fun 𝒢 standard => ?_⟩
  obtain ⟨A₁, A₂, A₃, ranks⟩ := all 𝒢 standard
  refine ⟨A₁.R₀, A₂.R₀, A₃.R₀, A₁.e₀ + A₂.e₀ + A₃.e₀,
    fun k m l n α δ dim m_pos samples α_pos α_lt success δ_le noise le_modulus modulus_le le_rank rank_le => ?_⟩
  have digits : logb 2 (2 ^ l : ℕ) = l := by simp [logb_pow]
  obtain ⟨red, att, lwe⟩ := ranks k m l n α δ dim m_pos samples α_pos α_lt success δ_le noise
    (le_modulus.trans digits.ge) (digits.le.trans modulus_le) le_rank rank_le
  exact ⟨fun p solver V hV => (red p solver V hV).byCalls (.refl _) le_rfl (by omega),
    fun V hV => (att V hV).byCalls (by omega),
    fun k' q' α' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ => ⟨_, (lwe k' q' α' h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉).imp_right
      fun solves p solver V hV => (solves p solver V hV).byCalls (by omega)⟩⟩

theorem equivalence_of_LWE_and_SIVP : Equivalence_of_LWE_and_SIVP := by
  rw [Equivalence_of_LWE_and_SIVP, criticalRank_eq, hermiteExponent_eq]
  refine ⟨256, fun K hK ε hε => ?_⟩
  obtain ⟨κ, hκ, K_le, le_ε⟩ := exists_level (K + 1) hε.1
  refine ⟨cRed κ, fun 𝒢 standard => ?_⟩
  have := standard.turned
  obtain ⟨s₁, s₁', e₁, s₂, s₂', e₂, both⟩ := exists_equivalence 𝒢.Gate hκ
  obtain ⟨_, _, _, -, -, -, -, -, forms⟩ := both K ε hK K_le le_ε
  obtain ⟨_, red, att⟩ := forms .compiled
  obtain ⟨_, redCalls, attCalls⟩ := forms .templates
  refine ⟨(Both.made s₁ s₁' e₁).forms, (Both.made s₂ s₂' e₂).forms,
    fun k m l n α V dim α_pos α_lt noise le_modulus modulus_le le_samples samples_le le_rank rank_le => ?_⟩
  have range : InEquivalence K (cRed κ) k m (2 ^ l) α n :=
    ⟨dim, α_pos, α_lt, ⟨l, rfl⟩, noise, le_modulus, modulus_le, le_samples, samples_le, le_rank, rank_le⟩
  exact ⟨fun p δ solver δ_ge attacks =>
      have ⟨⟨_, _, _, _, _, _, δ_le⟩, broken⟩ := attacksLWE_iff.1 attacks
      (redCalls ⟨k, m, 2 ^ l, p, α, δ, solver⟩ n V range δ_ge δ_le broken).1.forms
        (red ⟨k, m, 2 ^ l, p, α, δ, solver⟩ n V range δ_ge δ_le broken).1,
    fun hV => solvesLWE_forms (attCalls k m _ α n V range hV) (att k m _ α n V range hV)⟩

end QL.P03
