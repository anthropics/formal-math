/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.PartOne.Written
public import QL.P02.QKit
public import QL.Quantum.Closings.Sweep
public import QLStatement.P03.Side.Search
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Quantum.Texts.Close.Bounds
import QL.P03.PartOne.Bridge
import QL.Algo.Lattice.Rat.Chol
import QL.Num.Logs.Basic
import QL.Text.Alg.Records.Queries
import QL.P03.Limits.InTurn
public import QL.P03.PartOne.ShortDual

/-! # Paper 3, the text after Theorem A: the check of the output, repetition, the search for `δ` -/

public section

namespace QL.P03

open P02 Real QL.Common Alg
open scoped ENNReal

section
variable {n k p : ℕ}

/-! ## The check of the output -/

variable {B : Matrix (Fin n) (Fin n) ℚ} {τ2 δ ρ : ℚ} {d : Fin n → ℚ}

/-- PAPER. P03 Section 5.1: the check whether a vector lies in `L* ∖ {0}` and has norm at most `ρ`. -/
theorem dualTest_iff (hB : IsUnit B.det) (hρ : 0 ≤ ρ) : dualTest B ρ d ↔ ShortDual B ρ d := by
  have integer (x : ℚ) : x.den = 1 ↔ ∃ z : ℤ, x = z :=
    ⟨fun h => ⟨_, (Rat.coe_int_num_of_den_eq_one h).symm⟩, fun ⟨z, h⟩ => by simp [h]⟩
  have norm : P02.normSq d ≤ ρ ^ 2 ↔ ‖toSpace d‖ ≤ ρ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mod_cast hρ), norm_vecR_sq, ← Rat.cast_pow, Rat.cast_le]
  rw [dualTest, decide_eq_true_eq, ShortDual, mem_dual_lat hB]
  simp only [integer, norm]

theorem ShortDual.mono {r r' : ℝ} (h : ShortDual B r d) (le : r ≤ r') : ShortDual B r' d :=
  have ⟨mem, ne, short⟩ := h
  ⟨mem, ne, short.trans le⟩

/-- A rational number between `ℓ = ln (2n/δ)` and `1.4 ℓ`. -/
@[expose] noncomputable def ellUp (n : ℕ) (δ : ℚ) : ℚ := app (log ((2 * n / δ : ℚ) : ℝ)) 3 + 1 / 8

/-- The bound of Theorem A is irrational; the check is made with this rational number. -/
@[expose] noncomputable def normUp (n : ℕ) (τ2 δ : ℚ) : ℚ := cA * (9 / 8 * sqrtBelow 4 (n / τ2)) * ellUp n δ

private theorem Range.ellUp_mem (h : Range n δ) : ell n δ ≤ ellUp n δ ∧ ellUp n δ ≤ 1.4 * ell n δ := by
  obtain ⟨lower, upper⟩ := abs_le.1 (app_spec (log ((2 * n / δ : ℚ) : ℝ)) 3)
  have large := log_two_gt_d9.trans_le h.log_two_le_ell
  have cast : log ((2 * n / δ : ℚ) : ℝ) = ell n δ := by
    push_cast
    rfl
  rw [ellUp, Rat.cast_add, ← cast, show ((1 / 8 : ℚ) : ℝ) = 2⁻¹ ^ 3 by norm_num]
  constructor <;> linarith

theorem Range.normUp_mem (h : Range n δ) (hτ : 0 < τ2) :
    normA cA n τ2 δ ≤ normUp n τ2 δ ∧ normUp n τ2 δ ≤ 2 * normA cA n τ2 δ := by
  obtain ⟨lower, upper⟩ := h.ellUp_mem
  obtain ⟨near, below⟩ := abs_sqrtBelow_sub 4 (div_pos (Nat.cast_pos.2 h.one_le) hτ).le
  have lower' : √(n / τ2 : ℚ) ≤ (9 / 8 * sqrtBelow 4 (n / τ2) : ℚ) := by
    rw [Rat.cast_mul]
    linarith [(abs_le.1 near).1, sqrt_nonneg (n / τ2 : ℚ)]
  have upper' : (9 / 8 * sqrtBelow 4 (n / τ2) : ℚ) ≤ 1.25 * √(n / τ2 : ℚ) := by
    rw [Rat.cast_mul]
    linarith [sqrt_nonneg (n / τ2 : ℚ)]
  have bound : normA cA n τ2 δ = cA * √(n / τ2 : ℚ) * ell n δ := by
    rw [normA, ← ell]
    logs [h.ell_pos, h.one_le]
  rw [bound, normUp, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast]
  generalize (9 / 8 * sqrtBelow 4 (n / τ2) : ℚ) = r at *
  logs [h.ell_pos, h.one_le]

/-- P03 Section 5.1: a rational number between the bound on the norm and twice this bound. -/
theorem brackets_normUp : Brackets cA normUp := fun _ _ _ hn hτ pos le => Range.normUp_mem ⟨hn, pos, le⟩ hτ

private theorem dualTest_normUp_iff (hd : Data B τ2) (hδ : Range n δ) :
    dualTest B (normUp n τ2 δ) d ↔ ShortDual B (normUp n τ2 δ) d := by
  have nonneg : 0 ≤ normA cA n τ2 δ := by
    rw [normA, ← ell]
    positivity
  exact dualTest_iff hd.unit (mod_cast nonneg.trans (hδ.normUp_mem hd.pos).1)

section
variable {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {τ2 δ ρ : Γ.ι → ℚ}
  {d : ∀ i, Fin (n i) → ℚ}

/-- P03 Section 5.1: the check is made without `𝒟`, in polynomial time. -/
@[poly] theorem poly_dualTest (hB : Poly Γ B) (hρ : Poly Γ ρ) (hd : Poly Γ d) :
    Poly Γ fun i => dualTest (B i) (ρ i) (d i) := by
  have hn : PolyU Γ n := hB.enum_of_matrix.un
  poly [dualTest]

private theorem poly_filter {o : ∀ i, Option (Fin (n i) → ℚ)} (hB : Poly Γ B) (hρ : Poly Γ ρ) (ho : Poly Γ o) :
    Poly Γ fun i => (o i).filter (dualTest (B i) (ρ i)) :=
  (Poly.optionCases (b := fun _ => none) (f := fun i d => bif dualTest (B i) (ρ i) d then some d else none) ho .none
    (by poly)).congr fun i => by
      cases o i <;> simp [Option.filter]

/-- P03 Section 5.1: the rational number is computed in polynomial time. -/
@[poly] theorem poly_normUp (hn : PolyU Γ n) (hτ : Poly Γ τ2) (hδ : Poly Γ δ) :
    Poly Γ fun i => normUp (n i) (τ2 i) (δ i) := by
  poly [normUp, ellUp]

end

/-! ## Repetition, and unknown advantage -/

section
variable (r : ∀ n, ℕ → (meanSig n).Query → Alg holeSig ℚ) (u : ∀ n p, Str n p → Alg holeSig (Fin n → ℚ))
  (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℚ)

/-- At most `k` runs of the algorithm of Theorem A, until an output passes the check. -/
@[expose] noncomputable def amplified (p k : ℕ) (δ : ℚ) : Alg holeSig (Option (Fin n → ℚ)) :=
  checkedRuns B k (normUp n τ2 δ) (shortDual r u hn B τ2 δ p)

/-- The value `δ = 2^(-j)` is tried. -/
@[expose] noncomputable def halved (p k j : ℕ) : Alg holeSig (Option (ℚ × (Fin n → ℚ))) :=
  (halving n j).subst (amplified r u hn B τ2 p k)

/-- The values `δ = 2^(-j)`, `j = 0, …, J`, are tried in turn. -/
@[expose] noncomputable def unknownAdv (p k J : ℕ) : Alg holeSig (Option (ℚ × (Fin n → ℚ))) :=
  (firstSome (.range (J + 1)) (halving n)).subst (amplified r u hn B τ2 p k)

theorem unknownAdv_eq (J : ℕ) :
    unknownAdv r u hn B τ2 p k J = firstSome (.range (J + 1)) (halved r u hn B τ2 p k) := subst_firstSome _

end

variable {r u} {hn : 0 < n}

/-- An output has passed the check, so it meets twice the bound of Theorem A. -/
theorem out_amplified {ans} (hd : Data B τ2) (hδ : Range n δ) (h : (amplified r u hn B τ2 p k δ).Out ans (some d)) :
    ShortDual B (2 * normA cA n τ2 δ) d := by
  obtain ⟨_, bound, runs⟩ := h
  obtain rfl := out_step.1 bound
  obtain ⟨o, -, checked⟩ := out_tries runs
  obtain ⟨-, pass⟩ := Option.filter_eq_some_iff.1 (out_step.1 checked).symm
  exact ((dualTest_normUp_iff hd hδ).1 pass).mono (hδ.normUp_mem hd.pos).2

theorem range_inv_pow (hn : 0 < n) (j : ℕ) : Range n (2⁻¹ ^ j : ℚ) :=
  ⟨hn, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem out_halved {ans j y} (hd : Data B τ2) (h : (halved r u hn B τ2 p k j).Out ans (some y)) :
    y.1 = 2⁻¹ ^ j ∧ ShortDual B (2 * normA cA n τ2 (2⁻¹ ^ j)) y.2 := by
  obtain ⟨_, value, _ | d, out, ⟨⟩⟩ := h
  obtain rfl := out_step.1 value
  exact ⟨rfl, out_amplified hd (range_inv_pow hn j) out⟩

open _root_.Classical in
/-- The law of the output after repetition. -/
theorem dist_amplified {L μ} (hd : Data B τ2) (hδ : Range n δ) (h : (shortDual r u hn B τ2 δ p).Dist L μ) :
    (amplified r u hn B τ2 p k δ).Dist L ((μ.map (·.filter fun d => ShortDual B (normUp n τ2 δ) d)).tries k) := by
  have same : dualTest B (normUp n τ2 δ) = fun d => decide (ShortDual B (normUp n τ2 δ) d) :=
    funext fun _ => Bool.eq_iff_iff.2 ((dualTest_normUp_iff hd hδ).trans decide_eq_true_iff.symm)
  exact same ▸ .step_bind (Law.tries (h.bind fun _ _ => .step _) k)

/-- The law of a round of the search for `δ`. -/
theorem dist_halved {L μ j} (h : (amplified r u hn B τ2 p k (2⁻¹ ^ j)).Dist L μ) :
    (halved r u hn B τ2 p k j).Dist L (μ.map (Option.map (2⁻¹ ^ j, ·))) := .step_bind (h.map _)

/-- The first value `2^(-j)` that is at most `δ`. -/
theorem exists_halving {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∃ j, 2⁻¹ ^ j ≤ δ ∧ δ ≤ 2 * 2⁻¹ ^ j ∧ ∀ J, 2⁻¹ ^ J ≤ δ → j ≤ J := by
  have ex : ∃ j, (2⁻¹ : ℝ) ^ j ≤ δ := (exists_pow_lt_of_lt_one h0 (by norm_num)).imp fun _ => le_of_lt
  refine ⟨Nat.find ex, Nat.find_spec ex, ?_, fun _ => Nat.find_min' ex⟩
  rcases e : Nat.find ex with _ | j
  · linarith [pow_zero (2⁻¹ : ℝ)]
  · have before : δ < 2⁻¹ ^ j := not_le.1 (Nat.find_min ex (e ▸ j.lt_succ_self))
    exact before.le.trans_eq (by ring)

/-- If `δ ≤ 2^(1-j)`, the bounds on the norm for `2^(-j')`, `j' ≤ j`, are at most twice the bound for `δ`. -/
theorem normA_pow_le {j j' : ℕ} (hδ : Range n δ) (h : (δ : ℝ) ≤ 2 * 2⁻¹ ^ j) (le : j' ≤ j) :
    normA cA n τ2 (2⁻¹ ^ j') ≤ 2 * normA cA n τ2 δ := by
  have ⟨n_pos, δ_pos, δ_le⟩ : 0 < n ∧ (0 : ℝ) < δ ∧ (δ : ℝ) ≤ 1 :=
    ⟨hδ.one_le, mod_cast hδ.pos, mod_cast hδ.le_one⟩
  have log_le : log (2 * n / (2⁻¹ ^ j' : ℚ)) ≤ 2 * log (2 * n / δ) := by logs
  logs [normA, 0 ≤ log (2 * n / (2⁻¹ ^ j' : ℚ))]

/-- The output of a round up to `j` meets the bounds for `δ`. -/
theorem meets_of_le {i j : ℕ} {y : ℚ × (Fin n → ℚ)} (hδ : Range n δ) (h : (δ : ℝ) ≤ 2 * 2⁻¹ ^ j) (early : i ≤ j)
    (round : y.1 = 2⁻¹ ^ i ∧ ShortDual B (2 * normA cA n τ2 (2⁻¹ ^ i)) y.2) :
    δ ≤ 2 * y.1 ∧ ShortDual B (4 * normA cA n τ2 δ) y.2 := by
  refine ⟨(Rat.cast_le (K := ℝ)).1 (h.trans ?_), round.2.mono ?_⟩
  · rw [round.1]
    logs
  · grw [normA_pow_le hδ h early]
    exact le_of_eq (by ring)

/-- The calls of the rounds `j = 0, …, J` are at most twice the bound for `δ = 2^(-J)`. -/
theorem sum_callsA_le (hn : 0 < n) (J : ℕ) : ((List.range (J + 1)).map fun j => callsA cA n (2⁻¹ ^ j)).sum ≤
    2 * (cA * n ^ 7 * 2 ^ J * log (2 * n * 2 ^ J) ^ 3) := by
  have one_le : (1 : ℝ) ≤ n := mod_cast hn
  have log_nonneg (j : ℕ) : 0 ≤ log (2 * n * 2 ^ j) := by logs
  have round (j : ℕ) : callsA cA n (2⁻¹ ^ j) ≤ cA * n ^ 7 * 2 ^ j * log (2 * n * 2 ^ j) ^ 3 := by
    have := log_nonneg j
    rw [callsA]
    push_cast
    rw [inv_pow, div_inv_eq_mul, div_inv_eq_mul]
    exact Nat.floor_le (by positivity)
  induction J with
  | zero =>
    have := log_nonneg 0
    simpa using (round 0).trans (le_mul_of_one_le_left (by positivity) one_le_two)
  | succ J ih =>
    have log_le : log (2 * n * 2 ^ J) ≤ log (2 * n * 2 ^ (J + 1)) := by gcongr <;> norm_num
    rw [List.range_succ, List.map_append, List.sum_append, Nat.cast_add, List.map_singleton, List.sum_singleton]
    grw [ih, round, log_le]
    exacts [le_of_eq (by ring), log_nonneg J]

section
variable [HMode] [Phase] [Among] [P02.Turns] [Alphabet] (hr : MeanQ r) (hu : SamplerQ u)
include hr hu

section
variable (hd : Data B τ2)
include hd

/-- Repetition follows the print. -/
theorem follows_amplified (hδ : Range n δ) :
    Follows (n * p) 1 (amplifiedA (normUp n τ2) B τ2 p k δ) (amplified r u hn B τ2 p k δ) := by
  have as_calls {S : Interface} (t : Alg S (Option (Fin n → ℚ))) : checkedRuns B k (normUp n τ2 δ) t =
      (checkedRuns B k (normUp n τ2 δ) (.ask (S := .fn Unit fun _ => Option (Fin n → ℚ)) ())).subst fun _ => t :=
    congrArg (Alg.bind _) (funext fun _ => by rw [subst_tries]; rfl)
  refine ((shortDual_spec hr hu).follows hd hδ).within fun serves => ?_
  rw [as_calls, as_calls (shortDual ..)]
  exact .under (ans := ⊤) (fun _ _ _ => trivial) fun _ _ => serves

/-- So does a round of the search for `δ`. -/
theorem follows_halved (j : ℕ) : Follows (n * p) 1 (halvedA (normUp n τ2) B τ2 p k j) (halved r u hn B τ2 p k j) :=
  .calling (ans := ⊤) (fun _ _ _ => trivial) <|
    .step_bind (.bind (.ask (follows_amplified hr hu hd (range_inv_pow hn j))) fun _ _ => .pure)

/-- So does the search for `δ`. -/
theorem follows_unknownAdv (J : ℕ) :
    Follows (n * p) 1 (untoldA (normUp n τ2) B τ2 p k J) (unknownAdv r u hn B τ2 p k J) :=
  .calling (ans := ⊤) (fun _ _ _ => trivial) <| .firstSome fun j _ =>
    .step_bind (.bind (.ask (follows_amplified hr hu hd (range_inv_pow hn j))) fun _ _ => .pure)

variable {β : HBox (n * p) 1} (hβ : β.Plain) (env : Among.ok β.env)
include hβ env

/-- After Theorem A: the success probability is amplified by repetition. -/
theorem amplified_prob (hδ : Range n δ) (hadv : δ ≤ advantage B p √τ2 (boxLaw p β)) :
    (amplified r u hn B τ2 p k δ).prob (holeLaws β) (fun o => ¬∃ d ∈ o, ShortDual B (2 * normA cA n τ2 δ) d) ≤
      2⁻¹ ^ k := by
  have once := ((shortDual_spec hr hu).prob (hn := hn) hd hδ hβ hadv env).trans_eq (one_div _)
  have fails : (amplified r u hn B τ2 p k δ).prob (holeLaws β) (· = none) ≤ 2⁻¹ ^ k := by
    refine prob_tries (((wp_bind ..).trans_le (prob_mono ?_)).trans once)
    rintro _ - rejected ⟨d, rfl, short⟩
    simp [(dualTest_normUp_iff hd hδ).2 (short.mono (hδ.normUp_mem hd.pos).1)] at rejected
  refine le_trans (prob_mono ?_) fails
  rintro (_ | d) out bad
  exacts [rfl, (bad ⟨d, rfl, out_amplified hd hδ out⟩).elim]

/-- If the advantage is at least `2^(-j)`, the round `j` finds a short dual vector, except with probability `2^(-k)`. -/
theorem halved_prob {j : ℕ} (hadv : 2⁻¹ ^ j ≤ advantage B p √τ2 (boxLaw p β)) :
    (halved r u hn B τ2 p k j).prob (holeLaws β)
      (fun o => ¬∃ y ∈ o, y.1 = 2⁻¹ ^ j ∧ ShortDual B (2 * normA cA n τ2 (2⁻¹ ^ j)) y.2) ≤ 2⁻¹ ^ k := by
  have cast : ((2⁻¹ ^ j : ℚ) : ℝ) = 2⁻¹ ^ j := by simp
  refine le_trans (prob_mono (t := amplified r u hn B τ2 p k (2⁻¹ ^ j)) ?_)
    (amplified_prob hr hu hd hβ env (range_inv_pow hn j) (cast ▸ hadv))
  rintro _ - bad ⟨d, rfl, short⟩
  exact bad ⟨(_, d), rfl, rfl, short⟩

/-- After Theorem A: unknown advantage. If the advantage is at least `2^(-j)`, no value after `j` is tried
and a short dual vector is found, except with probability `2^(-k)`. -/
theorem unknownAdv_prob {j J : ℕ} (le : j ≤ J) (hadv : 2⁻¹ ^ j ≤ advantage B p √τ2 (boxLaw p β)) :
    (unknownAdv r u hn B τ2 p k J).prob (holeLaws β)
      (fun o => ¬∃ x ∈ o, ∃ i ≤ j, x.1 = 2⁻¹ ^ i ∧ ShortDual B (2 * normA cA n τ2 (2⁻¹ ^ i)) x.2) ≤ 2⁻¹ ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [unknownAdv_eq, add_assoc, List.range_add, List.range_succ_eq_map, List.map_cons, add_zero]
  refine prob_firstSome_good (fun i hi _ out => ⟨i, (List.mem_range.1 hi).le, out_halved hd out⟩)
    (le_trans (prob_mono fun _ _ => mt ?_) (halved_prob hr hu hd hβ env hadv))
  exact fun ⟨y, out, round⟩ => ⟨y, out, j, le_rfl, round⟩

/-- The same in terms of a lower bound `δ ≥ 2^(-J)` for the advantage, which the algorithm is not told. -/
theorem unknownAdv_prob_of_le {J : ℕ} (hδ : Range n δ) (le : 2⁻¹ ^ J ≤ δ)
    (hadv : δ ≤ advantage B p √τ2 (boxLaw p β)) : (unknownAdv r u hn B τ2 p k J).prob (holeLaws β)
      (fun o => ¬∃ x ∈ o, δ ≤ 2 * x.1 ∧ ShortDual B (4 * normA cA n τ2 δ) x.2) ≤ 2⁻¹ ^ k := by
  obtain ⟨j, below, least, first⟩ := exists_halving (δ := δ) (mod_cast hδ.pos) (mod_cast hδ.le_one)
  have reached : j ≤ J := first J (by simpa using (Rat.cast_le (K := ℝ)).2 le)
  refine le_trans (prob_mono fun _ _ => mt ?_) (unknownAdv_prob hr hu hd hβ env reached (below.trans hadv))
  exact fun ⟨y, out, i, early, round⟩ => ⟨y, out, meets_of_le hδ least early round⟩

end

variable {Γ : Ctx} {n p k J : Γ.ι → ℕ} {hn : ∀ i, 0 < n i} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
  {τ2 δ : Γ.ι → ℚ} (hB : Poly Γ B) (hτ : Poly Γ τ2) (hp : PolyU Γ p) (hk : PolyU Γ k) (hd : ∀ i, Data (B i) (τ2 i))
include hB hτ hp hk hd

/-- Repetition: the calls and the running time, for every distinguisher. -/
theorem hfast_amplified (hδ : Poly Γ δ) (h : ∀ i, Range (n i) (δ i)) :
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => ⌈1 / δ i⌉₊) (fun i => k i * callsA cA (n i) (δ i))
      fun i => amplified r u (hn i) (B i) (τ2 i) (p i) (k i) (δ i) := by
  have dim : PolyU Γ n := hB.enum_of_matrix.un
  have dual := (shortDual_spec hr hu).fast (hn := hn) hB hτ hδ hp hd h
  let Δ := Γ.ext _ fun i => (Alg.step [5, 0, 1] (normUp (n i) (τ2 i) (δ i))).Out holeAns
  have checked := dual.weaken.bind (Γ := Δ) (N' := fun _ => 0) (c' := fun _ => 0)
    (k := fun x d => .step [5, 0, 2] (d.filter (dualTest (B x.1) x.2.1))) (by poly [poly_filter, HFast.step])
  have runs := (HFast.step [5, 0, 1] (poly_normUp dim hτ hδ)).bind (a := fun i => n i * p i) (o := fun _ => 1)
    (N' := fun i => ⌈1 / δ i⌉₊ + 0) (c' := fun i => k i * (callsA cA (n i) (δ i) + 0))
    (k := fun i ρ => tries (k i) ((shortDual r u (hn i) (B i) (τ2 i) (δ i) (p i)).bind fun d =>
      .step [5, 0, 2] (d.filter (dualTest (B i) ρ)))) (checked.tries hk.weaken)
  exact runs.mono (.const 1) (by simp) (by simp)

/-- A round of the search for `δ`: the calls and the running time, for every distinguisher. -/
theorem hfast_halved (hJ : PolyU Γ J) :
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => 2 ^ J i) (fun i => k i * callsA cA (n i) (2⁻¹ ^ J i))
      fun i => halved r u (hn i) (B i) (τ2 i) (p i) (k i) (J i) := by
  let Θ := Γ.ext _ fun i => (Alg.step [5, 0, 3] (2⁻¹ ^ J i : ℚ)).Out holeAns
  have value (y : Θ.ι) : y.2.1 = 2⁻¹ ^ J y.1 := out_step.1 y.2.2
  have unit (y : Θ.ι) : ⌈1 / y.2.1⌉₊ ≤ 2 ^ J y.1 * 1 := by
    rw [value, mul_one, Nat.ceil_le, inv_pow, one_div, inv_inv]
    exact_mod_cast le_rfl
  have round := hfast_amplified (Γ := Θ) hr hu (hn := fun y => hn y.1) (δ := fun y => y.2.1)
    hB.weaken hτ.weaken hp.weaken hk.weaken (fun y => hd y.1) .var fun y => value y ▸ range_inv_pow (hn y.1) _
  have tagged := (round.mono (c' := fun y : Θ.ι => k y.1 * callsA cA (n y.1) (2⁻¹ ^ J y.1)) (.const 1) unit
    fun y => by rw [value]).map (f := fun y o => o.map (y.2.1, ·)) (by poly)
  have marked := (HFast.step (Γ := Γ) [5, 0, 3] (by poly)).bind (a := fun i => n i * p i) (o := fun _ => 1)
    (N' := fun i => 2 ^ J i) (c' := fun i => k i * callsA cA (n i) (2⁻¹ ^ J i)) (k := fun i δ =>
      (amplified r u (hn i) (B i) (τ2 i) (p i) (k i) δ).bind fun o => Alg.pure (o.map (δ, ·))) tagged
  exact marked.mono (.const 1) (by simp) (by simp)

/-- Unknown advantage: the calls and the running time, for every distinguisher; see `sum_callsA_le`. -/
theorem hfast_unknownAdv (hJ : PolyU Γ J) :
    HFast Γ (fun i => n i * p i) (fun _ => 1) (fun i => 2 ^ J i)
      (fun i => k i * ((List.range (J i + 1)).map fun j => callsA cA (n i) (2⁻¹ ^ j)).sum)
      fun i => unknownAdv r u (hn i) (B i) (τ2 i) (p i) (k i) (J i) := by
  have rounds : Poly Γ fun i => List.range (J i + 1) := by poly
  let Δ := Γ.ext (fun _ => ℕ) fun i j => j ∈ List.range (J i + 1)
  have le (x : Δ.ι) : x.2.1 ≤ J x.1 := Nat.le_of_lt_succ (List.mem_range.1 x.2.2)
  have round := hfast_halved (Γ := Δ) hr hu (hn := fun x => hn x.1) (J := fun x => x.2.1) hB.weaken hτ.weaken hp.weaken
    hk.weaken (fun x => hd x.1) (by poly)
  have all := HFast.firstSome (a := fun i => n i * p i) (o := fun _ => 1) (N := fun i => 2 ^ J i)
    (c := fun i j => k i * callsA cA (n i) (2⁻¹ ^ j)) (f := fun i => halved r u (hn i) (B i) (τ2 i) (p i) (k i)) rounds
    (round.mono (.const 1) (fun x => by simpa using Nat.pow_le_pow_right two_pos (le x)) fun _ => le_rfl)
  simp only [List.sum_map_mul_left] at all
  exact all.congr fun _ => (unknownAdv_eq ..).symm

end

/-! ## On the trusted machine -/

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G]

/-- Errors in the gates add at most `2^(-k)` to the probability of failure. -/
private theorem le_pr_of_near {S : Interface} {L : Laws S} {b : ℕ} {α : Type} {t : Alg S α} {μ μ' : PMF α}
    {P : α → Prop} (law : t.Dist L μ) (near : μ'.totalVariation μ ≤ 2⁻¹ ^ (b + 7)) (le : k ≤ b)
    (fails : t.prob L (¬P ·) ≤ 2⁻¹ ^ k) :
    1 - 2 * 2⁻¹ ^ k ≤ μ'.prob {a | P a} := by
  have exact := law.le_pr_of_prob fails
  have errors : (2⁻¹ : ℝ) ^ (b + 7) ≤ 2⁻¹ ^ k := half_pow_le (by omega)
  have close := μ.pr_le_add_tv μ' {a | P a}
  rw [PMF.tv_comm] at near
  linarith

variable [Enc G] [Gates.Turned G]

private theorem le_length_bitsOf {X : Type} [Enc X] (x : X) (k : ℕ) : k ≤ (bitsOf (x, unary k)).length := by
  have short : k < leafCount (unary k) := (length_unary k).ge.trans_lt (length_lt_leafCount _)
  exact le_trans (by size) (leafCount_le_length_bitsOf _)

/-- The input of the amplified algorithm: the input of Theorem A without `𝒟`, and the number of runs. -/
private abbrev repeatedInput (z : Instance G × ℕ) := (z.1.data, unary z.2)

omit [Gates.Lawful G] [Enc G] [Gates.Turned G] in
/-- Amplification: the calls, the running time, the printed text and the success probability. -/
private theorem exists_fast_amplified [HMode] [Phase] [Among] [P02.Turns] [P02.Turns.Built] [Alphabet] [Alphabet.Built]
    [Fact HMode.allow] : ∃ t,
    HFast (told 0 (repeatedInput (G := G))) (fun z => z.1.n * z.1.p) (fun _ => 1) (fun z => ⌈1 / z.1.δ⌉₊)
      (fun z => z.2 * callsA cA z.1.n z.1.δ) t ∧ ∀ z : Instance G × ℕ,
    Follows (z.1.n * z.1.p) 1 (amplifiedA (normUp z.1.n z.1.τ2) z.1.B z.1.τ2 z.1.p z.2 z.1.δ) (t z) ∧
      ∀ β : HBox (z.1.n * z.1.p) 1, β.Plain → Among.ok β.env → z.1.acc = boxLaw z.1.p β →
        ∀ μ μ' : PMF _, (t z).Dist (holeLaws β) μ → μ'.totalVariation μ ≤ 2⁻¹ ^ (bitSize (repeatedInput z) + 7) →
          z.1.δ ≤ advantage z.1.B z.1.p √z.1.τ2 z.1.acc →
            1 - 2 * 2⁻¹ ^ z.2 ≤ μ'.prob {o | ∃ d ∈ o, ShortDual z.1.B (2 * normA cA z.1.n z.1.τ2 z.1.δ) d} := by
  obtain ⟨r, hr⟩ := exists_meanQ
  obtain ⟨u, hu⟩ := exists_samplerQ
  have given : Poly (told 0 (repeatedInput (G := G)))
    fun z => (UnaryNumber.mk 0, (z.1.B, z.1.τ2, z.1.δ, unary z.1.p), unary z.2) := .given
  have input := given.snd.fst
  have fast := hfast_amplified hr hu (hn := fun z : Instance G × ℕ => z.1.one_le) input.fst input.snd.fst
    (.of_unary input.snd.snd.snd) (.of_unary given.snd.snd) (·.1.isData) input.snd.snd.fst (·.1.range)
  refine ⟨_, fast, fun ⟨I, k⟩ =>
    ⟨follows_amplified hr hu I.isData I.range, fun β plain env acc _ _ law near hadv => ?_⟩⟩
  exact le_pr_of_near law near (le_length_bitsOf ..) (amplified_prob hr hu I.isData plain env I.range (acc ▸ hadv))

variable (G)

/-- No assumption. After Theorem A: amplification. -/
theorem exists_amplified :
    ∃ᵈ (s : Made) (l : ℕ) (w : BinaryTree × ℕ × ℕ) (r : Play.Herald × ℕ) (s' : Expand.Linear) (e : ℕ),
    Amplified G s.oalg (Expand.unroller l w s.oalg r) (Expand.machine l w s.oalg s') cA e := by
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  let alphabet := Alphabet.of G
  have built := built_of_worded worded
  have spelt := Alphabet.built_over G .all id
  have allowed : Fact HMode.allow := ⟨trivial⟩
  have given : Poly (told 0 (repeatedInput (G := G)))
    fun z => (UnaryNumber.mk 0, (z.1.B, z.1.τ2, z.1.δ, unary z.1.p), unary z.2) := .given
  obtain ⟨t, fast, spec⟩ := exists_fast_amplified (G := G)
  obtain ⟨s, l, w, r, s', e, Z, width, closed⟩ := exists_linearFor (I := Prod.fst) fast
    (fun z => Nat.ceil_pos.2 (one_div_pos.2 z.1.δ_pos)) (by poly)
  refine ⟨s, l, w, r, s', e, l, Z, width, inferInstance, inferInstance, P02.Prep.series, τ, inferInstance, normUp,
    brackets_normUp, fun I k => ?_⟩
  obtain ⟨⟨μ, β, ⟨plain, env, acc, law⟩, coherent, written, machine⟩, follows⟩ := closed (I, k)
  have near μ' := (spec (I, k)).2 β plain env acc μ μ' law
  exact ⟨μ, near μ ((PMF.tv_self _).le.trans (by positivity)), coherent, written, machine.mono le_rfl near,
    follows _ (spec (I, k)).1⟩

end

/-! ## The text after Theorem A: the search for `δ` -/

/-- What the executions of `t` spend, the program that hands over the templates for its jobs spends. -/
private theorem spendsBy_trusted {G α β : Type} [Gates G] [Enc G] [Spelling G] [Enc α] [Enc β] [Enc.Injective β]
    {P : PolyOracleProgram} {u : ℕ} {x : α} {bd} {t : Alg holeSig (Option β)}
    (executes : P.Executes u x bd (t.subst (Hole.trusted · G))) (halts : P.Halts u x) {p : Template G → ℕ} {Q : β → ℕ}
      (paid : ∀ Js y, t.Shown (.queries holeAns) Js (some (some y)) →
        (Js.map fun J : HJob => p (J.template G)).sum ≤ Q y)
    (L : OracleClass _ fun _ => List Bool) : SpendsBy P u x L p Q := fun _ _ given K _ => by
  refine Tape.prob_eq_one_of_imp (PolyOracleProgram.Executes.jointly executes halts
    (E := fun o l => ∀ y ∈ o, (l.map p).sum ≤ Q y) (fun qs o run => ?_) given K) ?_
  · obtain ⟨Js, jobs, rfl⟩ := Shown.queries (ans := holeAns) (t := t)
      (D := (Display.queries ⊤).withCalls fun J => (Hole.trusted J G).Shown (.queries ⊤))
      (R := fun qs Js => qs = (Js.map fun J : HJob => J.template G).map Sum.inr)
      (fun J _ _ call => sure_trusted J _ (Shown.out Display.answers_queries call)) rfl
      (by rintro _ _ _ _ rfl rfl; simp) (fun _ _ _ call => Lists.first .ask (fun _ => .pure) _ _ call)
      (fun _ _ => id) (shown_subst ▸ run)
    exact fun y e => by simpa [List.sum_reverse, Function.comp_def, List.filterMap_map] using paid Js y (e ▸ jobs)
  · rintro r ⟨_ | y, out, l, asked, cheap⟩ y' spelt
    exacts [(spelt.ne_zero out).elim, ⟨l, asked, spelt.unique out ▸ cheap y rfl⟩]

variable {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G]

/-- CLOSING for rounds `j = 0, 1, …`, the round `j` having `2 ^ j` steps: the circuits are generated by a program that
is given `j`, and applied in turn to the qubits of the machine, in time linear in the size of the given circuit. -/
theorem exists_inTurn [Letters G] [Gates.Equipped G] {ι : Type} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {C : ι → Common.QuantumCircuit G} {c : ι × ℕ → ℕ}
    {t : ∀ p : ι × ℕ, Alg holeSig (Option (γ p.1))}
    (h : HFast (told 0 fun p : ι × ℕ => (x p.1, unary p.2)) (mode := HMode.all.gates G) (ph := .none)
      (fun p => (C p.1).inputQubits) (fun p => (C p.1).outputQubits) (fun p => 2 ^ p.2) c t)
      (wf : ∀ i, (C i).WellFormed) :
    ∃ᵈ (s : Made) (e : ℕ) (g : Ticker) (l : ℕ) (w : BinaryTree × ℕ × ℕ) (s' : Expand.Linear), ∃ Z, ∀ i,
      (∀ j, s.oalg.Coherent (γ := γ i) 0 (x i, unary j) (C i) (c (i, j))
          (2 ^ j * (bitSize (x i, unary j) + 2) ^ e) ⊤ G ∧
        ∀ A, @Follows _ (C i).inputQubits (C i).outputQubits (HMode.all.gates G) .none A (t (i, j))
          (.only (Letters.env G)) → s.oalg.Follows (C i) 0 (x i, unary j) A G) ∧
      (Expand.sweeper l w (s.oalg.paired g) s').AppliesInTurn (γ i) l Z s.oalg (x i) (C i) (fun j => c (i, j))
        (fun j => 2⁻¹ ^ (bitSize (x i) + j)) ∧
      ∀ (good : γ i → Prop) k J N u, 2 ^ J ≤ 2 * N → J ≤ u → (∀ j < J, ∀ y, (t (i, j)).Out holeAns (some y) → good y) →
        ((t (i, J)).prob (holeLaws ((C i).box (wf i) (C i).blank (Letters.env G))) fun o => ¬∃ y ∈ o, good y) ≤
          2⁻¹ ^ k →
        (Expand.sweeper l w (s.oalg.paired g) s').FindsIn l (x i) (C i) N u good
          (1 - (2⁻¹ ^ k + 2⁻¹ ^ bitSize (x i))) := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  obtain ⟨s, e, called, carried, -⟩ := exists_exactly (C := fun p : ι × ℕ => C p.1) h fun p => wf p.1
  obtain ⟨l, narrow⟩ := Expand.exists_narrow (G := G)
  obtain ⟨g, pairs⟩ := exists_pairer (x := x)
  obtain ⟨w, ample⟩ := Expand.exists_ample narrow s.oalg.widthExponent (s.oalg.paired g).timeExponent
  obtain ⟨d, steady⟩ := exists_steady_rounds h wf
  obtain ⟨s', Z, sweeps⟩ := Expand.exists_sweeps (γ := γ) (ξ := x) narrow s.oalg ample pairs d
  refine ⟨s, e, g, l, w, s', Z, fun i => ?_⟩
  choose μ law coherent using fun j => (called (i, j)).1
  obtain ⟨applies, finds⟩ := sweeps i (C i) (fun j => c (i, j)) μ (wf i) fun j =>
    steady _ i j _ (carried (i, j)).1 (law j)
  refine ⟨fun j => ⟨(coherent j).mono le_rfl le_rfl fun _ _ => trivial, (called (i, j)).2⟩,
    applies, fun good k J N u last later sure fails =>
      finds good _ J N u last later (fun j hj => ⟨_, (carried (i, j)).1.executes, fun W l y shown => ?_⟩) ?_⟩
  · exact sure j hj y ((out_subst.1 (shown.out (ans := ⊤) fun _ _ _ _ => trivial)).mono fun J _ => sure_trusted J _)
  · have exact := (law J).le_pr_of_prob fails
    have errors : (2⁻¹ : ℝ) ^ (bitSize (x i) + J + 7) ≤ 2⁻¹ ^ bitSize (x i) := half_pow_le (by omega)
    linarith

variable (G)

/-- No assumption. After Theorem A: unknown advantage, without a bound for the search. -/
theorem exists_searches [Gates.Turned G] :
    ∃ᵈ (s : Made) (e : ℕ) (g : Ticker) (l : ℕ) (w : BinaryTree × ℕ × ℕ) (s' : Expand.Linear),
    Searches G s.oalg (Expand.sweeper l w (s.oalg.paired g) s') cA e := by
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have built := built_of_worded worded
  have allowed : Fact HMode.allow := ⟨trivial⟩
  let letters := Alphabet.of G
  have written := Alphabet.built_over G .all id
  obtain ⟨r, hr⟩ := exists_meanQ
  obtain ⟨u, hu⟩ := exists_samplerQ
  have both := (poly_told (u := 0) (x := fun z : (Instance G × ℕ) × ℕ =>
    (((z.1.1.B, z.1.1.τ2), unary z.1.1.p, unary z.1.2), unary z.2))).2
  have given := both.fst
  have fast := hfast_halved hr hu (hn := fun z : (Instance G × ℕ) × ℕ => z.1.1.one_le) given.fst.fst
    given.fst.snd (.of_unary given.snd.fst) (.of_unary given.snd.snd) (·.1.1.isData) (.of_unary both.snd)
  have plugged :
      HFast _ (fun z : (Instance G × ℕ) × ℕ => z.1.1.D.inputQubits)
        (fun z : (Instance G × ℕ) × ℕ => z.1.1.D.outputQubits)
      _ _ _ :=
    ⟨fast.brisk, fun z => z.1.1.test.ins ▸ z.1.1.test.out ▸ fast.wf z, fast.calls, fast.cost⟩
  obtain ⟨s, e, g, l, w, s', Z, H⟩ := exists_inTurn
    (x := fun z : Instance G × ℕ => ((z.1.B, z.1.τ2), unary z.1.p, unary z.2))
    (γ := fun z : Instance G × ℕ => ℚ × (Fin z.1.n → ℚ)) (C := fun z => z.1.D) plugged fun z => z.1.test.wf
  refine ⟨s, e, g, l, w, s', l, Z, inferInstance, inferInstance, P02.Prep.series, τ, inferInstance, normUp,
    brackets_normUp, fun I k => ?_⟩
  obtain ⟨rounds, applies, finds⟩ := H (I, k)
  refine ⟨fun j => ⟨(rounds j).1, (rounds j).2 _ (I.test.ins ▸ I.test.out ▸ follows_halved hr hu I.isData j)⟩, applies,
    fun hadv => ?_⟩
  have pos : (0 : ℝ) < I.δ := mod_cast I.δ_pos
  obtain ⟨J, below, least, -⟩ := exists_halving pos (mod_cast I.δ_le)
  have time : 2 ^ J ≤ 2 * ⌈1 / I.δ⌉₊ := by logs
  have digits : J ≤ ⌈1 / I.δ⌉₊.size := by
    obtain _ | J := J
    exacts [Nat.zero_le _, Nat.lt_size.2 (by omega)]
  obtain ⟨β, plain, env, law, same, -⟩ := I.exists_box (Letters.env G)
  refine finds _ k J _ _ time digits (fun j hj _ out => meets_of_le I.range least hj.le (out_halved I.isData out))
    (le_trans (prob_mono fun _ _ => mt ?_) (same ▸ halved_prob hr hu I.isData plain env (below.trans (law ▸ hadv))))
  exact fun ⟨y, out, round⟩ => ⟨y, out, meets_of_le I.range least le_rfl round⟩

private theorem sum_two_pow_le (j X : ℕ) : ((List.range (j + 1)).map (2 ^ · * X)).sum ≤ 2 * (2 ^ j * X) := by
  induction j with
  | zero => simp [two_mul]
  | succ j ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, pow_succ',
      mul_assoc]
    omega

/-- A search that stops at the value `2^(-j)` has paid for the rounds `0, …, j`. -/
private theorem sum_le_of_stops {r u} {n p k J : ℕ} {hn : 0 < n} {B τ2} (hd : Data B τ2) {w : HJob → ℕ} {T : ℕ → ℕ}
    {Js y} (each : ∀ j ≤ J, (halved r u hn B τ2 p k j).total holeAns w ≤ T j)
    (run : (unknownAdv r u hn B τ2 p k J).Shown (.queries holeAns) Js (some (some y))) :
    ∃ j, y.1 = 2⁻¹ ^ j ∧ (Js.map w).sum ≤ ((List.range (j + 1)).map T).sum := by
  obtain ⟨j, early, out, paid⟩ :=
    Shown.sum_le_firstSome (fun j hj => each j (Nat.le_of_lt_succ (List.mem_range.1 hj))) (unknownAdv_eq .. ▸ run)
  rw [List.take_range, min_eq_left (by simpa using early)] at paid
  exact ⟨j, by simpa using (out_halved hd out).1, paid⟩

private theorem six_mul_pow_le (s e e' : ℕ) : 6 * (s + 2) ^ e' ≤ (s + 2) ^ (e + e' + 3) :=
  calc _ ≤ 2 ^ 3 * (s + 2) ^ e' := by gcongr; norm_num
    _ ≤ (s + 2) ^ 3 * (s + 2) ^ e' := by gcongr; omega
    _ = (s + 2) ^ (e' + 3) := by ring
    _ ≤ _ := by gcongr; omega

/-- No assumption. After Theorem A: unknown advantage, with circuits over `G`. -/
theorem exists_searchesUpTo [Gates.Turned G] : ∃ᵈ (s : Made) (e : ℕ), SearchesUpTo G s.oalg cA e := by
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have built := built_of_worded worded
  have allowed : Fact HMode.allow := ⟨trivial⟩
  let letters := Alphabet.of G
  have written := Alphabet.built_over G .all id
  obtain ⟨r, hr⟩ := exists_meanQ
  obtain ⟨u, hu⟩ := exists_samplerQ
  have given := (poly_told (u := 0) (x := fun z : Instance G × ℕ × ℕ =>
    ((z.1.B, z.1.τ2), unary z.1.p, unary z.2.1, unary z.2.2))).2
  have fast := hfast_unknownAdv hr hu (hn := fun z : Instance G × ℕ × ℕ => z.1.one_le) given.fst.fst given.fst.snd
    (.of_unary given.snd.fst) (.of_unary given.snd.snd.fst) (·.1.isData) (.of_unary given.snd.snd.snd)
  have round := hfast_halved hr hu (hn := fun z : Instance G × ℕ × ℕ => z.1.one_le) given.fst.fst given.fst.snd
    (.of_unary given.snd.fst) (.of_unary given.snd.snd.fst) (·.1.isData) (.of_unary given.snd.snd.snd)
  obtain ⟨s, e, H⟩ := fast.exists_generates G (E := Letters.env G)
  obtain ⟨e', cost⟩ := round.exists_cost_le
  refine ⟨s, e + e' + 3, inferInstance, inferInstance, P02.Prep.series, τ, inferInstance, normUp, brackets_normUp,
    fun I k J => ?_⟩
  intro x _ calls size
  have coherent := (H (I, k, J)).2 I.D I.test.wf I.test.ins.symm I.test.out.symm
  have halts := (coherent ⊤ fun _ _ => trivial).runs.halts
  have long : leafCount x ≤ bitSize x := leafCount_le_length_bitsOf x
  have called j : k * ((List.range (j + 1)).map fun i => callsA cA I.n (2⁻¹ ^ i)).sum ≤ calls (2⁻¹ ^ j) := by
    refine Nat.mul_le_mul_left _ (Nat.le_floor ?_)
    simpa [mul_assoc, div_eq_mul_inv] using sum_callsA_le I.one_le j
  have unit j : size (2⁻¹ ^ j) = 2 ^ j * (bitSize x + 2) ^ (e + e' + 3) := by
    rw [← Nat.ceil_natCast (R := ℚ) (2 ^ j)]
    simp [size]
  refine ⟨(coherent _ fun μ below le hadv => ?_).mono (called J) ?_ fun _ => id, ?_,
    spendsBy_trusted (H (I, k, J)).1 halts (fun Js y run => ?_) _,
    spendsBy_trusted (H (I, k, J)).1 halts (fun Js y run => ?_) _⟩
  · obtain ⟨β, plain, env, law, same, -⟩ := I.exists_box (Letters.env G)
    have fails := unknownAdv_prob_of_le (hn := I.one_le) (k := k) hr hu I.isData plain env I.range le (law ▸ hadv)
    refine (same ▸ below).le_pr (sub_le_self _ (by positivity)) (fails.trans_eq ?_)
    rw [sub_sub_cancel, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · rw [unit]
    calc _ ≤ 2 ^ J * (bitSize x + 2) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa using long) _)
      _ ≤ _ := by gcongr; omega
  · have follows : Follows I.D.inputQubits I.D.outputQubits _ (unknownAdv r u I.one_le I.B I.τ2 I.p k J) :=
      I.test.ins ▸ I.test.out ▸ follows_unknownAdv hr hu I.isData J
    obtain ⟨script, out, printed, shown⟩ := follows.templates G I.test.wf rfl
    exact ⟨script, printed, out, fun κ input given => ((H (I, k, J)).1 κ input given).mono
      fun l y _ run result => ⟨y, Behavior.to_loose (shown _ _ _ run), result⟩⟩
  · obtain ⟨j, value, paid⟩ := sum_le_of_stops I.isData (fun j _ => round.calls (I, k, j)) run
    simp only [HJob.calls_template, value]
    exact (paid.trans_eq (List.sum_map_mul_left ..)).trans (called j)
  · have each j (hj : j ≤ J) :
        (halved r u I.one_le I.B I.τ2 I.p k j).total holeAns HJob.cost ≤ (2 ^ j * (bitSize x + 2) ^ e' : ℕ) := by
      have shorter : leafCount (unary j) ≤ leafCount (unary J) := by simpa [leafCount, enc_unary]
      have input_le : leafCount ((I.B, I.τ2), unary I.p, unary k, unary j) ≤ leafCount x :=
        Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left shorter _) _) _
      refine (le_mul_of_one_le_left' (by norm_num)).trans ((cost (I, k, j)).trans (Nat.cast_le.2 ?_))
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (input_le.trans long) 2) _)
    obtain ⟨j, value, paid⟩ := sum_le_of_stops I.isData each run
    rw [value, unit]
    calc (Js.map fun J : HJob => (J.template G).size).sum ≤ 3 * (Js.map HJob.cost).sum :=
          (List.sum_le_sum fun _ _ => HJob.size_template_le).trans_eq (List.sum_map_mul_left ..)
      _ ≤ 3 * (2 * (2 ^ j * (bitSize x + 2) ^ e')) := Nat.mul_le_mul_left _ (paid.trans (sum_two_pow_le ..))
      _ = 2 ^ j * (6 * (bitSize x + 2) ^ e') := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (six_mul_pow_le ..)

end QL.P03
