/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Text.Assumed
public import QL.P01.Claims.Programs.Performed
public import QL.P01.Zero.Total.Mean
import QL.P01.Zero.Total.Time
import QL.Close.Short.ToPoly
import QL.Given.Interp.Proc
import QL.Text.Alg.Runs.History
import QL.Num.Logs.Basic

/-! # Corollary 9.9 by the first paragraph of its proof -/

public section

namespace QL.ModuleLattices

open Alg Crypto Sampler
open scoped ENNReal

/-! ## The bound for the expected total number of steps -/

section Numbers

open Real

/-- PAPER. Proof of Corollary 9.9: `T(m_*, (m_* β)^c) ≤ 2^(C' log² m_*) β^C''`, with the constants
`C' = 17 + 2 c C_T / C` and `C'' = c C_T`. -/
theorem time_call_le (C CT c β : ℕ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    IntLat.TT CT (samplingRank C n k) ((samplingRank C n k * β) ^ c) ≤
      2 ^ ((17 + 2 * (c * CT) / C) * log (samplingRank C n k) ^ 2) * (β : ℝ) ^ (c * CT) := by
  rw [IntLat.TT, Nat.cast_pow, ← pow_mul, Nat.cast_mul, mul_pow, ← mul_assoc, add_mul, rpow_add two_pos]
  obtain rfl | pos := C.eq_zero_or_pos
  · simp [samplingRank]
  have large : C * (2 * log 2) ≤ log (samplingRank C n k) := by
    have rank : (1 : ℝ) ≤ k := mod_cast hk
    have degree : 1 * log 2 ≤ k ^ 2 * log (2 * n) :=
      mul_le_mul (one_le_pow₀ rank) (log_two_le_log_two_mul hn) (log_nonneg one_le_two) (by positivity)
    have fourth : 1 * log 2 ≤ k ^ 4 * log 2 := by gcongr; exact one_le_pow₀ rank
    rw [log_mStar hn]
    gcongr
    linarith
  have positive : 0 < samplingRank C n k := mStar_pos hn
  generalize samplingRank C n k = m at large positive
  have constant : (1 : ℝ) ≤ C := mod_cast pos
  have four_le : 4 ≤ m := by
    have : log 4 ≤ log m := le_trans (by logs) ((le_mul_of_one_le_left (by positivity) constant).trans large)
    exact_mod_cast (log_le_log_iff four_pos (mod_cast positive)).1 this
  have lg_four : logb 2 (4 * m) ≤ m := by logs
  have lg_lg : logb 2 (logb 2 (4 * m)) ≤ logb 2 m := logb_le_logb_of_le one_lt_two (by logs) lg_four
  have base : (m : ℝ) = 2 ^ logb 2 m := (rpow_logb two_pos (by norm_num) (mod_cast positive)).symm
  have lg : logb 2 m ≤ 1.45 * log m := by logs
  have nonneg : 0 ≤ logb 2 m := by logs
  have first : (m : ℝ) ^ (4 * logb 2 m + 4 * logb 2 (logb 2 (4 * m))) ≤ 2 ^ (17 * log m ^ 2) :=
    calc _ ≤ (m : ℝ) ^ (8 * logb 2 m) := rpow_le_rpow_of_exponent_le (mod_cast positive) (by linarith)
      _ = 2 ^ (8 * logb 2 m ^ 2) := by
        nth_rw 1 [base]
        rw [← rpow_mul zero_le_two]
        congr 1
        ring
      _ ≤ _ := rpow_le_rpow_of_exponent_le one_le_two (by nlinarith [pow_le_pow_left₀ nonneg lg 2])
  have second : (m : ℝ) ^ (c * CT) ≤ 2 ^ (2 * (c * CT) / C * log m ^ 2) := by
    have ratio : logb 2 m ≤ 2 / C * log m ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [log_two_gt_d9, log_natCast_nonneg m, mul_le_mul_of_nonneg_left large (log_natCast_nonneg m)]
    nth_rw 1 [base]
    rw [← rpow_natCast, ← rpow_mul zero_le_two]
    refine rpow_le_rpow_of_exponent_le one_le_two ?_
    calc _ ≤ 2 / C * log m ^ 2 * (c * CT : ℕ) := by gcongr
      _ = _ := by push_cast; ring
  gcongr

variable {Γ : Ctx} {n k : Γ.ι → ℕ} (C : ℕ) (hn : ∀ i, ∃ a, n i = 2 ^ a) (hk : ∀ i, 1 ≤ k i)
  (hb : PBd Γ fun i => budget (n i) (k i))

/-- `lg m_* = C y` and `lg (budget n k) = y²`. -/
private theorem exists_exponent {n k : ℕ} (hn : ∃ a, n = 2 ^ a) (hk : 1 ≤ k) :
    ∃ y, 1 ≤ y ∧ samplingRank C n k = 2 ^ (C * y) ∧ budget n k = 2 ^ y ^ 2 := by
  obtain ⟨a, rfl⟩ := hn
  exact ⟨_, le_add_left (Nat.pow_pos hk), mStar_two_pow .., by rw [budget, Nat.log2_two_pow]⟩

include hn hk hb

private theorem pbd_mStar : PBd Γ fun i => samplingRank C (n i) (k i) := (hb.pow C).of_le fun i => by
  obtain ⟨y, pos, star, bound⟩ := exists_exponent C (hn i) (hk i)
  rw [star, bound, ← pow_mul, mul_comm C]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right C (Nat.le_self_pow two_ne_zero y))

/-- The number `units m_*`, a power of which bounds the length of the output of `𝒜₀`, is polynomial in `budget n k`. -/
private theorem pbd_units_mStar : PBd Γ fun i => units (samplingRank C (n i) (k i)) :=
  (hb.pow (11 * C ^ 2 + 32806)).of_le fun i => by
    obtain ⟨y, pos, -, bound⟩ := exists_exponent C (hn i) (hk i)
    have degree : 1 ≤ n i := (hn i).elim fun _ power => power ▸ Nat.one_le_two_pow
    have two_le : 2 ≤ budget (n i) (k i) := bound ▸ Nat.le_self_pow (by positivity) 2
    have square := le_budget_pow (C := C) (C' := 10) (c := 11 * C ^ 2) (k := k i) degree (by norm_num)
      (le_of_eq (by push_cast; ring))
    have printed := units_le_rpow (samplingRank C (n i) (k i))
    rw [rpow_add two_pos, rpow_ofNat] at printed
    rw [pow_add, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow _ 32806]
    exact printed.trans (mul_le_mul square (pow_le_pow_left₀ zero_le_two (mod_cast two_le) _) (by positivity)
      (by positivity))

omit hn hk hb in
/-- The bound `T(m_*, (m_* β)^c)` for the steps of a call, in powers of `budget n k` and `β`. -/
private theorem ceil_time_le (CT c β : ℕ) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ⌈IntLat.TT CT (samplingRank C n k) ((samplingRank C n k * β) ^ c)⌉₊ ≤
      budget n k ^ (19 * C ^ 2 + 3 * C * (c * CT)) * β ^ (c * CT) := by
  have exponent : 1.1 * C ^ 2 * (17 + 2 * (c * CT) / C : ℝ) ≤ (19 * C ^ 2 + 3 * C * (c * CT) : ℕ) := by
    obtain rfl | pos := C.eq_zero_or_pos
    · simp
    push_cast
    field_simp
    nlinarith [show (0 : ℝ) ≤ c * CT by positivity, show (0 : ℝ) ≤ C by positivity]
  rw [Nat.ceil_le, Nat.cast_mul, Nat.cast_pow β]
  exact (time_call_le C CT c β hn hk).trans
    (mul_le_mul_of_nonneg_right (le_budget_pow hn (by positivity) exponent) (by positivity))

omit hn hk hb in
/-- The factor `2^(C log² 2n)` of Theorem A (c) is at most a power of `budget n k`, as `log 2n ≤ log m_*`. -/
private theorem two_rpow_le_budget {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (2 : ℝ) ^ (C * log (2 * n) ^ 2) ≤ (budget n k ^ (16 * C) : ℕ) := by
  refine le_trans ?_ (le_budget_pow (C := 2) (k := k) hn C.cast_nonneg
    (by push_cast; linarith [C.cast_nonneg (α := ℝ)]))
  have degree := (le_log_mStar hn hk le_rfl).1
  have pos : 0 ≤ log (2 * n) := (log_nonneg one_le_two).trans (log_two_le_log_two_mul hn)
  gcongr
  exact one_le_two

end Numbers

/-- The number of words of the lattice. -/
private abbrev wordsIn (Λ : ModuleLattice) : ℕ := (wordsOf Λ.data).length

/-- The bound `(m_* β)^C` for the bit lengths of the sampling instances. -/
private abbrev callBits (C : ℕ) (Λ : ModuleLattice) : ℕ := (samplingRank C Λ.n Λ.k * (64 * wordsIn Λ)) ^ C

/-- A bound for the steps `2^(C log² 2n) (m_* β)^C` of Find (Theorem A (c)). -/
private abbrev findSteps (C : ℕ) (Λ : ModuleLattice) : ℕ := budget Λ.n Λ.k ^ (16 * C) * callBits C Λ

private theorem one_le_wordsIn (Λ : ModuleLattice) : 1 ≤ wordsIn Λ := (gives_wordsOf Λ.data).begins.pos

private theorem bitSize_le_wordsIn (Λ : ModuleLattice) : bitSize Λ.data ≤ 64 * wordsIn Λ :=
  (gives_wordsOf Λ.data).2.length_le.trans_eq List.length_ofFn

/-- The number `2^(C log² m_*) β^C` with the exponents `c` bounds the steps of Find times the steps `T(m_*, (m_* β)^C)`
of a call, and the length of the canonical filtration with a certificate. -/
private structure Bounds (e₀ : ℕ × ℕ) (C₀ C₁ C : ℕ) (c : ℕ × ℕ) (Λ : ModuleLattice) : Prop where
  total : (2 * needBound e₀ C₁ (samplingRank C Λ.n Λ.k) (callBits C Λ) + 3) * findSteps C Λ ≤
    budgetTime c Λ.n Λ.k (wordsIn Λ)
  call : needBound e₀ C₁ (samplingRank C Λ.n Λ.k) (callBits C Λ) ≤ budgetTime c Λ.n Λ.k (wordsIn Λ)
  output : ∀ π : List Bool, π.length ≤ (2 * Λ.k * Λ.n) ^ (C₀ * Λ.k ^ 2) * bitSize Λ.data ^ C₀ →
    bitSize (Λ.plain (filtrationOf Λ.G, π)) < budgetTime c Λ.n Λ.k (wordsIn Λ)

private theorem exists_bounds (e₀ : ℕ × ℕ) (C₀ C₁ C : ℕ) : ∃ᵈ c : ℕ × ℕ, ∀ Λ, Bounds e₀ C₀ C₁ C c Λ := by
  let Γ : Ctx := .two ModuleLattice (enc ·.data) (fun Λ => budget Λ.n Λ.k) wordsIn
  have bits : PBd Γ fun Λ => 64 * wordsIn Λ := (PBd.const 64).mul .two_of_two
  have star (C) := pbd_mStar (Γ := Γ) C (·.pow_two) (·.one_le) .one_of_two
  have posed : PBd Γ (callBits C) := ((star C).mul bits).pow C
  have call : PBd Γ fun Λ => needBound e₀ C₁ (samplingRank C Λ.n Λ.k) (callBits C Λ) :=
    have written Λ : (8 * callBits C Λ) ^ 3 ≤ (samplingRank C Λ.n Λ.k * (64 * wordsIn Λ)) ^ (3 * C + 2) := by
      have large : 64 ≤ samplingRank C Λ.n Λ.k * (64 * wordsIn Λ) :=
        (Nat.le_mul_of_pos_right 64 (one_le_wordsIn Λ)).trans (Nat.le_mul_of_pos_left _ (mStar_pos Λ.one_le_n))
      rw [mul_pow, ← pow_mul, mul_comm C, pow_add, mul_comm]
      exact Nat.mul_le_mul_left _ (le_trans (by norm_num) (Nat.pow_le_pow_left large 2))
    have time := ((PBd.one_of_two.pow _).mul (bits.pow _)).of_le fun Λ =>
      (Nat.ceil_mono (IntLat.TT_mono C₁ le_rfl (written Λ))).trans (ceil_time_le C C₁ _ _ Λ.one_le_n Λ.one_le)
    have stored := (((PBd.const 8).mul posed).pow (3 * e₀.2)).mul
      ((pbd_units_mStar (Γ := Γ) C (·.pow_two) (·.one_le) .one_of_two).pow e₀.1)
    (time.max stored).add (.const 1)
  have find : PBd Γ (findSteps C) := (PBd.one_of_two.pow _).mul posed
  have given : Poly Γ (·.data) :=
    ⟨.inp, bits.of_le fun Λ => (leafCount_le_length_bitsOf Λ.data).trans (bitSize_le_wordsIn Λ)⟩
  have gram : Poly Γ (·.G) := given.fst
  have chain : QL.Small Γ (·.query.Chain) fun Λ Y => Y = filtrationOf Λ.G :=
    .filtrationOf gram (·.valid.posDef)
  have certificate :
      QL.Small Γ (fun _ => List Bool) fun Λ π => π.length ≤ samplingRank C₀ Λ.n Λ.k * (64 * wordsIn Λ) ^ C₀ :=
    (QL.Small.bool.list ((star C₀).mul (bits.pow C₀))).mono fun _ _ short => ⟨short, fun _ _ => trivial⟩
  have output {P} : Poly (Γ.ext (fun Λ => Λ.query.Chain × Λ.query.Cert) P) fun p => p.1.plain p.2.1 := .plain .var
  obtain ⟨z, hz, written⟩ := output.leafCount.of_ext (chain.prod certificate)
  obtain ⟨c, le⟩ := (((((PBd.const 2).mul call).add (.const 3)).mul find).max (call.max ((PBd.const 2).mul hz))
    ).exists_pow_mul (fun Λ => le_budget Λ.one_le) one_le_wordsIn
  refine ⟨c, fun Λ => ⟨le_of_max_le_left (le Λ), le_of_max_le_left (le_of_max_le_right (le Λ)), fun π short => ?_⟩⟩
  have certBits : (2 * Λ.k * Λ.n) ^ (C₀ * Λ.k ^ 2) ≤ samplingRank C₀ Λ.n Λ.k := by
    rw [mul_comm C₀, pow_mul]
    exact mul_pow_sq_le_mStar Λ.one_le_n le_rfl
  have size : leafCount (Λ.plain (filtrationOf Λ.G, π)) ≤ z Λ := written Λ (filtrationOf Λ.G, π)
    ⟨rfl, short.trans (Nat.mul_le_mul certBits (Nat.pow_le_pow_left (bitSize_le_wordsIn Λ) _))⟩
  have string := length_bitsOf (Λ.plain (filtrationOf Λ.G, π))
  exact lt_of_lt_of_le (by unfold bitSize; omega) (le_of_max_le_right (le_of_max_le_right (le Λ)))

/-! ## The algorithm -/

section
variable (e₀ : ℕ × ℕ) (e : ℕ) (F : Prog (Adjoin (Adjoin Empty)) Empty) (c : ℕ × ℕ) (Λ : ModuleLattice)

/-- The execution that is stopped after `N` steps, for the bound `T = 2^(C log² m_*) β^C`. -/
private noncomputable abbrev runFor (N : ℕ) :=
  total e₀ e (budgetTime c Λ.n Λ.k (wordsIn Λ)) F Λ.data N

/-- The algorithm: the execution is stopped after `2 T` steps, and its output is read. -/
private noncomputable abbrev stopTotal : Alg Programs (Option Λ.Output) :=
  (runFor e₀ e F c Λ (2 * budgetTime c Λ.n Λ.k (wordsIn Λ))).andThen fun r => .pure (Common.said r.1)

end

variable {A₀ A₁ : Prog Empty Empty} {t₀ t₁ u} (run₀ : Runner A₀ t₀) (run₁ : Runner A₁ t₁) (coins : Coins u)
  {e₀ : ℕ × ℕ} {e : ℕ} {F : Prog (Adjoin (Adjoin Empty)) Empty} {C : ℕ} {c : ℕ × ℕ}
include run₀ run₁ coins

/-- The long circuits answer with the laws of the programs. -/
private theorem wp_either : ∀ q f,
    (either (either t₀ t₁) u q).wp (runLaws.fn 0) 0 f ≤ (programLaws A₀ A₁).fn 0 q f := by
  have executes {A t} (run : Runner A t) (q f) :
      (t q).wp (runLaws.fn 0) 0 f ≤ ⨆ μ ∈ {μ | q.IsLaw A μ}, ∑' a, μ a * f a :=
    have ⟨μ, law, isLaw⟩ := run.law q
    (law.wp f).trans_le (le_iSup₂_of_le μ isLaw le_rfl)
  rintro ((q | q) | n) f
  exacts [(executes run₀ q f).trans le_add_self, (executes run₁ q f).trans le_add_self, coins.refines.wp n trivial f]

omit coins in
private theorem nonempty_programLaws : ∀ q, (programLaws A₀ A₁ q).Nonempty := by
  rintro ((q | q) | n)
  exacts [(run₀.law q).imp fun _ => And.right, (run₁.law q).imp fun _ => And.right, ⟨_, rfl⟩]

omit coins in
private theorem sure_either : ∀ q, (either (either t₀ t₁) u q).Sure runLaws.ans ((programLaws A₀ A₁).ans q) := by
  have executes {A t} (run : Runner A t) (q) : (t q).Sure runLaws.ans fun a => ∃ μ, q.IsLaw A μ ∧ μ a ≠ 0 :=
    have ⟨μ, law, isLaw⟩ := run.law q
    fun a out => ⟨μ, isLaw, law.sure a out⟩
  rintro ((q | q) | n)
  exacts [executes run₀ q, executes run₁ q, fun a _ => ⟨_, rfl, PMF.mem_support_uniformOfFintype (α := Fin n → Bool) a⟩]

/-- Every execution terminates within `2^(C log² m_*) β^C` steps. -/
private theorem prompt_stopTotal (classical : F.Classical) :
    Long.Prompt (budgeted (fun Λ : ModuleLattice => Λ.n) (·.k) fun Λ => enc Λ.data)
      fun Λ => (stopTotal e₀ e F c Λ).subst (either (either t₀ t₁) u) := by
  let Γ := budgeted (fun Λ : ModuleLattice => Λ.n) (·.k) fun Λ => enc Λ.data
  have given : Poly Γ (·.data) := polyT_budgeted
  have degree : Poly Γ (·.n) := given.ringDegree
  have rank : PolyU Γ (·.k) := (Poly.filtQuery given).un_filtQuery_k.congr fun Λ => congrArg _ Λ.query_k
  have bits : PolyU Γ fun Λ => 64 * wordsIn Λ := given.un_wordBits
  have bound := un_budgetTime c (degree.budgetExp rank.toPoly) pbd_budgeted bits
  have run := prompt_total (e₀ := e₀) (e := e) classical given bound ((Poly.un_const 2).un_mul bound) run₀ run₁ coins
  have output : PolyDec Γ ModuleLattice.Output :=
    .prod (.list (.list (.pi (.fin (Poly.filtQuery given).un_filtQuery_r) .int))) (.list .bool)
  refine (run.map (f := fun Λ o => o.bind fun r => (Common.said r.1 : Option Λ.Output))
    (.option_bind .var (ProgramTable.poly_said output.weaken⁺ bound.weaken⁺ Poly.var.fst))).congr fun Λ =>
      congrArg (Alg.bind _) (funext ?_)
  rintro (_ | _) <;> rfl

omit run₀ run₁ coins

variable [Part3.Facts] [Part3.Apps]

section
variable {V : Prog Empty Empty} {C₀ C₁ : ℕ} {Aux} (finder : Finder F V C₀ (wordCs e) C)
include finder

/-- The program Find is classical, as Theorem A says of its run on the lattice `ℤ`. -/
private theorem Finder.classical : F.Classical :=
  have integers : Given.Valid 1 1 ({ G := 1, Z := -1 } : Given 1) :=
    ⟨⟨0, rfl⟩, rfl, .one, fun i j => ⟨(-1 : Matrix _ _ ℤ) i j, by simp [Matrix.one_apply]⟩, by simp, by simp⟩
  have samples := finder (.ofValid integers le_rfl) _ le_rfl
  samples.classical

/-- The expected total number of steps is at most `T`, and the outputs are correct. -/
private theorem mean_and_sure (formats : Formats e₀ e C₁ A₀ A₁ Aux)
    {Λ : ModuleLattice} (bound : Bounds e₀ C₀ C₁ C c Λ) (N : ℕ) :
    (runFor e₀ e F c Λ N).wp ((programLaws A₀ A₁).fn 0) 0 (·.elim (N + 1) fun r => (N - r.2 : ℕ)) ≤
      budgetTime c Λ.n Λ.k (wordsIn Λ) ∧ (runFor e₀ e F c Λ N).Sure (programLaws A₀ A₁).ans
        (∀ r ∈ ·, ∃ y : Λ.Output, Says r.1 y ∧ Λ.HasWrittenFiltration y.1 ∧ Λ.IsCertificate V C₀ y.1 y.2) := by
  have samples := finder Λ _ (bitSize_le_wordsIn Λ)
  have steps : (2 : ℝ) ^ (C * Real.log (2 * Λ.n) ^ 2) * (samplingRank C Λ.n Λ.k * (64 * wordsIn Λ : ℕ)) ^ C ≤
      findSteps C Λ := by
    rw [Nat.cast_mul (budget Λ.n Λ.k ^ _)]
    exact mul_le_mul (two_rpow_le_budget C Λ.one_le_n Λ.one_le) (mod_cast le_rfl) (by positivity) (by positivity)
  refine ⟨le_trans (le_of_eq (congrArg _ (funext ?_)))
    ((expected_total samples formats steps le_rfl bound.call).trans (Nat.cast_le.2 bound.total)),
    (sure_total samples).mono fun _ read r returned => ?_⟩
  · rintro (_ | _) <;> simp [Machine.spent]
  obtain ⟨y, out, spelt⟩ := read r returned
  have good := samples.outputs y out
  obtain ⟨⟨Y, π⟩, found, rfl⟩ := out
  obtain rfl : Y = filtrationOf Λ.G := (Λ.valid.find_sure Λ.one_le_k _ _ found).1
  exact ⟨_, spelt (bound.output π good.2.1), good.imp_left (.intro (Λ.isHNF_plain _))⟩

include run₀ run₁ coins in
/-- Zero error: the outputs are correct by Theorem A (a), and «failure» has probability at most one half by Markov's
inequality. -/
private theorem noError_stopTotal (formats : Formats e₀ e C₁ A₀ A₁ Aux)
    {Λ : ModuleLattice} (bound : Bounds e₀ C₀ C₁ C c Λ) :
    NoError ((stopTotal e₀ e F c Λ).subst (either (either t₀ t₁) u))
      fun y => Λ.HasWrittenFiltration y.1 ∧ Λ.IsCertificate V C₀ y.1 y.2 := by
  let N := 2 * budgetTime c Λ.n Λ.k (wordsIn Λ)
  obtain ⟨mean, sure⟩ := mean_and_sure finder formats bound N
  have half := prob_le_half (P := (· = none)) mean le_rfl (by rintro _ - rfl; rfl)
  refine ⟨.subst_asked ?_ fun q _ => sure_either run₀ run₁ q,
    (prob_subst_le fun q _ => wp_either run₀ run₁ coins q).trans
      (le_trans (wp_mono (t := runFor ..) (Laws.good ..) ?_) half)⟩
  · rintro _ ⟨_ | r, out, rfl⟩ y said
    · cases said
    obtain ⟨z, spelt, good⟩ := sure _ out r rfl
    exact Option.some.inj ((Common.said_eq_some.2 spelt).symm.trans said) ▸ good
  · rintro (_ | r) out
    · exact (ite_eq_left rfl).trans_le (ite_eq_left rfl).ge
    obtain ⟨z, spelt, -⟩ := sure _ out r rfl
    have read : (Common.said r.1 : Option Λ.Output) ≠ none := Common.said_eq_some.2 spelt ▸ nofun
    exact (ite_eq_right read).trans_le zero_le

end

variable [Means] [Elimination]

/-- Corollary 9.9, by the first paragraph of its proof. -/
theorem exists_stopsOnSteps (F : Prog (Adjoin (Adjoin Empty)) Empty) (C₀ : ℕ) (C : ℕ → ℕ) (A₀ A₁ : Prog Empty Empty)
    (C₁ : ℕ) (e₀ : ℕ × ℕ) (e : ℕ) {V} (thm : TheoremA V C₀ F C) (hyp : IntLat.HypSampler A₀ A₁ C₁ e₀ e) :
    ∃ᵈ (s : Long.Source) (C' : ℕ), StopsOnSteps F V C₀ A₀ A₁ e₀ e s.prog C' := by
  obtain ⟨t₀, run₀⟩ := exists_runner A₀
  obtain ⟨t₁, run₁⟩ := exists_runner A₁
  obtain ⟨u, coins⟩ := exists_coins
  obtain ⟨_, formats⟩ := exists_formats hyp
  have finder := thm.finder (wordCs e)
  obtain ⟨c, bound⟩ := exists_bounds e₀ C₀ C₁ (C (wordCs e))
  have given := Poly.given (x := fun Λ : ModuleLattice => Λ.data)
  obtain ⟨s, C₂, carries⟩ := (prompt_stopTotal (e₀ := e₀) (e := e) (c := c) run₀ run₁ coins
    finder.classical).carries (·.one_le_n) (·.one_le) 1 given.ringDegree given.filtQuery.un_filtQuery_k.toPoly
    (·.query_k.ge) (fun Λ => Λ.query_k.le.trans_eq (one_mul _).symm) (key := fun Λ => enc (Λ.n, Λ.k))
    (by simpa only [ModuleLattice.query_k] using .of_enc id)
  replace carries := carries (max (max C₀ C₂) (stepsConst c)) (by omega)
  let _ := Supplier.given e₀ e A₀ A₁
  have supplied := supplied_given run₀ run₁ coins e₀ e
  obtain ⟨books, performs⟩ := supplied.seenAs.performsAll (ans := ⊤) (fun _ _ _ _ => trivial) carries
    fun _ _ _ => trivial
  refine ⟨s, max (max C₀ C₂) (stepsConst c), fun Λ κ hκ => carries.solvesWithin hκ ?_, ⟨_, _, finder⟩, budgetTime c,
    books, fun Λ => ⟨budgetTime_le_steps Λ.one_le_n (one_le_wordsIn Λ) (le_max_right ..),
      nonempty_programLaws run₀ run₁, fun N => .of_wp (mean_and_sure finder formats (bound Λ) N).1,
      fun κ _ => ⟨performs Λ κ, fun input gives => ?_⟩⟩⟩
  · have right := noError_stopTotal run₀ run₁ coins finder formats (bound Λ)
    exact ⟨right.sure.mono fun _ good y out => (good y out).imp_right (·.mono (by omega)), right.fail⟩
  · obtain ⟨G, ⟨n, read, seen⟩, executes⟩ := performs Λ κ
    obtain ⟨m, -, executes⟩ := executes input gives
    refine ⟨m, n, read, executes.alone ((carries.choose_spec Λ κ).choose_spec.1.frugal input gives.1 gives.begins)
      fun l o rest shown sparing => ?_⟩
    have calls : (stopTotal e₀ e F c Λ).Shown (orProgram (.onInputs _ read _) .framed) l (some o) :=
      shown.mono_some (D := Display.plain.withCalls G) seen rfl
    exact (calls.alone supplied.returns sparing).imp_left fun run => ⟨o, run⟩

end QL.ModuleLattices
