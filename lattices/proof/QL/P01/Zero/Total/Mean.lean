/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Given
public import QLStatement.P01.Text.Two.Total
public import QL.Machine.Recorded.Spent
import QL.P01.Zero.Total.Steps
import QL.P01.Zero.Trusted.Finder
import QL.P01.Sampler.Sizes
import QL.Close.Letters.Clerk.Mean
import QL.Given.Programs.Clerk

/-! # Corollary 9.9, the stop on the total number of steps: the outputs and the expected number of steps -/

public section

open scoped ENNReal

namespace QL.Sampler

open Alg Crypto Machine ModuleLattices Common.Letter
open RunQuery (IsLaw)

variable (e₀ : ℕ × ℕ) (e C : ℕ)

/-- A bound for the steps of `𝒜₀` and `𝒜₁`, and for the length of the output of `𝒜₀`, on the instances of dimension at
most `D` and of at most `B` bits, which are written in at most `(8 B)³` bits. -/
@[expose] noncomputable def needBound (D B : ℕ) : ℕ :=
  max ⌈IntLat.TT C D ((8 * B) ^ 3)⌉₊ (stepsOf e₀.2 B * units D ^ e₀.1) + 1

private theorem needOf_lt {I : SamplingInstance} {D B : ℕ} (dim : I.D ≤ D) (short : bitSize I ≤ B) :
    needOf e₀ C I < needBound e₀ C D B := by
  have bits : leafCount I ≤ B := (leafCount_le_length_bitsOf I).trans short
  have steps (c) : stepsOf c (leafCount I) ≤ stepsOf c B := Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 bits) _
  exact Nat.lt_succ_of_le (max_le_max (Nat.ceil_mono (IntLat.TT_mono C dim (by gcongr)))
    (Nat.mul_le_mul (steps _) (Nat.pow_le_pow_left (units_mono dim) _)))

/-- The constant `c_s` of the oracle, for the lengths of strings. -/
@[expose] def wordCs : ℕ := csOf e + 1

variable {e₀ e C} {R M left : ℕ} {A₀ A₁ : Prog Empty Empty} {I : SamplingInstance}

variable (e₀ R A₀ A₁) in
/-- `X` is an output of `𝒜₀` on the Gram matrix `k`. -/
private def Prepared (k : GramKey) (X : GramAux k) : Prop := ∃ (left : ℕ) (r : AuxWord e₀ R k × ℕ),
  (programLaws A₀ A₁).ans (.inl (.inl { prepRun e₀ R k with T := left })) (some r) ∧ X = r.1.mat

variable (e₀ R A₀ A₁) in
/-- The outcomes that occur; what is recalled is an output of `𝒜₀`. -/
private abbrev storeAns : AllowedAnswers Storing := (programLaws A₀ A₁).ans.add (memAns (Prepared e₀ R A₀ A₁))

variable (e₀ R A₀ A₁) in
/-- The means; what is recalled is any output of `𝒜₀`. -/
private noncomputable abbrev storeFn : Fn Storing :=
  ((programLaws A₀ A₁).add (.on (memAns (Prepared e₀ R A₀ A₁)))).fn 0

private theorem good_storeFn : (storeFn e₀ R A₀ A₁).Good (storeAns e₀ R A₀ A₁) :=
  good_mem (fun _ μ hμ _ occurs => ⟨μ, hμ, occurs⟩) 0

private theorem storeFn_le (q) {f x}
    (h : ∀ μ ∈ (programLaws A₀ A₁).add (.on (memAns (Prepared e₀ R A₀ A₁))) q, ∑' a, μ a * f a ≤ x) :
    storeFn e₀ R A₀ A₁ q f ≤ x := (Laws.fn_le h).trans_eq (zero_add x)

private theorem storeFn_le_const (q) {f x} (h : ∀ a, storeAns e₀ R A₀ A₁ q a → f a ≤ x) :
    storeFn e₀ R A₀ A₁ q f ≤ x := by
  simpa [Laws.fn] using good_storeFn.le q f 0 x (by simpa using h)

/-- What is stored or recalled is an output of `𝒜₀`. -/
private theorem abides_recall (k : GramKey) : (recall e₀ R k left).Abides (storeAns e₀ R A₀ A₁)
    (memOk ⊤ (Prepared e₀ R A₀ A₁)) (∀ X ∈ ·, Prepared e₀ R A₀ A₁ k X.1) := by
  refine .ask trivial ?_
  rintro (_ | X) recalled
  · dsimp only [Option.elim]
    split
    · refine .ask trivial ?_
      rintro (_ | r) occurs
      · exact .pure nofun
      · exact .ask ⟨left, r, occurs, rfl⟩ fun _ _ => .pure (by rintro _ ⟨⟩; exact ⟨left, r, occurs, rfl⟩)
    · exact .pure nofun
  · exact .pure (by rintro _ ⟨⟩; exact recalled X rfl)

private theorem asks_storedWithin (I : SamplingInstance) :
    (storedWithin e₀ e R I left).Asks (storeAns e₀ R A₀ A₁) (memOk ⊤ (Prepared e₀ R A₀ A₁)) := by
  refine .bind (abides_recall _).asks ?_
  rintro (_ | X) -
  · exact .pure
  · exact .step_bind (.bind (.ask trivial) (by rintro (_ | _) -; exacts [.pure, .step_bind .pure]))

/-! ## A call on a sampling instance -/

/-- Every execution has a law. -/
theorem exists_isLaw (q : RunQuery) (A : Prog Empty Empty) : ∃ μ, q.IsLaw A μ :=
  have ⟨_, runner⟩ := exists_runner A
  (runner.law q).imp fun _ => And.right

section Call

/-- The input of `𝒜₁` does not depend on the room for the output of `𝒜₀`, once this output is read whole. -/
private theorem input_drawRun {T : ℕ} (hR : needOf e₀ C I < R) (hT : needOf e₀ C I < T) (X) :
    (drawRun e₀ e R I X).input = (drawRun e₀ e T I X).input := by
  have whole {T} (hT : needOf e₀ C I < T) := auxWords_eq e₀ C I hT.le
  simp only [drawRun]
  rw [whole hR, whole hT]

private theorem bitSize_drawWord (y : DrawWord e I) : bitSize (y.mat 0) ≤ bitSize I ^ wordCs e := by
  have vector : bitSize (y.mat 0) + 1 = 2 * leafCount (y.mat 0) := length_bitsOf _
  have whole : bitSize I + 1 = 2 * leafCount I := length_bitsOf I
  have parts : 3 ≤ leafCount I := (Nat.le_add_left ..).trans leafCount_b_add_le
  have short : leafCount (y.mat 0) ≤ bitSize I ^ csOf e :=
    (sampAns_drawWord e I y).trans (Nat.pow_le_pow_left (by omega) _)
  have twice : bitSize I ^ csOf e * 2 ≤ bitSize I ^ csOf e * bitSize I := Nat.mul_le_mul_left _ (by omega)
  rw [wordCs, pow_succ]
  omega

/-- The oracle is a sampling oracle for `c_s`. -/
private theorem sure_storedWithin {ans} :
    (storedWithin e₀ e R I left).Sure ans (∀ a ∈ ·, possible (samplers (wordCs e)) (.inr I) (some a.1)) := by
  rintro _ ⟨_ | X, -, drawn⟩ _ rfl
  · cases drawn
  obtain ⟨_, -, _ | y, -, last⟩ := drawn
  · cases last
  obtain ⟨_, ⟨_, -, rfl⟩, ⟨⟩⟩ := last
  exact ⟨_, ⟨.pure (MatrixInMemory.mat y.1 0),
    fun z drawn _ _ => (PMF.mem_support_pure_iff ..).1 drawn ▸ bitSize_drawWord y.1,
    rfl⟩, by simp⟩

variable {Aux} (valid : I.Valid) (dim : I.D ≠ 0) (formats : Formats e₀ e C A₀ A₁ Aux) (need : needOf e₀ C I < M)
  (le : M ≤ R)
include valid dim formats need le

private theorem vegas_prep : LasVegasIn A₀ (prepRun e₀ R I.key).ps (prepRun e₀ R I.key).input M
    fun χ : AuxWord e₀ R I.key => Aux I.key χ.mat := formats.prep I valid dim need.le le

private theorem Prepared.aux {X} (h : Prepared e₀ R A₀ A₁ I.key X) : Aux I.key X :=
  have ⟨_, _, ⟨_, law, occurs⟩, same⟩ := h
  same ▸ IsLaw.good_of_ne_zero law (vegas_prep valid dim formats need le) occurs

/-- Section 9.3: whatever output of `𝒜₀` is stored, the answer of `𝒜₁` is Gaussian. -/
private theorem map_mem_gaussian {X} (aux : Aux I.key X) {T} (hT : M ≤ T) {μ : PMF (Option (DrawWord e I × ℕ))}
    (law : IsLaw { drawRun e₀ e R I X with T := T } A₁ μ) :
    μ.map (fun o => (o.elim 0 (·.1)).mat 0) ∈ gaussOn (IsBrief (wordCs e)) I := by
  have input := input_drawRun (e := e) (need.trans_le le) (need.trans_le hT) X
  have never := law.none_eq_zero (input ▸ formats.ends I valid dim X aux T (need.le.trans hT))
  refine ⟨fun _ => law.tv_le never (fun y : DrawWord e I => y.mat 0) (fun _ => rfl)
    fun A => input ▸ formats.close I valid dim X aux T (need.le.trans hT) A, fun a occurs _ _ => ?_⟩
  obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 occurs
  exact bitSize_drawWord _

/-- `𝒜₁` takes at most `M` steps, and its answer is Gaussian. -/
private theorem mean_draw {X} (aux : Aux I.key X) {μ : PMF (Option (DrawWord e I × ℕ))}
    (law : IsLaw { drawRun e₀ e R I X with T := left } A₁ μ) (g : (Fin I.D → ℤ) → ℝ≥0∞) :
    ∑' o, μ o * taken 1 left (fun y : DrawWord e I => g (y.mat 0)) o ≤
      M + ⨆ ν ∈ gaussians (wordCs e) I, ∑' o, ν o * o.elim 0 g := by
  have ends := input_drawRun (e := e) (need.trans_le le) need X ▸ formats.ends I valid dim X aux M need.le
  obtain ⟨μ', law'⟩ : ∃ μ' : PMF (Option (DrawWord e I × ℕ)), IsLaw { drawRun e₀ e R I X with T := max left M } A₁ μ' :=
    exists_isLaw { drawRun e₀ e R I X with T := max left M } A₁
  have gaussian := map_mem_gaussian valid dim formats need le aux (le_max_right ..) law'
  calc _ = ∑' o, μ o * (o.elim (left + 1) (·.2) : ℕ) +
        ∑' o, μ o * o.elim 0 fun y : DrawWord e I × ℕ => g (y.1.mat 0) := by
        rw [← ENNReal.tsum_add]
        exact tsum_congr (by rintro (_ | y) <;> simp [taken, mul_add])
    _ ≤ _ := add_le_add (law.steps_le_of_ends ends) ?_
  refine (law.mean_mono (le_max_left ..) law' fun y : DrawWord e I => g (y.mat 0)).trans
    (le_iSup₂_of_le _ ⟨_, gaussian, rfl⟩ ?_)
  rw [PMF.tsum_map_mul, PMF.tsum_map_mul]
  refine ENNReal.tsum_le_tsum ?_
  rintro (_ | y)
  exacts [mul_le_mul_right zero_le _, le_rfl]

/-- `𝒜₀` takes at most `M` steps on average, and none if its output is stored. -/
private theorem wp_recall {f : Option (GramAux I.key × ℕ) → ℝ≥0∞} {x : ℝ≥0∞} (stop : f none ≤ left + 1)
    (rest : ∀ X j, Aux I.key X → f (some (X, j)) ≤ j + x) :
    (recall e₀ R I.key left).wp (storeFn e₀ R A₀ A₁) 0 f ≤ M + x := by
  refine storeFn_le_const (.inr (.inl I.key)) ?_
  rintro (_ | X) recalled
  swap
  · exact (rest X 0 ((recalled X rfl).aux valid dim formats need le)).trans (by simp)
  have vegas := vegas_prep valid dim formats need le
  dsimp only [Option.elim]
  rw [ite_eq_left (auxWords_lt e₀ C I (need.trans_le le))]
  refine storeFn_le (.inl (.inl (.inl { prepRun e₀ R I.key with T := left }))) fun μ law => ?_
  have steps := (IsLaw.steps_le law vegas).trans_eq (ENNReal.ofReal_natCast M)
  refine (PMF.tsum_mul_le_add ?_).trans ((add_le_add_right steps x).trans_eq (add_comm ..))
  rintro (_ | r) occurs
  · exact le_add_left (stop.trans_eq (Nat.cast_succ left).symm)
  · exact (storeFn_le_const (.inr (.inr ⟨I.key, MatrixInMemory.mat r.1⟩)) fun _ _ =>
      rest _ _ (IsLaw.good_of_ne_zero law vegas occurs)).trans_eq (add_comm ..)

/-- Proof of 9.9: conditionally on its history, a call takes an expected number of at most `2 M` steps. -/
private theorem wp_storedWithin (g : (Fin I.D → ℤ) → ℝ≥0∞) :
    (storedWithin e₀ e R I left).wp (storeFn e₀ R A₀ A₁) 0 (taken 1 left g) ≤
      (2 * M : ℕ) + ⨆ ν ∈ gaussians (wordCs e) I, ∑' o, ν o * o.elim 0 g := by
  refine (wp_recall valid dim formats need le (one_mul _).le fun X j aux => ?_).trans_eq
    (b := M + (M + ⨆ ν ∈ gaussians (wordCs e) I, ∑' o, ν o * o.elim 0 g)) (by push_cast; ring)
  refine storeFn_le (.inl (.inl (.inr { drawRun e₀ e R I X with T := left - j }))) fun μ law => ?_
  refine (PMF.tsum_mul_le_add ?_).trans (add_le_add_right (mean_draw valid dim formats need le aux law g) _)
  rintro (_ | y) -
  · change (1 * (left + 1) : ℝ≥0∞) ≤ j + 1 * ((left - j : ℕ) + 1)
    exact_mod_cast (by omega)
  · change (1 * (j + y.2 : ℕ) + _ : ℝ≥0∞) ≤ j + (1 * y.2 + _)
    rw [one_mul, one_mul, Nat.cast_add, add_assoc]

end Call

/-- PAPER. (Wald), after Definition 9.7, as the first paragraph of the proof of Corollary 9.9 uses it. The program `P`
executes `t`, whose queries are `ok` for all oracles of `L`, and takes at most `n` steps on average with the oracles of
`L'`; a call is a step, so it makes at most `n` calls on average. The text `s` answers a query that is `ok` with a law
in `L'`, in an expected number of at most `X` steps whatever came before; if it is stopped, it has taken more steps than
were left. Then the expected total number of steps is at most `(3 + X) n`, an execution that exceeds `N` steps counting
`N + 1`. -/
theorem wald_served {I α γ : Type} {O : I → Type} [Enc I] [Enc.Injective I] [∀ y, Enc (O y)]
    [∀ y, Enc.Injective (O y)] [Enc α] {S : Interface} [Common.Coins S] {M : Laws S}
    {s : ∀ y, ℕ → Alg S (Option (O y × ℕ))} {L L' : Common.OracleClass I O}
    {P : Prog (Adjoin (Adjoin Empty)) Empty} {x : α} {t : Alg (Common.Ask I O) γ} {ok : I → Prop} {u : I → ℕ}
    {m n N X : ℕ} (executes : Common.BegunByLetters P x L t)
    (asks : t.Asks (AllowedAnswers.add (S' := ⟨I, fun y => Option (O y)⟩) ⊤ fun y o => ∃ μ ∈ L y, o ∈ μ.support)
      (Sum.elim ⊤ ok)) (steps : Common.VegasByLetters P x L' u n)
      (among : ∀ y, ∀ μ ∈ L' y, ∀ o ∈ μ.support, ∃ ν ∈ L y, o ∈ ν.support)
    (short : ∀ y, ok y → ∀ μ ∈ L' y, ∀ a, some a ∈ μ.support → bitSize a ≤ u y)
    (oracle : ∀ y, ∃ μ ∈ L' y, ∀ a, some a ∈ μ.support → bitSize a ≤ u y)
    (fair : ∀ g, (Common.tosses 64 : Alg S _).mean (fun q g => 0 + ⨆ μ ∈ M q, ∑' a, μ a * g a) 0 g ≤
      ∑' ω, PMF.uniformOfFintype (Fin 64 → Bool) ω * g ω)
    (call : ∀ y, ok y → ∀ (left : ℕ) (g : O y → ℝ≥0∞), (s y left).mean (fun q g => 0 + ⨆ μ ∈ M q, ∑' a, μ a * g a) 0
      (·.elim (left + 1) fun a => a.2 + g a.1) ≤ X + ⨆ μ ∈ L' y, ∑' o, μ o * o.elim 0 g) :
    (Common.Letter.served s m P x N).mean (fun q g => 0 + ⨆ μ ∈ M q, ∑' a, μ a * g a) 0
      (·.elim (N + 1) fun r => (N - r.2 : ℕ)) ≤ ((3 + X) * n : ℝ≥0∞) := by
  simp only [mean_eq_wp] at *
  refine le_trans (le_of_eq (congrArg _ (funext ?_))) (wp_served (executes.asksOnly asks) steps among short oracle
    (Laws.good_top M 0) (ENNReal.natCast_ne_top X) fair fun y fine left g =>
      le_trans (le_of_eq (congrArg _ (funext ?_))) (call y fine left g))
  all_goals rintro (_ | _) <;> simp [spent, taken]

/-! ## The execution -/

variable {α β : Type} [Enc α] [Enc β] {F : Prog (Adjoin (Adjoin Empty)) Empty} {cs n N D B : ℕ} {x : α}
  {t : Alg SamplingAndCoins β} {good : β → Prop} {T : ℝ}

private theorem asks_run : (served (O := sampSig.Answer) (storedWithin e₀ e R) R F x N).Asks (storeAns e₀ R A₀ A₁)
    (memOk ⊤ (Prepared e₀ R A₀ A₁)) := asks_served (fun _ => .ask trivial) fun I _ => asks_storedWithin I

/-- The vector that is fetched is an answer of a sampling oracle. -/
private theorem sure_spoken :
    ∀ q, (ModuleLattices.spoken q).Sure (possible (samplers cs))
    (((IsBrief cs).add ⊤ : AllowedAnswers SamplingAndCoins) q)
  | .inl _ => by
    rintro _ ⟨_, ⟨_, ⟨μ, brief, rfl⟩, occurs⟩, rfl⟩
    obtain ⟨y, drawn, rfl⟩ := (PMF.mem_support_map_iff ..).1 occurs
    exact brief y drawn
  | .inr _ => fun _ _ => trivial

variable (h : Part3.Samples F (wordCs e) x t good D B T)
include h

/-- Proof of 9.9: the outputs are those of Find, which are correct by Theorem A (a). -/
theorem sure_total : (total e₀ e R F x N).Sure (programLaws A₀ A₁).ans
    (∀ r ∈ ·, ∃ y, t.Out ⊤ y ∧ (bitSize y < R → Says r.1 y)) := by
  have sure := sure_served (ans := storeAns e₀ R A₀ A₁) (s := storedWithin e₀ e R) (m := R) (N := N)
    (fun _ _ => sure_storedWithin) h.classical h.executes
  rintro _ ⟨_ | r, hosted, rfl⟩ _ same
  · cases same
  exact (sure _ (sure_hosted (serves_memHost asks_run) (List.forall_mem_nil _) _ hosted r rfl).1 _ same).imp
    fun _ => .imp_left fun out => (out_subst.1 out).mono fun _ _ _ => trivial

/-- Proof of 9.9: the expected total number of steps of Find, `𝒜₀` and `𝒜₁`, by Theorem A (c) and (Wald). -/
theorem expected_total {Aux} (formats : Formats e₀ e C A₀ A₁ Aux) (steps : T ≤ n) (need : needBound e₀ C D B ≤ M)
    (le : M ≤ R) :
    (total e₀ e R F x N).wp ((programLaws A₀ A₁).fn 0) 0 (spent 1 N 0) ≤ ((2 * M + 3) * n : ℕ) := by
  let ok (I : SamplingInstance) := I.Valid ∧ 1 ≤ I.D ∧ I.D ≤ D ∧ bitSize I ≤ B
  have calls : (t.subst ModuleLattices.spoken).Asks (possible (samplers (wordCs e))) (Sum.elim ⊤ ok) := by
    refine .subst_asked (fun q _ => sure_spoken q) ?_
    rintro (I | k) asked
    exacts [.bind (.ask (h.calls _ asked)) fun _ _ => .pure, .ask trivial]
  have vegas : Common.VegasByLetters F x (gaussians (wordCs e)) (bitSize · ^ wordCs e) n := fun K speaks kept =>
    ⟨(h.steps K speaks kept).terminates, fun k => ((h.steps K speaks kept).steps k).trans
      (ENNReal.ofReal_le_natCast.2 steps)⟩
  have brief {I lim ν a} (law : ν ∈ PMF.map some '' gaussOn lim I) (occurs : some a ∈ ν.support) : lim I a := by
    obtain ⟨μ, law, rfl⟩ := law
    obtain ⟨_, drawn, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 occurs
    exact law.2 a drawn
  have mean := wald_served (m := R) (N := N) (X := 2 * M) (s := storedWithin e₀ e R) h.begun calls vegas
    (fun I _ ⟨μ, law, same⟩ _ occurs => ⟨_, ⟨μ, law.2, same⟩, occurs⟩)
    (fun I fine _ law _ occurs => brief law occurs fine.1 fine.2.1)
    (fun I => have ⟨μ, law⟩ := nonempty_gaussOn (cs := wordCs e) (by unfold wordCs csOf; omega) I
      ⟨_, ⟨μ, ⟨law.1, fun y drawn _ _ => law.2 y drawn⟩, rfl⟩, fun _ => brief ⟨μ, law, rfl⟩⟩)
    (fun _ => storeFn_le (A₀ := A₀) (A₁ := A₁) (.inl (.inr 64)) (by rintro _ rfl; exact le_rfl)) fun I fine _ g =>
      le_trans ((congrFun (mean_eq_wp ..) _).trans (congrArg _ (funext (by rintro (_ | _) <;> simp [taken])))).le
        (wp_storedWithin fine.1 (Nat.ne_zero_of_lt fine.2.1) formats
          ((needOf_lt e₀ C fine.2.2.1 fine.2.2.2).trans_le need) le g)
  rw [mean_eq_wp] at mean
  refine (wp_memHost_le asks_run (Laws.good ..) good_storeFn.top (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (g := spent 1 N 0 ∘ (·.bind Prod.fst)) (by rintro (_ | _) _ <;> simp [spent])).trans (mean.trans_eq ?_)
  push_cast
  ring

end QL.Sampler
