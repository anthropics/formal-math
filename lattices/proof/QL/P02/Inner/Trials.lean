/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Trials
public import QLStatement.P02.Lemmas.Cut
public import QL.P02.Cut.Poly
public import QL.Close.Letters.Close
import QL.Num.Logs.Basic
import QL.P02.CoinsTime.ModuleText
import QL.Close.Party.Next
import QL.P02.ModuleTrial.Frame
import QL.Text.Alg.Law.Chance
import QL.Witness.Inputs
import QL.Run.Texts.Compose
import QL.Lattice.Reduce.Reduced
import QL.Tree.Bits

/-! # Paper 2: Theorems 4.5, 6.6, 8.3, Corollary 4.6, Propositions 6.5, 10.7, Lemma 10.4 in their trusted forms -/

public section

/-! ## Theorem 4.5, Corollary 4.6 and Proposition 10.7 on the trusted machine -/

namespace QL

attribute [local instance] P02.Ties.upward

theorem Small.exists_polyIn {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
    {P : ∀ i, β i → Prop} (h : Small (.given x) β P) :
    ∃ᵈ c₀ : ℕ, ∀ c, c₀ ≤ c → ∀ i b, P i b → leafCount b ≤ Cryptography.polyIn c (x i) := by
  obtain ⟨m, hm, short⟩ := h
  obtain ⟨c₀, le⟩ := hm.exists_polyIn
  exact ⟨c₀, fun c hc i b hb => ((short i b hb).trans (le i)).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hc)⟩

namespace P02

open Common Alg End Euclid Matrix

/-- The situations of a program that is given `x i`, with a number `u i` and a bound for the lengths of the answers. -/
abbrev untoldBound {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (u : ι → ℕ) (x : ∀ i, α i) : Ctx :=
  untoldCtx (fun p : ι × ℕ => u p.1 + p.2) fun p => x p.1

theorem le_untoldBound {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {u : ι → ℕ} {x : ∀ i, α i} :
    (untoldBound u x).Le (.given x) (·.1) := Poly.le_given poly_untold

/-- With the oracles of `L`, the program `P` carries out the text `t`. -/
@[expose] def ConversesWith {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ]
    (P : BitwiseOracleProgram) (v : ℝ) (x : α) (t : Alg (askSig I O) γ) (L : OracleClass I O) : Prop :=
  P.Converses v x L t ∧ ∀ p good, p ≤ 1 → t.prob L (¬good ·) ≤ .ofReal (1 - p) → P.FindsWithEvery x L p good

/-- The vectors that an oracle spells are read in polynomial time. -/
private theorem polyDec_answer {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) :
    PolyDec Γ fun p => List (QVec (n p)) ⊕ QVec (n p) :=
  have vec : PolyDec Γ fun p => QVec (n p) := .pi (.fin hn) .rat
  vec.list.sum vec

/-- Answers of size at most `u`. -/
private abbrev shortAns (n u : ℕ) : AllowedAnswers (subSig n) := fun _ o => ∀ a ∈ o, leafCount a ≤ u

private theorem smallAns_short {ι : Type} {n : ι → ℕ} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} :
    SmallAns (untoldBound 0 x) fun p => shortAns (n p.1) p.2 := by
  have bound : PBd (untoldBound 0 x) (·.2) := pbd_untold.of_le fun _ => Nat.le_add_left ..
  refine .of_le (bound.add (.const 2)) ?_
  rintro p (_ | a) ⟨q, short⟩
  · exact Nat.le_add_left ..
  · exact (Nat.add_comm ..).le.trans (Nat.add_le_add_right (short a rfl) 2)

/-- One program for a family of texts over Sub. -/
theorem exists_overSub {ι : Type} {n : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {t : ∀ i, Alg (subSig (n i)) (γ i)} (hn : PolyU (.given x) n)
    (h : ∀ ans, SmallAns (untoldBound 0 x) ans → Brisk (untoldBound 0 x) ans fun p => t p.1) {Q : ι → ℕ}
    (calls : ∀ i, (t i).wp ((Laws.on ⊤).fn 1) 0 0 ≤ Q i) :
    ∃ᵈ s : Tape.Source × ℕ, ∀ i L,
      ConversesWith (O := fun _ => List (QVec (n i)) ⊕ QVec (n i)) (asker s) 1 (x i) (t i) L := by
  have dim : PolyU (untoldBound 0 x) fun p => n p.1 := hn.le le_untoldBound
  have monotone i : Monotone (shortAns (n i)) := fun _ _ le _ _ short a read => (short a read).trans le
  obtain ⟨s, carries⟩ := exists_converser (O := fun i _ => List (QVec (n i)) ⊕ QVec (n i)) (u := 0)
    (ans := fun i => shortAns (n i)) (h _ smallAns_short) (polyDec_answer dim.weaken) monotone fun _ _ => nofun
  refine ⟨s, fun i L => ?_⟩
  have allowed : Allowed (shortAns (n i)) (t i) L :=
    fun _ _ _ _ _ _ _ short a read => (leafCount_le_length_bitsOf a).trans (short a read)
  have bounded : (t i).wp ((Laws.on (⨆ u, shortAns (n i) u)).fn 1) 0 0 ≤ Q i := wp_on_le_top.trans (calls i)
  exact (carries i 1 L (by simp) allowed).imp_right (· (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) bounded))

section
variable {n c : ℕ} {α γ : Type} [Enc α] [Enc γ] {P : BitwiseOracleProgram} {x : α} {t : Alg (subSig n) γ}
  {ok : List (QVec n) → ℚ → Prop} {ε γ₀ e : ℝ} (asks : t.Asks ⊤ fun q => ok q.1 q.2 ∧ leafCount q ≤ c)
include asks

theorem overSub (h : ∀ L, ConversesWith (O := fun _ => List (QVec n) ⊕ QVec n) P 1 x t L) {good : γ → Prop}
    (sure : t.Sure ⊤ good) : OverSub P x t c good := by
  refine ⟨asks.mono fun _ => And.right, (h _).1, inferInstance, (h _).2 _ _ le_rfl ?_⟩
  exact (prob_eq_zero fun y out => not_not.2 (sure.of_top y out)).trans_le zero_le

omit [Enc γ] in
/-- An oracle that answers the short pairs correctly with probability `1 - e` is one of `L`, as far as it is asked. -/
theorem prob_answering {L : Laws (subSig n)} (hL : ∀ q, ok q.1 q.2 → ∀ μ : PMF (Answer n),
      μ.prob {a | ¬Correct ε γ₀ q.1 q.2 a} ≤ e → μ ∈ L q) (bad : γ → Prop) :
    t.prob ((Answering ε γ₀ ok c).spec (1 - e)) bad ≤ t.prob L bad := by
  refine wp_mono_fn (L.good 0) le_rfl fun q asked _ => Laws.fn_mono (fun μ hμ => ?_) le_rfl
  have short := asks.of_top q asked
  refine hL q short.1 _ ?_
  have wins : 1 - e ≤ μ.prob _ := hμ short
  refine le_trans (μ.pr_mono (B := {o | ∃ y ∈ o, (Answering ε γ₀ ok c).IsSolution q y}ᶜ) ?_) ?_
  · rintro _ wrong ⟨a, rfl, correct⟩
    exact wrong correct
  · rw [PMF.pr_compl]
    linarith

/-- With correct answers. -/
theorem finds_answering (h : ∀ L, ConversesWith (O := fun _ => List (QVec n) ⊕ QVec n) P 1 x t L)
    {good : γ → Prop} (sure : t.Sure (correctAns ε γ₀) good) :
    P.FindsWithEvery x ((Answering ε γ₀ ok c).spec 1) 1 good := by
  refine (h _).2 _ _ le_rfl ?_
  have le := prob_answering (ε := ε) (γ₀ := γ₀) (e := 0) asks (L := .on (correctAns ε γ₀))
    (fun q _ μ hμ a ha => not_not.1 fun wrong => (μ.pr_pos ⟨a, wrong, ha⟩).not_ge hμ) (¬good ·)
  have never : t.prob (.on (correctAns ε γ₀)) (¬good ·) = 0 :=
    prob_eq_zero fun o out => not_not.2 (sure o (out.mono fun _ a ⟨_, h, e⟩ => h a e))
  rw [sub_zero, never] at le
  exact le.trans zero_le

end

section
variable {n c : ℕ} {α : Type} [Enc α] {P : BitwiseOracleProgram} {x : α} {D : QVec n → QMat n} {fix : Change n}
  {ok : List (QVec n) → ℚ → Prop} {B : List (QVec n)} {d : ℚ}

theorem cutRuns_of_spec [Ties] (spec : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, CutSpec ε D fix ok B d) : CutRuns D fix ok B d := by
  have any := spec 2⁻¹ (by norm_num)
  refine ⟨callsAtMost any.calls fun q o => (any.asks q o).1, any.ends.chance_univ, fun A M p => ?_,
    fun ε hε => (spec ε hε).keep, fun ε hε γ₀ => ((spec ε hε).out γ₀).mono ?_⟩
  · obtain ⟨-, unit, sat, norm⟩ := any.any A M p
    exact ⟨sat, (isUnit_iff_isUnit_det A).2 unit, norm⟩
  · rintro _ ⟨A, M, S, rfl, good⟩
    exact ⟨_, rfl, good⟩

theorem scalesRuns_of_spec {t} (spec : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ScalesSpec ε ok B t) : ScalesRuns ok B t := by
  have any := spec 2⁻¹ (by norm_num)
  refine ⟨callsAtMost any.calls fun q o => (any.asks q o).1, any.ends.chance_univ, any.full,
    fun ε hε => (spec ε hε).right, fun ε hε γ₀ e he O hO => ?_⟩
  refine (sub_le_sub_left ?_ 1).trans (le_chance_of_ends (any.ends.chance_univ O))
  let L : Laws (subSig n) := fun q => {μ | μ.prob {a | ¬Correct ε γ₀ q.1 q.2 a} ≤ e}
  refine chance_le_of_calls (L := L) (fun k x hx call h made => ?_) (by positivity)
    ((spec ε hε).prob γ₀ e L fun _ _ _ _ => id)
  exact (PMF.pr_compl ..).trans_le (sub_le_comm.1 (hO k x hx call.1 call.2 h made))

end

section
variable {ι : Type} {n : ι → ℕ} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {e : ∀ i, β i}
  {D : ∀ i, QVec (n i) → QMat (n i)} {fix : ∀ i, Change (n i)} {ok : ∀ i, List (QVec (n i)) → ℚ → Prop}
  {cls : ∀ i, Submodule ℤ (Vec (Fin (n i))) → Prop} {B : ∀ i, List (QVec (n i))} (he : Poly (.given x) e)
  (variants : ∀ {Δ : Ctx} {φ : Δ.ι → ι}, Δ.Le (.given x) φ → (Poly Δ fun j => e (φ j)) →
    Variants Δ (fun j => D (φ j)) (fun j => fix (φ j)) (fun j => ok (φ j)) fun j => cls (φ j))
  (hB : Poly (.given x) B) (h : ∀ i, Indep (B i)) (c : ∀ i, cls i (latL (B i)))
include he variants hB h c

/-- The program computes the data `e` of the variant once, before the run. -/
private theorem exists_cuts {d : ι → ℚ} (hd : Poly (.given x) d) (pos : ∀ i, 0 < d i)
    (spec : ∀ i [Ties], ∀ ε ∈ Set.Ioo (0 : ℝ) 1, CutSpec ε (D i) (fix i) (ok i) (B i) (d i)) :
    ∃ᵈ (s : Tape.Source × ℕ) (c₀ : ℕ), ∀ c, c₀ ≤ c → ∀ i,
      Cuts (D i) (fix i) (ok i) (B i) (asker s) (x i) (Cryptography.polyIn c (x i)) (d i) := by
  have V := variants .refl he
  obtain ⟨s, carries⟩ := exists_overSub (t := fun i => cutWith (D i) (fix i) (B i) (d i)) V.dim
    (fun _ small => .share (he.le le_untoldBound) fun kept => (variants le_untoldBound.ext kept).brisk_cut
      (hB.le le_untoldBound.ext) (fun _ => h _) (fun _ => c _) (hd.le le_untoldBound.ext) (fun _ => pos _)
      (small.le Ctx.Le.refl.ext)) fun i => (spec i 2⁻¹ (by norm_num)).calls
  obtain ⟨c₁, pairs⟩ := (V.small_cut_asked hB h c hd pos).exists_polyIn
  obtain ⟨c₂, points⟩ := ((V.small_cutPoint hB h c hd pos).image (f := fun _ p => (p.1, p.2.1))
    (by poly)).exists_polyIn
  refine ⟨s, c₁ + c₂, fun c le i => ?_⟩
  have asks q o := And.intro ((spec i 2⁻¹ (by norm_num)).asks q o).1 (pairs c (by omega) i q ⟨_, o⟩)
  exact ⟨cutRuns_of_spec (spec i), overSub asks (carries i) fun _ _ => trivial,
    ⟨fun A M p => points c (by omega) i _ ⟨(A, A⁻¹, M), ⟨rfl, _, p⟩, rfl⟩, fun q o => pairs c (by omega) i q ⟨_, o⟩⟩,
    fun ε hε γ₀ => finds_answering asks (carries i) ((cutRuns_of_spec (spec i)).out ε hε γ₀)⟩

@[inherit_doc exists_cuts]
private theorem exists_scales
    (spec : ∀ i [Ties], ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ScalesSpec ε (ok i) (B i) (scalesWith (cutWith (D i) (fix i)) (B i))) :
    ∃ᵈ (s : Tape.Source × ℕ) (c₀ : ℕ), ∀ c, c₀ ≤ c → ∀ i,
      Scales (D i) (fix i) (ok i) (B i) (asker s) (x i) (Cryptography.polyIn c (x i)) := by
  have V := variants .refl he
  obtain ⟨s, carries⟩ := exists_overSub (t := fun i => scalesWith (cutWith (D i) (fix i)) (B i)) V.dim
    (fun _ small => .share (he.le le_untoldBound) fun kept => (variants le_untoldBound.ext kept).brisk_scales
      (hB.le le_untoldBound.ext) (fun _ => h _) (fun _ => c _) (small.le Ctx.Le.refl.ext))
    fun i => (spec i 2⁻¹ (by norm_num)).calls
  obtain ⟨c₀, pairs⟩ := (V.small_scales_asked hB h c).exists_polyIn
  refine ⟨s, c₀, fun c le i => ?_⟩
  have any := spec i 2⁻¹ (by norm_num)
  have asks q o := And.intro (any.asks q o).1 (pairs c le i q o)
  refine ⟨scalesRuns_of_spec (spec i), overSub asks (carries i) any.full,
    fun ε hε γ₀ => finds_answering asks (carries i) ((spec i ε hε).right γ₀),
    fun ε hε γ₀ e he => (carries i _).2 _ _ (sub_le_self 1 (by positivity)) ?_⟩
  rw [sub_sub_cancel]
  exact (prob_answering asks (fun _ _ _ le _ => le)
    (L := fun q => {μ | ok i q.1 q.2 → μ.prob {a | ¬Correct ε γ₀ q.1 q.2 a} ≤ e}) _).trans
    ((spec i ε hε).prob γ₀ e _ fun q hq _ μ hμ => hμ hq)

end

/-- The inputs of Corollary 4.6: the variables `n`, `B` and the hypotheses `two_le`, `indep` of `DilateReduce`. -/
derive_inputs BasisInput of (DilateReduce (asker _) (asker _) _) at Cuts named two_le indep omitting d

/-- The inputs of Theorem 4.5. -/
private structure BasisInputAt : Type extends BasisInput where
  d : ℚ
  pos : 0 < d

/-- Theorem 4.5 and Corollary 4.6, with the programs as data. -/
theorem exists_dilateReduce :
    ∃ᵈ (s₁ : Tape.Source × ℕ) (s₂ : Tape.Source × ℕ) (c : ℕ), DilateReduce (asker s₁) (asker s₂) c := by
  have in₁ := Poly.given (x := fun i : BasisInputAt => (UnaryNumber.mk i.n, i.B, i.d))
  have in₂ := Poly.given (x := fun i : BasisInput => (UnaryNumber.mk i.n, i.B))
  obtain ⟨s₁, c₁, cuts⟩ := exists_cuts (cls := fun _ => ⊤) in₁.fst
    (fun _ hn => variants_dil hn fun _ => BasisInput.two_le _) in₁.snd.fst (·.indep) (fun _ => trivial) in₁.snd.snd
    (·.pos) fun i _ _ hε => cut_spec i.two_le hε.1 hε.2 i.indep i.pos
  obtain ⟨s₂, c₂, scales⟩ := exists_scales (cls := fun _ => ⊤) in₂.fst
    (fun _ hn => variants_dil hn fun _ => BasisInput.two_le _) in₂.snd (·.indep) (fun _ => trivial)
    fun i _ _ hε => scales_spec i.two_le hε.1 hε.2 i.indep
  exact ⟨s₁, s₂, c₁ + c₂, fun n B hn h =>
    ⟨fun d hd => cuts _ (by omega) ⟨⟨n, B, hn, h⟩, d, hd⟩, fun _ => scales _ (by omega) ⟨n, B, hn, h⟩⟩⟩

/-- The bases of module lattices: the variables `a`, `k`, `B` and the three hypotheses of `DilateModules`. -/
derive_inputs ModuleInput of (DilateModules (asker _) (asker _) _) at Cuts named two_le indep mod omitting d

/-- The same with a number `d`. -/
private structure ModuleInputAt : Type extends ModuleInput where
  d : ℚ
  pos : 0 < d

private theorem ModuleInput.root (i : ModuleInput) : IsRoot (2 ^ i.a) (xMatrix (2 ^ i.a) (2 ^ i.a * i.k)) :=
  isRoot_xMatrix (Nat.two_pow_pos _) (dvd_mul_right ..)

private theorem ModuleInput.variants {Γ : Ctx} {φ : Γ.ι → ModuleInput} (hN : Poly Γ fun j => 2 ^ (φ j).a)
    (hn : PolyU Γ fun j => 2 ^ (φ j).a * (φ j).k) (hX : Poly Γ fun j => xMatrix (2 ^ (φ j).a) (2 ^ (φ j).a * (φ j).k)) :
    let X j := xMatrix (2 ^ (φ j).a) (2 ^ (φ j).a * (φ j).k)
    Variants Γ (fun j => dilO (2 ^ (φ j).a) (X j)) (fun j => fixO (2 ^ (φ j).a) (X j)) (fun j => AdmissibleO (X j))
      fun j => IsMod (X j) :=
  have le j : 2 ^ (φ j).a ≤ 2 ^ (φ j).a * (φ j).k :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left (two_pos.trans_le (φ j).two_le))
  variants_dilO hn (φ · |>.two_le) (.of_le hN hn le) hX (φ · |>.root)

/-- Proposition 10.7, with the programs as data. -/
theorem exists_dilateModules :
    ∃ᵈ (s₁ : Tape.Source × ℕ) (s₂ : Tape.Source × ℕ) (c : ℕ), DilateModules (asker s₁) (asker s₂) c := by
  have in₁ := Poly.given (x := fun i : ModuleInputAt => (2 ^ i.a, UnaryNumber.mk (2 ^ i.a * i.k), i.B, i.d))
  have in₂ := Poly.given (x := fun i : ModuleInput => (2 ^ i.a, UnaryNumber.mk (2 ^ i.a * i.k), i.B))
  obtain ⟨s₁, c₁, cuts⟩ := exists_cuts (poly_xMatrix in₁.fst in₁.snd.fst)
    (fun le => ModuleInput.variants (in₁.fst.le le) (in₁.snd.fst.le le)) in₁.snd.snd.fst (·.indep) (·.mod)
    in₁.snd.snd.snd (·.pos) fun i _ _ hε => cutO_spec i.two_le hε.1 hε.2 i.root i.indep i.mod i.pos
  obtain ⟨s₂, c₂, scales⟩ := exists_scales (poly_xMatrix in₂.fst in₂.snd.fst)
    (fun le => ModuleInput.variants (in₂.fst.le le) (in₂.snd.fst.le le)) in₂.snd.snd (·.indep) (·.mod)
    fun i _ _ hε => scalesO_spec i.two_le hε.1 hε.2 i.root i.indep i.mod
  exact ⟨s₁, s₂, c₁ + c₂, _, fun a k B hn h mod =>
    ⟨fun d hd => cuts _ (by omega) ⟨⟨a, k, B, hn, h, mod⟩, d, hd⟩, fun _ => scales _ (by omega) ⟨a, k, B, hn, h, mod⟩⟩⟩

/-- The basis itself is a correct answer for large factors. -/
private theorem Bounded.correct {n : ℕ} {ε γ₀ : ℝ} {B : List (QVec n)} {d : ℚ} (h : Bounded B d)
    (large : 2 ^ n ≤ γ₀ * integerSmoothing ε) : Correct ε γ₀ B d (some (.inl B)) := by
  refine ⟨fun u hu => ⟨fam_mem_latL hu, ?_⟩, rfl⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have dim : 0 < n := (Nat.zero_le i).trans_lt (hi.trans_le h.indep.length_le)
  calc ‖fam B ⟨i, hi⟩‖ ≤ √B.length * maxGramSchmidtNorm (fam B) := h.red.size.norm_le _
    _ ≤ √n * (√2 ^ (n - 1) * d) := by gcongr; exacts [h.indep.length_le, h.le]
    _ ≤ 2 ^ n * d := by logs
    _ ≤ _ := by rw [← mul_assoc]; gcongr

/-- PAPER. A witness for P02 Theorem 4.5 (c) and Proposition 10.7: the subroutines exist for large factors. -/
theorem answersExist : ∀ (n c : ℕ) (ε γ₀ : ℝ), 2 ^ n ≤ γ₀ * integerSmoothing ε →
    (Answering (n := n) ε γ₀ Admissible c).Total ∧ ∀ X : QMat n, (Answering ε γ₀ (AdmissibleO X) c).Total :=
  fun _ _ _ _ large =>
    ⟨fun q hq => ⟨.inl q.1, hq.1.bounded.correct large⟩, fun _ q hq => ⟨.inl q.1, hq.1.toBounded.correct large⟩⟩

/-! ## (10.1) and Lemma 10.4 for the matrix of `x` -/

/-- PAPER. P02 (10.1), for `N = 2^a` and `n = N d`. -/
theorem isMod_smoothTerm {a d : ℕ} {ε s : ℝ} {M : Submodule ℤ (Vec (Fin (2 ^ a * d)))} (hε : 0 < ε) (hε' : ε < 1)
    (hM : IsDiscreteLattice M) (mod : IsMod (xMatrix (2 ^ a) _) M) (hs : 0 < s) :
    IsMod (xMatrix (2 ^ a) _) (smoothTerm ε M s) :=
  mod.smoothTerm (isRoot_xMatrix (Nat.two_pow_pos a) (dvd_mul_right ..)) hM hε hε' hs

open scoped InnerProductSpace in
/-- PAPER. P02 Lemma 10.4, for `N = 2^e` and `n = N d`. -/
theorem dilO_xMatrix {e d : ℕ} {a : Vec (Fin (2 ^ e * d))} (ha : a ≠ 0) :
    let x := xMatrix (2 ^ e) (2 ^ e * d); let D := dilO (2 ^ e) (matR x) a.ofLp
    Commute D (matR x) ∧ (∀ y, ‖y‖ ≤ ‖lin D y‖ ∧ ‖lin D y‖ ≤ 2 * ‖y‖) ∧
      (∀ M, IsDiscreteLattice M → IsMod x M →
        (1 + ‖(linearSpan M).starProjection a‖ ^ 2 / ‖a‖ ^ 2) * covolume M ≤ covolume (linearImage (lin D) M)) ∧
      ∀ W θ, IsInv x W → (∀ w ∈ W, |⟪a, w⟫_ℝ| ≤ θ * ‖a‖ * ‖w‖) → ∀ w ∈ W, ‖lin D w‖ ^ 2 ≤ (1 + 3 * θ ^ 2) * ‖w‖ ^ 2 :=
  dilO_spec (isRoot_xMatrix (Nat.two_pow_pos e) (dvd_mul_right ..)) ha

end P02

end QL

/-! ## Proposition 6.5, Theorems 6.6 and 8.3 in their trusted forms -/

namespace QL.P02

open Common Alg End

/-- PAPER. P02 Proposition 6.5, for all choices that Algorithm 6.4 leaves open; the text makes such choices. The number
`i` starts below `n` and falls in each round, so that step 2 is reached at most `n` times. -/
theorem iteratedTrials :
    ∀ (n J : ℕ) (ε : ℝ) (b P κ K η d : ℚ) (B : List (QVec n)), TrialParams n ε b P κ K → integerSmoothing ε ≤ η →
      η ≤ 2 * integerSmoothing ε → Admissible B d → let s₀ := P * η * d
      let reached good := Relation.ReflTransGen (fun x x' => StepTwo J b κ s₀ good x (.inl x')) (B, startIdx B (b * s₀))
      let good B s o := PhaseGood ε P κ B s ((meanQ o).map Rat.cast) (Set.range (fam (listQ o)))
      (∀ l, ((B, startIdx B (b * s₀)) :: l).IsChain (fun x x' => StepTwo J b κ s₀ ⊤ x (.inl x')) → l.length + 1 ≤ n) ∧
      (∀ x, reached ⊤ x → TrialPair b x.1 (2 ^ x.2 * s₀) ∧ x.2 < n ∧
        ∀ x', StepTwo J b κ s₀ ⊤ x (.inl x') → x'.2 < x.2) ∧
        (∀ x a, reached good x → StepTwo J b κ s₀ good x (.inr a) → Correct ε (2 * b * P) B d a) ∧
        ∀ B i (o : List (QOut n)), (passNext κ B i o).Sure ⊤ (PassCase κ B i o) := by
  intro n J ε b P κ K η d B hp hη hη' adm s₀ reached good
  have next {g x x'} (h : PassInv b s₀ (latL B) x) (o : StepTwo J b κ s₀ g x (.inl x')) :
      PassInv b s₀ (latL B) x' ∧ x'.2 < x.2 :=
    have ⟨_, runs, _, e⟩ := o
    h.next hp.b_pos (out_runTrials runs) e
  have inv {g x} (r : reached g x) : PassInv b s₀ (latL B) x := by
    induction r with
    | refl => exact passInv_start hp hη adm.bounded
    | tail _ o ih => exact (next ih o).1
  have rounds {l x} (h : PassInv b s₀ (latL B) x)
      (chain : (x :: l).IsChain fun x x' => StepTwo J b κ s₀ ⊤ x (.inl x')) : l.length ≤ x.2 := by
    induction l generalizing x with
    | nil => exact Nat.zero_le _
    | cons _ _ ih =>
      obtain ⟨o, chain⟩ := List.isChain_cons_cons.1 chain
      exact (ih (next h o).1 chain).trans_lt (next h o).2
  have start := passInv_start hp hη adm.bounded
  refine ⟨fun _ chain => (rounds start chain).trans_lt start.lt,
    fun x r => ⟨(inv r).pair, (inv r).lt, fun _ o => (next (inv r) o).2⟩, fun x a r ⟨o, runs, phase, e⟩ => ?_,
    fun _ _ _ _ => passCase (two_pos.trans_le hp.two_le)⟩
  exact passNext_correct hp hη adm.bounded hη' (inv r).pair (inv r).lat (out_runTrials runs) phase e

/-! ### Programs over trials -/

/-- Outputs of the form of Theorem 6.6 and of size at most `u`, and the output that stands for no answer. -/
@[expose] def formAns (n : ℕ) (b : ℚ) (u : ℕ) : AllowedAnswers (trialSig n) :=
  fun q o => (TrialPair b q.1 q.2 → trialAns b q o) ∧ (leafCount o ≤ u ∨ o = (0, none))

/-- The same as answers of the oracle. -/
@[expose] def formAsk (n : ℕ) (b : ℚ) (u : ℕ) : AllowedAnswers (askSig (List (QVec n) × ℚ) fun _ => QOut n) :=
  fun q o => ∀ y ∈ o, (TrialPair b q.1 q.2 → trialAns b q y) ∧ leafCount y ≤ u

/-- A run of the trial as a query. -/
abbrev askTrial {n : ℕ} (q : (trialSig n).Query) : Alg (askSig (List (QVec n) × ℚ) fun _ => QOut n) (QOut n) :=
  (Alg.ask (S := askSig _ fun _ => QOut n) q).bind fun o => .pure (o.getD (0, none))

theorem monotone_formAsk {n : ℕ} {b : ℚ} : Monotone (formAsk n b) :=
  fun _ _ le _ _ form y read => (form y read).imp_right (·.trans le)

theorem sure_askTrial {n u : ℕ} {b : ℚ} (q) : (askTrial q).Sure (formAsk n b u) (formAns n b u q) := by
  rintro _ ⟨_ | y, form, rfl⟩
  exacts [⟨fun _ => nofun, .inr rfl⟩, (form _ rfl).imp_right .inl]

/-- One program for a family of texts over trials, in time polynomial in a number above `s i`. -/
theorem exists_overTrials {ι : Type} {n s : ι → ℕ} {b : ι → ℚ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {t : ∀ i, Alg (trialSig (n i)) (γ i)}
    (hn : PolyU (untoldBound s x) (n ·.1)) (h : SmallAns (untoldBound s x) (fun p => formAns (n p.1) (b p.1) p.2) →
      Brisk (untoldBound s x) (fun p => formAns (n p.1) (b p.1) p.2) fun p => t p.1) :
    ∃ᵈ P : Tape.Source × ℕ, ∀ i (v : ℕ), s i < v →
      (askTrials (t i)).wp ((Laws.on (⨆ u, formAsk (n i) (b i) u)).fn 1) 0 0 ≠ ⊤ →
      ∀ L, Allowed (formAsk (n i) (b i)) (askTrials (t i)) L → ConversesWith (asker P) v (x i) (askTrials (t i)) L := by
  have zero : Poly (untoldBound s x) fun p => ((0, none) : QOut (n p.1)) := by poly
  have bound : PBd (untoldBound s x) (·.2) := pbd_untold.of_le fun _ => Nat.le_add_left ..
  have text := h (.of_le (bound.max zero.2) fun _ _ ⟨_, form⟩ =>
    le_max_iff.2 (form.2.imp_right (congrArg leafCount · |>.le)))
  have asked : Brisk ((untoldBound s x).query (fun p => trialSig (n p.1)) fun p =>
      (t p.1).Asked (formAns (n p.1) (b p.1) p.2)) (fun p => formAsk (n p.1.1) (b p.1.1) p.1.2)
      fun p => askTrial p.2.1 := by
    refine .bind (.ask Poly.var (.of_le (bound.weaken.add (.const 2)) ?_)) (.pure ?_)
    · rintro p (_ | y) form
      exacts [Nat.le_add_left .., (Nat.add_comm ..).le.trans (Nat.add_le_add_right (form y rfl).2 2)]
    · poly
  have dim : PolyEnum ((untoldBound s x).all fun p => List (QVec (n p.1)) × ℚ) fun p => Fin (n p.1.1) := .fin hn.weaken
  exact (exists_converser (ans := fun i => formAsk (n i) (b i))
    (text.subst asked (fun _ q _ => sure_askTrial q) fun _ _ => trivial)
    ((PolyDec.matrix dim dim .rat).prod (PolyDec.pi dim .rat).option) (fun _ => monotone_formAsk)
    fun _ _ => nofun).imp
    fun P carries i v large calls L allowed => (carries i v L (mod_cast large) allowed).imp_right (· calls)

section
variable {n s c Q : ℕ} {b : ℚ} {α γ : Type} [Enc α] {Pr : BitwiseOracleProgram} {x : α} {t : Alg (trialSig n) γ}
  (asks : t.Asks (trialAns b) fun q => TrialPair b q.1 q.2 ∧ leafCount q ≤ c)
include asks

/-- Oracles that answer the short pairs as arbitrary procedures do. -/
private theorem allowed {L : OracleClass (List (QVec n) × ℚ) fun _ => QOut n}
    (hL : ∀ q, (Procedures n b c).IsInstance q →
      ∀ μ ∈ L q, ∀ o ∈ μ.support, ∃ y ∈ o, (Procedures n b c).IsSolution q y) :
    Allowed (formAsk n b) (askTrials t) L := fun u q asked μ hμ o possible short => by
  have pairs : t.Asks (formAns n b u) (Procedures n b c).IsInstance := fun q o =>
    asks q ((mono_of_asked fun q asked _ form => form.1 (asks q asked).1).2 q o)
  have queries : (askTrials t).Asks (formAsk n b u) (Procedures n b c).IsInstance :=
    .subst_asked (fun q _ => sure_askTrial q) fun q o => .bind (.ask (pairs q o)) fun _ _ => .pure
  obtain ⟨y, rfl, form⟩ := hL q (queries q asked) μ hμ o possible
  rintro _ ⟨⟩
  exact ⟨fun _ => form, (leafCount_le_length_bitsOf y).trans (short y rfl)⟩

private theorem overTrials [Enc γ] {ε P κ K η diff J form trial good}
    (h : (askTrials t).wp ((Laws.on (⨆ u, formAsk n b u)).fn 1) 0 0 ≠ ⊤ →
      ∀ L, Allowed (formAsk n b) (askTrials t) L → ConversesWith Pr s x (askTrials t) L)
    (spec : FromTrials ε b P κ K η (fun q => TrialPair b q.1 q.2) diff J t form good) (hη : η ≤ 2 * integerSmoothing ε)
    (le : 9 * n ^ 5 * J ≤ Q) (law : ∀ q ν, trial q.1 q.2 (realLaw ν) → ν ∈ trialLaws n ε b P κ K diff q) :
    OverTrials Pr s x t b c Q trial good := by
  have runs := spec.runs.trans (Nat.cast_le.2 le)
  let form' : AllowedAnswers (trialSig n) := fun q o => TrialPair b q.1 q.2 → trialAns b q o
  have sure q : (askTrial q).Sure (⨆ u, formAsk n b u) (form' q) := fun o out =>
    have ⟨_, out⟩ := ((eventually_of_iSup monotone_formAsk).1 o out).exists
    (sure_askTrial q o out).1
  have calls : (askTrials t).wp ((Laws.on (⨆ u, formAsk n b u)).fn 1) 0 0 ≤ Q :=
    (wp_subst_le_on (good_on ..) (fun q _ => sure q) (T := 1) (fun q _ => wp_ask_le ..) 0).trans
      (le_trans (wp_mono_fn (good_on ..) le_rfl fun q asked _ => Laws.fn_mono
        (fun μ hμ o mem => hμ o mem (asks q asked).1) le_rfl) runs)
  replace h := h (ne_top_of_le_ne_top (ENNReal.natCast_ne_top Q) calls)
  have any := h _ <| allowed asks (L := (Procedures n b c).spec 1) fun q hq μ hμ o mem =>
    PMF.mem_of_one_le_pr (A := {o | ∃ y ∈ o, (Procedures n b c).IsSolution q y}) (hμ hq) mem
  have exist : (Procedures n b c).Total := fun _ _ => ⟨(0, none), nofun⟩
  refine ⟨fun T trials => ?_, callsAtMost runs asks, fun T trials => ⟨⟨fun _ => ⟨_, fun _ => rfl⟩⟩, ?_⟩, any.1,
    ⟨exist.spec, any.2 _ _ le_rfl ((prob_eq_zero fun _ _ => not_not.2 trivial).trans_le zero_le)⟩, exist⟩ <;>
    obtain ⟨ν, dist, likely⟩ := spec.finds hη T fun q pair => law q _ (trials _ _ pair)
  · exact likely.trans_eq dist.chance.symm
  let L : OracleClass (List (QVec n) × ℚ) fun _ => QOut n := fun q => {μ | leafCount q ≤ c → μ = (T q).map some}
  have lawful : Allowed (formAsk n b) (askTrials t) L := allowed asks fun q hq μ hμ o mem => by
    obtain ⟨y, possible, rfl⟩ := (PMF.mem_support_map_iff ..).1 (hμ hq.2 ▸ mem)
    exact ⟨y, rfl, (law q _ (trials _ _ hq.1)).1.trialAns possible⟩
  have same : (askTrials t).Dist L ν := by
    refine dist.subst fun q asked => ?_
    have pair := asks q ((mono_of_asked fun q asked o ⟨_, e, mem⟩ =>
      (law q _ (trials _ _ (asks q asked).1)).1.trialAns (e ▸ mem)).2 q asked)
    have only : L q = {(T q).map some} := by simp [L, pair.2]
    exact ((Law.ask (S := askSig _ fun _ => QOut n) only).map _).congr ((PMF.map_comp ..).trans (PMF.map_id _))
  refine (h L lawful).2 _ _ (by simp) ((same.prob _).trans_le (ENNReal.ofReal_le_ofReal ?_))
  exact (ν.pr_compl {y | good y}).trans_le (sub_le_sub_left likely 1)

end

private theorem poly_numbers {Γ : Ctx} {b P κ K η : Γ.ι → ℚ} (h : Poly Γ fun i => (b i, P i, κ i, K i, η i)) :
    Poly Γ b ∧ Poly Γ P ∧ Poly Γ κ ∧ Poly Γ K ∧ Poly Γ η := by poly

private theorem bd_untold {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {s r : ι → ℕ} {x : ∀ i, α i}
    (le : ∀ i, r i ≤ s i) : PBd (untoldBound s x) (r ·.1) :=
  pbd_untold.of_le fun _ => (le _).trans (Nat.le_add_right ..)

/-- The bounds for the numbers of runs are polynomials in the sum `s` of the numbers. -/
private theorem runs_le {n K k p s J c : ℕ} (two : 2 ≤ n) (sum : n + K + k + p = s)
    (le : J ≤ 14 * phaseC * n ^ 6 * K ^ 2 * k ^ 2 + stepC * (4 * p + 13 * n) * k) : 9 * n ^ 5 * J ≤ s ^ (c + 40) := by
  have two_le : 2 ≤ s := by omega
  have const : 9 * (14 * phaseC + 17 * stepC) ≤ s ^ 25 := (Nat.pow_le_pow_left two_le 25).trans' (by decide)
  calc _ ≤ 9 * s ^ 5 * (14 * phaseC * s ^ 6 * s ^ 2 * s ^ 2 + stepC * (4 * s + 13 * s) * s ^ 9) := by
        grw [le, ← Nat.le_self_pow (by decide : 9 ≠ 0) s]
        gcongr <;> omega
    _ = 9 * (14 * phaseC + 17 * stepC) * s ^ 15 := by ring
    _ ≤ s ^ 25 * s ^ 15 := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

derive_inputs MinimaInput at OverTrials named params le_η _ indep full in
/-- Theorem 6.6, with the program as data; `MinimaInput` gathers the variables and hypotheses of the statement. -/
theorem exists_filtrationFromTrials : ∃ᵈ (s : Tape.Source × ℕ) (c : ℕ), FiltrationFromTrials (asker s) c := by
  let x (i : MinimaInput) := (i.B, i.b, i.P, i.κ, i.K, i.η)
  let sum (i : MinimaInput) := ⌈i.K⌉₊ + ⌈i.κ⁻¹⌉₊
  have variants {Γ : Ctx} {φ : Γ.ι → MinimaInput} (hB : Poly Γ fun j => (φ j).B) :=
    variants_dil (hB.un_length.congr fun j => congrArg UnaryNumber.mk (φ j).full) fun j => (φ j).params.two_le
  have hx : Poly (untoldBound sum x) fun p => x p.1 := poly_untold
  obtain ⟨hb, hP, hκ, hK, hη⟩ := poly_numbers hx.snd
  obtain ⟨s, carries⟩ := exists_overTrials (n := (·.n)) (s := sum) (b := (·.b)) (x := x)
    (t := fun i => fromTrials i.b i.P i.κ i.K i.η i.B) (variants hx.fst).dim
    ((variants hx.fst).brisk_fromTrials hb hP hη (·.1.le_η) (·.1.params) hx.fst (·.1.indep)
      (fun _ => trivial) hκ hK (bd_untold fun _ => Nat.le_add_right ..) (bd_untold fun _ => Nat.le_add_left ..)
      fun _ _ _ pair _ form => form.1 pair)
  have input := Poly.given (x := x)
  obtain ⟨hb, hP, -, -, hη⟩ := poly_numbers input.snd
  obtain ⟨c, pairs⟩ := ((variants input.fst).small_fromTrials_asked hb hP hη (·.le_η) (·.params) input.fst (·.indep)
    fun _ => trivial).exists_polyIn
  refine ⟨s, c + 40, fun n ε b P κ K η B hp hη hη' h len => ?_⟩
  let i : MinimaInput := input%
  have spec := fromTrials_spec (diff := False) hp hη h
  have large : sum i < n + ⌈K⌉₊ + ⌈1 / κ⌉₊ := by
    have := hp.two_le
    simp only [sum, i, one_div]
    omega
  refine overTrials (fun q o => ⟨spec.asks q o, pairs _ (by omega) i q o⟩) (carries i _ large) spec hη' ?_
    fun _ _ trial => ⟨trial, False.elim⟩
  have J_le := trialJ_le (one_le_two.trans hp.two_le) (κ := κ) (K := K) (mod_cast hp.kappa_pos)
    (zero_le_one.trans (mod_cast hp.one_le_K))
  rw [one_div]
  exact runs_le (p := 0) hp.two_le rfl (J_le.trans le_self_add)

derive_inputs ClosestInput at OverTrials named params le_η _ indep _ in
/-- Theorem 8.3, with the program as data; `ClosestInput` gathers the variables and hypotheses of the statement. -/
theorem exists_closestFromTrials : ∃ᵈ (s : Tape.Source × ℕ) (c : ℕ), ClosestFromTrials (asker s) c := by
  let x (i : ClosestInput) := (i.B, i.t, i.b, i.P, i.κ, i.K, i.η)
  let sum (i : ClosestInput) := ⌈i.K⌉₊ + ⌈i.κ⁻¹⌉₊ + ⌈i.b * i.P * i.η⌉₊
  have hx : Poly (untoldBound sum x) fun p => x p.1 := poly_untold
  obtain ⟨hb, hP, hκ, hK, hη⟩ := poly_numbers hx.snd.snd
  have parts i : ⌈i.K⌉₊ ≤ sum i ∧ ⌈i.κ⁻¹⌉₊ ≤ sum i ∧ ⌈i.b * i.P * i.η⌉₊ ≤ sum i := by
    simp only [sum]
    omega
  obtain ⟨s, carries⟩ := exists_overTrials (n := (·.k + 1)) (s := sum) (b := (·.b)) (x := x)
    (t := fun i => closest i.b i.P i.κ i.K i.η i.B i.t) hx.snd.fst.enum_of_fun.un.un_succ
    (brisk_closest hb hP hη (·.1.le_η) hx.fst hx.snd.fst (·.1.params) (·.1.indep)
      hκ hK (bd_untold fun i => (parts i).1) (bd_untold fun i => (parts i).2.1) (bd_untold fun i => (parts i).2.2)
      fun _ _ _ pair form => form.1 pair)
  have input := Poly.given (x := x)
  obtain ⟨hb, hP, -, -, hη⟩ := poly_numbers input.snd.snd
  obtain ⟨c, pairs⟩ :=
    (small_closest_asked hb hP hη (·.le_η) input.fst input.snd.fst (·.params) (·.indep)).exists_polyIn
  refine ⟨s, c + 40, fun k ε b P κ K η B t hp hη hη' h len => ?_⟩
  let i : ClosestInput := input%
  have spec := closest_spec (t := t) hp hη h len
  have large : sum i < k + 1 + ⌈K⌉₊ + ⌈1 / κ⌉₊ + ⌈b * P * η⌉₊ := by
    simp only [sum, i, one_div]
    omega
  refine overTrials (fun q o => ⟨spec.asks q o, pairs _ (by omega) i q o⟩) (carries i _ large) spec hη' ?_
    fun _ _ trial => ⟨trial.1, fun _ => trial.2⟩
  have J_le := closestJ_le (b := b) (P := P) (η := η) (κ := κ) (K := K) k.succ_pos (mod_cast hp.kappa_pos)
    (zero_le_one.trans (mod_cast hp.one_le_K))
  rw [one_div]
  exact runs_le hp.two_le rfl J_le

/-- The pairs and the number of runs in Theorem 6.6, for the text. -/
theorem exists_asked_fromTrials : ∃ c, ∀ (n : ℕ) (ε : ℝ) (b P κ K η : ℚ) (B : List (QVec n)),
    TrialParams n ε b P κ K → integerSmoothing ε ≤ η → Indep B → B.length = n →
    ((fromTrials b P κ K η B).Asks (trialAns b) fun q =>
      TrialPair b q.1 q.2 ∧ leafCount q ≤ Cryptography.polyIn c (B, b, P, κ, K, η)) ∧
    (fromTrials b P κ K η B).wp ((Laws.on (trialAns b)).fn 1) 0 0 ≤ ((n + ⌈K⌉₊ + ⌈1 / κ⌉₊) ^ c : ℕ) := by
  have input := Poly.given (x := fun i : MinimaInput => (i.B, i.b, i.P, i.κ, i.K, i.η))
  obtain ⟨hb, hP, -, -, hη⟩ := poly_numbers input.snd
  obtain ⟨c, pairs⟩ := ((variants_dil (input.fst.un_length.congr fun j => congrArg UnaryNumber.mk j.full)
    fun j => j.params.two_le).small_fromTrials_asked hb hP hη (·.le_η) (·.params) input.fst (·.indep)
    fun _ => trivial).exists_polyIn
  refine ⟨c + 40, fun n ε b P κ K η B hp hη h len => ?_⟩
  have spec := fromTrials_spec (diff := False) hp hη h
  refine ⟨fun q o => ⟨spec.asks q o, pairs _ (by omega) input% q o⟩, spec.runs.trans (Nat.cast_le.2 ?_)⟩
  rw [one_div]
  exact runs_le (p := 0) hp.two_le rfl ((trialJ_le (one_le_two.trans hp.two_le) (mod_cast hp.kappa_pos)
    (zero_le_one.trans (mod_cast hp.one_le_K))).trans le_self_add)

/-- The same in Theorem 8.3. -/
theorem exists_asked_closest : ∃ c, ∀ (k : ℕ) (ε : ℝ) (b P κ K η : ℚ) (B : List (QVec k)) (t : QVec k),
    TrialParams (k + 1) ε b P κ K → integerSmoothing ε ≤ η → Indep B → B.length = k →
    ((closest b P κ K η B t).Asks (trialAns b) fun q =>
      TrialPair b q.1 q.2 ∧ leafCount q ≤ Cryptography.polyIn c (B, t, b, P, κ, K, η)) ∧
    (closest b P κ K η B t).wp ((Laws.on (trialAns b)).fn 1) 0 0 ≤
      ((k + 1 + ⌈K⌉₊ + ⌈1 / κ⌉₊ + ⌈b * P * η⌉₊) ^ c : ℕ) := by
  have input := Poly.given (x := fun i : ClosestInput => (i.B, i.t, i.b, i.P, i.κ, i.K, i.η))
  obtain ⟨hb, hP, -, -, hη⟩ := poly_numbers input.snd.snd
  obtain ⟨c, pairs⟩ :=
    (small_closest_asked hb hP hη (·.le_η) input.fst input.snd.fst (·.params) (·.indep)).exists_polyIn
  refine ⟨c + 40, fun k ε b P κ K η B t hp hη h len => ?_⟩
  have spec := closest_spec (t := t) hp hη h len
  refine ⟨fun q o => ⟨spec.asks q o, pairs _ (by omega) input% q o⟩, spec.runs.trans (Nat.cast_le.2 ?_)⟩
  rw [one_div]
  exact runs_le hp.two_le rfl (closestJ_le k.succ_pos (mod_cast hp.kappa_pos)
    (zero_le_one.trans (mod_cast hp.one_le_K)))

end QL.P02
