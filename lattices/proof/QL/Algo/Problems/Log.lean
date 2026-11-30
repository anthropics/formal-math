/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Classical
import QL.Algo.Lattice.Data.Size

/-! # Probabilities for texts with an oracle that draws its answer and its next state -/

public section

open scoped ENNReal

namespace QL.Common

open Alg

variable {I ω α γ : Type} {O : I → Type} {step : ω → ∀ x : I, PMF (Option (O x) × ω)} {m : ω} {t : Alg (Ask I O) α}
  {P Q : α → Prop} {𝒮 𝒮' : Set (RandomFunction I O)} {e e' : ℝ}

variable (step m) in
/-- The oracle in the state `m`. -/
@[expose] noncomputable def stateOrc : RandomFunction I O := fun x => (step m x).map (·.1)

variable (step m) in
/-- In the state `m`, the output of `t` has the distribution `ν`. -/
@[expose] def StLaw (t : Alg (Ask I O) α) (ν : PMF α) : Prop := ∀ f, t.wp (logFn step) 0 f m ≤ ∑' a, ν a * ⨆ m', f a m'

open Classical in
variable (step) in
/-- The probability that the output of `t`, started in the state `m`, satisfies `P`. -/
@[expose] noncomputable def probT (t : Alg (Ask I O) α) (P : α → Prop) (m : ω) : ℝ≥0∞ :=
  t.wp (logFn step) 0 (fun a _ => if P a then 1 else 0) m

theorem probT_pure {a : α} {x} (h : ¬P a) : probT step (.pure a) P m ≤ x := (ite_eq_right h).trans_le zero_le

theorem probT_map_le {g : α → γ} {P : γ → Prop} (h : ∀ a, P (g a) → Q a) :
    probT step (t.bind fun a => .pure (g a)) P m ≤ probT step t Q m :=
  wp_mono_apply (t := t) good_kernel (fun a _ _ => by by_cases c : P (g a) <;> simp [c, h a]) m

theorem StLaw.pure (a : α) : StLaw step m (.pure a) (PMF.pure a) := fun f =>
  (le_iSup (f a) m).trans (PMF.tsum_pure_mul a fun a => ⨆ m', f a m').ge

theorem StLaw.map {ν : PMF α} (h : StLaw step m t ν) (g : α → γ) :
    StLaw step m (t.bind fun a => .pure (g a)) (ν.map g) := fun f =>
  (h fun a => f (g a)).trans_eq (ν.tsum_map_mul g fun c => ⨆ m', f c m').symm

/-- Coins do not change the state. -/
theorem StLaw.bind {L : Laws (askSig I O)} {μ : PMF α} {k : α → Alg (Ask I O) γ} {κ : α → PMF γ}
    (hd : t.Dist (Laws.fair.add L) μ) (no : t.Asks ⊤ (Sum.elim ⊤ ⊥)) (h : ∀ a ∈ μ.support, StLaw step m (k a) (κ a)) :
    StLaw step m (t.bind k) (μ.bind κ) := fun f => by
  have stays : (t.bind k).wp (logFn step) 0 f m ≤
      t.wp ((Laws.fair.add L).fn 0) 0 fun a => (k a).wp (logFn step) 0 f m := by
    refine wp_le_of_inv (t := t) (g := fun a => (k a).wp (logFn step) 0 f m) (· = m) (Laws.good_top _ 0) ?_
      (fun _ _ _ e => e ▸ le_rfl) rfl
    rintro (n | x) asked F _ rfl
    · refine (logFn_inl ..).trans_le (le_trans ?_ (Laws.le_fn (L := Laws.fair.add L) (q := .inl n) rfl))
      simp only [iSup_iSup_eq_left, Pi.zero_apply, zero_add]
      rfl
    · exact (no _ asked).elim
  refine stays.trans ((hd _).trans_le ?_)
  rw [PMF.tsum_bind_mul]
  exact PMF.tsum_mul_mono fun a ha => h a ha f

theorem StLaw.query (x : I) : StLaw step m (query x) (stateOrc step m x) := fun f =>
  (ENNReal.tsum_le_tsum fun z : Option (O x) × ω => mul_le_mul_right (le_iSup (f z.1) z.2) _).trans_eq
    ((step m x).tsum_map_mul (·.1) fun c => ⨆ m', f c m').symm

open Classical in
private theorem le_pr {μ : PMF α} {x : ℝ} (hx : x ≤ 1)
    (h : ∑' a, μ a * @ite _ (¬P a) (propDecidable _) 1 0 ≤ .ofReal (1 - x)) : x ≤ μ.prob {a | P a} := by
  have compl : μ.prob {a | ¬P a} = 1 - μ.prob {a | P a} := μ.pr_compl {a | P a}
  rw [@PMF.tsum_mul_ite _ μ (¬P ·) fun _ => propDecidable _, ENNReal.ofReal_le_ofReal_iff (by linarith), compl] at h
  linarith

private theorem probT_le_one : probT step t P m ≤ 1 := by
  obtain ⟨_, total, law⟩ := exists_weights_kernel _ t m
  refine (law _).trans_le (le_trans (ENNReal.tsum_le_tsum fun _ => mul_le_of_le_one_right' ?_) total)
  split <;> simp

theorem _root_.QL.Alg.Ends.query (x : I) : Ends (.ofKernel (logKernel step)) (query x) := fun m =>
  ((tsum_congr fun _ => mul_one _).trans (step m x).tsum_coe).ge

/-- A text that only uses coins and has a distribution. -/
theorem _root_.QL.Alg.Ends.inl {t : Alg coinSig α} {μ : PMF α} (h : t.Dist .fair μ) :
    Ends (.ofKernel (logKernel step)) t.inl := fun m => by
  have total : t.wp (Laws.fair.fn 0) 0 (fun _ => 1) = 1 := by simp [h _, μ.tsum_coe]
  rw [wp_inl]
  refine total.ge.trans (wp_le_map (ans := ⊤) (E := fun n => logFn step (.inl n)) (φ := (· m))
    ⟨fun n => (good_kernel (K := logKernel step)).1 (.inl n)⟩ (fun _ _ le => le m) (fun _ => le_rfl)
    (fun n _ f g le => ?_) fun _ _ => le_rfl)
  refine (Law.ask (S := coinSig) (q := n) rfl f).trans_le (le_trans ?_ (logFn_inl ..).ge)
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (le a trivial) _

/-- In each state, a text that ends is an oracle. -/
theorem _root_.QL.Alg.Ends.exists_stLaw (h : Ends (.ofKernel (logKernel step)) t) (m : ω) : ∃ ν, StLaw step m t ν ∧
    ∀ (P : α → Prop) (x : ℝ), x ≤ 1 → probT step t (¬P ·) m ≤ .ofReal (1 - x) → x ≤ ν.prob {a | P a} := by
  obtain ⟨joint, law⟩ := exists_law_kernel (h m)
  refine ⟨joint.map (·.1), fun f => (law f).trans_le (le_trans ?_ (joint.tsum_map_mul ..).ge), fun P x hx fails =>
    le_pr hx ((joint.tsum_map_mul ..).trans_le ((law _).ge.trans fails))⟩
  exact ENNReal.tsum_le_tsum fun z => mul_le_mul_right (le_iSup (f z.1) z.2) _

/-- A query, followed by a text that fails with probability at most `e` if the answer lies in `A`. -/
theorem probT_query_le {x : I} {k : Option (O x) → Alg (Ask I O) α} {A : Set (Option (O x))} (he : 0 ≤ e)
    (h : ∀ o ∈ A, ∀ m, probT step (k o) P m ≤ .ofReal e) :
    probT step ((query x).bind k) P m ≤ .ofReal (1 - (stateOrc step m x).prob A * (1 - e)) := by
  set μ := stateOrc step m x
  have split o : μ o * ⨆ m', probT step (k o) P m' ≤ A.indicator μ o * .ofReal e + Aᶜ.indicator μ o := by
    by_cases mem : o ∈ A
    · simpa [mem] using mul_le_mul_right (iSup_le (h o mem)) _
    · simpa [mem] using mul_le_of_le_one_right' (iSup_le fun _ => probT_le_one)
  calc _ ≤ ∑' o, μ o * ⨆ m', probT step (k o) P m' := StLaw.query x _
    _ ≤ ∑' o, (A.indicator μ o * .ofReal e + Aᶜ.indicator μ o) := ENNReal.tsum_le_tsum split
    _ = .ofReal (μ.prob A) * .ofReal e + .ofReal (μ.prob Aᶜ) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.ofReal_pr, PMF.ofReal_pr, PMF.toOuterMeasure_apply,
          PMF.toOuterMeasure_apply]
    _ = .ofReal (μ.prob A * e + μ.prob Aᶜ) := by
        rw [ENNReal.ofReal_add (mul_nonneg (PMF.pr_nonneg ..) he) (PMF.pr_nonneg ..),
          ENNReal.ofReal_mul (PMF.pr_nonneg ..)]
    _ = _ := by
      rw [PMF.pr_compl]
      congr 1
      ring

/-- Each call is answered by a text whose distribution in every state is one of `L`. -/
theorem probT_subst_le {S : Interface} {t : Alg S α} {h : ∀ q, Alg (Ask I O) (S.Answer q)} {L : Laws S}
    (law : ∀ q, t.Asked L.ans q → ∀ m, ∃ ν ∈ L q, StLaw step m (h q) ν) (P : α → Prop) :
    probT step (t.subst h) P m ≤ t.prob L P := wp_subst_le_laws law _ m

/-- An oracle whose answers have laws of `L` in each state is worth at most what `L` is worth. -/
private theorem probT_le_prob {L : Laws (askSig I O)} (sub : ∀ m x, stateOrc step m x ∈ L x) :
    probT step t P m ≤ t.prob (Laws.add (S := coinSig) .fair L) P := by
  refine wp_le_of_inv (t := t) ⊤ (Laws.good _ 0) ?_ (fun _ _ _ _ => by exact le_rfl) trivial
  rintro (n | x) - F m -
  · refine (logFn_inl ..).trans_le (le_trans ?_ (Laws.le_fn (L := Laws.fair.add L) (q := .inl n) rfl))
    rw [Pi.zero_apply, zero_add]
    exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (le_iSup₂ (f := fun m' (_ : True) => F a m') m trivial) _
  · exact (StLaw.query x F).trans (le_trans (by simp; rfl) (Laws.le_fn (L := Laws.fair.add L) (q := .inr x) (sub m x)))

/-- With every oracle whose states are members of `𝒮`, the output satisfies `P` with probability at most `e`. The type
of the states lies in `Ω`; `Subsingleton` gives the stateless oracles. -/
@[expose] def Rarely (t : Alg (Ask I O) α) (𝒮 : Set (RandomFunction I O)) (P : α → Prop) (e : ℝ)
    (Ω : Type → Prop := ⊤) : Prop :=
  ∀ ω, Ω ω → ∀ step : ω → ∀ x, PMF (Option (O x) × ω), (∀ m, stateOrc step m ∈ 𝒮) → ∀ m, probT step t P m ≤ .ofReal e

namespace Rarely

variable {Ω : Type → Prop}

theorem pure {a : α} (h : ¬P a) : Rarely (.pure a) 𝒮 P e Ω := fun _ _ _ _ _ => probT_pure h

theorem map {g : α → γ} {P : γ → Prop} (h : Rarely t 𝒮 Q e Ω) (hP : ∀ a, P (g a) → Q a) (he : e ≤ e' := by rfl) :
    Rarely (t.bind fun a => .pure (g a)) 𝒮 P e' Ω :=
  fun ω hω step hs m => (probT_map_le hP).trans ((h ω hω step hs m).trans (ENNReal.ofReal_le_ofReal he))

theorem mono (h : Rarely t 𝒮 Q e Ω) (sub : 𝒮' ⊆ 𝒮) (hP : ∀ a, P a → Q a) (he : e ≤ e' := by rfl) :
    Rarely t 𝒮' P e' Ω := fun ω hω step hs => h.map (g := id) hP he ω hω step fun m => sub (hs m)

/-- A stateless oracle has one state. -/
theorem prob (h : Rarely t 𝒮 P e Ω) {𝒪 : RandomFunction I O} (mem : 𝒪 ∈ 𝒮) (one : Ω Unit := by trivial) :
    t.prob (Laws.add (S := coinSig) (S' := askSig I O) .fair 𝒪.spec) P ≤ .ofReal e := by
  refine le_trans ?_ (h Unit one (fun _ x => (𝒪 x).map (·, ())) (fun _ => ?_) ())
  · refine (wp_toT _ fun a _ => _).ge.trans (wp_mono_fn_apply good_kernel le_rfl ?_ ())
    rintro (n | x) - f ⟨⟩
    · exact (Law.ask (S := Ask I O) (q := .inl n) rfl _).trans_le (logFn_inl ..).ge
    · exact (Law.ask (S := Ask I O) (q := .inr x) rfl _).trans_le ((𝒪 x).tsum_map_mul (·, ()) fun z => f z.1 z.2).ge
  · convert mem using 1
    exact funext fun x => (PMF.map_comp ..).trans (PMF.map_id _)

end Rarely

variable [∀ x, Enc (O x)] {bd : I → ℕ} {Ω : Type → Prop}

/-- A bound for all oracles that solve `B` holds for those that are solvers in each state. -/
theorem Rarely.of_spec {B : Search I O} {p : ℝ} (h : t.prob (askLaws bd (B.spec p)) P ≤ .ofReal e) :
    Rarely t (RandomFunction.clip bd '' {𝒪 | 𝒪.Solves B p}) P e Ω := fun _ _ _ hs _ => by
  refine le_trans (probT_le_prob fun m x => ?_) h
  obtain ⟨𝒪, solves, same⟩ := hs m
  exact ⟨𝒪 x, solves x, congrFun same x⟩

theorem stepsIn_iff : StepsIn bd 𝒮 step ↔ ∀ m, stateOrc step m ∈ RandomFunction.clip bd '' 𝒮 :=
  forall_congr' fun _ => exists_congr fun _ => and_congr_right' ⟨fun h => (funext h).symm, fun h x => congrFun h.symm x⟩

/-- A text that ends after boundedly many events has a joint law of its output and the next state. -/
private theorem exists_joint (hs : StepsIn bd 𝒮 step) {E : ℕ} (h : t.events (.on (askAns bd)) ≤ E) (m : ω) :
    ∃ ρ : PMF (α × ω), ∀ f, t.wp (logFn step) 0 f m = ∑' z, ρ z * f z.1 z.2 := by
  have call q f m : logFn step q f m ≤ (Laws.on (askAns bd)).fn 1 q fun a => ⨆ (m') (_ : True), f a m' := by
    refine (hs.good.le_apply q f 0 _ (fun a o m' => ?_) m).trans_eq
      ((congrArg _ (by simp [Fn.ofKernel])).trans (add_zero _))
    refine le_trans (le_add_left ?_) ((Laws.le_fn_on (p := 1) o).trans (add_zero _).ge)
    exact le_iSup₂_of_le (f := fun m' (_ : True) => f a m') m' trivial le_rfl
  have rounds : t.wp (logFn step) 1 0 m ≤ E :=
    (wp_le_of_inv ⊤ (good_on ..) (fun q _ f m _ => call q f m) (fun _ _ _ _ => le_rfl) trivial).trans h
  exact exists_law_kernel (one_le_wp_of_rounds (ne_top_of_le_ne_top (ENNReal.natCast_ne_top E) rounds))

/-- The calls are answered by texts `s q` that solve `B` in every state of their own oracle. -/
theorem Rarely.via {J : Type} {O' : J → Type} [∀ x, Enc (O' x)] {bd' : J → ℕ} {𝒮 : Set (RandomFunction J O')}
    {B : Search I O} {p : ℝ} {s : ∀ q, Alg (Ask J O') (Option (O q))} {ok : I → Prop}
    (h : Rarely t (RandomFunction.clip bd '' {𝒪 | 𝒪.Solves B p}) P e Ω) (hp : p ≤ 1)
    (asks : t.Asks (askAns bd) (Sum.elim ⊤ ok)) (ends : ∀ q, ok q → ∃ E : ℕ, (s q).events (.on (askAns bd')) ≤ E)
    (hs : ∀ q, B.IsInstance q →
      ok q ∧ Rarely (s q) (RandomFunction.clip bd' '' 𝒮) (fun o => ¬∃ y ∈ o, B.IsSolution q y) (1 - p) Ω) :
    Rarely (t.via bd s) (RandomFunction.clip bd' '' 𝒮) P e Ω := fun ω hω step mem m => by
  have joint (m : ω) (q : I) : ∃ ρ : PMF (Option (O q) × ω), ok q →
      ∀ f, (s q).wp (logFn step) 0 f m = ∑' z, ρ z * f z.1 z.2 := by
    by_cases hq : ok q
    · exact (exists_joint (stepsIn_iff.2 mem) (ends q hq).choose_spec m).imp fun _ law _ => law
    · exact ⟨.pure (none, m), fun h => (hq h).elim⟩
  choose ρ law using joint
  have solves m : (stateOrc ρ m).Solves B p := fun q hq =>
    le_pr hp ((PMF.tsum_map_mul ..).trans_le ((law m q (hs q hq).1 _).ge.trans ((hs q hq).2 ω hω step mem m)))
  have steps : StepsIn bd {𝒪 | 𝒪.Solves B p} fun m q => (ρ m q).map (Prod.map (clip (bd q)) id) := fun m =>
    ⟨stateOrc ρ m, solves m, fun q => (PMF.map_comp ..).trans (PMF.map_comp Prod.fst (ρ m q) (clip (bd q))).symm⟩
  refine le_trans ?_ (h ω hω _ (stepsIn_iff.1 steps) m)
  rw [probT, Alg.via, wp_subst]
  refine wp_mono_fn_apply steps.good le_rfl ?_ m
  rintro (n | q) asked f m
  · exact le_rfl
  · refine ((wp_tick_apply _ m).trans (zero_add _)).trans_le (le_of_eq ?_)
    rw [wp_bind, law m q (asks (.inr q) asked)]
    exact ((ρ m q).tsum_map_mul (Prod.map (clip (bd q)) id) fun z => f z.1 z.2).symm

variable {β : Type} [Enc I] [Enc β] [Enc α] {u : ℕ} {x : β} {R : PolyOracleProgram} {p : ℝ}
  {t : Alg (Ask I O) (Option α)} {P : Option α → Prop}

/-- A program that carries out a text that rarely fails succeeds with each stateless oracle of `𝒮`. -/
theorem Carries.runs_of_rarely (h : Carries R u x bd t) (hp : p ≤ 1)
    (w : Rarely t (RandomFunction.clip bd '' 𝒮) (¬P ·) (1 - p)) {𝒪} (mem : 𝒪 ∈ 𝒮) {ok : I → Prop} {Q : ℕ∞}
    (asks : ∀ ans, t.Asks ans (Sum.elim ⊤ ok)) (count : ∀ ans, t.wp ((Laws.on ans).fn queryPrice) 0 0 ≤ Q) :
    R.Runs u x 𝒪.spec ok Q fun μ => p ≤ μ.prob {o | P o} :=
  h.runs _ _ _ _ (asks _) (count _) fun _ hμ => hμ.le_pr hp (askLaws_spec_eq_add (bd := bd) 𝒪 ▸ w.prob ⟨𝒪, mem, rfl⟩)

/-- The same for the stateful oracles whose states are members of `𝒮`. -/
theorem Carries.runsLog_of_rarely (h : Carries R u x bd t) (hp : p ≤ 1)
    (w : Rarely t (RandomFunction.clip bd '' 𝒮) (¬P ·) (1 - p)) : R.RunsLog u x 𝒮 fun μ => p ≤ μ.prob {o | P o} :=
  h.runsLog _ _ fun _ ⟨ω, step, m, hs, le⟩ => le_pr hp ((le _).trans (w ω trivial step (stepsIn_iff.1 hs) m))

end QL.Common
