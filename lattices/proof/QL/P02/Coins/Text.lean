/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Sis.Trial
import QL.P02.Trial.Perturb
import QL.Prob.Measure.Kernel
import QL.Prob.Coupling.Pmf
public import QL.Algo.Draw.Lattice.Bits
public import QL.Run.Texts.Ask
import QL.Prob.Coupling.Measure
import QL.Prob.Coupling.Lifts
import QL.Algo.Draw.Gaussian.Cont
public import QL.P02.Sis.Scheme
import QL.Prob.Measure.Interval
public import QL.Text.Alg.Course.Meets
import QL.Analysis.Matrix.Measurable
public import QLStatement.Base.Math.Coupling

/-! # Paper 2, Fact A.1 and Proposition A.4: couplings; the modified trial as an algorithm with exact draws -/

public section

open scoped ENNReal

namespace QL.P02

open MeasureTheory Set Matrix

/-! ## Fact A.1 (a) and (c) -/

/-- PAPER. P02 Fact A.1 (a), first claim. -/
theorem tv_residue {a : ℕ} (ha : 1 ≤ a) (p : ℕ) :
    ((uniformBelow (2 ^ (Nat.clog 2 a + p))).map (· % a)).totalVariation (uniformBelow a) ≤ 2⁻¹ ^ p :=
  Draw.tv_unifApx ha p

/-- PAPER. P02 Fact A.1 (a), second claim. -/
theorem tv_indicator {θ θ' e : ℝ} (h : θ ∈ Icc 0 1) (he : |θ' - θ| ≤ e) (p : ℕ) :
    ((uniformBelow (2 ^ p)).map fun x : ℕ => decide ((x : ℝ) / 2 ^ p < θ')).totalVariation (PMF.bernoulliReal θ) ≤
      e + 2⁻¹ ^ p :=
  tv_bernoulliReal_real h he p

/-- PAPER. P02 Fact A.1 (c), for at most `k` choices from one set (the union of the countable sets): all choices agree
except with probability `∑ ε_j`. The form for texts, which Lemma A.2, Proposition A.4 and Theorem 11.1 use, is
`Alg.Law.exists_coupling`. -/
theorem exists_coupling_choices {α : Type} {κ κ' : List α → PMF (Option α)} {e : ℕ → ℝ} {k : ℕ} (nonneg : ∀ j, 0 ≤ e j)
    (h : ∀ l, l.length < k → (κ l).totalVariation (κ' l) ≤ e l.length) :
    ∃ γ : PMF (List α × List α), γ.map Prod.fst = choices κ k [] ∧ γ.map Prod.snd = choices κ' k [] ∧
      γ.prob {p | p.1 ≠ p.2} ≤ ∑ j ∈ Finset.range k, e j := by
  have rest (i : ℕ) (l : List α) (le : l.length + i ≤ k) :
      (choices κ i l).totalVariation (choices κ' i l) ≤ ∑ j ∈ Finset.range i, e (l.length + j) := by
    induction i generalizing l with
    | zero => simp [choices]
    | succ i ih =>
      rw [Finset.sum_range_succ', add_comm (G := ℝ)]
      refine PMF.tv_bind_bind_le (h l (by omega)) fun o _ => ?_
      obtain _ | a := o
      · exact (PMF.tv_self _).trans_le (Finset.sum_nonneg fun j _ => nonneg _)
      · exact (ih (a :: l) (le.trans_eq' (Nat.succ_add ..).symm)).trans_eq
          (Finset.sum_congr rfl fun j _ => congrArg e (Nat.succ_add ..))
  exact (PMF.Coupled.of_tv ..).le ((rest k [] (zero_add k).le).trans_eq (by simp))

/-! ## Couplings of trials -/

section Couple

variable {n : ℕ} {d e e' : ℝ} {μ μ' : Measure (TrialOut n)}

theorem measurableSet_close (e : ℝ) : MeasurableSet {p : TrialOut n × TrialOut n | Close e p.1 p.2} := by
  have dist : Measurable fun p : TrialOut n × TrialOut n => frob (p.1.1 - p.2.1) := by
    exact measurable_frob (measurable_fst.fst.sub measurable_snd.fst)
  exact (measurableSet_le dist measurable_const).inter (measurableSet_eq_fun measurable_fst.snd measurable_snd.snd)

/-- The two procedures can be coupled so that, except with probability `e`, they return the same vector and matrices at
distance at most `d`. -/
@[expose] def CoupledWith (d e : ℝ) (μ μ' : Measure (TrialOut n)) : Prop := Measure.Coupled (Close d) μ μ' e

theorem CoupledWith.mono {d' : ℝ} (h : CoupledWith d e μ μ') (hd : d ≤ d') (he : e ≤ e') : CoupledWith d' e' μ μ' :=
  Measure.Coupled.mono h (fun _ _ h => ⟨h.1.trans hd, h.2⟩) he

instance : Countable (QOut n) := inferInstanceAs (Countable ((Fin n → Fin n → ℚ) × Option (QVec n)))

/-- An output with a rational matrix, as an output with a real matrix. -/
@[expose] noncomputable def QOut.real (o : QOut n) : TrialOut n := (matR o.1, o.2)

theorem realLaw_eq (ν : PMF (QOut n)) : realLaw ν = ν.mix fun o => .dirac o.real := by
  rw [realLaw, ← PMF.mix_dirac, PMF.mix_map]; rfl

theorem realLaw_bind {G : Type} (g : PMF G) (ν : G → PMF (QOut n)) :
    realLaw (g.bind ν) = g.mix fun x => realLaw (ν x) := by
  simp only [realLaw_eq, PMF.mix_bind]

theorem ae_realLaw_of_support {ν : PMF (QOut n)} {P : TrialOut n → Prop} (h : ∀ o ∈ ν.support, P o.real) :
    ∀ᵐ o ∂realLaw ν, P o :=
  PMF.ae_of_support _ fun _ ho => have ⟨o, mem, e⟩ := (PMF.mem_support_map_iff ..).1 ho; e ▸ h o mem

theorem tv_realLaw_le (ν ν' : PMF (QOut n)) : (realLaw ν).totalVariation (realLaw ν') ≤ ν.totalVariation ν' := by
  rw [realLaw_eq, realLaw_eq]
  exact PMF.tv_mix_le ..

theorem CoupledWith.of_tv {ν ν' : PMF (QOut n)} (h : CoupledWith d e μ (realLaw ν)) (h' : ν'.totalVariation ν ≤ e') :
    CoupledWith d (e + e') μ (realLaw ν') :=
  Measure.Coupled.of_tv h ((tv_realLaw_le ..).trans ((PMF.tv_comm ..).trans_le h'))

/-- Independent runs are a coupling with error `1`. -/
theorem CoupledWith.of_one_le [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (he : 1 ≤ e) : CoupledWith d e μ μ' :=
  ⟨_, _, μ.prod μ', inferInstance, _, _, measurePreserving_fst, measurePreserving_snd, measureReal_le_one.trans he⟩

section
variable {G : Type} {g g' : PMF G} {μ : G → Measure (TrialOut n)} {ν : G → PMF (QOut n)}

/-- Fact A.1 (c), one step: a first choice with the distributions `g`, `g'`, on which the rest of the procedures
depends. -/
theorem CoupledWith.step (tv : g.totalVariation g' ≤ e') (h : ∀ x ∈ g.support, CoupledWith d e (μ x) (realLaw (ν x))) :
    CoupledWith d (e + e') (g.mix μ) (realLaw (g'.bind ν)) :=
  realLaw_bind g' ν ▸ Measure.Coupled.step (measurableSet_close d) tv h

theorem CoupledWith.mix (g : PMF G) (h : ∀ x ∈ g.support, CoupledWith d e (μ x) (realLaw (ν x))) :
    CoupledWith d e (g.mix μ) (realLaw (g.bind ν)) := add_zero e ▸ step (PMF.tv_self g).le h

end

theorem CoupledWith.dirac (he : 0 ≤ e) {o : TrialOut n} {o' : QOut n} (h : Close d o o'.real) :
    CoupledWith d e (.dirac o) (realLaw (.pure o')) := by
  rw [realLaw_eq, PMF.pure_mix]
  refine .of_measure (γ := .dirac (o, o'.real)) (Measure.map_dirac' measurable_fst _)
    (Measure.map_dirac' measurable_snd _) (le_trans (le_of_eq ?_) he)
  have mass := (Measure.dirac_apply' (o, o'.real) (measurableSet_close d).compl).trans
    (indicator_of_notMem (not_not.2 h) _)
  exact (congrArg _ mass).trans rfl

/-- The outputs are close if the choices agree. -/
theorem CoupledWith.of_map {α : Type} {P Q : PMF α} {g : α → TrialOut n} {g' : α → QOut n} (tv : P.totalVariation Q ≤ e)
    (h : ∀ a ∈ P.support, Close d (g a) (g' a).real) : CoupledWith d e (P.map g).toMeasure (realLaw (Q.map g')) := by
  rw [← PMF.mix_dirac, PMF.mix_map]
  exact zero_add e ▸ step (ν := fun a => .pure (g' a)) tv fun a ha => .dirac le_rfl (h a ha)

/-- Fact A.1 (c), applied conditionally on a parameter `t`. -/
theorem CoupledWith.of_family {α γ : Type} [Countable α] [MeasurableSpace γ] (l : Measure γ) [IsProbabilityMeasure l]
    {P Q : γ → PMF α} {g g' : γ → α → TrialOut n} (hP : ∀ a, Measurable fun t => P t a)
    (hQ : ∀ a, Measurable fun t => Q t a) (hg : ∀ a, Measurable fun t => g t a) (hg' : ∀ a, Measurable fun t => g' t a)
    (he : 0 ≤ e) (bad : ∀ᵐ t ∂l, (P t).prob {a | ¬Close d (g t a) (g' t a)} ≤ e)
    (tv : ∀ᵐ t ∂l, (P t).totalVariation (Q t) ≤ e') :
    CoupledWith d (e + e') (l.bind fun t => ((P t).map (g t)).toMeasure)
    (l.bind fun t => ((Q t).map (g' t)).toMeasure) :=
  .family (measurableSet_close d) (PMF.measurable_toMeasure_map hP fun a => (hg a).prodMk (hg' a))
    (PMF.measurable_toMeasure_map hQ hg') he bad tv

/-- The truncation of a uniform element of `[0, 1]` to a multiple of `1 / N`. -/
theorem bind_floor {β : Type} [MeasurableSpace β] {N : ℕ} (hN : 1 ≤ N) (κ : ℕ → Measure β) :
    ((volume.restrict (Icc (0 : ℝ) 1)).bind fun t => κ ⌊t * N⌋₊) = (uniformBelow N).mix κ := by
  have floor := Draw.measurePreserving_floor hN
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc, ← Measure.bind_map _ floor.measurable .of_discrete, floor.map_eq]
  ext A hA
  rw [Measure.bind_apply hA Measurable.of_discrete.aemeasurable, PMF.mix_apply _ _ hA, ← PMF.lex_eq_lintegral]

end Couple

open Real Common Alg Draw

variable {n m : ℕ} {Z I α : Type} {O : I → Type}

/-! ## Exact draws and an oracle -/

@[instance_reducible] instance [Enc I] [∀ x, Enc (O x)] : InterfaceCode (Ideal n I O) :=
  @instInterfaceCodeAdd (drawSig n) (askSig I O) _ _

/-- The exact distributions, and the stateless oracle `𝒪`. -/
@[expose] noncomputable def idealLaws (n : ℕ) (𝒪 : RandomFunction I O) : Laws (Ideal n I O) :=
  Laws.add (S := drawSig n) (S' := askSig I O) (.one exactLaw) (.one 𝒪)

theorem idealLaws_eq (𝒪 : RandomFunction I O) : idealLaws n 𝒪 = .one (S := Ideal n I O) (Sum.rec exactLaw 𝒪) :=
  funext fun | .inl _ | .inr _ => rfl

/-- All samples; answers of size at most `bd x`. -/
@[expose] def idealAns (n : ℕ) [∀ x, Enc (O x)] (bd : I → ℕ) : AllowedAnswers (Ideal n I O) :=
  AllowedAnswers.add (S := drawSig n) (S' := askSig I O) drawAns fun x o => ∀ y ∈ o, leafCount y ≤ bd x

/-- All samples; the answers that `𝒪` gives. -/
@[expose] def orcAns (n : ℕ) (𝒪 : RandomFunction I O) : AllowedAnswers (Ideal n I O) :=
  AllowedAnswers.add (S := drawSig n) (S' := askSig I O) drawAns fun x o => 𝒪 x o ≠ 0

theorem idealAns_of_orcAns [∀ x, Enc (O x)] {bd : I → ℕ} {𝒪 : RandomFunction I O} :
    ∀ q a, orcAns n (𝒪.clip bd) q a → idealAns n bd q a
  | .inl _, _, h => h
  | .inr q, a, ha => fun y hy => by
    obtain ⟨o, -, e⟩ := (PMF.mem_support_map_iff ..).1 ha
    simpa using (Option.mem_filter_iff.1 (e ▸ hy : y ∈ clip (bd q) o)).2

theorem sure_orcAns [∀ x, Enc (O x)] {t : Alg (Ideal n I O) α} {Q : α → Prop} {bd : I → ℕ} {𝒪 : RandomFunction I O}
    (h : t.Sure (idealAns n bd) Q) : t.Sure (orcAns n (𝒪.clip bd)) Q := fun a o => h a (o.mono idealAns_of_orcAns)

theorem sure_withCoins {ans : AllowedAnswers (askSig I O)} {t : Alg (Ideal n I O) α} {P : α → Prop} {p : ℕ}
    (h : t.Sure (AllowedAnswers.add (S := drawSig n) drawAns ans) P) :
    (t.subst (withCoins p)).Sure (AllowedAnswers.add (S := coinSig) ⊤ ans) P :=
  .subst (fun | .inl q => .inl (sure_sampler p q) | .inr _ => fun _ => id) h

section
variable {𝒪 : RandomFunction I O}

theorem dist_pick (a : ℕ) : (pick a).Dist (idealLaws n 𝒪) (uniformBelow a) := .ask rfl

theorem dist_consult (x : I) : (consult x).Dist (idealLaws n 𝒪) (𝒪 x) := .ask rfl

theorem dist_gaussDraw {B : List (QVec n)} {s : ℚ} (hs : 0 < s) :
    (gaussDraw B (s ^ 2)).Dist (idealLaws n 𝒪) (exact B s 0) := by
  refine (Law.ask (L := idealLaws n 𝒪) (q := .inl (.inr (B, s ^ 2, 0))) rfl).congr ?_
  have hs : (0 : ℝ) < s := by exact_mod_cast hs
  change exact B √((s ^ 2 : ℚ) : ℝ) 0 = _
  rw [Rat.cast_pow, sqrt_sq hs.le]

end

/-- No query. -/
abbrev Free (t : Alg (Ideal n I O) α) : Prop := t.Asks ⊤ (Sum.elim ⊤ ⊥)

theorem free_pick (a : ℕ) : Free (pick (n := n) (O := O) a) := .ask trivial

/-! ## The number of draws -/

section
variable [∀ x, Enc (O x)] {bd : I → ℕ} {l e : ℕ} {t : Alg (Ideal n I O) α}

/-- The draws of `t` can be made; every run has at most `l` draws and at most `e` steps. -/
abbrev DrawBound (bd : I → ℕ) (l e : ℕ) (t : Alg (Ideal n I O) α) : Prop :=
  Meets (idealAns n bd) (Sum.elim DrawOk ⊤) t l e ⊤ (Sum.elim 1 0) 1

namespace DrawBound

theorem draw {q} (h : DrawOk q) : DrawBound bd 1 1 (.ask (S := Ideal n I O) (.inl q)) :=
  (Meets.query (S := Ideal n I O) (q := .inl q) h).imp fun _ _ => trivial

theorem pick {a : ℕ} (h : 1 ≤ a) : DrawBound (O := O) (n := n) bd 1 1 (pick a) := draw h

/-- A query and a last line. -/
theorem consult [Enc α] (x : I) {line} {f : Option (O x) → α} :
    DrawBound (n := n) bd 0 1 ((consult x).bind fun o => .step line (f o)) :=
  (Meets.query (S := Ideal n I O) (q := .inr x) trivial).bind_step fun _ _ => trivial

theorem tab {k : ℕ} {f : Fin k → Alg (Ideal n I O) α} (h : ∀ i, DrawBound bd l e (f i)) :
    DrawBound bd (k * l) (k * (e + 1) + 1) (tab f) := (Meets.tab h).mono (by simp) (by simp) fun _ _ => trivial

/-- Fact A.1 (c): random bits change the distribution by at most `l 2^(-p)`. -/
theorem exists_dist (h : DrawBound bd l e t) {𝒪 : RandomFunction I O} {μ : PMF α} {p : ℕ} (hp : 8 ≤ p)
    (dist : t.Dist (idealLaws n (𝒪.clip bd)) μ) :
    ∃ ν, (t.subst (withCoins p)).Dist (askLaws bd 𝒪.spec) ν ∧ μ.totalVariation ν ≤ l * 2⁻¹ ^ p := by
  let coined : ∀ q, PMF ((Ideal n I O).Answer q) := fun | .inl q => samplerLaw p q | .inr q => 𝒪.clip bd q
  have run : ∀ q, (withCoins p q).Dist (askLaws bd 𝒪.spec) (coined q)
    | .inl q => (dist_sampler p q).inl
    | .inr _ => .ask (Set.image_singleton ..)
  have sound : ∀ q a, coined q a ≠ 0 → idealAns n bd q a
    | .inl q, a, ha => sure_sampler p q a ((dist_sampler p q).out ha)
    | .inr q, a, ha => idealAns_of_orcAns (n := n) (.inr q) a ha
  have near : ∀ q, Sum.elim DrawOk ⊤ q →
      (coined q).totalVariation (Sum.rec exactLaw (𝒪.clip bd) q) ≤ (Sum.elim 1 0 q : ℕ) * 2⁻¹ ^ p
    | .inl q, ok => by simpa using! tv_samplerLaw hp q ok
    | .inr _, _ => by simp [coined]
  obtain ⟨ν, hν, close⟩ := h.close_subst (idealLaws_eq _ ▸ dist) run sound (by positivity) near
  exact ⟨ν, hν, (PMF.tv_comm ..).trans_le close⟩

end DrawBound

/-- The random choices, other than the answers of the oracle, are uniform on finite intervals. -/
@[expose] def UnifOnly : (Ideal n I O).Query → Prop := Sum.elim (Sum.elim (1 ≤ ·) fun _ => False) ⊤

/-- A bound for the number of steps (calls and rounds of loops) in every run bounds the number of random choices. -/
theorem DrawBound.of_events (asks : t.Asks (idealAns n bd) UnifOnly) (time : t.events (.on (idealAns n bd)) ≤ l) :
    DrawBound bd l l t :=
  have steps : Costs (idealAns n bd) (Sum.elim DrawOk ⊤) 1 1 t l ⊤ :=
    .of_wp ⟨fun _ _ => trivial, asks.mono fun | .inl (.inl _), uniform => uniform | .inr _, _ => trivial⟩
      (by simpa [events, Pi.one_def] using time)
  .of_costs ((steps.scale (x := 1) (by rintro (_ | _) _ <;> simp) zero_le).le (by simp)) steps

/-- The outputs that occur with the answers of `𝒪` have positive probability. -/
theorem mem_support_of_out {𝒪 : RandomFunction I O} {μ : PMF α} (asks : t.Asks (idealAns n bd) UnifOnly)
    (dist : t.Dist (idealLaws n (𝒪.clip bd)) μ) {a} (o : t.Out (orcAns n (𝒪.clip bd)) a) : a ∈ μ.support := by
  classical
  have possible (x) (hx : t.Asked (orcAns n (𝒪.clip bd)) x) (y) (hy : orcAns n (𝒪.clip bd) x y) :
      (idealLaws n (𝒪.clip bd)).ans x y := by
    have uniform : UnifOnly x := asks x (hx.mono idealAns_of_orcAns)
    rcases x with (c | _) | _
    · exact ⟨_, rfl, (mem_support_uniformBelow uniform).2 (hy uniform)⟩
    · exact uniform.elim
    · exact ⟨_, rfl, hy⟩
  have ne : t.wp ((idealLaws n (𝒪.clip bd)).fn 0) 0 (Pi.single a 1) ≠ 0 :=
    ((mono_of_asked_both fun x hx _ => possible x hx).1 a o).wp_ne_zero (by simp)
  rw [dist, tsum_eq_single a fun c hc => by simp [hc]] at ne
  exact left_ne_zero_of_mul ne

end

/-! ## The modified trial -/

/-- The methods of the library for the real numbers of the trials. -/
noncomputable instance : Reals :=
  ⟨fun _ => inferInstance, fun _ => inferInstance, fun _ _ => inferInstance, fun _ _ _ _ => inferInstance,
    fun _ => inferInstance, inferInstance⟩

/-- `ε' = (Υ + 1) 2^(1 - p)` -/
@[expose] noncomputable def epsWidth (Υ : ℝ) (p : ℕ) : ℝ := (Υ + 1) * (2 * 2⁻¹ ^ p)

namespace Scheme

variable (S : Scheme n m Z) (B : List (QVec n))

/-- The matrix `R''` as a function of the samples and the outcome of step 3. -/
@[expose] noncomputable def matrixRat (ρ σ : ℚ) (p : ℕ) (bit : Bool) (w : Raw n m (Option Z)) : QMat n :=
  S.matrixFrom ρ σ p bit w.o (S.gram σ w.y) (S.gram σ w.y') (projL B) (S.formed bit w)

/-- The output of steps 4 and 5. -/
@[expose] noncomputable def outApx (δ b s ρ σ : ℚ) (p : ℕ) (bit : Bool) (w : Raw n m (Option Z)) : QOut n :=
  truncate (cutoffApx n m δ ρ p) b s (S.gram σ w.y) (S.gram σ w.y') (projL B) (S.matrixRat B ρ σ p bit w)
    (S.formed bit w)

variable {S B} in
theorem out_lastSteps {S' : Interface} {ans : AllowedAnswers S'} {δ b s ρ σ p bit w o} :
    (S.lastSteps B (cutoffApx n m δ ρ p) b s ρ σ p bit w).Out ans o ↔ o = S.outApx B δ b s ρ σ p bit w := by
  simp only [lastSteps, bind_eq, out_bind, out_step, exists_eq_left, outApx, matrixRat]

end Scheme

/-- The distribution of step 1. -/
@[expose] noncomputable def coinLaw (p : ℕ) : PMF (ℕ × ℕ) :=
  (uniformBelow 2).bind fun c => if c = 1 then (uniformBelow (2 ^ p)).map (c, ·) else .pure (c, 0)

theorem dist_coinText (p : ℕ) : (coinText p).Dist .fair (coinLaw p) := by
  refine (dist_bits 1).bind fun c _ => ?_
  split_ifs
  exacts [(dist_bits p).map_step _, fun f => Law.pure _ f]

theorem sure_coinText (p : ℕ) : (coinText p).Sure ⊤ (·.2 < 2 ^ p) := by
  refine .bind (P := ⊤) (fun _ _ => trivial) fun c _ => .bind (P := (· < 2 ^ p)) ?_ fun _ lt => .step lt
  split_ifs
  exacts [sure_bits, .pure (Nat.two_pow_pos p)]

namespace Scheme

variable {S : Scheme n m Z} {B : List (QVec n)} {h ε δ' : ℝ} {b P η rs s σ : ℚ} {l e p : ℕ} {𝒪 : RandomFunction I O}
  {runT : (Fin m → QVec n) → Alg (Ideal n I O) (Option Z)} {run : (Fin m → QVec n) → PMF (Option Z)}

/-- All queries are made in step 3: a property that passes through computations without queries holds of steps
2 to 5. -/
theorem atWidth_of_free {Φ : ∀ {α : Type}, Alg (Ideal n I O) α → Prop}
    (free : ∀ {α β : Type} {t : Alg (Ideal n I O) α} {k : α → Alg (Ideal n I O) β}, Free t → (∀ a, Φ (k a)) →
      Φ (t.bind k))
    (map : ∀ {α β : Type} {t : Alg (Ideal n I O) α} (g : α → β), Φ t → Φ (t.bind fun a => .pure (g a)))
    {T ρ bit} (last : ∀ {t}, Φ t → Φ (t.bind (S.lastSteps B T b s ρ σ p bit))) (step : ∀ y, Φ (runT y)) :
    Φ (S.atWidth B runT T b s ρ σ p bit) :=
  have draw (σ) : Free (S.drawText (O := O) B σ) := .tab fun _ => .ask trivial
  last (free (draw _) fun y => free (draw _) fun _ => map _ (step y))

namespace Numbers

variable (hn : S.Numbers B h ε δ' b P η rs s)
include hn

theorem mul_pos_rat (hσ : 0 < σ) (l) : 0 < S.r l * σ := mul_pos (hn.rs_pos.trans_le (hn.rs_le l)) hσ

theorem s_pos_rat : 0 < s := mod_cast hn.s_pos

theorem dist_drawText (hσ : 0 < σ) : (S.drawText B σ).Dist (idealLaws n 𝒪) (S.draw B σ) :=
  (Law.tab fun l => dist_gaussDraw (hn.mul_pos_rat hσ l)).congr (by simp [draw])

theorem dist_rawText (hσ : 0 < σ) (dist : ∀ y, S.Sample B y → (runT y).Dist (idealLaws n 𝒪) (run y)) :
    (S.rawText B runT σ).Dist (idealLaws n 𝒪) (S.raw B run σ) :=
  (hn.dist_drawText hσ).bind fun y hy => (hn.dist_drawText hσ).bind fun _ _ =>
    (dist y ((hn.mem_support_draw (mod_cast hσ)).1 hy)).map _

theorem sure_drawText {ans : AllowedAnswers (askSig I O)} :
    (S.drawText B σ).Sure (AllowedAnswers.add (S := drawSig n) drawAns ans) (S.Sample B) :=
  Sure.tab (P := fun l y => y ∈ listSpan ℤ (S.fine B l)) fun l y o => by simpa using o (hn.indep_fine l).1

variable (klein : ∀ l, 2 * b * √(log (2 * n + 4) / π) ≤ S.q l * S.r l)
include klein

theorem kleinOk (hσ : s ≤ σ) (l) : KleinOk (S.fine B l) ((S.r l * σ) ^ 2) 0 := by
  have pos : 0 < S.r l * σ := hn.mul_pos_rat (hn.s_pos_rat.trans_le hσ) l
  refine ⟨(hn.indep_fine l).1, zero_mem _, pow_pos pos 2, (hn.klein klein σ (mod_cast hσ) l).trans_eq ?_⟩
  rw [Rat.cast_pow, sqrt_sq (mod_cast pos.le), Rat.cast_mul]

theorem draws_rawText [∀ x, Enc (O x)] {bd : I → ℕ} (hσ : s ≤ σ)
    (draws : ∀ y, S.Sample B y → DrawBound bd l e (runT y)) :
    DrawBound bd (l + 2 * m) (e + (4 * m + 2)) (S.rawText B runT σ) :=
  have draw : DrawBound (O := O) bd _ _ (S.drawText B σ) := .tab fun l => .draw (q := .inr _) (hn.kleinOk klein hσ l)
  ((draw.and hn.sure_drawText).bind fun y hy => draw.bind fun _ _ => (draws y hy.2).map fun _ _ => trivial).le
    (by omega) (by omega)

end Numbers

end Scheme

/-! ## Uniform inputs -/

variable {q : Fin m → ℕ} {k : ℕ}

theorem free_pickInput : Free (pickInput (n := n) (O := O) k q) :=
  .bind (.tab fun _ => .tab fun _ => free_pick _) fun _ _ => .pure

variable [∀ l, NeZero (q l)]

theorem dist_pickInput {𝒪 : RandomFunction I O} : (pickInput k q).Dist (idealLaws n 𝒪) (uniformLaw (Input k q)) := by
  have entry (a : ℕ) [NeZero a] : uniformBelow a = (uniformLaw (ZMod a)).map ZMod.val := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne a)
    rfl
  have column (l) :
      (PMF.pi fun _ : Fin k => uniformBelow (q l)) = (uniformLaw (Fin k → ZMod (q l))).map fun a i => (a i).val := by
    rw [entry, ← PMF.map_pi, PMF.pi_uniform]
  refine ((Law.tab fun _ => Law.tab fun _ => dist_pick _).map _).congr ?_
  simp only [column, ← map_uniformLaw_input, PMF.map_comp, Function.comp_def, ZMod.natCast_zmod_val]
  exact PMF.map_id _

theorem draws_pickInput [∀ x, Enc (O x)] {bd : I → ℕ} :
    DrawBound (n := n) (O := O) bd (m * k) (m * (k * 2 + 2) + 1) (pickInput k q) :=
  ((DrawBound.tab fun _ => .tab fun _ => .pick NeZero.one_le).map fun _ _ => trivial).le (by simp) le_rfl

end QL.P02
