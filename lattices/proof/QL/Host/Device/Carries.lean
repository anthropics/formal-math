/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import QL.Host.Device.Passage
public import QL.Poly.Basic
public import Crypto.Machine.ClassicalRun
import QL.Machine.Runs.Priced
public import QL.Machine.Runs.Weight

/-! # A program carries out a text

A code follows a text call by call and is stopped after twice the number of rounds that the text needs, as in the proof
of P01 Corollary 9.9. In a program without oracles the calls are circuits, which its device runs. -/

public section

namespace QL

open Crypto Crypto.Lang Crypto.Comp Alg Tape
open QL.BinaryTree hiding id
open scoped ENNReal

namespace Machine

export Common (word)

theorem outBits_bits (m : ℕ) (l : List Bool) : outBits m (BinaryTree.bits l) = word m l := by simp [outBits, word]

theorem outBits_enc (m : ℕ) (l : List Bool) : outBits m (enc l) = word m l := by rw [enc_bits, outBits_bits]

/-- The situations of a whole program: a level and an input. -/
@[expose, reducible] def top {ι : Type} (L : ι → ℕ) (input : ι → List Word) : Ctx :=
  ⟨ι, fun i => start (L i) (input i), L⟩

variable {S : Interface} [InterfaceCode S] {L : Laws S} {any ans : AllowedAnswers S} {ok : S.Query → Prop}

/-- The code carries out `t`, call by call; `B` rounds are twice what `E` calls and rounds of `t` need. -/
@[expose] def Follows (ans : AllowedAnswers S) (c : BinaryTree) (input : List Word) (L E B : ℕ)
    (t : Alg S (List Bool)) : Prop :=
  ∃ K, Sim ans c (start L input) t K ∧ 2 * (6 + K + (K + 1) * E) ≤ B

/-! ## Devices that sample -/

variable (L any ok) in
/-- The answers lie in `any`; to a query that is `ok` they have a law in `L`. -/
@[expose] noncomputable def sampling : Service Arity.empty S where
  any := any
  mean _ q g x := (L.fn 0).restrict ok q (g · x)

theorem value_sampling (K f a n v k x) : value ((sampling L any ok).mean K) f a n v k x =
    value ((L.fn 0).restrict ok) (f · x) (a x) n v k := by
  refine rounds_rel (R := fun (y : _ → ℝ≥0∞) z => y x = z) (fun _ => rfl) rfl (fun v g g' h => ?_) n v k
  simp only [onValues, sampling, iInf_apply, h]

theorem coherent_of_total {α : Type} {t : Comp noOracle α} (h : t.Total) : t.Coherent := by
  refine h.mono fun es _ _ => Nat.le_zero.2 ?_
  induction es with
  | nil => rfl
  | cons e _ ih => obtain ⟨e, _, _⟩ := e; cases e <;> first | exact (‹Empty›).elim | simp [ih, Eff.count]

/-- The rule for a handler that returns `enc a` by a circuit on new qubits. -/
theorem sampling_renderedBy {M k : ℕ} {Γ Q} {H : Handler noOracle M Γ Q} {r : Γ.Val}
    {d : (Fin M → Word) → Lang.Ctx.Val (.vec M :: Mem M) → Comp noOracle (Lang.Ctx.Val (.vec M :: Mem M))}
    (den : ∀ w : Slots.Val M, ⟦H⟧ ((), r) w = (d w.query (w.out, heap w)).map fun y => answered w y.1 y.2)
    (all : ∀ q p o m g, Good m g → g.Pts p (InterfaceCode.q q) → g.top + k ≤ M + 1 → ∀ es y, (d p (o, m)).Path es y →
      ∃ a g', any q a ∧ Good y.2 g' ∧ g.Ext k g' ∧ g'.Pts y.1 (enc a))
    (acts : ∀ q p o m g, ok q → Good m g → g.Pts p (InterfaceCode.q q) → g.top + k ≤ M + 1 →
      ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (y : ι → _) (a : ι → S.Answer q), ∃ μ ∈ L q,
        Acts 0 (close nofun (d p (o, m))) (fun i => c i • 1) y ∧
        (∀ i, ∃ g', Good (y i).2 g' ∧ g.Ext k g' ∧ g'.Pts (y i).1 (enc (a i))) ∧
        ∀ f : S.Answer q → ℝ≥0∞, ∑ i, .ofReal (‖c i‖ ^ 2) * f (a i) ≤ ∑' b, μ b * f b) :
    (sampling L any ok).RenderedBy H r 0 k where
  any f v w g F x hm hv room next es b p := by
    refine le_iInf₂ fun q e => ?_
    rw [den, ITree.bind_map] at p
    obtain ⟨_, y, _, p₁, p₂, -⟩ := ITree.path_bind.1 p
    obtain ⟨a, g', ha, hm', ext, ho⟩ := all q _ _ _ g hm (e ▸ hv) room _ y p₁
    exact (next _ _ g' _ hm' ext ho _ b p₂).trans
      (le_add_self.trans (Laws.le_fn_on (p := 0) (f := fun a => x (enc a)) ha))
  mean K _ f v w g F x hm hv room next top ρ hρ ψ y := by
    simp only [onValues, iInf_apply]
    refine le_iInf₂ fun q e => le_iInf fun hq => ?_
    obtain ⟨ι, _, c, z, a, μ, hμ, acts, res, law⟩ := acts q _ w.out _ g hq hm (e ▸ hv) room
    have total : (d w.query (w.out, heap w)).Total := ITree.all_map.1 (den w ▸ H.total ((), r) w :)
    rw [den, ITree.bind_map, rename_bind, worth_bind_of_acts (coherent_of_total total) acts hρ]
    refine le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_right ?_ _)
      ((law fun b => x (enc b) y).trans (le_add_self.trans (Laws.le_fn hμ)))
    obtain ⟨g', hm', ext, ho⟩ := res i
    exact next _ _ g' _ hm' ext ho top ρ hρ ψ y

/-! ## Probabilities of outputs -/

variable {P : Prog Empty Empty} {ps : List ℕ} {input : List Word} {T m : ℕ}

open Classical in
/-- A program that halts returns a good word unless it returns a bad one. -/
theorem one_le_outputWeight_add (h : Ceases .empty P ps T input) (good : BitVec m → Prop) :
    1 ≤ .ofReal (outputWeight P ps T input good) +
      emptyLaw.avg P ps T input fun r => if ¬good r.out then 1 else 0 := by
  rw [← emptyLaw_avg_ite]
  refine (avg_const (K := emptyLaw) (m := m) h 1).ge.trans
    (le_trans (OracleLaw.avg_mono fun r => ?_) OracleLaw.avg_add_le)
  by_cases good r.out <;> simp [*]

theorem mem_exec_empty {O : Oracle Arity.empty} {R R' f c r} (h : r ∈ Prog.exec Arity.empty O R f c) :
    r ∈ Prog.exec Arity.empty O R' f c := (funext nofun : R = R') ▸ h

/-- A program that keeps its bounds on all inputs. -/
theorem uses_of_keeps {N s : ℕ} (h : ∀ input, Keeps .empty P ps input N s) (hT : N ≤ T) :
    P.Uses Arity.empty ps { time := T, qubits := s } :=
  .intro (Prog.within_iff.2 fun l _ => ceases_iff.1 ((h l).halts T hT))
    (fun O _ l f r hr => Nat.cast_le.2 (Nat.cast_le.1 ((h l).qubits O f r (mem_exec_empty hr))))
    (fun _ _ _ _ _ _ _ _ => le_top) (fun _ _ _ _ _ _ _ _ => le_top) Prog.depthWithin_top

/-! ## The text is carried out -/

variable (L ans P ps input) in
/-- The program carries out `t`, whose calls have laws in `L`, and writes `O` words, unless it is stopped and returns
zero; the probability `ε` of the stop depends on whether `E` bounds the calls and rounds of `t`. -/
structure Bears (O E N s : ℕ) (t : Alg S (List Bool)) : Prop extends Keeps .empty P ps input N s where
  lawful : ∀ q a, L.ans q a → ans q a
  mean : ∃ ε : ℝ≥0∞, (t.events L ≤ E → ε ≤ 1 / 2) ∧ (t.events (.on ans) ≤ E → ε = 0) ∧ ∀ T m, N ≤ T → m ≤ 64 * O →
    ∀ f : BitVec m → ℝ≥0∞, (emptyLaw.avg P ps T input fun r => f r.out) ≤
      t.wp (L.fn 0) 0 (fun l => f (word m l)) + ε * f 0

variable (L any ans P ps input) in
/-- Moreover, if the outcomes `ans` comprise all that the device may return, all branches return outputs of `t`. -/
structure Carries (O E N s : ℕ) (t : Alg S (List Bool)) : Prop extends Bears L ans P ps input O E N s t where
  out : (∀ q a, any q a → ans q a) → ∀ T m, N ≤ T → m ≤ 64 * O → ∀ r ∈ runs P ps T input m,
    r.out = 0 ∨ ∃ l, t.Out ans l ∧ r.out = word m l

variable (L ans P ps input) in
/-- The program carries out `t` and is never stopped. -/
structure Performs (N s : ℕ) (t : Alg S (List Bool)) : Prop extends Keeps .empty P ps input N s where
  lawful : ∀ q a, L.ans q a → ans q a
  mean : ∀ T m, N ≤ T → ∀ f : BitVec m → ℝ≥0∞,
    (emptyLaw.avg P ps T input fun r => f r.out) ≤ t.wp (L.fn 0) 0 fun l => f (word m l)

variable {O E N s n B Λ : ℕ} {c : BinaryTree} {t : Alg S (List Bool)}

/-- Every branch returns zero or an output of the text. -/
theorem Plays.out {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {σ : Service ar S} {P : Prog Ω Empty} {x K}
    (hP : Plays σ P ps input N s n x (hosted c ⫶ nil)) (h : Sim ans c x t K) (hans : ∀ q a, σ.any q a → ans q a)
    (hT : N ≤ T) (hm : m ≤ 64 * n) {O : Oracle ar} {r} (hr : r ∈ runsWith P ps T input O m) :
    r.out = 0 ∨ ∃ l, t.Out ans l ∧ r.out = word m l := by
  classical
  let bad (y : BitVec m) : ℝ≥0∞ := if y = 0 ∨ ∃ l, t.Out ans l ∧ y = word m l then 0 else 1
  have good : ((Laws.on σ.any).fn 0).Good ans := Laws.good_of (L := .on σ.any) (fun q _ hμ a ha => hans q a (hμ a ha)) 0
  have none : t.wp ((Laws.on σ.any).fn 0) 0 (fun l => bad (outBits m (enc l))) ≤ 0 := by
    refine (wp_mono (g := 0) good fun l o => ?_).trans_eq wp_zero
    simp [bad, outBits_enc, show ∃ l', t.Out ans l' ∧ word m l = word m l' from ⟨l, o, rfl⟩]
  have run := hP.any T m hT hm O r hr bad
  rw [show bad 0 = 0 by simp [bad]] at run
  simpa [bad, or_iff_not_imp_left] using run.trans ((h.value_zero_le good).trans none)

theorem Follows.carries {work} (h : Follows ans c work Λ E B t) (inj : (InterfaceCode.q (S := S)).Injective)
    (lawful : ∀ q a, L.ans q a → ans q a) (asks : t.Asks ans ok) (hB : B ≤ n) (hO : O ≤ n)
    (hP : Plays (sampling L any ok) P ps input N s n (start Λ work) (hosted c ⫶ nil)) :
    Carries L any ans P ps input O E N s t := by
  obtain ⟨K, h, hK⟩ := h
  obtain ⟨ε, half, never, le⟩ :=
    h.stopped inj (Laws.good_of fun q μ hμ a ha => lawful q a ⟨μ, hμ, ha⟩) asks (hK.trans hB)
  refine ⟨⟨hP.toKeeps, lawful, ε, half, never, fun T m hT hm f => ?_⟩, fun hans T m hT hm r hr => ?_⟩
  · simpa only [value_sampling, outBits_enc] using
      ((hP.mean T m hT (by omega) emptyLaw fun y _ => f y).trans_eq (value_sampling ..)).trans (le ..)
  · exact hP.out h hans hT (by omega) (runsWith_empty nofun ▸ hr)

omit [InterfaceCode S]

theorem Bears.mono {N' s'} (h : Bears L ans P ps input O E N s t) (hN : N ≤ N') (hs : s ≤ s') :
    Bears L ans P ps input O E N' s' t :=
  have ⟨ε, half, never, le⟩ := h.mean
  ⟨h.toKeeps.mono hN hs, h.lawful, ε, half, never, fun T m hT => le T m (hN.trans hT)⟩

theorem Carries.mono {N' s'} (h : Carries L any ans P ps input O E N s t) (hN : N ≤ N') (hs : s ≤ s') :
    Carries L any ans P ps input O E N' s' t :=
  ⟨h.toBears.mono hN hs, fun e T m hT => h.out e T m (hN.trans hT)⟩

theorem Performs.of_le {t'} (h : Performs L ans P ps input N s t)
    (le : ∀ f, t.wp (L.fn 0) 0 f ≤ t'.wp (L.fn 0) 0 f) : Performs L ans P ps input N s t' :=
  ⟨h.toKeeps, h.lawful, fun T m hT f => (h.mean T m hT f).trans (le _)⟩

namespace Bears

variable (h : Bears L ans P ps input O E N s t)
include h

open Classical in
private theorem one_le : ∃ ε : ℝ≥0∞, (t.events L ≤ E → ε ≤ 1 / 2) ∧ (t.events (.on ans) ≤ E → ε = 0) ∧
    ∀ T m, N ≤ T → m ≤ 64 * O → ∀ good : BitVec m → Prop, 1 ≤ .ofReal (outputWeight P ps T input good) +
      ((t.prob L fun l => ¬good (word m l)) + ε * if ¬good 0 then 1 else 0) := by
  obtain ⟨ε, half, never, le⟩ := h.mean
  refine ⟨ε, half, never, fun T m hT hm good => (one_le_outputWeight_add (h.halts T hT) good).trans ?_⟩
  refine add_le_add_right ((le T m hT hm fun y => if ¬good y then 1 else 0).trans_eq ?_) _
  rw [prob_def]; congr!

private theorem prob_not {G : List Bool → Prop} (hG : t.Sure ans G) : (t.prob L fun l => ¬G l) = 0 :=
  prob_eq_zero fun l o => not_not.2 (hG l (o.mono h.lawful))

/-- Every branch that occurs returns zero or an output of `t`. -/
theorem sure (T m) (hT : N ≤ T) (hm : m ≤ 64 * O) : ∀ r ∈ runs P ps T input m, r.weight ≠ 0 →
    r.out = 0 ∨ ∃ l, t.Out ans l ∧ r.out = word m l := by
  obtain ⟨ε, -, -, le⟩ := h.one_le
  have := le T m hT hm fun y => y = 0 ∨ ∃ l, t.Out ans l ∧ y = word m l
  rw [h.prob_not fun l o => .inr ⟨l, o, rfl⟩] at this
  exact of_one_le_outputWeight (good := fun y => y = 0 ∨ ∃ l, t.Out ans l ∧ y = word m l) (by simpa using this)

/-- The outputs have the probabilities of `t`, if `t` makes at most `E` calls and rounds in every execution. -/
theorem law (hE : t.events (.on ans) ≤ E) (T m) (hT : N ≤ T) (hm : m ≤ 64 * O) (good : BitVec m → Prop) :
    1 - (t.prob L fun l => ¬good (word m l)) ≤ .ofReal (outputWeight P ps T input good) := by
  obtain ⟨ε, -, never, le⟩ := h.one_le
  simpa [never hE] using le T m hT hm good

end Bears

end Machine

end QL
