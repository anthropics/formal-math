/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Four.Groups.Circuit
import QL.P01.Adjoint.Decomposition.Split
import QL.P01.Adjoint.Decomposition.PairPolyRing
import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Staged.Long.Run
public import QLStatement.P01.Text.Five.Second
public import QL.Quantum.Stream.Term.Stepped
public import QL.P01.Adjoint.Decomposition.Long
public import QLStatement.P01.Lemmas.Five.Numbers

/-! # Bounds for the number of steps (Lemma 37.15); Theorem 31.2 (a) -/

public section

namespace QL.Pair

open Matrix Adjoint Alg
open scoped Pointwise

/-! ## The first algorithm of Theorem 31.2 (end of Section 37.7) -/

section Frames

variable {q : FrameQuery}

/-- Proof of Theorem 31.2 (a): the hypotheses of Theorem 37.14 hold for `Ω = ∅`, by Lemma 37.2. -/
theorem FrameQuery.Valid.toGen (h : q.Valid) : q.toGen.ValidTwo (kOf q.L q.N) := by
  have hr : 1 ≤ q.r := Fin.pos_iff_nonempty.2 h.pair.pos
  have := h.pair.latL
  have := h.pair.latN
  have ring : q.toGen.ring = nn q.L q.N := rr_nil
  have rank : Module.finrank ℤ q.toGen.ring = q.r ^ 2 := by rw [ring, finrank_nn, Fintype.card_fin]
  have term : q.toGen.term 0 = (2 : ℤ) • q.toGen.ring := by rw [ring]; rfl
  have h0 : 0 < gsNormSq q.S q.v := gsNormSq_pos h.pair.posDef h.frame.indep hr
  have hk := Four.kZero_le h.pair
  rw [Fintype.card_fin] at hk
  have border : dimTwo q.toGen.ring (Four.ctilde q.toGen.ring) ≤ 2 * kOf q.L q.N * q.r := by
    refine (Four.dimTwo_ctilde_nil h.pair).trans_le ?_
    rw [Fintype.card_fin, mul_comm 2 (kOf ..), mul_assoc]
    exact Nat.mul_le_mul (le_max_right ..) (Nat.sub_le ..)
  exact
    { params :=
        { one_le_r := hr
          one_le_D := Nat.one_le_pow _ _ hr
          D_le := le_rfl
          len_le := (by nlinarith : 2 ^ 0 ≤ 4 * q.r ^ 2)
          mem := nofun
          R₁_pos := h0
          one_le_R := le_max_left .. }
      pair := h.pair
      endStr := nofun
      rank
      length := rfl
      chain := (isChain_zero_iff (rr_mul_rr h.pair.le)).2 term
      dim := nofun
      index := term ▸ (relIndex_two_smul h.pair.fg_rr).trans (congrArg _ rank)
      frame := h.frame
      frame' := { h.frame' with
        short i := (h.frame'.short i).trans (mod_cast (le_div_iff₀' h0).2 (le_max_right ..)) }
      basis := h.basis
      basis' := h.basis'
      zero := rfl
      single := nofun
      one_le := le_max_left ..
      le := max_le hr hk
      border }

/-- The proof of Theorem 31.2 (a), the output. -/
theorem implements_frames : framesTask.Implements split2Task.ans split2Task.laws frames := by
  have ask {q : FrameQuery} (h : q.Valid) :=
    Task.sure_ask (T := split2Task) (q := (q.toGen.call (.fin q.r), kOf q.L q.N)) h.toGen
  refine ⟨fun q h => .step_bind ((sure_longest (ask h)).mono fun _ o => o.summands h.pair), fun q h => ?_⟩
  have := prob_longest (line := [31, 2, 1]) h.pair (fun _ _ => Task.ans_of_laws) (ask h)
    (split2Task.prob_ask h.toGen) h.eps.1
  simp only [show endStr q.toGen.Ω = [] from rfl, splitAll_nil h.pair] at this
  exact this

theorem asks_frames (q : FrameQuery) : (frames q).Asks ⊤ (· = (q.toGen.call (.fin q.r), kOf q.L q.N)) :=
  .step_bind (asks_repeated (.ask rfl))

theorem events_frames (q : FrameQuery) (L : Laws split2Sig) : (frames q).events L ≤ 2 * repeats q.ε + 1 :=
  events_repeated (events_ask ..)

theorem FrameQuery.poly_toGen {Γ : Ctx} {q : Γ.ι → FrameQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid) :
    Poly Γ fun i => (q i).toGen := by
  have hp := poly_toPairQuery hq
  have hS := PairQuery.poly_S hp
  have hL := PairQuery.poly_L hp
  have hN := PairQuery.poly_N hp
  have pair i := (valid i).pair
  have hr := PairQuery.polyU_r hp
  have h₁ := poly_gsNormSq hS (poly_v hq) fun i => (pair i).posDef
  refine h₁.share ?_
  keep h₁
  have h0 := poly_zero_like hS
  have latL i := (pair i).latL
  have latN i := (pair i).latN
  have near i := (ZNear.of_two_le le_rfl (Submodule.smul_le_self_of_tower ..)).trans
    ((near_std (q i).L).nn (near_std (q i).N))
  have double := poly_zsmul (.const 2) (poly_nn h0 hL hN latL latN) fun i => (pair i).fg_rr.of_le rr_nil.ge
  have ideal := double.resize_small (small_near_nn h0 (by poly)) near
  exact GenQuery.poly_of hr (hr.un_pow 2) (hr.un_pow 2) .nil h₁
    ((Poly.const 1).rat_max (h₁.rat_mul (poly_gsNormSq hS (poly_v' hq) fun i => (pair i).posDef))) hS hL hN .nil
    (.cons ideal .nil) (poly_v hq) (poly_v' hq) (poly_b hq) (poly_b' hq)

theorem PairQuery.un_kOf {Γ : Ctx} {q : Γ.ι → PairQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid) :
    PolyU Γ fun i => kOf (q i).L (q i).N :=
  Pair.un_kOf (poly_S hq).enum_of_matrix (poly_L hq) (poly_N hq) (valid · |>.pair)

/-- The parameters and the input of the circuit, on which its size depends. -/
noncomputable abbrev FrameQuery.prepared (q : FrameQuery) : GenQuery q.r (Fin q.r) × UnaryNumber :=
  (q.toGen, ⟨kOf q.L q.N⟩)

theorem FrameQuery.poly_prepared {Γ : Ctx} {q : Γ.ι → FrameQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid) :
    Poly Γ fun i => (q i).prepared :=
  (poly_toGen hq valid).mk (PairQuery.un_kOf (poly_toPairQuery hq) fun i => (valid i).toValid)

theorem feas_frames (c : ℕ) {Γ : Ctx} {q : Γ.ι → FrameQuery} (hq : Poly Γ q) (valid : ∀ i, (q i).Valid)
    (known : Poly Γ fun i => (q i).prepared) : Feas Γ (fun _ => split2Task.small c) fun i => frames (q i) :=
  (Feas.step _ known).bind (feas_longest (PairQuery.poly_ε (FrameQuery.poly_toPairQuery hq)).weaken
    (Task.feas_ask Poly.var fun p => out_step.1 p.2.2 ▸ (valid p.1).toGen))

/-- The query comes with the parameters and the input of the circuit. -/
@[expose, instance_reducible] noncomputable def preparedFrames : InterfaceCode framesSig :=
  .holding framesSig fun q => enc q.prepared

/-- The bound for the size of the circuit. -/
theorem exists_szK_le_framesSteps : ∃ᵈ C : ℕ, ∀ {q : FrameQuery}, q.Valid →
    Four.szK (kOf q.L q.N) q.r q.RSq ≤ framesSteps C q.r (kOf q.L q.N) q.R 1 :=
  Four.exists_szK_le.imp fun _ h _ v => (h v.toGen.one_le v.toGen.le (le_max_left ..)).trans_eq (by
    rw [framesSteps, Nat.cast_one, one_pow, mul_one]; rfl)

end Frames

/-! ## The decomposition circuit is executed; Theorem 31.2 (a) -/

open Four Real

private theorem poly_asked : Poly (.asked split2Sig split2Task.Valid) fun q => (q.1.1.query, UnaryNumber.mk q.1.2) :=
  ⟨.inp, .sz⟩

/-- The lattices are read off their bases. -/
private theorem poly_spans {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
    [∀ i, Enc.Injective (ι i)] (hι : PolyEnum Γ ι) :
    Poly (Γ.all fun _ => BinaryTree) fun p => spans (Dec.dec p.2.1 : List (List (ι p.1 → ℚ))) :=
  Poly.list_map (PolyDec.pi hι .rat).list.list (.zspan_list (.pi_zero hι.weaken⁺ (.const _)) .var)

/-- The parameters, with `k`. -/
abbrev TwoPar : Type := {x : ToldPar × ℕ // x.1.1.1.2.2.μ = [] ∧ 1 ≤ x.2 ∧ x.2 ≤ x.1.1.1.1}

@[expose] def twoPar {I r β k p} (x : GenData I r β p (·.ValidTwo k)) (h : p.Within r β) : TwoPar :=
  ⟨(x.1.pars x.2.2.toValid h, k), x.2.2.zero, x.2.2.one_le, x.2.2.le⟩

theorem short_two : PBd ⟨TwoPar, fun _ => .nil, fun i => i.1.1.1.1.2.1⟩ fun i =>
    leafCount (UnaryNumber.mk i.1.1.1.1.1, UnaryNumber.mk i.1.1.1.1.2.1, UnaryNumber.mk i.1.2, i.1.1.1.1.2.2) := by
  refine ((short_genPars.via (fun i : TwoPar => i.1.1.1) .sz).add (((PBd.const 2).mul .sz).add (.const 1))).of_le
    fun i => ?_
  have := i.2.2.2.trans i.1.1.1.2.2.2.1
  simp only [leafCount, enc_mk, BinaryTree.size_cons, enc_un, BinaryTree.size_ofUnary]
  omega

theorem two_family : GenFamily
    (Q := toldInputs (·.1.1) (fun i : TwoPar => (UnaryNumber.mk i.1.2, i.1.1.1.1.2.2)) fun i q => q.ValidTwo i.1.2)
    (ι := fun j => j.1.1.1.2.T) (r := fun i => i.1.1.1.1.1) (fun i => i.1.1.1.1.2.1) (fun i => i.1.1.1.1.2.2)
    fun j => j.2.1.1.query j.1.1.1.1.1.2.2 :=
  family_told short_two (poly_told short_two).snd.snd.snd fun _ _ h => h.toValid

/-- The decomposition circuit for the parameters of the query is executed on its input; its size is at most
`𝖲_k(r, R) poly(β)`. -/
theorem exists_solves_split2 : ∃ t,
    split2Task.Solves t (fun q => szK q.2 q.1.rank q.1.query.Rsq) (fun _ => 1) ∧
    AnswersOn (S := split2Sig)
    (fun q => q.1.executions (leafCount (q.1.query, UnaryNumber.mk q.2)) (UnaryNumber.mk q.2, q.1.query.par)
      (·.ValidTwo q.2) fun x => (x.decompositionTrial (leafCount (q.1.query, UnaryNumber.mk q.2)) q.2).map spans)
      t := by
  obtain ⟨staged, ⟨p, hp, size⟩, splits⟩ := decomposition_circuit two_family (poly_told short_two).snd.snd.fst (·.2.1)
    (·.2.2) fun j => j.2.1.2.2
  have hq := poly_asked.fst
  let x (q : (Ctx.asked split2Sig split2Task.Valid).ι) := GenCall.data (ok := (·.ValidTwo q.1.2))
    (β := leafCount (q.1.1.query, UnaryNumber.mk q.1.2)) q.2.toValid q.2 (Nat.le_add_right ..)
  let par (q : (Ctx.asked split2Sig split2Task.Valid).ι) := twoPar (x q) (GenQuery.par_within (Nat.le_add_right ..))
  have le : (Ctx.asked split2Sig split2Task.Valid).Le
      (toldPars (·.1.1) fun i : TwoPar => (UnaryNumber.mk i.1.2, i.1.1.1.1.2.2)) par :=
    .of_sz ((GenQuery.polyU_r hq).mk (poly_asked.un_leafCount.mk (poly_asked.snd.mk (GenQuery.poly_par hq)))).1 .sz
  obtain ⟨J, out, feas, sized, _, after⟩ := CTrial.run_input (f := fun _ => spans)
    (dec := fun _ v => spans (Dec.dec v))
    (X := fun i : TwoPar => GenData i.1.1.2 i.1.1.1.1.1 i.1.1.1.1.2.1 i.1.1.1.1.2.2 (·.ValidTwo i.1.2))
    (R := fun i x => (x.1.query i.1.1.1.1.2.2).decompositionTrial i.1.1.1.1.2.1 i.1.2) staged
    (poly_spans two_family.form.enum_of_matrix) (fun _ _ => congrArg spans (Dec.dec_enc _)) le
    (x := x) ((GenQuery.poly_given hq).of_enc fun _ => rfl)
  have runs q := (after q).runsOn
  have output (q : (Ctx.asked split2Sig split2Task.Valid).ι) :
      Splits q.1.1.query.S q.1.1.query.L q.1.1.query.N (endStr q.1.1.query.Ω) ((J q).law.map (out q)) := by
    obtain ⟨_, law, splits⟩ := splits ⟨par q, x q, trivial⟩
    have same := (law.map spans).unique (runs q).hasLaw
    rw [← q.2.toValid.query_given]
    exact (congrArg (Splits _ _ _ _) same).mp splits
  obtain ⟨t, solves, eq, idle⟩ := Task.Solves.of_outLaw (T := split2Task)
    (M := fun q => (szUsed q.2 q.1.rank q.1.query.D q.1.query.Rsq : ℕ) + 1) (W := fun _ => (0 : ℕ) + 1)
    (Timed.run feas sized ((small_splitOk (GenQuery.poly_S hq) (GenQuery.poly_L hq).leafCount fun q => q.2.pair).mono
      fun q o ho => ((output q).ok o ho).1)) (fun _ => Stream.outLaw_run ..) (fun q => (output q).mem_laws)
    fun _ _ => by norm_num [split2Task]
  refine ⟨t, solves.absorb ((hp.le le).add (.const 1)) (fun q => ?_) fun _ => by simp, .of_runs fun q =>
    (em (split2Task.Valid q)).symm.imp (idle q) fun v => ⟨_, ⟨GenQuery.par_within (Nat.le_add_right ..), x ⟨q, v⟩,
      v.toValid.query_given, rfl⟩, _, _, eq ⟨q, v⟩, after ⟨q, v⟩⟩⟩
  rw [Nat.cast_add_one, add_one_mul]
  exact add_le_add (size (par q)) (one_le_szK q.2.one_le q.2.params.one_le_r)

section
variable {t : ∀ q, Alg runSig (split2Sig.Answer q)}
  (h : split2Task.Solves t (fun q => szK q.2 q.1.rank q.1.query.Rsq) fun _ => 1)
include h

/-- Proof of Theorem 31.2 (a): the circuits have size at most `𝖲_k(r, R) poly(β)`. -/
theorem solves_prepared_szK : @Task.Solves _ preparedFrames framesTask
    (fun q => tick.bind fun _ => (frames q).subst t) (fun q => szK (kOf q.L q.N) q.r q.RSq) fun _ => 1 := by
  let := preparedFrames
  have both : Poly (.asked framesSig framesTask.Valid) fun q => (q.1, q.1.prepared) := ⟨.inp, .sz⟩
  have hn := (repeats.polyU (PairQuery.poly_ε (FrameQuery.poly_toPairQuery both.fst))).bd
  refine .of_text h.served h.refines (fun _ _ _ => Task.ans_of_small) implements_frames
    (fun c => feas_frames c both.fst (·.2) both.snd) (((PBd.const 2).mul hn).add (.const 1))
    (fun q => (events_frames ..).trans_eq (by simp)) (.const 1) (fun q x o => ?_) fun _ v => v.eps.lt_one
  obtain rfl := asks_frames q.1 x (o.mono fun _ _ _ => trivial)
  exact ⟨q.2.toGen, by rw [Nat.cast_one, one_mul]; exact le_rfl, by simp⟩

/-- The same if the input of the circuit is still to be computed. -/
theorem solves_frames_szK : framesTask.Solves (fun q => tick.bind fun _ => (frames q).subst t)
    (fun q => szK (kOf q.L q.N) q.r q.RSq) fun _ => 1 :=
  (solves_prepared_szK h).of_holding (FrameQuery.poly_prepared ⟨.inp, .sz⟩ (·.2))

/-- The bound of Theorem 31.2 (a), for queries that come with the input of the circuit. -/
theorem solves_preparedFrames : ∃ᵈ C : ℕ, @Task.Solves _ preparedFrames framesTask
    (fun q => tick.bind fun _ => (frames q).subst t) (fun q => framesSteps C q.r (kOf q.L q.N) q.R 1) fun _ => 1 :=
  letI := preparedFrames
  have ⟨C, hC⟩ := exists_szK_le_framesSteps
  ⟨C, (solves_prepared_szK h).absorb (.const 1) (fun q => by simpa using hC q.2) fun _ => by simp⟩

/-- Part (a) of Theorem 31.2; `t` executes the decomposition circuit. -/
theorem solves_frames : ∃ᵈ C : ℕ, framesTask.Solves (fun q => tick.bind fun _ => (frames q).subst t)
    (fun q => framesSteps C q.r (kOf q.L q.N) q.R 1) fun _ => 1 :=
  have ⟨C, solves⟩ := solves_preparedFrames h
  ⟨C, solves.of_holding (FrameQuery.poly_prepared ⟨.inp, .sz⟩ (·.2))⟩

end

/-! ## Lemma 37.15 -/

/-- `x` is at most `p` times a number `𝖲_k'(r, R)` of Theorem 37.14 with `r ≤ a m`, `R ≤ R_*` and `k' ≤ a k`. -/
@[expose]
def CostTwo (a m k : ℕ) (Rs : ℝ) (p : ℕ) (x : ℝ) : Prop := ∃ (k' r : ℕ) (Rsq : ℚ), 1 ≤ k' ∧ k' ≤ r ∧ k' ≤ a * k ∧
  r ≤ a * m ∧ 1 ≤ Rsq ∧ √(Rsq : ℝ) ≤ Rs ∧ x ≤ p * szK k' r Rsq

/-- `x` is at most `p` times a number `𝖲` of Theorem 36.3 with `r ≤ a m`, `R ≤ b m²`, `w ≤ w₀` and `d ≤ d₀`. -/
@[expose]
def CostOne (a b m D : ℕ) (μ : List ℕ) (w₀ d₀ p : ℕ) (x : ℝ) : Prop := ∃ (r : ℕ) (R₁sq Rsq : ℚ), Params r D μ R₁sq Rsq ∧
  r ≤ a * m ∧ √(Rsq : ℝ) ≤ b * m ^ 2 ∧ ww r D μ Rsq ≤ w₀ ∧ dd r Rsq ≤ d₀ ∧ x ≤ p * sz r D μ Rsq

/-- The steps of all executions, if each circuit has at most `q M n` operations. -/
private theorem steps_le {B N q : ℕ} {size : ℕ → Prop} {M n : ℝ} (h : Executions B size N) (hM : 0 ≤ M) (hn : 0 ≤ n)
    (bound : ∀ x, size x → x ≤ q * (M * n)) : N ≤ M * ((1 + B) * B * q * n) := by
  obtain ⟨l, few, sizes, steps⟩ := h
  have each (x) (mem : x ∈ l.map (Nat.cast : ℕ → ℝ)) : x ≤ q * (M * n) := by
    obtain ⟨x, member, rfl⟩ := List.mem_map.1 mem
    exact bound x (sizes x member)
  calc (N : ℝ) ≤ (1 + B) * (l.map (Nat.cast : ℕ → ℝ)).sum := by
        rw [← Nat.cast_list_sum]
        exact_mod_cast steps
    _ ≤ (1 + B) * (B * (q * (M * n))) := by
        grw [List.sum_le_length_nsmul _ _ each, List.length_map, nsmul_eq_mul, few]
    _ = _ := by ring

/-- Lemma 37.15: (a), (b). The algorithm consists of at most `B` executions, and the sizes of the circuits are at most
`q` times `𝖲_k'(r, R)` or `𝖲`. In the paper `B = β^C'`, `q = poly(β^C')`, `m ≤ β`, and `a`, `b`, `c` are one constant
`C'` (see `Adjoint.stepCounts`); `w` and `d` are any upper bounds. -/
theorem exists_steps_le (a b c : ℕ) : ∃ᵈ (C : ℕ) (K : ℕ) (e : ℕ) (K₁ : ℕ) (K₂ : ℕ) (e' : ℕ), ∀ {m : ℕ}, 1 ≤ m →
    (∀ {B q N k : ℕ} {Rs : ℝ}, 1 ≤ k → k ≤ 2 * m → Rs ≤ b * m ^ 2 → Executions B (CostTwo a m k Rs q ·) N →
      N ≤ (k * m : ℝ) ^ logb 2 Rs * ((1 + B) * B * q * (2 ^ K * m ^ e)) ∧
      N ≤ (k * m : ℝ) ^ (2 * logb 2 m) * ((1 + B) * B * q * (2 ^ K * m ^ e))) ∧
    (∀ {r D : ℕ} {μ : List ℕ} {R₁sq Rsq : ℚ}, Params r D μ R₁sq Rsq → r ≤ a * m → √(Rsq : ℝ) ≤ b * m ^ 2 →
      (dd r Rsq : ℝ) ≤ C * logb 2 (4 * m) ^ 2) ∧
    ∀ {B q N D w d : ℕ} {μ : List ℕ}, Executions B (CostOne a b m D μ w d q ·) N →
      N ≤ (w : ℝ) ^ (2 * logb 2 m) * (μ.map (· + d)).prod * ((1 + B) * B * q * (2 ^ K₁ * m ^ e')) ∧
      (m ≤ c * D → N ≤ (D : ℝ) ^ (2 * logb 2 m) * (μ.map (· + d)).prod * ((1 + B) * B * q * (2 ^ K₂ * m ^ e'))) := by
  obtain ⟨K, e, second⟩ := exists_szK_le_pow a b
  obtain ⟨C, K₁, K₂, e', first⟩ := exists_sz_le_pow a b c
  refine ⟨C, K, e, K₁, K₂, e', fun pos => ⟨fun k_pos k_le Rs_le h => ⟨steps_le h (by positivity) (by positivity) ?_,
    steps_le h (by positivity) (by positivity) ?_⟩, fun params r_le R_le => (first params pos r_le R_le).1, fun h =>
      ⟨steps_le h (by positivity) (by positivity) ?_, fun hD => steps_le h (by positivity) (by positivity) ?_⟩⟩⟩
  · rintro x ⟨k', r, Rsq, one_le, le_r, le_k, r_le, one_le_R, R_le, size⟩
    grw [size, (second k_pos k_le one_le le_r le_k r_le one_le_R R_le Rs_le).1]
  · rintro x ⟨k', r, Rsq, one_le, le_r, le_k, r_le, one_le_R, R_le, size⟩
    grw [size, (second k_pos k_le one_le le_r le_k r_le one_le_R R_le Rs_le).2]
  · rintro x ⟨r, R₁sq, Rsq, params, r_le, R_le, w_le, d_le, size⟩
    grw [size, ((first params pos r_le R_le).2 _ _ w_le d_le).1]
  · rintro x ⟨r, R₁sq, Rsq, params, r_le, R_le, w_le, d_le, size⟩
    grw [size, ((first params pos r_le R_le).2 _ _ w_le d_le).2 hD]

/-- A circuit that contains `p` circuits of size `n`: these are `p` executions inside another circuit. -/
private theorem executions_inside {p n N : ℕ} {size : ℕ → Prop} (hn : size n) (le : (N : ℝ) ≤ p * n) :
    Executions p size N := by
  refine ⟨.replicate p n, List.length_replicate.le, fun _ mem => List.eq_of_mem_replicate mem ▸ hn, ?_⟩
  rw [List.sum_replicate_nat]
  exact le_trans (mod_cast le) (Nat.le_mul_of_pos_left _ (by omega))

/-- A polynomial factor goes into `p`. -/
private theorem CostTwo.scale {a m k q n : ℕ} {Rs x : ℝ} (h : CostTwo a m k Rs 1 x) (le : n ≤ q * max x 0) :
    CostTwo a m k Rs q n := by
  obtain ⟨k', r, Rsq, one_le, le_r, le_k, r_le, one_le_R, R_le, size⟩ := h
  have pos := zero_le_one.trans (one_le_szK (Rsq := Rsq) one_le (one_le.trans le_r))
  refine ⟨k', r, Rsq, one_le, le_r, le_k, r_le, one_le_R, R_le, le.trans ?_⟩
  grw [max_le (by simpa using size) pos]

private theorem CostOne.scale {a b m D w d q n : ℕ} {μ : List ℕ} {x : ℝ} (h : CostOne a b m D μ w d 1 x)
    (le : n ≤ q * max x 0) : CostOne a b m D μ w d q n := by
  obtain ⟨r, R₁sq, Rsq, params, r_le, R_le, w_le, d_le, size⟩ := h
  refine ⟨r, R₁sq, Rsq, params, r_le, R_le, w_le, d_le, le.trans ?_⟩
  grw [max_le (by simpa using size) (Nat.cast_nonneg (sz r D μ Rsq))]

/-- The size of the circuit `J` in space `w`: the number of its operations. -/
private noncomputable def size (w : ℕ) (J : Stream) : ℕ := sInf {n | J.Fits J.b n w}

private theorem size_spec {B n w : ℕ} {J : Stream} (h : J.Fits B n w) : size w J ≤ n ∧ J.Fits B (size w J) w :=
  have mem : n ∈ {n | J.Fits J.b n w} := ⟨le_rfl, h.2⟩
  ⟨Nat.sInf_le mem, (Nat.sInf_mem ⟨n, mem⟩).mono h.1 le_rfl le_rfl⟩

section
variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg runSig (α i)} {cost : Γ.ι → ℝ → Prop}
  {M W : Γ.ι → ℝ}

variable (Γ t cost W) in
/-- The algorithm `t i` consists of polynomially many executions of circuits and further steps. Each circuit has size at
most `x poly(β)` for a number `x` of its own with `cost i x`, and space at most `W i poly(β)`. -/
structure _root_.QL.TimedBy : Prop where
  feas : Feas Γ (fun _ => runLaws.ans) t
  events : Γ.Bdd fun i E => (t i).events runAll ≤ E
  fits : ∃ B, PBd Γ B ∧ ∃ q, PBd Γ q ∧ ∀ i, (t i).Asks runLaws.ans fun J => ∃ x, cost i x ∧ J.Under (B i) (q i) x (W i)

theorem _root_.QL.Timed.by (h : Timed Γ runAll t M W) (common : ∀ i, cost i (M i)) : TimedBy Γ t cost W :=
  have ⟨B, hB, q, hq, fits⟩ := h.fits
  ⟨h.feas, h.events, B, hB, q, hq, fun i => (fits i).mono fun _ under => ⟨_, common i, under⟩⟩

/-- The calls of a text are answered, each at a cost of its own; the first step counts the call. -/
theorem _root_.QL.TimedBy.of_calls {S : Interface} [InterfaceCode S] {ans : AllowedAnswers S} {u : ∀ i, Alg S (α i)}
    {s : ∀ q, Alg runSig (S.Answer q)} {M₀ W₀ : S.Query → ℝ}
    (whole : Timed Γ runAll (fun i => tick.bind fun _ => (u i).subst s) M W)
    (served : ServedIn Γ (fun i => (u i).Asked ans) s M₀ W₀)
    (keeps : ∀ i, (u i).Asks ans fun q => (s q).Sure runLaws.ans (ans q))
    (asks : ∀ i, (u i).Asks ans fun q => cost i (M₀ q) ∧ W₀ q ≤ W i) :
    TimedBy Γ (fun i => tick.bind fun _ => (u i).subst s) cost W := by
  obtain ⟨B, hB, p, hp, fits⟩ := served.fits
  refine ⟨whole.feas, whole.events, B, hB, p, hp, fun i => .bind .tick fun _ _ =>
    .subst_asked (keeps i) fun q asked => (fits i q asked).mono ?_⟩
  rintro J ⟨n, w, acts, cells, fit⟩
  exact ⟨_, (asks i q asked).1, n, w, acts, cells.trans (by grw [(asks i q asked).2]), fit⟩

/-- The steps of an execution of the algorithm: those of its circuits whose sizes satisfy `counted` are the executions
of Lemma 37.15, with a bound for their number and for the steps that compute one operation; the other circuits have
size at most `M poly(β)`. -/
private theorem _root_.QL.TimedBy.stepped {counted : Γ.ι → ℕ → ℕ → Prop} (h : TimedBy Γ t cost W)
    (kinds : ∀ i x, cost i x → (∀ q n : ℕ, n ≤ q * max x 0 → counted i q n) ∨ x ≤ M i)
    (steps : ∀ {B q}, PBd Γ B → PBd Γ q →
      ∃ p, PBd Γ p ∧ ∀ i N, Executions (B i) (counted i (q i)) N → N ≤ p i * M i) : Stepped Γ t M W := by
  classical
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨B, hB, q, hq, fits⟩ := h.fits
  have hD := hE.max hB
  obtain ⟨p, hp, steps⟩ := steps hD hq
  refine ⟨h.feas, h.events, _, hD, _, (hp.add (((PBd.const 1).add hD).mul (hE.mul hq))).max hq, fun i => ?_⟩
  let w := ⌊q i * max (W i) 0⌋₊
  have each J (asked : (t i).Asked runLaws.ans J) :
      (counted i (q i) (size w J) ∨ size w J ≤ q i * max (M i) 0) ∧ J.Fits (B i) (size w J) w := by
    obtain ⟨x, hx, n, _, n_le, space, fit⟩ := fits i J asked
    obtain ⟨least, fit⟩ := size_spec (fit.mono le_rfl le_rfl (Nat.le_floor space))
    have size_le : size w J ≤ q i * max x 0 := (Nat.cast_le.2 least).trans n_le
    exact ⟨(kinds i x hx).imp (· _ _ size_le) fun other => by grw [size_le, other], fit⟩
  refine ⟨size w, w, ?_, fun J asked => (each J asked).2.mono (le_max_right ..) le_rfl le_rfl, fun l run => ?_⟩
  · grw [← le_max_right _ (q i)]
    exact Nat.floor_le (by positivity)
  let sizes := l.map (size w)
  have few (P : ℕ → Bool) : (sizes.filter P).length ≤ E i :=
    (List.length_filter_le ..).trans ((List.length_map _).trans_le (run.length_le (events i)))
  have executions : ((1 + max (E i) (B i)) * (sizes.filter (counted i (q i))).sum : ℕ) ≤ p i * M i :=
    steps i _ ⟨_, le_max_of_le_left (few _), fun _ mem => by simpa using (List.mem_filter.1 mem).2, le_rfl⟩
  have others : ((sizes.filter (!counted i (q i) ·)).sum : ℝ) ≤ E i * (q i * max (M i) 0) := by
    rw [Nat.cast_list_sum]
    grw [List.sum_le_length_nsmul _ (q i * max (M i) 0), List.length_map, nsmul_eq_mul, few]
    refine List.forall_mem_map.2 fun n mem => ?_
    obtain ⟨member, other⟩ := List.mem_filter.1 mem
    obtain ⟨J, executed, rfl⟩ := List.mem_map.1 member
    exact (each J (run.asked executed)).1.resolve_left (by simpa using other)
  rw [← (List.filter_append_perm (counted i (q i)) sizes).sum_eq, List.sum_append, mul_add, Nat.cast_add]
  grw [executions, ← le_max_left _ (q i), le_max_left (M i) 0, Nat.cast_mul, others]
  push_cast
  linarith

end

section
variable {Γ : Ctx} {m k B q D w₀ d₀ : Γ.ι → ℕ} {μ : Γ.ι → List ℕ} {Rs : Γ.ι → ℝ} (hm : PBd Γ m)
include hm

private theorem pbd_factor (hB : PBd Γ B) (hq : PBd Γ q) (K e : ℕ) :
    PBd Γ fun i => (1 + B i) * B i * q i * (2 ^ K * m i ^ e) :=
  ((((PBd.const 1).add hB).mul hB).mul hq).mul <|
    ((PBd.two_pow K).succ_mul (hm.pow e)).of_le fun i => by
      rw [Nat.sub_add_cancel Nat.one_le_two_pow, mul_add_one]
      exact Nat.le_sub_one_of_lt (Nat.lt_add_of_pos_right K.two_pow_pos)

/-- Lemma 37.15 (a) with polynomial bounds `B` and `q`. -/
private theorem exists_two_le (a b : ℕ) (num : ∀ i, 1 ≤ k i ∧ k i ≤ 2 * m i ∧ Rs i ≤ b * m i ^ 2) (hB : PBd Γ B)
    (hq : PBd Γ q) : ∃ p, PBd Γ p ∧ ∀ i N, Executions (B i) (CostTwo a (m i) (k i) (Rs i) (q i) ·) N →
      N ≤ p i * (k i * m i : ℝ) ^ logb 2 (Rs i) ∧ N ≤ p i * (k i * m i : ℝ) ^ (2 * logb 2 (m i)) := by
  obtain ⟨_, K, e, _, _, _, steps⟩ := exists_steps_le a b 0
  refine ⟨_, pbd_factor hm hB hq K e, fun i N executions => ?_⟩
  obtain ⟨k_pos, k_le, Rs_le⟩ := num i
  simpa only [mul_comm, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    (steps (by omega)).1 k_pos k_le Rs_le executions

variable {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg runSig (α i)} {M W : Γ.ι → ℝ}

/-- Lemma 37.15 (a) for an algorithm that executes circuits of Theorem 37.14, each with numbers `k'`, `r`, `R` of its
own, and besides circuits of size at most `M poly(β)`. The lemma bounds the steps of each execution of the algorithm. -/
theorem _root_.QL.TimedBy.steps_two (a b : ℕ)
    (h : TimedBy Γ t (fun i x => CostTwo a (m i) (k i) (Rs i) 1 x ∨ x ≤ M i) W)
    (num : ∀ i, 1 ≤ k i ∧ k i ≤ 2 * m i ∧ Rs i ≤ b * m i ^ 2) :
    ((∀ i, M i ≤ (k i * m i : ℝ) ^ logb 2 (Rs i)) →
      Stepped Γ t (fun i => (k i * m i : ℝ) ^ logb 2 (Rs i)) W) ∧
    ((∀ i, M i ≤ (k i * m i : ℝ) ^ (2 * logb 2 (m i))) →
      Stepped Γ t (fun i => (k i * m i : ℝ) ^ (2 * logb 2 (m i))) W) := by
  refine ⟨fun other => ?_, fun other => ?_⟩ <;>
    refine h.stepped (fun i x => Or.imp (fun cost _ _ => cost.scale) (·.trans (other i))) fun hB hq => ?_ <;>
    obtain ⟨p, hp, le⟩ := exists_two_le hm a b num hB hq
  exacts [⟨p, hp, fun i N executions => (le i N executions).1⟩, ⟨p, hp, fun i N executions => (le i N executions).2⟩]

/-- Lemma 37.15 (b) for an algorithm that executes circuits of Theorem 36.3; `w₀` and `d₀` bound their numbers `w` and
`d`. The lemma bounds the steps of each execution of the algorithm. -/
theorem _root_.QL.TimedBy.steps_one (a b c : ℕ)
    (h : TimedBy Γ t (fun i => CostOne a b (m i) (D i) (μ i) (w₀ i) (d₀ i) 1) W) (pos : ∀ i, 1 ≤ m i) :
    Stepped Γ t (fun i => (w₀ i : ℝ) ^ (2 * logb 2 (m i)) * ((μ i).map (· + d₀ i)).prod) W ∧
    ((∀ i, m i ≤ c * D i) →
      Stepped Γ t (fun i => (D i : ℝ) ^ (2 * logb 2 (m i)) * ((μ i).map (· + d₀ i)).prod) W) ∧
    ∃ᵈ C : ℕ, ∀ {m r D : ℕ} {μ : List ℕ} {R₁sq Rsq : ℚ}, Params r D μ R₁sq Rsq → 1 ≤ m → r ≤ a * m →
      √(Rsq : ℝ) ≤ b * m ^ 2 → (dd r Rsq : ℝ) ≤ C * logb 2 (4 * m) ^ 2 := by
  obtain ⟨C, _, _, K₁, K₂, e, steps⟩ := exists_steps_le a b c
  refine ⟨h.stepped (fun _ _ cost => .inl fun _ _ => cost.scale) fun hB hq => ⟨_, pbd_factor hm hB hq K₁ e, ?_⟩,
    fun hD => h.stepped (fun _ _ cost => .inl fun _ _ => cost.scale) fun hB hq => ⟨_, pbd_factor hm hB hq K₂ e, ?_⟩,
    C, fun params pos => (steps pos).2.1 params⟩ <;>
    intro i N executions <;> rw [mul_comm] <;> push_cast [-Nat.cast_list_prod]
  exacts [((steps (pos i)).2.2 executions).1, ((steps (pos i)).2.2 executions).2 (hD i)]

end

/-- Lemma 37.15 (a) for executions inside one circuit: the bounds hold for its size. -/
theorem _root_.QL.CTrial.steps_two [Extra] (a b : ℕ) {Q : QCtx} {N W m k p : Q.par.ι → ℕ} {Rs : Q.par.ι → ℝ}
    {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] {R : ∀ j, Trial (Y j)} (hm : PBd Q.par m) (hp : PBd Q.par p)
    (h : CTrial Q N W R) (num : ∀ i, 1 ≤ k i ∧ k i ≤ 2 * m i ∧ Rs i ≤ b * m i ^ 2)
    (cost : ∀ i, CostTwo a (m i) (k i) (Rs i) (p i) (N i)) :
    CTrial Q (fun i => ⌊(k i * m i : ℝ) ^ logb 2 (Rs i)⌋₊) W R ∧
    CTrial Q (fun i => ⌊(k i * m i : ℝ) ^ (2 * logb 2 (m i))⌋₊) W R := by
  have le_floor {n p : ℕ} {x : ℝ} (h : n ≤ p * x) : n ≤ p * (⌊x⌋₊ + 1) := by
    grw [(Nat.lt_floor_add_one x).le] at h
    exact_mod_cast h
  have executions i : Executions (p i) (CostTwo a (m i) (k i) (Rs i) 2 ·) (N i) := by
    obtain ⟨k', r, Rsq, one_le, le_r, le_k, r_le, one_le_R, R_le, size⟩ := cost i
    have round : (⌈szK k' r Rsq⌉₊ : ℝ) ≤ (2 : ℕ) * szK k' r Rsq := by
      have one := one_le_szK (Rsq := Rsq) one_le (one_le.trans le_r)
      grw [(Nat.ceil_lt_add_one (zero_le_one.trans one)).le]
      push_cast
      linarith
    exact executions_inside ⟨k', r, Rsq, one_le, le_r, le_k, r_le, one_le_R, R_le, round⟩
      (by grw [size, ← Nat.le_ceil])
  obtain ⟨_, hp', le⟩ := exists_two_le hm a b num hp (.const 2)
  exact ⟨h.absorb hp' fun i => le_floor (le i _ (executions i)).1,
    h.absorb hp' fun i => le_floor (le i _ (executions i)).2⟩

/-! ## Texts with a fixed number of calls -/

open scoped ENNReal in
/-- One call, followed by at most `n` events. -/
theorem call_le {S : Interface} {L : Laws S} {q} {f : S.Answer q → ℝ≥0∞} {n : ℕ} (h : ∀ a, f a ≤ n) :
    L.fn 1 q f ≤ (n + 1 : ℕ) :=
  (Laws.fn_le_const fun a _ => h a).trans_eq (by simp [add_comm])

/-- A text that makes at most `E` calls, all within the bounds. -/
theorem of_calls {S S' : Interface} [InterfaceCode S] [InterfaceCode S'] {T : Task S} {T' : Task S'} {t M W M' W'}
    {u : ∀ q, Alg S (S'.Answer q)} (E : ℕ) (h : T.Solves t M W) (imp : T'.Implements T.ans T.laws u)
    (feas : ∀ c, Feas (.asked S' T'.Valid) (fun _ => T.small c) fun q => u q.1) (events : ∀ q L, (u q).events L ≤ E)
    (asks : ∀ q, T'.Valid q → (u q).Asks T.ans fun x => T.Valid x ∧ M x ≤ M' q ∧ W x ≤ W' q)
    (eps : ∀ q, T'.Valid q → SmallEps (T'.eps q)) : T'.Solves (fun q => tick.bind fun _ => (u q).subst t) M' W' :=
  .of_text h.served h.refines (fun _ _ _ => Task.ans_of_small) imp feas (.const E) (fun _ => events _ _) (.const 1)
    (fun q => by simpa only [Nat.cast_one, one_mul] using asks q.1 q.2) fun q v => SmallEps.lt_one (eps q v)

end QL.Pair
