/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Closings.Untold
public import QL.P03.PartOne.Checks
public import QL.P03.PartOne.ShortDual
public import QL.P02.QKit
import QL.P03.PartOne.Written
public import QL.P03.Composition.Control
import QL.Num.Logs.Basic

/-! # Paper 3, coherent calls written out (Section 2.1), Corollary 5.2 and Theorem A on the trusted machine -/

public section

namespace QL.P03

open Alg QL.Common Matrix Real
open scoped NNReal

attribute [local instance] P02.Turns.machine

/-- No assumption. P03 Section 2.1: coherent calls, with any advice, are written out in time linear in the size of the
given circuit. -/
theorem exists_writesOut (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Gates.Kitted G] (a C : ℕ) :
    ∃ᵈ (l : ℕ) (w : BinaryTree × ℕ × ℕ), WritesOut G l a C (Expand.writer l w) := by
  obtain ⟨_, _⟩ := Gates.Kitted.exists_letters (G := G)
  obtain ⟨l, narrow⟩ := Expand.exists_narrow (G := G)
  obtain ⟨w, out⟩ := Expand.exists_writesOut narrow a C
  exact ⟨l, w, out⟩

/-! ## Corollary 5.2 -/

/-- The constant of Corollary 5.2. -/
@[expose] def fixedC : ℕ := 16 * cA

/-- The bound for the number of coherent calls. -/
@[expose] noncomputable def fixedCalls (m : ℕ) (δ : ℚ) : ℕ := callsA fixedC m δ

/-- The hypotheses on the numbers. -/
@[sign] structure FixedParams (m n q g : ℕ) (α2 δ : ℚ) : Prop where
  (m1 : 1 ≤ m) (n1 : 1 ≤ n) (q2 : 2 ≤ q) (g1 : 1 ≤ g) (α0 : 0 < α2) (δ0 : 0 < δ) (δ1 : δ ≤ 1)

/-- With a box that has advantage `δ`, the algorithm `t` finds a short vector with probability at least one half, with
room for the errors `s` of the circuits. -/
@[expose] def FindsKernel [HMode] [Phase] [Among] {m n : ℕ} (q g : ℕ) [NeZero q] [NeZero g]
    (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ) (a o : ℕ) (t : Alg holeSig (Option (Fin m → ℤ))) : Prop :=
  ∀ β : HBox a o, β.Plain → Among.ok β.env →
    (δ : ℝ) ≤ Cryptography.testAdvantage (fun b => hbit β (modBits b)) (rounded q g √α2 A) (uniformLaw _) →
      ∀ s, (t.risk β s
      fun y => ¬∃ x ∈ y, ShortKernel q A (normA fixedC m α2 δ) x) ≤ .ofReal (1 - 1 / 2 - 0.01) + s

theorem ceil_one_div_div_le (δ : ℚ) (k : ℕ) : ⌈1 / (δ / k)⌉₊ ≤ k * ⌈1 / δ⌉₊ :=
  one_div_div δ k ▸ Nat.ceil_div_le k δ

namespace FixedParams

variable {m n q g : ℕ} {α2 δ : ℚ} (h : FixedParams m n q g α2 δ)
include h

theorem half : FixedParams m n q g α2 (δ / 2) := { h with δ0 := half_pos h.δ0, δ1 := by linarith [h.δ0, h.δ1] }

private theorem range : Range m δ := ⟨h.m1, h.δ0, h.δ1⟩

private theorem data (A : Matrix (Fin m) (Fin n) ℤ) : Data (qBasisQ q A) (α2 * q ^ 2) :=
  ⟨isUnit_det_qBasisQ (one_le_two.trans h.q2), by num [h.α0, h.q2]⟩

private theorem log_nonneg : 0 ≤ log (2 * m / δ) := Real.log_nonneg (by num [h.m1, h.δ0, h.δ1])

private theorem log_half_le : log (2 * m / (δ / 2 : ℚ)) ≤ 2 * log (2 * m / δ) := by logs [h.m1, h.δ0, h.δ1]

private theorem callsA_half_le : callsA cA m (δ / 2) ≤ fixedCalls m δ := by
  have log_nonneg := h.half.log_nonneg
  refine Nat.floor_mono ?_
  calc _ ≤ cA * m ^ 7 / (δ / 2 : ℚ) * (2 * log (2 * m / δ)) ^ 3 := by gcongr; exact h.log_half_le
    _ = _ := by
      rw [fixedC]
      push_cast
      ring

private theorem mul_normA_le : q * normA cA m (α2 * q ^ 2) (δ / 2) ≤ normA fixedC m α2 δ := by
  logs [h.q2, h.α0, h.log_half_le, h.log_nonneg, h.half.log_nonneg, normA, fixedC]

private theorem g_le : g ≤ 2 ^ fixP m q g α2 δ := by
  have large : _ ≤ (2 : ℝ) ^ fixP m q g α2 δ := (fixP_spec m q g α2 δ).1
  obtain ⟨m1, -, q2, -, -, δ0, δ1⟩ := h
  have root : 0 ≤ 1 / √(α2 : ℝ) := by positivity
  have real : (g : ℝ) ≤ 2 ^ fixP m q g α2 δ :=
    calc (g : ℝ) = 1 * g * 1 ^ 2 * (1 + 0) / 1 := by ring
      _ ≤ 4 * g * m ^ 2 * (2 * q + 1 / √(α2 : ℝ)) / δ := by gcongr <;> num
      _ ≤ _ := large
  exact_mod_cast real

/-- The entries of `B` and of the reduced matrix `A` lie between `0` and `q`, and `g ≤ 2^p`. -/
theorem reduced (A : Matrix (Fin m) (Fin n) ℤ) : Reduced q g (fixP m q g α2 δ) (qBasisQ q A) (reduceMod q A) := by
  have pos : (0 : ℤ) < q := by num [h.q2]
  refine ⟨h.g_le, fun i l => ?_, fun i l => ⟨Int.emod_nonneg _ pos.ne', (Int.emod_lt_of_pos _ pos).le⟩⟩
  obtain ⟨nonneg, le⟩ := qBasis_mem (A := A) (one_le_two.trans h.q2) i l
  exact ⟨Rat.den_intCast _, Int.cast_nonneg nonneg, (Int.cast_le.2 le).trans_eq (Int.cast_natCast q)⟩

/-- The success probability of Theorem A, for the distinguisher `𝒟` that is built from `𝒟₀`. -/
private theorem risk_shortDual_le [HMode] [Phase] [Among] [P02.Turns] [Alphabet] [NeZero q] [NeZero g]
    {A : Matrix (Fin m) (Fin n) ℤ} {r u} (hr : MeanQ r) (hu : SamplerQ u) {acc}
    (hδ : (δ : ℝ) ≤ Cryptography.testAdvantage acc (rounded q g √α2 A) (uniformLaw _))
    {β : HBox (m * fixP m q g α2 δ) 1} (hβ : β.Plain) (env : Among.ok β.env)
    (law : boxLaw _ β = wrap q g A _ (fixJ n q δ) acc) (s) :
    ((shortDual r u h.m1 (qBasisQ q A) (α2 * q ^ 2) (δ / 2) (fixP m q g α2 δ)).risk β s fun d =>
      ¬∃ x ∈ d.map (scaleUp q), ShortKernel q A (normA fixedC m α2 δ) x) ≤
        .ofReal (1 - 1 / 2 - 0.01) + s := by
  have advantage : ((δ / 2 : ℚ) : ℝ) ≤ advantage (qBasisQ q A) _ √(α2 * q ^ 2 : ℚ) (boxLaw _ β) := by
    rw [law]
    push_cast
    rw [sqrt_mul' _ (sq_nonneg _), sqrt_sq q.cast_nonneg]
    exact half_le_advantage h.m1 h.α0 h.δ0 hδ
  refine le_trans (risk_mono fun y fails => ?_)
    ((shortDual_spec hr hu).risk (h.data A) h.half.range hβ advantage env s)
  rintro ⟨d, rfl, short⟩
  obtain ⟨ne, kernel, norm_le⟩ := short.scaleUp (one_le_two.trans h.q2)
  exact fails ⟨_, rfl, ne, kernel, norm_le.trans h.mul_normA_le⟩

end FixedParams

section
variable [HMode] [Phase]

private theorem risk_marked {α β γ : Type} [Enc β] [Enc γ] {a o : ℕ} {δ : HBox a o} {t : γ → Alg holeSig α} {l l' s}
    {v : γ} {f : α → β} {P} :
    ((Alg.step l v).bind fun y => (t y).bind fun d => .step l' (f d)).risk δ s P = (t v).risk δ s (P <| f ·) := rfl

variable [Among] [P02.Turns] [P02.Turns.Built] [Alphabet] [Alphabet.Built] [Fact HMode.allow]

/-- P03 Corollary 5.2, for boxes: Theorem A is applied to the distinguisher `𝒟`; the output is `x = q d`. -/
theorem exists_fixed {Γ : Ctx} {m n q g a o : Γ.ι → ℕ} [∀ i, NeZero (q i)] [∀ i, NeZero (g i)]
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} {α2 δ : Γ.ι → ℚ} (hm : PolyU Γ m) (hn : PolyU Γ n)
    (hq : Poly Γ q) (hg : Poly Γ g) (hA : Poly Γ A) (hα : Poly Γ α2) (hδ : Poly Γ δ)
    (ins : ∀ i, a i = m i * Nat.clog 2 (g i * q i)) (out : ∀ i, o i = 1)
    (h : ∀ i, FixedParams (m i) (n i) (q i) (g i) (α2 i) (δ i)) :
    ∃ t, HFast Γ a o (fun i => ⌈1 / δ i⌉₊) (fun i => fixedCalls (m i) (δ i)) t ∧
      ∀ i, FindsKernel (q i) (g i) (A i) (α2 i) (δ i) (a i) (o i) (t i) ∧
        Follows (a i) (o i) (fixedText thmA (q i) (g i) (A i) (α2 i) (δ i)) (t i) := by
  obtain rfl := funext ins
  obtain rfl := funext out
  obtain ⟨r, hr⟩ := exists_meanQ
  obtain ⟨u, hu⟩ := exists_samplerQ
  have hp := polyU_fixP hm hq hg hα hδ fun i => ⟨(h i).m1, (h i).g1, (h i).α0, (h i).δ0⟩
  have hj : PolyU Γ fun i => fixJ (n i) (q i) (δ i) := by poly
  have hB : Poly Γ fun i => qBasisQ (q i) (A i) := by poly [poly_qBasis hn hq hA fun i => one_le_two.trans (h i).q2]
  let recorded i :=
    (qBasisQ (q i) (A i), UnaryNumber.mk (fixP (m i) (q i) (g i) (α2 i) (δ i)), UnaryNumber.mk (fixJ (n i) (q i) (δ i)),
    reduceMod (q i) (A i), α2 i * q i ^ 2)
  have record : Poly Γ recorded := hB.mk (hp.mk (hj.mk (by poly)))
  let Δ := Γ.ext _ fun i y => y = recorded i
  have held : Poly Δ fun x => recorded x.1 := Poly.var.congr fun x => x.2.2
  have dual := (shortDual_spec hr hu).fast (Γ := Δ) (hn := fun x => (h x.1).m1) (δ := fun x => δ x.1 / 2) held.fst
    held.snd.snd.snd.snd (by poly) held.snd.fst (fun x => (h x.1).data _) fun x => (h x.1).half.range
  obtain ⟨T, unit, -⟩ := exists_feeding (Γ := Δ) hm.weaken hn.weaken hq.weaken hg.weaken held.snd.fst
    held.snd.snd.fst held.fst held.snd.snd.snd.fst fun x => (h x.1).reduced _
  obtain ⟨written, fast, acts, follows⟩ := unit.write [5, 2, 2] dual
  have scaled := fast.bind (N' := fun _ => 0) (c' := fun _ => 0)
    (k := fun x d => .step [5, 2, 9] (d.map (scaleUp (q x.1)))) (.step _ (by poly))
  have whole : HFast Γ (fun i => m i * Nat.clog 2 (g i * q i)) (fun _ => 1) (fun i => ⌈1 / (δ i / 2)⌉₊)
      (fun i => callsA cA (m i) (δ i / 2)) fun i => (Alg.step [5, 2, 1] (recorded i)).bind fun _ =>
        (written ⟨i, _, rfl⟩).bind fun d => .step [5, 2, 9] (d.map (scaleUp (q i))) :=
    .step_share record fun known => scaled.le (Ctx.Le.refl.ext.cut known fun _ => rfl)
  have unit_le i : ⌈1 / (δ i / 2)⌉₊ ≤ ⌈1 / δ i⌉₊ * 2 := (ceil_one_div_div_le _ 2).trans_eq (mul_comm ..)
  refine ⟨_, whole.mono (.const 2) unit_le fun i => (h i).callsA_half_le, fun i => ⟨fun β hβ env hδ s => ?_, ?_⟩⟩
  · obtain ⟨β', ⟨plain, env', -⟩, law, le⟩ := acts ⟨i, _, rfl⟩ β hβ env
    have wrapped := funext fun y => (hbit_ofFn ..).symm.trans (law _ _ (dist_feedText _ _ _ _ _ y))
    rw [risk_marked]
    exact (le ..).trans ((h i).risk_shortDual_le hr hu hδ plain env' wrapped s)
  · have printed := follows ⟨i, _, rfl⟩ _ ((shortDual_spec hr hu).follows ((h i).data _) (h i).half.range)
    unfold fixedText
    exact Follows.calling (S := ⟨_, fun _ => _⟩) (H := fun _ => written ⟨i, _, rfl⟩) (ans := ⊤) (fun _ _ _ => trivial)
      (.step_bind (.bind (.ask printed) fun _ _ => .step))

end

variable {G : Type} [Gates G]

/-- The inputs of Corollary 5.2, without the circuit. -/
structure FixedData : Type where
  (m n q g : ℕ)
  [nq : NeZero q]
  [ng : NeZero g]
  A : Matrix (Fin m) (Fin n) ℤ
  (α2 δ : ℚ)
  params : FixedParams m n q g α2 δ

attribute [instance] FixedData.nq FixedData.ng

/-- How they are given. -/
abbrev FixedData.data (x : FixedData) : Matrix (Fin x.m) (Fin x.n) ℤ × ℕ × ℕ × ℚ × ℚ := (x.A, x.q, x.g, x.α2, x.δ)

/-- The number of input qubits of the circuit. -/
abbrev FixedData.ins (x : FixedData) : ℕ := x.m * Nat.clog 2 (x.g * x.q)

variable (G) in
/-- The inputs with the circuit. -/
structure FixedIn : Type extends FixedData where
  D : Common.QuantumCircuit G
  test : IsTest D (m * Nat.clog 2 (g * q))

/-- The algorithm of Corollary 5.2 on these inputs. -/
theorem exists_fixed_told [HMode] [Phase] [Among] [P02.Turns] [P02.Turns.Built] [Alphabet] [Alphabet.Built]
    [Fact HMode.allow] :
    ∃ t, HFast (told 0 FixedData.data) FixedData.ins (fun _ => 1) (fun x => ⌈1 / x.δ⌉₊)
        (fun x => fixedCalls x.m x.δ) t ∧
      ∀ x, FindsKernel x.q x.g x.A x.α2 x.δ x.ins 1 (t x) ∧
        Follows x.ins 1 (fixedText thmA x.q x.g x.A x.α2 x.δ) (t x) := by
  have given : Poly (told 0 FixedData.data) fun x => (UnaryNumber.mk 0, x.A, x.q, x.g, x.α2, x.δ) := .given
  have hn := Poly.un_dim (given.snd.fst.app (Poly.fin_mk (h := fun x : FixedData => x.params.m1) (.const 0)))
  exact exists_fixed (by poly) hn (by poly) (by poly) (by poly) (by poly) (by poly) (fun _ => rfl) (fun _ => rfl)
    FixedData.params

section
variable (H : Type) [Gates H] [Gates.Matrices H] [Enc H] [Spelling H] [HMode] [Phase] [Among] [P02.Turns]

/-- The program writes the circuits of Corollary 5.2 over the gates `H`. -/
@[expose] def ControlsOver (κ : Guest) (e : ℕ) : Prop := ∀ x : FixedData, ∃ t,
  let _ := Alphabet.of H
  Controls H κ 0 x.data x.ins 1 (fixedSize e x.δ x.data) (fixedCalls x.m x.δ) t ∧
    FindsKernel x.q x.g x.A x.α2 x.δ x.ins 1 t ∧ Follows x.ins 1 (fixedText thmA x.q x.g x.A x.α2 x.δ) t

theorem exists_controlsOver [Enc.Injective H] [Spelling.Polys H] [P02.Turns.Built] [@Alphabet.Built _ _ _ (.of H)]
    [Fact HMode.allow] : ∃ᵈ (κ : Guest) (e : ℕ), ControlsOver H κ e := by
  let _ := Alphabet.of H
  obtain ⟨t, fast, finds⟩ := exists_fixed_told
  obtain ⟨κ, e, controls⟩ := exists_controls H fast
  exact ⟨κ, e, fun x => ⟨t x, controls x, finds x⟩⟩

variable {H} in
theorem ControlsOver.fixedBy [Hosts H] {E : HEnv} [Spelling.Sound H E] [hosting : Hosting H E] {κ e}
    (h : ControlsOver H κ e) : FixedBy H κ.s.oalg fixedC e := by
  intro G _ _ _ m n q g _ _ A α2 δ ⟨a, o, w, l⟩ m1 n1 q2 α0 δ0 δ1 hD
  obtain ⟨wf, rfl : a = _, rfl : o = _⟩ := id hD
  obtain ⟨t, controls, finds, follows⟩ := h ⟨m, n, q, g, A, α2, δ, m1, n1, q2, NeZero.one_le, α0, δ0, δ1⟩
  refine ⟨controls.coherent wf fun μ below acc tests hδ => below.le_pr (by norm_num) ?_,
    follows_of_executes controls.plays.carries.executes wf follows hosting.env⟩
  exact prob_le_risk.trans ((finds _ (Common.QuantumCircuit.plain_box wf E) hosting.env (tests.eq hD E ▸ hδ) _).trans
    (add_tolerance_le le_rfl (by norm_num)))

end

/-- `ControlsOver` for the gates of the machine. -/
abbrev ControlsFixed (κ : Guest) (e : ℕ) : Prop := ControlsOver Crypto.Gate κ e

theorem exists_controlsFixed : ∃ᵈ (κ : Guest) (e : ℕ), ControlsFixed κ e := exists_controlsOver Crypto.Gate

variable [Gates.Matrices G] [Gates.Lawful G]

/-- A law that is close to that of the output has the event with probability `1/2`: the errors of the words, at most
`2^(-7)`, are below the margin `0.01` of the analysis (a step of the machine; the paper has exact gates). -/
theorem half_le_pr [HMode] [Phase] {α : Type} {a o : ℕ} {t : Alg holeSig α} {β : HBox a o} {P : α → Prop}
    (h : (t.risk β 0 fun y => ¬P y) ≤ .ofReal (1 - 1 / 2 - 0.01) + (0 : ℝ≥0)) {μ μ' : PMF α} {k : ℕ}
    (law : t.Dist (holeLaws β) μ) (near : μ'.totalVariation μ ≤ 2⁻¹ ^ (k + 7)) : 1 / 2 ≤ μ'.prob {y | P y} := by
  have exact := (law.within (s := 0)).le_pr (p := 0.51) (by norm_num) (h.trans_eq (by norm_num))
  have close := μ.pr_le_add_tv μ' {y | P y}
  have small : (2⁻¹ : ℝ) ^ (k + 7) ≤ 2⁻¹ ^ 7 := half_pow_le (Nat.le_add_left ..)
  rw [PMF.tv_comm] at near
  linarith

variable [Enc G] [Gates.Turned G]

omit [Gates.Turned G] in
/-- No assumption. P03 Corollary 5.2, for a program whose runs can be stopped: it is the one that Corollary 12.1 runs
over `G`. -/
theorem exists_fixedGuest [Letters G] [Gates.Equipped G] {τ : P02.Turns} {W}
    (worded : @P02.Turns.Worded (HMode.plain.gates G) .none τ (Letters.env G) W) :
    ∃ᵈ (κ : Guest) (l : ℕ) (w : BinaryTree × ℕ × ℕ) (r : Play.Herald × ℕ) (s : Expand.Linear) (e : ℕ),
      @ControlsOver G _ _ _ _ (HMode.all.gates G) .none (.only (Letters.env G)) τ κ e ∧
      Fixed G κ.s.oalg (Expand.unroller l w κ.s.oalg r) (Expand.machine l w κ.s.oalg s) fixedC e := by
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have data : Poly (told 0 fun x : FixedIn G => x.data) fun x => (x.A, x.q, x.g, x.α2, x.δ) := poly_told.2
  let alphabet := Alphabet.of G
  have written := Alphabet.built_over G .all id
  have built := built_of_worded worded
  have allowed : Fact HMode.allow := ⟨trivial⟩
  have kitted : Gates.Kitted G := ⟨_, inferInstance⟩
  obtain ⟨t, fast, finds⟩ := exists_fixed_told
  obtain ⟨κ, e, controls⟩ := exists_controls G fast
  have known : (told 0 fun x : FixedIn G => x.data).Le (told 0 FixedData.data) FixedIn.toFixedData :=
    Poly.le_given (x := fun x : FixedData => (UnaryNumber.mk 0, x.data)) .given
  have fitted : HFast (told 0 fun x : FixedIn G => x.data) (·.D.inputQubits) (·.D.outputQubits) (fun x => ⌈1 / x.δ⌉₊)
      (fun x => fixedCalls x.m x.δ) fun x => t x.toFixedData :=
    have h := fast.le known
    ⟨h.brisk, fun x => x.test.ins ▸ x.test.out ▸ h.wf x, h.calls, h.cost⟩
  obtain ⟨l, w, r, s, Z, width, forms⟩ := exists_linearOf fitted (·.test.wf)
    (fun x => Nat.ceil_pos.2 (one_div_pos.2 x.params.δ0)) (by poly) κ.s e fun x => (controls _).plays.carries
  refine ⟨κ, l, w, r, s, e, fun x => ⟨t x, controls x, finds x⟩, l, Z, width, inferInstance, inferInstance,
    P02.Prep.series, τ, inferInstance, ?_⟩
  intro m n q g _ _ A α2 δ ⟨a, o, wires, gates⟩ m1 n1 q2 α0 δ0 δ1 hD
  obtain ⟨wf, rfl : a = _, rfl : o = _⟩ := id hD
  let x : FixedIn G := ⟨⟨m, n, q, g, A, α2, δ, m1, n1, q2, NeZero.one_le, α0, δ0, δ1⟩, _, hD⟩
  obtain ⟨μ, law⟩ := fitted.exists_dist x (x.D.box wf x.D.blank (Letters.env G))
  obtain ⟨_, -, only⟩ := fitted.exists_law x (x.D.box wf x.D.blank (Letters.env G))
  obtain ⟨coherent, unrolled, machine⟩ := forms x μ law
    ((controls x.toFixedData).coherent wf fun _ below => (only _ below).trans (only _ law.below).symm)
  have near μ' (close : PMF.totalVariation μ' μ ≤ 2⁻¹ ^ (bitSize x.data + 7)) : FindsShort fixedC q g A α2 δ x.D μ' :=
    fun acc tests hδ => half_le_pr ((finds _).1 _ (Common.QuantumCircuit.plain_box _ _) rfl (tests.eq hD _ ▸ hδ) 0)
      law close
  exact ⟨μ, near μ ((PMF.tv_self _).le.trans (by positivity)), coherent, unrolled, machine.mono le_rfl near,
    follows_of_executes (controls x.toFixedData).plays.carries.executes wf (finds x.toFixedData).2 rfl⟩

/-! ## Theorem A -/

omit [Enc G] [Gates.Turned G] [Gates.Lawful G] in
private theorem exists_shortDual_told [HMode] [Phase] [Among] [P02.Turns] [P02.Turns.Built] [Alphabet] [Alphabet.Built]
    [Fact HMode.allow] :
    ∃ t, HFast (told 0 (Instance.data (G := G))) (fun I => I.n * I.p) (fun _ => 1) (fun I => ⌈1 / I.δ⌉₊)
        (fun I => callsA cA I.n I.δ) t ∧
      ∀ I, Follows (I.n * I.p) 1 (thmA I.B I.τ2 I.δ I.p) (t I) ∧ ∀ β : HBox (I.n * I.p) 1, β.Plain → Among.ok β.env →
        I.acc = boxLaw I.p β → ∀ μ μ' k, (t I).Dist (holeLaws β) μ → μ'.totalVariation μ ≤ 2⁻¹ ^ (k + 7) →
          I.Finds cA μ' := by
  obtain ⟨r, hr⟩ := exists_meanQ
  obtain ⟨u, hu⟩ := exists_samplerQ
  have given : Poly (told 0 (Instance.data (G := G)))
    fun I => (UnaryNumber.mk 0, I.B, I.τ2, I.δ, unary I.p) := .given
  have precision : PolyU _ (Instance.p (G := G)) := given.snd.snd.snd.snd.un_length.congr (by simp)
  have spec := shortDual_spec hr hu
  have fast := spec.fast (hn := Instance.one_le) (B := Instance.B) (τ2 := Instance.τ2) (δ := Instance.δ)
    (by poly) (by poly) (by poly) precision Instance.isData Instance.range
  refine ⟨_, fast, fun I => ⟨spec.follows I.isData I.range, fun β plain env acc _ _ _ law near hadv => ?_⟩⟩
  exact half_le_pr (spec.risk (hn := I.one_le) I.isData I.range plain (acc ▸ hadv) env 0) law near

variable (G) in
/-- No assumption. P03 Theorem A: in the cost model of the paper, with the circuits written out, and on the quantum
machine. -/
theorem exists_thmA : ∃ᵈ (s : Made) (l : ℕ) (w : BinaryTree × ℕ × ℕ) (r : Play.Herald × ℕ) (e : ℕ) (s' : Expand.Linear),
    ThmA G s.oalg (Expand.unroller l w s.oalg r) (Expand.machine l w s.oalg s') cA e := by
  obtain ⟨_, _, τ, W, worded⟩ := Gates.Turned.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have given : Poly (told 0 (Instance.data (G := G))) fun I => (I.B, I.τ2, I.δ, unary I.p) := poly_told.2
  obtain ⟨t, fast, spec⟩ := @exists_shortDual_told G _ _ _ _ _ τ (built_of_worded worded) (.of G)
    (Alphabet.built_over G .all id) ⟨trivial⟩
  obtain ⟨s, l, w, r, s', e, Z, width, closed⟩ := exists_linearFor (I := fun I => I) fast
    (fun I => Nat.ceil_pos.2 (one_div_pos.2 I.δ_pos)) (by poly)
  refine ⟨s, l, w, r, e, s', l, Z, width, inferInstance, inferInstance, P02.Prep.series, τ, inferInstance, fun I => ?_⟩
  obtain ⟨⟨μ, β, ⟨plain, same, acc, law⟩, coherent, written, machine⟩, follows⟩ := closed I
  have near μ' := (spec I).2 β plain same acc μ μ' (bitSize I.data) law
  exact ⟨μ, near μ ((PMF.tv_self _).le.trans (by positivity)), coherent, written, machine.mono le_rfl near,
    follows _ (spec I).1⟩

end QL.P03
