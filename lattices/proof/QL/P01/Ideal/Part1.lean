/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Forms.Ideals
public import QL.Text.Alg.Ask.Task
import QL.LinAlg.Gram.Schmidt
import QL.Data.Sizes.Rules
import QL.Num.Logs.Basic
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Poly.Tactic.Reuse.Keep
public import QL.P01.Sampler.Calls

/-! # The algorithms of Part 1 in Section 30: Proposition 30.1, and the oracles for Propositions 7.5 and 7.3 -/

public section

namespace QL.Alg

variable {S : Interface} {α β : Type} [Enc α] {line : List ℕ} {t : Alg S β} {g : β → α} {ans : AllowedAnswers S}

theorem Sure.bind_step {P : α → Prop} (h : t.Sure ans fun b => P (g b)) :
    (t.bind fun b => .step line (g b)).Sure ans P := h.bind fun _ => .step

theorem Asks.bind_step {ok : S.Query → Prop} (h : t.Asks ans ok) : (t.bind fun b => .step line (g b)).Asks ans ok :=
  h.bind fun _ _ => .step

end QL.Alg

namespace QL.NumberFields

open Matrix Alg Sampler
open scoped ENNReal

/-! ## Short dual vectors with respect to a second inner product (Proposition 30.1) -/

section Shape

variable {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ} {H : Matrix (Fin m) (Fin m) ℚ} {sSq : ℚ}

/-- The hypotheses of Proposition 30.1; `Width` for `s/2` and `17/2` is the printed inequality (`width_iff`). -/
structure ShapeData (G X : Matrix (Fin m) (Fin m) ℤ) (H : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) : Prop where
  pos : 1 ≤ m
  form : Matrix.PosDef G
  posDef : H.PosDef
  short : IsShortDual G X ((12 * m) ^ 2)
  sSq_pos : 0 < sSq
  width : Width (realM G) (H.map (↑)) (√sSq / 2) (17 / 2)

/-- Condition (7.1) for a smaller number `x` and a larger width. -/
private theorem width_mono {G H : Matrix (Fin m) (Fin m) ℝ} {s s' x x' : ℝ} (h : Width G H s x) (hH : H.PosSemidef)
    (hs : s ≤ s') (hx : x' ≤ x) : Width G H s' x' := by
  obtain ⟨a, dominates, le⟩ := h
  refine ⟨max a 0, ?_, ?_⟩
  · simpa [sub_smul] using dominates.add (hH.smul (sub_nonneg.2 (le_max_left a 0)))
  · have norm_le : √(2 * x' * max a 0) ≤ √(2 * x * a) := by
      rcases le_total a 0 with ha | ha
      · simp [ha]
      · rw [max_eq_left ha]
        gcongr
    calc _ ≤ √(H⁻¹ * G).trace + √(2 * x * a) := by gcongr
      _ ≤ √(2 * Real.pi) * s := le
      _ ≤ √(2 * Real.pi) * s' := by gcongr

/-- Proof of 30.1: condition (7.1) holds, as `4 log 64 ≤ 17`. -/
theorem ShapeData.valid (h : ShapeData G X H sSq) : (formDraw G X H sSq).Valid := by
  have numbers : 4 * Real.log 64 ≤ 17 := by interval
  have log_le : 2 * Real.log (8 / (1 / 8 : ℚ)) ≤ 17 / 2 := by norm_num; linarith
  exact ⟨h.pos, h.form, h.posDef, h.short, h.sSq_pos, by norm_num [formDraw], by norm_num [formDraw],
    width_mono h.width (Matrix.posDef_map_ratCast_iff.2 h.posDef).posSemidef (half_le_self (Real.sqrt_nonneg _)) log_le⟩

/-- The Gram matrix of `‖·‖²/s²` on `Λ*`. -/
private noncomputable abbrev dualGram (H : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) : Matrix (Fin m) (Fin m) ℝ :=
  ((sSq : ℝ) • matR H)⁻¹

/-- Proof of 30.1: `ρ₂(Λ ∖ 0) ≤ 2 e^(-17/2)`, by Lemma 7.2 for the width `1/2`. -/
private theorem ShapeData.mass_le (h : ShapeData G X H sSq) :
    formMass ((4 : ℝ)⁻¹ • (dualGram H sSq)⁻¹) 0 - 1 ≤ 2 * Real.exp (-(17 / 2)) := by
  have hs : (0 : ℝ) < sSq := Rat.cast_pos.2 h.sSq_pos
  have hH : (matR H).PosDef := Matrix.posDef_map_ratCast_iff.2 h.posDef
  have half_sq : (√sSq / 2 : ℝ) ^ 2 = 4⁻¹ * sSq := by rw [div_pow, Real.sq_sqrt hs.le]; ring
  rw [nonsing_inv_nonsing_inv _ (hH.smul hs).isUnit_det, smul_smul, ← half_sq]
  exact h.width.mass h.form hH (by positivity) (by norm_num)

/-- As long as fewer than `m` samples are selected, the next one is not selected with probability at most `7/10`. -/
private theorem ShapeData.pr_select_eq (h : ShapeData G X H sSq) {l : List (Fin m → ℤ)} (hl : Selected H sSq l)
    (hm : l.length ≠ m) {μ : PMF (Fin m → ℤ)} (hμ : μ ∈ drawLaws (formDraw G X H sSq)) :
    μ.prob {y | select H sSq l y = l} ≤ 7 / 10 := by
  have : Nonempty (Fin m) := ⟨⟨0, h.pos⟩⟩
  have hs : (0 : ℝ) < sSq := Rat.cast_pos.2 h.sSq_pos
  have near : μ.totalVariation (formLaw (dualGram H sSq) 0) ≤ 1 / 8 := by
    have law : formLaw (matR (sSq • H))⁻¹ 0 = (formDraw G X H sSq).law :=
      congrArg (formLaw _) (funext fun _ => Rat.cast_zero.symm)
    rw [dualGram, show (sSq : ℝ) • matR H = matR (sSq • H) from (map_smul_ringHom (Rat.castHom ℝ) ..).symm, law]
    exact (hμ h.valid).trans_eq (by simp [formDraw])
  have selected : 3 / 10 ≤ μ.prob {y | select H sSq l y = l}ᶜ := by
    refine (le_pr_short ((Matrix.posDef_map_ratCast_iff.2 h.posDef).smul hs).inv h.mass_le near
      (mt hl.eq_top_iff.1 hm)).trans
      (μ.pr_mono fun y ⟨short, new⟩ => ?_)
    have passes : quad H⁻¹ (ratV y) ≤ 2 * m * sSq := by
      rw [Matrix.inv_smul_of_ne hs.ne', map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_le_iff₀' hs,
        Fintype.card_fin] at short
      rw [← Rat.cast_le (K := ℝ), ← Rat.coe_castHom, ← quad_map, ← Matrix.inv_map_ringHom]
      simpa using! short
    simpa [select, passes] using new
  rw [PMF.pr_compl] at selected
  linarith

/-- If `G ≤ a H` for positive definite forms on a space that is not zero, then `a` is positive. -/
theorem pos_of_posSemidef_sub {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R]
    {G H : Matrix (Fin m) (Fin m) R} {a : R} (hm : 1 ≤ m) (hG : G.PosDef) (hH : H.PosDef)
    (h : (a • H - G).PosSemidef) : 0 < a := by
  have diag_le : G ⟨0, hm⟩ ⟨0, hm⟩ ≤ a * H ⟨0, hm⟩ ⟨0, hm⟩ := by simpa using h.diag_nonneg (i := ⟨0, hm⟩)
  exact pos_of_mul_pos_left (hG.diag_pos.trans_le diag_le) hH.diag_pos.le

/-- The printed hypotheses of Proposition 30.1 give `ShapeData`. -/
theorem shapeData_of_printed (hm : 1 ≤ m) (hG : Matrix.PosDef G) (hH : H.PosDef)
    (hX : IsShortDual G X ((12 * m) ^ 2))
    (hs : √((matR H)⁻¹ * realM G).trace + √(17 * topEigen (realM G) (matR H)) ≤ √(Real.pi / 2) * √sSq) :
    ShapeData G X H sSq := by
  have width : Width (realM G) (matR H) (√sSq / 2) (17 / 2) := by
    have halved : √(Real.pi / 2) * √sSq = √(2 * Real.pi) * (√sSq / 2) := by logs
    rw [width_iff (posDef_realM hG) (Matrix.posDef_map_ratCast_iff.2 hH) (by norm_num), show (2 * (17 / 2) : ℝ) = 17 by
      norm_num]
    exact hs.trans_eq halved
  refine ⟨hm, hG, hH, hX, ?_, width⟩
  obtain ⟨a, dominates, le⟩ := width
  have ha : 0 < a := pos_of_posSemidef_sub hm (posDef_realM hG) (Matrix.posDef_map_ratCast_iff.2 hH) dominates
  have right_pos : 0 < √(2 * Real.pi) * (√sSq / 2) := lt_of_lt_of_le (by positivity) le
  have root_pos : 0 < √(sSq : ℝ) := by linarith [pos_of_mul_pos_right right_pos (Real.sqrt_nonneg _)]
  exact_mod_cast Real.sqrt_pos.1 root_pos

attribute [fields] instEncShapeQuery

/-- The input of the circuit of Proposition 7.3: the width `s`, the center `0`, the error bound `1/8`. -/
@[expose] def ShapeQuery.draw (q : ShapeQuery) : Draw := formDraw q.G q.X q.H q.sSq

/-- The hypotheses of Proposition 30.1 (`shapeData_of_printed`). -/
structure ShapeQuery.Valid (q : ShapeQuery) : Prop extends ShapeData q.G q.X q.H q.sSq where
  eps_pos : 0 < q.ε
  eps_le : q.ε ≤ 1 / 2

/-- Linearly independent `y_i ∈ Λ*` with `‖y_i‖² ≤ 2 m s²` or, with probability at most `ε`, "failure". -/
@[expose] def shapeTask : Task shapeSig where
  Valid := ShapeQuery.Valid
  Ok q o := ∀ Y ∈ o, Y.det ≠ 0 ∧ ∀ i, quad q.H⁻¹ (ratV (Y i)) ≤ 2 * q.m * q.sSq
  Good _ o := o ≠ none
  eps q := q.ε

/-- The algorithm consists of `3 m ⌈lg(m/ε)⌉` executions of the circuit of Proposition 7.3 on the input `draw`. In
`cost` the executions have the prices `p`, and a round of the loop costs `τ`. -/
structure ShapeQuery.Executions (q : ShapeQuery) : Prop where
  asks : q.alg.Asks ⊤ fun x => x = q.draw ∧ x.Valid
  count : q.m * blockLen q.m q.ε = 3 * q.m * ⌈Real.logb 2 (q.m / q.ε)⌉₊
  calls : q.alg.CallsAre (.replicate (q.m * blockLen q.m q.ε) q.draw)
  cost (L : Laws drawSig) (p τ) : q.alg.wp (L.fn p) τ 0 ≤ τ + (q.m * blockLen q.m q.ε : ℕ) * (τ + p q.draw)

/-- The further steps of Proposition 30.1, given a bound for the answers. -/
theorem ShapeQuery.feas_alg {Γ : Ctx} {q : Γ.ι → ShapeQuery} {ans : Γ.ι → AllowedAnswers drawSig} (hq : Poly Γ q)
    (answers : Small Γ (fun i => Fin (q i).m → ℤ) fun i => ans i (q i).draw) : Feas Γ ans fun i => (q i).alg := by
  have hm := ShapeQuery.polyU_m hq
  have hε := ShapeQuery.poly_ε hq
  keep length : Poly Γ fun i => UnaryNumber.mk (blockLen (q i).m (q i).ε) := by poly
  exact feas_gather hm (ShapeQuery.poly_G hq) (ShapeQuery.poly_X hq) (ShapeQuery.poly_H hq)
    (ShapeQuery.poly_sSq hq) length answers

/-- Proposition 30.1: the outputs, the executions of the circuit, the further steps. -/
theorem short_dual_vectors :
    shapeTask.Implements ⊤ drawLaws ShapeQuery.alg ∧ (∀ q : ShapeQuery, q.Valid → q.Executions) ∧
    ∀ {Γ : Ctx} {c : ℕ} {q : Γ.ι → ShapeQuery}, Poly Γ q → Feas Γ (fun _ => drawAns c) fun i => (q i).alg := by
  refine ⟨⟨fun _ _ => .step_bind sure_gather, fun q h => ?_⟩, fun q h => ?_, fun {Γ c q} hq => ?_⟩
  · refine (prob_mono fun _ _ => not_not.1).trans ?_
    exact prob_gather h.pos h.eps_pos h.eps_le (le_blockLen h.pos h.eps_pos h.eps_le)
      fun _ hl ne _ => h.pr_select_eq hl ne
  · have count : q.m * blockLen q.m q.ε = 3 * q.m * ⌈Real.logb 2 (q.m / q.ε)⌉₊ := by
      rw [blockLen_eq h.pos h.eps_pos]
      ring
    exact
      { asks := .step_bind (asks_gather.mono fun _ e => ⟨e, e ▸ h.valid⟩)
        count
        calls := Lists.callsAre (.step_bind (calls_gather _ _ _ _ _))
        cost := wp_gather }
  · have hm := ShapeQuery.polyU_m hq
    have call : Poly Γ fun i => (q i).draw := poly_draw hm (ShapeQuery.poly_G hq) (ShapeQuery.poly_H hq)
      (ShapeQuery.poly_X hq) (.pi_zero (.fin hm) (.const 0)) (ShapeQuery.poly_sSq hq) (.const (1 / 8))
    exact ShapeQuery.feas_alg hq (feas_draw call).small

end Shape

/-! ## The algorithms of Propositions 7.5 (with `ε = 1/2`), 7.3 and 30.1 as oracles -/

/-- Every output other than "failure" is a full-rank set of norm at most `12 m`. -/
@[expose] def dualAns : AllowedAnswers dualSig := fun q o => ∀ X ∈ o, IsShortDual q.2 X ((12 * q.1) ^ 2)

/-- … and for an integral form "failure" has probability at most `1/2`. -/
@[expose] def dualLaws : Laws dualSig := fun q =>
  {μ | (∀ o, μ o ≠ 0 → dualAns q o) ∧ (1 ≤ q.1 → Matrix.PosDef q.2 → μ.prob {none} ≤ 1 / 2)}

/-- The answers of every execution: nothing is assumed of the samples. -/
@[expose] def part1Ans : AllowedAnswers Part1 := dualAns.add (.add ⊤ shapeTask.ans)

/-- What Propositions 7.5, 7.3 and 30.1 say of the answers. -/
@[expose] def part1Laws : Laws Part1 := dualLaws.add (drawLaws.add shapeTask.laws)

/-- The calls of Section 30: on lattices of rank at most `n`; samples for forms `2 b'` with `b'` integral only. -/
@[expose] def Part1.Ok (n : ℕ) : Part1.Query → Prop
  | .inl q => 1 ≤ q.1 ∧ q.1 ≤ n ∧ Matrix.PosDef q.2
  | .inr (.inl q) => q.Valid ∧ q.m ≤ n ∧ ∃ G, q.G = 2 • G
  | .inr (.inr q) => q.Valid ∧ q.m ≤ n ∧ ∃ G, q.G = 2 • G

theorem good_part1 (p) : (part1Laws.fn p).Good part1Ans := by
  refine Laws.good_of ?_ p
  rintro (q | q | q) μ hμ a ha
  · exact hμ.1 a ha
  · trivial
  · exact fun valid => (hμ valid).1 a ha

section
variable {m n : ℕ} {G X : Matrix (Fin m) (Fin m) ℤ}

theorem sure_prepare : (prepare G).Sure part1Ans fun X => IsShortDual G X ((12 * m) ^ 2) :=
  .retry fun X h => h X rfl

theorem asks_prepare {ans} (h1 : 1 ≤ m) (hn : m ≤ n) (hG : Matrix.PosDef G) : (prepare G).Asks ans (Part1.Ok n) :=
  .retry (.ask ⟨h1, hn, hG⟩)

/-- The expected number of executions is at most `2`; one costs `T`, a round of the loop `τ`. -/
theorem wp_prepare (h1 : 1 ≤ m) (hG : Matrix.PosDef G) {p : Part1.Query → ℝ≥0∞} {T : ℝ≥0∞} (hp : p (.inl ⟨m, G⟩) ≤ T)
    (τ : ℝ≥0∞) : (prepare G).wp (part1Laws.fn p) τ 0 ≤ 2 * (τ + T) := by
  rw [add_comm]
  refine (Spends.retry (ans := ⊤) (ok := ⊤) (L := part1Laws) (P := ⊤) (t := ask (S := Part1) (.inl ⟨m, G⟩))
    ((Spends.call trivial).mono hp ?_) ((prob_ask_le fun μ hμ => hμ.2 h1 hG).trans_eq ?_)).cost
  · rintro (_ | _) - <;> trivial
  · simp [ENNReal.ofReal_inv_of_pos]

theorem ratM_two_smul (G : Matrix (Fin m) (Fin m) ℤ) : ratM (2 • G) = (2 : ℚ) • ratM G := by
  ext
  simp [two_mul]

theorem isForm_two_smul (hG : Matrix.PosDef G) : Matrix.PosDef (2 • G) :=
  Matrix.posDef_map_intCast_iff.1 ((ratM_two_smul G).symm ▸ hG.map_intCast.smul two_pos :)

/-- The `χ_i / 2`, given by the same integers as the `χ_i`, are as short for `2b` as the `χ_i` are for `b`. -/
theorem isShortDual_two_smul {R : ℚ} (hG : Matrix.PosDef G) (hX : IsShortDual G X R) : IsShortDual (2 • G) X R := by
  refine ⟨hX.det_ne, fun i => le_trans ?_ (hX.short i)⟩
  rw [dualSq, ratM_two_smul, Matrix.inv_smul_of_ne two_ne_zero, map_smul, Pi.smul_apply, smul_eq_mul, dualSq]
  linarith [hG.map_intCast.inv.quad_nonneg (ratV (X i))]

/-- Condition (7.1) for `2b` from `b ≤ a ⟨·,·⟩`: the operator `A` has trace at most `2am ≤ t` and norm at most
`2a ≤ ν`. -/
theorem width_two_smul {H : Matrix (Fin m) (Fin m) ℝ} (hH : H.PosDef) {a s x t ν : ℝ} (hx : 0 ≤ x)
    (h : (a • H - realM G).PosSemidef) (trace : 2 * a * m ≤ t) (norm : 2 * a ≤ ν)
    (hs : √t + √(2 * x * ν) ≤ √(2 * Real.pi) * s) : Width (realM (2 • G)) H s x := by
  have doubled : ((2 * a) • H - realM (2 • G)).PosSemidef := by
    convert h.smul (zero_le_two (α := ℝ)) using 1
    ext
    simp [two_mul]
    ring
  have trace_le : (H⁻¹ * realM (2 • G)).trace ≤ 2 * a * m := by
    simpa [Matrix.mul_sub, nonsing_inv_mul _ hH.isUnit_det] using Matrix.trace_inv_mul_nonneg hH doubled
  exact ⟨2 * a, doubled, le_trans (by grw [trace_le, trace, norm]) hs⟩

theorem sqrt_add_sqrt_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : √u + √v ≤ √(2 * (u + v)) := by
  refine Real.le_sqrt_of_sq_le (add_sq_le.trans_eq ?_)
  rw [Real.sq_sqrt hu, Real.sq_sqrt hv]

/-- Lemma 7.2 for `2b` and `x = 2 log y`. -/
theorem mass_le_of_width {H : Matrix (Fin m) (Fin m) ℝ} {s y : ℝ} (hG : Matrix.PosDef G) (hH : H.PosDef) (hs : 0 < s)
    (hy : 2 ≤ y) (h : Width (realM (2 • G)) H √s (2 * Real.log y)) : formMass (s • H) 0 - 1 ≤ 2 / y ^ 2 := by
  have one_le : 1 ≤ 2 * Real.log y := by logs [hy]
  calc formMass (s • H) 0 - 1 = formMass (√s ^ 2 • H) 0 - 1 := by rw [Real.sq_sqrt hs.le]
    _ ≤ 2 * Real.exp (-(2 * Real.log y)) := h.mass (isForm_two_smul hG) hH (by positivity) one_le
    _ = 2 / y ^ 2 := by logs [hy]

theorem posSemidef_cast {H : Matrix (Fin m) (Fin m) ℚ} {a : ℚ} (h : (a • H - ratM G).PosSemidef) :
    ((a : ℝ) • H.map ((↑) : ℚ → ℝ) - realM G).PosSemidef := by
  convert Matrix.posSemidef_map_ratCast_iff.2 h using 1
  ext
  simp

end

/-- The answers in `part1Ans`; the samples and the outputs of 30.1 have bit lengths bounded by polynomials that `c`
names. -/
@[expose] def part1Bits (c : ℕ) : AllowedAnswers Part1 :=
  dualAns.add ((drawAns c.unpair.1).add (shapeTask.small c.unpair.2))

theorem part1Bits_le {c : ℕ} : ∀ q a, part1Bits c q a → part1Ans q a
  | .inl _, _, h => h
  | .inr (.inl _), _, _ => trivial
  | .inr (.inr _), _, h => Task.ans_of_small h

/-- A matrix is doubled in polynomial time. -/
theorem poly_double {Γ : Ctx} {m : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} (hG : Poly Γ G) :
    Poly Γ fun i => 2 • G i := by
  refine .resize (hG.matrix_smul (Poly.ring_nsmul (.const 2) .var)) (PBd.of_le (hG.leafCount.mul (.const 4)) fun i =>
    ?_)
  refine leafCount_fun_le_mul (f := (G i).row) (k := 3) fun j => leafCount_fun_le_mul (k := 3) fun l => ?_
  have bits := size_natAbs_add_two_le (G i j l)
  have double := leafCount_int_le_of_le (z := 2 • G i j l) (k := (G i j l).natAbs.size + 1) (by
    rw [abs_nsmul, Int.abs_eq_natAbs, pow_succ', nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.lt_size_self _).le)
  exact double.trans (show _ ≤ leafCount (G i j l) * (3 + 1) by omega)

theorem feas_askDraw {Γ : Ctx} {c : ℕ} {q : Γ.ι → Draw} (hq : Poly Γ q) :
    Feas Γ (fun _ => part1Bits c) fun i => ask (Part1.draw (q i)) := .ask (by poly) (feas_draw hq).small

/-- The vectors are short for `H⁻¹`, so their coordinates have about as many bits as `H` and `s²`. -/
theorem feas_askShape {Γ : Ctx} {c : ℕ} {q : Γ.ι → ShapeQuery} (hq : Poly Γ q) (hm : PBd Γ fun i => (q i).m)
    (hH : PBd Γ fun i => leafCount (q i).H) (hs : PBd Γ fun i => leafCount (q i).sSq) (valid : ∀ i, (q i).Valid) :
    Feas Γ (fun _ => part1Bits c) fun i => ask (Part1.shape (q i)) := by
  have entries := hH.add ((hm.add (.const 1)).add hs)
  have short : Small Γ (fun i => Matrix (Fin (q i).m) (Fin (q i).m) ℤ) fun i Y =>
      ∀ j, quad (q i).H⁻¹ (ratV (Y j)) ≤ 2 * (q i).m * (q i).sSq := by
    refine (Small.finPi hm (.finPi hm (.int_abs_le_two_pow entries))).mono fun i Y h j l => ?_
    have posDef := (valid i).posDef
    have diag : (q i).H⁻¹⁻¹ l l ≤ 2 ^ leafCount (q i).H := by
      rw [nonsing_inv_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.1 posDef.isUnit)]
      exact (le_abs_self _).trans (rat_abs_le_of_leafCount (leafCount_entry_le ..))
    have value : 2 * (q i).m * (q i).sSq ≤ 2 ^ ((q i).m + 1 + leafCount (q i).sSq) := by
      logs [(valid i).sSq_pos, rat_abs_le_of_leafCount (x := (q i).sSq) le_rfl]
    have bound := abs_intCast_le_mul posDef.inv diag ((h j).trans value)
    rw [pow_add]
    exact_mod_cast bound
  have answers : Small Γ (fun i => Option (Matrix (Fin (q i).m) (Fin (q i).m) ℤ)) fun i o =>
      ∀ Y ∈ o, ∀ j, quad (q i).H⁻¹ (ratV (Y j)) ≤ 2 * (q i).m * (q i).sSq := by size
  exact .ask (by poly) (answers.mono fun i o h Y hY => ((h (valid i)).1 Y hY).2)

theorem feas_prepare {Γ : Ctx} {ans : Γ.ι → AllowedAnswers Part1} {m : Γ.ι → ℕ}
    {G : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℤ} (hm : PBd Γ m) (hG : Poly Γ G) (form : ∀ i, Matrix.PosDef (G i))
    (dual : ∀ i q a, ans i (.inl q) a → dualAns q a := by exact fun _ _ _ h => h) :
    Feas Γ ans fun i => prepare (G i) := by
  have entries : PBd Γ fun i => (m i + 4) * 2 + leafCount (G i) := by poly
  have short : Small Γ (fun i => Matrix (Fin (m i)) (Fin (m i)) ℤ) fun i X => IsShortDual (G i) X ((12 * m i) ^ 2) := by
    refine (Small.finPi hm (.finPi hm (.int_abs_le_two_pow entries))).mono fun i X h j l => ?_
    have radius : (12 * m i : ℚ) ≤ 2 ^ (m i + 4) := by
      rw [pow_add]
      linarith [Nat.cast_le_two_pow (K := ℚ) (m i), (m i).cast_nonneg (α := ℚ)]
    have diag : G i l l ≤ 2 ^ leafCount (G i) := (le_abs_self _).trans (abs_le_of_leafCount (leafCount_entry_le ..))
    have square := (sq_le_dualSq_mul (form i) (X j) l).trans (mul_le_mul ((h.short j).trans
      (pow_le_pow_left₀ (by positivity) radius 2)) (Int.cast_le.2 diag)
      (form i).map_intCast.diag_pos.le (by positivity))
    rw [pow_add, pow_mul]
    exact (sq_abs (X j l) ▸ Int.le_self_sq _).trans (by exact_mod_cast square)
  have answers : Small Γ (fun i => Option (Matrix (Fin (m i)) (Fin (m i)) ℤ)) fun i => dualAns ⟨m i, G i⟩ := by
    size [dualAns]
  have query : Poly Γ fun i => (UnaryNumber.mk (m i), G i) := by poly
  exact (Feas.ask (S := fun _ => Part1) (q := fun i => .inl ⟨m i, G i⟩) ((PolyT.const _).cons query)
    (answers.mono fun i => dual i ⟨m i, G i⟩)).retry

end QL.NumberFields
