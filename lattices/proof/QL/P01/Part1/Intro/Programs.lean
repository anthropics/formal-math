/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Part1.Machine.Circuits
import QL.Quantum.Long.Closings.Given
import QL.P01.Part1.Intro.Stabilizer
import QL.P01.Part1.Remarks
public import QLStatement.P01.Lemmas.States.Prep
import QL.Quantum.Built.OneCircuit.Independence
import QL.Num.Logs.Basic
import QL.P01.Part1.States
import QL.Machine.Runs.Halting
import QL.P01.Sieve.Group.Params
public import QLStatement.P01.Side.PartOne
import QL.P01.LongCircuits.Sampler

/-! # Sentences of Section 1 on circuits and programs -/

public section

namespace QL.IntLat

open Real Long Sieve Sampler Pair
open Crypto (toWords Prog)

/-! ## The class state -/

/-- PAPER. Section 1.2, class states: if `2^κ ≥ C R log²(r R)`, the residues of the `b(y_j, χ_i)` modulo `2^κ` determine
the Gaussian tuple `Y` with high probability (Proposition 3.8 with the parameters of Table 5.1): one map takes every
vector that has the residues of `y_j` to `y_j`. -/
theorem residues_determine {r : ℕ} {R : ℚ} (hr : 1 ≤ r) (hR : 2 ≤ R) {G W : Matrix (Fin r) (Fin r) ℤ}
    (hG : Matrix.PosDef G)
    (hW : IsShortDual G W R) {κ : ℕ} (hκ : 1152 * R * log (r * R) ^ 2 ≤ 2 ^ κ) : ∃ read : (Fin r → ℚ) → Fin r → ℚ,
    1 - 1 / (16 * parN r R) ^ 2 ≤
      (PMF.pi fun _ : Fin (4 * r * parD r R) => law (ratM G) (dualLat G) (parD r R * R)).prob
      {Y | ∀ j y',
        (∀ i, ∃ n : ℤ, (ratM G).bilin y' (dualRows G W i) = (ratM G).bilin (Y j) (dualRows G W i) + 2 ^ κ * n) →
        read y' = Y j} := by
  refine ⟨reading W κ, ?_⟩
  have wide : 2 * parD r R * R ≤ 2 ^ κ := by exact_mod_cast (Part1.parameters_le hr hR).1.trans hκ
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le'
    (one_le_two.trans ((two_le_parKappa hr hR).trans (parKappa_le_iff.2 wide)))
  have mass := one_sub_mass_le hG hr hR hW (par_read hr hR).1 wide
  have error := (sqrt_le_left (by positivity)).1 (par_error hr hR).2
  have nonneg : 0 ≤ (4 * r * parD r R + r + r * (4 * r * parD r R) : ℝ) * exp (-parD r R) := by positivity
  rw [div_pow, one_pow, mul_assoc 3] at error
  refine (sub_le_comm.1 (mass.trans ((le_mul_of_one_le_left nonneg (by norm_num)).trans error))).trans ?_
  exact PMF.pr_mono _ fun Y hY j y' residues => reading_eq_of_residues hG hW.det_ne residues (hY.2 j)

/-- The error bound `ε = 1 / (16 N)` has polynomially many bits. -/
private theorem leafCount_error_le {r : ℕ} {R : ℚ} (hr : 1 ≤ r) (hR : 2 ≤ R) :
    leafCount (1 / (16 * parN r R) : ℚ) ≤ 28 * parLam r R ^ 2 + 24 := by
  have pos : 0 < parN r R := parN_pos hr
  have den : (1 / (16 * parN r R) : ℚ).den ≤ 2 ^ (7 * parLam r R ^ 2 + 4) := by
    rw [show (1 / (16 * parN r R) : ℚ) = ((16 * parN r R : ℕ) : ℚ)⁻¹ by simp, Rat.inv_natCast_den_of_pos (by omega),
      pow_add]
    linarith [parN_le hr hR]
  have abs_le : |(1 / (16 * parN r R) : ℚ)| ≤ 2 ^ 0 := by logs
  exact (leafCount_rat_le_of_le den abs_le).trans_eq (by ring)

/-- PAPER. Section 1.4, hidden subgroups: each of the `N = 2^(O(log²(r R)))` copies of the class state that Algorithm
4.10 uses is prepared by a circuit of size polynomial in the bit length `β` of the input, with errors whose sum is at
most `1/8` (Proposition 3.8, proof of Theorem 5.2). The circuit is that of 3.8 with the bound `β'` that the circuit of
Theorem 5.2 hands to it. -/
theorem PrepCircuit.copies [Means] {𝒢 : GateSet} {P : Prog Empty Empty} {C : ℕ} (h : PrepCircuit 𝒢 P C) {r β : ℕ}
    {R : ℚ} (hr : 1 ≤ r) (hR : 2 ≤ R) (rank : r ≤ β) (bits : leafCount R ≤ β) :
    let (d, κ, ε, β') := (parD r R, parKappa r R, (1 / (16 * parN r R) : ℚ), classBits r β R)
    (parN r R : ℝ) ≤ 2 ^ (252 * log (r * R) ^ 2) ∧ ∃ error : ℝ, parN r R * error ≤ 1 / 8 ∧
      Common.Builds 𝒢 P (UnaryNumber.mk r, UnaryNumber.mk β', R, UnaryNumber.mk d, UnaryNumber.mk κ, ε)
      ((β + 2) ^ (10 * C))
        (fun x : UnitsData r β' R => prepCircuit β' R d κ ε x.G x.W) ∧
      ∀ x : UnitsData r β' R, StateNear id ((prepCircuit β' R d κ ε x.G x.W).mat · ())
        (besideZero (classVector x.G κ √(d * R) √(d * R * (r + 2 * d) / 3) (4 * r * d))) error := by
  have one_le : (1 : ℚ) ≤ parN r R := mod_cast parN_pos (R := R) hr
  obtain ⟨builds, near⟩ := h r (classBits r β R) R (parD r R) (parKappa r R) _ hr hR
    (by positivity) (one_div_le_one_div_of_le two_pos (by linarith)) (Nat.add_le_add_right (bits.trans (by omega)) _)
    (par_read hr hR).1 (parKappa_le_iff.1 le_rfl)
  refine ⟨(Part1.parameters_le hr hR).2, _, parN_mul_error_le hr hR, fun x => ?_, near⟩
  have size : classBits r β R + parD r R + parKappa r R + 2 ≤ (β + 2) ^ 10 := by
    have lam : parLam r R ≤ β + β + 2 :=
      parLam_le (rank.trans β.lt_two_pow_self.le) ((le_abs_self _).trans (rat_abs_le_of_leafCount bits))
    calc _ ≤ 2 * β + (28 * parLam r R ^ 2 + 24) + 16 * parLam r R ^ 2 + 4 * parLam r R + 2 := by
          unfold classBits
          gcongr
          exacts [leafCount_error_le hr hR, le_rfl, mod_cast parKappa_le_mul hr hR]
      _ ≤ 2 * β + (28 * (β + β + 2) ^ 2 + 24) + 16 * (β + β + 2) ^ 2 + 4 * (β + β + 2) + 2 := by gcongr
      _ ≤ 2 ^ 8 * (β + 2) ^ 2 := by nlinarith only [β.zero_le]
      _ ≤ (β + 2) ^ 10 := by logs
  have bound : (classBits r β R + parD r R + parKappa r R + 2 : ℝ) ^ C ≤ (β + 2) ^ (10 * C) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (mod_cast size) C
  exact (builds x).mono bound bound fun _ good => ⟨good.1.trans bound, good.2⟩

/-! ## Vectors of norm one -/

/-- PAPER. Section 1.2, the hidden subgroup: all vectors of norm one in `J` are computed from a full-rank set in `J♯` of
norm at most `R^(1/2)` (Theorem 5.2): with probability at least `3/4` the output contains `ℤ u` for every such vector
`u`. In the written output `±u` is a row (`UnitsOnTables.vectors`). -/
theorem UnitsCircuit.vectors [Means] [Elimination] {𝒢 : GateSet} {P : Prog Empty Empty} {C : ℕ}
    (h : UnitsCircuit 𝒢 P C) {r β : ℕ} {R : ℚ} (hr : 1 ≤ r) (rank : r ≤ β) (hR : 2 ≤ R) (bits : leafCount R ≤ β)
    (x : UnitsData r β R) : ∃ μ, (unitsTrial β R x.G x.W).HasLaw μ ∧
      3 / 4 ≤ μ.prob {l | ∀ u, quad (ratM x.G) (ratV u) = 1 → ℤ ∙ u ∈ l} := by
  obtain ⟨_, -, h⟩ := h
  obtain ⟨-, outputs⟩ := h r β R hr rank hR bits
  obtain ⟨μ, law, -, complete⟩ := outputs x
  refine ⟨μ, law, complete.trans (μ.pr_mono fun l all u unit => ?_)⟩
  obtain ⟨summand, indecomposable⟩ := span_unit x.form
    (Int.cast_eq_one.1 ((quad_map (Int.castRingHom ℚ) x.G u).symm.trans unit))
  exact (all _).2 ⟨summand, indecomposable⟩

/-! ## Repeated samples -/

/-- The output of a program that halts has a law. -/
theorem _root_.QL.HaltsOn.exists_law {P : Prog Empty Empty} {ps input T} (halts : HaltsOn P ps input T) (m : ℕ) :
    ∃ ν : PMF (BitVec m), ∀ good, ν.prob {y | good y} = outputWeight P ps T input good := by
  classical
  obtain ⟨ν, mean⟩ := Machine.exists_law_avg (K := emptyLaw) (m := m) (Tape.avg_const (haltsOn_iff_ceases.1 halts) 1)
  refine ⟨ν, fun good => ?_⟩
  rw [← ENNReal.toReal_ofReal (outputWeight_nonneg good), ← emptyLaw_avg_ite, mean fun y => if good y then 1 else 0,
    PMF.prob, PMF.toOuterMeasure_apply]
  simp [Set.indicator_apply]

/-- Proof of Corollary 1.5: if after every past `x ∼ μ` (`χ` and the earlier results) the probability of `A` in a fresh
execution, with the law `κ x`, is close to `d`, then so it is conditionally on every event `B` of the past. -/
private theorem abs_pr_sub_le_of_fresh {H Y : Type} (μ : PMF H) (κ : H → PMF Y) {A : Set Y} {d ε : ℝ}
    (h : ∀ x, |(κ x).prob A - d| ≤ ε) (B : Set H) :
    |(μ.bind fun x => (κ x).map (x, ·)).prob {z | z.1 ∈ B ∧ z.2 ∈ A} - d * μ.prob B| ≤ ε * μ.prob B := by
  set joint := μ.bind fun x => (κ x).map (x, ·) with hjoint
  have upper : joint.prob {z | z.1 ∈ B ∧ z.2 ∈ A} ≤ (d + ε) * μ.prob B :=
    Part1.independence μ κ (A := fun _ => A) (fun x => by linarith [(abs_le.1 (h x)).2]) B
  have upper_compl : joint.prob {z | z.1 ∈ B ∧ z.2 ∈ Aᶜ} ≤ (1 - d + ε) * μ.prob B :=
    Part1.independence μ κ (A := fun _ => Aᶜ) (fun x => by linarith [(abs_le.1 (h x)).1, (κ x).pr_compl A]) B
  have marginal : joint.map Prod.fst = μ := by simp [hjoint, pmf]
  have cover : Prod.fst ⁻¹' B ⊆ {z | z.1 ∈ B ∧ z.2 ∈ A} ∪ {z | z.1 ∈ B ∧ z.2 ∈ Aᶜ} :=
    fun z hz => (em (z.2 ∈ A)).imp (And.intro hz) (And.intro hz)
  have split : μ.prob B ≤ joint.prob {z | z.1 ∈ B ∧ z.2 ∈ A} + joint.prob {z | z.1 ∈ B ∧ z.2 ∈ Aᶜ} :=
    calc μ.prob B = joint.prob (Prod.fst ⁻¹' B) := by rw [← PMF.pr_map, marginal]
      _ ≤ joint.prob ({z | z.1 ∈ B ∧ z.2 ∈ A} ∪ {z | z.1 ∈ B ∧ z.2 ∈ Aᶜ}) := joint.pr_mono cover
      _ ≤ _ := joint.pr_union_le ..
  rw [abs_le]
  constructor <;> linarith

open Program in
/-- Convention A.9, Independence, for programs: a bound for every single execution holds conditionally on the past. -/
theorem _root_.QL.Program.NearAfter.of_near {P} {H α₀ α β Y : Type} [Enc α₀] [Enc α] [Enc β] (past : PMF H) {x₀ : α₀}
    {x : H → α} {N} {f : β → Y} {D ε e} (h : ∀ a, ReturnsAfter P x₀ (x a) N N (Samples (x a) e f D ε)) :
    NearAfter P past x₀ x N f D ε := fun κ₀ long _ few input given => by
  choose unique m qubits T le halts μ near law using fun a => h a κ₀ long _ (few a) _ (given a)
  exact ⟨μ, fun a => ⟨unique a, m a, qubits a, T a, le a, halts a, μ a, rfl, law a⟩,
    fun B S => abs_pr_sub_le_of_fresh past _ (near · |>.2 S) B⟩

/-- PAPER. Corollary 1.5 (b), last sentence. The past `x` consists of `χ` and the results of the earlier executions of
`𝒜₁`. -/
theorem CorSampler.conditionally [Means] [Elimination] {A₀ A₁ : Prog Empty Empty} {N e₀ e}
    (h : CorSampler A₀ A₁ N e₀ e) {m : ℕ} (hm : 1 ≤ m) {G : Matrix (Fin m) (Fin m) ℤ} {ε Sg c} (wide : IsWide G Sg ε)
    {H : Type} (past : PMF H) {χ : H → Matrix (Fin m) (Fin m) ℤ} (ok : ∀ x, IsInput G (χ x) ε) :
    Program.NearAfter A₁ past (G, ε, Sg, c) (fun x => (G, χ x, ε, Sg, c)) (N m) id (gaussProb G Sg c) ε :=
  .of_near past fun x => h.2.2.2 m hm G (χ x) ε Sg c (ok x) wide

/-! ## A round -/

/-- The inputs of a round: a full-rank set of norm greater than `12 m`. -/
private structure RoundInp extends DualInp where
  X : Matrix (Fin m) (Fin m) ℤ
  det : X.det ≠ 0
  long : (12 * m) ^ 2 < Sampler.normSq G X

/-- Section 1.4, new results, and the Overview (class states), by the proof of Proposition 7.5. -/
theorem exists_round : ∃ᵈ (P : Source) (C : ℕ), OneRound P.prog C := by
  obtain ⟨t, ht⟩ := exists_server
  have input := Poly.given (x := fun p : RoundInp => (p.G, p.X, p.ε))
  obtain ⟨hG, hX, hε⟩ := And.intro input.fst (And.intro input.snd.fst input.snd.snd)
  have hm := hG.enum_of_matrix.un
  have round (p : RoundInp) := Part1.outline_round p.hm p.det p.long rfl
  have form (p : RoundInp) : Matrix.PosDef ((⌈Sampler.normSq p.G p.X / (12 * p.m) ^ 2⌉₊ : ℤ) • p.G) :=
    have := p.hm
    isForm_smul p.form (Nat.ceil_pos.2 (div_pos (lt_trans (by positivity) p.long) (by positivity)))
  have size := gauge_front_decoder hm (·.hm) _ same_rank
  obtain ⟨P, C, books, H⟩ := Program.exists_runsGiven ht.answersOn
    (u := fun p : RoundInp => (Alg.step [7, 5, 1] (ratM p.G)⁻¹).bind fun I =>
      (Alg.step [7, 5, 2] (normBy I p.X)).bind fun lSq =>
      (Alg.step [7, 5, 4] (factorOf false p.m lSq)).bind fun a => shape ((a : ℤ) • p.G) p.X p.ε)
    (.step_share hG.matrix_intCast.matrix_inv fun inverse =>
      .step_share (poly_normSq_of hG.weaken inverse hX.weaken) fun norm =>
      .step_share (poly_factorOf hm.toPoly.weaken.weaken norm) fun ha =>
      ht.timed_shape hm.weaken⁺ (hG.weaken.weaken.weaken.matrix_smul (by exact ha.weaken.int_natCast.int_mul .var))
        (·.1.1.1.hm) (form ·.1.1.1) hε.weaken⁺ hX.weaken⁺ fun p => (round p.1.1.1).1)
    size size fun _ => le_rfl
  refine ⟨P, C, books, fun m hm G X ε hG det long pos le => ?_⟩
  let p : RoundInp := ⟨⟨m, G, ε, hm, hG, pos, le⟩, X, det, long⟩
  exact (H p C le_rfl).imp fun _ below => Program.succeeds_of_below below (mod_cast pos.le)
    (.step_bind <| .step_bind <| .step_bind <| ht.refinesTop.sure_subst ((shape_spec.sure hm).mono
      fun _ short Y mem => ⟨(short Y mem).det_ne, (round p).2 Y (short Y mem)⟩))
    ((Alg.prob_mono fun _ _ => not_not.1).trans (ht.prob_shape hm (form p) (round p).1 pos le))

end QL.IntLat
