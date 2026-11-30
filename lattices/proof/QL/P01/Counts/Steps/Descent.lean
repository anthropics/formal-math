/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Steps.Quadric
public import QL.P01.Descent.Step
import QL.P01.Data.Invariants
import QL.Poly.Given.Held
import QL.Poly.Tactic.Reuse.Keep
import QL.P01.RankTwoQueryBits
import QL.P01.Data.Checked
import QL.P01.RankTwoOracle.Basic
import QL.P01.DescentSetup.Forms
import QL.P01.Data.Input.Place

/-! # Steps and bit lengths in the improvement step and procedure (Construction 22.10, Construction 22.16; Proposition
D.4) -/

public section

/-! ## Algorithms with a sampling oracle and a rank-two oracle: bit lengths of the answers (Proposition D.4, Step 2) -/

namespace QL

open Matrix RankTwo Alg

@[instance_reducible] noncomputable instance {k : ℕ} : InterfaceCode (Two (EN k)) :=
  @instInterfaceCodeAdd SamplingAndCoins (planeSig (EN k)) _ _

/-- The answers of a rank-two oracle: the correct ones, and all whose length is bounded with the exponent `ca`
(Convention 17.8). -/
@[expose] def planeAns {k : ℕ} (ca : ℕ) (a₀ : ℚ) : AllowedAnswers (planeSig (EN k)) :=
  fun q a => q.Correct a₀ a ∨ 2 * leafCount a ≤ (2 * leafCount q) ^ ca

/-- The answers of a sampling oracle, any random bits, and the answers of a rank-two oracle. -/
@[expose] def twoAns {k : ℕ} (cs ca : ℕ) (a₀ : ℚ) : AllowedAnswers (Two (EN k)) := (baseAns cs).add (planeAns ca a₀)

theorem twoAns_of_correct {k cs ca : ℕ} {a₀ : ℚ} :
    ∀ q a, (baseAns cs).add (correct (E := EN k) a₀) q a → twoAns cs ca a₀ q a
  | .inl _, _ => id
  | .inr _, _ => .inl

variable {Γ : Ctx} {cs ca : ℕ} {k : Γ.ι → ℕ} {a₀ : Γ.ι → ℚ} {q : ∀ i, Query (EN (k i))}

/-- The HNF basis of a submodule does not depend on the metric. -/
private theorem written_congr {E ι : Type} [Field E] [NumberField E] [QCoord E] [Fintype ι] [DecidableEq ι]
    [Enumeration ι] {U U' : LatData E ι} (e : U.ideal = U'.ideal) (S : Submodule E (ι → E)) :
    U.written S = U'.written S := by
  cases U
  cases U'
  cases e
  rfl

section
variable (hk : PolyU Γ fun i => 2 ^ k i)
include hk

/-- Proposition D.4, Step 2, trials: the bit length of a correct answer (Lemma C.6). The degree `hk` follows from `hq`
(`Poly.query_degree`); it is named apart from the size of `q`. -/
theorem Small.correct (hq : Poly Γ q) (ha : Poly Γ a₀) :
    Small Γ (fun i => Answer (EN (k i))) fun i => (q i).Correct (a₀ i) :=
  have line : Small Γ (fun i => (standard (EN (k i))).Sub) fun i S =>
      -((0 : ℕ) : ℝ) ≤ (q i).data.lat.metric.degree ((q i).data.lat.intersection S) :=
    (Small.sat_sub hk .const (Query.poly_data hq) (.const 0)).of_leafCount_le fun i S h =>
      -- in both data all coefficient ideals are `1`
      ⟨(q i).data.hold S.span, h, (congrArg leafCount (written_congr (U := standard _) (U' := (q i).data)
        (.trans (b := fun _ => 1) rfl rfl) S.span)).le⟩
  ((Small.integralForm hk .const (Query.poly_data hq) (ha.rat_mul (Query.poly_x hq)).leafCount).sum line).mono
    fun i a h => by
      cases a with
      | inl H => exact ⟨h.1, _, (le_abs_self _).trans (rat_abs_lt_two_pow_leafCount _).le, h.3⟩
      | inr S => exact le_trans (by simpa using (q i).kappa_nonneg) h.2.le

theorem Small.planeAns (hq : Poly Γ q) (ha : Poly Γ a₀) :
    Small Γ (fun i => Answer (EN (k i))) fun i => planeAns ca (a₀ i) (q i) :=
  (correct hk hq ha).or
    (.of_le (((PBd.const 2).mul hq.leafCount).pow ca) fun _ _ => (Nat.le_mul_of_pos_left _ two_pos).trans)

@[poly] theorem Feas.askPlane (hq : Poly Γ q) (ha : Poly Γ a₀) :
    Feas Γ (fun i => twoAns cs ca (a₀ i)) fun i => askPlane (q i) :=
  .ask ((PolyT.const _).cons hq) (.planeAns hk hq ha)

end

/-- An algorithm that does not call the rank-two oracle. -/
@[poly 1100] theorem Feas.inl_two {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg SamplingAndCoins (β i)}
    (h : Feas Γ (fun _ => baseAns cs) t) :
    Feas Γ (fun i => twoAns (k := k i) cs ca (a₀ i)) fun i => (t i).inl := .inl h

end QL

/-! ## An improvement step and the improvement procedure -/

set_option linter.unusedSectionVars false

namespace QL

open Matrix Descent Alg RankTwo

section

variable {Γ : Ctx} {k : Γ.ι → ℕ} {ι υ : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
  [∀ i, Fintype (υ i)] [∀ i, Enumeration (υ i)] [∀ i, Enc (υ i)] [∀ i, Under (k i) (ι i) (υ i)]
  {J : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))}

variable (Γ k ι υ) in
/-- The text for the submodule under a line, and writing its HNF basis, take polynomial time. -/
structure Descent.Under.Fast : Prop where
  text {Δ : Ctx} {π} (o : Δ.Le Γ π) {ans} {y : ∀ p, ι (π p) → EN (k (π p))} :
    Poly Δ y → Feas Δ ans fun p => Under.text (υ := υ (π p)) (y p)
  held {Δ : Ctx} {π} (o : Δ.Le Γ π) {W : ∀ p, Submodule (EN (k (π p))) (υ (π p) → EN (k (π p)))} :
    Poly Δ W → Poly (β := fun p => Held (k (π p)) (ι (π p)) (υ (π p))) Δ W

local_rules Descent.Under.Fast

end

variable {Γ : Ctx} {cs ca : ℕ} {k : Γ.ι → ℕ} {ι ι' υ 𝒜 : Γ.ι → Type} {κ : ∀ i, 𝒜 i → Type}
  [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
  [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι' i)] [∀ i, Enumeration (ι' i)] [∀ i, Enc (ι' i)]
  [∀ i, Enc.Injective (ι' i)] [∀ i, Fintype (υ i)] [∀ i, Enumeration (υ i)] [∀ i, Enc (υ i)]
  [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] [∀ i, OrderBot (𝒜 i)] [∀ i, Enumeration (𝒜 i)]
  [∀ i, Enc (𝒜 i)] [∀ i, Enc.Injective (𝒜 i)] [∀ i α, Fintype (κ i α)] [∀ i α, DecidableEq (κ i α)]
  [∀ i α, Enumeration (κ i α)] [∀ i α, Enc (κ i α)] [∀ i α, Enc.Injective (κ i α)]
  {C : ∀ i, Calculus (EN (k i)) (ι i) (ι' i) (υ i) (𝒜 i) (κ i)} {P : Γ.ι → Par} {μ : Γ.ι → ℚ}
  {c : ∀ i, MForm (EN (k i)) (ι i)} {d : ∀ i, Pair (k i) (ι i)} {G : ∀ i, Matrix (ι i) (ι i) (EN (k i))}
  {H : Γ.ι → List (List ℤ)} {a : ∀ i α, MForm (EN (k i)) (κ i α)}

private theorem t_reduce {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (d : Pair k ι) (ξ : ι → EN k) :
    d.t (d.reduce ξ) = d.t ξ - nearestInt (d.t ξ) := by
  rcases eq_or_ne (d.χ ⬝ᵥ d.Φ'⁻¹ *ᵥ d.χ) 0 with h | h
  · have z : coord (0 : EN k) = fun _ => 0 := by rw [← zero_smul ℚ (0 : EN k), coord_smul, zero_smul]; rfl
    have e : nearestInt (0 : EN k) = 0 := by
      simp only [nearestInt, roundInt, neg_zero, z, round_zero, Int.cast_zero, neg_eq_zero]; rw [← z, ofCoord_coord]
    simp [Pair.t, Pair.u, axis, h, e]
  · rw [Pair.reduce, Pair.t, sub_dotProduct, smul_dotProduct, show d.χ ⬝ᵥ d.u = 1 by
      rw [Pair.u, axis, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ h], smul_eq_mul, mul_one, Pair.t]

private theorem bits_query_le {k : ℕ} (P : Par) {t : EN k} (h : ∀ j, |coord t j| ≤ 1 / 2) :
    (P.query t).bits ≤ 2 ^ 10 * 2 ^ k * (2 ^ k + leafCount P.Θ) := by
  obtain ⟨n, hn⟩ := P.pow.exists_nat (by exact_mod_cast P.one_le)
  have hn : P.Θ = 2 ^ n := by exact_mod_cast hn
  have q := P.isQuery_query t h
  have : n < leafCount P.Θ := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℚ))).1
    (hn.ge.trans_lt ((le_abs_self _).trans_lt (rat_abs_lt_two_pow_leafCount _)))
  exact (q.bits_le_of_eq hn).trans (Nat.mul_le_mul_left _ (by omega))

/-- The encoding of an input: the two unit ideals, the lists of the indices, and at most four times the bit length. -/
private theorem leafCount_query_le {k : ℕ} (q : Query (EN k)) :
    leafCount q ≤ leafCount (fun _ : Fin 2 => (1 : FractionalIdealOf (EN k))) +
      (3 * leafCount (Enumeration.list : List (Fin 2)) + 4 * leafCount (Enumeration.list : List (Fin (2 ^ k)))) +
        4 * q.bits := by
  have code : leafCount q = leafCount (fun _ : Fin 2 => (1 : FractionalIdealOf (EN k))) + leafCount q.gram +
      leafCount q.x := rfl
  have count : q.bits = bits q.data.ideal + bits q.gram + bits q.x := rfl
  have rows : leafCount q.gram = leafCount (Enumeration.list : List (Fin 2)) +
      (leafCount (q.gram 0) + leafCount (q.gram 1)) :=
    (leafCount_fun (δ := fun _ => Fin 2 → EN k) q.gram).trans (by rw [Enumeration.sum_map_list, Fin.sum_univ_two])
  have rows' : bits q.gram = bits (q.gram 0) + bits (q.gram 1) := Fin.sum_univ_two fun a => bits (q.gram a)
  have first := leafCount_vec_le_bits (q.gram 0)
  have second := leafCount_vec_le_bits (q.gram 1)
  have number := leafCount_rat_le_size q.x
  rw [Fintype.card_fin] at first second
  rw [bits_rat] at count
  have := Nat.size_pos.2 q.x.pos
  omega

/-- A reduced sample. -/
def Descent.Reduced {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] (L : NLat (EN k) ι) (d : Pair k ι)
    (ξ : ι → EN k) : Prop := ∃ y, ξ = d.reduce (L.ofCoords y)

section Trials
variable {k cs ca : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [Enumeration ι] [Enc ι] [DecidableEq ι'] [Enumeration ι'] [Enc ι']
  [Enumeration υ] [Enc υ] {C : Calculus (EN k) ι ι' υ 𝒜 κ} {P : Par} {μ : ℚ} {c : MForm (EN k) ι} {d : Pair k ι}
  {G : Matrix ι ι (EN k)} {H : List (List ℤ)}

/-- The functional `ξ - z_ℓ χ` of a trial: `ξ` has passed the test, and `ℓ` is a correct answer of the rank-two
oracle. -/
def Descent.Calculus.IsEquation (C : Calculus (EN k) ι ι' υ 𝒜 κ) (P : Par) (μ : ℚ) (d : Pair k ι) (u : ι → EN k) :
    Prop :=
  ∃ ξ ℓ, Reduced C.L d ξ ∧ C.SampleTest P.Θ μ d ξ ∧ (P.query (d.t ξ)).Correct P.a₀ (.inr ℓ) ∧ u = ξ - slope ℓ • d.χ

variable [Under k ι υ] [C.Lined] [Nonempty ι]

/-- Proof of D.4, Step 2, trials: what is passed on is the HNF basis of `Σ ∩ J`, where `J` is the intersection of the
kernels of fewer than `rk Σ` functionals `ξ - z_ℓ χ`. -/
theorem Descent.exists_kernels (symm : ∀ u, (C.lift₀ u).IsSymm)
    (r : Reach (twoAns cs ca P.a₀) (C.trial P P.query μ c d G) (C.L.data.written ⊤) H) :
    ∃ (J : Submodule (EN k) (ι → EN k)) (l : List (ι → EN k)), H = C.L.data.written J ∧ 0 < Module.finrank (EN k) J ∧
      l.length + Module.finrank (EN k) J ≤ Fintype.card ι ∧ (∀ u ∈ l, C.IsEquation P μ d u) ∧
      ∀ y, y ∈ J ↔ ∀ u ∈ l, u ⬝ᵥ y = 0 := by
  induction r with
  | refl => exact ⟨⊤, [], rfl, by simp [Fintype.card_pos]⟩
  | tail _ o ih =>
    obtain ⟨⟨⟩⟩ | ⟨y, F | S, passed, correct, out⟩ := Calculus.out_trial symm o
    · exact ih
    · cases ((Calculus.plain_form correct).out ..).1 out
    obtain ⟨J, l, rfl, pos, length_le, equations, kernel⟩ := ih
    rw [(Calculus.plain_line correct).out, Calculus.lineResult, LatData.read_written] at out
    split_ifs at out <;> cases out
    · by_cases same : d.cut J (d.reduce (C.L.ofCoords y)) (Descent.slope S) = J
      · exact ⟨J, l, congrArg _ same, pos, length_le, equations, kernel⟩
      · have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left same)
        exact ⟨_, _ :: l, rfl, by omega, by rw [List.length_cons]; unfold Pair.cut; omega,
          List.forall_mem_cons.2 ⟨⟨_, S, ⟨y, rfl⟩, passed, correct, rfl⟩, equations⟩,
          fun z => by rw [Pair.mem_cut, List.forall_mem_cons, kernel, and_comm]⟩
    · exact ⟨⊤, [], rfl, by simp [Fintype.card_pos]⟩

end Trials

variable [∀ i, Under (k i) (ι i) (υ i)]

section Step

variable (hk : PolyU Γ fun i => 2 ^ k i) (hz : PolyIdx₂ Γ ι ι' κ) (hC : Poly Γ C) (hle : PolyLe Γ 𝒜)
  (hu : Under.Fast Γ k ι υ) (hP : Poly Γ P) (hc : Poly Γ c) (whole : Poly Γ fun i => (C i).L.data.written ⊤)
include hk hz hC hle hu hP hc whole

omit [∀ i, Under (k i) (ι i) (υ i)] hu whole in
private theorem Feas.lineTests {J : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))}
    {Y : ∀ i, Submodule (ON (k i)) (ι i → EN (k i))} [∀ i, IsFG (Y i)] {y₀ : ∀ i, ι i → EN (k i)} (hJ : Poly Γ J)
    (hY : Poly Γ Y) (hy₀ : Poly Γ y₀) :
    Feas Γ (fun i => twoAns cs ca (P i).a₀) fun i => (C i).lineTests (P i) (c i) (J i) (Y i) (y₀ i) := by
  classical
  keep line : Poly Γ fun i => decide (Module.finrank (EN (k i)) (J i) = 1) := by poly
  refine ite line.eq_true ?_ (by poly)
  enter isLine
  have bound : Poly Γ fun i => expOmega (P i).Θ (c i) := by poly
  refine bind (Feas.test_degGe hk hz.snd.idx_ι (by poly) hY (fun _ => NLat.totPos _) bound) ?_
  enter deep degree tested
  refine ite degree.eq_true ?_ (by poly)
  enter isDeep
  exact step _ (Poly.calculus_pure hk hz hC hle hy₀).decide

@[poly] theorem Feas.afterLine {J : ∀ i, Submodule (EN (k i)) (ι i → EN (k i))} (hH : Poly Γ H) (hJ : Poly Γ J) :
    Feas Γ (fun i => twoAns cs ca (P i).a₀) fun i => (C i).afterLine (P i) (c i) (H i) (J i) := by
  classical
  have fg : ∀ i, IsFG (Submodule.span (ON (k i)) {x | x ∈ (C i).L.data.rows (H i)}) :=
    fun _ => ⟨Submodule.fg_span (List.finite_toSet _)⟩
  keep large : Poly Γ fun i => decide (2 ≤ Module.finrank (EN (k i)) (J i)) := by poly
  refine ite large.eq_true (by poly) ?_
  enter thin
  keep vectors : Poly Γ fun i => (C i).L.data.rows (H i) := by poly
  keep module : Poly Γ fun i => Submodule.span (ON (k i)) {x | x ∈ (C i).L.data.rows (H i)} :=
    Poly.mod_span_list hk hz.snd.idx_ι vectors
  have first := vectors.list_headD (.vec_zero hk hz.snd.idx_ι)
  refine bind (lineTests hk hz hC hle hP hc hJ module first) ?_
  enter passed hpassed tested
  refine ite hpassed.eq_true ?_ (by poly)
  enter found
  refine bind (hu.text .refl first) ?_
  enter W hW under
  exact (step _ (hu.held .refl hW)).bind (pure Poly.var.inr.inr)

variable (plane : Poly Γ fun i => RankTwo.standard (EN (k i))) (hμ : Poly Γ μ) (hd : Poly Γ d) (hG : Poly Γ G)
include plane hμ hd hG

@[poly] theorem Feas.afterAnswer {ξ η : ∀ i, ι i → EN (k i)} {q : ∀ i, Query (EN (k i))}
    {r : ∀ i, Answer (EN (k i))} (hH : Poly Γ H) (hξ : Poly Γ ξ) (hη : Poly Γ η) (hq : Poly Γ q) (hr : Poly Γ r) :
    Feas Γ (fun i => twoAns cs ca (P i).a₀)
      fun i => (C i).afterAnswer (P i) (μ i) (c i) (d i) (G i) (H i) (ξ i) (η i) (q i) (r i) := by
  classical
  refine sumSplit (F := fun i => (C i).afterAnswer (P i) (μ i) (c i) (d i) (G i) (H i) (ξ i) (η i) (q i)) hr ?_ ?_
  · enter F hF form
    exact bind (Feas.test_form hk hq (Par.poly_a₀ hP) hF) (by poly)
  · enter Y hY line
    have rows := Poly.sub_rows hk .const plane hY
    have space := Poly.sub_span_of hk .const plane hY rows
    exact bind (Feas.test_line hk hq rows space) (by poly)

omit hz hC hle hu hc whole plane hμ hd hG in
/-- Lemma 22.1: the input of the rank-two oracle is computed in polynomial time; it is short. -/
private theorem Poly.query_reduced {L : ∀ i, NLat (EN (k i)) (ι i)} {ξ : ∀ i, ι i → EN (k i)}
    (ht : Poly Γ fun i => ξ i ⬝ᵥ (d i).u) (h : ∀ i, Reduced (L i) (d i) (ξ i)) :
    Poly Γ fun i => (P i).query (ξ i ⬝ᵥ (d i).u) := by
  have ideals : Poly Γ fun i (_ : Fin 2) => (1 : FractionalIdealOf (EN (k i))) := fun_const .const
    (Poly.ideal_one hk)
  have short : PBd Γ fun i => ((P i).query (ξ i ⬝ᵥ (d i).u)).bits :=
    .of_le (by poly : PBd Γ fun i => 2 ^ 10 * 2 ^ k i * (2 ^ k i + QL.leafCount (P i).Θ)) fun i =>
      have ⟨_, e⟩ := h i
      bits_query_le _ fun j => by
        rw [← Pair.t, e, t_reduce]
        exact abs_le.2 ((coord_sub_nearestInt _ j).imp_left le_of_lt)
  exact Poly.resize (by poly) (.of_le (by poly) fun i => leafCount_query_le _)

variable (inj : ∀ i, Function.Injective (C i).lift₀) (mem : ∀ i, (d i).χ ∈ dualModule (C i).L.carrierModule)
include inj mem

omit hle hu hc whole plane hG in
/-- Lemma C.5 for the samples that pass the test 2 (b). -/
private theorem Small.passed_sample : Small Γ (fun i => ι i → EN (k i)) fun i ξ =>
    Reduced (C i).L (d i) ξ ∧ (C i).SampleTest (P i).Θ (μ i) (d i) ξ := by
  refine (Small.absLe (y := fun i => 2 ^ k i + leafCount (d i).χ) hk hz.snd.idx_ι hz.fst (Calculus.poly_L hC)
    (Calculus.poly_lift₀ hC) (by poly) (by poly) inj).mono fun i ξ ⟨⟨y, e⟩, h⟩ => ⟨e ▸ sub_mem
      ((C i).L.ofCoords_mem y) ((dualModule _).smul_mem ⟨_, isIntegral_nearestInt _⟩ (mem i)),
      (d i).t ξ • (d i).χ, fun v j => ?_, h⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, abs_mul, pow_add]
  refine mul_le_mul ?_ (placeLe_leafCount _ v j) (abs_nonneg _) (by positivity)
  rw [e, t_reduce, nearestInt, ← abs_neg, ← map_neg, neg_sub, sub_eq_neg_add, ← sub_eq_add_neg, map_sub]
  exact (abs_sub_roundInt_le _ v).trans (mod_cast Nat.lt_two_pow_self.le)

/-- The parts 2 (c) to 2 (e), for a sample that has passed the test. -/
private theorem Feas.afterSample {ξ η : ∀ i, ι i → EN (k i)} (hH : Poly Γ H) (hξ : Poly Γ ξ)
    (ht : Poly Γ fun i => ξ i ⬝ᵥ (d i).u) (hη : Poly Γ η) (red : ∀ i, Reduced (C i).L (d i) (ξ i))
    (passed : ∀ i, (C i).SampleTest (P i).Θ (μ i) (d i) (ξ i)) (circ : ∀ i, η i = (d i).circ (ξ i)) :
    Feas Γ (fun i => twoAns cs ca (P i).a₀) fun i => (Alg.step [22, 10, 2, 3] ((P i).query (ξ i ⬝ᵥ (d i).u))).bind
      fun q => (QL.askPlane q).bind ((C i).afterAnswer (P i) (μ i) (c i) (d i) (G i) (H i) (ξ i) (η i) q) := by
  have sample := Small.passed_sample hk hz hC hP hμ hd inj mem
  have short := hξ.resize_small sample fun i => ⟨red i, passed i⟩
  have short' := hη.resize_small (sample.image (f := fun i x => (d i).circ x)
    (.pair_circ hk.weaken hz.snd.idx_ι.weaken hd.weaken .var (by poly)))
    fun i => ⟨_, ⟨red i, passed i⟩, circ i⟩
  keep query := Poly.query_reduced hk hP ht red
  refine bind (askPlane (cs := cs) (ca := ca) hk query (by poly)) ?_
  enter answer answered given
  exact afterAnswer hk hz hC hle hu hP hc whole plane hμ hd hG hH short short' query answered

variable (symm : ∀ i u, ((C i).lift₀ u).IsSymm)
include symm

theorem Feas.trial (axis : Poly Γ fun i => (d i).u)
    (limit : Poly Γ fun i => (((P i).Θ * μ i : ℚ) : EN (k i)) • (C i).L'.T)
    (prepared : Poly (β := fun i => Test.Based (k i) (ι i)) Γ fun i =>
      ⟨(d i).inst (C i).L.toHermitianLattice, Test.reader (C i).L.sharpBasis⟩)
    (short : PBd Γ fun i => leafCount ((d i).inst (C i).L.toHermitianLattice)) (hH : Poly Γ H) :
    Feas Γ (fun i => twoAns cs ca (P i).a₀) fun i =>
      (C i).trial (P i) (P i).query (μ i) (c i) (d i) (G i) (H i) := by
  classical
  refine bind (inl_two (Feas.sample (prepared.sigma_fst.resize short))) ?_
  enter y hy sampled
  refine plain_bind (Feas.nlat_functional hk (by poly) (Calculus.poly_L hC) prepared.sigma_snd hy)
    (fun _ => Test.plain_functionalOn ..) ?_
  keep functional
  keep reduced : Poly Γ fun i => (d i).reduce ((C i).L.ofCoords (y i)) := by poly [Pair.reduce, Pair.t]
  keep value : Poly Γ fun i => (d i).reduce ((C i).L.ofCoords (y i)) ⬝ᵥ (d i).u := by poly
  keep circ : Poly Γ fun i => (d i).circ ((d i).reduce ((C i).L.ofCoords (y i))) :=
    Poly.pair_circ hk (by poly) hd reduced value
  have lifted : Poly Γ fun i => (C i).lift₀ ((d i).circ ((d i).reduce ((C i).L.ofCoords (y i)))) := by poly
  refine plain_bind (Feas.test_absLe₁ hk (by poly) lifted limit)
    (fun _ => Test.plain_absLe₁ ..) ?_
  keep passed
  refine ite passed.eq_true ?_ (by poly)
  enter tested
  exact afterSample hk hz hC hle hu hP hc whole plane hμ hd hG inj mem hH reduced value circ (fun _ => ⟨_, rfl⟩)
    (fun i => (Calculus.sampleTest_iff (symm _)).1 (of_decide_eq_true (tested i))) fun _ => rfl

variable [∀ i, (C i).Lined]

omit hle hu hc whole plane hG in
/-- Proposition D.4, Step 2, trials: the bit length of `Σ ∩ J` is bounded by Lemma C.6 (e). -/
theorem Small.trial (ne : ∀ i, Nonempty (ι i)) : Small Γ (fun _ => List (List ℤ)) fun i =>
    Reach (twoAns cs ca (P i).a₀) ((C i).trial (P i) (P i).query (μ i) (c i) (d i) (G i)) ((C i).L.data.written ⊤) := by
  have hι := hz.snd.idx_ι
  have sample := Small.passed_sample hk hz hC hP hμ hd inj mem
  have line : Small Γ (fun i => (standard (EN (k i))).Sub) fun i S => ∃ ξ, Reduced (C i).L (d i) ξ ∧
      (C i).SampleTest (P i).Θ (μ i) (d i) ξ ∧ ((P i).query ((d i).t ξ)).Correct (P i).a₀ (.inr S) :=
    (sample.bind (β := fun i => Answer (EN (k i))) (.correct hk.weaken (Poly.query_reduced hk.weaken hP.weaken
      (by poly) fun p => p.2.2.1) (by poly))).of_leafCount_le fun _ S ⟨ξ, h, h', h''⟩ =>
        ⟨.inr S, ⟨ξ, ⟨h, h'⟩, h''⟩, Nat.le_add_left (leafCount S) 2⟩
  have equation : Small Γ _ fun i => (C i).IsEquation (P i) (μ i) (d i) :=
    ((sample.prod line).image (f := fun i (x : _ × (standard _).Sub) => x.1 - Descent.slope x.2.span • (d i).χ)
      (by poly)).mono
      fun _ _ ⟨ξ, ℓ, red, test, correct, e⟩ => ⟨(ξ, ℓ), ⟨⟨red, test⟩, ξ, red, test, correct⟩, e⟩
  have hU := NLat.poly_data (Calculus.poly_L hC)
  refine (written_of_relSub (U := fun i => (C i).L.data)
    (P := fun i W => ∃ l : List _, (l.length ≤ Fintype.card (ι i) ∧ ∀ u ∈ l,
    (C i).IsEquation (P i) (μ i) (d i) u) ∧ ∀ x, x ∈ W.1 ↔ x ∈ (C i).L.data.lat.carrierModule ∧ ∀ u ∈ l, u ⬝ᵥ x = 0)
    (((equation.list hι.card_bd).bind (kernel hk.weaken hι.weaken hU.weaken .var)).mono
      fun _ _ ⟨W, ⟨l, hl, h⟩, e⟩ => ⟨l, hl, W, h, e⟩)).mono fun i H r => ?_
  have := ne i
  obtain ⟨J, l, written, -, length_le, equations, kernel⟩ := exists_kernels (symm i) r
  exact ⟨J, ⟨l, ⟨by omega, equations⟩, fun x => and_congr_right' (kernel x)⟩, written⟩

omit hμ hd hG inj mem symm in
/-- Proposition D.4 for Construction 22.10. -/
theorem Feas.descentStep (bd : PBd Γ fun i => numSk (P i).Θ) (ha : Poly Γ a) (valid : ∀ i, (C i).Valid)
    (large : ∀ i, (C i).Large (P i).a₀ (P i).Θ) (step : ∀ i, (C i).StepIn (P i).Θ (c i) (a i))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun i => twoAns cs ca (P i).a₀) fun i => (C i).descentStep (P i) (P i).query (a i) (c i) := by
  keep root : Poly Γ fun i => lamRoot (P i).Θ (c i) := by poly
  refine bind (inl_two (quadric hk hz hC hle (by poly) bd ha valid hc root large step sharp)) ?_
  enter o ho out
  have inj i := (valid i).net.inj
  have symm i := (valid i).net.symm
  have mem i : (pairOf (P i).Θ (o i).1 (o i).2.1 (o i).2.2).χ ∈ dualModule (C i).L.carrierModule :=
    ((Sure.inl ((step i).quadric_sure (valid _) (large _))).of_top _ (out i)).mem
  keep pair : Poly Γ fun i => pairOf (P i).Θ (o i).1 (o i).2.1 (o i).2.2 := by poly
  keep axis : Poly Γ fun i => (pairOf (P i).Θ (o i).1 (o i).2.1 (o i).2.2).u := by poly
  keep metric := Poly.pair_Φ hk (by poly) pair axis
  refine plain_bind (Feas.nlat_inst hk (by poly) (Calculus.poly_L hC) sharp (by poly) metric (by poly)
    (.const _)) (fun _ => Test.plain_instText ..) ?_
  keep prepared
  have short :
      PBd Γ fun i => leafCount ((pairOf (P i).Θ (o i).1 (o i).2.1 (o i).2.2).inst (C i).L.toHermitianLattice) :=
    .nlat_inst hk (by poly) (Calculus.poly_L hC) (by poly) metric (by poly) (.const _)
  keep whole
  keep limit : Poly Γ fun i => (((P i).Θ * lamRoot (P i).Θ (c i) : ℚ) : EN (k i)) • (C i).L'.T := by poly
  refine loop whole ?_ (.trial hk hz hC hP root pair inj mem symm fun i => (valid i).nonempty)
  exact trial hk.weaken hz.weaken hC.weaken hle.weaken hu.weaken hP.weaken hc.weaken whole.weaken plane.weaken
    root.weaken pair.weaken ho.weaken.snd.snd (fun _ => inj _) (fun _ => mem _) (fun _ => symm _) axis.weaken
    limit.weaken prepared.weaken short.weaken .var

end Step

/-- Proposition D.4 for Construction 22.16. -/
theorem Feas.descent [∀ i, (C i).Lined] {x : Γ.ι → ℚ} (hk : PolyU Γ fun i => 2 ^ k i) (hz : PolyIdx₂ Γ ι ι' κ)
    (hC : Poly Γ C) (hle : PolyLe Γ 𝒜) (hu : Under.Fast Γ k ι υ)
    (hP : Poly Γ P) (bd : PBd Γ fun i => numSk (P i).Θ) (ha : Poly Γ a) (hx : Poly Γ x) (hc : Poly Γ c)
    (valid : ∀ i, (C i).Valid) (large : ∀ i, (C i).Large (P i).a₀ (P i).Θ) (maj : ∀ i, (C i).L.IsMajorized (c i))
    (pieces : ∀ i, (C i).Pieces (a i) (x i))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun i => twoAns cs ca (P i).a₀) fun i => (C i).descent (P i) (a i) (x i) (c i) := by
  refine .share hz ?_
  keep hz
  have whole : Poly Γ fun i => (C i).L.data.written ⊤ := by poly
  have plane := Poly.standard hk
  have ne (i) : Nonempty (ι i) := (valid i).nonempty
  have reach (i s) (r : Reach (twoAns cs ca (P i).a₀) ((C i).descentRound (P i) (a i) (x i))
      ((c i).normalization (C i).L.T) s) := Calculus.descent_reach (valid i) (large i) (maj i) (pieces i)
    (Relation.ReflTransGen.mono (fun _ _ => Out.mono fun _ _ _ => trivial) _ _ r)
  refine plain_bind (by poly) (fun i => (c i).plain_normalizationText _) fun start =>
    loop start (step_share (by poly) fun test => ite test.eq_true (bind ?_ (by poly)) (by poly))
    ((Small.neat (y := fun i => leafCount (c i).s + 3) hk (Calculus.poly_L hC) (fun i => (valid i).orbits) hz.snd.idx_ι
      (by poly)).mono fun i s r =>
        ⟨(reach i s r).1.tidy, (reach i s r).1.isMajorized, (reach i s r).2.1.trans ?_⟩).weaken
  · exact descentStep (by poly) (by poly) (by poly) hle.weaken.weaken.weaken.weakenSub (by poly) (by poly) (by poly)
      whole.weaken.weaken.weaken.weakenSub plane.weaken.weaken.weaken.weakenSub bd.weaken.weaken.weaken.weakenSub
      (by poly) (fun p => valid p.1.1.1.1) (fun p => large p.1.1.1.1)
      (fun p => (reach _ _ p.1.1.2.2).2.2 (of_decide_eq_true p.2)) sharp.weaken.weaken.weaken.weakenSub
  · linarith [le_abs_self (c i).s, rat_abs_lt_two_pow_leafCount (c i).s, pow_add (2 : ℚ) (leafCount (c i).s) 3]

section On

open Shape Square Maps

variable {δ g j : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}
  (hk : PolyU Γ fun i => 2 ^ k i) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
  (hX : PBd Γ fun i => room (δ i) (2 * (2 * j i)))
include hk hδ hg' hj hX

/-- The submodule under a line, by the text of D.1 (d). -/
theorem Descent.fast_under (hU : Poly Γ U) (le : ∀ i, g i ≤ δ i) :
    letI : ∀ i, Under (k i) (SST ((2 * j i) • ω (δ i) (g i))) (Fin (δ i)) := fun i => .of (U i)
    Under.Fast Γ k (fun i => SST ((2 * j i) • ω (δ i) (g i))) fun i => Fin (δ i) :=
  letI : ∀ i, Under (k i) (SST ((2 * j i) • ω (δ i) (g i))) (Fin (δ i)) := fun i => .of (U i)
  have hm : Poly Γ fun i => 2 * j i := (Poly.const 2).nat_mul hj.toPoly
  have flags := Flags.power hδ hg' hm hX fun _ => by omega
  ⟨fun o _ _ hy =>
    (Computed.underText (le := fun _ => le _) (hk.le o) (hm.le o) (hg'.le o) (flags.le o) hy).feas.congr
      fun _ => (under_text _ (le _) _).symm,
    fun o _ hW => (Poly.data_hold (hk.le o) (.fin (hδ.le o)) (hU.le o) hW).of_enc fun _ => rfl⟩

variable {P : Γ.ι → Descent.Par} {x : Γ.ι → ℚ} {D : Γ.ι → ℕ}
  {c : ∀ i, MForm (EN (k i)) (SST ((2 * j i) • ω (δ i) (g i)))}
  {a : ∀ i, ∀ α : Pset (δ i) (g i) (j i), MForm (EN (k i)) (SST (QL.nuOf (g i) (2 * j i) α.1))}

theorem Poly.onEven (ha : Poly Γ a) : Poly Γ fun i => Descent.onEven (hg i) (a i) := by
  have hm : PolyU Γ fun i => 2 * j i := un_mul (const _) hj
  have hα : Poly (Γ.all fun i => AlphaEven (hg i) (2 * j i)) fun p => p.2.1 := var
  have hι := (Flags.nu hg'.weaken hm.weaken hX.weaken hα.val).enum
  have h0 := matrix_zero hι hι (en_one hk.weaken).ring_zero
  exact (Idx.alphaEven hδ hg' hm hX).lam
    (dite (hα.eq (alphaEven_bot hδ.weaken)) (h0.mk (h0.mk (const (0 : ℚ)))).weakenSub
      (ha.weaken.weakenSub.app hα.weakenSub))

/-- Proposition D.4 for Construction 22.16 on `L_(2j,g)`. -/
theorem Feas.descentOn (hU : Poly Γ U) (hP : Poly Γ P) (bd : PBd Γ fun i => Descent.numSk (P i).Θ) (hc : Poly Γ c)
    (ha : Poly Γ a)
    (hx : Poly Γ x) (par : ∀ i, (P i).For (k i) (δ i) (D i))
    (h : ∀ i, Descent.Input (U i) (D i) (g i) (j i) (c i) (a i) (x i))
    (sharp : Poly Γ fun i => QL.sharp (EN (k i))) :
    Feas Γ (fun i => twoAns cs ca (P i).a₀) fun i =>
      Descent.descentOn (U i) (P i) (g i) (j i) (c i) (a i) (x i) := by
  have hg i : g i ∈ Set.Ioo 0 (δ i) := (h i).mem
  have hm : PolyU Γ fun i => 2 * j i := .un_mul (.const _) hj
  have half := Flags.power hδ hg' hj.toPoly hX fun _ => by omega
  have full := (Flags.power hδ hg' hm.toPoly hX fun _ => by omega).indexing (MForm.poly_φ hc)
  have even := Idx.alphaEven (hg := hg) hδ hg' hm hX
  have pieces : Flags (Γ.all fun i => AlphaEven (hg i) (2 * j i)) fun p => p.2.1.1.nu :=
    Flags.nu hg'.weaken hm.weaken hX.weaken Poly.var.val
  have pos i : 0 < j i := by have := (h i).four_le; omega
  have order := PolyLe.alphaEven (hg := hg) hδ hg' hm hX
  let : ∀ i, Under (k i) (SST ((2 * j i) • ω (δ i) (g i))) (Fin (δ i)) := fun i => .of (U i)
  have lines := Descent.fast_under hk hδ hg' hj hX hU fun i => (hg i).2.le
  have given := Poly.onEven (hg := hg) hk hδ hg' hj hX ha
  refine ((Computed.calculusText hk hδ hg' hj hX hU pos).keep
    (f := fun i C => C.descent (under := .of (U i)) (P i) (Descent.onEven (hg i) (a i)) (x i) (c i))
    fun o hC => ?_).congr
    fun i => (h i).descentOn_eq.symm
  along o
  replace half := half.indexing (NLat.poly_T (Descent.Calculus.poly_L' hC))
  have lattices := Filtered.poly_L (Descent.Calculus.poly_fil hC)
  replace pieces := pieces.indexing (NLat.poly_T lattices.member)
  replace even := even.indexing lattices
  exact descent hk (half.enum.mk (full.enum.mk (even.lam (by exact pieces.enum)))) hC order lines hP bd given hx hc
    (fun _ => (h _).valid) (fun _ => (h _).large (par _)) (fun _ => (h _).maj) (fun _ => (h _).onEven) sharp

end On

end QL
