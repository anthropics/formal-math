/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MLWE.Decode
import QL.P01.Decode.Radius
import QL.P01.MLWE.Poly
public import QL.P01.Decode.Paced
import QL.Run.Long.Rules.Shared
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Run.Long.Paced.Loops
import QL.Poly.Tactic.Reuse.Keep
import QL.P01.MLWE.Lattice
import QL.P01.MLWE.Rates
import QL.P01.Decode.Lattice.VJ
public import QL.P01.Oracle.GivenSolver
import QL.LinAlg.Matrix.Inverse

/-! # Module-LWE with a filtration oracle

The algorithms of Corollary 12.2, Theorem C (a) to (c) and Theorem 9.1 with a filtration oracle: outputs, queries,
their number, steps between queries, and the probabilities. -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.MLWE

open Euclid Real MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

section Text

variable {n q d m : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (u : Fin m → NegacyclicMod n q)
  (L : Laws filtSig) (ωsq γ₀ η R : ℚ) (J : ℕ)

/-- Corollary 12.2: at most `1 + lg n` queries. -/
theorem solutions_calls : (solutions A u ωsq J R).wp (L.fn 1) 0 0 ≤ (1 + n.log2 : ℕ) :=
  (decode_cost _ _ R J L 1).trans_eq (by simp [add_comm])

/-- Theorem C (a): at most `1 + lg n` queries. -/
theorem listDecode_calls : (listDecode A u ωsq γ₀ η).wp (L.fn 1) 0 0 ≤ (1 + n.log2 : ℕ) :=
  wp_searchJ_free fun _ => solutions_calls ..

end Text

/-- Corollary 12.2: at most one query of each ring degree. -/
theorem solutions_calls_le_one {a q d m : ℕ} (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))
    (u : Fin m → NegacyclicMod (2 ^ a) q) (ωsq R : ℚ) (J : ℕ) (L : Laws filtSig) (l : ℕ) :
    (solutions A u ωsq J R).wp (L.fn fun x => if x.n = l then 1 else 0) 0 0 ≤ 1 :=
  decode_calls_le_one rfl _ _ R J L l

theorem numbers_search {d m q : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) : Numbers d m q 1 1 (21 / 10) (1 / 2) :=
  ⟨hd, hm, hq, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ## Bit lengths and steps; ranks, outputs and probabilities -/

section Time

variable {Γ : Ctx} {a q d m J : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) (NegacyclicMod (2 ^ a i) (q i))}
  {u : ∀ i, Fin (m i) → NegacyclicMod (2 ^ a i) (q i)} {ω : Γ.ι → ℝ} {ωsq γ₀ η R : Γ.ι → ℚ}
  (hn : PolyU Γ fun i => 2 ^ a i) (hq : Poly Γ q) (hd : PolyU Γ d) (hm : PolyU Γ m) (hA : Poly Γ A) (hu : Poly Γ u)
include hn hq hd hm hA hu

omit hu in
theorem poly_givenA (hB : Poly Γ fun i => basisQ (A i)) (hω : Poly Γ ωsq) :
    Poly Γ fun i => givenA (basisQ (A i)) (ωsq i) :=
  .given_mk (.gramA hn hq hd hm hω hA hB) (.zetaMat hn hd hm)

omit hA hu in
/-- The height of the Gram matrix. -/
private theorem low_form (hω : Poly Γ ωsq) (q0 : ∀ i, q i ≠ 0) : Low Γ fun i => (givenA (basisQ (A i)) (ωsq i)).G :=
  have hr := ((hd.un_add hm).un_mul hn).bd
  ⟨_, (((hq.leafCount.add hω.leafCount).add hr).add hq.leafCount).add hr, fun i =>
    have := NeZero.mk (q0 i); ht_gramA _ _⟩

omit hn hq hd hm hA hu in
/-- The entries of the matrix of `ζ` are `0` and `±1`. -/
@[poly] private theorem low_action : Low Γ fun i => (givenA (basisQ (A i)) (ωsq i)).Z :=
  ⟨_, .const 0, fun _ => ht_expand_zeta _ _⟩

section

variable (hω : Poly Γ ωsq) (hJ : Poly Γ J) (hR : Poly Γ R) (q0 : ∀ i, q i ≠ 0) (ω0 : ∀ i, ω i ≠ 0)
  (sq : ∀ i, ω i ^ 2 = ωsq i) (R0 : ∀ i, 0 < R i) (J1 : ∀ i, 1 ≤ J i)
include hω hJ hR q0 ω0 sq R0 J1

omit hn hq hd hm hA hu hω hJ hR R0 J1 in
private theorem valid_givenA (i) : (givenA (basisQ (A i)) (ωsq i)).Valid (2 ^ a i) (d i + m i) :=
  have := NeZero.mk (q0 i)
  (realizes_givenA (A i) (ω0 i) (sq i)).valid (isModLat_latA (q0 i) (ω0 i) _)

/-- Corollary 12.2: all queries have `poly(β)` bits. -/
theorem solutions_asks_small :
    Small (Γ := Γ) (fun _ => FiltQuery) fun i x => (solutions (A i) (u i) (ωsq i) (J i) (R i)).Asked filtAns x :=
  have form := low_form (A := A) hn hq hd hm hω q0
  (decode_asks_small hn (poly_givenA hn hq hd hm hA (.basisQ hn hq hd hm hA) hω) (.target hn hq hd hm hu) hR hJ
    (valid_givenA q0 ω0 sq) R0 J1).mono fun _ x => Alg.Asks.step_bind (ok := (decode _ _ _ _ _).Asked filtAns)
      (.step_bind (.step_bind (.bind (fun _ => id) fun _ _ => .step))) x

/-- Corollary 12.2: the number of the other steps is as in Theorem 11.14 (b). -/
theorem paced_solutions : Paced Γ (fun _ => []) (fun i => decodeSteps ((d i + m i) * 2 ^ a i) (J i))
    (fun i => decodeSteps ((d i + m i) * 2 ^ a i) (J i)) (fun _ => filtAns)
      fun i => solutions (A i) (u i) (ωsq i) (J i) (R i) := by
  simp only [solutions, Alg.bind_eq]
  keep hB := Poly.basisQ hn hq hd hm hA
  keep hX := poly_givenA hn hq hd hm hA hB hω
  keep ht := Poly.target hn hq hd hm hu
  have valid := valid_givenA (A := A) q0 ω0 sq
  have form := low_form (A := A) hn hq hd hm hω q0
  have decoded := Paced.decode hn hX ht hR hJ valid R0 J1
  have mapped := decoded.listOr (fun i => solutionOf (basisQ (A i)) (u i)) (fun i => basisPairs (basisQ (A i)))
    (.log2_decodeSteps ((hd.un_add hm).un_mul hn).bd) (.mem_decode hX ht hR valid R0 J1)
    (.inr_decode hX ht hR valid R0 J1) (.solutionOf hn.weaken hd.weaken hm.weaken hB.weaken hu.weaken .var)
    (.basisPairs hn.weaken hd.weaken hm.weaken hB.weaken .var)
  exact decoded.bind (.stepLong _ mapped)

omit hJ in
/-- The members of a list that is returned have few bits, and so has the basis of a lattice that is returned. -/
theorem small_solutions :
    (Small Γ (fun i => Sol (2 ^ a i) (d i) (m i)) fun i x =>
      ∃ l, (solutions (A i) (u i) (ωsq i) (J i) (R i)).Out filtAns (.inl l) ∧ x ∈ l) ∧
    Small Γ _ fun i l => (solutions (A i) (u i) (ωsq i) (J i) (R i)).Out filtAns (.inr l) := by
  have hB := Poly.basisQ hn hq hd hm hA
  have hX := poly_givenA hn hq hd hm hA hB hω
  have ht := Poly.target hn hq hd hm hu
  have form := low_form (A := A) hn hq hd hm hω q0
  have pairs := (Small.mem_decode hX ht hR (valid_givenA q0 ω0 sq) R0 J1).image
    (f := fun i => solutionOf (basisQ (A i)) (u i)) (.solutionOf hn.weaken hd.weaken hm.weaken hB.weaken hu.weaken .var)
  have bases := (Small.inr_decode hX ht hR (valid_givenA q0 ω0 sq) R0 J1).image
    (f := fun i => basisPairs (basisQ (A i))) (.basisPairs hn.weaken hd.weaken hm.weaken hB.weaken .var)
  refine ⟨pairs.mono ?_, bases.mono ?_⟩
  all_goals simp only [solutions, Alg.bind_eq, Alg.out_bind, Alg.out_step, exists_eq_left]
  · rintro i _ ⟨_, ⟨l | W, o, ⟨⟩⟩, mem⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    exact ⟨x, ⟨l, o, hx⟩, rfl⟩
  · rintro i _ ⟨l | W, o, ⟨⟩⟩
    exact ⟨W, o, rfl⟩

/-- Corollary 12.2 where `2^((J+1)²)` is polynomially bounded: the form that Theorem C uses. -/
theorem feas_solutions {pace : Pace} (h2 : PBd Γ fun i => 2 ^ (J i + 1) ^ 2) :
    Feas Γ (fun _ => filtAns) fun i => solutions (A i) (u i) (ωsq i) (J i) (R i) := by
  have valid i := have := NeZero.mk (q0 i); solutions_asks (A := A i) (u := u i) (ω0 i) (sq i)
    (sqrt_pos.2 (mod_cast R0 i)) (sq_sqrt (mod_cast (R0 i).le)) (J1 i)
  have flat : Feas Γ (fun _ => filtAns) fun i => solutions (A i) (u i) (ωsq i) (J i) (R i) :=
    (paced_solutions hn hq hd hm hA hu hω hJ hR q0 ω0 sq R0 J1).toFeas (h2.of_le fun _ => decodeSteps_le)
      (fun _ _ _ => ⟨rfl, fun _ => rfl⟩)
      (.filtrationOf (Given.poly_G (FiltQuery.poly_q .var)) fun p => (valid _ _ p.2.2).1.posDef)
  obtain ⟨members, lattices⟩ := small_solutions hn hq hd hm hA hu hω hR q0 ω0 sq R0 J1
  refine Feas.resize { flat with queries := solutions_asks_small hn hq hd hm hA hu hω hJ hR q0 ω0 sq R0 J1 }
    (((members.list h2).sum lattices).mono fun i y o => ?_)
  obtain l | W := y
  · refine ⟨?_, fun x hx => ⟨l, o, hx⟩⟩
    simp only [solutions, Alg.bind_eq, Alg.out_bind, Alg.out_step, exists_eq_left] at o
    obtain ⟨l | W, o, ⟨⟩⟩ := o
    exact (List.length_map _).trans_le (length_le_of_decode_out (valid_givenA q0 ω0 sq i) (R0 i) (J1 i) o)
  · exact o

end

/-- Theorem C (a), the steps other than queries: polynomial in `β` and `2^((J+1)²)`. -/
theorem feas_listDecode {pace : Pace} (hω : Poly Γ ωsq) (hγ : Poly Γ γ₀) (hη : Poly Γ η)
    (h : ∀ i, Numbers (d i) (m i) (q i) (ω i) (ωsq i) (γ₀ i) (η i))
    (h2 : PBd Γ fun i => 2 ^ (leastListIndex (γ₀ i) + 1) ^ 2) :
    Feas Γ (fun _ => filtAns) fun i => listDecode (A i) (u i) (ωsq i) (γ₀ i) (η i) := by
  keep hJ := .searchJ hγ (fun i => (h i).one_lt) (hγ.un_leastJ_of_two_pow (fun i => (h i).one_lt) h2),
    fun i => sure_searchJ (h i).one_lt
  keep hR := Poly.radiusSq hq hd hm hω hγ hη
  exact feas_solutions hn hq hd hm hA hu hω hJ hR (fun i => by have := (h i).two_le; omega)
    (fun i => (h i).ne_zero) (fun i => (h i).sq) (fun i => by exact_mod_cast sqrt_pos.1 (h i).radius_pos)
    (fun i => one_le_leastJ (h i).one_lt_cast) h2

omit hq hA hu in
theorem poly_firstPair {y : ∀ i, Answer (2 ^ a i) (d i) (m i)} (hy : Poly Γ y) : Poly Γ fun i => firstPair (y i) :=
  have h0 : Poly Γ fun i => (0 : Negacyclic ℤ (2 ^ a i)) :=
    (Poly.pi_zero (.fin hn) (.const (0 : ℤ))).of_enc fun _ => congrArg Enc.enc (map_zero Negacyclic.coefficients).symm
  have h0 : Poly Γ fun i => (0 : Sol (2 ^ a i) (d i) (m i)) := .mk (.pi_zero (.fin hd) h0) (.pi_zero (.fin hm) h0)
  .sum_elim hy (.list_headD .var h0.weaken) h0.weaken

end Time

variable {a q d m : ℕ} [NeZero q] {ω : ℝ} {ωsq γ₀ η : ℚ}

/-- Theorem C (a): the queries have ranks at most `k_*`. -/
theorem listDecode_within (h : Numbers d m q ω ωsq γ₀ η) (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))
    (u : Fin m → NegacyclicMod (2 ^ a) q) :
    (listDecode A u ωsq γ₀ η).Asks filtAns (FiltQuery.Within (2 ^ a) (decodingRank (d + m) γ₀)) :=
  (listDecode_asks h).mono fun _ hx => ⟨hx.1, hx.2.1, hx.le⟩

/-- Every output is `(0, 0)` or a solution of norm at most `ϱ`. -/
theorem searchText_sure (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))
    (u : Fin m → NegacyclicMod (2 ^ a) q) : (searchText A u).Sure filtAns fun p =>
      p = 0 ∨ IsSolution A u p.1 p.2 ∧ normW 1 p.1 p.2 ≤ √(radiusSq q d m 1 (21 / 10) (1 / 2)) := by
  refine (listDecode_sure (numbers_search hd hm hq)).bind ?_
  rintro ((_ | ⟨p, l⟩) | W) hy
  exacts [.step (.inl rfl), .step (.inr ((hy.mem p).1 List.mem_cons_self)), .step (.inl rfl)]

theorem _root_.QL.ModuleLattices.IsListWith.map {α β : Type} {γ₀ : ℝ} {p : α} {l : List α}
    (h : ModuleLattices.IsListWith γ₀ p l) (f : α → β) : ModuleLattices.IsListWith γ₀ (f p) (l.map f) :=
  ⟨List.mem_map_of_mem h.1, by simpa using h.2.1, fun hγ => congrArg (List.map f) (h.2.2 hγ)⟩

/-- The output is a list that contains `p`, of at most `(1 + 2/v_J)^(J-1)` members; for `γ₀ > 2` it is `p` alone. -/
@[expose] def Contains {n d m : ℕ} (γ₀ : ℝ) (p : Sol n d m) (y : Answer n d m) : Prop :=
  ∃ l, y = .inl l ∧ ModuleLattices.IsListWith γ₀ p l

theorem Decodable.contains (h : Numbers d m q ω ωsq γ₀ η) {A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)}
    {s : Fin d → Negacyclic ℤ (2 ^ a)} {e : Fin m → Negacyclic ℤ (2 ^ a)}
    (hd : Decodable ω γ₀ √(radiusSq q d m ωsq γ₀ η) A s e) :
    (listDecode A (sample A s e) ωsq γ₀ η).Sure filtAns (Contains γ₀ (s, e)) :=
  (listDecode_list h hd.sparse).mono fun _ ⟨l, e, hl, short⟩ =>
    ⟨l, e, (hd.list hl short).1, short, (hd.list hl short).2⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : ErrParams}
  {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)} {s : Ω → Fin d → Negacyclic ℤ (2 ^ a)}
  {e : Ω → Fin m → Negacyclic ℤ (2 ^ a)}

/-- Theorem C (a), second half, with a filtration oracle; for any `t₀` with (12.2) (Remark 9.2). -/
theorem prob_listDecode {t₀ : ℝ} (ht : IsT0 a q t₀) (h : Numbers d m q E.ω ωsq γ₀ η) (hA : HasLaw A (unif _) P)
    (hse : IndepCoef P E s e) (hl : LargeModulus (2 ^ a) q d m E.ω t₀)
    (hr : SmallRate (2 ^ a) q d m E γ₀ η) :
    P.real {x | ¬(listDecode (A x) (sample (A x) (s x) (e x)) ωsq γ₀ η).Sure filtAns (Contains γ₀ (s x, e x))} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)) +
        exp (-η ^ 2 * ((d + m) * (2 ^ a : ℕ)) / E.B₀ ^ 4) + pZero P E s e :=
  (measureReal_mono fun _ => mt (Decodable.contains h)).trans (prob_not_decodable ht h.one_le_d
    h.one_le_m h.two_le h.one_lt_cast (by exact_mod_cast h.pos) hA hse hl h.isRadius hr)

/-- Theorem C (b): conditionally on `A₁ = B`, `B` invertible, part (a) holds for the matrix `-A A₁⁻¹` and the vector
`u - A A₁⁻¹ u₁`; `s₀` may depend on everything. -/
theorem prob_listDecode_cond (h : Numbers d m q E.ω ωsq γ₀ η) (hA : HasLaw A (unif _) P)
    (hse : IndepCoef P E s e) (hl : LargeModulus (2 ^ a) q d m E.ω (tZero (2 ^ a)))
    (hr : SmallRate (2 ^ a) q d m E γ₀ η) {A₁ : Ω → Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q)}
    (hA₁ : HasLaw A₁ (unif _) P) (hi : IndepFun A₁ (fun x => (A x, s x, e x)) P)
    (s₀ : Ω → Fin d → NegacyclicMod (2 ^ a) q) {B : Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q)} (hB : IsUnit B) :
    (P[|A₁ ⁻¹' {B}]).real {x | ¬(listDecode (-(A x * (A₁ x)⁻¹))
        ((A x *ᵥ s₀ x + reduceVector q (e x)) - (A x * (A₁ x)⁻¹) *ᵥ (A₁ x *ᵥ s₀ x + reduceVector q (s x))) ωsq γ₀
          η).Sure filtAns
          (Contains γ₀ (s x, e x))} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)) +
        exp (-η ^ 2 * ((d + m) * (2 ^ a : ℕ)) / E.B₀ ^ 4) + pZero P E s e := by
  obtain ⟨_, uniform, indep, same⟩ := cond_secrets hA hse hA₁ hi hB
  refine le_trans (le_of_eq (measureReal_congr ?_))
    (same ▸ prob_listDecode (isT0_tZero (NeZero.ne q)) h uniform indep hl hr)
  filter_upwards [ae_cond_mem₀ (hA₁.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton B))] with x hx
  obtain rfl : A₁ x = B := hx
  exact congrArg (fun u => ¬(listDecode _ u ωsq γ₀ η).Sure filtAns _) (sub_eq_sample hB (A x) (s₀ x) (s x) (e x))

/-- Theorem C (c), with a filtration oracle; `e` is the paper's `e'`. -/
theorem prob_listDecode_rounded (h : Numbers d m q E.ω ωsq γ₀ η) (ha : 1 ≤ a) (hq : q.Prime)
    (hA : HasLaw A (unif _) P) {χ : ZMod q → ℤ} (hse : RoundedHyp P E χ A s e)
    (hl : LargeModulus (2 ^ a) q d m E.ω (tZero (2 ^ a))) (hr : SmallRate (2 ^ a) q d m E γ₀ η) :
    P.real {x | ¬(listDecode (A x) (sample (A x) (s x) (roundedErr χ (A x) (s x) (e x))) ωsq γ₀ η).Sure filtAns
        (Contains γ₀ (s x, roundedErr χ (A x) (s x) (e x)))} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)) +
        2 * exp (-η ^ 2 * ((d + m) * (2 ^ a : ℕ)) / (2 * E.B₀ ^ 4)) + P.real {x | s x = 0} :=
  (measureReal_mono fun _ => mt (Decodable.contains h)).trans (prob_not_decodable_rounded h.one_le_d h.one_le_m ha hq
    h.one_lt_cast (by exact_mod_cast h.pos) hA hse hl h.isRadius hr)

/-- Theorem 9.1, the probability, with a filtration oracle: a case of Theorem C (a); for any `t₀` with (12.2)
(Remark 9.2, third item). -/
theorem prob_searchText {t₀ : ℝ} (ht : IsT0 a q t₀) (hd : 1 ≤ d) (hm : 1 ≤ m) {σ B : ℝ} (hσ : 0 ≤ σ) (hB : 1 ≤ B)
    (hq : q.Prime) (h1 : 2 * t₀ ^ (d + m) ≤ (q : ℝ) ^ ((d * m : ℝ) / (d + m)))
    (h2 : 3 * σ * √((d + m) * (2 ^ a : ℕ)) ≤ (q : ℝ) ^ ((m : ℝ) / (d + m))) (hA : HasLaw A (unif _) P)
    (meas : ∀ p, AEMeasurable (fun x => coef (s x) (e x) p) P) (indep : iIndepFun (fun p x => coef (s x) (e x) p) P)
    (moment : ∀ p, ModuleLattices.Moment P (fun x => coef (s x) (e x) p) σ)
    (bound : ∀ p, ∀ᵐ x ∂P, |(coef (s x) (e x) p : ℝ)| ≤ B * σ) :
    P.real {x | ¬(searchText (A x) (sample (A x) (s x) (e x))).Sure filtAns (· = (s x, e x))} ≤
      13 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(2 ^ a : ℕ) / (10 * B ^ 4)) := by
  obtain ⟨E, he, hle, rfl, hr⟩ := exists_errParams (NeZero.ne _) (by omega) hq.ne_zero hσ hB h2
  have hω : E.ω = 1 := by rw [ErrParams.ω, he, div_self E.σe_pos.ne']
  have hw (i) : E.width d m i = E.σe := by cases i <;> simp [ErrParams.width, he]
  have h0 : pZero P E s e = 0 := by
    rw [pZero, measureReal_def, measure_eq_zero_iff_ae_notMem.2, ENNReal.toReal_zero]
    filter_upwards [ae_all_iff.2 bound] with x hx ⟨p, hp⟩
    exact ((hx p).trans (hw p.1 ▸ by gcongr)).not_gt hp
  have theoremC := prob_listDecode ht (hω ▸ numbers_search hd hm hq.two_le) hA
    ⟨meas, indep, fun p => ⟨(moment p).1, (moment p).2.trans (hw p.1 ▸ by gcongr)⟩⟩
    (hω ▸ largeModulus_of_prime hq (zero_le_one.trans ht.one_le) h1) (by simpa using hr)
  simp only [h0, add_zero, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at theoremC
  refine (measureReal_mono fun x => mt fun contains => ?_).trans (theoremC.trans (prob_bound_le hd hm hq.two_le hB))
  exact contains.bind fun _ ⟨l, e, _, _, alone⟩ => .step (by rw [e, alone (by norm_num)]; rfl)

/-! ## Theorem C (b) with the reduction to the normal form inside the algorithm -/

section Text

variable {n q d m : ℕ} [NeZero n] (A₁ : Matrix (Fin d) (Fin d) (NegacyclicMod n q)) (u₁ : Fin d → NegacyclicMod n q)
  (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (u : Fin m → NegacyclicMod n q) (L : Laws filtSig) (ωsq γ₀ η : ℚ)

/-- At most `1 + lg n` queries. -/
theorem secretsText_calls : (secretsText A₁ u₁ A u ωsq γ₀ η).wp (L.fn 1) 0 0 ≤ (1 + n.log2 : ℕ) := listDecode_calls ..

variable {A₁ u₁ A u}

omit [NeZero n] in
/-- For an invertible `A₁`, the solutions for `-A A₁⁻¹` with their secrets are the errors of the `m + d` samples. -/
theorem isSolution_iff_samples (h₁ : IsUnit A₁) {s₀ : Fin d → NegacyclicMod n q} {s : Fin d → Negacyclic ℤ n}
    {e : Fin m → Negacyclic ℤ n} :
    IsSolution (-(A * A₁⁻¹)) (u - (A * A₁⁻¹) *ᵥ u₁) s e ∧ A₁⁻¹ *ᵥ (u₁ - reduceVector q s) = s₀ ↔
      u₁ = A₁ *ᵥ s₀ + reduceVector q s ∧ u = A *ᵥ s₀ + reduceVector q e := by
  constructor
  · rintro ⟨solution, rfl⟩
    constructor
    · rw [mulVec_inv_cancel _ ((isUnit_iff_isUnit_det _).1 h₁), sub_add_cancel]
    · rw [mulVec_mulVec, mulVec_sub, sub_eq_iff_eq_add.1 solution, sample, neg_mulVec]
      abel
  · rintro ⟨rfl, rfl⟩
    exact ⟨sub_eq_sample h₁ A s₀ s e, (secret_eq h₁ s₀ s).symm⟩

end Text

section

variable (h : Numbers d m q ω ωsq γ₀ η) (A₁ : Matrix (Fin d) (Fin d) (NegacyclicMod (2 ^ a) q))
  (u₁ : Fin d → NegacyclicMod (2 ^ a) q) (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))
  (u : Fin m → NegacyclicMod (2 ^ a) q)
include h

/-- The outputs, for all samples. -/
theorem secretsText_sure : (secretsText A₁ u₁ A u ωsq γ₀ η).Sure filtAns fun y =>
    IsAnswer (-(A * A₁⁻¹)) (u - (A * A₁⁻¹) *ᵥ u₁) ω √(radiusSq q d m ωsq γ₀ η) (γ₀ * √(radiusSq q d m ωsq γ₀ η)) y.1 ∧
      y.2 = secretsOf A₁⁻¹ u₁ y.1 :=
  .step_bind (.step_bind (.step_bind ((listDecode_sure h).bind fun _ hy => .step_bind (.pure ⟨hy, rfl⟩))))

/-- The queries are those of Corollary 12.2. -/
theorem secretsText_asks :
    (secretsText A₁ u₁ A u ωsq γ₀ η).Asks filtAns (IsDecodingQuery (2 ^ a) (d + m) (leastListIndex γ₀)) :=
  .step_bind (.step_bind (.step_bind ((listDecode_asks h).bind fun _ _ => .step_bind .pure)))

/-- The queries have ranks at most `k_*`. -/
theorem secretsText_within :
    (secretsText A₁ u₁ A u ωsq γ₀ η).Asks filtAns (FiltQuery.Within (2 ^ a) (decodingRank (d + m) γ₀)) :=
  (secretsText_asks h A₁ u₁ A u).mono fun _ hx => ⟨hx.1, hx.2.1, hx.le⟩

end

end QL.MLWE
