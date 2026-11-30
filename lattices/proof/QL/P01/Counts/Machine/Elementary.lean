/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Forms.Quick
public import QL.P01.Counts.Elementary.Maps
public import QL.P01.Counts.Elementary.Numbers
public import QL.P01.Counts.Elementary.Sketch
import QL.P01.Data.Poly.Form
public import QL.P01.Counts.Elementary.Normal
public import QL.Close.Short.FP
import QL.P01.Counts.Machine.Arithmetic
import QL.Poly.Tactic.Reuse.Keep

/-! # The remarks after Definition D.2 on the trusted machine -/

public section

namespace QL.Part3

open Approx Descent Square Machine Shape
open AppC (Served)

private theorem parameters : Served (fun p : {p // ParOk p} => (p.1.1, UnaryNumber.mk p.1.2.1, p.1.2.2)) fun p =>
    (RankTwo.a0 p.1.1, mcOf p.1.1 p.1.2.1 p.1.2.2, MOf p.1.1 p.1.2.1 p.1.2.2, DOf p.1.1 p.1.2.1 p.1.2.2,
      thetaOf p.1.1 p.1.2.1 (DOf p.1.1 p.1.2.1 p.1.2.2)) :=
  have h := Poly.given (x := fun p : {p // ParOk p} => (p.1.1, UnaryNumber.mk p.1.2.1, p.1.2.2))
  have hN := h.fst
  have hδ := h.snd.fst
  have hη := h.snd.snd
  ((Poly.num_a0 hN (·.2.1)).mk ((Poly.num_mcOf hN hδ hη (·.2)).mk (Poly.num_sizes hN hδ hη (·.2)))).exists_fp

private theorem roots : Served (fun p : {p : ℚ × ℕ // 0 < p.1} => p.1) fun p =>
    (nearSqrt p.1.1, numSk p.1.1, numRounds p.1.1 p.1.2, nearX p.1.1, sketchBound p.1.2 p.1.1) :=
  have h := Poly.given (x := fun p : {p : ℚ × ℕ // 0 < p.1} => p.1)
  have signs := Poly.simNat (.log_ratRoot 4 h.fst) (.log_ratRoot 4 h.fst)
  have rest := (Poly.nearX h.fst (·.2)).mk (Descent.sketchBound.poly h.snd h.fst)
  ((nearSqrt.poly h.fst).mk (signs.mk ((PolyU.numRounds h.fst h.snd).toPoly.mk rest))).exists_fp

private abbrev Error : Type := {p : ℕ × ℕ × ℚ × ℚ // (1 ≤ p.1 ∧ 1 ≤ p.2.1) ∧ 0 < p.2.2.1 ∧ 0 < p.2.2.2}

private theorem errors : Served (fun p : Error => p.1) fun p => nearRho p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 :=
  have h := Poly.given (x := fun p : Error => p.1)
  have he := h.snd.snd.fst
  (Poly.nearRho h.fst h.snd.fst (·.2.1) he (PLog.ratCast he).sqrt h.snd.snd.snd (·.2.2)).exists_fp

private structure Partition : Type where
  (X δ g m : ℕ)
  α : Shape δ
  le : α.cols ≤ X

private theorem epsilon :
    Served (fun p : Partition => (UnaryNumber.mk p.X, p.g, p.m, p.α)) fun p => epsNear p.δ p.g p.m p.α :=
  have h := Poly.given (x := fun p : Partition => (UnaryNumber.mk p.X, p.g, p.m, p.α))
  (Poly.epsNear h.snd.fst h.snd.snd.fst h.snd.snd.snd ((PolyU.bd h.fst).of_le (·.le))).exists_fp

private structure Start : Type extends GivenShape where
  X : ℕ
  le : (1 + ν.cols) ^ δ ^ 2 ≤ X

/-- The module, the degree and `A₀` are computed once. -/
private theorem poly_start {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {ν : ∀ i, Shape (δ i)}
    (hk : PolyU Γ fun i => 2 ^ k i) (hδ : PolyU Γ δ) (hU : Poly Γ U) (flags : Flags Γ ν) : Poly Γ fun i =>
      (LatData.seedOf (2 ^ k i) (expDeg (U i).T (U i).lat.carrierModule), startOf (U i) ((U i).lat.denScale (U i).T),
        boundOf (U i) (startOf (U i) ((U i).lat.denScale (U i).T)) (ν i)) := by
  have module := Poly.data_mod hk (.fin hδ) hU
  refine module.share ?_
  keep module
  have degree := Poly.expDeg hk (.fin hδ) (LatData.poly_T hU) module fun i => (U i).pos
  refine degree.share ?_
  keep degree
  have slack := Poly.startOf hk hδ hU (.denScale hk (.fin hδ) module (LatData.poly_T hU)) degree
  refine slack.share ?_
  keep slack
  exact (Poly.seedOf hk degree).mk
    (slack.mk (Poly.boundOf hk hδ hU degree slack (.startOf hk hδ hU) flags))

private theorem start : Served (fun p : Start => (UnaryNumber.mk p.X, p.U, p.ν)) fun p =>
    (LatData.seedOf (2 ^ p.k) (expDeg p.U.T p.U.lat.carrierModule), startOf p.U (p.U.lat.denScale p.U.T),
      boundOf p.U (startOf p.U (p.U.lat.denScale p.U.T)) p.ν) :=
  have h := Poly.given (x := fun p : Start => (UnaryNumber.mk p.X, p.U, p.ν))
  have hU := h.snd.fst
  have flags := Flags.of_printed h.snd.snd (·.ne) ((PolyU.bd h.fst).of_le (·.le))
  (poly_start (hU.lat_degree fun p => rank_pos p.ne) hU.lat_rank hU flags).exists_fp

private structure Ascent : Type where
  (X k δ M g m : ℕ)
  (Θ A : ℚ)
  P : List (ℕ × ℚ)
  two : 2 ≤ δ
  height : |heightAt (2 ^ k) P g| ≤ X
  small : M ≤ X ∧ m ≤ X ∧ |A| ≤ X

private theorem sum : Served
    (fun p : Ascent => (UnaryNumber.mk p.X, (UnaryNumber.mk (2 ^ p.k), UnaryNumber.mk p.δ), (p.M, p.Θ), p.P, p.A,
      p.g, p.m))
    fun p => sumOf (2 ^ p.k) p.δ p.M p.Θ p.P p.A p.g p.m :=
  have h := Poly.given
    (x := fun p : Ascent => (UnaryNumber.mk p.X, (UnaryNumber.mk (2 ^ p.k), UnaryNumber.mk p.δ), (p.M, p.Θ), p.P,
      p.A, p.g, p.m))
  have hX := PolyU.bd h.fst
  have constants := h.snd.snd.fst
  have numbers := h.snd.snd.snd.snd
  have hM := PolyU.of_bd constants.fst (hX.of_le (·.small.1))
  have hm := PolyU.of_bd numbers.snd.snd (hX.of_le (·.small.2.1))
  have slack : PBdR _ fun p : Ascent => p.A := ⟨_, hX, fun p => mod_cast p.small.2.2⟩
  (Poly.sumOf h.snd.fst.fst h.snd.fst.snd hM constants.snd h.snd.snd.snd.fst numbers.fst slack
    numbers.snd.fst hm (·.two) ⟨_, hX, (·.height)⟩).exists_fp

private structure Signs : Type where
  (k r n ℓ : ℕ)
  d : Fin n → EN k × (Fin r → EN k)
  s : Fin n → Bool

private theorem sketch :
    Served (fun p : Signs => (UnaryNumber.mk (2 ^ p.k), UnaryNumber.mk p.r, UnaryNumber.mk p.ℓ, p.d, p.s))
    fun p => sketchFun p.ℓ p.d p.s :=
  have h := Poly.given (x := fun p : Signs => (UnaryNumber.mk (2 ^ p.k), UnaryNumber.mk p.r, UnaryNumber.mk p.ℓ,
    p.d, p.s))
  have data := h.snd.snd.snd
  (Poly.sketchFun h.fst (.fin h.snd.fst) h.snd.snd.fst data.fst data.snd).exists_fp

private theorem answer : Served (fun p : Σ k, ℚ × EN k => p.2) fun p => roundParam p.2.1 p.2.2 :=
  have h := Poly.given (x := fun p : Σ k, ℚ × EN k => p.2)
  (Descent.roundParam.poly h.fst h.snd h.snd.en_degree).exists_fp

/-- The remarks after Definition D.2, for eight programs of the trusted machine. -/
theorem exists_approximations : ∃ᵈ (s : Fin 8 → Source) (C : ℕ), Approximations (fun i => (s i).plain) C := by
  obtain ⟨s₀, c₀, parameters⟩ := parameters
  obtain ⟨s₁, c₁, roots⟩ := roots
  obtain ⟨s₂, c₂, errors⟩ := errors
  obtain ⟨s₃, c₃, epsilon⟩ := epsilon
  obtain ⟨s₄, c₄, start⟩ := start
  obtain ⟨s₅, c₅, sum⟩ := sum
  obtain ⟨s₆, c₆, sketch⟩ := sketch
  obtain ⟨s₇, c₇, answer⟩ := answer
  let C := max (max (max c₀ c₁) (max c₂ c₃)) (max (max c₄ c₅) (max c₆ c₇))
  replace parameters := parameters C (by omega)
  replace roots := roots C (by omega)
  replace errors := errors C (by omega)
  replace epsilon := epsilon C (by omega)
  replace start := start C (by omega)
  replace sum := sum C (by omega)
  replace sketch := sketch C (by omega)
  replace answer := answer C (by omega)
  exact ⟨![s₀, s₁, s₂, s₃, s₄, s₅, s₆, s₇], C,
    { time i := by
        fin_cases i
        exacts [parameters.1, roots.1, errors.1, epsilon.1, start.1, sum.1, sketch.1, answer.1]
      parameters N δ η hN hδ pos le := parameters.2 ⟨(N, δ, η), hN, hδ, pos, le⟩
      roots q n pos := roots.2 ⟨(q, n), pos⟩
      errors N m e s hN hm he hs := errors.2 ⟨(N, m, e, s), ⟨hN, hm⟩, he, hs⟩
      epsilon X δ g m α le := epsilon.2 ⟨X, δ, g, m, α, le⟩
      start X k δ U ν pos le := start.2 ⟨⟨⟨k, δ, U⟩, ν, cols_pos.1 pos⟩, X, le⟩
      sum X k δ M Θ P A g m two height hM hm hA := sum.2 ⟨X, k, δ, M, g, m, Θ, A, P, two, height, hM, hm, hA⟩
      sketch k r n ℓ d s := sketch.2 ⟨k, r, n, ℓ, d, s⟩
      answer k r t := answer.2 ⟨k, r, t⟩ }⟩

end QL.Part3
