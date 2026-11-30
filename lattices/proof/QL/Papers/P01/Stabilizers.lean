/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartFive
public import QLStatement.Base.Number.NumberField
import QL.Papers.P01.Circuits
public import QL.P01.StabGiven
import QL.P01.Stab.Scaled
import QL.P01.Part1.Written.BoxCount
import QL.P01.Ball.Written
import QL.P01.Witness.Series

/-! # Paper 1, Theorem 32.16 in its plain form -/

public section

namespace QL.P01

open Crypto Common Stab

variable {G : Type} [Gates G]

private theorem sum_getD (μ : List ℕ) (f : ℕ → ℕ) : ∑ j ∈ Finset.range μ.length, f (μ.getD j 0) = (μ.map f).sum := by
  induction μ with
  | nil => rfl
  | cons m μ ih => simp [Finset.sum_range_succ', add_comm, ← ih]

private theorem prod_getD (μ : List ℕ) (f : ℕ → ℕ) :
    ∏ j ∈ Finset.range μ.length, f (μ.getD j 0) = (μ.map f).prod := by
  induction μ with
  | nil => rfl
  | cons m μ ih => simp [Finset.prod_range_succ', mul_comm, ← ih]

private theorem sup_getD (μ : List ℕ) : (Finset.range μ.length).sup (μ.getD · 0) = μ.foldr max 0 := by
  induction μ with
  | nil => rfl
  | cons m μ ih =>
    rw [List.length_cons, Finset.range_add_one', Finset.sup_insert, Finset.sup_map, List.foldr_cons, ← ih]
    rfl

namespace StabilizerParameters

variable (p : StabilizerParameters G)

/-- The same data. -/
private abbrev toSieve : SievePar G :=
  ⟨⟨p.n, p.μ, p.product, p.inverse, p.maps⟩, p.central, p.d, p.circuits.toCircuits⟩

private theorem muBelow_eq : muBelow p.toSieve.μ p.toSieve.ℓ = p.μ.sum :=
  (sum_getD p.μ id).trans (congrArg _ p.μ.map_id)

private theorem copies_eq : Stab.copies p.toSieve.ℓ p.toSieve.μ p.d = p.copies := by
  have widths_eq : widths p.μ.length (p.μ.getD · 0) p.d 1 = (p.μ.tail.map (· + p.d)).prod := by
    rw [widths, Finset.prod_Ico_eq_prod_range, ← prod_getD, List.length_tail]
    simp [add_comm 1]
  rw [Stab.copies, muBar, muBelow_eq, copies, ← sup_getD, ← widths_eq]
  rfl

end StabilizerParameters

/-- The program and the parameters determine the circuit: it serves all inputs. -/
theorem ReturnsList.of_singletons {α X Y : Type} [Enc α] [Enc X] [Enc Y] {𝒢 P} {p : α} {T size space n}
    {Φ : X → (Set (List Y) → ℝ) → Prop} (pos : 0 < n)
    (h : ∀ x, ReturnsList 𝒢 P p T size space n fun _ : ({x} : Set X) => Φ x) : ReturnsList 𝒢 P p T size space n Φ := by
  intro ⟨x₀⟩
  obtain ⟨𝒞, κ, wf, listed, small, room, cells, -⟩ := h x₀ ⟨⟨x₀, rfl⟩⟩
  refine ⟨𝒞, κ, wf, listed, small, room, cells, fun x => ?_⟩
  obtain ⟨𝒞', κ', -, listed', -, -, cells', result⟩ := h x ⟨⟨x, rfl⟩⟩
  obtain rfl := listed.unique listed'
  obtain rfl := Nat.eq_of_mul_eq_mul_left pos (cells.symm.trans cells')
  exact result ⟨x, rfl⟩

theorem FindsGenerators.of_law {n len : ℕ} {law : Group (Fin n → ZMod 2)} {H : Subgroup (GroupOn law)} {error : ℝ}
    {K : PMF (List (Fin n → ZMod 2))}
    (h : Stab.FindsGenerators (Elt.code law) K H len error) {probability : Set (List (Fin n → ZMod 2)) → ℝ}
    (le : ∀ S, K.prob S ≤ probability S ∧ probability S ≤ 1) : FindsGenerators H error probability :=
  ⟨(le _).2.antisymm (K.pr_univ.ge.trans (le _).1), h.pr.trans ((PMF.pr_mono _ fun _ => And.right).trans (le _).1)⟩

section
variable [Gates.Matrices G] {p : StabilizerParameters G} {T : ℕ}

/-- The same situation. -/
private def StabilizerInput.toSieve (y : StabilizerInput p T) (ok : p.Admissible T) : SieveData p.toSieve T :=
  have ne := ok.1
  have pos := ok.2.1
  have maps := ok.2.2.1
  have long := ok.2.2.2.1
  have series := ok.2.2.2.2.1
  have short := ok.2.2.2.2.2.1
  have one := ok.2.2.2.2.2.2.1
  have central := ok.2.2.2.2.2.2.2.2.1
  { x := y.x
    Γ :=
      { law := y.law
        S := y.Γ
        φ := y.φ
        series :=
          { pos := List.length_pos_iff.2 ne
            mu_pos j hj := pos _ ((List.getD_eq_getElem p.μ 0 hj).symm ▸ List.getElem_mem hj : p.μ.getD j 0 ∈ p.μ)
            top := y.top
            bot := y.bottom
            layer j hj := have ⟨a, b, c, d, e, f⟩ := y.layers j hj; ⟨a, b, c, d, e, f⟩ }
        le := ⟨long, p.muBelow_eq ▸ series⟩
        length := maps
        short := by simpa using fun d hd => (leafCount_le_length_bitsOf d).trans (short d hd)
        mul := y.product
        inv := y.inverse
        maps := y.maps }
    case := ⟨one, y.central, central⟩
    U := y.U
    H := y.H
    ε₁ := y.ε₁
    source := GivenCircuits.Hide.source (Γ := GroupOn y.law) _ _ y.hides }

omit [Gates.Matrices G] in
private theorem StabilizerParameters.Admissible.toSieve (ok : p.Admissible T) :
    p.toSieve.given.Within T ∧ p.toSieve.d ≤ T ∧ p.toSieve.given.WF :=
  have ⟨_, _, _, _, _, _, _, le, _, wf, wf', small, small'⟩ := ok
  ⟨⟨small.trans (by omega), small'.trans (by omega)⟩, le, wf, wf'⟩

end

private theorem findsStabilizer {𝒢 : GateSet} {p : StabilizerParameters 𝒢.Gate} {T C : ℕ} {P among}
    (ok : p.Admissible T) (h : ∀ x : SieveData p.toSieve T,
      IntLat.UniformList 𝒢 P C p.n T p.toSieve (copies p.toSieve.ℓ p.toSieve.μ p.d * (T + 2) ^ C) ((T + 2) ^ C)
        (muBelow p.toSieve.μ p.toSieve.ℓ) (fun x : ({x} : Set _) => x.1.trial) among ∧
      ∃ K, x.trial.HasLaw K ∧ Stab.FindsGenerators (Elt.code _) K x.H (muBelow p.toSieve.μ p.toSieve.ℓ)
        (1 / 16 + copies p.toSieve.ℓ p.toSieve.μ p.d * (x.ε₁ + stepError p.central p.d))) :
    FindsStabilizer P C p T := by
  refine .of_singletons (List.sum_pos _ ok.2.1 ok.1) fun y => ?_
  obtain ⟨uniform, finds⟩ := h (y.toSieve ok)
  rw [← p.copies_eq, ← p.muBelow_eq]
  refine (ReturnsList.of_uniformList (uniform.among (Set.subset_univ _))
    (Φ := fun _ => FindsGenerators y.H _) fun ⟨_, same⟩ => ?_).comap (fun _ => ⟨_, rfl⟩)
    (fun ⟨_, same⟩ => same ▸ rfl) fun _ _ => id
  obtain rfl := same
  exact finds.imp fun _ => And.imp_right fun found _ => FindsGenerators.of_law found

theorem theorem_32_16 : Theorem_32_16 := fun 𝒢 elementary => by
  obtain ⟨table, words⟩ := elementary.exists_worded
  obtain ⟨s, C, circuits⟩ := Stab.stabilizer_circuit words
  refine ⟨s.det, C, fun p T ok => ?_⟩
  obtain ⟨uniform, -, finds⟩ := circuits p.toSieve T ok.toSieve.1 ok.toSieve.2.1 ok.toSieve.2.2
  exact findsStabilizer ok fun x => ⟨uniform _ (Set.injOn_singleton ..), (finds x).2⟩

/-! ## The applications of `Prep` -/

open GateSet Sieve F2 in
/-- The number of gates `V` is the exponent of the factor by which the amplitudes change if `c V` replaces `V`. -/
theorem theorem_32_16_applications_of
    (h : ∀ 𝒢 : GateSet, 𝒢.Elementary → ∃ P C, ∀ l V, StabilizerOpenAt (l := l) 𝒢 V P C) :
    Theorem_32_16_applications := fun 𝒢 elementary => by
  obtain ⟨P, C, circuits⟩ := h 𝒢 elementary
  refine ⟨P, C, fun p₀ V T => ?_⟩
  intro p ok ⟨y⟩
  let D := p₀.circuits.toCircuits
  let q V : SievePar (𝒢.adjoin V).Gate := ⟨p₀.toSieve.toSeriesPar, p₀.central, p₀.d, D.boxed V⟩
  have written V (x : SieveData (q V) T) within wf :=
    circuits _ V (q V) T (D.open_boxed V) within ok.toSieve.2.1 wf |>.imp (· {x} (Set.injOn_singleton ..)) (· x)
  have listed V (x : SieveData (q V) T) within wf : ∃ U ∈ forwards 𝒢 V,
      U.IsUniform P (UnaryNumber.mk p₀.n, UnaryNumber.mk T, q V) ((T + 2) ^ C) ∧
        x.trial.Reached U.gates (U.join (bitsOf x.x) [] 0) :=
    have ⟨_, _, _, uniform⟩ := (written V x within wf).1
    have ⟨U, free, lists, _, _, _, carries⟩ := uniform ⟨⟨x, rfl⟩⟩
    ⟨U, free, lists, carries.reached ⟨x, rfl⟩⟩
  let x : SieveData (q V) T := y.toSieve ok
  have ⟨within, _, wf⟩ := ok.toSieve
  refine ⟨findsStabilizer ok fun x => written V x within wf, fun 𝒞 uniform => ?_⟩
  have counts := countP_of_listed (fun V => (UnaryNumber.mk p₀.n, UnaryNumber.mk T, q V))
    (fun V' => congrArg
      (fun d => enc (UnaryNumber.mk p₀.n, UnaryNumber.mk T, p₀.toSieve.toSeriesPar, p₀.central, p₀.d, d))
      (enc_boxed (D := D) V')) (listed V x within wf) (m := prepCount p₀.toSieve.ℓ p₀.toSieve.μ p₀.d)
    (fun c hc => ?_) uniform
  · exact ⟨counts.1.trans_le ((prepCount_le x.case.pos).trans_eq p₀.copies_eq), counts.2⟩
  obtain ⟨ε, source⟩ := source_turned hc x.source
  obtain ⟨U, -, lists, run⟩ := listed (turned V hc) ⟨x.x, x.Γ, x.case, x.U, x.H, ε, source⟩
    ⟨within.1, (size_boxed _).trans_le within.2⟩ (wf_turned hc wf)
  refine ⟨_, ?_, U, lists, run⟩
  simp only [SieveData.trial, q, action_turned hc]
  exact Strings.scaled_stabilizer _ _ _ _ (Staged.mat_smul_seq (mat_prepare_turned hc x.x) _)

/-- The hypotheses of Theorem 32.16 can be satisfied: a group of order two with the trivial subgroup. -/
private theorem exists_input {𝒢 : GateSet} (h : 𝒢.Elementary) :
    ∃ (p : StabilizerParameters 𝒢.Gate) (T : ℕ) (y : StabilizerInput p T),
      p.Admissible T ∧ p.circuits.prep.size < T ∧ p.n = 1 ∧ y.H = ⊥ ∧ y.ε₁ = 0 := by
  obtain ⟨p, T, within, le, wf, x, one, trivial, exact⟩ := exists_sieveData h
  let D : GivenCircuits p.n 𝒢.Gate := ⟨_, _, _, p.given.prepGates, p.given.actGates⟩
  let q : StabilizerParameters 𝒢.Gate := ⟨p.n, p.gens, p.mul, p.inv, p.φ, p.central, p.d, D⟩
  have series := x.Γ.series
  have longer {ι α β : Type} [Enc α] [Enc β] {d} {a : ι → α} {f : ι → β} (h : Describes d T a f) :
      Describes d (3 * T) a f :=
    have ⟨P, S, described, runs⟩ := h
    ⟨P, S, described, fun i => (runs i).mono (mod_cast by omega) le_rfl fun _ => id⟩
  have short d (hd : leafCount d ≤ T) : bitSize (d : ProgramTable.Table × ℕ) ≤ 3 * T :=
    (length_bitsOf_le d).trans (by omega)
  refine ⟨q, 3 * T,
    { x := x.x
      law := x.Γ.law
      Γ := x.Γ.S
      φ := x.Γ.φ
      top := series.top
      bottom := series.bot
      layers i hi := have ⟨a, b, c, d, e, f⟩ := series.layer i hi; ⟨a, b, c, d, e, f⟩
      central := x.case.series
      product := longer x.Γ.mul
      inverse := longer x.Γ.inv
      maps i := longer (x.Γ.maps i)
      U := x.U
      H := x.H
      ε₁ := x.ε₁
      hides := (GivenCircuits.hide_iff (Γ := GroupOn x.Γ.law) D x.x).2 x.source },
    ⟨List.length_pos_iff.1 series.pos, fun m mem => ?_, x.Γ.length, x.Γ.le.1.trans (by omega),
      (q.muBelow_eq ▸ x.Γ.le.2 :).trans (by omega), ?_, x.case.pos, le.trans (by omega), x.case.one, wf.1, wf.2,
      within.1.trans (by omega), within.2⟩,
    within.1.trans_lt (by have := x.case.pos.trans le; omega), one, trivial, exact⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
    exact (series.mu_pos j hj).trans_eq (List.getD_eq_getElem p.gens 0 hj)
  · exact List.forall_mem_cons.2 ⟨short _ x.Γ.short.1,
      List.forall_mem_cons.2 ⟨short _ x.Γ.short.2.1, fun d hd => short d (x.Γ.short.2.2 d hd)⟩⟩

/-- The operator of `Prep` serves as the further gate. -/
theorem GivenCircuits.exists_gate {𝒢 : GateSet} {n T : ℕ} (D : GivenCircuits n 𝒢.Gate) (wf : D.prep.WellFormed)
    (wf' : D.action.WellFormed) (small : D.prep.size < T) (small' : D.action.size ≤ T) : ∃ V,
      let D' := givenWithGate V D.actGates
      (D'.prep.WellFormed ∧ D'.action.WellFormed ∧ D'.prep.size ≤ T ∧ D'.action.size ≤ T) ∧
        ∀ (Γ : Type) [Group Γ] x (code : Γ → _) U H ε₁, D.Hide x code U H ε₁ → D'.Hide x code U H ε₁ :=
  have ⟨V, _, both, _, sources⟩ := Sieve.exists_box (D := D.toCircuits) ⟨wf, wf'⟩
  ⟨V, ⟨both.1, both.2, (Nat.succ_le_succ (Nat.le_add_right ..)).trans small,
      le_of_eq_of_le (by simp only [Common.QuantumCircuit.size, givenWithGate, List.length_map]) small'⟩,
    fun _ _ x _ _ _ _ hides =>
      (hide_iff (givenWithGate V D.actGates) x).2 (sources _ _ _ _ _ _ (hides.source _ _))⟩

/-- The hypotheses can also be satisfied with `Prep` as a further gate. -/
example {𝒢 : GateSet} (h : 𝒢.Elementary) : ∃ (p₀ : StabilizerParameters 𝒢.Gate) (V : _) (T : ℕ),
    let p : StabilizerParameters (𝒢.adjoin V).Gate := { p₀ with circuits := givenWithGate V p₀.circuits.actGates }
    p.Admissible T ∧ Nonempty (StabilizerInput p T) := by
  obtain ⟨p, T, y, ⟨a, b, c, d, e, f, g, i, j, wf, wf', -, small'⟩, small, -⟩ := exists_input h
  obtain ⟨V, circuits, hides⟩ := p.circuits.exists_gate wf wf' small small'
  exact ⟨p, V, T, ⟨a, b, c, d, e, f, g, i, j, circuits⟩, ⟨{ y with hides := hides (GroupOn y.law) _ _ _ _ _ y.hides }⟩⟩

end QL.P01
