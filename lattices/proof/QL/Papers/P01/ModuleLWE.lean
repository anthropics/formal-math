/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartTwo
public import QLStatement.Base.Lattice.Hull
public import QLStatement.Base.Model.Complexity
public import QLStatement.Base.Number.Quotients
public import PaperDetails.Common.ProgramCode
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Letters
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Registers.Distance
public import QL.P01.Main.Dictionary
import QL.P01.MLWE.Poly
import QL.Close.Short.AskWord
import QL.Machine.Runs.Halting
import QL.P01.Claims.Numbers.Rates
import QL.P01.Claims.Programs.Stopped
import QL.P01.KEM.InRange
import QL.P01.Lemmas.Masses
import QL.P01.Main.Search
import QL.Papers.P01.Runs
import QL.P01.Zero.Around
import QL.P01.Witness.Schemes
import Mathlib.NumberTheory.Bertrand
import QL.Num.Logs.Basic
import Crypto.World.Weights
import QL.NumberField.Cyclo.Divisors

/-! # Paper 1, Theorems 9.1 and C in their short form -/

open scoped QL.P01.ModuleLWE

namespace QL.P01.ModuleLWE

open Crypto Matrix MeasureTheory ProbabilityTheory Real Negacyclic ModuleLattices MLWE

public theorem reduce_eq {l n : ℕ} (q : ℕ) (u : Rows l n) : reduce q u = reduceVector q (ofRows u) := by
  ext1 i
  exact (Negacyclic.map_ofCoefficients (Int.castRingHom (ZMod q)) (u i)).symm

public theorem reduceMatrix_eq {d m n : ℕ} (q : ℕ) (A : Rows (m * d) n) : reduceMatrix q A = matOfRows q A := by
  ext1 i j
  exact congrFun (reduce_eq q A) _

/-- The two forms of «`(s, e)` is a solution of `(A, u)`». -/
public theorem solves_iff {d m n q : ℕ} [NeZero n] {A : Rows (m * d) n} {u e : Rows m n} {s : Rows d n} :
    Solves q A u s e ↔ IsModuleSample q A s e u := by
  simp only [Solves, reduce_eq, reduceMatrix_eq, isModuleSample_iff]
  rfl

/-- What holds of all outputs, read at one time and width, holds at any other. -/
public theorem solvesWithin_and {α β : Type} [Enc α] [Enc β] [Enc.Injective β] {P κ N N'} {x : α}
    {good good' : β → Prop} (h : SolvesWithin P κ x N good) (h' : SolvesWithin P κ x N' good') :
    SolvesWithin P κ x N fun y => good y ∧ good' y := by
  intro input given
  obtain ⟨qubits, T, m, time, width, halts, finds⟩ := h input given
  obtain ⟨-, T', m', -, -, halts', finds'⟩ := h' input given
  have pos : 0 < m' := Nat.pos_of_ne_zero fun zero => by
    subst zero
    have never : outputWeight P [κ] T' input (fun r : BitVec 0 => ∃ y, good' y ∧ Says r y) ≤ 0 :=
      outputWeight_le_zero_iff.2 fun _ _ _ ⟨_, _, said⟩ => said.ne_zero (Subsingleton.elim ..)
    linarith [finds'.succeeds]
  have never : outputWeight P [κ] T input (fun r : BitVec m => ∃ y, ¬good' y ∧ Says r y) ≤ 0 := by
    refine le_trans ?_ (outputWeight_le_zero_iff (bad := fun r => ¬(r = 0 ∨ ∃ y, good' y ∧ Says r y)) |>.2
      fun r mem occurs => not_not.2 (finds'.never_wrong r mem occurs))
    rw [← halts.outputWeight_eq (le_max_left T T'), ← halts'.outputWeight_eq (le_max_right T T'),
      outputWeight_setWidth (le_max_left m m'), outputWeight_setWidth (le_max_right m m')]
    refine outputWeight_mono fun r ⟨y, bad, said⟩ => ?_
    have wide {k} {z : β} (le : k ≤ max m m') (spelt : Says (r.setWidth k) z) : Says r z :=
      spelt.widen le fun i hi => by simp [hi]
    rintro (zero | ⟨y', isGood, said'⟩)
    · obtain ⟨rest, bits⟩ := wide (le_max_left ..) said
      have first := congrArg (·[0]?) bits
      have none := congrArg (·.getLsbD 0) zero
      simp [bitList, pos] at first none
      simp [none] at first
    · exact bad ((wide (le_max_left ..) said).unique (wide (le_max_right ..) said') ▸ isGood)
  have both (r) (mem : r ∈ runs P [κ] T input m) (occurs : r.weight ≠ 0) : (∃ y, good y ∧ Says r.out y) →
      ∃ y, (good y ∧ good' y) ∧ Says r.out y := fun ⟨y, isGood, said⟩ =>
    ⟨y, ⟨isGood, by_contra fun bad => outputWeight_le_zero_iff.1 never r mem occurs ⟨y, bad, said⟩⟩, said⟩
  refine ⟨qubits, T, m, time, width, halts, fun r mem occurs => (finds.never_wrong r mem occurs).imp_right
    (both r mem occurs), finds.succeeds.trans (List.sum_le_sum fun r mem => ?_)⟩
  by_cases silent : r.weight = 0
  · simp [silent]
  refine mul_le_mul_of_nonneg_left ?_ (Prog.run_weight_nonneg _ _ _ _ _ _ _ _ r mem)
  have := both r mem silent
  dsimp only
  split_ifs <;> simp_all

/-! ## From tables of coefficients to elements of the rings -/

section
variable {d m n q : ℕ} [NeZero n]

/-- The rows of a matrix over `R/qR`. -/
@[expose] public noncomputable def table (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) : Rows (m * d) n :=
  residues fun l => A l.divNat l.modNat

public theorem coefficient_rowsOf (p : Solution d m n) : coefficient (rowsOf p).1 (rowsOf p).2 = p.coefficient := by
  funext ⟨i, t⟩
  cases i <;> rfl

private theorem ofRows_fst (p : Solution d m n) : ofRows (rowsOf p).1 = p.1 := congrArg Prod.fst (ofRows_rowsOf p)

private theorem ofRows_snd (p : Solution d m n) : ofRows (rowsOf p).2 = p.2 := congrArg Prod.snd (ofRows_rowsOf p)

public theorem rowsOf_injective : Function.Injective (rowsOf : Solution d m n → _) := fun p p' same =>
  (ofRows_rowsOf p).symm.trans (same ▸ ofRows_rowsOf p')

private theorem enc_rowsOf (p : Solution d m n) : enc (rowsOf p) = enc p := by
  have rows {l} (s : Fin l → Negacyclic ℤ n) : enc (of fun j => (s j).coefficients) = enc s := by
    refine (enc_eq_list _).trans (.trans ?_ (enc_eq_list _).symm)
    simp only [List.map_map]
    rfl
  exact congrArg₂ BinaryTree.cons (rows p.1) (rows p.2)

public theorem enc_answerRows (z : MLWE.Answer n d m) : enc z = enc (answerRows z) := by
  have list (l : List (Solution d m n)) : enc (l.map rowsOf) = enc l := by
    simp only [enc_eq_list, List.map_map, Function.comp_def, enc_rowsOf]
  cases z <;> exact congrArg _ (list _).symm

private theorem exists_answerRows (y : ModuleLattices.Answer d m n) : ∃ z, y = answerRows z := by
  have list (l : List (Pair d m n)) : (l.map fun p => (ofRows p.1, ofRows p.2)).map rowsOf = l := by
    simp [Function.comp_def, rowsOf_ofRows]
  obtain l | l := y
  exacts [⟨.inl _, congrArg _ (list l).symm⟩, ⟨.inr _, congrArg _ (list l).symm⟩]

variable [NeZero q] {A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {u : Fin m → NegacyclicMod n q}

public theorem rows_tables (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) : lift (tables.symm A) = table A := by
  refine (residues_eq_iff.2 ⟨fun i t => ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (tables.symm A i t).2⟩, ?_⟩).symm
  funext l
  have entry := congrFun₂ ((reduceMatrix_eq q _).trans (tables.apply_symm_apply A)) l.divNat l.modNat
  exact entry.symm.trans ((congrArg _ (finProdFinEquiv.apply_symm_apply l)).trans (congrFun (reduce_eq q _) l))

public theorem matOfRows_table (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) : matOfRows q (table A) = A :=
  rows_tables A ▸ tables.apply_symm_apply A

private theorem solves_table {U E : Rows m n} {S : Rows d n} : Solves q (table A) U S E ↔
    reduceVector q (ofRows U) = A *ᵥ reduceVector q (ofRows S) + reduceVector q (ofRows E) := by
  simp only [Solves, reduce_eq, reduceMatrix_eq, matOfRows_table]

public theorem solves_rowsOf {p : Solution d m n} :
    Solves q (table A) (residues u) (rowsOf p).1 (rowsOf p).2 ↔ u = sample A p := by
  rw [solves_table, modQ_residues, ofRows_fst, ofRows_snd, sample]

public theorem IsDecoding.decodes {ω ϱ c : ℝ} {z} (h : IsDecoding q ω (table A) (residues u) ϱ c (answerRows z)) :
    Decodes ω A u ϱ c z := by
  have point (p : Solution d m n) : scaledPoint ω (rowsOf p) = p.point ω := by
    rw [scaledPoint, coefficient_rowsOf, Solution.point]
  obtain l | l := z
  · refine ⟨h.1.of_map _, fun p => ((List.mem_map_of_injective rowsOf_injective).symm.trans (h.2 _)).trans ?_⟩
    rw [solves_rowsOf, point]
  · obtain ⟨kernel, ⟨_, listed, ne⟩, dense⟩ := h
    obtain ⟨p, member, rfl⟩ := List.mem_map.1 listed
    refine ⟨fun p mem => ?_, ⟨p, member, fun zero => ne (by ext <;> simp [zero, rowsOf])⟩, dense.trans_eq' ?_⟩
    · have := solves_table.1 (kernel _ (List.mem_map_of_mem mem))
      rwa [ofRows_fst, ofRows_snd, map_zero, show reduceVector q 0 = 0 from map_zero (reduceVectorHom q),
        add_zero] at this
    · congr 2
      ext
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, exists_exists_and_eq_and, point]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

public theorem hasLaw_tables {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q)}
    (h : HasLaw A (uniformOn Set.univ) μ) : HasLaw (fun ω => tables.symm (A ω)) (uniformOn Set.univ) μ :=
  have := Finite.of_equiv _ (tables (d := d) (m := m) (n := n) (q := q))
  (hasLaw_unif_equiv tables.symm).comp h

omit [NeZero q] in
public theorem HasIndependentCoefficients.rows {p : Ω → Solution d m n} (h : HasIndependentCoefficients μ p) :
    Independent μ (fun ω => (rowsOf (p ω)).1) fun ω => (rowsOf (p ω)).2 := by
  simpa only [Independent, HasIndependentCoefficients, coefficient_rowsOf] using h

end

section
variable {Γ : Ctx} {d m n q : Γ.ι → ℕ} [∀ i, NeZero (n i)]

private theorem poly_residues {u : ∀ i, Fin (m i) → NegacyclicMod (n i) (q i)} (h : Poly Γ u) :
    Poly Γ fun i => residues (u i) :=
  .lam h.enum_of_fun (h.weaken.app .var).liftQ.cyc_coef

private theorem poly_table {A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) (NegacyclicMod (n i) (q i))} (hm : PolyU Γ m)
    (hd : PolyU Γ d) (h : Poly Γ A) : Poly Γ fun i => table (A i) :=
  poly_residues (by poly)

/-- The ranks and the degree are read off the matrix. -/
private theorem sizes {A : ∀ i, Matrix (Fin (m i)) (Fin (d i)) (NegacyclicMod (n i) (q i))} (h : Poly Γ A)
    (hm : ∀ i, 1 ≤ m i) (hd : ∀ i, 1 ≤ d i) : PolyU Γ n ∧ PolyU Γ d ∧ PolyU Γ m :=
  have row : Poly Γ fun i => A i ⟨0, hm i⟩ := by poly
  have entry : Poly Γ fun i => A i ⟨0, hm i⟩ ⟨0, hd i⟩ := by poly
  ⟨entry.cyc_degree, by poly, by poly⟩

end

private theorem searchSteps_le_steps (C : ℕ) {n k κ : ℕ} (hn : 1 ≤ n) (hκ : 1 ≤ κ) :
    searchSteps C n k κ ≤ steps (C + 2) n (k + 1) κ := by
  have degree : (1 : ℝ) ≤ n := mod_cast hn
  have two : (1 : ℝ) / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  have pos := log_nonneg degree
  have exponent : k ^ 2 * log n + k ^ 4 ≤ log (samplingRank (C + 2) n (k + 1)) := by
    rw [samplingRank]
    push_cast
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_mul two_ne_zero (by positivity)]
    push_cast
    have square : (k : ℝ) ^ 2 ≤ (C + 2) * (k + 1) ^ 2 := by nlinarith [k.cast_nonneg (α := ℝ), C.cast_nonneg (α := ℝ)]
    have fourth : (k : ℝ) ^ 4 ≤ (k + 1) ^ 4 := by gcongr; linarith
    have rest : 2 * ((k : ℝ) + 1) ^ 4 * (1 / 2) ≤ (C + 2) * (k + 1) ^ 4 * log 2 := by
      gcongr
      linarith [C.cast_nonneg (α := ℝ)]
    have first : (k : ℝ) ^ 2 * log n ≤ (C + 2) * (k + 1) ^ 2 * (log 2 + log n) := by gcongr; linarith
    linarith
  have words : (1 : ℝ) ≤ 64 * κ := mod_cast (by omega)
  rw [searchSteps, steps]
  gcongr <;> first | omega | norm_num

/-- The program of Theorem 9.1, given `q`, `A` and `u`. -/
public theorem exists_overRings (Q : Prog Empty Empty) (C : ℕ) : ∃ P C', ∀ (a d m q : ℕ)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q)) (u : Fin m → NegacyclicMod (2 ^ a) q)
    (good : Solution d m (2 ^ a) → Prop), 1 ≤ d → 1 ≤ m →
      (∀ κ, 1 ≤ κ → SolvesWithin Q κ (2 ^ a, d, m, q, table A, residues u) (searchSteps C (2 ^ a) (d + m) κ)
        fun y => ∀ p, y = rowsOf p → good p) →
      ∀ κ, SolvesWithin P κ (q, A, u) (steps C' (2 ^ a) (d + m + 1) κ) good := by
  let ι := Σ x : {x : ℕ × ℕ × ℕ × ℕ // 1 ≤ x.2.1 ∧ 1 ≤ x.2.2.1},
    Matrix (Fin x.1.2.2.1) (Fin x.1.2.1) (NegacyclicMod (2 ^ x.1.1) x.1.2.2.2) ×
      (Fin x.1.2.2.1 → NegacyclicMod (2 ^ x.1.1) x.1.2.2.2)
  have given := Poly.given (x := fun i : ι => (i.1.1.2.2.2, i.2))
  obtain ⟨hn, hd, hm⟩ := sizes given.snd.fst (·.1.2.2) (·.1.2.1)
  obtain ⟨P, C', around⟩ := SolvesWithin.exists_around Q (C + 2) (g := fun _ => id)
    (x := fun i : ι => (2 ^ i.1.1.1, i.1.1.2.1, i.1.1.2.2.1, i.1.1.2.2.2, table i.2.1, residues i.2.2))
    (k := fun i => i.1.1.2.1 + i.1.1.2.2.1 + 1)
    (hn.toPoly.mk (hd.toPoly.mk (hm.toPoly.mk (given.fst.mk
      ((poly_table hm hd given.snd.fst).mk (poly_residues given.snd.snd))))))
    .var (fun _ => Nat.one_le_two_pow) (fun _ => Nat.succ_pos _) 1 hn.toPoly (hd.un_add hm).toPoly.nat_succ
    (fun _ => le_rfl) fun _ => (one_mul _).ge
  refine ⟨P, C', fun a d m q A u good hd hm solves => around ⟨⟨(a, d, m, q), hd, hm⟩, A, u⟩ _ _ _ good
    (fun y fine => ⟨(ofRows y.1, ofRows y.2), fine _ (rowsOf_ofRows y).symm, ?_⟩) fun κ hκ =>
      (solves κ hκ).mono (searchSteps_le_steps C Nat.one_le_two_pow hκ) fun _ => id⟩
  exact (enc_rowsOf _).symm.trans (congrArg enc (rowsOf_ofRows y))

/-- Theorem 9.1. -/
public theorem _root_.QL.P01.theorem_9_1 : Theorem_9_1 := by
  obtain ⟨_, _, budgeted⟩ := exists_budgeted
  obtain ⟨Q, C, solves, -⟩ := exists_normalForm budgeted.certifies
  obtain ⟨P, C', rings⟩ := exists_overRings Q.prog C
  refine ⟨P, 103 * C' ^ 3, fun a d m q hd hm prime => ?_⟩
  have time {κ} (hκ : 1 ≤ κ) := steps_le_searchSteps C' (n := 2 ^ a) Nat.one_le_two_pow (add_le_add hd hm) hκ
  refine ⟨fun A u κ => .of_pos fun hκ => (rings a d m q A u _ hd hm (fun κ hκ =>
      (solves.answers a d m q _ _ κ hd hm prime.two_le hκ).mono le_rfl fun _ _ _ _ => trivial) κ).mono (time hκ)
      fun _ => id, fun σ hσ B hB large small Ω _ μ _ A p uniform independent moment bounded => ?_⟩
  have := NeZero.mk prime.ne_zero
  have normal : IsNormalForm μ q σ B (fun ω => tables.symm (A ω)) (fun ω => (rowsOf (p ω)).1)
      fun ω => (rowsOf (p ω)).2 :=
    { prime
      uniform := hasLaw_tables uniform
      bounded := fun | (.inl i, t) => bounded (.inl i, t) | (.inr i, t) => bounded (.inr i, t)
      large := ⟨_, .inl rfl, by simpa using large⟩
      small := by simpa using small
      measurable := independent.rows.1
      independent := independent.rows.2
      moment := fun | (.inl i, t) => (moment (.inl i, t)).2 | (.inr i, t) => (moment (.inr i, t)).2 }
  refine (measureReal_mono fun ω => mt fun outputs κ => .of_pos fun hκ => ?_).trans
    (solves.correct a d m q hd hm Ω μ σ B hσ hB _ _ _ (fun ω => residues (sample (A ω) (p ω))) normal fun ω =>
      solves_iff.1 (rows_tables (A ω) ▸ solves_rowsOf.2 rfl))
  refine (rings a d m q _ _ _ hd hm (fun κ hκ => ?_) κ).mono (time hκ) fun _ => id
  exact (rows_tables (A ω) ▸ outputs κ hκ :).mono le_rfl fun _ same _ e => rowsOf_injective (e.symm.trans same)

/-- The numbers with their ranges. -/
private def Numbers.checked (x : Numbers) (h : x.Valid) : ModuleLattices.Numbers :=
  ⟨x.a, x.d, x.m, x.q, x.γ₀, x.η, x.ωsq, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem idealCountRoot_eq {a q : ℕ} (hq : 2 ≤ q) : idealCountRoot (2 ^ a) q = thetaQ (2 ^ a) q := by
  rw [idealCountRoot, Nat.subtype_card (idealDivisors (2 ^ a) q) fun _ => mem_idealDivisors (by omega), thetaQ]

private theorem Numbers.Admits.of_rate {x : Numbers} (h : x.Valid) {σs σe B₀ : ℝ} (rate : (x.checked h).Rate σs σe B₀) :
    x.Admits σs σe B₀ := by
  refine ⟨⟨rate.pos, rate.ratio, rate.one_le, rate.small⟩, ?_⟩
  rw [HasLargeModulus, idealCountRoot_eq h.2.2.1, Nat.cast_add]
  exact rate.large

private theorem Numbers.HasSmallRatio.checked {x : Numbers} (h : x.Valid) {σs σe B₀ : ℝ}
    (low : x.HasSmallRatio σs σe B₀) : (x.checked h).LowRate σs σe B₀ :=
  ⟨⟨low.pos, low.ratio, low.one_le⟩, low.small⟩

private theorem Numbers.Admits.checked {x : Numbers} (h : x.Valid) {σs σe B₀ : ℝ} (rate : x.Admits σs σe B₀) :
    (x.checked h).Rate σs σe B₀ where
  toLowRate := rate.toHasSmallRatio.checked h
  large := by
    have large := rate.large
    rw [HasLargeModulus, idealCountRoot_eq h.2.2.1, Nat.cast_add] at large
    exact large

private theorem Numbers.DrawnRounded.rounded {x : Numbers} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {σs σe B₀ : ℝ}
    {A s e' χ} (drawn : x.DrawnRounded μ σs σe B₀ A s e' χ) : Rounded μ A s e' χ σs σe B₀ :=
  ⟨drawn.independent, drawn.apart, drawn.secret, drawn.secret_le, drawn.small, drawn.error, drawn.error_le⟩

private theorem Numbers.listed {x : Numbers} {p : x.Pair} {y : List x.Pair ⊕ List x.Pair}
    (h : ∃ l, y = .inl l ∧ IsListWith x.γ₀ p l) : x.Listed p y :=
  have ⟨l, e, mem, short, alone⟩ := h
  ⟨l, e, mem, fun two => alone (mod_cast two), short⟩

private theorem Numbers.returns {x : Numbers} (h : x.Valid) {α β : Type} [Enc α] [Enc β] {P C} {z : α}
    {good good' : β → Prop} (computes : ModuleLattices.Computes P C (x.checked h) z good)
    (imp : ∀ y, good y → good' y) :
    x.ComputesWithString P C z good' := fun κ => .of_pos fun hκ => (computes κ hκ).mono le_rfl fun o => imp o.1

private theorem Numbers.isRadius {x : Numbers} (h : x.Valid) {ϱ : ℝ} (radius : (x.checked h).HasRadius ϱ) :
    x.IsRadius ϱ := by
  simpa [IsRadius, latticeScale, ModuleLattices.Numbers.HasRadius, lamq, Numbers.checked] using radius

private theorem exists_listMLWE : ∃ P C V radius, ListMLWE P C V radius :=
  have ⟨_, _, budgeted⟩ := exists_budgeted
  have ⟨_, solved⟩ := feasible_samplesProblem.exists_solver budgeted.certifies
  ⟨_, _, _, _, listMLWE_of solved budgeted.certifies⟩

private theorem isProgramOfTheoremC {P C V radius} (lists : ListMLWE P C V radius) :
    IsProgramOfTheoremC P V C radius := by
  refine fun x h => ⟨Numbers.isRadius h (lists.radius (x.checked h)), fun A u κ hκ => ?_,
    fun σs σe B₀ rate Ω _ μ _ => ⟨fun A s e u drawn sample => ?_,
      fun A s e A₁ s₀ u₁ u u' A' drawn uniform apart first sample matrix vector B unit => ?_, fun A s e' v χ => ?_⟩⟩
  · intro input right verdict rank
    let ϱ := radius x.d x.m x.q x.ωsq x.γ₀ x.η
    have same {y} (answer : IsAnswer x.q A u x.ω ϱ (x.γ₀ * ϱ) y) : right y := by
      obtain l | l := y
      all_goals
        simp only [right, IsDecoding, Sum.elim, solves_iff]
        exact answer
    obtain ⟨solves, sound⟩ := lists.answer (x.checked h) A u κ hκ
    exact ⟨solves.mono le_rfl fun _ ⟨answer, certified⟩ => ⟨same answer, certified⟩,
      fun o => (sound o).imp fun _ => .imp_right (same ∘ ·)⟩
  · refine le_trans (measureReal_mono ?_) (lists.contains (x.checked h) σs σe B₀ Ω μ A s e u
      (rate.checked h) drawn.uniform ⟨drawn.independent, drawn.secret, drawn.error⟩
      fun ω => solves_iff.1 (sample ω))
    exact fun ω bad computes => bad (Numbers.returns h computes fun _ ⟨l, eq, listed, _⟩ =>
      Numbers.listed ⟨l, eq, listed⟩)
  · simp only [reduceMatrix_eq] at matrix unit
    refine le_trans (measureReal_mono ?_) (lists.arbitrary (x.checked h) σs σe B₀ Ω μ A A₁ A' s₀ s u₁ e u u' B
      (rate.checked h) drawn.uniform ⟨drawn.independent, drawn.secret, drawn.error⟩ uniform apart
      (fun ω => solves_iff.1 (first ω)) (fun ω => solves_iff.1 (sample ω)) unit matrix fun ω => solves_iff.1 (vector ω))
    exact fun ω bad computes => bad (Numbers.returns h computes fun _ => Numbers.listed)
  · intro rounding drawn sample
    refine le_trans (measureReal_mono ?_) (lists.rounded (x.checked h) σs σe B₀ Ω μ A s e' v χ
      drawn.degree drawn.prime (rate.checked h) drawn.uniform drawn.rounded fun ω => solves_iff.1 (sample ω))
    exact fun ω bad computes => bad (Numbers.returns h computes fun _ ⟨l, eq, listed, _⟩ =>
      Numbers.listed ⟨l, eq, listed⟩)

/-- Every program of which Theorem C holds in its short form meets the full form of its results. -/
private theorem listMLWE_of_isProgram {P C V radius} (h : IsProgramOfTheoremC P V C radius) :
    ListMLWE P C V radius := by
  let plain (x : ModuleLattices.Numbers) : Numbers := ⟨x.a, x.d, x.m, x.q, x.γ₀, x.η, x.ωsq⟩
  have valid (x : ModuleLattices.Numbers) : (plain x).Valid :=
    ⟨x.one_le_d, x.one_le_m, x.two_le, x.one_lt, x.pos, x.le_one, x.one_le⟩
  have answer (x : ModuleLattices.Numbers) (A : Rows (x.m * x.d) x.n) (u : Rows x.m x.n) (κ) (hκ : 1 ≤ κ) :
      SolvesVerifiably P V C κ (x.data, A, u) (steps C x.n (decodingRank x.k x.γ₀) κ)
      (certBits C x.n (decodingRank x.k x.γ₀) κ) (2 ^ (leastListIndex x.γ₀ + 1) ^ 2) (IsAnswer x.q A u x.ω
        (radius x.d x.m x.q x.ωsq x.γ₀ x.η) (x.γ₀ * radius x.d x.m x.q x.ωsq x.γ₀ x.η)) := by
    obtain ⟨solves, sound⟩ := (h _ (valid x)).2.1 A u κ hκ
    refine ⟨solves.mono le_rfl fun o ⟨right, certified⟩ => ⟨?_, certified⟩,
      fun o => (sound o).imp fun _ => .imp_right fun right yes => ?_⟩
    all_goals
      obtain ⟨l | l, _⟩ := o
      all_goals simp only [IsDecoding, Sum.elim, solves_iff] at right
    exacts [right, right, right yes, right yes]
  have listed {x : ModuleLattices.Numbers} {p y} (h : (plain x).Listed p y) :
      ∃ l, y = .inl l ∧ IsListWith x.γ₀ p l :=
    have ⟨l, e, mem, alone, short⟩ := h
    ⟨l, e, mem, short, fun two => alone (mod_cast two)⟩
  have solutions {x : ModuleLattices.Numbers} {A : Rows (x.m * x.d) x.n} {u : Rows x.m x.n} {p}
      (computes : (plain x).ComputesWithString P C (A, u) fun y : _ ⊕ List (plain x).Pair => (plain x).Listed p y) :
      ModuleLattices.Computes P C x (A, u) fun y : ModuleLattices.Answer x.d x.m x.n =>
        ∃ l, y = .inl l ∧ IsListWith x.γ₀ p l ∧ ∀ p ∈ l, IsModuleSample x.q A p.1 p.2 u := fun κ hκ => by
    refine (solvesWithin_and (computes κ) (answer x A u κ hκ).solves).mono le_rfl fun o ⟨found, right, _⟩ => ?_
    obtain ⟨l, e, short⟩ := listed found
    rw [e] at right
    exact ⟨l, e, short, fun p mem => ((right.2 p).1 mem).1⟩
  refine ⟨fun x => ?_, answer, fun x σs σe B₀ Ω _ μ _ A s e u rate uniform small sample => ?_,
    fun x A₁ s₀ s u₁ unit sample => ?_,
    fun x σs σe B₀ Ω _ μ _ A A₁ A' s₀ s u₁ e u u' B rate uniform small uniform₁ apart first sample unit matrix vector =>
      ?_, fun x σs σe B₀ Ω _ μ _ A s e' v χ degree prime rate uniform rounded sample => ?_⟩
  · simpa [Numbers.IsRadius, latticeScale, ModuleLattices.Numbers.HasRadius, lamq] using (h _ (valid x)).1
  · exact (measureReal_mono fun _ => mt solutions).trans (((h _ (valid x)).2.2 σs σe B₀ (.of_rate (valid x) rate) Ω μ).1
      A s e u ⟨uniform, small.independent, small.moment_s, small.moment_e⟩ fun ω => solves_iff.2 (sample ω))
  · rw [← reduceMatrix_eq] at unit ⊢
    rw [← reduce_eq, ← reduce_eq, ← reduce_eq, solves_iff.2 sample, add_sub_cancel_right, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 unit), Matrix.one_mulVec]
  · simp only [← reduceMatrix_eq] at matrix unit
    refine le_trans (measureReal_mono fun _ => mt fun computes κ hκ => ?_)
      (((h _ (valid x)).2.2 σs σe B₀ (.of_rate (valid x) rate) Ω μ).2.1 A s e A₁ s₀ u₁ u u' A'
        ⟨uniform, small.independent, small.moment_s, small.moment_e⟩ uniform₁ apart
        (fun ω => solves_iff.2 (first ω)) (fun ω => solves_iff.2 (sample ω)) matrix
        (fun ω => solves_iff.2 (vector ω)) B unit)
    exact (computes κ).mono le_rfl fun _ => listed
  · exact (measureReal_mono fun _ => mt solutions).trans
      (((h _ (valid x)).2.2 σs σe B₀ (.of_rate (valid x) rate) Ω μ).2.2 A s e' v χ
        ⟨degree, prime, uniform, rounded.independent, rounded.independent_A, rounded.moment_s, rounded.bound_s,
          rounded.small, rounded.moment_e, rounded.bound_e⟩ fun ω => solves_iff.2 (sample ω))

/-- Theorem C, the program and the verifier of its outputs. -/
public theorem _root_.QL.P01.theorem_C_detailed : Theorem_C_detailed :=
  have ⟨_, _, _, _, lists⟩ := exists_listMLWE
  ⟨_, _, _, _, isProgramOfTheoremC lists⟩

section
variable {x : Numbers} [NeZero x.q] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {σs σe B₀ : ℝ}
  {A : Ω → Matrix (Fin x.m) (Fin x.d) (NegacyclicMod x.n x.q)} {p : Ω → Solution x.d x.m x.n}

private theorem Numbers.Sampled.drawn (h : x.Sampled μ σs σe A p) :
    x.Drawn μ σs σe (fun ω => tables.symm (A ω)) (fun ω => (rowsOf (p ω)).1) fun ω => (rowsOf (p ω)).2 :=
  ⟨hasLaw_tables h.uniform, h.independent.rows, h.secret, h.error⟩

private theorem Numbers.SampledForRounding.drawn {χ} (h : x.SampledForRounding μ σs σe B₀ A p χ) :
    x.DrawnRounded μ σs σe B₀ (fun ω => tables.symm (A ω)) (fun ω => (rowsOf (p ω)).1) (fun ω => (rowsOf (p ω)).2) χ :=
  have := Finite.of_equiv _ (tables (d := x.d) (m := x.m) (n := x.n) (q := x.q))
  ⟨h.degree, h.prime, hasLaw_tables h.uniform, h.independent.rows,
    by simp only [coefficient_rowsOf]; exact h.apart.comp (φ := tables.symm) .of_discrete measurable_id,
    h.secret, h.secret_le, h.small, h.error, h.error_le⟩

omit [NeZero x.q] in
private theorem Numbers.Listed.isShortList {p z} (h : x.Listed (rowsOf p) (answerRows z)) : x.IsShortList p z := by
  obtain ⟨_, same, mem, alone, short⟩ := h
  obtain l | _ := z
  · obtain rfl := Sum.inl.inj same
    exact ⟨l, rfl, (List.mem_map_of_injective rowsOf_injective).1 mem,
      fun two => List.map_injective_iff.2 rowsOf_injective (alone two), by simpa using short⟩
  · cases same

end

/-- Theorem C, the program. -/
public theorem _root_.QL.P01.theorem_C : Theorem_C := by
  obtain ⟨Q, _, C, radius, program⟩ := theorem_C_detailed
  let ι := Σ x : {x : Numbers // x.Valid},
    Matrix (Fin x.1.m) (Fin x.1.d) (NegacyclicMod x.1.n x.1.q) × (Fin x.1.m → NegacyclicMod x.1.n x.1.q)
  let rows (i : ι) : ModuleLattices.Samples := ⟨i.1.1.checked i.1.2, table i.2.1, residues i.2.2⟩
  have given := Poly.given (x := fun i : ι => (i.1.1.q, i.1.1.γ₀, i.1.1.η, i.1.1.ωsq, i.2))
  have matrix := given.snd.snd.snd.snd.fst
  obtain ⟨hn, hd, hm⟩ := sizes matrix (·.1.2.2.1) (·.1.2.1)
  have front : Poly (.given fun i : ι => (i.1.1.q, i.1.1.γ₀, i.1.1.η, i.1.1.ωsq, i.2)) fun i : ι => (rows i).data :=
    (hn.toPoly.mk (hd.toPoly.mk (hm.toPoly.mk (given.fst.mk (given.snd.fst.mk (given.snd.snd.fst.mk
      given.snd.snd.snd.fst)))))).mk ((poly_table hm hd matrix).mk (poly_residues given.snd.snd.snd.snd.snd))
  have feasible := feasible_samplesProblem
  obtain ⟨_, rank, between, -⟩ := feasible.rank
  obtain ⟨P, C', around⟩ := SolvesWithin.exists_around Q C (g := fun _ => .hd) front Poly.var.val_hd
    (fun i => feasible.n_pos (rows i)) (fun i => one_le_two.trans (feasible.two_le (rows i))) 11 hn.toPoly
    (rank.le front.le_given) (fun i => (between (rows i)).1) fun i => (between (rows i)).2
  refine ⟨P, C', radius, fun x valid => ?_⟩
  have := NeZero.mk (two_pos.trans_le valid.2.2.1).ne'
  have plain {A u} {good : List x.Pair ⊕ List x.Pair → Prop} {good'} (imp : ∀ z, good (answerRows z) → good' z)
      (h : x.ComputesWithString Q C (table A, residues u) good) : x.Computes P C' A u good' := fun κ =>
    .of_pos fun _ => around ⟨⟨x, valid⟩, A, u⟩ _ _ _ good' (fun o fine => have ⟨z, same⟩ := exists_answerRows o.1
      ⟨z, imp z (same ▸ fine), (enc_answerRows z).trans (congrArg enc same.symm)⟩) (fun κ _ => h κ) κ
  obtain ⟨isRadius, lists, random⟩ := program x valid
  refine ⟨isRadius, fun A u => plain (fun _ => IsDecoding.decodes) fun κ => .of_pos fun hκ =>
    (lists _ _ κ hκ).1.mono le_rfl fun _ => And.left, fun σs σe B₀ small large Ω _ μ _ A p => ?_⟩
  obtain ⟨samples, secrets, rounded⟩ := random σs σe B₀ ⟨small, large⟩ Ω μ
  have rows_eq {d m} (A : Matrix (Fin m) (Fin d) (NegacyclicMod x.n x.q)) :
      Residues.rows (tables.symm A) = table A := rows_tables A
  refine ⟨fun drawn => ?_, fun A₁ s₀ => ?_, fun χ => ?_⟩
  · have failing := samples _ _ _ (fun ω => residues (sample (A ω) (p ω))) drawn.drawn fun ω =>
      rows_eq (A ω) ▸ solves_rowsOf.2 rfl
    simp only [rows_eq] at failing
    exact (measureReal_mono fun _ => mt (plain fun _ => Numbers.Listed.isShortList)).trans failing
  · intro u₁ u A' drawn uniform apart B unit
    have := Finite.of_equiv _ (tables (d := x.d) (m := x.d) (n := x.n) (q := x.q))
    have := Finite.of_equiv _ (tables (d := x.d) (m := x.m) (n := x.n) (q := x.q))
    have failing := secrets _ _ _ (fun ω => tables.symm (A₁ ω)) (fun ω => residues (s₀ ω)) (fun ω => residues (u₁ ω))
      (fun ω => residues (u ω)) (fun ω => residues (u ω + A' ω *ᵥ u₁ ω)) (fun ω => table (A' ω)) drawn.drawn
      (hasLaw_tables uniform) (by
        simp only [coefficient_rowsOf]
        exact apart.comp (φ := tables.symm) (ψ := Prod.map tables.symm id) .of_discrete
          (.prodMap .of_discrete measurable_id))
      (fun ω => by rw [rows_eq, solves_table, modQ_residues, modQ_residues, ofRows_fst])
      (fun ω => by rw [rows_eq, solves_table, modQ_residues, modQ_residues, ofRows_snd])
      (fun ω => by simp only [rows_eq, reduceMatrix_eq, matOfRows_table, A'])
      (fun ω => by rw [solves_table, modQ_residues, modQ_residues, modQ_residues, add_comm])
      (tables.symm B) (by rwa [rows_eq, reduceMatrix_eq, matOfRows_table])
    have event : (fun ω => tables.symm (A₁ ω)) ⁻¹' {tables.symm B} = A₁ ⁻¹' {B} :=
      Set.ext fun _ => tables.symm.apply_eq_iff_eq
    rw [event] at failing
    exact (measureReal_mono fun _ => mt (plain fun _ => Numbers.Listed.isShortList)).trans failing
  · intro pair drawn
    let r ω : Rows x.m x.n := .of fun i t => χ ((sample (A ω) (p ω) i).coefficients t)
    have error ω : (rowsOf (pair ω)).2 = (rowsOf (p ω)).2 + r ω := by
      ext
      simp [pair, r, rowsOf]
    have reduced ω : reduceVector x.q (ofRows (residues (sample (A ω) (pair ω)) - r ω)) = sample (A ω) (p ω) := by
      have split : (pair ω).2 = (p ω).2 + ofRows (r ω) := rfl
      have sub (y z : Fin x.m → Negacyclic ℤ x.n) :
          reduceVector x.q (y - z) = reduceVector x.q y - reduceVector x.q z := map_sub (reduceVectorHom x.q) ..
      have add (y z : Fin x.m → Negacyclic ℤ x.n) :
          reduceVector x.q (y + z) = reduceVector x.q y + reduceVector x.q z := map_add (reduceVectorHom x.q) ..
      rw [map_sub, sub, modQ_residues, sample, split, add, ← add_assoc, add_sub_cancel_right, sample]
    have rounding ω : ((residues (sample (A ω) (pair ω)) - r ω).map fun c => χ c) = r ω := by
      ext i t
      have entry := congrArg (fun v => χ ((v i).coefficients t)) (reduced ω)
      simpa only [reduceVector, coefficients_reduce, coefficients_ofRows] using! entry
    have failing := rounded _ _ _ (fun ω => residues (sample (A ω) (pair ω)) - r ω) χ drawn.drawn fun ω => by
      rw [rows_eq, solves_table, reduced, ofRows_fst, ofRows_snd, sample]
    simp only [rows_eq, rounding, sub_add_cancel, ← error] at failing
    refine (measureReal_mono fun _ => mt (plain fun _ => Numbers.Listed.isShortList)).trans (failing.trans_eq ?_)
    have zero ω : (rowsOf (p ω)).1 = 0 ↔ (p ω).1 = 0 :=
      ⟨fun h => ofRows_fst (p ω) ▸ h ▸ map_zero _, fun h => by ext; simp [rowsOf, h]⟩
    simp only [Numbers.failingRounded, Numbers.failureRounded, zero]

/-- Remark 9.2, the two inequalities. -/
public theorem _root_.QL.P01.remark_9_2_inequalities : Remark_9_2_inequalities := by
  intro n d q hd large Applies
  have applies {m σ} (h : Text.Hyp n q d m σ) : Applies m σ := ⟨by simpa [tZero] using h.large, by simpa using h.small⟩
  refine ⟨fun σ h => applies (Text.hyp_self large hd h), fun a ha hq => ?_⟩
  obtain ⟨m, hm, few, rates⟩ := Text.exists_hyp hd ha large hq
  exact ⟨m, hm, few, fun σ hσ le => ⟨applies (rates σ hσ le), Text.alpha_lt hd ha large hq le⟩⟩

/-- Remark 9.2, the bound for the probability. -/
public theorem _root_.QL.P01.remark_9_2_probability : Remark_9_2_probability := by
  intro n d m q B hn hd hq hB k BelowOne
  refine ⟨Text.errBound_lt_one_iff hq hB, fun σ hσ small below => ?_⟩
  simp only [k, Nat.cast_add] at small
  refine ⟨Text.lt_of_errBound_lt_one hd hq hn hB hσ small below, ?_⟩
  rintro rfl
  exact Text.lt_of_errBound_lt_one_self hd hq hn hB hσ small below

/-- Corollary 12.10. -/
public theorem _root_.QL.P01.corollary_12_10 : Corollary_12_10 := by
  intro x σ B₀ a c h unscaled hσ hB ha θ t₀ bound hc hm modulus
  have widths : (x.checked h).Widths σ σ B₀ :=
    ⟨hσ, by simp [Numbers.checked, ModuleLattices.Numbers.ω, hσ.ne', unscaled], hB⟩
  rw [show θ = thetaQ x.n x.q from idealCountRoot_eq h.2.2.1] at modulus ⊢
  obtain ⟨large, small⟩ := errorRates widths hc hm modulus
  have admits : x.Admits σ σ B₀ ↔ σ / x.q ≤ bound :=
    ⟨fun rate => small.1 (rate.checked h).toLowRate, fun le => .of_rate h ⟨small.2 le, large⟩⟩
  refine ⟨by rw [Nat.cast_add]; exact large, admits, fun hq =>
    ⟨errorRates_largest (x := x.checked h) modulus ha hq, ?_⟩⟩
  have cases := fun case => small.1 (errorRates_cases widths hc hm modulus ha hq case)
  exact ⟨fun two le => cases (.inl ⟨two, le⟩), fun ε hε eq le le' => cases (.inr (.inl ⟨ε, hε, eq, le, le'⟩)),
    fun largest le => cases (.inr (.inr ⟨largest, le⟩))⟩

private theorem ambiguity_eq (a d m q Bs Be : ℕ) : ambiguity d m (2 ^ a) q Bs Be = ambiguous d m (2 ^ a) q Bs Be := by
  simp only [ambiguity, solves_iff]
  rfl

/-- Lemma 12.13. -/
public theorem _root_.QL.P01.lemma_12_13 : Lemma_12_13 := fun a d m q Bs Be hq =>
  (ambiguity_eq ..).trans_le (KEM.uniqueBounded a d m q Bs Be hq)

/-- The numbers of Table 12.1 for each family. -/
private theorem exists_meets : ∀ F ∈ KEM.families, ∃ E ωsq γ₀ η a₀ k', 0 < k' ∧
    F.Meets E (if F.ratio = 13 then 0.86 else 0.95) ωsq γ₀ η a₀ k' ∧ 1 ≤ ωsq ∧
      ∀ P C, KEM.FamiliesFrom30 P C → F.Solved P C γ₀ η ωsq k' := by
  simp only [KEM.families, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨_, _, _, _, _, _, ?_, KEM.meets_key512, ?_, fun _ _ H => H.key512⟩,
    ⟨_, _, _, _, _, _, ?_, KEM.meets_key768, ?_, fun _ _ H => H.key768⟩,
    ⟨_, _, _, _, _, _, ?_, KEM.meets_key1024, ?_, fun _ _ H => H.key1024⟩,
    ⟨_, _, _, _, _, _, ?_, KEM.meets_cipher512, ?_, fun _ _ H => H.cipher512⟩,
    ⟨_, _, _, _, _, _, ?_, KEM.meets_cipher768, ?_, fun _ _ H => H.cipher768⟩,
    ⟨_, _, _, _, _, _, ?_, KEM.meets_cipher1024, ?_, fun _ _ H => H.cipher1024⟩,
    ⟨_, _, _, _, _, _, ?_, KEM.meets_dsa44, ?_, fun _ _ H => H.dsa44⟩,
    ⟨_, _, _, _, _, _, ?_, KEM.meets_dsa65, ?_, fun _ _ H => H.dsa65⟩,
    ⟨_, _, _, _, _, _, ?_, KEM.meets_dsa87, ?_, fun _ _ H => H.dsa87⟩⟩ <;> norm_num

section
variable {P : Prog Empty Empty} {C : ℕ} {F : KEM.Family}

section
variable {x : Numbers} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Residues (x.m * x.d) x.n x.q}
  {s : Ω → Rows x.d x.n} {e' v : Ω → Rows x.m x.n}

private theorem _root_.QL.P01.DrawnInFamily.drawn (h : DrawnInFamily F x μ A s e' v) : F.Drawn μ A s e' v :=
  ⟨h.uniform, h.secret, h.error, h.independent, h.apart, fun ω => solves_iff.1 (h.sample ω)⟩

private theorem notIdentified_le [IsProbabilityMeasure μ] (valid : x.Valid) (χ : ZMod x.q → ℤ) :
    notIdentified P C F x μ A s e' v χ ≤ μ.real {ω | ¬F.Singles P C (x.checked valid) (lift (A ω))
      (v ω + (v ω).map fun c => χ c) (s ω, e' ω + (v ω).map fun c => χ c)} :=
  measureReal_mono fun _ bad computes => bad (Numbers.returns valid computes fun _ ⟨l, eq, listed, only⟩ =>
    ⟨Numbers.listed ⟨l, eq, listed⟩, fun _ eq' => Sum.inl.inj (eq.symm.trans eq') ▸ only⟩)

end

private theorem solvesFamily (hF : F ∈ KEM.families) : SolvesFamily F := by
  obtain ⟨E, ωsq, γ₀, η, a₀, k', pos, meets, scaling, solved⟩ := exists_meets F hF
  refine ⟨meets.samples, γ₀, η, ωsq, E.σs, E.σe, E.B₀, (k' : ℝ)⁻¹, by positivity, fun a q χ member => ?_⟩
  intro x
  have valid : x.Valid := ⟨meets.one_le, meets.one_le.trans meets.samples, member.prime.two_le, meets.one_lt,
    meets.pos, meets.le_one, scaling⟩
  have ratio : E.ω = (x.checked valid).ω :=
    (sqrt_sq (div_pos E.σe_pos E.σs_pos).le).symm.trans (congrArg sqrt meets.ω)
  refine ⟨valid, meets.round member, ?_, fun ha => .of_rate valid (.of_params ratio
    (meets.large member (meets.degree_le.trans ha)) (meets.smallRate member)), fun Ω _ μ _ A s e' v drawn => ?_⟩
  · simpa only [Numbers.meanWidth, ErrParams.σ, Numbers.k, Nat.cast_add] using meets.rate member
  have := NeZero.mk member.prime.ne_zero
  have rounded : Rounded μ A s e' χ E.σs E.σe E.B₀ := .of_roundedHyp (meets.rounded member
    (KEM.draws_rows drawn.uniform drawn.secret drawn.error drawn.independent drawn.apart)).1
  refine ⟨⟨Nat.one_lt_two_pow (by have := member.degree; omega : a ≠ 0), member.prime, drawn.uniform, drawn.independent,
    drawn.apart, rounded.moment_s, rounded.bound_s, rounded.small, rounded.moment_e, rounded.bound_e⟩,
    fun ha hq P V C radius program => ?_⟩
  have failing := solved P C (KEM.familiesFrom30_of (listMLWE_of_isProgram program)) (x.checked valid) χ Ω μ A s e' v
    rfl member (Nat.pow_le_pow_right two_pos ha) hq drawn.drawn
  exact (notIdentified_le valid χ).trans (failing.trans_eq (by rw [neg_mul, neg_div, div_eq_inv_mul]; rfl))

private theorem identifiesInFamily (H : F.Identified P C) : IdentifiesInFamily P C F := by
  refine fun a q χ member ha => ⟨(ambiguity_eq ..).trans_le (H.unique a q χ member ha), fun γ₀ η ωsq σs σe B₀ => ?_⟩
  intro x valid low Ω _ μ _ A s e' v drawn
  have hn : 2 ^ 30 ≤ x.n := Nat.pow_le_pow_right two_pos ha
  refine ⟨?_, fun rounded => (notIdentified_le valid χ).trans (H.rounded (x.checked valid) σs σe B₀ Ω μ A s e' v χ rfl
    member hn (low.checked valid) drawn.drawn rounded.rounded)⟩
  rintro rfl small
  have unrounded (r u : Rows x.m x.n) : (r + u.map fun c => (0 : ZMod q → ℤ) c) = r := add_zero r
  refine (notIdentified_le valid 0).trans ?_
  simp only [unrounded]
  exact H.plain (x.checked valid) σs σe B₀ Ω μ A s e' v rfl member hn (low.checked valid) drawn.drawn
    ⟨small.independent, small.secret, small.error⟩

end

/-- Sections 9.6 and 12.5, the parameter families. -/
public theorem _root_.QL.P01.statement_parameterFamilies : Statement_parameterFamilies := fun F hF =>
  ⟨solvesFamily hF, fun _ _ _ _ program =>
    identifiesInFamily (KEM.identifiedFrom30_of (listMLWE_of_isProgram program) F hF)⟩

/-- Section 12.5, the parameter sets of the standards. -/
public theorem _root_.QL.P01.statement_parameterSets : Statement_parameterSets := by
  obtain ⟨key512, key768, key1024, cipher512, cipher768, cipher1024, ten, eleven⟩ := KEM.member_standard
  have moment {d M : ℕ} (h : ∑ y ∈ Finset.range 3329, KEM.roundErr d (y : ZMod 3329) ^ 2 = M) :
      ∑ y ∈ Finset.range 3329, (-KEM.roundErr d (y : ZMod 3329)) ^ 2 = (M / 3329 * (3329 : ℕ) : ℚ) := by
    simp [h]
  have low (k l η) : ∑ y ∈ Finset.range 8380417, (-KEM.lowPart (y : ZMod 8380417)) ^ 2 =
      (KEM.dsaKey k l η).moment * (8380417 : ℕ) := by
    simpa only [neg_sq, Nat.cast_ofNat] using KEM.sum_lowPart_sq k l η
  exact .cons ⟨key512, by simp [KEM.kemKey]⟩ <| .cons ⟨key768, by simp [KEM.kemKey]⟩ <|
    .cons ⟨key1024, by simp [KEM.kemKey]⟩ <| .cons ⟨cipher512, moment ten⟩ <| .cons ⟨cipher768, moment ten⟩ <|
    .cons ⟨cipher1024, moment eleven⟩ <| .cons ⟨KEM.member_dsa .., low ..⟩ <| .cons ⟨KEM.member_dsa .., low ..⟩ <|
    .cons ⟨KEM.member_dsa .., low ..⟩ .nil

/-- Sections 9.6 and 12.5, the families and Theorem 9.1. -/
public theorem _root_.QL.P01.statement_familiesBeyondNormalForm : Statement_familiesBeyondNormalForm := by
  have key (k η a) (ha : 8 ≤ a) : ∃ q < 4 * 13 * 2 ^ a, (KEM.kemKey k η).Member a (0 : ZMod q → ℤ) :=
    have ⟨q, prime, lt_q, q_le⟩ := Nat.exists_prime_lt_and_le_two_mul (13 * 2 ^ a) (by positivity)
    ⟨q, by omega, KEM.member_kemKey k η ha prime lt_q.le⟩
  refine ⟨KEM.table.fails, ?_⟩
  simp only [KEM.families, List.take, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨key _ _, key _ _, key _ _⟩

/-- Theorem C (b), the matrix `A₁`. -/
public theorem _root_.QL.P01.theorem_C_invertible : Theorem_C_invertible := fun a d q hq => by
  have := NeZero.mk (by omega : q ≠ 0)
  refine ⟨fun A₁ s₀ s u₁ unit same => ?_, half_le_prob_isUnit, le_prob_isUnit hq⟩
  rw [same, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 unit), Matrix.one_mulVec]

/-- The hypotheses of Theorem 9.1 on the numbers hold where its bound is small: `n = 1024`, `d = m = 1`, `σ = 100`. -/
example : ∃ q : ℕ, q.Prime ∧ 2 * (10 * (log (2 ^ 10 : ℕ) + 2)) ^ (1 + 1) ≤ (q : ℝ) ^ (2⁻¹ : ℝ) ∧
    3 * 100 * √((1 + 1) * (2 ^ 10 : ℕ)) ≤ (q : ℝ) ^ (2⁻¹ : ℝ) ∧
    13 * (3 / 2) ^ (1 + 1) * log (2 * q) * exp (-(2 ^ 10 : ℕ) / (10 * 1 ^ 4)) < 1 / 2 ^ 100 := by
  obtain ⟨q, prime, lt_q, q_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 28) (by norm_num)
  have le_root : (2 : ℝ) ^ 14 ≤ q ^ (2⁻¹ : ℝ) := by logs
  exact ⟨q, prime, le_root.trans' (by interval), le_root.trans' (by interval), by logs⟩

/-- The hypotheses of Theorem C on the numbers and on `A`, `s`, `e` hold together in every degree `n ≥ 2^30`. -/
example (a : ℕ) (ha : 30 ≤ a) : ∃ (x : Numbers) (σs σe B₀ : ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (_ : IsProbabilityMeasure μ) (A : _) (s : _) (e : _),
      x.a = a ∧ x.Valid ∧ x.Admits σs σe B₀ ∧ x.Drawn μ σs σe A s e := by
  obtain ⟨x, Ω, _, μ, _, A, s, e, _, numbers, -, -, rate, drawn, small, -⟩ := Consistency.KEM.exists_rate ha
  have ne : x.q ≠ 0 := (two_pos.trans_le x.two_le).ne'
  have card := Nat.subtype_card (idealDivisors (2 ^ x.a) x.q) fun _ => mem_idealDivisors ne
  refine ⟨⟨x.a, x.d, x.m, x.q, x.γ₀, x.η, x.ωsq⟩, _, _, _, Ω, _, μ, ‹_›, A, s, e, congrArg Prod.fst numbers,
    ⟨x.one_le_d, x.one_le_m, x.two_le, x.one_lt, x.pos, x.le_one, x.one_le⟩,
    ⟨⟨rate.pos, rate.ratio, rate.one_le, rate.small⟩, ?_⟩, drawn.uniform, small.independent, small.moment_s,
    small.moment_e⟩
  rw [Numbers.HasLargeModulus, idealCountRoot, card, Nat.cast_add]
  exact rate.large

end QL.P01.ModuleLWE
